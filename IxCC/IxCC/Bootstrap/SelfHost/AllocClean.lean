import IxCC.Xv.Alloc.State
import IxCC.Xv.Alloc.Apply
import IxCC.Src.NatMap

/-!
# Clean First-Order High-Speed Register Allocators (`IxCC.Bootstrap.SelfHost.AllocClean`)

Zero-`ReaderT`, zero-`StateT`, zero-`Id.run`, zero-`for`-loop, zero-`Std.HashMap`/zero-`Std.HashSet`,
zero-bignum-`dominators`, linear-ownership (in-place `Array` mutation) implementations of all three
untrusted allocators (every output is independently validated by `IxCC.Xv.Validate.func` before
`IxCC.Xv.Alloc.applyProgram`):

1. **`graphColorRun`**: Chaitin-Briggs / Iterated Register Coalescing (IRC) with Cooper-Harvey-Kennedy
   `O(B)` immediate dominators + timestamped natural loop depth, precomputed `gen`/`kill` worklist
   liveness over compact sorted dense-node sets, loop-weighted & rematerialization-adjusted spill
   costs, call-result deferral, packed `UInt64` open-addressing edge/move tables, George/Briggs
   conservative coalescing, biased LIFO color selection (low legacy GPR order, partner compatibility
   + neighbor anti-biasing), graph-coloring spill-slot reuse, and color-guided materialization with
   block-local edits & zero-HashMap register state.
2. **`linearScanRun`**: SSA second-chance binpacking linear scan with dense-array analysis, per-block
   `slotSpans` reuse, and call-boundary `vacate`.
3. **`allSlotsRun`**: All-slots fallback emitting exact `Validate.func`-compatible block certificates.

Every single function is small (well below IxCC's `maxLamNodes = 16,384`) and strictly total
(explicit fuel / structural recursion, zero `partial`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.AllocClean

open IxCC.Lir (VReg Label FunId Operand Kind Pos Con)
open IxCC.Xv
open IxCC.Xv.Alloc

/-! ## Constants & Bit Helpers -/

private def maxVRegs : Nat := 8000
private def maxLive : Nat := 400
private def maxEdges : Nat := 500000

@[inline] private def numColorsOf (allowRbp : Bool) : Nat := if allowRbp then 14 else 13
@[inline] private def allColorsMaskOf (allowRbp : Bool) : UInt16 := if allowRbp then 0x3FFF else 0x1FFF
@[inline] private def isPrecoloredK (numColors u : Nat) : Bool := u < numColors
@[inline] private def isCalleeSavedColorK (numColors c : Nat) : Bool := c ≥ 9 && c < numColors
@[inline] private def colorBit (c : Nat) : UInt16 := (1 : UInt16) <<< UInt16.ofNat c
@[inline] private def ix (r : IxCC.X86.GPR) : Nat := gprIndex r
@[inline] private def gprBit (r : IxCC.X86.GPR) : UInt16 := (1 : UInt16) <<< UInt16.ofNat (gprIndex r)
@[inline] private def hasBit (m : UInt16) (r : IxCC.X86.GPR) : Bool := (m &&& gprBit r) != 0

private def gprOfIdx : Nat → IxCC.X86.GPR
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8  | 9 => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

private def colorToGpr : Nat → Option IxCC.X86.GPR
  | 0 => some .rax | 1 => some .rcx | 2 => some .rdx | 3 => some .rsi
  | 4 => some .rdi | 5 => some .r8  | 6 => some .r9  | 7 => some .r10
  | 8 => some .r11 | 9 => some .rbx | 10 => some .r12 | 11 => some .r13
  | 12 => some .r14 | 13 => some .rbp | _ => none

private def gprToColorIn (allowRbp : Bool) : IxCC.X86.GPR → Option Nat
  | .rax => some 0 | .rcx => some 1 | .rdx => some 2 | .rsi => some 3 | .rdi => some 4
  | .r8  => some 5 | .r9  => some 6 | .r10 => some 7 | .r11 => some 8
  | .rbx => some 9 | .r12 => some 10 | .r13 => some 11 | .r14 => some 12
  | .rbp => if allowRbp then some 13 else none
  | .rsp | .r15 => none

private def regsMaskIn (allowRbp : Bool) (rs : List IxCC.X86.GPR) : UInt16 :=
  rs.foldl (fun m r => match gprToColorIn allowRbp r with | some c => m ||| colorBit c | none => m) 0

@[inline] private def edgeKey (u v : Nat) : UInt64 :=
  let a := if u ≤ v then u else v
  let b := if u ≤ v then v else u
  (UInt64.ofNat a <<< 32) ||| UInt64.ofNat b

private def popcountLoop : Nat → UInt16 → Nat → Nat
  | 0, _, acc => acc
  | n + 1, x, acc => popcountLoop n (x >>> 1) (if (x &&& 1) != 0 then acc + 1 else acc)

@[inline] private def popcountMask (numColors : Nat) (mask m : UInt16) : Nat :=
  popcountLoop numColors (m &&& mask) 0

private def lowGprColorOrder (numColors : Nat) : List Nat :=
  if numColors ≥ 14 then
    [0, 1, 2, 3, 4, 9, 13, 5, 6, 7, 8, 12, 11, 10]
  else
    [0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 12, 11, 10]

private def colorPrefRank (numColors c : Nat) : Nat :=
  if numColors ≥ 14 then
    match c with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 9 => 5 | 13 => 6
    | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 10 | 12 => 11 | 11 => 12 | 10 => 13
    | _ => numColors + c
  else
    match c with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 9 => 5
    | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | 12 => 10 | 11 => 11 | 10 => 12
    | _ => numColors + c

private def lowGprBaseOrder (allowRbp : Bool) : List IxCC.X86.GPR :=
  if allowRbp then
    [.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .rbp, .r8, .r9, .r10, .r11, .r14, .r13, .r12]
  else
    [.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .r8, .r9, .r10, .r11, .r14, .r13, .r12]

private def lowGprCrossCallOrder (allowRbp : Bool) : List IxCC.X86.GPR :=
  if allowRbp then
    [.rbx, .rbp, .r14, .r13, .r12, .r8, .r9, .r10, .rcx, .rdx, .rsi, .rdi, .rax, .r11]
  else
    [.rbx, .r14, .r13, .r12, .r8, .r9, .r10, .rcx, .rdx, .rsi, .rdi, .rax, .r11]

@[inline] private def moveWeightIn (cold : Bool) (d base : Nat) : Nat :=
  if cold then max 1 (base / 16) else base * (4 ^ (min d 8))

/-! ## Linear-Ownership In-Place Array Helpers -/

@[inline] private def pushAt {α : Type} (arr : Array (Array α)) (i : Nat) (x : α) :
    Array (Array α) :=
  if i < arr.size then
    let inner := arr.getD i #[]
    let arr := arr.set! i #[]
    let inner := inner.push x
    arr.set! i inner
  else arr

@[inline] private def consAt {α : Type} (arr : Array (List α)) (i : Nat) (x : α) :
    Array (List α) :=
  if i < arr.size then
    let inner := arr.getD i []
    let arr := arr.set! i []
    arr.set! i (x :: inner)
  else arr

@[inline] private def setOrU16 (arr : Array UInt16) (i : Nat) (m : UInt16) : Array UInt16 :=
  if i < arr.size then
    let cur := arr.getD i 0
    let nxt := cur ||| m
    if nxt == cur then arr else arr.set! i nxt
  else arr

@[inline] private def addNatAt (arr : Array Nat) (i d : Nat) : Array Nat :=
  if i < arr.size then
    let cur := arr.getD i 0
    arr.set! i (cur + d)
  else arr

@[inline] private def subNatAt (arr : Array Nat) (i d : Nat) : Array Nat :=
  if i < arr.size then
    let cur := arr.getD i 0
    arr.set! i (cur - d)
  else arr

private def pushEditsAt (pos : Nat) (src : Array Edit) :
    Nat → Nat → Array (Nat × Edit) → Array (Nat × Edit)
  | 0, _, dst => dst
  | fuel + 1, k, dst =>
    match src[k]? with
    | some e => pushEditsAt pos src fuel (k + 1) (dst.push (pos, e))
    | none => dst

private def prependEditsAt (pos : Nat) (src : Array Edit) (tail : Array (Nat × Edit)) :
    Array (Nat × Edit) :=
  let head := pushEditsAt pos src src.size 0 (Array.emptyWithCapacity (src.size + tail.size))
  if tail.isEmpty then head else head ++ tail

/-! ## Packed Open-Addressing `UInt64` Hash Set & Weight Map (Zero Boxing, Zero RC) -/

@[inline] private def mixU64 (k : UInt64) : UInt64 :=
  let x := k ^^^ (k >>> 33)
  let x := x * 0xff51afd7ed558ccd
  x ^^^ (x >>> 33)

private structure U64Set where
  slots : Array UInt64
  mask  : UInt64
  size  : Nat
  deriving Inhabited

private def U64Set.empty (capPow2 : Nat := 16) : U64Set :=
  { slots := Array.replicate capPow2 0, mask := UInt64.ofNat (capPow2 - 1), size := 0 }

private def u64ContainsLoop (slots : Array UInt64) (mask enc : UInt64) : Nat → UInt64 → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    let cur := slots.getD idx.toNat 0
    if cur == 0 then false
    else if cur == enc then true
    else u64ContainsLoop slots mask enc fuel ((idx + 1) &&& mask)

@[inline] private def U64Set.contains (s : U64Set) (k : UInt64) : Bool :=
  if s.size == 0 then false
  else
    let enc := k + 1
    u64ContainsLoop s.slots s.mask enc (s.slots.size + 1) ((mixU64 enc) &&& s.mask)

private def u64InsertRaw (slots : Array UInt64) (mask enc : UInt64) :
    Nat → UInt64 → Array UInt64 × Bool
  | 0, _ => (slots, false)
  | fuel + 1, idx =>
    let i := idx.toNat
    if i < slots.size then
      let cur := slots.getD i 0
      if cur == 0 then (slots.set! i enc, true)
      else if cur == enc then (slots, false)
      else u64InsertRaw slots mask enc fuel ((idx + 1) &&& mask)
    else (slots, false)

private def u64RehashLoop (old : Array UInt64) (newMask : UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if i < old.size then
      let enc := old.getD i 0
      let dst1 :=
        if enc == 0 then dst
        else (u64InsertRaw dst newMask enc (dst.size + 1) ((mixU64 enc) &&& newMask)).1
      u64RehashLoop old newMask fuel (i + 1) dst1
    else dst

private def U64Set.insertNew (s : U64Set) (k : UInt64) : U64Set × Bool :=
  let { slots, mask, size } := s
  let (slots, mask) :=
    if (size + 1) * 2 > slots.size then
      let newCap := max 16 (slots.size * 2)
      let newMask := UInt64.ofNat (newCap - 1)
      let ns := u64RehashLoop slots newMask slots.size 0 (Array.replicate newCap 0)
      (ns, newMask)
    else (slots, mask)
  let enc := k + 1
  let (slots1, added) := u64InsertRaw slots mask enc (slots.size + 1) ((mixU64 enc) &&& mask)
  ({ slots := slots1, mask, size := if added then size + 1 else size }, added)

private def U64Set.insert (s : U64Set) (k : UInt64) : U64Set :=
  (s.insertNew k).1

private structure U64NatMap where
  keys : Array UInt64
  vals : Array Nat
  mask : UInt64
  size : Nat
  deriving Inhabited

private def U64NatMap.empty (capPow2 : Nat := 16) : U64NatMap :=
  { keys := Array.replicate capPow2 0
    vals := Array.replicate capPow2 0
    mask := UInt64.ofNat (capPow2 - 1)
    size := 0 }

private def u64MapAddRaw (keys : Array UInt64) (vals : Array Nat) (mask enc : UInt64) (w : Nat) :
    Nat → UInt64 → Array UInt64 × Array Nat × Bool
  | 0, _ => (keys, vals, false)
  | fuel + 1, idx =>
    let i := idx.toNat
    if i < keys.size then
      let cur := keys.getD i 0
      if cur == 0 then
        (keys.set! i enc, vals.set! i w, true)
      else if cur == enc then
        (keys, addNatAt vals i w, false)
      else u64MapAddRaw keys vals mask enc w fuel ((idx + 1) &&& mask)
    else (keys, vals, false)

private def u64MapRehashStep (oldK : Array UInt64) (oldV : Array Nat) (newMask : UInt64)
    (i : Nat) (acc : Array UInt64 × Array Nat) : Array UInt64 × Array Nat :=
  let enc := oldK.getD i 0
  if enc == 0 then acc
  else
    let w := oldV.getD i 0
    let (dk, dv) := acc
    let (dk1, dv1, _) := u64MapAddRaw dk dv newMask enc w (dk.size + 1) ((mixU64 enc) &&& newMask)
    (dk1, dv1)

private def u64MapRehashLoop (oldK : Array UInt64) (oldV : Array Nat) (newMask : UInt64) :
    Nat → Nat → Array UInt64 × Array Nat → Array UInt64 × Array Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i < oldK.size then
      u64MapRehashLoop oldK oldV newMask fuel (i + 1) (u64MapRehashStep oldK oldV newMask i acc)
    else acc

private def U64NatMap.addWeight (m : U64NatMap) (k : UInt64) (w : Nat) : U64NatMap :=
  let { keys, vals, mask, size } := m
  let (keys, vals, mask) :=
    if (size + 1) * 2 > keys.size then
      let newCap := max 16 (keys.size * 2)
      let newMask := UInt64.ofNat (newCap - 1)
      let (nk, nv) := u64MapRehashLoop keys vals newMask keys.size 0
        (Array.replicate newCap 0, Array.replicate newCap 0)
      (nk, nv, newMask)
    else (keys, vals, mask)
  let enc := k + 1
  let (keys1, vals1, added) :=
    u64MapAddRaw keys vals mask enc w (keys.size + 1) ((mixU64 enc) &&& mask)
  { keys := keys1, vals := vals1, mask, size := if added then size + 1 else size }

/-! ## Compact Sorted `List Nat` Sets (`NSet`) & Tiny Association Lists -/

private def nsetMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else if x < y then false else nsetMem x ys

private def nsetInsertGo (x : Nat) : List Nat → List Nat → List Nat
  | acc, [] => acc.reverseAux [x]
  | acc, y :: ys =>
    if x == y then acc.reverseAux (y :: ys)
    else if x < y then acc.reverseAux (x :: y :: ys)
    else nsetInsertGo x (y :: acc) ys

@[inline] private def nsetInsert (x : Nat) (s : List Nat) : List Nat :=
  nsetInsertGo x [] s

private def nsetEraseGo (x : Nat) : List Nat → List Nat → List Nat
  | acc, [] => acc.reverseAux []
  | acc, y :: ys =>
    if x == y then acc.reverseAux ys
    else if x < y then acc.reverseAux (y :: ys)
    else nsetEraseGo x (y :: acc) ys

@[inline] private def nsetErase (x : Nat) (s : List Nat) : List Nat :=
  nsetEraseGo x [] s

private def nsetUnionGo : Nat → List Nat → List Nat → List Nat → List Nat
  | 0, acc, xs, ys => acc.reverseAux (xs ++ ys)
  | _ + 1, acc, [], ys => acc.reverseAux ys
  | _ + 1, acc, xs, [] => acc.reverseAux xs
  | fuel + 1, acc, x :: xs, y :: ys =>
    if x == y then nsetUnionGo fuel (x :: acc) xs ys
    else if x < y then nsetUnionGo fuel (x :: acc) xs (y :: ys)
    else nsetUnionGo fuel (y :: acc) (x :: xs) ys

@[inline] private def nsetUnion (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | _, _ => nsetUnionGo (a.length + b.length) [] a b

private def nsetDiffGo : Nat → List Nat → List Nat → List Nat → List Nat
  | 0, acc, xs, _ => acc.reverseAux xs
  | _ + 1, acc, [], _ => acc.reverseAux []
  | _ + 1, acc, xs, [] => acc.reverseAux xs
  | fuel + 1, acc, x :: xs, y :: ys =>
    if x == y then nsetDiffGo fuel acc xs ys
    else if x < y then nsetDiffGo fuel (x :: acc) xs (y :: ys)
    else nsetDiffGo fuel acc (x :: xs) ys

@[inline] private def nsetDiff (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ => []
  | _, [] => a
  | _, _ => nsetDiffGo (a.length + b.length) [] a b

private def msortMerge {α : Type} (lt : α → α → Bool) :
    Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverseAux (xs ++ ys)
  | _ + 1, [], ys, acc => acc.reverseAux ys
  | _ + 1, xs, [], acc => acc.reverseAux xs
  | fuel + 1, x :: xs, y :: ys, acc =>
    if lt y x then msortMerge lt fuel (x :: xs) ys (y :: acc)
    else msortMerge lt fuel xs (y :: ys) (x :: acc)

private def msortPairs {α : Type} (lt : α → α → Bool) (acc : List (List α)) :
    List (List α) → List (List α)
  | a :: b :: rest => msortPairs lt (msortMerge lt (a.length + b.length) a b [] :: acc) rest
  | [a] => (a :: acc).reverse
  | [] => acc.reverse

private def msortRounds {α : Type} (lt : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [l] => l
  | 0, ls => ls.flatten
  | fuel + 1, ls => msortRounds lt fuel (msortPairs lt [] ls)

private def msortList {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  match xs with
  | [] | [_] => xs
  | _ => msortRounds lt xs.length (xs.map fun x => [x])

private def mkIdArrayLoop : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc => mkIdArrayLoop fuel (i + 1) (acc.push i)

private def mkIdArray (n : Nat) : Array Nat :=
  mkIdArrayLoop n 0 (Array.emptyWithCapacity n)

private def mkRevRangeLoop : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | k + 1, acc => mkRevRangeLoop k (acc.push k)

private def mkRevRange (n : Nat) : Array Nat :=
  mkRevRangeLoop n (Array.emptyWithCapacity n)

private def assocGet {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (x, v) :: rest => if x == k then some v else assocGet k rest

private def assocGt (k thresh : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (x, pos) :: rest => if x == k then pos > thresh else assocGt k thresh rest

private def assocSetMax (k pos : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, pos)]
  | (x, p) :: rest => if x == k then (if pos > p then (x, pos) else (x, p)) :: rest else (x, p) :: assocSetMax k pos rest

/-! ## Certificate Fact Merging (Zero `Std.HashMap`, Strictly Ascending `VReg`s) -/

private def insertFactEntry (k : Nat) (l : Loc) (vs : List VReg) :
    List (Nat × Loc × List VReg) → List (Nat × Loc × List VReg)
  | [] => [(k, l, vs)]
  | (k0, l0, vs0) :: rest =>
    if k == k0 then (k0, l0, nsetUnion vs0 vs) :: rest
    else if k < k0 then (k, l, vs) :: (k0, l0, vs0) :: rest
    else (k0, l0, vs0) :: insertFactEntry k l vs rest

private def mergeFactsLoop :
    List (Loc × List VReg) → List (Nat × Loc × List VReg) → List (Nat × Loc × List VReg)
  | [], acc => acc
  | (l, vs) :: rest, acc =>
    let vsSorted := vs.foldl (fun s v => nsetInsert v s) []
    mergeFactsLoop rest (insertFactEntry (factKey l) l vsSorted acc)

private def mergeFactsClean (facts : List (Loc × List VReg)) : List (Loc × List VReg) :=
  (mergeFactsLoop facts []).map fun (_, l, vs) => (l, vs)

/-! ## Parallel Move Resolution Helpers -/

private def renameEditLoc (a b : Loc) : Edit → Edit
  | .move d s => .move (if d == a then b else d) (if s == a then b else s)

private def resolveMovesState (moves : Array (Loc × Loc)) (free : List IxCC.X86.GPR)
    (victim : IxCC.X86.GPR) (nextSlot : Nat) (cycleSlot saveSlot : Option Nat) :
    Array Edit × Nat × Option Nat × Option Nat :=
  if moves.isEmpty then (#[], nextSlot, cycleSlot, saveSlot)
  else
    let cycle : Loc := .slot 1000000000
    let save : Loc := .slot 1000000001
    let (edits0, used) := ParMove.resolve moves { free, cycleSlot := cycle, victim, saveSlot := save }
    let (edits1, next1, cyc1) :=
      if used.cycleSlot then
        match cycleSlot with
        | some s => (edits0.map (renameEditLoc cycle (.slot s)), nextSlot, cycleSlot)
        | none => (edits0.map (renameEditLoc cycle (.slot nextSlot)), nextSlot + 1, some nextSlot)
      else (edits0, nextSlot, cycleSlot)
    let (edits2, next2, sav2) :=
      if used.saveSlot then
        match saveSlot with
        | some s => (edits1.map (renameEditLoc save (.slot s)), next1, saveSlot)
        | none => (edits1.map (renameEditLoc save (.slot next1)), next1 + 1, some next1)
      else (edits1, next1, saveSlot)
    (edits2, next2, cyc1, sav2)

private def chooseScratchDet (allowRbp : Bool) (free : List IxCC.X86.GPR)
    (holding : IxCC.X86.GPR → Bool) : List IxCC.X86.GPR × IxCC.X86.GPR :=
  let pool := allocScratch allowRbp
  let victims := pool.filter fun r => holding r && !free.contains r
  let victim := match victims with
    | [] => free.headD .r11
    | v :: _ => v
  (free, victim)

/-! ## Dense `VReg → Node` Table (`VRegMap`) -/

private structure VRegMap where
  dense  : Array Nat
  sparse : IxCC.Src.NatMap Nat
  deriving Inhabited

@[inline] private def VRegMap.get0 (m : VRegMap) (v : VReg) : Nat :=
  if v < m.dense.size then m.dense.getD v 0
  else if m.dense.isEmpty then m.sparse.getD v 0
  else 0

@[inline] private def vregOfNode (vregs : Array VReg) (numColors u : Nat) : VReg :=
  vregs[u - numColors]?.getD 0

private def maxVRegList : List VReg → Nat → Nat
  | [], m => m
  | v :: rest, m => maxVRegList rest (if v > m then v else m)

private def maxVRegOps : List (Operand VReg) → Nat → Nat
  | [], m => m
  | o :: rest, m => maxVRegOps rest (if o.v > m then o.v else m)

private def maxVRegEdges : List (Edge VReg) → Nat → Nat
  | [], m => m
  | e :: rest, m => maxVRegEdges rest (maxVRegList e.args m)

private def maxVRegInsts (body : Array (Inst VReg)) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | fuel + 1, i, m =>
    match body[i]? with
    | some inst => maxVRegInsts body fuel (i + 1) (maxVRegOps inst.operands m)
    | none => m

private def maxVRegBlocks (blocks : Array (Block VReg)) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | fuel + 1, b, m =>
    match blocks[b]? with
    | some blk =>
      let m1 := maxVRegList blk.params m
      let m2 := maxVRegInsts blk.body blk.body.size 0 m1
      let m3 := maxVRegOps blk.term.operands m2
      let m4 := maxVRegEdges blk.term.edges m3
      maxVRegBlocks blocks fuel (b + 1) m4
    | none => m

private def maxVRegFunc (f : Func VReg) : Nat :=
  maxVRegBlocks f.blocks f.blocks.size 0 (maxVRegList f.params 0)

/-! ## Fast CFG: Direct RPO, Predecessors, Cooper-Harvey-Kennedy `idom`, Timestamped `loopDepth` -/

private def countEdgesLoop (blocks : Array (Block VReg)) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, b, acc =>
    match blocks[b]? with
    | some blk => countEdgesLoop blocks fuel (b + 1) (acc + blk.term.edges.length)
    | none => acc

private def postorderLoop (blocks : Array (Block VReg)) (n : Nat) :
    Nat → List (Label × List (Edge VReg)) → Array Bool → Array Label → Array Label
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, []) :: rest, vis, post =>
    postorderLoop blocks n fuel rest vis (post.push b)
  | fuel + 1, (b, e :: es) :: rest, vis, post =>
    let s := e.target
    if s < n then
      if !(vis[s]?.getD false) then
        let sEdges := match blocks[s]? with | some sb => sb.term.edges | none => []
        postorderLoop blocks n fuel ((s, sEdges) :: (b, es) :: rest) (vis.set! s true) post
      else
        postorderLoop blocks n fuel ((b, es) :: rest) vis post
    else
      postorderLoop blocks n fuel ((b, es) :: rest) vis post

private def fillRpoPos (order : Array Label) : Nat → Nat → Array Nat → Array Nat
  | 0, _, pos => pos
  | fuel + 1, i, pos =>
    if i < order.size then
      fillRpoPos order fuel (i + 1) (pos.set! (order.getD i 0) i)
    else pos

private def addPredEdges (n b : Nat) : List (Edge VReg) → Array (List Label) → Array (List Label)
  | [], preds => preds
  | e :: rest, preds =>
    let s := e.target
    let preds1 := if s < n then consAt preds s b else preds
    addPredEdges n b rest preds1

private def buildPredsRev (blocks : Array (Block VReg)) (n : Nat) :
    Nat → Array (List Label) → Array (List Label)
  | 0, preds => preds
  | b + 1, preds =>
    let edges := match blocks[b]? with | some blk => blk.term.edges | none => []
    buildPredsRev blocks n b (addPredEdges n b edges preds)

private def rpoAndPredsClean (blocks : Array (Block VReg)) :
    Array Label × Array Nat × Array (List Label) × Nat :=
  let n := blocks.size
  if n == 0 then (#[], #[], #[], 0)
  else
    let edgeCnt := countEdgesLoop blocks n 0 0
    let initEdges := match blocks[0]? with | some blk => blk.term.edges | none => []
    let post := postorderLoop blocks n (2 * n + edgeCnt + 2) [(0, initEdges)]
      ((Array.replicate n false).set! 0 true) #[]
    let order := post.reverse
    let rpoPos := fillRpoPos order order.size 0 (Array.replicate n n)
    let preds := buildPredsRev blocks n n (Array.replicate n [])
    (order, rpoPos, preds, edgeCnt)

private def chkIntersect (rpoPos idom : Array Nat) : Nat → Nat → Nat → Nat
  | 0, b1, _ => b1
  | fuel + 1, b1, b2 =>
    if b1 == b2 then b1
    else
      let p1 := rpoPos[b1]?.getD 0
      let p2 := rpoPos[b2]?.getD 0
      if p1 > p2 then chkIntersect rpoPos idom fuel (idom[b1]?.getD 0) b2
      else chkIntersect rpoPos idom fuel b1 (idom[b2]?.getD 0)

private def chkMergePreds (rpoPos idom : Array Nat) (n : Nat) : List Label → Nat → Nat
  | [], cur => cur
  | p :: rest, cur =>
    let ip := idom[p]?.getD n
    if ip < n then
      let nxt := if cur == n then p else chkIntersect rpoPos idom (2 * n + 2) cur p
      chkMergePreds rpoPos idom n rest nxt
    else chkMergePreds rpoPos idom n rest cur

private def chkPass (order rpoPos : Array Nat) (preds : Array (List Label)) (n : Nat) :
    Nat → Nat → Array Nat → Bool → Array Nat × Bool
  | 0, _, idom, chg => (idom, chg)
  | fuel + 1, idx, idom, chg =>
    if idx < order.size then
      let b := order.getD idx 0
      if b == 0 then chkPass order rpoPos preds n fuel (idx + 1) idom chg
      else
        let newIdom := chkMergePreds rpoPos idom n (preds[b]?.getD []) n
        if newIdom < n && newIdom != (idom[b]?.getD n) then
          chkPass order rpoPos preds n fuel (idx + 1) (idom.set! b newIdom) true
        else
          chkPass order rpoPos preds n fuel (idx + 1) idom chg
    else (idom, chg)

private def computeIdomLoop (order rpoPos : Array Nat) (preds : Array (List Label)) (n : Nat) :
    Nat → Array Nat → Array Nat
  | 0, idom => idom
  | fuel + 1, idom =>
    let (idom1, chg) := chkPass order rpoPos preds n order.size 0 idom false
    if !chg then idom1 else computeIdomLoop order rpoPos preds n fuel idom1

private def dominatesIdom (idom rpoPos : Array Nat) (h posH : Nat) : Nat → Nat → Bool
  | 0, cur => cur == h
  | fuel + 1, cur =>
    if cur == h then true
    else if cur == 0 || (rpoPos[cur]?.getD 0) ≤ posH then false
    else
      let p := idom[cur]?.getD 0
      if p == cur then false
      else dominatesIdom idom rpoPos h posH fuel p

private def markLoopDfs (preds : Array (List Label)) (curStamp : Nat) :
    Nat → List Label → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, stamp, depth => (stamp, depth)
  | _, [], stamp, depth => (stamp, depth)
  | fuel + 1, b :: rest, stamp, depth =>
    if (stamp[b]?.getD 0) != curStamp then
      let stamp1 := stamp.set! b curStamp
      let depth1 := addNatAt depth b 1
      let ps := preds[b]?.getD []
      markLoopDfs preds curStamp fuel (ps ++ rest) stamp1 depth1
    else
      markLoopDfs preds curStamp fuel rest stamp depth

private def loopDepthHeaders (idom rpoPos : Array Nat) (preds : Array (List Label))
    (n edgeCnt : Nat) :
    Nat → Nat → Array Nat → Array Bool → Array Nat → Array Nat × Array Bool
  | 0, _, depth, header, _ => (depth, header)
  | fuel + 1, h, depth, header, stamp =>
    let posH := rpoPos[h]?.getD 0
    let latches := (preds[h]?.getD []).filter fun b => dominatesIdom idom rpoPos h posH (n + 1) b
    if latches.isEmpty then
      loopDepthHeaders idom rpoPos preds n edgeCnt fuel (h + 1) depth header stamp
    else
      let curStamp := h + 1
      let header1 := header.set! h true
      let stamp1 := stamp.set! h curStamp
      let depth1 := addNatAt depth h 1
      let (stamp2, depth2) := markLoopDfs preds curStamp (edgeCnt + n + 4) latches stamp1 depth1
      loopDepthHeaders idom rpoPos preds n edgeCnt fuel (h + 1) depth2 header1 stamp2

private def loopDepthClean (order rpoPos : Array Nat) (preds : Array (List Label))
    (n edgeCnt : Nat) : Array Nat × Array Bool :=
  if n == 0 then (#[], #[])
  else
    let idom := computeIdomLoop order rpoPos preds n (n + 2) ((Array.replicate n n).set! 0 0)
    loopDepthHeaders idom rpoPos preds n edgeCnt n 0
      (Array.replicate n 0) (Array.replicate n false) (Array.replicate n 0)

/-! ## Fast Precomputed `gen`/`kill` Worklist Liveness (Dense Node `NSet`, Zero `Std.HashSet`) -/

private def checkEdgesArity (blocks : Array (Block VReg)) (b : Nat) :
    List (Edge VReg) → Except String Unit
  | [] => .ok ()
  | e :: rest =>
    match blocks[e.target]? with
    | none => .error s!"block {b}: edge to missing block {e.target}"
    | some s =>
      if e.args.length != s.params.length then .error s!"block {b}: edge arity mismatch"
      else checkEdgesArity blocks b rest

private def checkAllEdges (blocks : Array (Block VReg)) : Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | fuel + 1, b =>
    match blocks[b]? with
    | some blk =>
      match checkEdgesArity blocks b blk.term.edges with
      | .error e => .error e
      | .ok () => checkAllEdges blocks fuel (b + 1)
    | none => .ok ()

private def opsGenKill (vmap : VRegMap) (ops : List (Operand VReg))
    (gen kill : List Nat) : List Nat × List Nat :=
  let (g1, k1) := ops.foldl (init := (gen, kill)) fun (g, k) o =>
    if o.kind == .define then
      let u := vmap.get0 o.v
      if u != 0 then (nsetErase u g, nsetInsert u k) else (g, k)
    else (g, k)
  let g2 := ops.foldl (init := g1) fun g o =>
    if o.kind == .use then
      let u := vmap.get0 o.v
      if u != 0 then nsetInsert u g else g
    else g
  (g2, k1)

private def blockBodyGenKill (vmap : VRegMap) (body : Array (Inst VReg)) :
    Nat → List Nat → List Nat → List Nat × List Nat
  | 0, g, k => (g, k)
  | i + 1, g, k =>
    let ops := match body[i]? with | some inst => inst.operands | none => []
    let (g1, k1) := opsGenKill vmap ops g k
    blockBodyGenKill vmap body i g1 k1

private def precomputeGenKillLoop (vmap : VRegMap) (blocks : Array (Block VReg)) :
    Nat → Nat → Array (List Nat) → Array (List Nat) → Array (List Nat) →
    Array (List Nat) × Array (List Nat) × Array (List Nat)
  | 0, _, gens, kills, psets => (gens, kills, psets)
  | fuel + 1, b, gens, kills, psets =>
    match blocks[b]? with
    | some blk =>
      let (g0, k0) := opsGenKill vmap blk.term.operands [] []
      let (g1, k1) := blockBodyGenKill vmap blk.body blk.body.size g0 k0
      let ps := blk.params.foldl (init := []) fun acc p =>
        let u := vmap.get0 p
        if u != 0 then nsetInsert u acc else acc
      precomputeGenKillLoop vmap blocks fuel (b + 1) (gens.set! b g1) (kills.set! b k1) (psets.set! b ps)
    | none => (gens, kills, psets)

private def edgeLiveOutDense (vmap : VRegMap) (blocks : Array (Block VReg))
    (paramSets liveIn : Array (List Nat)) : List (Edge VReg) → List Nat → List Nat
  | [], out => out
  | e :: rest, out =>
    match blocks[e.target]? with
    | none => edgeLiveOutDense vmap blocks paramSets liveIn rest out
    | some s =>
      let sLive := liveIn[e.target]?.getD []
      let sParams := paramSets[e.target]?.getD []
      let out1 := nsetUnion out (nsetDiff sLive sParams)
      let out2 := (s.params.zip e.args).foldl (init := out1) fun acc (p, a) =>
        let up := vmap.get0 p
        if up != 0 && nsetMem up sLive then
          let ua := vmap.get0 a
          if ua != 0 then nsetInsert ua acc else acc
        else acc
      edgeLiveOutDense vmap blocks paramSets liveIn rest out2

private def markPredsDirtyIfProcessed (processed : Array Bool) :
    List Label → Array Bool → Bool → Array Bool × Bool
  | [], dirty, anyD => (dirty, anyD)
  | p :: rest, dirty, anyD =>
    if processed[p]?.getD false then
      markPredsDirtyIfProcessed processed rest (dirty.set! p true) true
    else
      markPredsDirtyIfProcessed processed rest dirty anyD

private def markPredsDirtyAll : List Label → Array Bool → Bool → Array Bool × Bool
  | [], dirty, anyD => (dirty, anyD)
  | p :: rest, dirty, _ =>
    markPredsDirtyAll rest (dirty.set! p true) true

private def livenessPass1 (vmap : VRegMap) (blocks : Array (Block VReg))
    (preds gens kills paramSets : Array (List Nat)) (post : Array Label) :
    Nat → Nat → Array (List Nat) → Array (List Nat) → Array Bool → Array Bool → Bool →
    Array (List Nat) × Array (List Nat) × Array Bool × Bool
  | 0, _, li, lo, _, dirty, anyD => (li, lo, dirty, anyD)
  | fuel + 1, idx, li, lo, proc, dirty, anyD =>
    if idx < post.size then
      let b := post.getD idx 0
      match blocks[b]? with
      | none => livenessPass1 vmap blocks preds gens kills paramSets post fuel (idx + 1) li lo proc dirty anyD
      | some blk =>
        let out := edgeLiveOutDense vmap blocks paramSets li blk.term.edges []
        let top := nsetUnion (gens[b]?.getD []) (nsetDiff out (kills[b]?.getD []))
        let proc1 := proc.set! b true
        let (dirty1, anyD1) :=
          if !top.isEmpty then markPredsDirtyIfProcessed proc1 (preds[b]?.getD []) dirty anyD
          else (dirty, anyD)
        livenessPass1 vmap blocks preds gens kills paramSets post fuel (idx + 1)
          (li.set! b top) (lo.set! b out) proc1 dirty1 anyD1
    else (li, lo, dirty, anyD)

private def livenessDirtyPass (vmap : VRegMap) (blocks : Array (Block VReg))
    (preds gens kills paramSets : Array (List Nat)) (post : Array Label) :
    Nat → Nat → Array (List Nat) → Array (List Nat) → Array Bool → Bool →
    Array (List Nat) × Array (List Nat) × Array Bool × Bool
  | 0, _, li, lo, dirty, anyD => (li, lo, dirty, anyD)
  | fuel + 1, idx, li, lo, dirty, anyD =>
    if idx < post.size then
      let b := post.getD idx 0
      if !(dirty[b]?.getD false) then
        livenessDirtyPass vmap blocks preds gens kills paramSets post fuel (idx + 1) li lo dirty anyD
      else
        let dirty0 := dirty.set! b false
        match blocks[b]? with
        | none => livenessDirtyPass vmap blocks preds gens kills paramSets post fuel (idx + 1) li lo dirty0 anyD
        | some blk =>
          let out := edgeLiveOutDense vmap blocks paramSets li blk.term.edges []
          let top := nsetUnion (gens[b]?.getD []) (nsetDiff out (kills[b]?.getD []))
          let oldLen := (li[b]?.getD []).length
          let (dirty1, anyD1) :=
            if top.length != oldLen then markPredsDirtyAll (preds[b]?.getD []) dirty0 anyD
            else (dirty0, anyD)
          livenessDirtyPass vmap blocks preds gens kills paramSets post fuel (idx + 1)
            (li.set! b top) (lo.set! b out) dirty1 anyD1
    else (li, lo, dirty, anyD)

private def livenessDirtyIter (vmap : VRegMap) (blocks : Array (Block VReg))
    (preds gens kills paramSets : Array (List Nat)) (post : Array Label) :
    Nat → Array (List Nat) → Array (List Nat) → Array Bool →
    Array (List Nat) × Array (List Nat)
  | 0, li, lo, _ => (li, lo)
  | fuel + 1, li, lo, dirty =>
    let (li1, lo1, dirty1, anyD) :=
      livenessDirtyPass vmap blocks preds gens kills paramSets post post.size 0 li lo dirty false
    if !anyD then (li1, lo1) else livenessDirtyIter vmap blocks preds gens kills paramSets post fuel li1 lo1 dirty1

private def exactLivenessDense (vmap : VRegMap) (f : Func VReg) (order : Array Label)
    (preds : Array (List Label)) : Except String (Array (List Nat) × Array (List Nat)) :=
  match checkAllEdges f.blocks f.blocks.size 0 with
  | .error e => .error e
  | .ok () =>
    let n := f.blocks.size
    let (gens, kills, psets) := precomputeGenKillLoop vmap f.blocks n 0
      (Array.replicate n []) (Array.replicate n []) (Array.replicate n [])
    let post := order.reverse
    let (li1, lo1, dirty1, anyD1) := livenessPass1 vmap f.blocks preds gens kills psets post post.size 0
      (Array.replicate n []) (Array.replicate n []) (Array.replicate n false) (Array.replicate n false) false
    if !anyD1 then .ok (li1, lo1)
    else .ok (livenessDirtyIter vmap f.blocks preds gens kills psets post (n + 2) li1 lo1 dirty1)

/-! ## Block-Local `lastUse` & `nextUse` (Eliminates Per-Block `usePositions` HashMaps) -/

private def addUsesLast (vmap : VRegMap) (pos : Nat) :
    List (Operand VReg) → List (Nat × Nat) → List (Nat × Nat)
  | [], lu => lu
  | o :: rest, lu =>
    let lu1 :=
      if o.kind == .use then
        let u := vmap.get0 o.v
        if u != 0 then assocSetMax u pos lu else lu
      else lu
    addUsesLast vmap pos rest lu1

private def addVRegsLast (vmap : VRegMap) (pos : Nat) :
    List VReg → List (Nat × Nat) → List (Nat × Nat)
  | [], lu => lu
  | v :: rest, lu =>
    let u := vmap.get0 v
    let lu1 := if u != 0 then assocSetMax u pos lu else lu
    addVRegsLast vmap pos rest lu1

private def computeLastUseBody (vmap : VRegMap) (body : Array (Inst VReg)) :
    Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, lu => lu
  | i + 1, lu =>
    let ops := match body[i]? with | some inst => inst.operands | none => []
    computeLastUseBody vmap body i (addUsesLast vmap i ops lu)

private def computeBlockLastUse (vmap : VRegMap) (blk : Block VReg) : List (Nat × Nat) :=
  let nb := blk.body.size
  let lu0 := addVRegsLast vmap nb blk.term.edgeUses []
  let lu1 := addUsesLast vmap nb blk.term.operands lu0
  computeLastUseBody vmap blk.body nb lu1

private def nextUseInBlock (blk : Block VReg) (v : VReg) (i : Nat) : Nat → Nat → Nat
  | 0, _ => blk.body.size + 1 - i + 64
  | fuel + 1, j =>
    match blk.body[j]? with
    | some inst =>
      if inst.operands.any (fun o => o.kind == .use && o.v == v) then j - i
      else nextUseInBlock blk v i fuel (j + 1)
    | none =>
      let nb := blk.body.size
      if j == nb then
        if blk.term.operands.any (fun o => o.kind == .use && o.v == v) || blk.term.edgeUses.contains v then
          j - i
        else nb + 1 - i + 64
      else nb + 1 - i + 64

@[inline] private def nextUseClean (blk : Block VReg) (v : VReg) (i : Nat) : Nat :=
  nextUseInBlock blk v i (blk.body.size + 1 - i) (i + 1)

@[inline] private def liveAfterClean (liveOutB : List Nat) (lastUse : List (Nat × Nat))
    (i u : Nat) : Bool :=
  if nsetMem u liveOutB then true else assocGt u i lastUse

/-! ## Lightweight Register State (`RegSt`, Zero `Std.HashMap` / Zero `Std.HashSet`) -/

private structure RegSt where
  occ  : Array (Option Nat) := Array.replicate 16 none
  home : List Nat := []
  deriving Inhabited

@[inline] private def RegSt.get (s : RegSt) (r : IxCC.X86.GPR) : Option Nat :=
  (s.occ[ix r]?).join

@[inline] private def RegSt.isFree (s : RegSt) (r : IxCC.X86.GPR) : Bool :=
  (s.get r).isNone

private def findRegInOcc (occ : Array (Option Nat)) (u : Nat) : Nat → Nat → Option IxCC.X86.GPR
  | 0, _ => none
  | fuel + 1, k =>
    match occ[k]? with
    | some (some w) => if w == u then some (gprOfIdx k) else findRegInOcc occ u fuel (k + 1)
    | some none => findRegInOcc occ u fuel (k + 1)
    | none => none

@[inline] private def RegSt.regOf (s : RegSt) (u : Nat) : Option IxCC.X86.GPR :=
  findRegInOcc s.occ u 16 0

private def clearNodeInOcc (occ : Array (Option Nat)) (u : Nat) : Nat → Nat → Array (Option Nat)
  | 0, _ => occ
  | fuel + 1, k =>
    match occ[k]? with
    | some (some w) => if w == u then occ.set! k none else clearNodeInOcc occ u fuel (k + 1)
    | some none => clearNodeInOcc occ u fuel (k + 1)
    | none => occ

private def RegSt.put (s : RegSt) (u : Nat) (r : IxCC.X86.GPR) : RegSt :=
  let { occ, home } := s
  let occ1 := clearNodeInOcc occ u 16 0
  { occ := occ1.set! (ix r) (some u), home }

private def RegSt.restrict (s : RegSt) (keep : Nat → Bool) : RegSt :=
  let { occ, home } := s
  { occ := occ.map fun o => o.filter keep
    home := home.filter keep }

private def occContainsNode (occ : Array (Option Nat)) (u : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    match occ[k]? with
    | some (some w) => if w == u then true else occContainsNode occ u fuel (k + 1)
    | some none => occContainsNode occ u fuel (k + 1)
    | none => false

/-! ## Part 1: Fast Interference Graph Construction (`buildGraphClean`) -/

private structure MoveEdge where
  u      : Nat
  v      : Nat
  weight : Nat
  deriving Inhabited

private structure DeferInfo where
  block    : Label
  defPos   : Nat
  splitPos : Nat
  color    : Nat
  deriving Inhabited

private structure CGraph where
  numColors    : Nat
  allMask      : UInt16
  allowRbp     : Bool
  order        : Array Label
  preds        : Array (List Label)
  depth        : Array Nat
  header       : Array Bool
  liveIn       : Array (List Nat)
  liveOut      : Array (List Nat)
  vregs        : Array VReg
  vmap         : VRegMap
  numNodes     : Nat
  inArgIdx     : Array (Option Nat)
  preMask      : Array UInt16
  adjList      : Array (Array Nat)
  adjSet       : U64Set
  extraFullAdj : U64Set
  weight       : Array Nat
  mustReg      : Array Bool
  crossCall    : Array Bool
  callClobMask : Array UInt16
  moves        : Array MoveEdge
  deferOf      : Array (Option DeferInfo)
  deriving Inhabited

@[inline] private def CGraph.interferesFull (g : CGraph) (u v : Nat) : Bool :=
  if u == v then true
  else if isPrecoloredK g.numColors u then
    if isPrecoloredK g.numColors v then true
    else ((g.preMask[v]?.getD 0) &&& colorBit u) != 0
  else if isPrecoloredK g.numColors v then
    ((g.preMask[u]?.getD 0) &&& colorBit v) != 0
  else
    let k := edgeKey u v
    g.adjSet.contains k || g.extraFullAdj.contains k

private def addVRegDense (numColors : Nat) (vregs : Array VReg) (dense : Array Nat)
    (sparse : IxCC.Src.NatMap Nat) (v : VReg) :
    Array VReg × Array Nat × IxCC.Src.NatMap Nat :=
  if v < dense.size then
    if dense.getD v 0 != 0 then (vregs, dense, sparse)
    else
      let id := numColors + vregs.size
      (vregs.push v, dense.set! v id, sparse)
  else if dense.isEmpty then
    if sparse.contains v then (vregs, dense, sparse)
    else
      let id := numColors + vregs.size
      (vregs.push v, dense, sparse.insert v id)
  else (vregs, dense, sparse)

private def addVRegsList (numColors : Nat) :
    List VReg → Array VReg → Array Nat → IxCC.Src.NatMap Nat →
    Array VReg × Array Nat × IxCC.Src.NatMap Nat
  | [], vs, dn, sp => (vs, dn, sp)
  | v :: rest, vs, dn, sp =>
    let (vs1, dn1, sp1) := addVRegDense numColors vs dn sp v
    addVRegsList numColors rest vs1 dn1 sp1

private def collectOpsVRegs (env : Xl.Env) (numColors b i : Nat) (isCall : Bool) :
    List (Operand VReg) → Array (Option VReg) → Array VReg → Array Nat → IxCC.Src.NatMap Nat →
    Except String (Array VReg × Array Nat × IxCC.Src.NatMap Nat)
  | [], _, vs, dn, sp => .ok (vs, dn, sp)
  | o :: rest, fixedSeen, vs, dn, sp =>
    let (vs1, dn1, sp1) := addVRegDense numColors vs dn sp o.v
    match o.con with
    | .stack =>
      if o.kind == .define then .error s!"block {b} instruction {i}: stack definition"
      else if !isCall then .error s!"block {b} instruction {i}: stack operand outside call"
      else collectOpsVRegs env numColors b i isCall rest fixedSeen vs1 dn1 sp1
    | .fixed r =>
      if Xl.reserved r || (!env.allowRbp && r == .rbp) then
        .error s!"block {b} instruction {i}: reserved fixed register {gprName r}"
      else if o.kind == .use then
        let ri := ix r
        match fixedSeen[ri]?.join with
        | some w =>
          if w != o.v then .error s!"block {b} instruction {i}: two values fixed to {gprName r}"
          else collectOpsVRegs env numColors b i isCall rest fixedSeen vs1 dn1 sp1
        | none =>
          collectOpsVRegs env numColors b i isCall rest (fixedSeen.set! ri (some o.v)) vs1 dn1 sp1
      else collectOpsVRegs env numColors b i isCall rest fixedSeen vs1 dn1 sp1
    | _ => collectOpsVRegs env numColors b i isCall rest fixedSeen vs1 dn1 sp1

private def collectBlockInstsVRegs (env : Xl.Env) (numColors b : Nat) (blk : Block VReg) :
    Nat → Nat → Array VReg → Array Nat → IxCC.Src.NatMap Nat →
    Except String (Array VReg × Array Nat × IxCC.Src.NatMap Nat)
  | 0, _, vs, dn, sp => .ok (vs, dn, sp)
  | fuel + 1, i, vs, dn, sp =>
    let ops := opsAt blk i
    let isCall := match blk.body[i]? with | some (.call ..) => true | _ => false
    match collectOpsVRegs env numColors b i isCall ops (Array.replicate 16 none) vs dn sp with
    | .error e => .error e
    | .ok (vs1, dn1, sp1) => collectBlockInstsVRegs env numColors b blk fuel (i + 1) vs1 dn1 sp1

private def collectEdgeArgsVRegs (numColors : Nat) :
    List (Edge VReg) → Array VReg → Array Nat → IxCC.Src.NatMap Nat →
    Array VReg × Array Nat × IxCC.Src.NatMap Nat
  | [], vs, dn, sp => (vs, dn, sp)
  | e :: rest, vs, dn, sp =>
    let (vs1, dn1, sp1) := addVRegsList numColors e.args vs dn sp
    collectEdgeArgsVRegs numColors rest vs1 dn1 sp1

private def collectBlocksVRegs (env : Xl.Env) (numColors : Nat) (blocks : Array (Block VReg)) :
    Nat → Nat → Array VReg → Array Nat → IxCC.Src.NatMap Nat →
    Except String (Array VReg × Array Nat × IxCC.Src.NatMap Nat)
  | 0, _, vs, dn, sp => .ok (vs, dn, sp)
  | fuel + 1, b, vs, dn, sp =>
    match blocks[b]? with
    | some blk =>
      let (vs1, dn1, sp1) := addVRegsList numColors blk.params vs dn sp
      match collectBlockInstsVRegs env numColors b blk (blk.body.size + 1) 0 vs1 dn1 sp1 with
      | .error e => .error e
      | .ok (vs2, dn2, sp2) =>
        let (vs3, dn3, sp3) := collectEdgeArgsVRegs numColors blk.term.edges vs2 dn2 sp2
        collectBlocksVRegs env numColors blocks fuel (b + 1) vs3 dn3 sp3
    | none => .ok (vs, dn, sp)

private def collectVRegsClean (env : Xl.Env) (f : Func VReg) (enforceBudget : Bool) :
    Except String (Array VReg × VRegMap) :=
  let numColors := numColorsOf env.allowRbp
  let maxVR := maxVRegFunc f
  let dense0 : Array Nat := if maxVR < 65536 then Array.replicate (maxVR + 1) 0 else #[]
  let (vs0, dn0, sp0) := addVRegsList numColors f.params #[] dense0 .leaf
  match collectBlocksVRegs env numColors f.blocks f.blocks.size 0 vs0 dn0 sp0 with
  | .error e => .error e
  | .ok (vs, dn, sp) =>
    if enforceBudget && vs.size > maxVRegs then
      .error s!"graph-coloring budget exceeded ({vs.size} > {maxVRegs})"
    else .ok (vs, { dense := dn, sparse := sp })

private def checkMaxLive (liveIn liveOut : Array (List Nat)) (order : Array Label) :
    Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | fuel + 1, idx =>
    if idx < order.size then
      let b := order.getD idx 0
      let m := max (liveIn[b]?.getD []).length (liveOut[b]?.getD []).length
      if m > maxLive then .error s!"graph-coloring live-set budget exceeded ({m} > {maxLive})"
      else checkMaxLive liveIn liveOut order fuel (idx + 1)
    else .ok ()

private def fixedCallUseMask (allowRbp : Bool) (uSkip : Nat) (vmap : VRegMap) :
    List (Operand VReg) → UInt16 → UInt16
  | [], m => m
  | o :: rest, m =>
    let m1 :=
      if o.kind == .use && vmap.get0 o.v != uSkip then
        match o.con with
        | .fixed r => match gprToColorIn allowRbp r with | some c => m ||| colorBit c | none => m
        | _ => m
      else m
    fixedCallUseMask allowRbp uSkip vmap rest m1

private def fixedCallDefMask (allowRbp : Bool) : List (Operand VReg) → UInt16 → UInt16
  | [], m => m
  | o :: rest, m =>
    let m1 :=
      if o.kind == .define then
        match o.con with
        | .fixed r => match gprToColorIn allowRbp r with | some c => m ||| colorBit c | none => m
        | _ => m
      else m
    fixedCallDefMask allowRbp rest m1

private def prepassCallLive (allowRbp : Bool) (vmap : VRegMap) (ops : List (Operand VReg))
    (baseMask : UInt16) :
    List Nat → Array Bool → Array UInt16 → Array Bool × Array UInt16
  | [], cc, cm => (cc, cm)
  | u :: rest, cc, cm =>
    let m := fixedCallUseMask allowRbp u vmap ops baseMask
    prepassCallLive allowRbp vmap ops baseMask rest (cc.set! u true) (setOrU16 cm u m)

private def prepassCallsWalk (env : Xl.Env) (vmap : VRegMap) (blk : Block VReg) :
    Nat → List Nat → Array Bool → Array UInt16 → Array Bool × Array UInt16
  | 0, _, cc, cm => (cc, cm)
  | i + 1, live, cc, cm =>
    let ops := opsAt blk i
    let live1 := ops.foldl (init := live) fun s o =>
      if o.kind == .define then let u := vmap.get0 o.v; if u != 0 then nsetErase u s else s else s
    let (cc1, cm1) :=
      if !blk.cold then
        match blk.body[i]? with
        | some (.call gId ..) =>
          let baseMask := fixedCallDefMask env.allowRbp ops (regsMaskIn env.allowRbp (env.clobbers gId))
          prepassCallLive env.allowRbp vmap ops baseMask live1 cc cm
        | _ => (cc, cm)
      else (cc, cm)
    let live2 := ops.foldl (init := live1) fun s o =>
      if o.kind == .use then let u := vmap.get0 o.v; if u != 0 then nsetInsert u s else s else s
    prepassCallsWalk env vmap blk i live2 cc1 cm1

private def prepassOpWeights (vmap : VRegMap) (cold : Bool) (db : Nat) (tiedUses : List Nat) :
    List (Operand VReg) → Nat → Array Nat → Array Bool → Array Nat × Array Bool
  | [], _, wt, mr => (wt, mr)
  | o :: rest, j, wt, mr =>
    let u := vmap.get0 o.v
    if u == 0 then prepassOpWeights vmap cold db tiedUses rest (j + 1) wt mr
    else
      let isTiedUse := o.kind == .use && tiedUses.contains j
      let effOp := if isTiedUse && o.con == .any then { o with con := .reg } else o
      let w := if cold then max 1 (spillWeight 0 effOp / 8) else spillWeight db effOp
      let wt1 := addNatAt wt u w
      let mr1 :=
        if !cold then
          match effOp.con with
          | .reg | .fixed _ => mr.set! u true
          | _ => mr
        else mr
      prepassOpWeights vmap cold db tiedUses rest (j + 1) wt1 mr1

private def prepassBlockInstWeights (vmap : VRegMap) (blk : Block VReg) (db : Nat) :
    Nat → Nat → Array Nat → Array Bool → Array Nat × Array Bool
  | 0, _, wt, mr => (wt, mr)
  | fuel + 1, i, wt, mr =>
    let ops := opsAt blk i
    let tiedUses := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
    let (wt1, mr1) := prepassOpWeights vmap blk.cold db tiedUses ops 0 wt mr
    prepassBlockInstWeights vmap blk db fuel (i + 1) wt1 mr1

private def prepassEdgeParams (vmap : VRegMap) (sLive : List Nat) (ew : Nat) :
    List VReg → List VReg → Array Nat → Array Nat
  | p :: ps, a :: as, wt =>
    let up := vmap.get0 p
    let wt1 :=
      if up != 0 && nsetMem up sLive then
        let w1 := addNatAt wt up ew
        let ua := vmap.get0 a
        if ua != 0 then addNatAt w1 ua ew else w1
      else wt
    prepassEdgeParams vmap sLive ew ps as wt1
  | _, _, wt => wt

private def prepassEdgeWeights (f : Func VReg) (depth : Array Nat) (liveIn : Array (List Nat))
    (vmap : VRegMap) (cold : Bool) (db : Nat) :
    List (Edge VReg) → Array Nat → Array Nat
  | [], wt => wt
  | e :: rest, wt =>
    let wt1 :=
      match f.blocks[e.target]? with
      | none => wt
      | some s =>
        let ew := moveWeightIn (cold || s.cold) (min db (depth[e.target]?.getD 0)) 1000
        prepassEdgeParams vmap (liveIn[e.target]?.getD []) ew s.params e.args wt
    prepassEdgeWeights f depth liveIn vmap cold db rest wt1

private def prepassBlocksLoop (env : Xl.Env) (f : Func VReg) (depth : Array Nat)
    (liveIn liveOut : Array (List Nat)) (vmap : VRegMap) (order : Array Label) :
    Nat → Nat → Array Bool → Array UInt16 → Array Nat → Array Bool →
    Array Bool × Array UInt16 × Array Nat × Array Bool
  | 0, _, cc, cm, wt, mr => (cc, cm, wt, mr)
  | fuel + 1, idx, cc, cm, wt, mr =>
    if idx < order.size then
      let b := order.getD idx 0
      match f.blocks[b]? with
      | none => prepassBlocksLoop env f depth liveIn liveOut vmap order fuel (idx + 1) cc cm wt mr
      | some blk =>
        let nb := blk.body.size
        let db := depth[b]?.getD 0
        let live0 := blk.term.operands.foldl (init := liveOut[b]?.getD []) fun s o =>
          if o.kind == .define then let u := vmap.get0 o.v; if u != 0 then nsetErase u s else s else s
        let live1 := blk.term.operands.foldl (init := live0) fun s o =>
          if o.kind == .use then let u := vmap.get0 o.v; if u != 0 then nsetInsert u s else s else s
        let (cc1, cm1) := prepassCallsWalk env vmap blk nb live1 cc cm
        let (wt1, mr1) := prepassBlockInstWeights vmap blk db (nb + 1) 0 wt mr
        let wt2 := prepassEdgeWeights f depth liveIn vmap blk.cold db blk.term.edges wt1
        prepassBlocksLoop env f depth liveIn liveOut vmap order fuel (idx + 1) cc1 cm1 wt2 mr1
    else (cc, cm, wt, mr)

private def boostMustRegLoop (mustReg : Array Bool) : Nat → Nat → Array Nat → Array Nat
  | 0, _, wt => wt
  | fuel + 1, u, wt =>
    let w := max 1 (wt[u]?.getD 0)
    let w' := if mustReg[u]?.getD false then w * 2 else w
    boostMustRegLoop mustReg fuel (u + 1) (wt.set! u w')

private def findDeferSplitPos (env : Xl.Env) (blk : Block VReg) (canCrossTerm : Bool)
    (x : VReg) (rFix : IxCC.X86.GPR) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j =>
    let clobbers : Bool :=
      match blk.body[j]? with
      | some (.call g args rets) =>
        (env.clobbers g).contains rFix ||
          (Inst.call g args rets).operands.any fun o =>
            match o.con with | .fixed r => r == rFix && (o.kind == .define || o.v != x) | _ => false
      | some inst =>
        inst.operands.any fun o =>
          match o.con with | .fixed r => r == rFix && (o.kind == .define || o.v != x) | _ => false
      | none =>
        !canCrossTerm ||
          blk.term.operands.any fun o =>
            match o.con with | .fixed r => r == rFix && (o.kind == .define || o.v != x) | _ => false
    if clobbers then j else findDeferSplitPos env blk canCrossTerm x rFix fuel (j + 1)

private def pushParkedRange (u cFix : Nat) :
    Nat → Nat → Array (List (Nat × Nat)) → Array (List (Nat × Nat))
  | 0, _, pb => pb
  | fuel + 1, j, pb =>
    pushParkedRange u cFix fuel (j + 1) (consAt pb j (u, cFix))

private def computeDefersRets (env : Xl.Env) (preds : Array (List Label))
    (liveIn : Array (List Nat)) (vmap : VRegMap) (callClobMask : Array UInt16)
    (blk : Block VReg) (b i : Nat) :
    List VReg → Nat → Array (Option DeferInfo) → Array (List (Nat × Nat)) → Bool →
    Array (Option DeferInfo) × Array (List (Nat × Nat)) × Bool
  | [], _, deferOf, pb, hasD => (deferOf, pb, hasD)
  | x :: rest, idx, deferOf, pb, hasD =>
    let u := vmap.get0 x
    let (d1, p1, h1) :=
      match IxCC.Lir.Conv.resultRegs[idx]? with
      | some rFix =>
        if u == 0 then (deferOf, pb, hasD)
        else match gprToColorIn env.allowRbp rFix with
          | none => (deferOf, pb, hasD)
          | some cFix =>
            if ((callClobMask[u]?.getD 0) &&& colorBit cFix) == 0 then (deferOf, pb, hasD)
            else
              let canCrossTerm := blk.term.edges.all fun e =>
                !(nsetMem u (liveIn[e.target]?.getD [])) ||
                  ((preds[e.target]?.map (·.length)).getD 0 == 1)
              let nb := blk.body.size
              let splitPos := findDeferSplitPos env blk canCrossTerm x rFix (nb + 1 - (i + 1)) (i + 1)
              if splitPos > i + 1 then
                let hi := min splitPos (nb + 1)
                let pb0 := if pb.isEmpty then Array.replicate (nb + 1) [] else pb
                (deferOf.set! u (some { block := b, defPos := i, splitPos, color := cFix }),
                 pushParkedRange u cFix (hi - (i + 1)) (i + 1) pb0, true)
              else (deferOf, pb, hasD)
      | none => (deferOf, pb, hasD)
    computeDefersRets env preds liveIn vmap callClobMask blk b i rest (idx + 1) d1 p1 h1

private def computeDefersInsts (env : Xl.Env) (preds : Array (List Label))
    (liveIn : Array (List Nat)) (vmap : VRegMap) (callClobMask : Array UInt16)
    (blk : Block VReg) (b : Nat) :
    Nat → Nat → Array (Option DeferInfo) → Array (List (Nat × Nat)) → Bool →
    Array (Option DeferInfo) × Array (List (Nat × Nat)) × Bool
  | 0, _, d, pb, hasD => (d, pb, hasD)
  | fuel + 1, i, d, pb, hasD =>
    match blk.body[i]? with
    | some (.call _ _ rets) =>
      let (d1, pb1, h1) := computeDefersRets env preds liveIn vmap callClobMask blk b i rets 0 d pb hasD
      computeDefersInsts env preds liveIn vmap callClobMask blk b fuel (i + 1) d1 pb1 h1
    | _ => computeDefersInsts env preds liveIn vmap callClobMask blk b fuel (i + 1) d pb hasD

private def computeDefersBlocks (env : Xl.Env) (f : Func VReg) (preds : Array (List Label))
    (liveIn : Array (List Nat)) (vmap : VRegMap) (callClobMask : Array UInt16) :
    Nat → Nat → Array (Option DeferInfo) → Array (Array (List (Nat × Nat))) →
    Array (Option DeferInfo) × Array (Array (List (Nat × Nat)))
  | 0, _, d, p => (d, p)
  | fuel + 1, b, d, p =>
    match f.blocks[b]? with
    | none => (d, p)
    | some blk =>
      let (d1, pb1, hasD) := computeDefersInsts env preds liveIn vmap callClobMask blk b blk.body.size 0 d #[] false
      let p1 := if hasD then p.set! b pb1 else p
      computeDefersBlocks env f preds liveIn vmap callClobMask fuel (b + 1) d1 p1

@[inline] private def isHomeActiveClean (deferOf : Array (Option DeferInfo)) (b pos u : Nat) : Bool :=
  match deferOf[u]?.join with
  | some d => !(d.block == b && d.defPos ≤ pos && pos < d.splitPos)
  | none => true

private structure IGSt where
  preMask      : Array UInt16
  adjList      : Array (Array Nat)
  adjSet       : U64Set
  extraFullAdj : U64Set
  moveWeights  : U64NatMap

private def igAddPre (numColors : Nat) (st : IGSt) (u c : Nat) : IGSt :=
  if u ≥ numColors && c < numColors then
    let { preMask, adjList, adjSet, extraFullAdj, moveWeights } := st
    { preMask := setOrU16 preMask u (colorBit c), adjList, adjSet, extraFullAdj, moveWeights }
  else st

private def igAddPreMask (numColors : Nat) (st : IGSt) (u : Nat) (m : UInt16) : IGSt :=
  if u ≥ numColors then
    let { preMask, adjList, adjSet, extraFullAdj, moveWeights } := st
    { preMask := setOrU16 preMask u m, adjList, adjSet, extraFullAdj, moveWeights }
  else st

private def igAddExtra (numColors : Nat) (st : IGSt) (u v : Nat) : IGSt :=
  if u == v || u < numColors || v < numColors then st
  else
    let k := edgeKey u v
    if st.adjSet.contains k then st
    else
      let { preMask, adjList, adjSet, extraFullAdj, moveWeights } := st
      { preMask, adjList, adjSet, extraFullAdj := extraFullAdj.insert k, moveWeights }

private def igAddEdge (numColors : Nat) (st : IGSt) (u v : Nat) : IGSt :=
  if u == v || u < numColors || v < numColors then st
  else
    let k := edgeKey u v
    let { preMask, adjList, adjSet, extraFullAdj, moveWeights } := st
    let (adjSet1, added) := adjSet.insertNew k
    if !added then { preMask, adjList, adjSet := adjSet1, extraFullAdj, moveWeights }
    else
      let adjList1 := pushAt (pushAt adjList u v) v u
      { preMask, adjList := adjList1, adjSet := adjSet1, extraFullAdj, moveWeights }

private def igAddMove (numColors : Nat) (st : IGSt) (u v w : Nat) : IGSt :=
  if u == v || (isPrecoloredK numColors u && isPrecoloredK numColors v) then st
  else
    let k := edgeKey u v
    let { preMask, adjList, adjSet, extraFullAdj, moveWeights } := st
    { preMask, adjList, adjSet, extraFullAdj, moveWeights := moveWeights.addWeight k w }

private def igAddPairsList (numColors : Nat) (u : Nat) : List Nat → IGSt → IGSt
  | [], st => st
  | v :: rest, st => igAddPairsList numColors u rest (igAddEdge numColors st u v)

private def igAddCliqueList (numColors : Nat) : List Nat → IGSt → Except String IGSt
  | [], st => .ok st
  | u :: rest, st =>
    let st1 := igAddPairsList numColors u rest st
    if st1.adjSet.size > maxEdges then .error s!"graph-coloring edge budget exceeded ({st1.adjSet.size})"
    else igAddCliqueList numColors rest st1

private def igDefInterfOne (allowRbp : Bool) (numColors b i db : Nat) (cold isCall blockHasDefer : Bool)
    (deferOf : Array (Option DeferInfo)) (opsA : Array (Operand VReg))
    (vmap : VRegMap) (live : List Nat)
    (defNodes useNodes : Array (Operand VReg × Nat)) (activeAfter deferredAfter : Array Nat)
    (di : Nat) (st : IGSt) : IGSt :=
  match defNodes[di]? with
  | none => st
  | some (od, ud) =>
    let activeD := !blockHasDefer || isHomeActiveClean deferOf b i ud
    let st1 :=
      if blockHasDefer then
        let s1 := (List.range (defNodes.size - (di + 1))).foldl (init := st) fun acc off =>
          match defNodes[di + 1 + off]? with
          | some (_, ud2) =>
            if !activeD || !isHomeActiveClean deferOf b i ud2 then igAddExtra numColors acc ud ud2 else acc
          | none => acc
        let s2 := deferredAfter.foldl (init := s1) fun acc ua =>
          if ua != ud then igAddExtra numColors acc ud ua else acc
        let s3 :=
          if !activeD then activeAfter.foldl (init := s2) fun acc ua =>
            if ua != ud then igAddExtra numColors acc ud ua else acc
          else s2
        if od.pos == .early then
          useNodes.foldl (init := s3) fun acc (_, uu) =>
            if uu != ud && (!activeD || !isHomeActiveClean deferOf b i uu) then
              igAddExtra numColors acc ud uu
            else acc
        else s3
      else st
    let st2 :=
      if activeD then
        let s1 := (List.range (defNodes.size - (di + 1))).foldl (init := st1) fun acc off =>
          match defNodes[di + 1 + off]? with
          | some (_, ud2) =>
            if !blockHasDefer || isHomeActiveClean deferOf b i ud2 then igAddEdge numColors acc ud ud2 else acc
          | none => acc
        let s2 := activeAfter.foldl (init := s1) fun acc ua =>
          if ua != ud then igAddEdge numColors acc ud ua else acc
        if od.pos == .early then
          useNodes.foldl (init := s2) fun acc (_, uu) =>
            if uu != ud && (!blockHasDefer || isHomeActiveClean deferOf b i uu) then
              igAddEdge numColors acc ud uu
            else acc
        else s2
      else st1
    match od.con with
    | .fixed r =>
      match gprToColorIn allowRbp r with
      | none => st2
      | some c =>
        let s1 :=
          if !(cold && isCall) then
            activeAfter.foldl (init := st2) fun acc ua =>
              if ua != ud then igAddPre numColors acc ua c else acc
          else st2
        if activeD then igAddMove numColors s1 ud c (moveWeightIn cold db 2800) else s1
    | .reuse idx =>
      match opsA[idx]? with
      | none => st2
      | some uo =>
        let uu := vmap.get0 uo.v
        if uu != 0 && !nsetMem uu live && activeD && (!blockHasDefer || isHomeActiveClean deferOf b i uu) then
          igAddMove numColors st2 ud uu (moveWeightIn cold db 2500)
        else st2
    | _ => st2

private def igUseInterfOne (allowRbp : Bool) (numColors b i db : Nat) (cold isCall blockHasDefer : Bool)
    (deferOf : Array (Option DeferInfo)) (defNodes useNodes : Array (Operand VReg × Nat))
    (liveAcross : Array Nat) (st : IGSt) (ou : Operand VReg) (uu : Nat) : IGSt :=
  let activeU := !blockHasDefer || isHomeActiveClean deferOf b i uu
  let st1 :=
    if ou.pos == .late then
      defNodes.foldl (init := st) fun acc (_, ud) =>
        if ud != uu then
          if activeU && (!blockHasDefer || isHomeActiveClean deferOf b i ud) then
            igAddEdge numColors acc uu ud
          else igAddExtra numColors acc uu ud
        else acc
    else st
  match ou.con with
  | .fixed r =>
    match gprToColorIn allowRbp r with
    | none => st1
    | some c =>
      let s1 := if activeU then igAddMove numColors st1 uu c (moveWeightIn cold db 2800) else st1
      if !(cold && isCall) then
        let s2 := liveAcross.foldl (init := s1) fun acc ua =>
          if ua != uu then igAddPre numColors acc ua c else acc
        let s3 := useNodes.foldl (init := s2) fun acc (_, uu2) =>
          if uu2 != uu && (!blockHasDefer || isHomeActiveClean deferOf b i uu2) then
            igAddPre numColors acc uu2 c
          else acc
        defNodes.foldl (init := s3) fun acc (od, ud) =>
          if od.pos == .early && ud != uu && (!blockHasDefer || isHomeActiveClean deferOf b i ud) then
            igAddPre numColors acc ud c
          else acc
      else s1
  | _ => st1

private def igDefInterfLoop (allowRbp : Bool) (numColors b i db : Nat) (cold isCall blockHasDefer : Bool)
    (deferOf : Array (Option DeferInfo)) (opsA : Array (Operand VReg))
    (vmap : VRegMap) (live : List Nat)
    (defNodes useNodes : Array (Operand VReg × Nat)) (activeAfter deferredAfter : Array Nat) :
    Nat → Nat → IGSt → IGSt
  | 0, _, st => st
  | fuel + 1, di, st =>
    let st1 := igDefInterfOne allowRbp numColors b i db cold isCall blockHasDefer deferOf opsA
      vmap live defNodes useNodes activeAfter deferredAfter di st
    igDefInterfLoop allowRbp numColors b i db cold isCall blockHasDefer deferOf opsA
      vmap live defNodes useNodes activeAfter deferredAfter fuel (di + 1) st1

private def igInstWalk (env : Xl.Env) (numColors b db : Nat) (blk : Block VReg)
    (vmap : VRegMap) (deferOf : Array (Option DeferInfo))
    (parkedB : Array (List (Nat × Nat))) (blockHasDefer : Bool) :
    Nat → Nat → List Nat → IGSt → Except String IGSt
  | 0, _, _, st => .ok st
  | fuel + 1, k, live, st =>
    let nb := blk.body.size
    let i := nb - k
    let ops := opsAt blk i
    let opsA := ops.toArray
    let isCall : Bool :=
      match blk.body[i]? with | some (.call ..) => true | _ => false
    let clobMask : UInt16 :=
      if blk.cold then 0
      else match blk.body[i]? with
        | some (.call gId ..) => regsMaskIn env.allowRbp (env.clobbers gId)
        | _ => 0
    let isMove : Bool :=
      match blk.body[i]? with | some (.move ..) => true | _ => false
    let (defNodes, useNodes) := ops.foldl (init := (#[], #[])) fun (ds, us) o =>
      let u := vmap.get0 o.v
      if u == 0 then (ds, us)
      else if o.kind == .define then (ds.push (o, u), us) else (ds, us.push (o, u))
    let isDefNode (u : Nat) : Bool := defNodes.any fun (_, ud) => ud == u
    let (activeAfter, liveAcross, deferredAfter) := live.foldl (init := (#[], #[], #[])) fun (aa, la, da) u =>
      if !blockHasDefer || isHomeActiveClean deferOf b i u then
        (aa.push u, if isDefNode u then la else la.push u, da)
      else (aa, la, da.push u)
    let st1 :=
      if clobMask != 0 then
        liveAcross.foldl (init := st) fun acc u => igAddPreMask numColors acc u clobMask
      else st
    let st2 := igDefInterfLoop env.allowRbp numColors b i db blk.cold isCall blockHasDefer deferOf opsA
      vmap live defNodes useNodes activeAfter deferredAfter defNodes.size 0 st1
    let st3 :=
      if isMove then
        match useNodes[0]?, defNodes[0]? with
        | some (_, uu), some (_, ud) =>
          if !nsetMem uu live &&
             (!blockHasDefer || (isHomeActiveClean deferOf b i ud && isHomeActiveClean deferOf b i uu)) then
            igAddMove numColors st2 ud uu (moveWeightIn blk.cold db 2200)
          else st2
        | _, _ => st2
      else st2
    let st4 := useNodes.foldl (init := st3) fun acc (ou, uu) =>
      igUseInterfOne env.allowRbp numColors b i db blk.cold isCall blockHasDefer deferOf
        defNodes useNodes liveAcross acc ou uu
    let st5 :=
      if blockHasDefer then
        (parkedB[i]?.getD []).foldl (init := st4) fun acc (ux, cFix) =>
          let s1 := defNodes.foldl (init := acc) fun a (_, ud) =>
            if ud != ux && isHomeActiveClean deferOf b i ud then igAddPre numColors a ud cFix else a
          let s2 := useNodes.foldl (init := s1) fun a (_, uu) =>
            if uu != ux && isHomeActiveClean deferOf b i uu then igAddPre numColors a uu cFix else a
          activeAfter.foldl (init := s2) fun a ua =>
            if ua != ux then igAddPre numColors a ua cFix else a
      else st4
    if st5.adjSet.size > maxEdges then
      .error s!"graph-coloring edge budget exceeded ({st5.adjSet.size})"
    else
      let live1 := defNodes.foldl (fun s (_, ud) => nsetErase ud s) live
      let live2 := useNodes.foldl (fun s (_, uu) => nsetInsert uu s) live1
      let st6 :=
        if blockHasDefer && i > 0 then
          (parkedB[i - 1]?.getD []).foldl (init := st5) fun acc (ux, _) =>
            match deferOf[ux]?.join with
            | some d =>
              if d.splitPos == i then
                live2.foldl (init := acc) fun a u =>
                  if u != ux && isHomeActiveClean deferOf b i u then igAddEdge numColors a ux u else a
              else acc
            | none => acc
        else st5
      igInstWalk env numColors b db blk vmap deferOf parkedB blockHasDefer fuel (k + 1) live2 st6

private def igBlocksLoop (env : Xl.Env) (f : Func VReg) (numColors : Nat)
    (depth : Array Nat) (liveIn liveOut : Array (List Nat))
    (vmap : VRegMap) (deferOf : Array (Option DeferInfo))
    (parked : Array (Array (List (Nat × Nat)))) (crossTermDeferred : Array Bool)
    (hasCrossTermDefer : Bool) (order : Array Label) :
    Nat → Nat → IGSt → Except String IGSt
  | 0, _, st => .ok st
  | fuel + 1, idx, st =>
    if idx < order.size then
      let b := order.getD idx 0
      match f.blocks[b]? with
      | none =>
        igBlocksLoop env f numColors depth liveIn liveOut vmap deferOf parked crossTermDeferred hasCrossTermDefer order fuel (idx + 1) st
      | some blk =>
        let nb := blk.body.size
        let db := depth[b]?.getD 0
        let inNodes := liveIn[b]?.getD []
        let stEntryRes : Except String IGSt :=
          if b == 0 then igAddCliqueList numColors inNodes st
          else
            let s1 := blk.params.foldl (init := st) fun acc p =>
              let up := vmap.get0 p
              if up != 0 && nsetMem up inNodes then
                inNodes.foldl (fun a u => igAddEdge numColors a up u) acc
              else acc
            let s2 :=
              if hasCrossTermDefer then
                inNodes.foldl (init := s1) fun acc du =>
                  if crossTermDeferred[du]?.getD false then
                    inNodes.foldl (fun a u => igAddEdge numColors a du u) acc
                  else acc
              else s1
            if s2.adjSet.size > maxEdges then .error s!"graph-coloring edge budget exceeded ({s2.adjSet.size})"
            else .ok s2
        match stEntryRes with
        | .error e => .error e
        | .ok st1 =>
          let parkedB := parked[b]?.getD #[]
          let blockHasDefer := !parkedB.isEmpty
          let outNodesList := liveOut[b]?.getD []
          let st2 :=
            if blockHasDefer then
              let (outNodes, deferredOut) := outNodesList.foldl (init := (#[], #[])) fun (os, ds) u =>
                if isHomeActiveClean deferOf b nb u then (os.push u, ds) else (os, ds.push u)
              if !deferredOut.isEmpty then
                deferredOut.foldl (init := st1) fun acc du =>
                  let a1 := outNodes.foldl (fun a ou => igAddExtra numColors a du ou) acc
                  deferredOut.foldl (fun a du2 => igAddExtra numColors a du du2) a1
              else st1
            else st1
          let st3 := blk.term.edges.foldl (init := st2) fun acc e =>
            match f.blocks[e.target]? with
            | none => acc
            | some s =>
              let sLive := liveIn[e.target]?.getD []
              let ew := moveWeightIn (blk.cold || s.cold) (min db (depth[e.target]?.getD 0)) 1500
              (s.params.zip e.args).foldl (init := acc) fun a (p, arg) =>
                let up := vmap.get0 p
                if up != 0 && nsetMem up sLive then
                  let ua := vmap.get0 arg
                  if ua != 0 then igAddMove numColors a up ua ew else a
                else a
          match igInstWalk env numColors b db blk vmap deferOf parkedB blockHasDefer (nb + 1) 0 outNodesList st3 with
          | .error e => .error e
          | .ok st4 =>
            igBlocksLoop env f numColors depth liveIn liveOut vmap deferOf parked crossTermDeferred hasCrossTermDefer order fuel (idx + 1) st4
    else .ok st

private def extractMovesLoop (numColors : Nat) (preMask : Array UInt16) (adjSet : U64Set)
    (keys : Array UInt64) (vals : Array Nat) : Nat → Nat → Array MoveEdge → Array MoveEdge
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i < keys.size then
      let enc := keys.getD i 0
      if enc == 0 then extractMovesLoop numColors preMask adjSet keys vals fuel (i + 1) acc
      else
        let k := enc - 1
        let u := (k >>> 32).toNat
        let v := (k &&& 0xFFFFFFFF).toNat
        let interferesAlready :=
          if isPrecoloredK numColors u then ((preMask[v]?.getD 0) &&& colorBit u) != 0
          else if isPrecoloredK numColors v then ((preMask[u]?.getD 0) &&& colorBit v) != 0
          else adjSet.contains k
        let acc1 := if !interferesAlready then acc.push { u, v, weight := vals.getD i 0 } else acc
        extractMovesLoop numColors preMask adjSet keys vals fuel (i + 1) acc1
    else acc

private def buildGraphClean (env : Xl.Env) (f : Func VReg) : Except String CGraph :=
  let allowRbp := env.allowRbp
  let numColors := numColorsOf allowRbp
  let allMask := allColorsMaskOf allowRbp
  let n := f.blocks.size
  if n == 0 then .error "a function without blocks"
  else match collectVRegsClean env f true with
  | .error e => .error e
  | .ok (vregs, vmap) =>
    let (order, rpoPos, preds, edgeCnt) := rpoAndPredsClean f.blocks
    if order.size != n then .error "unreachable blocks"
    else
      let (depth, header) := loopDepthClean order rpoPos preds n edgeCnt
      match exactLivenessDense vmap f order preds with
      | .error e => .error e
      | .ok (liveIn, liveOut) =>
        match checkMaxLive liveIn liveOut order order.size 0 with
        | .error e => .error e
        | .ok () =>
          let numNodes := numColors + vregs.size
          let inArgIdx := f.params.zipIdx.foldl (init := Array.replicate numNodes none) fun acc (p, idx) =>
            if idx ≥ Xl.nArgRegs then
              let u := vmap.get0 p
              if u != 0 then acc.set! u (some (idx - Xl.nArgRegs)) else acc
            else acc
          let (crossCall, callClobMask, weight0, mustReg) :=
            prepassBlocksLoop env f depth liveIn liveOut vmap order order.size 0
              (Array.replicate numNodes false) (Array.replicate numNodes 0)
              (Array.replicate numNodes 0) (Array.replicate numNodes false)
          let weight := boostMustRegLoop mustReg (numNodes - numColors) numColors weight0
          let (deferOf, parked) := computeDefersBlocks env f preds liveIn vmap callClobMask
            n 0 (Array.replicate numNodes none) (Array.replicate n #[])
          let (crossTermDeferred, hasCrossTermDefer) :=
            (List.range (numNodes - numColors)).foldl (init := (Array.replicate numNodes false, false))
              fun (arr, flag) off =>
                let u := numColors + off
                match deferOf[u]?.join with
                | some d =>
                  if d.splitPos > (f.blocks[d.block]?.map (·.body.size)).getD 0 then
                    (arr.set! u true, true)
                  else (arr, flag)
                | none => (arr, flag)
          let preMask0 := (List.range numColors).foldl (init := Array.replicate numNodes 0) fun pm c =>
            pm.set! c (allMask ^^^ colorBit c)
          let ig0 : IGSt :=
            { preMask := preMask0
              adjList := Array.replicate numNodes #[]
              adjSet := U64Set.empty 64
              extraFullAdj := U64Set.empty 16
              moveWeights := U64NatMap.empty 32 }
          let liveIn0 := liveIn[0]?.getD []
          let ig1 := f.params.zipIdx.foldl (init := ig0) fun acc (p, idx) =>
            let u := vmap.get0 p
            if idx < Xl.nArgRegs && u != 0 && nsetMem u liveIn0 then
              match IxCC.Lir.Conv.argRegs[idx]? with
              | some r =>
                match gprToColorIn allowRbp r with
                | some c => igAddMove numColors acc u c 1200
                | none => acc
              | none => acc
            else acc
          match igBlocksLoop env f numColors depth liveIn liveOut vmap deferOf parked
              crossTermDeferred hasCrossTermDefer order order.size 0 ig1 with
          | .error e => .error e
          | .ok ig =>
            let moves0 := extractMovesLoop numColors ig.preMask ig.adjSet
              ig.moveWeights.keys ig.moveWeights.vals ig.moveWeights.keys.size 0 #[]
            let moves := (msortList (fun a b =>
              a.weight > b.weight || (a.weight == b.weight && (a.u < b.u || (a.u == b.u && a.v < b.v))))
              moves0.toList).toArray
            .ok {
              numColors, allMask, allowRbp
              order, preds, depth, header, liveIn, liveOut
              vregs, vmap, numNodes, inArgIdx
              preMask := ig.preMask, adjList := ig.adjList, adjSet := ig.adjSet
              extraFullAdj := ig.extraFullAdj, weight, mustReg
              crossCall, callClobMask, moves, deferOf
            }

/-! ## Part 2: Clean Rematerialization Spill-Cost Refinement (`analyzeRematWeights`) -/

private def classifyRematInst : Inst VReg → Option (VReg × UInt8)
  | .zero x => some (x, 1)
  | .op o [x] [.i _] =>
    match o.form with
    | .OI | .MI => some (x, 1)
    | _ => none
  | .op o [x] [.m _] =>
    if (IxCC.X86.desc o).slots.any (fun sl => sl.role == .address) then some (x, 2) else none
  | _ => none

private structure RematSt where
  defCount    : Array Nat
  rawKind     : Array UInt8
  anyDef      : Array Bool
  hasRegUse   : Array Bool
  isLoopParam : Array Bool
  defDepth    : Array Nat
  maxUseDepth : Array Nat

private def rematOpsLoop (vmap : VRegMap) (cold : Bool) (db : Nat) (tiedUses : List Nat) :
    List (Operand VReg) → Nat → RematSt → RematSt
  | [], _, st => st
  | o :: rest, j, st =>
    let u := vmap.get0 o.v
    if u == 0 then rematOpsLoop vmap cold db tiedUses rest (j + 1) st
    else
      let { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth } := st
      let st1 : RematSt :=
        if o.kind == .define then
          { defCount := addNatAt defCount u 1
            rawKind
            anyDef := if o.con == .any then anyDef.set! u true else anyDef
            hasRegUse, isLoopParam
            defDepth := defDepth.set! u db
            maxUseDepth }
        else if !cold then
          let md := if db > (maxUseDepth[u]?.getD 0) then maxUseDepth.set! u db else maxUseDepth
          let isTied := tiedUses.contains j
          let hru :=
            if isTied || o.con == .reg || (match o.con with | .fixed _ => true | _ => false) then
              hasRegUse.set! u true
            else hasRegUse
          { defCount, rawKind, anyDef, hasRegUse := hru, isLoopParam, defDepth, maxUseDepth := md }
        else
          { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth }
      rematOpsLoop vmap cold db tiedUses rest (j + 1) st1

private def rematBlockInsts (vmap : VRegMap) (blk : Block VReg) (db : Nat) :
    Nat → Nat → RematSt → RematSt
  | 0, _, st => st
  | fuel + 1, i, st =>
    let ops := opsAt blk i
    let tiedUses := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
    let st1 := rematOpsLoop vmap blk.cold db tiedUses ops 0 st
    let st2 :=
      match blk.body[i]? with
      | some inst =>
        match classifyRematInst inst with
        | some (x, k) =>
          let u := vmap.get0 x
          if u != 0 then
            let { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth } := st1
            { defCount, rawKind := rawKind.set! u k, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth }
          else st1
        | none => st1
      | none => st1
    rematBlockInsts vmap blk db fuel (i + 1) st2

private def rematBlockParams (vmap : VRegMap) (db : Nat) (isHdr : Bool) :
    List VReg → RematSt → RematSt
  | [], st => st
  | p :: rest, st =>
    let u := vmap.get0 p
    if u == 0 then rematBlockParams vmap db isHdr rest st
    else
      let { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth } := st
      let st1 : RematSt :=
        { defCount := addNatAt defCount u 1
          rawKind, anyDef, hasRegUse
          isLoopParam := if isHdr then isLoopParam.set! u true else isLoopParam
          defDepth := defDepth.set! u db
          maxUseDepth }
      rematBlockParams vmap db isHdr rest st1

private def rematEdgeParams (vmap : VRegMap) (sLive : List Nat) (ed : Nat) :
    List VReg → List VReg → Array Nat → Array Nat
  | p :: ps, arg :: args, md =>
    let up := vmap.get0 p
    let md1 :=
      if up != 0 && nsetMem up sLive then
        let ua := vmap.get0 arg
        if ua != 0 && ed > (md[ua]?.getD 0) then md.set! ua ed else md
      else md
    rematEdgeParams vmap sLive ed ps args md1
  | _, _, md => md

private def rematEdgesLoop (f : Func VReg) (g : CGraph) (cold : Bool) (db : Nat) :
    List (Edge VReg) → RematSt → RematSt
  | [], st => st
  | e :: rest, st =>
    let st1 :=
      match f.blocks[e.target]? with
      | none => st
      | some s =>
        if !cold && !s.cold then
          let ed := min db (g.depth[e.target]?.getD 0)
          let sLive := g.liveIn[e.target]?.getD []
          let { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth } := st
          let md1 := rematEdgeParams g.vmap sLive ed s.params e.args maxUseDepth
          { defCount, rawKind, anyDef, hasRegUse, isLoopParam, defDepth, maxUseDepth := md1 }
        else st
    rematEdgesLoop f g cold db rest st1

private def rematBlocksLoop (f : Func VReg) (g : CGraph) : Nat → Nat → RematSt → RematSt
  | 0, _, st => st
  | fuel + 1, b, st =>
    match f.blocks[b]? with
    | none => st
    | some blk =>
      let db := g.depth[b]?.getD 0
      let isHdr := g.header[b]?.getD false
      let st1 := rematBlockParams g.vmap db isHdr blk.params st
      let st2 := rematBlockInsts g.vmap blk db (blk.body.size + 1) 0 st1
      let st3 := rematEdgesLoop f g blk.cold db blk.term.edges st2
      rematBlocksLoop f g fuel (b + 1) st3

private def rematFinalizeLoop (g : CGraph) (st : RematSt) : Nat → Nat → Array Nat → Array Nat
  | 0, _, eff => eff
  | fuel + 1, u, eff =>
    let k : UInt8 := if (st.defCount[u]?.getD 0) == 1 then st.rawKind[u]?.getD 0 else 0
    let anyU := !(st.hasRegUse[u]?.getD false)
    let w0 := max 1 (g.weight[u]?.getD 1)
    let w1 :=
      if k == 1 && (st.anyDef[u]?.getD false) && anyU then max 1 (w0 / 8)
      else if k != 0 && anyU then max 1 (w0 / (if (st.defDepth[u]?.getD 0) == 0 then 6 else 4))
      else if k != 0 && (st.defDepth[u]?.getD 0) == 0 && (st.maxUseDepth[u]?.getD 0) == 0 then max 1 (w0 / 2)
      else w0
    let w2 := if (st.isLoopParam[u]?.getD false) && (st.hasRegUse[u]?.getD false) then w1 * 2 else w1
    rematFinalizeLoop g st fuel (u + 1) (eff.set! u w2)

private def analyzeRematWeights (f : Func VReg) (g : CGraph) : Array Nat :=
  let n := g.numNodes
  let numColors := g.numColors
  let dc0 := f.params.foldl (init := Array.replicate n 0) fun dc p =>
    let u := g.vmap.get0 p
    if u != 0 then addNatAt dc u 1 else dc
  let st0 : RematSt :=
    { defCount := dc0
      rawKind := Array.replicate n 0
      anyDef := Array.replicate n false
      hasRegUse := Array.replicate n false
      isLoopParam := Array.replicate n false
      defDepth := Array.replicate n 0
      maxUseDepth := Array.replicate n 0 }
  let st := rematBlocksLoop f g f.blocks.size 0 st0
  rematFinalizeLoop g st (n - numColors) numColors (Array.replicate n 0)

/-! ## Part 3: Clean George-Appel IRC (`colorGraphClean`, Destructured Linear State) -/

private structure ColorRes where
  color          : Array (Option Nat)
  slot           : Array (Option Nat)
  numSpillSlots  : Nat
  coalescedMoves : Nat
  deriving Inhabited

private inductive NState where
  | precolored | simplify | freeze | spill | coalesced | stacked
  deriving DecidableEq, Inhabited

private inductive MState where
  | worklist | active | coalesced | constrained | frozen
  deriving DecidableEq, Inhabited

@[inline] private def NState.isActive : NState → Bool
  | .simplify | .freeze | .spill => true
  | _ => false

private structure IrcCfg where
  numColors : Nat
  allMask   : UInt16
  origDeg   : Array Nat
  moves     : Array MoveEdge

private structure IrcSt where
  preMask        : Array UInt16
  adjList        : Array (Array Nat)
  adjSet         : U64Set
  deg            : Array Nat
  weight         : Array Nat
  alias          : Array Nat
  status         : Array NState
  moveStatus     : Array MState
  nodeMoves      : Array (Array Nat)
  simplifyWL     : Array Nat
  freezeWL       : Array Nat
  spillWL        : Array Nat
  moveWL         : Array Nat
  selectStack    : Array Nat
  coalescedCount : Nat

private def getAliasLoop (alias : Array Nat) (status : Array NState) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    if (status[x]?.getD .stacked) == .coalesced then
      getAliasLoop alias status fuel (alias[x]?.getD x)
    else x

@[inline] private def getAliasC (alias : Array Nat) (status : Array NState) (u : Nat) : Nat :=
  getAliasLoop alias status alias.size u

private def isMoveRelatedC (nodeMoves : Array (Array Nat)) (moveStatus : Array MState) (u : Nat) : Bool :=
  (nodeMoves[u]?.getD #[]).any fun mi =>
    let ms := moveStatus[mi]?.getD .frozen
    ms == .worklist || ms == .active

private def enableMovesArr (ms : Array Nat) :
    Nat → Nat → Array MState → Array Nat → Array MState × Array Nat
  | 0, _, mStat, mWL => (mStat, mWL)
  | fuel + 1, idx, mStat, mWL =>
    if idx < ms.size then
      let mi := ms.getD idx 0
      if (mStat[mi]?.getD .frozen) == .active then
        enableMovesArr ms fuel (idx + 1) (mStat.set! mi .worklist) (mWL.push mi)
      else
        enableMovesArr ms fuel (idx + 1) mStat mWL
    else (mStat, mWL)

private def enableNodeMovesC (s : IrcSt) (u : Nat) : IrcSt :=
  let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
        nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
  let ms := nodeMoves[u]?.getD #[]
  let (moveStatus1, moveWL1) := enableMovesArr ms ms.size 0 moveStatus moveWL
  { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus := moveStatus1,
    nodeMoves, simplifyWL, freezeWL, spillWL, moveWL := moveWL1, selectStack, coalescedCount }

private def enableMovesAdjLoop (adj : Array Nat) (status : Array NState) (nodeMoves : Array (Array Nat)) :
    Nat → Nat → Array MState → Array Nat → Array MState × Array Nat
  | 0, _, mStat, mWL => (mStat, mWL)
  | fuel + 1, idx, mStat, mWL =>
    if idx < adj.size then
      let t := adj.getD idx 0
      if (status[t]?.getD .stacked).isActive then
        let ms := nodeMoves[t]?.getD #[]
        let (mStat1, mWL1) := enableMovesArr ms ms.size 0 mStat mWL
        enableMovesAdjLoop adj status nodeMoves fuel (idx + 1) mStat1 mWL1
      else
        enableMovesAdjLoop adj status nodeMoves fuel (idx + 1) mStat mWL
    else (mStat, mWL)

private def decrementDegreeC (cfg : IrcCfg) (s : IrcSt) (m : Nat) : IrcSt :=
  if isPrecoloredK cfg.numColors m || !(s.status[m]?.getD .stacked).isActive then s
  else
    let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
    let d := deg[m]?.getD 0
    let deg1 := deg.set! m (d - 1)
    if d == cfg.numColors then
      let ms0 := nodeMoves[m]?.getD #[]
      let (mStat1, mWL1) := enableMovesArr ms0 ms0.size 0 moveStatus moveWL
      let adjM := adjList[m]?.getD #[]
      let (mStat2, mWL2) := enableMovesAdjLoop adjM status nodeMoves adjM.size 0 mStat1 mWL1
      if isMoveRelatedC nodeMoves mStat2 m then
        { preMask, adjList, adjSet, deg := deg1, weight, alias, status := status.set! m .freeze,
          moveStatus := mStat2, nodeMoves, simplifyWL, freezeWL := freezeWL.push m, spillWL,
          moveWL := mWL2, selectStack, coalescedCount }
      else
        { preMask, adjList, adjSet, deg := deg1, weight, alias, status := status.set! m .simplify,
          moveStatus := mStat2, nodeMoves, simplifyWL := simplifyWL.push m, freezeWL, spillWL,
          moveWL := mWL2, selectStack, coalescedCount }
    else
      { preMask, adjList, adjSet, deg := deg1, weight, alias, status, moveStatus,
        nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }

private def addWorklistC (cfg : IrcCfg) (s : IrcSt) (u : Nat) : IrcSt :=
  if !isPrecoloredK cfg.numColors u && (s.status[u]?.getD .stacked) == .freeze &&
     !isMoveRelatedC s.nodeMoves s.moveStatus u && (s.deg[u]?.getD 0) < cfg.numColors then
    let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
    { preMask, adjList, adjSet, deg, weight, alias, status := status.set! u .simplify,
      moveStatus, nodeMoves, simplifyWL := simplifyWL.push u, freezeWL, spillWL, moveWL,
      selectStack, coalescedCount }
  else s

private def ircInterferesC (numColors : Nat) (preMask : Array UInt16) (adjSet : U64Set) (u v : Nat) : Bool :=
  if u == v then true
  else if isPrecoloredK numColors u then
    if isPrecoloredK numColors v then true else ((preMask[v]?.getD 0) &&& colorBit u) != 0
  else if isPrecoloredK numColors v then
    ((preMask[u]?.getD 0) &&& colorBit v) != 0
  else adjSet.contains (edgeKey u v)

private def okGeorgeC (cfg : IrcCfg) (s : IrcSt) (c v : Nat) : Bool :=
  (s.adjList[v]?.getD #[]).all fun t =>
    if !(s.status[t]?.getD .stacked).isActive then true
    else ((s.preMask[t]?.getD 0) &&& colorBit c) != 0 || (s.deg[t]?.getD 0) < cfg.numColors

private def briggsCountU (cfg : IrcCfg) (s : IrcSt) (v : Nat) (adjU : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, sig => sig
  | fuel + 1, idx, sig =>
    if sig ≥ cfg.numColors then sig
    else match adjU[idx]? with
      | none => sig
      | some t =>
        let sig1 :=
          if (s.status[t]?.getD .stacked).isActive then
            let common := s.adjSet.contains (edgeKey v t)
            let eff := if common then (s.deg[t]?.getD 0) - 1 else s.deg[t]?.getD 0
            if eff ≥ cfg.numColors then sig + 1 else sig
          else sig
        briggsCountU cfg s v adjU fuel (idx + 1) sig1

private def briggsCountV (cfg : IrcCfg) (s : IrcSt) (u : Nat) (adjV : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, sig => sig
  | fuel + 1, idx, sig =>
    if sig ≥ cfg.numColors then sig
    else match adjV[idx]? with
      | none => sig
      | some t =>
        let sig1 :=
          if (s.status[t]?.getD .stacked).isActive && !s.adjSet.contains (edgeKey u t) &&
             (s.deg[t]?.getD 0) ≥ cfg.numColors then sig + 1
          else sig
        briggsCountV cfg s u adjV fuel (idx + 1) sig1

private def conservativeBriggsC (cfg : IrcCfg) (s : IrcSt) (u v : Nat) : Bool :=
  let sig0 := popcountMask cfg.numColors cfg.allMask ((s.preMask[u]?.getD 0) ||| (s.preMask[v]?.getD 0))
  if sig0 ≥ cfg.numColors then false
  else
    let adjU := s.adjList[u]?.getD #[]
    let sig1 := briggsCountU cfg s v adjU adjU.size 0 sig0
    if sig1 ≥ cfg.numColors then false
    else
      let adjV := s.adjList[v]?.getD #[]
      briggsCountV cfg s u adjV adjV.size 0 sig1 < cfg.numColors

private def appendActiveMoves (vMoves : Array Nat) (moveStatus : Array MState) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, dst => dst
  | fuel + 1, idx, dst =>
    if idx < vMoves.size then
      let mi := vMoves.getD idx 0
      let ms := moveStatus[mi]?.getD .frozen
      let dst1 := if ms == .worklist || ms == .active then dst.push mi else dst
      appendActiveMoves vMoves moveStatus fuel (idx + 1) dst1
    else dst

private def combinePreAdjLoop (cfg : IrcCfg) (u : Nat) (vAdj : Array Nat) :
    Nat → Nat → IrcSt → IrcSt
  | 0, _, s => s
  | fuel + 1, idx, s =>
    if idx < vAdj.size then
      let t := vAdj.getD idx 0
      let s1 :=
        if (s.status[t]?.getD .stacked).isActive then
          if ((s.preMask[t]?.getD 0) &&& colorBit u) == 0 then
            let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
                  nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
            { preMask := setOrU16 preMask t (colorBit u), adjList, adjSet, deg, weight, alias,
              status, moveStatus, nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }
          else decrementDegreeC cfg s t
        else s
      combinePreAdjLoop cfg u vAdj fuel (idx + 1) s1
    else s

private def combineVirtAdjStep (cfg : IrcCfg) (u t : Nat) (s : IrcSt) : IrcSt :=
  if (s.status[t]?.getD .stacked).isActive && t != u then
    let k := edgeKey u t
    let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
    let (adjSet1, added) := adjSet.insertNew k
    if !added then
      decrementDegreeC cfg
        { preMask, adjList, adjSet := adjSet1, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } t
    else
      let adjList1 := pushAt (pushAt adjList u t) t u
      let deg1 := addNatAt deg u 1
      { preMask, adjList := adjList1, adjSet := adjSet1, deg := deg1, weight, alias, status,
        moveStatus, nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }
  else s

private def combineVirtAdjLoop (cfg : IrcCfg) (u : Nat) (vAdj : Array Nat) :
    Nat → Nat → IrcSt → IrcSt
  | 0, _, s => s
  | fuel + 1, idx, s =>
    if idx < vAdj.size then
      combineVirtAdjLoop cfg u vAdj fuel (idx + 1) (combineVirtAdjStep cfg u (vAdj.getD idx 0) s)
    else s

private def combineC (cfg : IrcCfg) (s : IrcSt) (u v : Nat) : IrcSt :=
  let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
        nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
  let status1 := status.set! v .coalesced
  let alias1 := alias.set! v u
  let vMoves := nodeMoves[v]?.getD #[]
  let (moveStatus1, moveWL1) := enableMovesArr vMoves vMoves.size 0 moveStatus moveWL
  let (nodeMoves1, weight1) :=
    if !isPrecoloredK cfg.numColors u then
      let uMoves0 := nodeMoves[u]?.getD #[]
      let nmTmp := nodeMoves.set! u #[]
      let uMoves1 := appendActiveMoves vMoves moveStatus1 vMoves.size 0 uMoves0
      (nmTmp.set! u uMoves1, addNatAt weight u (weight[v]?.getD 0))
    else (nodeMoves, weight)
  let vAdj := adjList[v]?.getD #[]
  if isPrecoloredK cfg.numColors u then
    let s3 : IrcSt :=
      { preMask, adjList, adjSet, deg, weight := weight1, alias := alias1, status := status1,
        moveStatus := moveStatus1, nodeMoves := nodeMoves1, simplifyWL, freezeWL, spillWL,
        moveWL := moveWL1, selectStack, coalescedCount := coalescedCount + 1 }
    combinePreAdjLoop cfg u vAdj vAdj.size 0 s3
  else
    let pmV := preMask[v]?.getD 0
    let pmU := preMask[u]?.getD 0
    let addedPre := pmV &&& (cfg.allMask ^^^ pmU)
    let preMask1 := setOrU16 preMask u pmV
    let deg1 := addNatAt deg u (popcountMask cfg.numColors cfg.allMask addedPre)
    let s4 : IrcSt :=
      { preMask := preMask1, adjList, adjSet, deg := deg1, weight := weight1, alias := alias1,
        status := status1, moveStatus := moveStatus1, nodeMoves := nodeMoves1, simplifyWL,
        freezeWL, spillWL, moveWL := moveWL1, selectStack, coalescedCount := coalescedCount + 1 }
    let s5 := combineVirtAdjLoop cfg u vAdj vAdj.size 0 s4
    let stU := s5.status[u]?.getD .stacked
    if (s5.deg[u]?.getD 0) ≥ cfg.numColors && (stU == .freeze || stU == .simplify) then
      let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
            nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s5
      { preMask, adjList, adjSet, deg, weight, alias, status := status.set! u .spill,
        moveStatus, nodeMoves, simplifyWL, freezeWL, spillWL := spillWL.push u, moveWL,
        selectStack, coalescedCount }
    else s5

private def freezeNodeMovesLoop (cfg : IrcCfg) (u : Nat) (uMoves : Array Nat) :
    Nat → Nat → IrcSt → IrcSt
  | 0, _, s => s
  | fuel + 1, idx, s =>
    if idx < uMoves.size then
      let mi := uMoves.getD idx 0
      let ms := s.moveStatus[mi]?.getD .frozen
      let s1 :=
        if ms == .active || ms == .worklist then
          let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
                nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
          let moveStatus1 := moveStatus.set! mi .frozen
          match cfg.moves[mi]? with
          | none =>
            { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus := moveStatus1,
              nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }
          | some m =>
            let a := getAliasC alias status m.u
            let b := getAliasC alias status m.v
            let other := if a == u then b else a
            if !isPrecoloredK cfg.numColors other && (status[other]?.getD .stacked) == .freeze &&
               !isMoveRelatedC nodeMoves moveStatus1 other then
              { preMask, adjList, adjSet, deg, weight, alias, status := status.set! other .simplify,
                moveStatus := moveStatus1, nodeMoves, simplifyWL := simplifyWL.push other,
                freezeWL, spillWL, moveWL, selectStack, coalescedCount }
            else
              { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus := moveStatus1,
                nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }
        else s
      freezeNodeMovesLoop cfg u uMoves fuel (idx + 1) s1
    else s

private def freezeNodeC (cfg : IrcCfg) (s : IrcSt) (u : Nat) : IrcSt :=
  let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
        nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
  let uMoves := nodeMoves[u]?.getD #[]
  let s1 : IrcSt :=
    { preMask, adjList, adjSet, deg, weight, alias, status := status.set! u .simplify,
      moveStatus, nodeMoves, simplifyWL := simplifyWL.push u, freezeWL, spillWL, moveWL,
      selectStack, coalescedCount }
  freezeNodeMovesLoop cfg u uMoves uMoves.size 0 s1

private def decAdjLoop (cfg : IrcCfg) (adj : Array Nat) : Nat → Nat → IrcSt → IrcSt
  | 0, _, s => s
  | fuel + 1, idx, s =>
    if idx < adj.size then
      let m := adj.getD idx 0
      let s1 := if (s.status[m]?.getD .stacked).isActive then decrementDegreeC cfg s m else s
      decAdjLoop cfg adj fuel (idx + 1) s1
    else s

private def trySimplify (cfg : IrcCfg) (s : IrcSt) : Nat → IrcSt × Bool
  | 0 => (s, false)
  | fuel + 1 =>
    match s.simplifyWL.back? with
    | none => (s, false)
    | some u =>
      let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
            nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
      let simplifyWL1 := simplifyWL.pop
      if (status[u]?.getD .stacked) == .simplify then
        let uAdj := adjList[u]?.getD #[]
        let s2 : IrcSt :=
          { preMask, adjList, adjSet, deg, weight, alias, status := status.set! u .stacked,
            moveStatus, nodeMoves, simplifyWL := simplifyWL1, freezeWL, spillWL, moveWL,
            selectStack := selectStack.push u, coalescedCount }
        (decAdjLoop cfg uAdj uAdj.size 0 s2, true)
      else
        let s1 : IrcSt :=
          { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus, nodeMoves,
            simplifyWL := simplifyWL1, freezeWL, spillWL, moveWL, selectStack, coalescedCount }
        trySimplify cfg s1 fuel

private def setMoveStatusC (s : IrcSt) (mi : Nat) (ms : MState) : IrcSt :=
  let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
        nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
  { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus := moveStatus.set! mi ms,
    nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount }

private def tryCoalesce (cfg : IrcCfg) (s : IrcSt) : Nat → IrcSt × Bool
  | 0 => (s, false)
  | fuel + 1 =>
    match s.moveWL.back? with
    | none => (s, false)
    | some mi =>
      let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
            nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
      let s1 : IrcSt :=
        { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus, nodeMoves,
          simplifyWL, freezeWL, spillWL, moveWL := moveWL.pop, selectStack, coalescedCount }
      if (s1.moveStatus[mi]?.getD .frozen) == .worklist then
        match cfg.moves[mi]? with
        | none => (s1, true)
        | some m =>
          let x := getAliasC s1.alias s1.status m.u
          let y := getAliasC s1.alias s1.status m.v
          let (u, v) := if isPrecoloredK cfg.numColors y then (y, x) else (x, y)
          let s2 :=
            if u == v then
              addWorklistC cfg (setMoveStatusC s1 mi .coalesced) u
            else if isPrecoloredK cfg.numColors v || ircInterferesC cfg.numColors s1.preMask s1.adjSet u v then
              addWorklistC cfg (addWorklistC cfg (setMoveStatusC s1 mi .constrained) u) v
            else if (isPrecoloredK cfg.numColors u && okGeorgeC cfg s1 u v) ||
                    (!isPrecoloredK cfg.numColors u && conservativeBriggsC cfg s1 u v) then
              addWorklistC cfg (combineC cfg (setMoveStatusC s1 mi .coalesced) u v) u
            else
              setMoveStatusC s1 mi .active
          (s2, true)
      else tryCoalesce cfg s1 fuel

private def tryFreeze (cfg : IrcCfg) (s : IrcSt) : IrcSt × Bool :=
  if s.freezeWL.isEmpty then (s, false)
  else
    let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
    let (liveFreeze, bestOpt, _) := freezeWL.foldl (init := (#[], none, 0)) fun (lf, best, bestW) u =>
      if (status[u]?.getD .stacked) == .freeze then
        let mw := (nodeMoves[u]?.getD #[]).foldl (init := 0) fun acc mi =>
          let ms := moveStatus[mi]?.getD .frozen
          if ms == .active || ms == .worklist then acc + (cfg.moves[mi]?.map (·.weight)).getD 0 else acc
        let (b1, bw1) :=
          match best with
          | none => (some u, mw)
          | some bn => if mw < bestW || (mw == bestW && u < bn) then (some u, mw) else (best, bestW)
        (lf.push u, b1, bw1)
      else (lf, best, bestW)
    let s1 : IrcSt :=
      { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus, nodeMoves,
        simplifyWL, freezeWL := liveFreeze, spillWL, moveWL, selectStack, coalescedCount }
    match bestOpt with
    | some u => (freezeNodeC cfg s1 u, true)
    | none => (s1, false)

private def trySelectSpill (cfg : IrcCfg) (s : IrcSt) : IrcSt × Bool :=
  if s.spillWL.isEmpty then (s, false)
  else
    let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
          nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := s
    let liveSpill := spillWL.filter fun u => (status[u]?.getD .stacked) == .spill
    match liveSpill[0]? with
    | none =>
      ({ preMask, adjList, adjSet, deg, weight, alias, status, moveStatus, nodeMoves,
         simplifyWL, freezeWL, spillWL := liveSpill, moveWL, selectStack, coalescedCount }, false)
    | some u0 =>
      let w0 := weight[u0]?.getD 1
      let d0 := max 1 ((deg[u0]?.getD 0) + (cfg.origDeg[u0]?.getD 0))
      let (chosen, _, _) := liveSpill.foldl (init := (u0, w0, d0)) fun (best, bestW, bestD) u =>
        let wu := weight[u]?.getD 1
        let du := max 1 ((deg[u]?.getD 0) + (cfg.origDeg[u]?.getD 0))
        if wu * bestD < bestW * du || (wu * bestD == bestW * du && u < best) then (u, wu, du)
        else (best, bestW, bestD)
      let cAdj := adjList[chosen]?.getD #[]
      let s2 : IrcSt :=
        { preMask, adjList, adjSet, deg, weight, alias, status := status.set! chosen .stacked,
          moveStatus, nodeMoves, simplifyWL, freezeWL, spillWL := liveSpill, moveWL,
          selectStack := selectStack.push chosen, coalescedCount }
      (decAdjLoop cfg cAdj cAdj.size 0 s2, true)

private def ircMainLoop (cfg : IrcCfg) : Nat → IrcSt → IrcSt
  | 0, s => s
  | fuel + 1, s =>
    let (s1, did1) := trySimplify cfg s s.simplifyWL.size
    if did1 then ircMainLoop cfg fuel s1
    else
      let (s2, did2) := tryCoalesce cfg s1 s1.moveWL.size
      if did2 then ircMainLoop cfg fuel s2
      else
        let (s3, did3) := tryFreeze cfg s2
        if did3 then ircMainLoop cfg fuel s3
        else
          let (s4, did4) := trySelectSpill cfg s3
          if did4 then ircMainLoop cfg fuel s4
          else s4

private def assignOneColor (cfg : IrcCfg) (s : IrcSt) (prefOrder : List Nat)
    (color : Array (Option Nat)) (u : Nat) : Option Nat :=
  let used := (s.adjList[u]?.getD #[]).foldl (init := s.preMask[u]?.getD 0) fun acc w =>
    let a := getAliasC s.alias s.status w
    match color[a]?.join with
    | some c => acc ||| colorBit c
    | none => acc
  let (biased, _) := (s.nodeMoves[u]?.getD #[]).foldl (init := (none, 0)) fun (best, bestW) mi =>
    match cfg.moves[mi]? with
    | none => (best, bestW)
    | some m =>
      let a := getAliasC s.alias s.status m.u
      let b := getAliasC s.alias s.status m.v
      let other := if a == u then b else a
      match color[other]?.join with
      | some c =>
        if (used &&& colorBit c) == 0 then
          if best.isNone || m.weight > bestW ||
             (m.weight == bestW && colorPrefRank cfg.numColors c < colorPrefRank cfg.numColors (best.getD c)) then
            (some c, m.weight)
          else (best, bestW)
        else (best, bestW)
      | none => (best, bestW)
  match biased with
  | some c => some c
  | none =>
    let freeColor (c : Nat) : Bool := (used &&& colorBit c) == 0
    let (bestPartner, _) := (s.nodeMoves[u]?.getD #[]).foldl (init := (none, 0)) fun (bp, bpw) mi =>
      match cfg.moves[mi]? with
      | none => (bp, bpw)
      | some m =>
        let a := getAliasC s.alias s.status m.u
        let b := getAliasC s.alias s.status m.v
        let other := if a == u then b else a
        if other != u && (color[other]?.join).isNone && !ircInterferesC cfg.numColors s.preMask s.adjSet u other then
          if bp.isNone || m.weight > bpw then (some other, m.weight) else (bp, bpw)
        else (bp, bpw)
    let (compatMask, hasCompat) : UInt16 × Bool :=
      match bestPartner with
      | none => (0, false)
      | some w =>
        let wUsed := (s.adjList[w]?.getD #[]).foldl (init := s.preMask[w]?.getD 0) fun acc wn =>
          let wa := getAliasC s.alias s.status wn
          match color[wa]?.join with | some wc => acc ||| colorBit wc | none => acc
        (cfg.allMask &&& (cfg.allMask ^^^ wUsed), true)
    let avoidMask : UInt16 :=
      (s.adjList[u]?.getD #[]).foldl (init := 0) fun acc wn =>
        let w := getAliasC s.alias s.status wn
        if w != u && (color[w]?.join).isNone then
          (s.nodeMoves[w]?.getD #[]).foldl (init := acc) fun a mi =>
            match cfg.moves[mi]? with
            | none => a
            | some m =>
              let ma := getAliasC s.alias s.status m.u
              let mb := getAliasC s.alias s.status m.v
              let p := if ma == w then mb else ma
              match color[p]?.join with | some pc => a ||| colorBit pc | none => a
        else acc
    let p1 := if hasCompat then
        prefOrder.find? fun c => freeColor c && (compatMask &&& colorBit c) != 0 && (avoidMask &&& colorBit c) == 0
      else none
    match p1 with
    | some c => some c
    | none =>
      let p2 := if hasCompat then prefOrder.find? fun c => freeColor c && (compatMask &&& colorBit c) != 0 else none
      match p2 with
      | some c => some c
      | none =>
        match prefOrder.find? fun c => freeColor c && (avoidMask &&& colorBit c) == 0 with
        | some c => some c
        | none => prefOrder.find? freeColor

private def assignColorsLoop (cfg : IrcCfg) (s : IrcSt) (prefOrder : List Nat) :
    Nat → Nat → Array (Option Nat) → Array (Option Nat)
  | 0, _, color => color
  | fuel + 1, idx, color =>
    match s.selectStack[s.selectStack.size - 1 - idx]? with
    | none => color
    | some u =>
      let chosen := assignOneColor cfg s prefOrder color u
      assignColorsLoop cfg s prefOrder fuel (idx + 1) (color.set! u chosen)

private def findFirstFitSlot (g : CGraph) (slotGroups : Array (Array Nat)) (u : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, dflt => dflt
  | fuel + 1, cand, dflt =>
    if (slotGroups[cand]?.getD #[]).all (fun w => !g.interferesFull u w) then cand
    else findFirstFitSlot g slotGroups u fuel (cand + 1) dflt

private def assignSpillSlotsLoop (g : CGraph) (nodeMoves : Array (Array Nat))
    (spilled : Array Nat) :
    Nat → Nat → Array (Option Nat) → Array (Array Nat) → Nat → Array (Option Nat) × Nat
  | 0, _, slot, _, numS => (slot, numS)
  | fuel + 1, idx, slot, groups, numS =>
    if idx < spilled.size then
      let u := spilled.getD idx 0
      let slotFits (k : Nat) : Bool := (groups[k]?.getD #[]).all fun w => !g.interferesFull u w
      let (picked, _) := (nodeMoves[u]?.getD #[]).foldl (init := (none, 0)) fun (pk, bw) mi =>
        match g.moves[mi]? with
        | none => (pk, bw)
        | some m =>
          let other := if m.u == u then m.v else m.u
          match slot[other]?.join with
          | some k => if slotFits k && (pk.isNone || m.weight > bw) then (some k, m.weight) else (pk, bw)
          | none => (pk, bw)
      let k := match picked with
        | some k => k
        | none => findFirstFitSlot g groups u numS 0 numS
      let slot1 := slot.set! u (some k)
      if k ≥ numS then
        assignSpillSlotsLoop g nodeMoves spilled fuel (idx + 1) slot1 (groups.push #[u]) (k + 1)
      else
        assignSpillSlotsLoop g nodeMoves spilled fuel (idx + 1) slot1 (pushAt groups k u) numS
    else (slot, numS)

private def assignSpillSlotsClean (g : CGraph) (nodeMoves : Array (Array Nat))
    (color : Array (Option Nat)) : Array (Option Nat) × Nat :=
  let n := g.numNodes
  let numColors := g.numColors
  let (spilled0, isSpilled) :=
    (List.range (n - numColors)).foldl (init := (#[], Array.replicate n false)) fun (sp, isp) off =>
      let u := numColors + off
      if (color[u]?.join).isNone && (g.inArgIdx[u]?.join).isNone then
        (sp.push u, isp.set! u true)
      else (sp, isp)
  if spilled0.isEmpty then (Array.replicate n none, 0)
  else
    let spillDeg := spilled0.foldl (init := Array.replicate n 0) fun sd u =>
      let d := (g.adjList[u]?.getD #[]).foldl (init := 0) fun acc w =>
        if isSpilled[w]?.getD false then acc + 1 else acc
      sd.set! u d
    let spilled := (msortList (fun a b =>
      let da := spillDeg[a]?.getD 0
      let db := spillDeg[b]?.getD 0
      let wa := g.weight[a]?.getD 0
      let wb := g.weight[b]?.getD 0
      da > db || (da == db && (wa > wb || (wa == wb && a < b)))) spilled0.toList).toArray
    assignSpillSlotsLoop g nodeMoves spilled spilled.size 0 (Array.replicate n none) #[] 0

private def buildNodeMovesLoop (moves : Array MoveEdge) :
    Nat → Nat → Array (Array Nat) → Array (Array Nat)
  | 0, _, nm => nm
  | fuel + 1, mi, nm =>
    match moves[mi]? with
    | some m => buildNodeMovesLoop moves fuel (mi + 1) (pushAt (pushAt nm m.u mi) m.v mi)
    | none => nm

private def colorGraphClean (g : CGraph) (effWeight : Array Nat) : ColorRes :=
  let numColors := g.numColors
  let allMask := g.allMask
  let n := g.numNodes
  let moves := g.moves
  let deg0 := (List.range numColors).foldl (init := Array.replicate n 0) fun d c => d.set! c 1000000
  let deg := (List.range (n - numColors)).foldl (init := deg0) fun d off =>
    let u := numColors + off
    d.set! u (popcountMask numColors allMask (g.preMask[u]?.getD 0) + (g.adjList[u]?.getD #[]).size)
  let nodeMoves := buildNodeMovesLoop moves moves.size 0 (Array.replicate n #[])
  let stInit0 := (List.range numColors).foldl (init := Array.replicate n NState.simplify) fun st c =>
    st.set! c .precolored
  let (status, simplifyWL, freezeWL, spillWL) :=
    (List.range (n - numColors)).foldl (init := (stInit0, #[], #[], #[])) fun (st, si, fr, sp) off =>
      let u := numColors + off
      if (deg[u]?.getD 0) ≥ numColors then (st.set! u .spill, si, fr, sp.push u)
      else if !(nodeMoves[u]?.getD #[]).isEmpty then (st.set! u .freeze, si, fr.push u, sp)
      else (st.set! u .simplify, si.push u, fr, sp)
  let moveWL := mkRevRange moves.size
  let alias := mkIdArray n
  let cfg : IrcCfg := { numColors, allMask, origDeg := deg, moves }
  let s0 : IrcSt :=
    { preMask := g.preMask, adjList := g.adjList, adjSet := g.adjSet
      deg, weight := effWeight, alias, status
      moveStatus := Array.replicate moves.size .worklist, nodeMoves
      simplifyWL, freezeWL, spillWL, moveWL, selectStack := #[], coalescedCount := 0 }
  let s1 := ircMainLoop cfg (6 * n + 6 * moves.size + 32) s0
  let s2 := (List.range (n - numColors)).foldl (init := s1) fun acc off =>
    let u := numColors + off
    if (acc.status[u]?.getD .stacked).isActive then
      let { preMask, adjList, adjSet, deg, weight, alias, status, moveStatus,
            nodeMoves, simplifyWL, freezeWL, spillWL, moveWL, selectStack, coalescedCount } := acc
      { preMask, adjList, adjSet, deg, weight, alias, status := status.set! u .stacked,
        moveStatus, nodeMoves, simplifyWL, freezeWL, spillWL, moveWL,
        selectStack := selectStack.push u, coalescedCount }
    else acc
  let prefOrder := lowGprColorOrder numColors
  let color0 := (List.range numColors).foldl (init := Array.replicate n none) fun c i => c.set! i (some i)
  let color1 := assignColorsLoop cfg s2 prefOrder s2.selectStack.size 0 color0
  let color := (List.range (n - numColors)).foldl (init := color1) fun c off =>
    let u := numColors + off
    if (s2.status[u]?.getD .stacked) == .coalesced then
      let a := getAliasC s2.alias s2.status u
      c.set! u (c[a]?.join)
    else c
  let (slot, numSpillSlots) := assignSpillSlotsClean g nodeMoves color
  { color, slot, numSpillSlots, coalescedMoves := s2.coalescedCount }

/-! ## Part 4: Clean Color-Guided Materialization (`materializeIrcClean`, Zero-HashMap & Linear-Array) -/

private structure ICfg where
  f         : Func VReg
  g         : CGraph
  col       : ColorRes
  env       : Xl.Env
  order     : List IxCC.X86.GPR
  usedHotCS : UInt16

private structure ISt where
  homes      : Array (Option Loc)
  slotRemap  : Array (Option Nat)
  slotOwners : Array (List Nat)
  nextSlot   : Nat
  cycleSlot  : Option Nat
  saveSlot   : Option Nat
  edits      : Array (Array (Nat × Edit))
  locs       : Array (Array (List Loc))
  termLocs   : Array (List Loc)
  certs      : Array (Option (List (Loc × List VReg)))
  entry      : Array (Option RegSt)
  cur        : RegSt

private structure IPlan where
  b         : Label
  i         : Nat
  blk       : Block VReg
  liveOutB  : List Nat
  lastUse   : List (Nat × Nat)
  st        : RegSt
  usedHere  : List Nat
  needMid   : Array (Option Nat)
  after     : Array (Option Nat)
  homeAfter : List Nat
  moves     : Array (Loc × Loc)
  blocked   : UInt16
  fixedReg  : UInt16
  fixedUse  : Array (Option Nat)

@[inline] private def targetRegI (cfg : ICfg) (u : Nat) : Option IxCC.X86.GPR :=
  (cfg.col.color[u]?.join).bind colorToGpr

@[inline] private def isCrossCallI (cfg : ICfg) (u : Nat) : Bool :=
  cfg.g.crossCall[u]?.getD false

@[inline] private def clobMaskI (cfg : ICfg) (u : Nat) : UInt16 :=
  cfg.g.callClobMask[u]?.getD 0

@[inline] private def mustRegI (cfg : ICfg) (u : Nat) : Bool :=
  cfg.g.mustReg[u]?.getD false

@[inline] private def weightI (cfg : ICfg) (u : Nat) : Nat :=
  cfg.g.weight[u]?.getD 1

private def findReusableSlotI (g : CGraph) (slotOwners : Array (List Nat)) (u : Nat) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    match slotOwners[k]? with
    | some os =>
      if !os.isEmpty && os.all (fun w => !g.interferesFull w u) then some k
      else findReusableSlotI g slotOwners u fuel (k + 1)
    | none => none

private def homeOfI (cfg : ICfg) (u : Nat) (s : ISt) : Loc × ISt :=
  match s.homes[u]?.join with
  | some l => (l, s)
  | none =>
    let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
          edits, locs, termLocs, certs, entry, cur } := s
    let mkSt (h1 : Array (Option Loc)) (sr1 : Array (Option Nat)) (so1 : Array (List Nat)) (ns1 : Nat) : ISt :=
      { homes := h1, slotRemap := sr1, slotOwners := so1, nextSlot := ns1,
        cycleSlot, saveSlot, edits, locs, termLocs, certs, entry, cur }
    let ircHandled : Option (Loc × ISt) :=
      match cfg.col.slot[u]?.join with
      | some ircSlot =>
        match slotRemap[ircSlot]?.join with
        | some k =>
          if (slotOwners[k]?.getD []).all (fun w => !cfg.g.interferesFull w u) then
            some (.slot k, mkSt (homes.set! u (some (.slot k))) slotRemap (consAt slotOwners k u) nextSlot)
          else none
        | none =>
          let k := nextSlot
          let so1 := (slotOwners ++ Array.replicate (k + 1 - slotOwners.size) []).set! k [u]
          some (.slot k, mkSt (homes.set! u (some (.slot k))) (slotRemap.set! ircSlot (some k)) so1 (k + 1))
      | none => none
    match ircHandled with
    | some r => r
    | none =>
      match findReusableSlotI cfg.g slotOwners u nextSlot 0 with
      | some k =>
        (.slot k, mkSt (homes.set! u (some (.slot k))) slotRemap (consAt slotOwners k u) nextSlot)
      | none =>
        let k := nextSlot
        let so1 := (slotOwners ++ Array.replicate (k + 1 - slotOwners.size) []).set! k [u]
        (.slot k, mkSt (homes.set! u (some (.slot k))) slotRemap so1 (k + 1))

private def srcInI (cfg : ICfg) (rs : RegSt) (u : Nat) (s : ISt) : Except String (Loc × ISt) :=
  match rs.regOf u with
  | some r => .ok (.reg r, s)
  | none =>
    if nsetMem u rs.home then .ok (homeOfI cfg u s)
    else .error s!"irc: v{vregOfNode cfg.g.vregs cfg.g.numColors u} has no location"

private def orderForI (cfg : ICfg) (acrossCall : Bool) (uOpt : Option Nat) : List IxCC.X86.GPR :=
  if !acrossCall then cfg.order
  else
    let base := lowGprCrossCallOrder cfg.env.allowRbp
    let cm := match uOpt with | some u => clobMaskI cfg u | none => 0
    if cm == 0 then base
    else
      let survives (r : IxCC.X86.GPR) : Bool :=
        match gprToColorIn cfg.env.allowRbp r with | some c => (cm &&& colorBit c) == 0 | none => false
      base.filter survives ++ base.filter (!survives ·)

private def pickRegI (cfg : ICfg) (ok : IxCC.X86.GPR → Bool) (hint : Option IxCC.X86.GPR)
    (acrossCall : Bool) (uOpt : Option Nat) : Option IxCC.X86.GPR :=
  match hint with
  | some h => if ok h then some h else (orderForI cfg acrossCall uOpt).find? ok
  | none => (orderForI cfg acrossCall uOpt).find? ok

private def addPlanMove (dst src : Loc) (p : IPlan) : IPlan :=
  if dst == src then p
  else
    let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
    { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves := moves.push (dst, src), blocked, fixedReg, fixedUse }

private def evictI (cfg : ICfg) (ok : IxCC.X86.GPR → Bool) (p : IPlan) (s : ISt) :
    Option IxCC.X86.GPR × IPlan × ISt :=
  let pool := allocScratch cfg.env.allowRbp
  let cands := pool.foldl (init := #[]) fun acc r =>
    match p.after[ix r]?.join, p.needMid[ix r]?.join with
    | some u, some u' =>
      if u == u' && p.st.get r == some u && !p.usedHere.contains u &&
         !hasBit p.fixedReg r && !hasBit p.blocked r && ok r then
        acc.push (r, u)
      else acc
    | _, _ => acc
  match cands[0]? with
  | none => (none, p, s)
  | some c0 =>
    let scoreOf (u : Nat) : Nat :=
      let d := nextUseClean p.blk (vregOfNode cfg.g.vregs cfg.g.numColors u) p.i
      let w := weightI cfg u
      let homed := nsetMem u p.st.home || nsetMem u p.homeAfter
      let spilled := (targetRegI cfg u).isNone
      let spillTier := if spilled then 0 else 1
      spillTier * 1000000000 + ((w * 1024) / (d + 1)) * 2 + (if homed then 0 else 1)
    let (r, u, _) := cands.foldl (init := (c0.1, c0.2, scoreOf c0.2)) fun (br, bu, bk) (cr, cu) =>
      let k := scoreOf cu
      if k < bk then (cr, cu, k) else (br, bu, bk)
    let (p1, s1) :=
      if !(nsetMem u p.st.home || nsetMem u p.homeAfter) then
        let (h, s') := homeOfI cfg u s
        (addPlanMove h (.reg r) p, s')
      else (p, s)
    let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
    let p2 : IPlan :=
      { b, i, blk, liveOutB, lastUse, st, usedHere
        needMid := needMid.set! (ix r) none
        after := after.set! (ix r) none
        homeAfter := nsetInsert u homeAfter
        moves, blocked, fixedReg, fixedUse }
    (some r, p2, s1)

private def grabI (cfg : ICfg) (hint : Option IxCC.X86.GPR) (acrossCall : Bool)
    (uOpt : Option Nat) (p : IPlan) (s : ISt) : Except String (IxCC.X86.GPR × IPlan × ISt) :=
  let ok (r : IxCC.X86.GPR) : Bool :=
    (p.needMid[ix r]?.join).isNone && (p.after[ix r]?.join).isNone &&
    !hasBit p.blocked r && !hasBit p.fixedReg r
  match pickRegI cfg ok hint acrossCall uOpt with
  | some r => .ok (r, p, s)
  | none =>
    match evictI cfg (fun _ => true) p s with
    | (some r, p1, s1) => .ok (r, p1, s1)
    | (none, _, _) => .error s!"block {p.b} inst {p.i}: no free register"

private def grabLateI (cfg : ICfg) (hint : Option IxCC.X86.GPR) (acrossCall preferDying : Bool)
    (uOpt : Option Nat) (p : IPlan) (s : ISt) : Option IxCC.X86.GPR × IPlan × ISt :=
  let pool := allocScratch cfg.env.allowRbp
  let ok (r : IxCC.X86.GPR) : Bool :=
    (p.after[ix r]?.join).isNone && !hasBit p.blocked r && !hasBit p.fixedReg r
  if preferDying && hint.isNone then
    match pool.find? fun r => ok r && (p.needMid[ix r]?.join).isSome with
    | some r => (some r, p, s)
    | none =>
      match pickRegI cfg ok hint acrossCall uOpt with
      | some r => (some r, p, s)
      | none => evictI cfg (fun _ => true) p s
  else
    match pickRegI cfg ok hint acrossCall uOpt with
    | some r => (some r, p, s)
    | none => evictI cfg (fun _ => true) p s

private def vacateToHomeI (cfg : ICfg) (h : IxCC.X86.GPR) (clearMid : Bool)
    (p : IPlan) (s : ISt) : IPlan × ISt :=
  match p.after[ix h]?.join with
  | none => (p, s)
  | some u =>
    if p.st.get h != some u || hasBit p.blocked h || hasBit p.fixedReg h then (p, s)
    else if clearMid && p.usedHere.contains u then (p, s)
    else
      let targetU := targetRegI cfg u
      if targetU == some h then (p, s)
      else match targetU with
      | some q =>
        if (p.needMid[ix q]?.join).isNone && (p.after[ix q]?.join).isNone &&
           !hasBit p.blocked q && !hasBit p.fixedReg q then
          let p1 := addPlanMove (.reg q) (.reg h) p
          let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
          let nm := if clearMid then (needMid.set! (ix q) (some u)).set! (ix h) none
                    else needMid.set! (ix q) (some u)
          ({ b, i, blk, liveOutB, lastUse, st, usedHere, needMid := nm,
             after := (after.set! (ix q) (some u)).set! (ix h) none,
             homeAfter, moves, blocked, fixedReg, fixedUse }, s)
        else (p, s)
      | none =>
        let alreadyHomed := nsetMem u p.st.home || nsetMem u p.homeAfter
        let (p1, s1) :=
          if !alreadyHomed then
            let (hl, s') := homeOfI cfg u s
            (addPlanMove hl (.reg h) p, s')
          else (p, s)
        let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
        let nm := if clearMid then needMid.set! (ix h) none else needMid
        ({ b, i, blk, liveOutB, lastUse, st, usedHere, needMid := nm,
           after := after.set! (ix h) none, homeAfter := nsetInsert u homeAfter,
           moves, blocked, fixedReg, fixedUse }, s1)

private def placeFixedI (vmap : VRegMap) (b i : Nat) (clobNonEmpty : Bool) :
    List (Operand VReg) → Nat → Array (Option Loc) → IPlan →
    Except String (Array (Option Loc) × IPlan)
  | [], _, locs, p => .ok (locs, p)
  | o :: rest, j, locs, p =>
    match o.con with
    | .fixed r =>
      let locs1 := locs.set! j (some (.reg r))
      let u := vmap.get0 o.v
      let { b := pb, i := pi, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
      if o.kind == .use then
        match fixedUse[ix r]?.join with
        | some w =>
          if w != u then .error s!"block {b} inst {i}: two values fixed to {gprName r}"
          else
            let p1 : IPlan := { b := pb, i := pi, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg := fixedReg ||| gprBit r, fixedUse }
            placeFixedI vmap b i clobNonEmpty rest (j + 1) locs1 p1
        | none =>
          let p1 : IPlan := { b := pb, i := pi, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg := fixedReg ||| gprBit r, fixedUse := fixedUse.set! (ix r) (some u) }
          placeFixedI vmap b i clobNonEmpty rest (j + 1) locs1 p1
      else
        let p1 : IPlan := { b := pb, i := pi, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked := blocked ||| gprBit r, fixedReg := fixedReg ||| gprBit r, fixedUse }
        placeFixedI vmap b i clobNonEmpty rest (j + 1) locs1 p1
    | .stack =>
      if o.kind == .use && clobNonEmpty then
        placeFixedI vmap b i clobNonEmpty rest (j + 1) (locs.set! j (some (Xl.argLoc j))) p
      else .error s!"block {b} inst {i}: stack operand outside call"
    | _ => placeFixedI vmap b i clobNonEmpty rest (j + 1) locs p

private def loadFixedUsesI (cfg : ICfg) :
    List IxCC.X86.GPR → IPlan → ISt → Except String (IPlan × ISt)
  | [], p, s => .ok (p, s)
  | r :: rest, p, s =>
    match p.fixedUse[ix r]?.join with
    | none => loadFixedUsesI cfg rest p s
    | some u =>
      let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
      let p1 : IPlan := { b, i, blk, liveOutB, lastUse, st, usedHere, needMid := needMid.set! (ix r) (some u), after, homeAfter, moves, blocked, fixedReg, fixedUse }
      if p1.st.get r != some u then
        match srcInI cfg p1.st u s with
        | .error e => .error e
        | .ok (srcL, s1) => loadFixedUsesI cfg rest (addPlanMove (.reg r) srcL p1) s1
      else loadFixedUsesI cfg rest p1 s

private def loadStackUsesI (cfg : ICfg) :
    List (Operand VReg) → Nat → IPlan → ISt → Except String (IPlan × ISt)
  | [], _, p, s => .ok (p, s)
  | o :: rest, j, p, s =>
    if o.kind == .use && o.con == .stack then
      let u := cfg.g.vmap.get0 o.v
      match srcInI cfg p.st u s with
      | .error e => .error e
      | .ok (srcL, s1) => loadStackUsesI cfg rest (j + 1) (addPlanMove (Xl.argLoc j) srcL p) s1
    else loadStackUsesI cfg rest (j + 1) p s

private def placeOtherUsesI (cfg : ICfg) :
    List (Operand VReg × Nat) → List (Nat × Loc) → Array (Option Loc) → IPlan → ISt →
    Except String (Array (Option Loc) × IPlan × ISt)
  | [], _, locs, p, s => .ok (locs, p, s)
  | (o, j) :: rest, useLoc, locs, p, s =>
    let u := cfg.g.vmap.get0 o.v
    let readable := match p.st.regOf u with
      | some r =>
        let fu := p.fixedUse[ix r]?.join
        if fu.isNone || fu == some u then some r else none
      | none => none
    let prior := assocGet u useLoc
    let stepRes : Except String (Loc × IPlan × ISt) :=
      match o.con, prior, readable with
      | .reg, some (.reg r), _ => .ok (.reg r, p, s)
      | .any, some l, _ => .ok (l, p, s)
      | .any, none, some r => .ok (.reg r, p, s)
      | .reg, _, some r => .ok (.reg r, p, s)
      | .any, none, none =>
        if nsetMem u p.st.home then
          let (h, s1) := homeOfI cfg u s
          .ok (h, p, s1)
        else
          match grabI cfg (targetRegI cfg u) (isCrossCallI cfg u) (some u) p s with
          | .error e => .error e
          | .ok (r, p1, s1) =>
            match srcInI cfg p1.st u s1 with
            | .error e => .error e
            | .ok (srcL, s2) => .ok (.reg r, addPlanMove (.reg r) srcL p1, s2)
      | _, _, _ =>
        let hint := (targetRegI cfg u).orElse fun _ => p.st.regOf u
        match grabI cfg hint (isCrossCallI cfg u) (some u) p s with
        | .error e => .error e
        | .ok (r, p1, s1) =>
          match srcInI cfg p1.st u s1 with
          | .error e => .error e
          | .ok (srcL, s2) =>
            let p2 := addPlanMove (.reg r) srcL p1
            let p3 :=
              if liveAfterClean p2.liveOutB p2.lastUse p2.i u && !occContainsNode p2.after u 16 0 then
                let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p2
                { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after := after.set! (ix r) (some u), homeAfter, moves, blocked, fixedReg, fixedUse }
              else p2
            .ok (.reg r, p3, s2)
    match stepRes with
    | .error e => .error e
    | .ok (loc, p1, s1) =>
      let p2 := match loc with
        | .reg r =>
          let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
          { b, i, blk, liveOutB, lastUse, st, usedHere, needMid := needMid.set! (ix r) (some u), after, homeAfter, moves, blocked, fixedReg, fixedUse }
        | _ => p1
      placeOtherUsesI cfg rest ((u, loc) :: useLoc) (locs.set! j (some loc)) p2 s1

private def relocateClobberedI (cfg : ICfg) (coldCall : Bool) (clobNonEmpty : Bool) :
    List (Nat × IxCC.X86.GPR) → IPlan → ISt → IPlan × ISt
  | [], p, s => (p, s)
  | (u, r) :: rest, p, s =>
    if occContainsNode p.after u 16 0 then relocateClobberedI cfg coldCall clobNonEmpty rest p s
    else
      let targetU := targetRegI cfg u
      let ok (q : IxCC.X86.GPR) : Bool :=
        (p.needMid[ix q]?.join).isNone && (p.after[ix q]?.join).isNone &&
        !hasBit p.blocked q && !hasBit p.fixedReg q &&
        (!coldCall || match gprToColorIn cfg.env.allowRbp q with
          | some c => !isCalleeSavedColorK cfg.g.numColors c || (cfg.usedHotCS &&& colorBit c) != 0
          | none => false)
      let alreadyHomed := nsetMem u p.st.home || nsetMem u p.homeAfter
      let wantSpill := targetU.isNone && (!mustRegI cfg u || alreadyHomed || clobNonEmpty)
      let dest := if wantSpill then none
                  else pickRegI cfg ok targetU (clobNonEmpty || isCrossCallI cfg u) (some u)
      let (p1, s1) :=
        match dest with
        | some q =>
          let pm := addPlanMove (.reg q) (.reg r) p
          let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := pm
          ({ b, i, blk, liveOutB, lastUse, st, usedHere,
             needMid := needMid.set! (ix q) (some u),
             after := after.set! (ix q) (some u),
             homeAfter, moves, blocked, fixedReg, fixedUse }, s)
        | none =>
          let (pm, s') :=
            if !alreadyHomed then
              let (hl, s0) := homeOfI cfg u s
              (addPlanMove hl (.reg r) p, s0)
            else (p, s)
          let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := pm
          ({ b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after,
             homeAfter := nsetInsert u homeAfter, moves, blocked, fixedReg, fixedUse }, s')
      relocateClobberedI cfg coldCall clobNonEmpty rest p1 s1

private def setPlanAfter (p : IPlan) (r : IxCC.X86.GPR) (u : Nat) : IPlan :=
  let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
  { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after := after.set! (ix r) (some u), homeAfter, moves, blocked, fixedReg, fixedUse }

private def setPlanMidAfter (p : IPlan) (r : IxCC.X86.GPR) (ua ux : Nat) : IPlan :=
  let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
  { b, i, blk, liveOutB, lastUse, st, usedHere,
    needMid := needMid.set! (ix r) (some ua),
    after := after.set! (ix r) (some ux),
    homeAfter, moves, blocked, fixedReg, fixedUse }

private def addPlanHome (p : IPlan) (u : Nat) : IPlan :=
  let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
  { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter := nsetInsert u homeAfter, moves, blocked, fixedReg, fixedUse }

private def placeReuseDefI (cfg : ICfg) (opsA : Array (Operand VReg)) (b i k j : Nat)
    (ux : Nat) (across : Bool) (hint : Option IxCC.X86.GPR)
    (locs : Array (Option Loc)) (p : IPlan) (s : ISt) :
    Except String (Array (Option Loc) × IPlan × ISt) :=
  match opsA[k]? with
  | none => .error s!"block {b} inst {i}: bad reuse index"
  | some ao =>
    let ua := cfg.g.vmap.get0 ao.v
    let aLive := liveAfterClean p.liveOutB p.lastUse i ua
    let (p0, s0) :=
      if aLive then
        match p.st.regOf ua, hint with
        | some r, some h =>
          if r == h && !hasBit p.blocked r && !hasBit p.fixedReg r &&
             p.after[ix r]?.join == some ua &&
             ((p.needMid[ix r]?.join).isNone || p.needMid[ix r]?.join == some ua) then
            vacateToHomeI cfg r false p s
          else (p, s)
        | _, _ => (p, s)
      else (p, s)
    let canInPlace := match p0.st.regOf ua with
      | some r =>
        if !hasBit p0.blocked r && !hasBit p0.fixedReg r &&
           (p0.after[ix r]?.join).isNone &&
           ((p0.needMid[ix r]?.join).isNone || p0.needMid[ix r]?.join == some ua) then some r
        else none
      | none => none
    let inPlace := match canInPlace, hint with
      | some r, some h =>
        if r != h && (p0.needMid[ix h]?.join).isNone && (p0.after[ix h]?.join).isNone &&
           !hasBit p0.blocked h && !hasBit p0.fixedReg h then none
        else some r
      | ip, _ => ip
    match inPlace with
    | some r =>
      .ok ((locs.set! k (some (.reg r))).set! j (some (.reg r)), setPlanMidAfter p0 r ua ux, s0)
    | none =>
      let (p1, s1) := match hint with | some h => vacateToHomeI cfg h true p0 s0 | none => (p0, s0)
      match grabI cfg (hint.orElse fun _ => p1.st.regOf ua) across (some ux) p1 s1 with
      | .error e => .error e
      | .ok (r, p2, s2) =>
        match srcInI cfg p2.st ua s2 with
        | .error e => .error e
        | .ok (srcL, s3) =>
          let p3 := addPlanMove (.reg r) srcL p2
          .ok ((locs.set! k (some (.reg r))).set! j (some (.reg r)), setPlanMidAfter p3 r ua ux, s3)

private def placeOneDefI (cfg : ICfg) (opsA : Array (Operand VReg)) (b i : Nat) (isMove : Bool)
    (o : Operand VReg) (j : Nat) (locs : Array (Option Loc)) (p : IPlan) (s : ISt) :
    Except String (Array (Option Loc) × IPlan × ISt) :=
  let ux := cfg.g.vmap.get0 o.v
  let across := isCrossCallI cfg ux
  let hint := targetRegI cfg ux
  match o.con with
  | .fixed r => .ok (locs, setPlanAfter p r ux, s)
  | .reuse k => placeReuseDefI cfg opsA b i k j ux across hint locs p s
  | .reg | .any =>
    let srcCell := isMove && ((locs[0]?.join).map Loc.isCell).getD false
    if o.pos == .early then
      let (p0, s0) := match hint with | some h => vacateToHomeI cfg h true p s | none => (p, s)
      match grabI cfg hint across (some ux) p0 s0 with
      | .error e => .error e
      | .ok (r, p1, s1) => .ok (locs.set! j (some (.reg r)), setPlanAfter p1 r ux, s1)
    else if o.con == .any && !srcCell && hint.isNone && !mustRegI cfg ux then
      let (hl, s1) := homeOfI cfg ux s
      .ok (locs.set! j (some hl), addPlanHome p ux, s1)
    else if o.con == .any && !srcCell && hint.isNone then
      let okFree (r : IxCC.X86.GPR) : Bool :=
        (p.after[ix r]?.join).isNone && !hasBit p.blocked r && !hasBit p.fixedReg r
      match pickRegI cfg okFree none across (some ux) with
      | some r => .ok (locs.set! j (some (.reg r)), setPlanAfter p r ux, s)
      | none =>
        let (hl, s1) := homeOfI cfg ux s
        .ok (locs.set! j (some hl), addPlanHome p ux, s1)
    else
      let effHint :=
        if isMove && hint.isNone then
          opsA[0]?.bind fun o0 => p.st.regOf (cfg.g.vmap.get0 o0.v)
        else hint
      let (p0, s0) := match effHint with | some h => vacateToHomeI cfg h false p s | none => (p, s)
      match grabLateI cfg effHint across (effHint.isNone && !across) (some ux) p0 s0 with
      | (some r, p1, s1) => .ok (locs.set! j (some (.reg r)), setPlanAfter p1 r ux, s1)
      | (none, p1, s1) =>
        if o.con == .any && !srcCell then
          let (hl, s2) := homeOfI cfg ux s1
          .ok (locs.set! j (some hl), addPlanHome p1 ux, s2)
        else .error s!"block {b} inst {i}: no register for v{o.v}"
  | .stack => .error s!"block {b} inst {i}: stack definition"

private def placeDefsI (cfg : ICfg) (opsA : Array (Operand VReg)) (b i : Nat) (isMove : Bool) :
    List (Operand VReg) → Nat → Array (Option Loc) → IPlan → ISt →
    Except String (Array (Option Loc) × IPlan × ISt)
  | [], _, locs, p, s => .ok (locs, p, s)
  | o :: rest, j, locs, p, s =>
    if o.kind != .define then placeDefsI cfg opsA b i isMove rest (j + 1) locs p s
    else match placeOneDefI cfg opsA b i isMove o j locs p s with
      | .error e => .error e
      | .ok (locs1, p1, s1) => placeDefsI cfg opsA b i isMove rest (j + 1) locs1 p1 s1

private def extractLocsOpt : List (Option Loc) → List Loc → Option (List Loc)
  | [], acc => some acc.reverse
  | some l :: rest, acc => extractLocsOpt rest (l :: acc)
  | none :: _, _ => none

private def buildRelocPlan (st : RegSt) :
    List IxCC.X86.GPR → IPlan → Array (Nat × IxCC.X86.GPR) → IPlan × Array (Nat × IxCC.X86.GPR)
  | [], pa, rl => (pa, rl)
  | r :: rest, pa, rl =>
    match st.get r with
    | none => buildRelocPlan st rest pa rl
    | some u =>
      let fu := pa.fixedUse[ix r]?.join
      let readable := fu.isNone || fu == some u
      let (pa1, rl1) :=
        if liveAfterClean pa.liveOutB pa.lastUse pa.i u then
          if !hasBit pa.blocked r && readable then
            (setPlanMidAfter pa r u u, rl)
          else (pa, rl.push (u, r))
        else (pa, rl)
      let pa2 :=
        if readable && pa1.usedHere.contains u then
          let { b, i, blk, liveOutB, lastUse, st := pst, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := pa1
          { b, i, blk, liveOutB, lastUse, st := pst, usedHere, needMid := needMid.set! (ix r) (some u), after, homeAfter, moves, blocked, fixedReg, fixedUse }
        else pa1
      buildRelocPlan st rest pa2 rl1

private def keepFixedUsesAfter : List IxCC.X86.GPR → IPlan → IPlan
  | [], pa => pa
  | r :: rest, pa =>
    let pa1 :=
      match pa.fixedUse[ix r]?.join with
      | some u =>
        if !hasBit pa.blocked r && (pa.after[ix r]?.join).isNone &&
           !occContainsNode pa.after u 16 0 && liveAfterClean pa.liveOutB pa.lastUse pa.i u then
          setPlanAfter pa r u
        else pa
      | none => pa
    keepFixedUsesAfter rest pa1

private def buildNextOcc (pool : List IxCC.X86.GPR) (after : Array (Option Nat))
    (liveOutB : List Nat) (lastUse : List (Nat × Nat)) (i : Nat) : Array (Option Nat) :=
  pool.foldl (init := Array.replicate 16 none) fun oc r =>
    match after[ix r]?.join with
    | some u => if liveAfterClean liveOutB lastUse i u then oc.set! (ix r) (some u) else oc
    | none => oc

private def allocAtI (cfg : ICfg) (b i : Nat) (blk : Block VReg) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) (ops : List (Operand VReg)) (clob : List IxCC.X86.GPR)
    (isMove : Bool) (blkEdits : Array (Nat × Edit)) (s : ISt) :
    Except String (List Loc × Array (Nat × Edit) × ISt) :=
  let st := s.cur
  let opsA := ops.toArray
  let usedHere : List Nat := ops.filterMap fun o =>
    if o.kind == .use then let u := cfg.g.vmap.get0 o.v; if u != 0 then some u else none else none
  let tied : List Nat := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
  let blocked0 : UInt16 := clob.foldl (fun m r => m ||| gprBit r) 0
  let p0 : IPlan :=
    { b, i, blk, liveOutB, lastUse, st, usedHere, homeAfter := st.home
      needMid := Array.replicate 16 none, after := Array.replicate 16 none
      moves := #[], blocked := blocked0, fixedReg := 0, fixedUse := Array.replicate 16 none }
  match placeFixedI cfg.g.vmap b i (!clob.isEmpty) ops 0 (Array.replicate ops.length none) p0 with
  | .error e => .error e
  | .ok (locs1, p1) =>
    let pool := allocScratch cfg.env.allowRbp
    match loadFixedUsesI cfg pool p1 s with
    | .error e => .error e
    | .ok (p2, s2) =>
      match loadStackUsesI cfg ops 0 p2 s2 with
      | .error e => .error e
      | .ok (p3, s3) =>
        let (p4, reloc) := buildRelocPlan st pool p3 #[]
        let otherOps := ops.zipIdx.filter fun (o, j) =>
          o.kind == .use && !tied.contains j && (o.con == .reg || o.con == .any)
        let orderedUses := otherOps.filter (·.1.con == .reg) ++ otherOps.filter (·.1.con == .any)
        match placeOtherUsesI cfg orderedUses [] locs1 p4 s3 with
        | .error e => .error e
        | .ok (locs2, p5, s4) =>
          let coldCall := blk.cold && !clob.isEmpty
          let (p6, s5) := relocateClobberedI cfg coldCall (!clob.isEmpty) reloc.toList p5 s4
          match placeDefsI cfg opsA b i isMove ops 0 locs2 p6 s5 with
          | .error e => .error e
          | .ok (locs3, p7, s6) =>
            let p8 := keepFixedUsesAfter pool p7
            match extractLocsOpt locs3.toList [] with
            | none => .error s!"block {b} inst {i}: operand has no location"
            | some ls =>
              let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                    edits, locs, termLocs, certs, entry, cur := _ } := s6
              let (blkEdits1, nextSlot', cyc', sav') :=
                if p8.moves.isEmpty then (blkEdits, nextSlot, cycleSlot, saveSlot)
                else
                  let isDst (r : IxCC.X86.GPR) : Bool := p8.moves.any (·.1 == .reg r)
                  let free := pool.filter fun r => st.isFree r && (p8.needMid[ix r]?.join).isNone && !isDst r
                  let (free', victim) := chooseScratchDet cfg.env.allowRbp free fun r => !st.isFree r
                  let (ed, ns', c', sv') := resolveMovesState p8.moves free' victim nextSlot cycleSlot saveSlot
                  let be1 := if ed.isEmpty then blkEdits else pushEditsAt i ed ed.size 0 blkEdits
                  (be1, ns', c', sv')
              let occ := buildNextOcc pool p8.after liveOutB lastUse i
              let home := p8.homeAfter.filter fun u => liveAfterClean liveOutB lastUse i u
              let s7 : ISt :=
                { homes, slotRemap, slotOwners, nextSlot := nextSlot', cycleSlot := cyc', saveSlot := sav',
                  edits, locs, termLocs, certs, entry, cur := { occ, home } }
              .ok (ls, blkEdits1, s7)

private def isEntryPrefixLoop (f : Func VReg) (preds : Array (List Label)) : Nat → Label → Bool
  | 0, cur => cur == 0
  | fuel + 1, cur =>
    if cur == 0 then true
    else match f.blocks[cur]? with
      | none => false
      | some blk =>
        if blk.body.any (fun | .call .. => true | _ => false) then false
        else match preds[cur]?.getD [] with
          | [p] => isEntryPrefixLoop f preds fuel p
          | _ => false

private def decideEntryJoinI (cfg : ICfg) (fromBlock s : Label) (X : RegSt) (args : List VReg) : RegSt :=
  match cfg.f.blocks[s]? with
  | none => {}
  | some blk =>
    let live := cfg.g.liveIn[s]?.getD []
    let entryHeader := isEntryPrefixLoop cfg.f cfg.g.preds 4 fromBlock &&
      blk.term.edges.length ≥ 2 && !blk.body.any (fun | .call .. => true | _ => false)
    let csRegs := calleeSavedRegsFor cfg.env.allowRbp
    let keepAbi : List (Nat × IxCC.X86.GPR) :=
      if !entryHeader then []
      else
        ((blk.params.zip args).zipIdx).foldl (init := []) fun km ((p, a), pIdx) =>
          let up := cfg.g.vmap.get0 p
          let ua := cfg.g.vmap.get0 a
          if up == 0 || !nsetMem up live then km
          else match X.regOf ua with
            | none => km
            | some rIn =>
              if csRegs.contains rIn then km
              else match targetRegI cfg up with
                | none => (up, rIn) :: km
                | some qIrc =>
                  if !csRegs.contains qIrc then km
                  else
                    let otherUsesQ := (cfg.g.preds[s]?.getD []).any fun pred =>
                      pred != fromBlock &&
                        ((cfg.f.blocks[pred]?.map (·.term.edges)).getD []).any fun e' =>
                          e'.target == s &&
                            match e'.args[pIdx]? with
                            | some a' => targetRegI cfg (cfg.g.vmap.get0 a') == some qIrc
                            | none => false
                    if !otherUsesQ then (up, rIn) :: km else km
    let liveSorted := msortList (fun a b =>
      let wa := weightI cfg a
      let wb := weightI cfg b
      wa > wb || (wa == wb && vregOfNode cfg.g.vregs cfg.g.numColors a < vregOfNode cfg.g.vregs cfg.g.numColors b)) live
    let E1 := liveSorted.foldl (init := ({} : RegSt)) fun E u =>
      if (assocGet u keepAbi).isSome then E
      else match targetRegI cfg u with
        | some r =>
          if E.isFree r then E.put u r
          else match pickRegI cfg E.isFree (some r) (isCrossCallI cfg u) (some u) with
            | some q => E.put u q
            | none => { E with home := nsetInsert u E.home }
        | none => { E with home := nsetInsert u E.home }
    liveSorted.foldl (init := E1) fun E u =>
      match assocGet u keepAbi with
      | none => E
      | some rIn =>
        if E.isFree rIn then E.put u rIn
        else match pickRegI cfg E.isFree (targetRegI cfg u) (isCrossCallI cfg u) (some u) with
          | some q => E.put u q
          | none => { E with home := nsetInsert u E.home }

private def decideEntryUniqueI (cfg : ICfg) (s : Label) (X : RegSt) (paramArgs : List (Nat × Nat)) : RegSt :=
  match cfg.f.blocks[s]? with
  | none => {}
  | some blk =>
    let live := cfg.g.liveIn[s]?.getD []
    let paramNodes := blk.params.map cfg.g.vmap.get0
    let nonParams := msortList (fun a b =>
      let wa := weightI cfg a
      let wb := weightI cfg b
      wa > wb || (wa == wb && vregOfNode cfg.g.vregs cfg.g.numColors a < vregOfNode cfg.g.vregs cfg.g.numColors b))
      (live.filter fun u => !paramNodes.contains u)
    let E1 := nonParams.foldl (init := ({} : RegSt)) fun E u =>
      let E' := match X.regOf u with
        | some r => E.put u r
        | none => { E with home := nsetInsert u E.home }
      if nsetMem u X.home then { E' with home := nsetInsert u E'.home } else E'
    paramArgs.foldl (init := E1) fun E (up, ua) =>
      if up == 0 || !nsetMem up live then E
      else
        let hint := targetRegI cfg up
        let cross := isCrossCallI cfg up
        match X.regOf ua with
        | some r =>
          if E.isFree r then E.put up r
          else match pickRegI cfg E.isFree hint cross (some up) with
            | some q => E.put up q
            | none => { E with home := nsetInsert up E.home }
        | none =>
          if hint.isNone then { E with home := nsetInsert up E.home }
          else match pickRegI cfg E.isFree hint cross (some up) with
            | some q => E.put up q
            | none => { E with home := nsetInsert up E.home }

private def argOfParam (paramArgs : List (Nat × Nat)) (u : Nat) : Nat :=
  match assocGet u paramArgs with
  | some ua => ua
  | none => u

private def edgeMovesRegsI (cfg : ICfg) (X E : RegSt) (paramArgs : List (Nat × Nat)) :
    List IxCC.X86.GPR → Array (Loc × Loc) → ISt → Except String (Array (Loc × Loc) × ISt)
  | [], ms, s => .ok (ms, s)
  | r :: rest, ms, s =>
    match E.get r with
    | none => edgeMovesRegsI cfg X E paramArgs rest ms s
    | some u =>
      let src := argOfParam paramArgs u
      if X.get r != some src then
        match srcInI cfg X src s with
        | .error e => .error e
        | .ok (sl, s1) => edgeMovesRegsI cfg X E paramArgs rest (ms.push (.reg r, sl)) s1
      else edgeMovesRegsI cfg X E paramArgs rest ms s

private def edgeMovesHomesI (cfg : ICfg) (X : RegSt) (paramNodes : List Nat) (paramArgs : List (Nat × Nat)) :
    List Nat → Array (Loc × Loc) → ISt → Except String (Array (Loc × Loc) × ISt)
  | [], ms, s => .ok (ms, s)
  | u :: rest, ms, s =>
    let src := argOfParam paramArgs u
    if paramNodes.contains u then
      let (h, s1) := homeOfI cfg u s
      let (sameHome, s2) :=
        if nsetMem src X.home then
          let (hs, s') := homeOfI cfg src s1
          (hs == h, s')
        else (false, s1)
      if sameHome then edgeMovesHomesI cfg X paramNodes paramArgs rest ms s2
      else match srcInI cfg X src s2 with
        | .error e => .error e
        | .ok (sl, s3) =>
          edgeMovesHomesI cfg X paramNodes paramArgs rest (if sl != h then ms.push (h, sl) else ms) s3
    else if !nsetMem u X.home then
      let (h, s1) := homeOfI cfg u s
      match srcInI cfg X u s1 with
      | .error e => .error e
      | .ok (sl, s2) => edgeMovesHomesI cfg X paramNodes paramArgs rest (ms.push (h, sl)) s2
    else edgeMovesHomesI cfg X paramNodes paramArgs rest ms s

private def locsInI (cfg : ICfg) (rs : RegSt) (u : Nat) (s : ISt) : List Loc × ISt :=
  let rl := (rs.regOf u).map Loc.reg |>.toList
  if nsetMem u rs.home then
    let (h, s1) := homeOfI cfg u s
    (rl ++ [h], s1)
  else (rl, s)

private def certFromExitI (cfg : ICfg) (paramNodes : List Nat) (paramArgs : List (Nat × Nat))
    (live : List Nat) (X : RegSt) (s : ISt) : List (Loc × List VReg) × ISt :=
  let (f1, s1) := live.foldl (init := ([], s)) fun (fs, st) u =>
    if paramNodes.contains u then (fs, st)
    else
      let v := vregOfNode cfg.g.vregs cfg.g.numColors u
      let (ls, st1) := locsInI cfg X u st
      (ls.foldl (fun a l => (l, [v]) :: a) fs, st1)
  paramArgs.foldl (init := (f1, s1)) fun (fs, st) (up, ua) =>
    if up != 0 && nsetMem up live then
      let vp := vregOfNode cfg.g.vregs cfg.g.numColors up
      let (ls, st1) := locsInI cfg X ua st
      (ls.foldl (fun acc l => (l, [vp]) :: acc) fs, st1)
    else (fs, st)

private def certOfI (cfg : ICfg) (E : RegSt) (s : ISt) : List (Loc × List VReg) × ISt :=
  let pool := allocScratch cfg.env.allowRbp
  let f1 := pool.foldl (init := []) fun fs r =>
    match E.get r with
    | some u => (.reg r, [vregOfNode cfg.g.vregs cfg.g.numColors u]) :: fs
    | none => fs
  E.home.foldl (init := (f1, s)) fun (fs, st) u =>
    let (h, st1) := homeOfI cfg u st
    ((h, [vregOfNode cfg.g.vregs cfg.g.numColors u]) :: fs, st1)

private def takeEdgeI (cfg : ICfg) (b nb nEdges : Nat) (X : RegSt) (e : Edge VReg)
    (blkEdits : Array (Nat × Edit)) (s : ISt) : Except String (Array (Nat × Edit) × ISt) :=
  let tgt := e.target
  match cfg.f.blocks[tgt]? with
  | none => .error s!"block {b}: edge to missing block {tgt}"
  | some blk =>
    let unique := (cfg.g.preds[tgt]?.getD []).length == 1
    if !unique && nEdges != 1 then .error s!"block {b}: critical edge to block {tgt}"
    else
      let live := cfg.g.liveIn[tgt]?.getD []
      let paramNodes := blk.params.map cfg.g.vmap.get0
      let paramArgs := (blk.params.zip e.args).map fun (p, a) => (cfg.g.vmap.get0 p, cfg.g.vmap.get0 a)
      let X' := X.restrict fun u =>
        (nsetMem u live && !paramNodes.contains u) ||
          paramArgs.any fun (up, ua) => ua == u && nsetMem up live
      let (E, s1) :=
        match s.entry[tgt]?.join with
        | some E => (E, s)
        | none =>
          let E := if unique then decideEntryUniqueI cfg tgt X' paramArgs else decideEntryJoinI cfg b tgt X' e.args
          let (cert, s0) := if unique then certFromExitI cfg paramNodes paramArgs live X' s else certOfI cfg E s
          let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                edits, locs, termLocs, certs, entry, cur } := s0
          (E, { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                edits, locs, termLocs, certs := certs.set! tgt (some cert),
                entry := entry.set! tgt (some E), cur })
      let pool := allocScratch cfg.env.allowRbp
      match edgeMovesRegsI cfg X' E paramArgs pool #[] s1 with
      | .error err => .error err
      | .ok (ms1, s2) =>
        match edgeMovesHomesI cfg X' paramNodes paramArgs E.home ms1 s2 with
        | .error err => .error err
        | .ok (moves, s3) =>
          if moves.isEmpty then .ok (blkEdits, s3)
          else
            let free := pool.filter fun r => X'.isFree r && E.isFree r
            let (free', victim) := chooseScratchDet cfg.env.allowRbp free fun r => !X'.isFree r
            let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                  edits, locs, termLocs, certs, entry, cur } := s3
            let (ed, nextSlot', cyc', sav') :=
              resolveMovesState moves free' victim nextSlot cycleSlot saveSlot
            let (blkEdits1, edits1) :=
              if unique then
                if tgt == b then (prependEditsAt 0 ed blkEdits, edits)
                else
                  let oldT := edits[tgt]?.getD #[]
                  let editsTmp := edits.set! tgt #[]
                  (blkEdits, editsTmp.set! tgt (prependEditsAt 0 ed oldT))
              else
                (pushEditsAt nb ed ed.size 0 blkEdits, edits)
            .ok (blkEdits1, { homes, slotRemap, slotOwners, nextSlot := nextSlot',
                              cycleSlot := cyc', saveSlot := sav', edits := edits1,
                              locs, termLocs, certs, entry, cur })

private def takeEdgesI (cfg : ICfg) (b nb nEdges : Nat) (X : RegSt) :
    List (Edge VReg) → Array (Nat × Edit) → ISt → Except String (Array (Nat × Edit) × ISt)
  | [], blkEdits, s => .ok (blkEdits, s)
  | e :: rest, blkEdits, s =>
    match takeEdgeI cfg b nb nEdges X e blkEdits s with
    | .error err => .error err
    | .ok (be1, s1) => takeEdgesI cfg b nb nEdges X rest be1 s1

private def allocBlockInstsI (cfg : ICfg) (b : Label) (blk : Block VReg) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) :
    Nat → Nat → Array (List Loc) → Array (Nat × Edit) → ISt →
    Except String (Array (List Loc) × Array (Nat × Edit) × ISt)
  | 0, _, blkLocs, blkEdits, s => .ok (blkLocs, blkEdits, s)
  | fuel + 1, i, blkLocs, blkEdits, s =>
    match blk.body[i]? with
    | none => .ok (blkLocs, blkEdits, s)
    | some inst =>
      let clob := match inst with | .call g .. => cfg.env.clobbers g | _ => []
      let isMove := match inst with | .move .. => true | _ => false
      match allocAtI cfg b i blk liveOutB lastUse inst.operands clob isMove blkEdits s with
      | .error e => .error e
      | .ok (ls, be1, s1) => allocBlockInstsI cfg b blk liveOutB lastUse fuel (i + 1) (blkLocs.push ls) be1 s1

private def allocBlocksI (cfg : ICfg) (order : Array Label) : Nat → Nat → ISt → Except String ISt
  | 0, _, s => .ok s
  | fuel + 1, idx, s =>
    if idx < order.size then
      let b := order.getD idx 0
      match cfg.f.blocks[b]?, s.entry[b]?.join with
      | some blk, some E =>
        let nb := blk.body.size
        let liveOutB := cfg.g.liveOut[b]?.getD []
        let lastUse := computeBlockLastUse cfg.g.vmap blk
        let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
              edits, locs, termLocs, certs, entry, cur := _ } := s
        let blkEdits0 := edits[b]?.getD #[]
        let edits0 := edits.set! b #[]
        let s0 : ISt :=
          { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
            edits := edits0, locs, termLocs, certs, entry, cur := E }
        match allocBlockInstsI cfg b blk liveOutB lastUse nb 0 (Array.emptyWithCapacity nb) blkEdits0 s0 with
        | .error e => .error e
        | .ok (blkLocs, be1, s1) =>
          match allocAtI cfg b nb blk liveOutB lastUse blk.term.operands [] false be1 s1 with
          | .error e => .error e
          | .ok (tl, be2, s2) =>
            let edges := blk.term.edges
            match takeEdgesI cfg b nb edges.length s2.cur edges be2 s2 with
            | .error e => .error e
            | .ok (be3, s3) =>
              let { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                    edits, locs, termLocs, certs, entry, cur } := s3
              let s4 : ISt :=
                { homes, slotRemap, slotOwners, nextSlot, cycleSlot, saveSlot,
                  edits := edits.set! b be3, locs := locs.set! b blkLocs,
                  termLocs := termLocs.set! b tl, certs, entry, cur }
              allocBlocksI cfg order fuel (idx + 1) s4
      | _, _ => .error s!"block {b} is not reached"
    else .ok s

private def computeUsedHotCS (f : Func VReg) (g : CGraph) (col : ColorRes) : UInt16 :=
  let addU (m : UInt16) (u : Nat) : UInt16 :=
    match col.color[u]?.join with
    | some c => if isCalleeSavedColorK g.numColors c then m ||| colorBit c else m
    | none => m
  f.blocks.foldl (init := (0 : UInt16)) fun mask blk =>
    if blk.cold then mask
    else
      let m1 := blk.body.foldl (init := mask) fun a inst =>
        inst.operands.foldl (init := a) fun a' o =>
          let u := g.vmap.get0 o.v
          if u != 0 then addU a' u else a'
      let m2 := blk.term.operands.foldl (init := m1) fun a o =>
        let u := g.vmap.get0 o.v
        if u != 0 then addU a u else a
      blk.params.foldl (init := m2) fun a p =>
        let u := g.vmap.get0 p
        if u != 0 then addU a u else a

private def buildOutputBlocksLoop (locs : Array (Array (List Loc))) (termLocs : Array (List Loc))
    (edits : Array (Array (Nat × Edit))) (certs : Array (Option (List (Loc × List VReg)))) :
    Nat → List BlockOut → List BlockOut
  | 0, acc => acc
  | b + 1, acc =>
    let bo : BlockOut :=
      { locs := (locs[b]?.getD #[]).toList
        termLocs := termLocs[b]?.getD []
        edits := (edits[b]?.getD #[]).toList
        cert := mergeFactsClean ((certs[b]?.join).getD []) }
    buildOutputBlocksLoop locs termLocs edits certs b (bo :: acc)

/-- Clean first-order Chaitin-Briggs IRC register allocator (`Func VReg → Except String Output`). -/
def graphColorRun (env : Xl.Env) (f : Func VReg) : Except String Output :=
  match buildGraphClean env f with
  | .error e => .error e
  | .ok g =>
    let effWeights := analyzeRematWeights f g
    let col := colorGraphClean g effWeights
    let usedHotCS := computeUsedHotCS f g col
    let cfg : ICfg := { f, g, col, env, order := lowGprBaseOrder env.allowRbp, usedHotCS }
    let n := f.blocks.size
    let live0 := g.liveIn[0]?.getD []
    let (homes0, E0, certRev) :=
      f.params.zipIdx.foldl (init := (Array.replicate g.numNodes none, ({} : RegSt), []))
        fun (hm, E, ct) (p, idx) =>
          let pl := Xl.paramLoc idx
          let ct' := (pl, [p]) :: ct
          let u := g.vmap.get0 p
          let isLive0 := u != 0 && nsetMem u live0
          match pl with
          | .reg r => (hm, if isLive0 then E.put u r else E, ct')
          | l =>
            let hm1 := if u != 0 then hm.set! u (some l) else hm
            let E1 := if isLive0 then { E with home := nsetInsert u E.home } else E
            (hm1, E1, ct')
    let st0 : ISt :=
      { homes := homes0
        slotRemap := Array.replicate col.numSpillSlots none
        slotOwners := #[]
        nextSlot := 0
        cycleSlot := none
        saveSlot := none
        edits := Array.replicate n #[]
        locs := Array.replicate n #[]
        termLocs := Array.replicate n []
        certs := (Array.replicate n none).set! 0 (some certRev.reverse)
        entry := (Array.replicate n none).set! 0 (some E0)
        cur := {} }
    match allocBlocksI cfg g.order g.order.size 0 st0 with
    | .error e => .error e
    | .ok stF =>
      let blocks := buildOutputBlocksLoop stF.locs stF.termLocs stF.edits stF.certs n []
      .ok { blocks, numSlots := stF.nextSlot }

/-! ## Part 5: Fast First-Order SSA Linear Scan (`linearScanRun`, Zero `Std.HashMap` / Zero Bignums) -/

private structure ScanInfo where
  numColors    : Nat
  vregs        : Array VReg
  vmap         : VRegMap
  numNodes     : Nat
  order        : Array Label
  preds        : Array (List Label)
  depth        : Array Nat
  liveIn       : Array (List Nat)
  liveOut      : Array (List Nat)
  crossCall    : Array Bool
  callClobMask : Array UInt16
  spans        : Array (Array (Nat × Nat × Nat))
  weight       : Array Nat
  fixedHint    : Array (Option IxCC.X86.GPR)

private def anTouchSpan (lo hi : Array Nat) (touched : Array Nat) (u pos : Nat) :
    Array Nat × Array Nat × Array Nat :=
  let l0 := lo[u]?.getD 1000000000
  let h0 := hi[u]?.getD 0
  if l0 == 1000000000 then
    (lo.set! u pos, hi.set! u pos, touched.push u)
  else
    let lo1 := if pos < l0 then lo.set! u pos else lo
    let hi1 := if pos > h0 then hi.set! u pos else hi
    (lo1, hi1, touched)

private def anTouchList (vmap : VRegMap) (pos : Nat) :
    List VReg → Array Nat → Array Nat → Array Nat → Array Nat × Array Nat × Array Nat
  | [], lo, hi, tc => (lo, hi, tc)
  | x :: rest, lo, hi, tc =>
    let u := vmap.get0 x
    if u != 0 then
      let (lo1, hi1, tc1) := anTouchSpan lo hi tc u pos
      anTouchList vmap pos rest lo1 hi1 tc1
    else anTouchList vmap pos rest lo hi tc

private def anTouchNodes (pos : Nat) :
    List Nat → Array Nat → Array Nat → Array Nat → Array Nat × Array Nat × Array Nat
  | [], lo, hi, tc => (lo, hi, tc)
  | u :: rest, lo, hi, tc =>
    let (lo1, hi1, tc1) := anTouchSpan lo hi tc u pos
    anTouchNodes pos rest lo1 hi1 tc1

private def anSpansOps (vmap : VRegMap) (db pos : Nat) :
    List (Operand VReg) → Array Nat → Array Nat → Array Nat → Array Nat → Array (Option IxCC.X86.GPR) →
    Array Nat × Array Nat × Array Nat × Array Nat × Array (Option IxCC.X86.GPR)
  | [], lo, hi, tc, wt, fh => (lo, hi, tc, wt, fh)
  | o :: rest, lo, hi, tc, wt, fh =>
    let u := vmap.get0 o.v
    if u == 0 then anSpansOps vmap db pos rest lo hi tc wt fh
    else
      let (lo1, hi1, tc1) := anTouchSpan lo hi tc u pos
      let wt1 := addNatAt wt u (spillWeight db o)
      let fh1 := match o.con with
        | .fixed r => if o.kind == .use && (fh[u]?.join).isNone then fh.set! u (some r) else fh
        | _ => fh
      anSpansOps vmap db pos rest lo1 hi1 tc1 wt1 fh1

private def anSpansInsts (vmap : VRegMap) (blk : Block VReg) (db : Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat → Array (Option IxCC.X86.GPR) →
    Array Nat × Array Nat × Array Nat × Array Nat × Array (Option IxCC.X86.GPR)
  | 0, _, lo, hi, tc, wt, fh => (lo, hi, tc, wt, fh)
  | fuel + 1, i, lo, hi, tc, wt, fh =>
    let (lo1, hi1, tc1, wt1, fh1) := anSpansOps vmap db (i + 1) (opsAt blk i) lo hi tc wt fh
    anSpansInsts vmap blk db fuel (i + 1) lo1 hi1 tc1 wt1 fh1

private def flushTouchedSpans (b : Nat) (touched : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → Array (Array (Nat × Nat × Nat)) →
    Array Nat × Array Nat × Array (Array (Nat × Nat × Nat))
  | 0, _, lo, hi, spans => (lo, hi, spans)
  | fuel + 1, idx, lo, hi, spans =>
    if idx < touched.size then
      let u := touched.getD idx 0
      let l := lo[u]?.getD 0
      let r := hi[u]?.getD l
      let spans1 := pushAt spans u (b, l, r)
      flushTouchedSpans b touched fuel (idx + 1) (lo.set! u 1000000000) (hi.set! u 0) spans1
    else (lo, hi, spans)

private def anBlocksLoop (env : Xl.Env) (f : Func VReg) (vmap : VRegMap)
    (depth : Array Nat) (liveIn liveOut : Array (List Nat)) (order : Array Label) :
    Nat → Nat → Array Bool → Array UInt16 → Array (Array (Nat × Nat × Nat)) →
    Array Nat → Array (Option IxCC.X86.GPR) → Array Nat → Array Nat →
    Array Bool × Array UInt16 × Array (Array (Nat × Nat × Nat)) × Array Nat × Array (Option IxCC.X86.GPR)
  | 0, _, cc, cm, spans, wt, fh, _, _ => (cc, cm, spans, wt, fh)
  | fuel + 1, idx, cc, cm, spans, wt, fh, lo, hi =>
    if idx < order.size then
      let b := order.getD idx 0
      match f.blocks[b]? with
      | none => anBlocksLoop env f vmap depth liveIn liveOut order fuel (idx + 1) cc cm spans wt fh lo hi
      | some blk =>
        let nb := blk.body.size
        let db := depth[b]?.getD 0
        let live0 := blk.term.operands.foldl (init := liveOut[b]?.getD []) fun s o =>
          if o.kind == .define then let u := vmap.get0 o.v; if u != 0 then nsetErase u s else s else s
        let live1 := blk.term.operands.foldl (init := live0) fun s o =>
          if o.kind == .use then let u := vmap.get0 o.v; if u != 0 then nsetInsert u s else s else s
        let (cc1, cm1) := prepassCallsWalk env vmap blk nb live1 cc cm
        let (lo0, hi0, tc0) := anTouchNodes 0 (liveIn[b]?.getD []) lo hi #[]
        let (lo1, hi1, tc1) := anTouchList vmap 0 blk.params lo0 hi0 tc0
        let (lo2, hi2, tc2, wt1, fh1) := anSpansInsts vmap blk db (nb + 1) 0 lo1 hi1 tc1 wt fh
        let (lo3, hi3, tc3) := anTouchList vmap (nb + 1) blk.term.edgeUses lo2 hi2 tc2
        let (lo4, hi4, tc4) := anTouchNodes (nb + 1) (liveOut[b]?.getD []) lo3 hi3 tc3
        let (lo5, hi5, tc5) := blk.term.edges.foldl (init := (lo4, hi4, tc4)) fun (l, hh, tc) e =>
          match f.blocks[e.target]? with
          | none => (l, hh, tc)
          | some succ =>
            let (l1, h1, tc1) := anTouchList vmap nb succ.params l hh tc
            anTouchList vmap (nb + 1) succ.params l1 h1 tc1
        let (lo6, hi6, spans1) := flushTouchedSpans b tc5 tc5.size 0 lo5 hi5 spans
        anBlocksLoop env f vmap depth liveIn liveOut order fuel (idx + 1) cc1 cm1 spans1 wt1 fh1 lo6 hi6
    else (cc, cm, spans, wt, fh)

private def analyseScanClean (env : Xl.Env) (f : Func VReg) : Except String ScanInfo :=
  let n := f.blocks.size
  if n == 0 then .error "a function without blocks"
  else match collectVRegsClean env f false with
  | .error e => .error e
  | .ok (vregs, vmap) =>
    let (order, rpoPos, preds, edgeCnt) := rpoAndPredsClean f.blocks
    if order.size != n then .error "unreachable blocks"
    else
      let (depth, _) := loopDepthClean order rpoPos preds n edgeCnt
      match exactLivenessDense vmap f order preds with
      | .error e => .error e
      | .ok (liveIn, liveOut) =>
        let numColors := numColorsOf env.allowRbp
        let numNodes := numColors + vregs.size
        let (cc, cm, spans, wt, fh) :=
          anBlocksLoop env f vmap depth liveIn liveOut order order.size 0
            (Array.replicate numNodes false) (Array.replicate numNodes 0)
            (Array.replicate numNodes #[]) (Array.replicate numNodes 0)
            (Array.replicate numNodes none) (Array.replicate numNodes 1000000000)
            (Array.replicate numNodes 0)
        .ok { numColors, vregs, vmap, numNodes, order, preds, depth, liveIn, liveOut,
              crossCall := cc, callClobMask := cm, spans, weight := wt, fixedHint := fh }

private structure LCfg where
  f     : Func VReg
  info  : ScanInfo
  env   : Xl.Env
  order : List IxCC.X86.GPR

private structure LSt where
  homes      : Array (Option Loc)
  slotOwners : Array (List Nat)
  nextSlot   : Nat
  cycleSlot  : Option Nat
  saveSlot   : Option Nat
  edits      : Array (Array (Nat × Edit))
  locs       : Array (Array (List Loc))
  termLocs   : Array (List Loc)
  certs      : Array (Option (List (Loc × List VReg)))
  entry      : Array (Option RegSt)
  hints      : Array (Option IxCC.X86.GPR)
  cur        : RegSt
  slotSpans  : Array (Array (Nat × Nat × Nat))

private def addSlotSpansArr (k : Nat)
    (spans : Array (Nat × Nat × Nat)) :
    Nat → Nat → Array (Array (Nat × Nat × Nat)) → Array (Array (Nat × Nat × Nat))
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    match spans[j]? with
    | some (b, l, r) => addSlotSpansArr k spans fuel (j + 1) (pushAt acc b (k, l, r))
    | none => acc

private def markBusySpans (slotSpans : Array (Array (Nat × Nat × Nat)))
    (spans : Array (Nat × Nat × Nat)) : Nat → Nat → Array Bool → Array Bool
  | 0, _, busy => busy
  | fuel + 1, j, busy =>
    match spans[j]? with
    | some (b, l, r) =>
      let busy1 := (slotSpans[b]?.getD #[]).foldl (init := busy) fun bs (k, l2, r2) =>
        if l ≤ r2 && l2 ≤ r then bs.set! k true else bs
      markBusySpans slotSpans spans fuel (j + 1) busy1
    | none => busy

private def findFreeScanSlot (slotOwners : Array (List Nat)) (busy : Array Bool) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if !(busy[k]?.getD false) && !(slotOwners[k]?.getD []).isEmpty then some k
    else findFreeScanSlot slotOwners busy fuel (k + 1)

private def homeOfL (cfg : LCfg) (u : Nat) (s : LSt) : Loc × LSt :=
  match s.homes[u]?.join with
  | some l => (l, s)
  | none =>
    let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
          edits, locs, termLocs, certs, entry, hints, cur, slotSpans } := s
    let spans := cfg.info.spans[u]?.getD #[]
    let busy := markBusySpans slotSpans spans spans.size 0 (Array.replicate nextSlot false)
    match findFreeScanSlot slotOwners busy nextSlot 0 with
    | some k =>
      let ss1 := addSlotSpansArr k spans spans.size 0 slotSpans
      (.slot k, { homes := homes.set! u (some (.slot k)), slotOwners := consAt slotOwners k u,
                  nextSlot, cycleSlot, saveSlot, edits, locs, termLocs, certs, entry, hints, cur, slotSpans := ss1 })
    | none =>
      let k := nextSlot
      let owners := (slotOwners ++ Array.replicate (k + 1 - slotOwners.size) []).set! k [u]
      let ss1 := addSlotSpansArr k spans spans.size 0 slotSpans
      (.slot k, { homes := homes.set! u (some (.slot k)), slotOwners := owners,
                  nextSlot := k + 1, cycleSlot, saveSlot, edits, locs, termLocs, certs, entry, hints, cur, slotSpans := ss1 })

private def srcInL (cfg : LCfg) (rs : RegSt) (u : Nat) (s : LSt) : Except String (Loc × LSt) :=
  match rs.regOf u with
  | some r => .ok (.reg r, s)
  | none =>
    if nsetMem u rs.home then .ok (homeOfL cfg u s)
    else .error s!"scan: v{vregOfNode cfg.info.vregs cfg.info.numColors u} has no location"

private def orderForL (cfg : LCfg) (acrossCall : Bool) (uOpt : Option Nat) : List IxCC.X86.GPR :=
  if !acrossCall then cfg.order
  else
    let base := crossCallOrderFor cfg.env.allowRbp
    let cm := match uOpt with | some u => cfg.info.callClobMask[u]?.getD 0 | none => 0
    if cm == 0 then base
    else
      let survives (r : IxCC.X86.GPR) : Bool :=
        match gprToColorIn cfg.env.allowRbp r with | some c => (cm &&& colorBit c) == 0 | none => false
      base.filter survives ++ base.filter (!survives ·)

private def pickRegL (cfg : LCfg) (ok : IxCC.X86.GPR → Bool) (hint : Option IxCC.X86.GPR)
    (acrossCall : Bool) (uOpt : Option Nat) : Option IxCC.X86.GPR :=
  match hint with
  | some h => if ok h then some h else (orderForL cfg acrossCall uOpt).find? ok
  | none => (orderForL cfg acrossCall uOpt).find? ok

private def hintForL (cfg : LCfg) (s : LSt) (u : Nat) : Option IxCC.X86.GPR :=
  match s.hints[u]?.join with
  | some r => some r
  | none =>
    match cfg.info.fixedHint[u]?.join with
    | some r =>
      if !(cfg.info.crossCall[u]?.getD false) then some r
      else match gprToColorIn cfg.env.allowRbp r with
        | some c => if ((cfg.info.callClobMask[u]?.getD 0) &&& colorBit c) == 0 then some r else none
        | none => none
    | none => none

private def evictL (cfg : LCfg) (ok : IxCC.X86.GPR → Bool) (p : IPlan) (s : LSt) :
    Option IxCC.X86.GPR × IPlan × LSt :=
  let pool := allocScratch cfg.env.allowRbp
  let cands := pool.foldl (init := #[]) fun acc r =>
    match p.after[ix r]?.join, p.needMid[ix r]?.join with
    | some u, some u' =>
      if u == u' && p.st.get r == some u && !p.usedHere.contains u &&
         !hasBit p.fixedReg r && !hasBit p.blocked r && ok r then
        acc.push (r, u)
      else acc
    | _, _ => acc
  match cands[0]? with
  | none => (none, p, s)
  | some c0 =>
    let scoreOf (u : Nat) : Nat :=
      let d := nextUseClean p.blk (vregOfNode cfg.info.vregs cfg.info.numColors u) p.i
      let w := cfg.info.weight[u]?.getD 1
      let homed := nsetMem u p.st.home || nsetMem u p.homeAfter
      ((w * 1024) / (d + 1)) * 2 + (if homed then 0 else 1)
    let (r, u, _) := cands.foldl (init := (c0.1, c0.2, scoreOf c0.2)) fun (br, bu, bk) (cr, cu) =>
      let k := scoreOf cu
      if k < bk then (cr, cu, k) else (br, bu, bk)
    let (p1, s1) :=
      if !(nsetMem u p.st.home || nsetMem u p.homeAfter) then
        let (h, s') := homeOfL cfg u s
        (addPlanMove h (.reg r) p, s')
      else (p, s)
    let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
    (some r, { b, i, blk, liveOutB, lastUse, st, usedHere,
               needMid := needMid.set! (ix r) none, after := after.set! (ix r) none,
               homeAfter := nsetInsert u homeAfter, moves, blocked, fixedReg, fixedUse }, s1)

private def grabL (cfg : LCfg) (hint : Option IxCC.X86.GPR) (acrossCall : Bool)
    (uOpt : Option Nat) (p : IPlan) (s : LSt) : Except String (IxCC.X86.GPR × IPlan × LSt) :=
  let ok (r : IxCC.X86.GPR) : Bool :=
    (p.needMid[ix r]?.join).isNone && (p.after[ix r]?.join).isNone &&
    !hasBit p.blocked r && !hasBit p.fixedReg r
  match pickRegL cfg ok hint acrossCall uOpt with
  | some r => .ok (r, p, s)
  | none =>
    match evictL cfg (fun _ => true) p s with
    | (some r, p1, s1) => .ok (r, p1, s1)
    | (none, _, _) => .error s!"scan block {p.b} inst {p.i}: no register free"

private def grabLateL (cfg : LCfg) (hint : Option IxCC.X86.GPR) (acrossCall preferDying : Bool)
    (uOpt : Option Nat) (p : IPlan) (s : LSt) : Option IxCC.X86.GPR × IPlan × LSt :=
  let pool := allocScratch cfg.env.allowRbp
  let ok (r : IxCC.X86.GPR) : Bool :=
    (p.after[ix r]?.join).isNone && !hasBit p.blocked r && !hasBit p.fixedReg r
  if preferDying && hint.isNone then
    match pool.find? fun r => ok r && (p.needMid[ix r]?.join).isSome with
    | some r => (some r, p, s)
    | none => match pickRegL cfg ok hint acrossCall uOpt with | some r => (some r, p, s) | none => evictL cfg (fun _ => true) p s
  else
    match pickRegL cfg ok hint acrossCall uOpt with | some r => (some r, p, s) | none => evictL cfg (fun _ => true) p s

private def loadFixedUsesL (cfg : LCfg) : List IxCC.X86.GPR → IPlan → LSt → Except String (IPlan × LSt)
  | [], p, s => .ok (p, s)
  | r :: rest, p, s =>
    match p.fixedUse[ix r]?.join with
    | none => loadFixedUsesL cfg rest p s
    | some u =>
      let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p
      let p1 : IPlan := { b, i, blk, liveOutB, lastUse, st, usedHere, needMid := needMid.set! (ix r) (some u), after, homeAfter, moves, blocked, fixedReg, fixedUse }
      if p1.st.get r != some u then
        match srcInL cfg p1.st u s with
        | .error e => .error e
        | .ok (sl, s1) => loadFixedUsesL cfg rest (addPlanMove (.reg r) sl p1) s1
      else loadFixedUsesL cfg rest p1 s

private def loadStackUsesL (cfg : LCfg) : List (Operand VReg) → Nat → IPlan → LSt → Except String (IPlan × LSt)
  | [], _, p, s => .ok (p, s)
  | o :: rest, j, p, s =>
    if o.kind == .use && o.con == .stack then
      let u := cfg.info.vmap.get0 o.v
      match srcInL cfg p.st u s with
      | .error e => .error e
      | .ok (sl, s1) => loadStackUsesL cfg rest (j + 1) (addPlanMove (Xl.argLoc j) sl p) s1
    else loadStackUsesL cfg rest (j + 1) p s

private def placeOtherUsesL (cfg : LCfg) :
    List (Operand VReg × Nat) → List (Nat × Loc) → Array (Option Loc) → IPlan → LSt →
    Except String (Array (Option Loc) × IPlan × LSt)
  | [], _, locs, p, s => .ok (locs, p, s)
  | (o, j) :: rest, useLoc, locs, p, s =>
    let u := cfg.info.vmap.get0 o.v
    let readable := match p.st.regOf u with
      | some r => let fu := p.fixedUse[ix r]?.join; if fu.isNone || fu == some u then some r else none
      | none => none
    let stepRes : Except String (Loc × IPlan × LSt) :=
      match o.con, assocGet u useLoc, readable with
      | .reg, some (.reg r), _ => .ok (.reg r, p, s)
      | .any, some l, _ => .ok (l, p, s)
      | .any, none, some r => .ok (.reg r, p, s)
      | .reg, _, some r => .ok (.reg r, p, s)
      | .any, none, none =>
        if nsetMem u p.st.home then let (h, s1) := homeOfL cfg u s; .ok (h, p, s1)
        else match grabL cfg none false none p s with
          | .error e => .error e
          | .ok (r, p1, s1) => match srcInL cfg p1.st u s1 with
            | .error e => .error e
            | .ok (sl, s2) => .ok (.reg r, addPlanMove (.reg r) sl p1, s2)
      | _, _, _ =>
        match grabL cfg (p.st.regOf u) false none p s with
        | .error e => .error e
        | .ok (r, p1, s1) => match srcInL cfg p1.st u s1 with
          | .error e => .error e
          | .ok (sl, s2) =>
            let p2 := addPlanMove (.reg r) sl p1
            let p3 := if liveAfterClean p2.liveOutB p2.lastUse p2.i u && !occContainsNode p2.after u 16 0 then
                setPlanAfter p2 r u else p2
            .ok (.reg r, p3, s2)
    match stepRes with
    | .error e => .error e
    | .ok (loc, p1, s1) =>
      let p2 := match loc with
        | .reg r =>
          let { b, i, blk, liveOutB, lastUse, st, usedHere, needMid, after, homeAfter, moves, blocked, fixedReg, fixedUse } := p1
          { b, i, blk, liveOutB, lastUse, st, usedHere, needMid := needMid.set! (ix r) (some u), after, homeAfter, moves, blocked, fixedReg, fixedUse }
        | _ => p1
      placeOtherUsesL cfg rest ((u, loc) :: useLoc) (locs.set! j (some loc)) p2 s1

private def relocateClobberedL (cfg : LCfg) (clobNonEmpty : Bool) :
    List (Nat × IxCC.X86.GPR) → IPlan → LSt → IPlan × LSt
  | [], p, s => (p, s)
  | (u, r) :: rest, p, s =>
    if occContainsNode p.after u 16 0 then relocateClobberedL cfg clobNonEmpty rest p s
    else
      let ok (q : IxCC.X86.GPR) : Bool :=
        (p.needMid[ix q]?.join).isNone && (p.after[ix q]?.join).isNone &&
        !hasBit p.blocked q && !hasBit p.fixedReg q
      match pickRegL cfg ok (hintForL cfg s u) (clobNonEmpty || (cfg.info.crossCall[u]?.getD false)) (some u) with
      | some q =>
        let p1 := addPlanMove (.reg q) (.reg r) p
        relocateClobberedL cfg clobNonEmpty rest (setPlanMidAfter p1 q u u) s
      | none =>
        let (p1, s1) :=
          if !(nsetMem u p.st.home || nsetMem u p.homeAfter) then
            let (hl, s') := homeOfL cfg u s
            (addPlanMove hl (.reg r) p, s')
          else (p, s)
        relocateClobberedL cfg clobNonEmpty rest (addPlanHome p1 u) s1

private def placeDefsL (cfg : LCfg) (opsA : Array (Operand VReg)) (b i : Nat) (isMove : Bool) :
    List (Operand VReg) → Nat → Array (Option Loc) → IPlan → LSt →
    Except String (Array (Option Loc) × IPlan × LSt)
  | [], _, locs, p, s => .ok (locs, p, s)
  | o :: rest, j, locs, p, s =>
    if o.kind != .define then placeDefsL cfg opsA b i isMove rest (j + 1) locs p s
    else
      let ux := cfg.info.vmap.get0 o.v
      let across := cfg.info.crossCall[ux]?.getD false
      let step : Except String (Array (Option Loc) × IPlan × LSt) :=
        match o.con with
        | .fixed r => .ok (locs, setPlanAfter p r ux, s)
        | .reuse k =>
          match opsA[k]? with
          | none => .error s!"scan block {b} inst {i}: bad reuse"
          | some ao =>
            let ua := cfg.info.vmap.get0 ao.v
            let inPlace := match p.st.regOf ua with
              | some r =>
                if !hasBit p.blocked r && !hasBit p.fixedReg r &&
                   (p.after[ix r]?.join).isNone &&
                   ((p.needMid[ix r]?.join).isNone || p.needMid[ix r]?.join == some ua) &&
                   !liveAfterClean p.liveOutB p.lastUse i ua then some r
                else none
              | none => none
            match inPlace with
            | some r => .ok ((locs.set! k (some (.reg r))).set! j (some (.reg r)), setPlanMidAfter p r ua ux, s)
            | none =>
              match grabL cfg ((hintForL cfg s ux).orElse fun _ => p.st.regOf ua) across (some ux) p s with
              | .error e => .error e
              | .ok (r, p1, s1) =>
                match srcInL cfg p1.st ua s1 with
                | .error e => .error e
                | .ok (sl, s2) =>
                  let p2 := addPlanMove (.reg r) sl p1
                  .ok ((locs.set! k (some (.reg r))).set! j (some (.reg r)), setPlanMidAfter p2 r ua ux, s2)
        | .reg | .any =>
          let srcCell := isMove && ((locs[0]?.join).map Loc.isCell).getD false
          if o.pos == .early then
            match grabL cfg (hintForL cfg s ux) across (some ux) p s with
            | .error e => .error e
            | .ok (r, p1, s1) => .ok (locs.set! j (some (.reg r)), setPlanAfter p1 r ux, s1)
          else
            let h0 := hintForL cfg s ux
            let hint := if isMove && h0.isNone then (opsA[0]?.bind fun o0 => p.st.regOf (cfg.info.vmap.get0 o0.v)) else h0
            match grabLateL cfg hint across (hint.isNone && !across) (some ux) p s with
            | (some r, p1, s1) => .ok (locs.set! j (some (.reg r)), setPlanAfter p1 r ux, s1)
            | (none, p1, s1) =>
              if o.con == .any && !srcCell then
                let (hl, s2) := homeOfL cfg ux s1
                .ok (locs.set! j (some hl), addPlanHome p1 ux, s2)
              else .error s!"scan block {b} inst {i}: no register for v{o.v}"
        | .stack => .error s!"scan block {b} inst {i}: stack definition"
      match step with
      | .error e => .error e
      | .ok (locs1, p1, s1) => placeDefsL cfg opsA b i isMove rest (j + 1) locs1 p1 s1

private def allocAtL (cfg : LCfg) (b i : Nat) (blk : Block VReg) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) (ops : List (Operand VReg)) (clob : List IxCC.X86.GPR)
    (isMove : Bool) (blkEdits : Array (Nat × Edit)) (s : LSt) :
    Except String (List Loc × Array (Nat × Edit) × LSt) :=
  let st := s.cur
  let opsA := ops.toArray
  let usedHere : List Nat := ops.filterMap fun o =>
    if o.kind == .use then let u := cfg.info.vmap.get0 o.v; if u != 0 then some u else none else none
  let tied : List Nat := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
  let blocked0 : UInt16 := clob.foldl (fun m r => m ||| gprBit r) 0
  let p0 : IPlan :=
    { b, i, blk, liveOutB, lastUse, st, usedHere, homeAfter := st.home
      needMid := Array.replicate 16 none, after := Array.replicate 16 none
      moves := #[], blocked := blocked0, fixedReg := 0, fixedUse := Array.replicate 16 none }
  match placeFixedI cfg.info.vmap b i (!clob.isEmpty) ops 0 (Array.replicate ops.length none) p0 with
  | .error e => .error e
  | .ok (locs1, p1) =>
    let pool := allocScratch cfg.env.allowRbp
    match loadFixedUsesL cfg pool p1 s with
    | .error e => .error e
    | .ok (p2, s2) =>
      match loadStackUsesL cfg ops 0 p2 s2 with
      | .error e => .error e
      | .ok (p3, s3) =>
        let (p4, reloc) := buildRelocPlan st pool p3 #[]
        let otherOps := ops.zipIdx.filter fun (o, j) =>
          o.kind == .use && !tied.contains j && (o.con == .reg || o.con == .any)
        let orderedUses := otherOps.filter (·.1.con == .reg) ++ otherOps.filter (·.1.con == .any)
        match placeOtherUsesL cfg orderedUses [] locs1 p4 s3 with
        | .error e => .error e
        | .ok (locs2, p5, s4) =>
          let (p6, s5) := relocateClobberedL cfg (!clob.isEmpty) reloc.toList p5 s4
          match placeDefsL cfg opsA b i isMove ops 0 locs2 p6 s5 with
          | .error e => .error e
          | .ok (locs3, p7, s6) =>
            let p8 := keepFixedUsesAfter pool p7
            match extractLocsOpt locs3.toList [] with
            | none => .error s!"scan block {b} inst {i}: missing loc"
            | some ls =>
              let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                    edits, locs, termLocs, certs, entry, hints, cur := _, slotSpans } := s6
              let (blkEdits1, nextSlot', cyc', sav') :=
                if p8.moves.isEmpty then (blkEdits, nextSlot, cycleSlot, saveSlot)
                else
                  let isDst (r : IxCC.X86.GPR) : Bool := p8.moves.any (·.1 == .reg r)
                  let free := pool.filter fun r => st.isFree r && (p8.needMid[ix r]?.join).isNone && !isDst r
                  let (free', victim) := chooseScratchDet cfg.env.allowRbp free fun r => !st.isFree r
                  let (ed, ns', c', sv') := resolveMovesState p8.moves free' victim nextSlot cycleSlot saveSlot
                  let be1 := if ed.isEmpty then blkEdits else pushEditsAt i ed ed.size 0 blkEdits
                  (be1, ns', c', sv')
              let occ := buildNextOcc pool p8.after liveOutB lastUse i
              let home := p8.homeAfter.filter fun u => liveAfterClean liveOutB lastUse i u
              .ok (ls, blkEdits1, { homes, slotOwners, nextSlot := nextSlot', cycleSlot := cyc', saveSlot := sav',
                                    edits, locs, termLocs, certs, entry, hints, cur := { occ, home }, slotSpans })

private def decideEntryL (cfg : LCfg) (s : LSt) (tgt : Label) (X : RegSt) (paramArgs : List (Nat × Nat)) : RegSt :=
  match cfg.f.blocks[tgt]? with
  | none => {}
  | some blk =>
    let live := cfg.info.liveIn[tgt]?.getD []
    let paramNodes := blk.params.map cfg.info.vmap.get0
    let nonParams := msortList (fun a b =>
      let wa := cfg.info.weight[a]?.getD 0
      let wb := cfg.info.weight[b]?.getD 0
      wa > wb || (wa == wb && vregOfNode cfg.info.vregs cfg.info.numColors a < vregOfNode cfg.info.vregs cfg.info.numColors b))
      (live.filter fun u => !paramNodes.contains u)
    let E1 := nonParams.foldl (init := ({} : RegSt)) fun E u =>
      let E' := match X.regOf u with | some r => E.put u r | none => { E with home := nsetInsert u E.home }
      if nsetMem u X.home then { E' with home := nsetInsert u E'.home } else E'
    paramArgs.foldl (init := E1) fun E (up, ua) =>
      if up == 0 || !nsetMem up live then E
      else
        let cross := cfg.info.crossCall[up]?.getD false
        let hint := hintForL cfg s up
        match X.regOf ua with
        | some r =>
          if E.isFree r then E.put up r
          else match pickRegL cfg E.isFree hint cross (some up) with
            | some q => E.put up q
            | none => { E with home := nsetInsert up E.home }
        | none =>
          match pickRegL cfg E.isFree hint cross (some up) with
          | some q => E.put up q
          | none => { E with home := nsetInsert up E.home }

private def edgeMovesRegsL (cfg : LCfg) (X E : RegSt) (paramArgs : List (Nat × Nat)) :
    List IxCC.X86.GPR → Array (Loc × Loc) → LSt → Except String (Array (Loc × Loc) × LSt)
  | [], ms, s => .ok (ms, s)
  | r :: rest, ms, s =>
    match E.get r with
    | none => edgeMovesRegsL cfg X E paramArgs rest ms s
    | some u =>
      let src := argOfParam paramArgs u
      if X.get r != some src then
        match srcInL cfg X src s with
        | .error e => .error e
        | .ok (sl, s1) => edgeMovesRegsL cfg X E paramArgs rest (ms.push (.reg r, sl)) s1
      else edgeMovesRegsL cfg X E paramArgs rest ms s

private def edgeMovesHomesL (cfg : LCfg) (X : RegSt) (paramNodes : List Nat) (paramArgs : List (Nat × Nat)) :
    List Nat → Array (Loc × Loc) → LSt → Except String (Array (Loc × Loc) × LSt)
  | [], ms, s => .ok (ms, s)
  | u :: rest, ms, s =>
    let src := argOfParam paramArgs u
    if paramNodes.contains u then
      let (h, s1) := homeOfL cfg u s
      match srcInL cfg X src s1 with
      | .error e => .error e
      | .ok (sl, s2) => edgeMovesHomesL cfg X paramNodes paramArgs rest (if sl != h then ms.push (h, sl) else ms) s2
    else if !nsetMem u X.home then
      let (h, s1) := homeOfL cfg u s
      match srcInL cfg X u s1 with
      | .error e => .error e
      | .ok (sl, s2) => edgeMovesHomesL cfg X paramNodes paramArgs rest (ms.push (h, sl)) s2
    else edgeMovesHomesL cfg X paramNodes paramArgs rest ms s

private def locsInL (cfg : LCfg) (rs : RegSt) (u : Nat) (s : LSt) : List Loc × LSt :=
  let rl := (rs.regOf u).map Loc.reg |>.toList
  if nsetMem u rs.home then let (h, s1) := homeOfL cfg u s; (rl ++ [h], s1) else (rl, s)

private def certFromExitL (cfg : LCfg) (paramNodes : List Nat) (paramArgs : List (Nat × Nat))
    (live : List Nat) (X : RegSt) (s : LSt) : List (Loc × List VReg) × LSt :=
  let (f1, s1) := live.foldl (init := ([], s)) fun (fs, st) u =>
    if paramNodes.contains u then (fs, st)
    else
      let v := vregOfNode cfg.info.vregs cfg.info.numColors u
      let (ls, st1) := locsInL cfg X u st
      (ls.foldl (fun a l => (l, [v]) :: a) fs, st1)
  paramArgs.foldl (init := (f1, s1)) fun (fs, st) (up, ua) =>
    if up != 0 && nsetMem up live then
      let vp := vregOfNode cfg.info.vregs cfg.info.numColors up
      let (ls, st1) := locsInL cfg X ua st
      (ls.foldl (fun acc l => (l, [vp]) :: acc) fs, st1)
    else (fs, st)

private def certOfL (cfg : LCfg) (E : RegSt) (s : LSt) : List (Loc × List VReg) × LSt :=
  let pool := allocScratch cfg.env.allowRbp
  let f1 := pool.foldl (init := []) fun fs r =>
    match E.get r with
    | some u => (.reg r, [vregOfNode cfg.info.vregs cfg.info.numColors u]) :: fs
    | none => fs
  E.home.foldl (init := (f1, s)) fun (fs, st) u =>
    let (h, st1) := homeOfL cfg u st
    ((h, [vregOfNode cfg.info.vregs cfg.info.numColors u]) :: fs, st1)

private def takeEdgeL (cfg : LCfg) (b nb nEdges : Nat) (X : RegSt) (e : Edge VReg)
    (blkEdits : Array (Nat × Edit)) (s : LSt) : Except String (Array (Nat × Edit) × LSt) :=
  let tgt := e.target
  match cfg.f.blocks[tgt]? with
  | none => .error s!"scan block {b}: missing block {tgt}"
  | some blk =>
    let unique := (cfg.info.preds[tgt]?.getD []).length == 1
    if !unique && nEdges != 1 then .error s!"scan block {b}: critical edge to {tgt}"
    else
      let live := cfg.info.liveIn[tgt]?.getD []
      let paramNodes := blk.params.map cfg.info.vmap.get0
      let paramArgs := (blk.params.zip e.args).map fun (p, a) => (cfg.info.vmap.get0 p, cfg.info.vmap.get0 a)
      let X' := X.restrict fun u =>
        (nsetMem u live && !paramNodes.contains u) ||
          paramArgs.any fun (up, ua) => ua == u && nsetMem up live
      let (E, s1) : RegSt × LSt :=
        match s.entry[tgt]?.join with
        | some E => (E, s)
        | none =>
          let E := decideEntryL cfg s tgt X' paramArgs
          let (cert, s0) := if unique then certFromExitL cfg paramNodes paramArgs live X' s else certOfL cfg E s
          let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                edits, locs, termLocs, certs, entry, hints, cur, slotSpans } := s0
          let hints1 := (cfg.info.preds[tgt]?.getD []).foldl (init := hints) fun hs q =>
            if q == b then hs
            else
              let qEdges : List (Edge VReg) := match cfg.f.blocks[q]? with | some qb => qb.term.edges | none => []
              qEdges.foldl (init := hs) fun hs1 e' =>
                if e'.target != tgt then hs1
                else (blk.params.zip e'.args).foldl (init := hs1) fun hs2 (p, a) =>
                  let up := cfg.info.vmap.get0 p
                  let ua := cfg.info.vmap.get0 a
                  if ua != 0 then
                    match E.regOf up with | some r => hs2.set! ua (some r) | none => hs2
                  else hs2
          (E, { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                edits, locs, termLocs, certs := certs.set! tgt (some cert),
                entry := entry.set! tgt (some E), hints := hints1, cur, slotSpans })
      let pool := allocScratch cfg.env.allowRbp
      match edgeMovesRegsL cfg X' E paramArgs pool #[] s1 with
      | .error err => .error err
      | .ok (ms1, s2) =>
        match edgeMovesHomesL cfg X' paramNodes paramArgs E.home ms1 s2 with
        | .error err => .error err
        | .ok (moves, s3) =>
          if moves.isEmpty then .ok (blkEdits, s3)
          else
            let free := pool.filter fun r => X'.isFree r && E.isFree r
            let (free', victim) := chooseScratchDet cfg.env.allowRbp free fun r => !X'.isFree r
            let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                  edits, locs, termLocs, certs, entry, hints, cur, slotSpans } := s3
            let (ed, nextSlot', cyc', sav') :=
              resolveMovesState moves free' victim nextSlot cycleSlot saveSlot
            let (blkEdits1, edits1) :=
              if unique then
                if tgt == b then (prependEditsAt 0 ed blkEdits, edits)
                else
                  let oldT := edits[tgt]?.getD #[]
                  let editsTmp := edits.set! tgt #[]
                  (blkEdits, editsTmp.set! tgt (prependEditsAt 0 ed oldT))
              else
                (pushEditsAt nb ed ed.size 0 blkEdits, edits)
            .ok (blkEdits1, { homes, slotOwners, nextSlot := nextSlot', cycleSlot := cyc', saveSlot := sav',
                              edits := edits1, locs, termLocs, certs, entry, hints, cur, slotSpans })

private def takeEdgesL (cfg : LCfg) (b nb nEdges : Nat) (X : RegSt) :
    List (Edge VReg) → Array (Nat × Edit) → LSt → Except String (Array (Nat × Edit) × LSt)
  | [], blkEdits, s => .ok (blkEdits, s)
  | e :: rest, blkEdits, s =>
    match takeEdgeL cfg b nb nEdges X e blkEdits s with
    | .error err => .error err
    | .ok (be1, s1) => takeEdgesL cfg b nb nEdges X rest be1 s1

private def allocBlockInstsL (cfg : LCfg) (b : Label) (blk : Block VReg) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) :
    Nat → Nat → Array (List Loc) → Array (Nat × Edit) → LSt →
    Except String (Array (List Loc) × Array (Nat × Edit) × LSt)
  | 0, _, blkLocs, blkEdits, s => .ok (blkLocs, blkEdits, s)
  | fuel + 1, i, blkLocs, blkEdits, s =>
    match blk.body[i]? with
    | none => .ok (blkLocs, blkEdits, s)
    | some inst =>
      let clob := match inst with | .call g .. => cfg.env.clobbers g | _ => []
      let isMove := match inst with | .move .. => true | _ => false
      match allocAtL cfg b i blk liveOutB lastUse inst.operands clob isMove blkEdits s with
      | .error e => .error e
      | .ok (ls, be1, s1) => allocBlockInstsL cfg b blk liveOutB lastUse fuel (i + 1) (blkLocs.push ls) be1 s1

private def allocBlocksL (cfg : LCfg) (order : Array Label) : Nat → Nat → LSt → Except String LSt
  | 0, _, s => .ok s
  | fuel + 1, idx, s =>
    if idx < order.size then
      let b := order.getD idx 0
      match cfg.f.blocks[b]?, s.entry[b]?.join with
      | some blk, some E =>
        let nb := blk.body.size
        let liveOutB := cfg.info.liveOut[b]?.getD []
        let lastUse := computeBlockLastUse cfg.info.vmap blk
        let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
              edits, locs, termLocs, certs, entry, hints, cur := _, slotSpans } := s
        let blkEdits0 := edits[b]?.getD #[]
        let edits0 := edits.set! b #[]
        let s0 : LSt :=
          { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
            edits := edits0, locs, termLocs, certs, entry, hints, cur := E, slotSpans }
        match allocBlockInstsL cfg b blk liveOutB lastUse nb 0 (Array.emptyWithCapacity nb) blkEdits0 s0 with
        | .error e => .error e
        | .ok (blkLocs, be1, s1) =>
          match allocAtL cfg b nb blk liveOutB lastUse blk.term.operands [] false be1 s1 with
          | .error e => .error e
          | .ok (tl, be2, s2) =>
            let edges := blk.term.edges
            match takeEdgesL cfg b nb edges.length s2.cur edges be2 s2 with
            | .error e => .error e
            | .ok (be3, s3) =>
              let { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                    edits, locs, termLocs, certs, entry, hints, cur, slotSpans } := s3
              let s4 : LSt :=
                { homes, slotOwners, nextSlot, cycleSlot, saveSlot,
                  edits := edits.set! b be3, locs := locs.set! b blkLocs,
                  termLocs := termLocs.set! b tl, certs, entry, hints, cur, slotSpans }
              allocBlocksL cfg order fuel (idx + 1) s4
      | _, _ => .error s!"scan block {b} not reached"
    else .ok s

/-- Clean first-order SSA linear-scan allocator (`Func VReg → Except String Output`). -/
def linearScanRun (env : Xl.Env) (f : Func VReg) : Except String Output :=
  match analyseScanClean env f with
  | .error e => .error e
  | .ok info =>
    let n := f.blocks.size
    let cfg : LCfg := { f, info, env, order := defaultOrderFor env.allowRbp }
    let live0 := info.liveIn[0]?.getD []
    let (homes0, E0, certRev) :=
      f.params.zipIdx.foldl (init := (Array.replicate info.numNodes none, ({} : RegSt), []))
        fun (hm, E, ct) (p, idx) =>
          let pl := Xl.paramLoc idx
          let ct' := (pl, [p]) :: ct
          let u := info.vmap.get0 p
          let isLive0 := u != 0 && nsetMem u live0
          match pl with
          | .reg r => (hm, if isLive0 then E.put u r else E, ct')
          | l =>
            let hm1 := if u != 0 then hm.set! u (some l) else hm
            let E1 := if isLive0 then { E with home := nsetInsert u E.home } else E
            (hm1, E1, ct')
    let st0 : LSt :=
      { homes := homes0
        slotOwners := #[]
        nextSlot := 0
        cycleSlot := none
        saveSlot := none
        edits := Array.replicate n #[]
        locs := Array.replicate n #[]
        termLocs := Array.replicate n []
        certs := (Array.replicate n none).set! 0 (some certRev.reverse)
        entry := (Array.replicate n none).set! 0 (some E0)
        hints := Array.replicate info.numNodes none
        cur := {}
        slotSpans := Array.replicate n #[] }
    match allocBlocksL cfg info.order info.order.size 0 st0 with
    | .error e => .error e
    | .ok stF =>
      let blocks := buildOutputBlocksLoop stF.locs stF.termLocs stF.edits stF.certs n []
      .ok { blocks, numSlots := stF.nextSlot }

/-! ## Part 6: Clean First-Order All-Slots Fallback WITH Valid Certificates (`allSlotsRun`) -/

private structure ASt where
  homes    : Array (Option Loc)
  nextSlot : Nat
  edits    : Array (Array (Nat × Edit))
  head     : Array (Array Edit)
  locs     : Array (Array (List Loc))
  termLocs : Array (List Loc)
  certs    : Array (Option (List (Loc × List VReg)))

private def homeOfA (u : Nat) (st : ASt) : Loc × ASt :=
  match st.homes[u]?.join with
  | some l => (l, st)
  | none =>
    let { homes, nextSlot, edits, head, locs, termLocs, certs } := st
    let l : Loc := .slot nextSlot
    (l, { homes := homes.set! u (some l), nextSlot := nextSlot + 1, edits, head, locs, termLocs, certs })

private def regsOfLocsA : List Loc → List IxCC.X86.GPR
  | [] => []
  | .reg r :: rest => r :: regsOfLocsA rest
  | _ :: rest => regsOfLocsA rest

private def moveRegsA : List (Loc × Loc) → List IxCC.X86.GPR
  | [] => []
  | (d, s) :: rest =>
    let r1 := match d with | .reg r => [r] | _ => []
    let r2 := match s with | .reg r => [r] | _ => []
    r1 ++ r2 ++ moveRegsA rest

private def resolveMovesA (allowRbp : Bool) (moves : Array (Loc × Loc))
    (busy : List IxCC.X86.GPR) : Except String (Array Edit) :=
  if moves.isEmpty then .ok #[]
  else
    let used := moveRegsA moves.toList
    let free := (allocScratch allowRbp).filter fun r => !busy.contains r && !used.contains r
    let (edits, u) := ParMove.resolve moves
      { free, cycleSlot := .slot 1000000000, victim := .r11, saveSlot := .slot 1000000001 }
    if u.cycleSlot || u.saveSlot then .error "all slots: no scratch register for parallel move"
    else .ok edits

private def assignTiesA (vmap : VRegMap) (opsA : Array (Operand VReg)) :
    List Nat → List IxCC.X86.GPR → List (Nat × IxCC.X86.GPR) → Array (Loc × Loc) → ASt →
    Except String (List IxCC.X86.GPR × List (Nat × IxCC.X86.GPR) × Array (Loc × Loc) × ASt)
  | [], pool, tieReg, loads, st => .ok (pool, tieReg, loads, st)
  | k :: rest, pool, tieReg, loads, st =>
    match pool, opsA[k]? with
    | r :: pool', some op =>
      let (h, st1) := homeOfA (vmap.get0 op.v) st
      assignTiesA vmap opsA rest pool' ((k, r) :: tieReg) (loads.push (.reg r, h)) st1
    | _, _ => .error "all slots: out of registers or bad tie"

private def placeLoopA (vmap : VRegMap) (isMove : Bool) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) (instIdx : Nat) (tieReg : List (Nat × IxCC.X86.GPR)) :
    List (Operand VReg) → Nat → List IxCC.X86.GPR → List (Nat × IxCC.X86.GPR) →
    Array Loc → Array (Loc × Loc) → Array (Loc × Loc) → ASt →
    Except String (List Loc × Array (Loc × Loc) × Array (Loc × Loc) × ASt)
  | [], _, _, _, locs, loads, stores, st => .ok (locs.toList, loads, stores, st)
  | o :: rest, j, pool, loaded, locs, loads, stores, st =>
    let u := vmap.get0 o.v
    let liveAfter := liveAfterClean liveOutB lastUse instIdx u
    match o.kind with
    | .use =>
      match o.con with
      | .fixed r =>
        let (h, st1) := homeOfA u st
        placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded
          (locs.push (.reg r)) (loads.push (.reg r, h)) stores st1
      | .stack =>
        let (h, st1) := homeOfA u st
        let al := Xl.argLoc j
        placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded
          (locs.push al) (loads.push (al, h)) stores st1
      | _ =>
        match assocGet j tieReg with
        | some r =>
          placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded
            (locs.push (.reg r)) loads stores st
        | none =>
          let needReg := match o.con with | .reg => true | _ => isMove
          if needReg then
            match assocGet u loaded with
            | some r =>
              placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded
                (locs.push (.reg r)) loads stores st
            | none =>
              match pool with
              | [] => .error "all slots: out of registers"
              | r :: pool' =>
                let (h, st1) := homeOfA u st
                placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool' ((u, r) :: loaded)
                  (locs.push (.reg r)) (loads.push (.reg r, h)) stores st1
          else
            let (h, st1) := homeOfA u st
            placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded
              (locs.push h) loads stores st1
    | .define =>
      match o.con with
      | .fixed r =>
        let (stores1, st1) := if liveAfter then let (h, s1) := homeOfA u st; (stores.push (h, .reg r), s1) else (stores, st)
        placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded (locs.push (.reg r)) loads stores1 st1
      | .reuse k =>
        match assocGet k tieReg with
        | none => .error "all slots: missing tied register"
        | some r =>
          let (stores1, st1) := if liveAfter then let (h, s1) := homeOfA u st; (stores.push (h, .reg r), s1) else (stores, st)
          placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded (locs.push (.reg r)) loads stores1 st1
      | .any =>
        let (h, st1) := homeOfA u st
        placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool loaded (locs.push h) loads stores st1
      | .reg =>
        match pool with
        | [] => .error "all slots: out of registers"
        | r :: pool' =>
          let (stores1, st1) := if liveAfter then let (h, s1) := homeOfA u st; (stores.push (h, .reg r), s1) else (stores, st)
          placeLoopA vmap isMove liveOutB lastUse instIdx tieReg rest (j + 1) pool' loaded (locs.push (.reg r)) loads stores1 st1
      | .stack => .error "all slots: stack definition"

private def placeA (allowRbp : Bool) (vmap : VRegMap) (ops : List (Operand VReg)) (isMove : Bool)
    (liveOutB : List Nat) (lastUse : List (Nat × Nat)) (instIdx : Nat) (st : ASt) :
    Except String (List Loc × Array (Loc × Loc) × Array (Loc × Loc) × ASt) :=
  let opsA := ops.toArray
  let fixedRegs := ops.filterMap fun o => match o.con with | .fixed r => some r | _ => none
  let pool0 := (allocScratch allowRbp).filter (!fixedRegs.contains ·)
  let tied := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
  match assignTiesA vmap opsA tied pool0 [] #[] st with
  | .error e => .error e
  | .ok (pool1, tieReg, loads0, st1) =>
    placeLoopA vmap isMove liveOutB lastUse instIdx tieReg ops 0 pool1 [] #[] loads0 #[] st1

private def allocInstsA (allowRbp : Bool) (vmap : VRegMap) (liveOutB : List Nat)
    (lastUse : List (Nat × Nat)) (nb : Nat) (blk : Block VReg) :
    Nat → Nat → Array (Loc × Loc) → List IxCC.X86.GPR → Array (List Loc) → Array (Nat × Edit) → ASt →
    Except String (Array (Loc × Loc) × Array (List Loc) × List Loc × Array (Nat × Edit) × ASt)
  | 0, _, pending, _, blkLocs, blkEdits, st => .ok (pending, blkLocs, [], blkEdits, st)
  | fuel + 1, i, pending, pendingRegs, blkLocs, blkEdits, st =>
    let (ops, isMove) :=
      match blk.body[i]? with
      | some inst => (inst.operands, match inst with | .move .. => true | _ => false)
      | none => (blk.term.operands, false)
    match placeA allowRbp vmap ops isMove liveOutB lastUse i st with
    | .error e => .error e
    | .ok (ls, loads, stores, st1) =>
      let lsRegs := regsOfLocsA ls
      match resolveMovesA allowRbp pending (pendingRegs ++ lsRegs) with
      | .error e => .error e
      | .ok stored =>
        match resolveMovesA allowRbp loads lsRegs with
        | .error e => .error e
        | .ok loadedEs =>
          let be1 := if stored.isEmpty then blkEdits else pushEditsAt i stored stored.size 0 blkEdits
          let be2 := if loadedEs.isEmpty then be1 else pushEditsAt i loadedEs loadedEs.size 0 be1
          if i < nb then
            allocInstsA allowRbp vmap liveOutB lastUse nb blk fuel (i + 1) stores lsRegs (blkLocs.push ls) be2 st1
          else
            .ok (stores, blkLocs, ls, be2, st1)

private def allocEdgesA (allowRbp : Bool) (numColors : Nat) (vregs : Array VReg) (vmap : VRegMap)
    (f : Func VReg) (preds : Array (List Label)) (liveIn : Array (List Nat))
    (b nb edgesLen : Nat) (pending : Array (Loc × Loc)) :
    List (Edge VReg) → Array (Nat × Edit) → ASt → Except String (Array (Nat × Edit) × ASt)
  | [], blkEdits, st => .ok (blkEdits, st)
  | e :: rest, blkEdits, st =>
    let s := e.target
    match f.blocks[s]? with
    | none => .error s!"all slots block {b}: missing block {s}"
    | some tgt =>
      let unique := (preds[s]?.getD []).length == 1
      if !unique && edgesLen != 1 then .error s!"all slots block {b}: critical edge to {s}"
      else
        let live := liveIn[s]?.getD []
        let paramNodes := tgt.params.map vmap.get0
        let exitLoc (u : Nat) (st0 : ASt) : Loc × Loc × ASt :=
          let (h, st1) := homeOfA u st0
          match pending.find? (·.1 == h) with
          | some (_, r) => (r, h, st1)
          | none => (h, h, st1)
        let (moves1, cert1, st1) := live.foldl (init := (#[], [], st)) fun (ms, ct, st0) u =>
          if paramNodes.contains u then (ms, ct, st0)
          else
            let v := vregOfNode vregs numColors u
            let (src, h, st') := exitLoc u st0
            (if src != h then ms.push (h, src) else ms, (src, [v]) :: ct, st')
        let (moves2, cert2, st2) := (tgt.params.zip e.args).foldl (init := (moves1, cert1, st1))
          fun (ms, ct, st0) (p, a) =>
            let up := vmap.get0 p
            if up == 0 || !nsetMem up live then (ms, ct, st0)
            else
              let (src, _, st') := exitLoc (vmap.get0 a) st0
              let (h, st'') := homeOfA up st'
              (if src != h then ms.push (h, src) else ms, (src, [p]) :: ct, st'')
        let (homeCert, st3) := live.foldl (init := ([], st2)) fun (hc, st0) u =>
          let (h, st') := homeOfA u st0
          ((h, [vregOfNode vregs numColors u]) :: hc, st')
        let st4 :=
          if (st3.certs[s]?.join).isNone then
            let { homes, nextSlot, edits, head, locs, termLocs, certs } := st3
            { homes, nextSlot, edits, head, locs, termLocs,
              certs := certs.set! s (some (if unique then cert2 else homeCert)) }
          else st3
        let busy := regsOfLocsA (pending.toList.map (·.2))
        match resolveMovesA allowRbp moves2 busy with
        | .error err => .error err
        | .ok es =>
          if unique then
            let { homes, nextSlot, edits, head, locs, termLocs, certs } := st4
            let st5 : ASt := { homes, nextSlot, edits, head := head.set! s es, locs, termLocs, certs }
            allocEdgesA allowRbp numColors vregs vmap f preds liveIn b nb edgesLen pending rest blkEdits st5
          else
            let be1 := if es.isEmpty then blkEdits else pushEditsAt nb es es.size 0 blkEdits
            allocEdgesA allowRbp numColors vregs vmap f preds liveIn b nb edgesLen pending rest be1 st4

private def allocBlocksA (allowRbp : Bool) (numColors : Nat) (vregs : Array VReg) (vmap : VRegMap)
    (f : Func VReg) (preds : Array (List Label)) (liveIn liveOut : Array (List Nat))
    (order : Array Label) : Nat → Nat → ASt → Except String ASt
  | 0, _, st => .ok st
  | fuel + 1, idx, st =>
    if idx < order.size then
      let b := order.getD idx 0
      match f.blocks[b]? with
      | none => .error s!"all slots: missing block {b}"
      | some blk =>
        let nb := blk.body.size
        let liveOutB := liveOut[b]?.getD []
        let lastUse := computeBlockLastUse vmap blk
        match allocInstsA allowRbp vmap liveOutB lastUse nb blk (nb + 1) 0 #[] [] (Array.emptyWithCapacity nb) #[] st with
        | .error e => .error e
        | .ok (pending, blkLocs, tl, be1, st1) =>
          let edges := blk.term.edges
          match allocEdgesA allowRbp numColors vregs vmap f preds liveIn b nb edges.length pending edges be1 st1 with
          | .error e => .error e
          | .ok (be2, st2) =>
            let { homes, nextSlot, edits, head, locs, termLocs, certs } := st2
            let st3 : ASt :=
              { homes, nextSlot, edits := edits.set! b be2, head,
                locs := locs.set! b blkLocs, termLocs := termLocs.set! b tl, certs }
            allocBlocksA allowRbp numColors vregs vmap f preds liveIn liveOut order fuel (idx + 1) st3
    else .ok st

private def buildAllSlotsBlocksLoop (head : Array (Array Edit)) (edits : Array (Array (Nat × Edit)))
    (locs : Array (Array (List Loc))) (termLocs : Array (List Loc))
    (certs : Array (Option (List (Loc × List VReg)))) :
    Nat → List BlockOut → List BlockOut
  | 0, acc => acc
  | b + 1, acc =>
    let hb := head[b]?.getD #[]
    let eb := edits[b]?.getD #[]
    let allE := if hb.isEmpty then eb.toList else (hb.map ((0, ·))).toList ++ eb.toList
    let bo : BlockOut :=
      { locs := (locs[b]?.getD #[]).toList
        termLocs := termLocs[b]?.getD []
        edits := allE
        cert := mergeFactsClean ((certs[b]?.join).getD []) }
    buildAllSlotsBlocksLoop head edits locs termLocs certs b (bo :: acc)

/-- Clean first-order all-slots allocator WITH valid `Validate.func` certificates. -/
def allSlotsRun (env : Xl.Env) (f : Func VReg) : Except String Output :=
  let n := f.blocks.size
  if n == 0 then .error "a function without blocks"
  else match collectVRegsClean env f false with
  | .error e => .error e
  | .ok (vregs, vmap) =>
    let (order, _, preds, _) := rpoAndPredsClean f.blocks
    if order.size != n then .error "unreachable blocks"
    else match exactLivenessDense vmap f order preds with
    | .error e => .error e
    | .ok (liveIn, liveOut) =>
      let numColors := numColorsOf env.allowRbp
      let numNodes := numColors + vregs.size
      let homes0 := f.params.zipIdx.foldl (init := Array.replicate numNodes none) fun hm (p, i) =>
        if i ≥ Xl.nArgRegs then
          let u := vmap.get0 p
          if u != 0 then hm.set! u (some (Xl.paramLoc i)) else hm
        else hm
      let st0 : ASt :=
        { homes := homes0
          nextSlot := 0
          edits := Array.replicate n #[]
          head := Array.replicate n #[]
          locs := Array.replicate n #[]
          termLocs := Array.replicate n []
          certs := Array.replicate n none }
      let liveIn0 := liveIn[0]?.getD []
      let (entryMoves, entryCertRev, st1) :=
        f.params.zipIdx.foldl (init := (#[], [], st0)) fun (ms, ct, s) (p, i) =>
          let pl := Xl.paramLoc i
          let ct' := (pl, [p]) :: ct
          let u := vmap.get0 p
          if u != 0 && nsetMem u liveIn0 then
            let (h, s1) := homeOfA u s
            (if h != pl then ms.push (h, pl) else ms, ct', s1)
          else (ms, ct', s)
      match resolveMovesA env.allowRbp entryMoves [] with
      | .error e => .error e
      | .ok es =>
        let { homes, nextSlot, edits, head, locs, termLocs, certs } := st1
        let st2 : ASt :=
          { homes, nextSlot, edits, head := head.set! 0 es, locs, termLocs,
            certs := certs.set! 0 (some entryCertRev.reverse) }
        match allocBlocksA env.allowRbp numColors vregs vmap f preds liveIn liveOut order order.size 0 st2 with
        | .error e => .error e
        | .ok stF =>
          let blocks := buildAllSlotsBlocksLoop stF.head stF.edits stF.locs stF.termLocs stF.certs n []
          .ok { blocks, numSlots := stF.nextSlot }

/-- Realize every recursive `.eq_def` synchronously into `AllocClean.olean` so
`ix compile --equations` finds all 151 unfolding equations directly in the module environment
without relying on async `realizeConst` tasks. -/
private theorem _realizeEqDefs : True := by
  have _ := @addPredEdges.eq_def
  have _ := @addSlotSpansArr.eq_def
  have _ := @addUsesLast.eq_def
  have _ := @addVRegsLast.eq_def
  have _ := @addVRegsList.eq_def
  have _ := @allocBlockInstsI.eq_def
  have _ := @allocBlockInstsL.eq_def
  have _ := @allocBlocksA.eq_def
  have _ := @allocBlocksI.eq_def
  have _ := @allocBlocksL.eq_def
  have _ := @allocEdgesA.eq_def
  have _ := @allocInstsA.eq_def
  have _ := @anBlocksLoop.eq_def
  have _ := @anSpansInsts.eq_def
  have _ := @anSpansOps.eq_def
  have _ := @anTouchList.eq_def
  have _ := @anTouchNodes.eq_def
  have _ := @appendActiveMoves.eq_def
  have _ := @assignColorsLoop.eq_def
  have _ := @assignSpillSlotsLoop.eq_def
  have _ := @assignTiesA.eq_def
  have _ := @assocGet.eq_def
  have _ := @assocGt.eq_def
  have _ := @assocSetMax.eq_def
  have _ := @blockBodyGenKill.eq_def
  have _ := @boostMustRegLoop.eq_def
  have _ := @briggsCountU.eq_def
  have _ := @briggsCountV.eq_def
  have _ := @buildAllSlotsBlocksLoop.eq_def
  have _ := @buildNodeMovesLoop.eq_def
  have _ := @buildOutputBlocksLoop.eq_def
  have _ := @buildPredsRev.eq_def
  have _ := @buildRelocPlan.eq_def
  have _ := @checkAllEdges.eq_def
  have _ := @checkEdgesArity.eq_def
  have _ := @checkMaxLive.eq_def
  have _ := @chkIntersect.eq_def
  have _ := @chkMergePreds.eq_def
  have _ := @chkPass.eq_def
  have _ := @clearNodeInOcc.eq_def
  have _ := @collectBlockInstsVRegs.eq_def
  have _ := @collectBlocksVRegs.eq_def
  have _ := @collectEdgeArgsVRegs.eq_def
  have _ := @collectOpsVRegs.eq_def
  have _ := @combinePreAdjLoop.eq_def
  have _ := @combineVirtAdjLoop.eq_def
  have _ := @computeDefersBlocks.eq_def
  have _ := @computeDefersInsts.eq_def
  have _ := @computeDefersRets.eq_def
  have _ := @computeIdomLoop.eq_def
  have _ := @computeLastUseBody.eq_def
  have _ := @countEdgesLoop.eq_def
  have _ := @decAdjLoop.eq_def
  have _ := @dominatesIdom.eq_def
  have _ := @edgeLiveOutDense.eq_def
  have _ := @edgeMovesHomesI.eq_def
  have _ := @edgeMovesHomesL.eq_def
  have _ := @edgeMovesRegsI.eq_def
  have _ := @edgeMovesRegsL.eq_def
  have _ := @enableMovesAdjLoop.eq_def
  have _ := @enableMovesArr.eq_def
  have _ := @extractLocsOpt.eq_def
  have _ := @extractMovesLoop.eq_def
  have _ := @fillRpoPos.eq_def
  have _ := @findDeferSplitPos.eq_def
  have _ := @findFirstFitSlot.eq_def
  have _ := @findFreeScanSlot.eq_def
  have _ := @findRegInOcc.eq_def
  have _ := @findReusableSlotI.eq_def
  have _ := @fixedCallDefMask.eq_def
  have _ := @fixedCallUseMask.eq_def
  have _ := @flushTouchedSpans.eq_def
  have _ := @freezeNodeMovesLoop.eq_def
  have _ := @getAliasLoop.eq_def
  have _ := @igAddCliqueList.eq_def
  have _ := @igAddPairsList.eq_def
  have _ := @igBlocksLoop.eq_def
  have _ := @igDefInterfLoop.eq_def
  have _ := @igInstWalk.eq_def
  have _ := @insertFactEntry.eq_def
  have _ := @ircMainLoop.eq_def
  have _ := @isEntryPrefixLoop.eq_def
  have _ := @keepFixedUsesAfter.eq_def
  have _ := @livenessDirtyIter.eq_def
  have _ := @livenessDirtyPass.eq_def
  have _ := @livenessPass1.eq_def
  have _ := @loadFixedUsesI.eq_def
  have _ := @loadFixedUsesL.eq_def
  have _ := @loadStackUsesI.eq_def
  have _ := @loadStackUsesL.eq_def
  have _ := @loopDepthHeaders.eq_def
  have _ := @markBusySpans.eq_def
  have _ := @markLoopDfs.eq_def
  have _ := @markPredsDirtyAll.eq_def
  have _ := @markPredsDirtyIfProcessed.eq_def
  have _ := @maxVRegBlocks.eq_def
  have _ := @maxVRegEdges.eq_def
  have _ := @maxVRegInsts.eq_def
  have _ := @maxVRegList.eq_def
  have _ := @maxVRegOps.eq_def
  have _ := @mergeFactsLoop.eq_def
  have _ := @mkIdArrayLoop.eq_def
  have _ := @mkRevRangeLoop.eq_def
  have _ := @moveRegsA.eq_def
  have _ := @msortMerge.eq_def
  have _ := @msortPairs.eq_def
  have _ := @msortRounds.eq_def
  have _ := @nextUseInBlock.eq_def
  have _ := @nsetDiffGo.eq_def
  have _ := @nsetEraseGo.eq_def
  have _ := @nsetInsertGo.eq_def
  have _ := @nsetMem.eq_def
  have _ := @nsetUnionGo.eq_def
  have _ := @occContainsNode.eq_def
  have _ := @placeDefsI.eq_def
  have _ := @placeDefsL.eq_def
  have _ := @placeFixedI.eq_def
  have _ := @placeLoopA.eq_def
  have _ := @placeOtherUsesI.eq_def
  have _ := @placeOtherUsesL.eq_def
  have _ := @popcountLoop.eq_def
  have _ := @postorderLoop.eq_def
  have _ := @precomputeGenKillLoop.eq_def
  have _ := @prepassBlockInstWeights.eq_def
  have _ := @prepassBlocksLoop.eq_def
  have _ := @prepassCallLive.eq_def
  have _ := @prepassCallsWalk.eq_def
  have _ := @prepassEdgeParams.eq_def
  have _ := @prepassEdgeWeights.eq_def
  have _ := @prepassOpWeights.eq_def
  have _ := @pushEditsAt.eq_def
  have _ := @pushParkedRange.eq_def
  have _ := @regsOfLocsA.eq_def
  have _ := @relocateClobberedI.eq_def
  have _ := @relocateClobberedL.eq_def
  have _ := @rematBlockInsts.eq_def
  have _ := @rematBlockParams.eq_def
  have _ := @rematBlocksLoop.eq_def
  have _ := @rematEdgeParams.eq_def
  have _ := @rematEdgesLoop.eq_def
  have _ := @rematFinalizeLoop.eq_def
  have _ := @rematOpsLoop.eq_def
  have _ := @takeEdgesI.eq_def
  have _ := @takeEdgesL.eq_def
  have _ := @tryCoalesce.eq_def
  have _ := @trySimplify.eq_def
  have _ := @u64ContainsLoop.eq_def
  have _ := @u64InsertRaw.eq_def
  have _ := @u64MapAddRaw.eq_def
  have _ := @u64MapRehashLoop.eq_def
  have _ := @u64RehashLoop.eq_def
  trivial

end IxCC.Bootstrap.SelfHost.AllocClean
