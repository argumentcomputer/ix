import IxCC.Rt.Lower

/-! # Raw-aware lowering with naturals' leaf cells (`IxCC.Rt.NatCells.LowerRaw`)

The lowering of `Cfg.Rc.ArrayInline.lowerNative` under `natCells := true`. With cells on the
heap a tagged `Nat` register holds either an immediate `2n + 1` or
the even address of a natural's leaf cell (a `.packed .w64` array cell whose limbs start at
`Rt.Rc.Array.arrayPayloadOffset`). So every tagged `Nat` primitive whose operands are not known to
be immediates tests the tag first (`and a b; test 1; jz slow`), and the slow edge either calls the
primitive's library entry (`NatSlow`) or, while no entry is linked, fails with `natOverflow`.

The definitions follow `Rt.LowerRaw` from `toRaw` to `functions`, and call `Rt.LowerRaw`'s own
definitions wherever the code they emit is the same (`natRaw64`, `edgeDirect`, `switchKindRaw`,
and the coercions `toRaw`, `toTagged`, `deliverRaw` outside their cell branches). The only
differences are the tag tests, the `natSucc` peel and coercions of a possibly-cell operand, the
slow edges, and counted leaf cells (`CellTables.leafAlloc`) for a natural the source owns from
`2^63` on (`checked64Cells`: `UInt64.toNat`, the predecessor of a raw successor). A `Nat`
primitive on literals (`litFold`) is not run: its natural is placed as such, from `2^63` on in a
counted leaf cell (`foldCells`), with no slow edge. A tagged position receives a literal only
below `2^63` (`natLitCells`; the compile fails on a larger one). A word-defined register never
reaches a tagged position (`NatCells.wordBoxingRefusal`). A comparison whose operands are all
below `2^64` reads them raw (`compareReadsRaw`), with no slow edge. Every root is lowered internal
and exported through its `rootWrapper`, which takes untagged words and gives a natural from `2^63`
on a counted leaf cell. Nothing is proved about this lowering yet. -/

set_option autoImplicit false

namespace IxCC.Rt.NatCells

open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt.Lower
open IxCC.Rt.LowerRaw (RawTables lirWidth aluWidth isRawVar hasRawVar divModRawW
  wordRawW edgeNeedsCoerce isNatRaw64 natRaw64)

/-! ## Tables -/

/-- The library entry the slow edge of each `Nat` primitive calls (tagged words in and out), or
`none`: the slow edge fails with `natOverflow`. A function of the library itself (`library`:
every function an entry reaches, the entries included) calls no entry, and each of its `Nat`
overflows is the resource stop `.heap` (`function`). Inside the library such an overflow is index
arithmetic leaving the tagged range, which needs an operand of about `2^57` limbs or more: an
allocation that cannot succeed. So the slow path never re-enters the slow path, and the stop is
told apart from a program's own `natOverflow`.

An entry owns its parameters and releases each one, so a slow edge first increments every
register operand once per occurrence, by a call of `inc` (the count-increment procedure, which
leaves an immediate unchanged). The caller takes the result as a fresh, unique
value, but an entry may return one of its arguments; the slow edge passes the result through
`unique` (the packed `w64` `ensureUnique` wrapper: an immediate or a cell of count one as it is,
any other cell cloned and released). With no `inc` or no `unique` the slow edge fails with
`natOverflow`, as it does with no entry. -/
structure NatSlow where
  entry : Lam.Prim → Option FunId := fun _ => none
  library : FunId → Bool := fun _ => false
  inc : Option FunId := none
  dec : Option FunId := none
  freeLeaf : Option FunId := none
  unique : Option FunId := none

/-- `LowerRaw`'s tables with the slow-path entries and the tagged registers statically known to
hold an immediate (`immVarsOf`). -/
structure CellTables extends RawTables where
  slow : NatSlow := {}
  immVar : FunId → VReg → Bool := fun _ _ => false
  /-- The `.packed .w64` array allocator (capacity in; one reference, size `0`) leaf cells for
  naturals from `2^63` on come from, or `none`: such a natural fails with `natOverflow`. -/
  leafAlloc : Option FunId := none
  /-- The tagged registers whose certified bound is below `2^64`: each holds an immediate or a
  one-limb leaf cell, which `untagW .w64` reads as a raw word. -/
  below64 : FunId → VReg → Bool := fun _ _ => false
  /-- The tagged registers whose certified variable shape is strictly below `2^63`: each always
  holds a tagged immediate, never a heap-allocated leaf cell. -/
  below63 : FunId → VReg → Bool := fun _ _ => false
  /-- The parameters of each callee that saturate (`coerceAtSat`): a raw 64-bit index, size or
  bound of an array procedure, where every natural from `2^64` on means the same as `2^64 - 1`
  because no array has `2^63` elements. A missing entry does not saturate. -/
  satParams : FunId → List Bool := fun _ => []
  /-- The shared `Array.size` wrapper (`ArrayNative.arrOpWrapperId l 2`), whose result is always
  a tagged immediate below `2^63` (never a heap-allocated leaf cell). -/
  wrapSizeId : Option FunId := none

/-- Whether a comparison of `a` and `b` reads both operands as raw words, given the raw registers
(`raw`) and the tagged registers certified below `2^64` (`below`): one operand is a raw register;
or each is a raw register, a literal below `2^64`, or a register in `below`. A tagged value below
`2^64` is an immediate or a one-limb leaf cell, and reading it changes neither
its representation nor its ownership. -/
def compareReadsRaw (raw below : Fir.Var → Bool) (a b : Fir.Arg) : Bool :=
  let isRaw : Fir.Arg → Bool := fun
    | .var y => raw y
    | _ => false
  let bounded : Fir.Arg → Bool := fun
    | .var y => raw y || below y
    | .lit (.nat n) => n < 2 ^ 64
    | _ => false
  isRaw a || isRaw b || (bounded a && bounded b)

/-- `compareReadsRaw` over the tables of `f`. -/
def CellTables.rawCompare (R : CellTables) (f : FunId) (a b : Fir.Arg) : Bool :=
  compareReadsRaw (fun y => (R.varWidth f y).isSome) (R.below64 f) a b

/-! ## Operands statically known to be immediates -/

/-- Whether an operand of function `f` is statically an immediate: a literal below `2^63`; a raw
register narrower than 64 bits (its value is below `2^32`, retagged on use); or a tagged register
in `imm`. A raw 64-bit register is not: `checked64` places its value in a cell from `2^63` on. -/
def argKnown (raw : VReg → Option Src.Width) (imm : VReg → Bool) : Fir.Arg → Bool
  | .lit (.nat n) => n < 2 ^ 63
  | .var y =>
    match raw y with
    | some w => w != .w64
    | none => imm y
  | _ => false

/-- Whether the result of `op` is an immediate whenever the operands flagged `true` are: a
`Bool`; a natural at most a known first operand (`sub`, `div`, `mod`, `shr`, `pred`, `land`), a
known second operand (`land`), or bounded by both known operands (`lor`, `xor`, `gcd`); a word
narrower than 64 bits. -/
def immResult : Lam.Prim → List Bool → Bool
  | .natBeq, _ | .natBle, _ | .natBlt, _ => true
  | .natLand, [ka, kb] => ka || kb
  | .natLor, [ka, kb] | .natXor, [ka, kb] | .natGcd, [ka, kb] => ka && kb
  | .natSub, ka :: _ | .natDiv, ka :: _ | .natMod, ka :: _ | .natShr, ka :: _
  | .natPred, ka :: _ => ka
  | .word w op, _ => op.resultWidth w != .w64
  | _, _ => false

/-- The tagged registers of `fd` statically known to hold an immediate, in one pass over the
blocks in order (every register has one definition; a block parameter is not known). When
`wrapSizeId` is set to the shared `Array.size` wrapper id, calls to it are also known immediates
(every array size fits below `2^63`). -/
def immVarsOf (raw : VReg → Option Src.Width) (fd : Cfg.Fun)
    (wrapSizeId : Option FunId := none) : Src.NatSet :=
  fd.blocks.foldl (init := .leaf) fun s b => b.body.foldl (init := s) fun s i =>
    match i with
    | .bind x (.fir (.prim op as)) =>
      if immResult op (as.map (argKnown raw s.contains)) then Src.NatSet.insert s x else s
    | .bind x (.fir (.arg a)) => if argKnown raw s.contains a then Src.NatSet.insert s x else s
    | .bind x (.alloc c [] _) => if c.arity == 0 then Src.NatSet.insert s x else s
    | .bind x (.fir (.call g _)) => if wrapSizeId == some g then Src.NatSet.insert s x else s
    | _ => s

/-- Whether a call `g as` in function `f` is a reference-count marker (`inc`, `dec`, or `freeLeaf`)
on a register known to hold an immediate (`R.immVar f y` or `R.below63 f y`), so the call is a
no-op. -/
def isElidedRcCall (R : CellTables) (f : FunId) (g : FunId) (as : List Fir.Arg) : Bool :=
  match as with
  | [.var y, _] => R.slow.inc == some g && (R.immVar f y || R.below63 f y)
  | [.var y] =>
    (R.slow.dec == some g || R.slow.freeLeaf == some g) && (R.immVar f y || R.below63 f y)
  | _ => false

def CellTables.known (R : CellTables) (f : FunId) (a : Fir.Arg) : Bool :=
  argKnown (R.varWidth f) (R.immVar f) a

/-- Whether a `Nat` primitive reads its operands as naturals (so a cell operand needs its slow
path). Words and array operations do not. -/
def isNatPrim : Lam.Prim → Bool
  | .word .. | .arr _ => false
  | _ => true

/-- The sixteen `Nat` primitives (`isNatPrim`). -/
def natPrims : List Lam.Prim :=
  [.natAdd, .natSub, .natMul, .natDiv, .natMod, .natPow, .natGcd, .natBeq, .natBle, .natLand,
   .natLor, .natXor, .natShl, .natShr, .natPred, .natBlt]

/-- The operands whose tag `op` must test: those not known to be immediates. `natBeq` needs none
once one operand is an immediate (a cell is never equal to an immediate, and two immediates are
equal exactly when their words are). -/
def untested (op : Lam.Prim) (as : List Lir.Arg) (known : List Bool) : List Lir.Arg :=
  let open_ := (as.zip (known ++ List.replicate as.length false)).filterMap fun (a, k) =>
    match a with
    | .imm _ => none
    | _ => if k then none else some a
  if op == .natBeq && open_.length < as.length then [] else open_

/-! ## Slow edges -/

/-! ## Cells for naturals from `2^63` on -/

/-- The canonical limbs of `n` (least significant first; none for `0`) as immediates; `fuel ≥ n`
suffices since each step divides by `2^64`. -/
def limbImms : Nat → Nat → List Lir.Arg
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else .imm (UInt64.ofNat (n % 2 ^ 64)) :: limbImms fuel (n / 2 ^ 64)

/-- The statements placing the limbs `ls` (least significant first, canonical) in a counted leaf
cell `c`: a fresh `.packed .w64` array cell from `alloc` (one reference, size `0`), its limbs and
size stored. -/
def leafCountedStmts (alloc : FunId) (c : VReg) (ls : List Lir.Arg) : List Lir.Stmt :=
  [.call [c] alloc [.imm (UInt64.ofNat ls.length)]] ++
    ls.zipIdx.map (fun (l, i) =>
      .store .w64 { base := some (.v c), disp := Rc.Array.arrayPayloadOffset + 8 * i } l) ++
    [.store .w64 { base := some (.v c), disp := Rc.Array.arraySizeOffset }
       (.imm (UInt64.ofNat ls.length))]

/-- A literal `n` as a tagged operand of `f`: its immediate `2n + 1`, below `2^63`. A literal from
`2^63` on has no tagged operand form: the producer (`NatCells.Box`) binds each to a counted cell
by an all-literal primitive (`litFold`), and the big-literal gate (`NatCells.bigLitRefusal`)
refuses a program with one left at a tagged position, so the compile fails on one here. -/
def natLitCells (f : FunId) (n : Nat) : M (Option Lir.Arg) :=
  match natWord n with
  | some w => pure (some (.imm w))
  | none => throw (.internal f "a natural literal from 2^63 on at a tagged position")

/-- `checked64` with cells: the raw 64-bit `r` as a tagged natural the source owns, `2r + 1` below
`2^63` and a one-limb leaf cell counted with one reference (`leafCountedStmts`, cold) from `2^63`
on; with no allocator, `checked64`'s `natOverflow`. -/
def checked64Cells (alloc? : Option FunId) (x : VReg) (r : Lir.Arg) : M Unit :=
  match alloc? with
  | none => checked64 x r
  | some alloc => do
    let c ← freshReg
    let small ← newLabel
    let big ← newLabel
    let join ← newLabel
    close (.br .ugt r (.imm 0x7fffffffffffffff) (loc big) (loc small))
    put big { body := leafCountedStmts alloc c [r]
              term := .jump ⟨.loc join, [.v c]⟩, cold := true }
    openAt small
    let t ← temp (retag r)
    close (.jump ⟨.loc join, [t]⟩)
    openAt join [x]

/-- The target of a failing edge: `fail natOverflow`. -/
def failHere : M Nat :=
  coldBlock (.fail .natOverflow)

/-- `LowerRaw.deliverRaw` with `checked64Cells` for a 64-bit natural delivered tagged: a value the
source owns as a natural (`UInt64.toNat`, the predecessor of a raw successor), placed in a counted
cell from `2^63` on. -/
def deliverCells (alloc? : Option FunId) (x : VReg) (want : Option Src.Width) (srcW : Src.Width)
    (r : Lir.Arg) : M Unit :=
  if want.isNone && srcW == .w64 then checked64Cells alloc? x r
  else LowerRaw.deliverRaw x want srcW r

/-- The increments of a slow edge's operands: a call of `inc` on each register occurrence. -/
def incOperands (inc : FunId) (as : List Lir.Arg) : M (List Lir.Stmt) :=
  as.filterMapM fun
    | .v x => do pure (some (.call [← freshReg] inc [.v x, .imm 3]))
    | _ => pure none

/-- The cold slow block of `op` on `as`: the operands' increments, the call of its entry and the
result made unique, which goes to `join`; with no entry, no `inc` or no `unique`,
`fail natOverflow`. -/
def slowBlock (S : NatSlow) (op : Lam.Prim) (as : List Lir.Arg) (join : Nat) : M Nat :=
  match S.entry op, S.inc, S.unique with
  | some g, some inc, some unique => do
    let incs ← incOperands inc as
    let r ← freshReg
    let u ← freshReg
    let l ← newLabel
    put l { body := incs ++ [.call [r] g as, .call [u] unique [.v r]]
            term := .jump ⟨.loc join, [.v u]⟩, cold := true }
    pure l
  | _, _, _ => coldBlock (.fail .natOverflow)

/-- Run `m` and send every `fail natOverflow` block it adds (its overflow edges) to `slow`. -/
def overflowTo (slow : Nat) (m : M Unit) : M Unit := do
  let start := (← get).next
  m
  modify fun st =>
    let redirect (d : Src.NatMap PBlock) (l : Nat) : Src.NatMap PBlock :=
      match d.get? l with
      | some b => match b.term with
        | .fail .natOverflow => d.insert l { b with term := .jump (loc slow) }
        | _ => d
      | none => d
    { st with done := (List.range' start (st.next - start)).foldl redirect st.done }

/-- Close the open block with the tag test of `ts` (an even word among them goes to `slow`) and
continue in a new block; nothing for `[]`. Two operands share one test of `a &&& b`. -/
def tagTest (ts : List Lir.Arg) (slow : Nat) : M Unit := do
  match ts with
  | [] => pure ()
  | a :: rest =>
    let t ← rest.foldlM (fun acc b => bin .and acc b) a
    let fast ← newLabel
    close (.br .tz t (.imm 1) (loc slow) (loc fast))
    openAt fast

/-- `fast slow? r` computes `op`'s result into `r` on immediates (`slow?`: where its overflow
edge may go); the operands `ts` are tag-tested first. With no entry the result lands in `x`
directly and both edges fail; with one, both edges call it and the results join in `x`. -/
def guarded (S : NatSlow) (bad : M Nat) (op : Lam.Prim) (as ts : List Lir.Arg) (x : VReg)
    (fast : Option Nat → VReg → M Unit) : M Unit :=
  match S.entry op with
  | none => do
    if !ts.isEmpty then
      let bad ← bad
      tagTest ts bad
    fast none x
  | some _ => do
    let join ← newLabel
    let slow ← slowBlock S op as join
    tagTest ts slow
    let r ← freshReg
    fast (some slow) r
    close (.jump ⟨.loc join, [.v r]⟩)
    openAt join [x]

/-- A tagged primitive with cells (`known`: the operands known to be immediates). With an entry,
every overflow edge of the fast path (`Lower.primitive`'s, `natAdd`'s carry) goes to the slow edge,
and `natPow`, whose fast path is a runtime call that fails on overflow, always calls its entry. -/
def primCells (f : FunId) (T : Tables) (S : NatSlow) (bad : M Nat) (x : VReg) (op : Lam.Prim)
    (as : List Lir.Arg) (known : List Bool) : M Unit :=
  if !isNatPrim op then Lower.primitive f T x op as
  else if op == .natPow && (S.entry op).isSome then do
    let join ← newLabel
    let slow ← slowBlock S op as join
    close (.jump (loc slow))
    openAt join [x]
  else guarded S bad op as (untested op as known) x fun slow? r =>
    match op, as, slow? with
    | .natAdd, [a, b], some slow => do
      let (a', b') ← match a, b with
        | a, .imm w => pure (a, Lir.Arg.imm (w - 1))
        | .imm w, b => pure (b, Lir.Arg.imm (w - 1))
        | a, b => do pure (a, ← bin .sub b (.imm 1))
      let ok ← newLabel
      close (.brOvf .addC r a' b' (loc ok) (loc slow))
      openAt ok
    | _, _, some slow => overflowTo slow (Lower.primitive f T r op as)
    | _, _, none => Lower.primitive f T r op as

/-- `Lower.proj` with the `natSucc` peel of a possibly-cell tagged `y` guarded as `natPred`. -/
def projCells (f : FunId) (R : CellTables) (x y : VReg) (c : Key.CtorKey) (i : Nat) : M Unit :=
  if R.base.known.natSucc == some c && !R.immVar f y then
    guarded R.slow failHere .natPred [.v y] [.v y] x fun _ r => proj f R.base r y c i
  else proj f R.base x y c i

/-! ## The raw-aware lowering -/


/-- The raw word of the tagged natural in `t` for a raw position of width `w` (whose layout bounds
it below `2^w`). Below width 64 it is an immediate: untag it. At width 64 it may be a cell: an
immediate is untagged; a cell of one limb gives the limb; a longer cell (a natural from `2^64`
on, which the layout excludes) fails with `natOverflow`. -/
def untagW (w : Src.Width) (t : VReg) (fail : M Nat) : M Lir.Arg :=
  if w != .w64 then bin .shr (.v t) (.imm 1)
  else do
    let r ← freshReg
    let u ← freshReg
    let n ← freshReg
    let l ← freshReg
    let imm ← newLabel
    let cell ← newLabel
    let one ← newLabel
    let join ← newLabel
    let bad ← fail
    close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm))
    put imm { body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
              term := .jump ⟨.loc join, [.v u]⟩ }
    put cell { body := [.assign n (.load .w64 .zero
                 { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
               term := .br .ne (.v n) (.imm 1) (loc bad) (loc one), cold := true }
    put one { body := [.assign l (.load .w64 .zero
                { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
              term := .jump ⟨.loc join, [.v l]⟩, cold := true }
    openAt join [r]
    pure (.v r)

/-- The largest raw 64-bit word, `2^64 - 1`: the saturated value of a natural from `2^64` on. -/
def satWord : Word := UInt64.ofNat (2 ^ 64 - 1)

/-- `untagW .w64` saturating: a cell of more than one limb (a natural from `2^64` on) gives
`satWord` instead of failing. The immediate and one-limb paths are `untagW .w64`'s. -/
def untagSat (t : VReg) : M Lir.Arg := do
  let r ← freshReg
  let u ← freshReg
  let n ← freshReg
  let l ← freshReg
  let imm ← newLabel
  let cell ← newLabel
  let one ← newLabel
  let join ← newLabel
  let big ← coldBlock (.jump ⟨.loc join, [.imm satWord]⟩)
  close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm))
  put imm { body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
            term := .jump ⟨.loc join, [.v u]⟩ }
  put cell { body := [.assign n (.load .w64 .zero
               { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
             term := .br .ne (.v n) (.imm 1) (loc big) (loc one), cold := true }
  put one { body := [.assign l (.load .w64 .zero
              { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
            term := .jump ⟨.loc join, [.v l]⟩, cold := true }
  openAt join [r]
  pure (.v r)

/-- The low 64 bits of the tagged natural in `t`: an immediate untagged, a cell's least
significant limb. A natural's cell is canonical with at least one limb (`natCell?`), so no size
test is needed. -/
def untagLow (t : VReg) : M Lir.Arg := do
  let r ← freshReg
  let u ← freshReg
  let l ← freshReg
  let imm ← newLabel
  let cell ← newLabel
  let join ← newLabel
  close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm))
  put imm { body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
            term := .jump ⟨.loc join, [.v u]⟩ }
  put cell { body := [.assign l (.load .w64 .zero
               { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
             term := .jump ⟨.loc join, [.v l]⟩, cold := true }
  openAt join [r]
  pure (.v r)

/-- Coerce an operand into a raw untagged 64-bit word (`[0, 2^64)`): `LowerRaw.toRaw`, except
that a tagged register not known to be an immediate goes through `untagW .w64`. -/
def toRaw (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    if (R.varWidth f y).isNone && !R.immVar f y then do pure (some (← untagW .w64 y failHere))
    else LowerRaw.toRaw f R.toRawTables (.var y)
  | a => LowerRaw.toRaw f R.toRawTables a

/-- Coerce an operand into its value modulo `2^64` as a raw word, the operand of `UInt*.ofNat`
(whose meaning is the operand modulo `2^w`, `wordRawW` masking the rest): `toRaw`, except that a
tagged register not known to be an immediate goes through `untagLow` and a literal is reduced. -/
def toRawLow (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    if (R.varWidth f y).isNone && !R.immVar f y then do pure (some (← untagLow y))
    else LowerRaw.toRaw f R.toRawTables (.var y)
  | .lit (.nat n) => pure (some (.imm (UInt64.ofNat n)))
  | a => LowerRaw.toRaw f R.toRawTables a

/-- Coerce an operand into the raw word of `min n (2^64 - 1)` for the natural `n` it denotes:
`toRaw`, except that a tagged register not known to be an immediate goes through `untagSat` and a
literal is saturated. -/
def toRawSat (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    if (R.varWidth f y).isNone && !R.immVar f y then do pure (some (← untagSat y))
    else LowerRaw.toRaw f R.toRawTables (.var y)
  | .lit (.nat n) => pure (some (.imm (UInt64.ofNat (min n (2 ^ 64 - 1)))))
  | a => LowerRaw.toRaw f R.toRawTables a

/-- `toRawLow` of every operand, or `none` when one has no raw word. -/
def toRawLowArgs (f : FunId) (R : CellTables) : List Fir.Arg → M (Option (List Lir.Arg))
  | [] => pure (some [])
  | a :: as => do
    match ← toRawLow f R a with
    | none => pure none
    | some la =>
      match ← toRawLowArgs f R as with
      | none => pure none
      | some las => pure (some (la :: las))

/-- Coerce an operand into a tagged word (`2n + 1` or pointer): `LowerRaw.toTagged`, except that a
literal goes through `natLitCells`. A raw 64-bit register reaching a tagged position is certified
below `2^63` (`cellsLayout` keeps no other raw, and `wordBoxingRefusal` refuses a word-defined one
there), so `LowerRaw.toTagged`'s retag applies. -/
def toTagged (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .lit (.nat n) => natLitCells f n
  | a => LowerRaw.toTagged f R.toRawTables a

/-- Coerce an operand to match `want` (`some _` = raw, `none` = tagged). -/
def coerceAt (f : FunId) (R : CellTables) (want : Option Src.Width) (a : Fir.Arg) :
    M (Option Lir.Arg) :=
  match want with
  | some _ => toRaw f R a
  | none => toTagged f R a

def coerceArgs (f : FunId) (R : CellTables) :
    List (Option Src.Width) → List Fir.Arg → M (Option (List Lir.Arg))
  | _, [] => pure (some [])
  | ws, a :: as => do
    match ← coerceAt f R (ws.headD none) a with
    | none => pure none
    | some la =>
      match ← coerceArgs f R ws.tail as with
      | none => pure none
      | some las => pure (some (la :: las))

def withCoercedArgs (f : FunId) (R : CellTables) (ws : List (Option Src.Width))
    (as : List Fir.Arg) (k : List Lir.Arg → M Unit) : M Bool := do
  match ← coerceArgs f R ws as with
  | some las => k las; pure true
  | none => close (.fail .natOverflow); pure false

/-- `coerceAt`, or `toRawSat` at a saturating raw 64-bit position (a flag at any other position
has no effect). -/
def coerceAtSat (f : FunId) (R : CellTables) (want : Option Src.Width) (sat : Bool)
    (a : Fir.Arg) : M (Option Lir.Arg) :=
  if sat && want == some .w64 then toRawSat f R a else coerceAt f R want a

/-- `coerceArgs` with the saturating positions `sats` (a missing entry does not saturate). -/
def coerceArgsSat (f : FunId) (R : CellTables) :
    List (Option Src.Width) → List Bool → List Fir.Arg → M (Option (List Lir.Arg))
  | _, _, [] => pure (some [])
  | ws, sats, a :: as => do
    match ← coerceAtSat f R (ws.headD none) (sats.headD false) a with
    | none => pure none
    | some la =>
      match ← coerceArgsSat f R ws.tail sats.tail as with
      | none => pure none
      | some las => pure (some (la :: las))

def withCoercedArgsSat (f : FunId) (R : CellTables) (ws : List (Option Src.Width))
    (sats : List Bool) (as : List Fir.Arg) (k : List Lir.Arg → M Unit) : M Bool := do
  match ← coerceArgsSat f R ws sats as with
  | some las => k las; pure true
  | none => close (.fail .natOverflow); pure false

/-- Whether a tagged edge position receives a literal with no immediate word (`2^63` on), which
the trampoline coerces, and the compile then refuses (`natLitCells`). -/
def bigLitTagged : List (Option Src.Width) → List Fir.Arg → Bool
  | _, [] => false
  | ws, a :: as =>
    (match ws.headD none, a with
     | none, .lit (.nat n) => (natWord n).isNone
     | _, _ => false) || bigLitTagged ws.tail as

/-- Whether an operand of `f` that a comparison reads raw may denote a natural from `2^64` on: a
tagged register that is neither an immediate nor certified below `2^64`, or a literal from `2^64`
on. `compareReadsRaw` reads such an operand raw only beside a raw register. -/
def CellTables.wideOperand (R : CellTables) (f : FunId) : Fir.Arg → Bool
  | .var y => (R.varWidth f y).isNone && !R.immVar f y && !R.below64 f y
  | .lit (.nat n) => 2 ^ 64 ≤ n
  | _ => false

/-- The side of the wide operand (`wideOperand`) of a comparison of `a` and `b`: `some true` on
the left, `some false` on the right, `none` for neither. -/
def CellTables.wideSide (R : CellTables) (f : FunId) (a b : Fir.Arg) : Option Bool :=
  if R.wideOperand f a then some true else if R.wideOperand f b then some false else none

/-- Whether `x := op as` is lowered on raw 64-bit words (`natRaw64`): `x` is raw, `op` has a raw
64-bit form (`isNatRaw64`), and no operand may denote a natural from `2^64` on (`wideOperand`),
which no raw word holds. Otherwise the operands are read tagged and the primitive runs on cells. -/
def CellTables.rawNat64 (R : CellTables) (f : FunId) (x : VReg) (op : Lam.Prim)
    (as : List Fir.Arg) : Bool :=
  (R.varWidth f x).isSome && isNatRaw64 op as && !as.any (R.wideOperand f)

/-! ## Primitives on literals -/

/-- The naturals of operands that are all natural literals, or `none`. -/
def litNats : List Fir.Arg → Option (List Nat)
  | [] => some []
  | .lit (.nat n) :: as => (litNats as).map (n :: ·)
  | _ :: _ => none

/-- Whether folding `op` on `ns` stays within a bounded result: `natPow` only with exponent `0`,
or an exponent `b ≤ 1024` and a base below `2 ^ (1024 / b)`; `natShl` only by `b ≤ 1024` of an
operand below `2 ^ (1024 - b)`. Every other primitive's result is at most about the size of its
operands together. -/
def foldBounded : Lam.Prim → List Nat → Bool
  | .natPow, [a, b] => b == 0 || (b ≤ 1024 && a < 2 ^ (1024 / b))
  | .natShl, [a, b] => b ≤ 1024 && a < 2 ^ (1024 - b)
  | _, _ => true

/-- The natural `m` a `Nat` primitive denotes on operands that are all natural literals
(`Lam.Prim.sem`), which the lowering places without running the primitive; `none` for a word or
array primitive, an operand that is not a natural literal, a decision, or an unbounded fold
(`foldBounded`). -/
def litFold (op : Lam.Prim) (as : List Fir.Arg) : Option Nat :=
  if !isNatPrim op then none
  else
    match litNats as with
    | none => none
    | some ns =>
      if !foldBounded op ns then none
      else
        match op.sem ns with
        | some (.nat m) => some m
        | _ => none

/-- The statements placing `n` in a fresh counted leaf cell `c` of one reference
(`leafCountedStmts` of its canonical limbs). A natural of `2^64` limbs or more has a limb count no
allocation request carries: it gets the request `2^64 - 1`, above every capacity, which the
allocator refuses with the heap stop. -/
def countedLitStmts (alloc : FunId) (c : VReg) (n : Nat) : List Lir.Stmt :=
  if (limbImms n n).length < 2 ^ 64 then leafCountedStmts alloc c (limbImms n n)
  else [.call [c] alloc [.imm (UInt64.ofNat (2 ^ 64 - 1))]]

/-- The tagged natural `m` the lowering computes, in `x`: the immediate `2m + 1` below `2^63`;
from `2^63` on a fresh counted leaf cell owned by `x` (`countedLitStmts`), or with no allocator
`natOverflow`. -/
def foldCells (alloc? : Option FunId) (x : VReg) (m : Nat) : M Bool :=
  match natWord m, alloc? with
  | some w, _ => do assign x (.arg (.imm w)); pure true
  | none, some alloc => do (countedLitStmts alloc x m).forM emit; pure true
  | none, none => do close (.fail .natOverflow); pure false

/-- The raw natural `m` the lowering computes, in `x` of width `w`: the immediate when `m` is
below `2^w`, else `natOverflow`. -/
def foldRaw (w : Src.Width) (x : VReg) (m : Nat) : M Bool :=
  if m < w.size then do assign x (.arg (.imm (UInt64.ofNat m))); pure true
  else do close (.fail .natOverflow); pure false

/-- The decision of the comparison `c` (`.eq`, `.ule` or `.ult`) of a word below `2^64` with a
natural from `2^64` on, the latter on the left (`left`) or on the right: they are never equal, and
`≤` and `<` hold exactly when the larger operand is on the right. -/
def wideDecision (c : Lir.Cond) (left : Bool) : Bool :=
  c != .eq && !left

/-- A comparison operand read raw (`toRaw`), except that a wide register (`wideOperand`) is read
by `untagW .w64` whose cell of two or more limbs, a natural from `2^64` on (the cells being
canonical), goes to `big`. -/
def toRawOr (f : FunId) (R : CellTables) (big : Nat) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    if R.wideOperand f (.var y) then do pure (some (← untagW .w64 y (pure big)))
    else toRaw f R (.var y)
  | a => toRaw f R a

/-- Whether an operand is a literal. -/
def isLit : Fir.Arg → Bool
  | .lit _ => true
  | _ => false

/-- `x := a c b` read raw with a wide operand on the left (`left`) or the right: a wide literal
gives the decision `wideDecision`; a wide register's cell of two or more limbs gives it on a
cold edge to the join that receives the selected word otherwise. Never stops and never
allocates. -/
def compareWide (f : FunId) (R : CellTables) (x : VReg) (c : Lir.Cond) (a b : Fir.Arg)
    (left : Bool) : M Bool := do
  let some (t, e) := R.base.bools | throw (.noBool f)
  let k : Lir.Arg := .imm (if wideDecision c left then t else e)
  if isLit (if left then a else b) then
    assign x (.arg k)
    pure true
  else
    let join ← newLabel
    let big ← coldBlock (.jump ⟨.loc join, [k]⟩)
    let la? ← toRawOr f R big a
    let lb? ← toRawOr f R big b
    match la?, lb? with
    | some la, some lb =>
      let r ← freshReg
      assign r (.select c .w64 la lb (.imm t) (.imm e))
      close (.jump ⟨.loc join, [.v r]⟩)
      openAt join [x]
      pure true
    | _, _ =>
      close (.fail .natOverflow)
      pure false


/-- Edge lowering supporting inline boundary coercions; emits a small trampoline block only when
an edge argument actually crosses raw ↔ tagged or is a literal from `2^63` on at a tagged
position. -/
def edgeRaw (f : FunId) (R : CellTables) (src : Nat) (e : Cfg.Edge) : M PEdge := do
  unless e.back == decide (e.target ≤ src) do throw (.edgeOrder f src)
  let ws := R.paramWidths f e.target
  if !edgeNeedsCoerce R.toRawTables f ws e.args &&
      !bigLitTagged ws e.args then LowerRaw.edgeDirect f R.toRawTables src e
  else do
    let savedCur ← get
    let tramp ← newLabel
    openAt tramp
    let ok ← withCoercedArgs f R ws e.args fun las => close (.jump ⟨.blk e.target, las⟩)
    let _ := ok
    -- restore caller's open block
    modify fun st => { st with cur := savedCur.cur, params := savedCur.params, acc := savedCur.acc }
    pure (loc tramp)

/-- One instruction under `LowerRaw`. -/
def instrRaw (f : FunId) (R : CellTables) : Cfg.Instr → M Bool
  | .bind x (.fir (.arg a)) =>
    withCoercedArgs f R [R.varWidth f x] [a] fun
      | [la] => assign x (.arg la)
      | _ => pure ()
  | .bind x (.fir (.prim (.word w op) as)) => do
    let las? ← if op == .ofNat then toRawLowArgs f R as
      else coerceArgs f R (List.replicate as.length (some w)) as
    match las? with
    | none => close (.fail .natOverflow); pure false
    | some las =>
      if (R.varWidth f x).isSome then wordRawW f x w op las
      else do
        let r ← freshReg
        wordRawW f r w op las
        if op == .toNat then deliverCells R.leafAlloc x none (op.resultWidth w) (.v r)
        else LowerRaw.deliverRaw x none (op.resultWidth w) (.v r)
      pure true
  | .bind x (.fir (.prim op as)) =>
    match compareOf op, as with
    | some c, [a, b] =>
      if R.rawCompare f a b then
        match R.wideSide f a b with
        | some left => compareWide f R x c a b left
        | none =>
          withCoercedArgs f R [some .w64, some .w64] [a, b] fun
            | [la, lb] => do
              let some (t, e) := R.base.bools | throw (.noBool f)
              assign x (.select c .w64 la lb (.imm t) (.imm e))
            | _ => pure ()
      else
        withCoercedArgs f R [none, none] [a, b] fun las =>
          primCells f R.base R.slow failHere x op las [R.known f a, R.known f b]
    | _, _ =>
      if R.rawNat64 f x op as then
        withCoercedArgs f R (List.replicate as.length (some .w64)) as
          (natRaw64 f x (R.checkedVar f x) op)
      else
        match R.varWidth f x, litFold op as with
        | some w, some m => foldRaw w x m
        | none, some m => foldCells R.leafAlloc x m
        | some w, none =>
          withCoercedArgs f R (List.replicate as.length none) as fun las => do
            let t ← freshReg
            primCells f R.base R.slow failHere t op las (as.map (R.known f))
            assign x (.arg (← untagW w t failHere))
        | none, none =>
          withCoercedArgs f R (List.replicate as.length none) as fun las =>
            primCells f R.base R.slow failHere x op las (as.map (R.known f))
  | .bind x (.fir (.call g as)) =>
    if isElidedRcCall R f g as then pure true
    else
      withCoercedArgsSat f R (R.paramWidths g 0) (R.satParams g) as fun las => do
        match R.varWidth f x, R.retWidth g with
        | some _, some _ | none, none => emit (.call [x] g las)
        | some w, none => do
          let t ← freshReg
          emit (.call [t] g las)
          assign x (.arg (← untagW w t failHere))
        | none, some w => do
          let t ← freshReg
          emit (.call [t] g las)
          LowerRaw.deliverRaw x none w (.v t)
  | .bind _ (.fir (.ctor ..)) => throw (.form f "a Fir constructor in Cfg")
  | .bind _ (.fir (.proj ..)) => throw (.form f "a Fir projection in Cfg")
  | .bind x (.alloc c as _) =>
    withCoercedArgs f R (List.replicate as.length none) as (alloc f R.base x c)
  | .bind x (.proj y c i) => do
    if R.base.known.natSucc == some c && (R.varWidth f y).isSome then
      if i == 0 then
        match R.varWidth f x with
        | some _ => assign x (.bin .sub .w64 (.v y) (.imm 1))
        | none =>
          let t ← freshReg
          assign t (.bin .sub .w64 (.v y) (.imm 1))
          deliverCells R.leafAlloc x none ((R.varWidth f y).getD .w64) (.v t)
      else throw (.form f "a projection past the Nat successor's field")
    else match R.varWidth f x with
    | some w => do
      let t ← freshReg
      projCells f R t y c i
      assign x (.arg (← untagW w t failHere))
    | none => projCells f R x y c i
    pure true

def instrsRaw (f : FunId) (R : CellTables) : List Cfg.Instr → M Bool
  | [] => pure true
  | i :: is => do if ← instrRaw f R i then instrsRaw f R is else pure false

def chainRaw (f : FunId) (R : CellTables) (src : Nat) (x : Lir.Arg) :
    List (Lir.Arg × Cfg.Edge) → Cfg.Edge → M Unit
  | [], els => do close (.jump (← edgeRaw f R src els))
  | [(w, e)], els => do
    let pe ← edgeRaw f R src e
    let pels ← edgeRaw f R src els
    close (.br .eq x w pe pels)
  | (w, e) :: rest, els => do
    let pe ← edgeRaw f R src e
    let l ← newLabel
    close (.br .eq x w pe (loc l))
    openAt l
    chainRaw f R src x rest els

def chainOrRaw (f : FunId) (R : CellTables) (src : Nat) (x : Lir.Arg)
    (tests : List (Lir.Arg × Cfg.Edge)) : Option Cfg.Edge → M Unit
  | some d => chainRaw f R src x tests d
  | none =>
    match unsnoc tests with
    | some (init, (_, last)) => chainRaw f R src x init last
    | none => close .trap

def switchRaw (f : FunId) (R : CellTables) (src : Nat) (x : VReg)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) : M Unit := do
  let es ← alts.mapM (LowerRaw.switchKindRaw f R.toRawTables src)
  let nats := es.filter (·.1.isNat)
  if !nats.isEmpty then
    unless nats.length == es.length do throw (.switch f src "Nat keys mixed with other keys")
    let es' ← es.mapM fun (k, e) => do pure (k, ← edgeRaw f R src e)
    let dd ← d.mapM (edgeRaw f R src)
    if (R.varWidth f x).isSome then natSwitchRaw x es' dd else natSwitch x es' dd
  else
    let cells := es.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
    let imms := es.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none
    match cells, imms, d with
    | [], imms, dd => chainOrRaw f R src (.v x) imms dd
    | cells, [], none => do chainOrRaw f R src (← loadTag x) cells none
    | cells, imms, dd => do
      let p ← newLabel
      let i ← newLabel
      close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
      openAt p
      chainOrRaw f R src (← loadTag x) cells dd
      openAt i
      chainOrRaw f R src (.v x) imms dd

def fusedSwitchRaw (f : FunId) (R : CellTables) (src : Nat) (c : Lir.Cond) (a b : Lir.Arg)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) : M Unit := do
  let te ← (boolEdge alts d R.base.known.boolTrue).mapM (edgeRaw f R src)
  let fe ← (boolEdge alts d R.base.known.boolFalse).mapM (edgeRaw f R src)
  fusedClose c a b te fe

/-- The edge a fused `Bool` switch takes on the decision `d`, as `fusedClose` closes it: the
decision's edge when both exist, the only edge when one does, a trap when none does. -/
def decidedTerm (d : Bool) (te fe : Option PEdge) : PTerm :=
  match te, fe with
  | some t, some e => .jump (if d then t else e)
  | some t, none | none, some t => .jump t
  | none, none => .trap

/-- `fusedSwitchRaw` of a comparison read raw with a wide operand on the left (`left`) or the
right: a wide literal takes the edge of `wideDecision`; a wide register's cell of two or more
limbs takes it from a cold block. Never stops and never allocates. -/
def fusedWideRaw (f : FunId) (R : CellTables) (src : Nat) (c : Lir.Cond) (a a' : Fir.Arg)
    (left : Bool) (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) : M Unit := do
  let dec := wideDecision c left
  if isLit (if left then a else a') then
    let te ← (boolEdge alts d R.base.known.boolTrue).mapM (edgeRaw f R src)
    let fe ← (boolEdge alts d R.base.known.boolFalse).mapM (edgeRaw f R src)
    close (decidedTerm dec te fe)
  else
    let big ← newLabel
    let la? ← toRawOr f R big a
    let la'? ← toRawOr f R big a'
    match la?, la'? with
    | some la, some la' =>
      let te ← (boolEdge alts d R.base.known.boolTrue).mapM (edgeRaw f R src)
      let fe ← (boolEdge alts d R.base.known.boolFalse).mapM (edgeRaw f R src)
      put big { term := decidedTerm dec te fe, cold := true }
      fusedClose c la la' te fe
    | _, _ =>
      put big { term := .fail .natOverflow, cold := true }
      close (.fail .natOverflow)


def termRaw (f : FunId) (R : CellTables) (src : Nat) : Cfg.Term → M Unit
  | .jump e => do
    unless e.back == decide (e.target ≤ src) do throw (.edgeOrder f src)
    let _ ← withCoercedArgs f R (R.paramWidths f e.target) e.args fun las =>
      close (.jump ⟨.blk e.target, las⟩)
  | .switch x alts d => switchRaw f R src x alts d
  | .ret a => do
    let _ ← withCoercedArgs f R [R.retWidth f] [a] fun
      | [la] => close (.ret la)
      | _ => pure ()
  | .tcall g as => do
    let _ ← withCoercedArgs f R (R.paramWidths g 0) as fun las => do
      match R.retWidth f, R.retWidth g with
      | some _, some _ | none, none => close (.tail g las)
      | some w, none => do
        let t ← freshReg
        emit (.call [t] g las)
        let u ← untagW w t (coldBlock (.fail .natOverflow))
        close (.ret u)
      | none, some w => do
        let t ← freshReg
        emit (.call [t] g las)
        let r ← freshReg
        LowerRaw.deliverRaw r none w (.v t)
        close (.ret (.v r))
  | .trap => close .trap

/-- The comparison primitive a fused `Bool` switch on condition `c` stands for. -/
def compareOp : Lir.Cond → Lam.Prim
  | .eq => .natBeq
  | .ule => .natBle
  | _ => .natBlt

/-- Whether a fused comparison of tagged `a`, `a'` needs a tag test (`untested`). -/
def fusedTested (f : FunId) (R : CellTables) (c : Lir.Cond) (a a' : Fir.Arg) : Bool :=
  !R.rawCompare f a a' &&
    !(untested (compareOp c) [.v 0, .v 0] [R.known f a, R.known f a']).isEmpty

/-- `LowerRaw.fusedEndRaw`; a tagged comparison whose operands may be cells is tag-tested first,
its slow edge failing with `natOverflow` (`blockCodeRaw` does not fuse it when the comparison
has a library entry). A comparison read raw with an operand that may be a natural from `2^64` on
(`wideSide`) branches through `fusedWideRaw`. -/
def fusedEndRaw (f : FunId) (R : CellTables) (src : Nat) (b : Cfg.Block) (c : Lir.Cond)
    (a a' : Fir.Arg) : M Unit := do
  let raw := R.rawCompare f a a'
  match (if raw then R.wideSide f a a' else none), b.term with
  | some left, .switch _ alts d => fusedWideRaw f R src c a a' left alts d
  | _, _ =>
    let ws : List (Option Src.Width) := if raw then [some .w64, some .w64] else [none, none]
    let _ ← withCoercedArgs f R ws [a, a'] fun
      | [la, la'] => do
        if !raw then
          let ts := untested (compareOp c) [la, la'] [R.known f a, R.known f a']
          if !ts.isEmpty then
            let bad ← failHere
            tagTest ts bad
        match b.term with
        | .switch _ alts d => fusedSwitchRaw f R src c la la' alts d
        | t => termRaw f R src t
      | _ => pure ()

def blockCodeRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (src : Nat)
    (b : Cfg.Block) : M Unit :=
  match fusable R.base uses b with
  | some (init, c, a, a') =>
    if fusedTested f R c a a' && (R.slow.entry (compareOp c)).isSome then do
      if ← instrsRaw f R b.body then termRaw f R src b.term
    else do if ← instrsRaw f R init then fusedEndRaw f R src b c a a'
  | none => do if ← instrsRaw f R b.body then termRaw f R src b.term

def blockRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (src : Nat) (entry : Bool)
    (b : Cfg.Block) : M Unit := do
  openAt 0 (if entry then [] else b.params.map (·.1))
  blockCodeRaw f R uses src b

def chunksRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (merged : Bool) :
    List (Cfg.Block × Nat) → VReg → Except Error (List (List PBlock) × VReg)
  | [], fresh => pure ([], fresh)
  | (b, i) :: bs, fresh => do
    let ((), st) ← (blockRaw f R uses i (merged && i == 0) b).run { fresh }
    let blocks ← chunkBlocks f st
    let (rest, fresh) ← chunksRaw f R uses merged bs st.fresh
    pure (blocks :: rest, fresh)

def functionRaw' (R : CellTables) (f : FunId) (fd : Cfg.Fun) :
    Except Error (List VReg × List Lir.Block) := do
  let some b0 := fd.blocks.head? | throw (.missingBlock f 0)
  if let some b := misordered fd then throw (.edgeOrder f b)
  let merged := !(fd.blocks.any fun b => b.term.edges.any (·.target == 0))
  let supply := max fd.vars (maxVar fd + 1)
  let arity := b0.params.length
  let (params, supply) :=
    if merged then (b0.params.map (·.1), supply)
    else ((List.range arity).map (supply + ·), supply + arity)
  let uses := useCounts fd
  let (cs, _) ← chunksRaw f R uses merged fd.blocks.zipIdx supply
  unless (cs.headD []).all (fun b => b.term.noLoc0) do
    throw (.internal f "chunk 0 targets local label 0")
  let (starts, _) := chunkStarts (if merged then 0 else 1) cs
  let body ← resolveChunks f starts cs.zipIdx
  let entry : List Lir.Block :=
    if merged then [] else [{ term := .jump { target := starts.getD 0 1, args := params.map .v } }]
  pure (params, entry ++ body)

/-- A library function's stops: every `natOverflow` failure becomes `.heap` (`NatSlow`). Inside the
library such a stop fires only when an internal size or index would leave the tagged range, and a
number of that many limbs cannot be allocated, so it is reported as heap exhaustion. -/
def libraryStops (bs : List Lir.Block) : List Lir.Block :=
  bs.map fun b =>
    match b.term with
    | .fail .natOverflow => { b with term := .fail .heap }
    | _ => b

/-- Lower `fd`. A function of the library (`R.slow.library f`) is lowered with no slow entry, and
its `natOverflow` stops become `.heap`. -/
def function (R : CellTables) (f : FunId) (fd : Cfg.Fun) (conv : Lir.Conv) :
    Except Error Lir.Func := do
  let lib := R.slow.library f
  let R := if lib then { R with slow := { library := R.slow.library } } else R
  let (params, raw₀) ← functionRaw' R f fd
  let raw := if lib then libraryStops raw₀ else raw₀
  let seen := reachable raw
  unless reachClosed raw seen do throw (.internal f "a reached block has an unreached successor")
  pure (Lir.Func.splitCriticalEdges
    { name := s!"f{f}", params, results := 1, blocks := (pruneWith seen raw).toArray, conv })

/-- The functions `fs` of `P`, each internal: a root is exported through its `rootWrapper`. -/
def functions (R : CellTables) (P : Cfg.Program) : List Nat → Except Error (List Lir.Func)
  | [] => pure []
  | f :: fs => do
    let some fd := P.fun? f | throw (.missingFun f)
    pure ((← function R f fd .internal) :: (← functions R P fs))

/-! ## Root wrappers -/

/-- The export `symbol` of the root `root` of `arity` parameters. Each argument comes as an
untagged word (`Xv.Stacking.ArgRep.word`) and is passed on as the tagged natural the model places
for it (`Rt.Proof.placeNatArg`): `2w + 1` below `2^63`, a fresh counted one-limb leaf cell from
`alloc` from `2^63` on, owned by the root. Argument `i` is register `i`; block `3i` tests it,
`3i + 1` builds its cell, `3i + 2` tags it, and block `3(i + 1)` receives the tagged word as its
parameter `3 * arity + i`. Block `3 * arity` calls the root and returns its result. -/
def rootWrapper (alloc root : FunId) (arity : Nat) (symbol : String) : Lir.Func :=
  let tagged (i : Nat) : VReg := 3 * arity + i
  let canon (i : Nat) : List Lir.Block :=
    [{ term := .br .ugt .w64 (.v i) (.imm 0x7fffffffffffffff)
                 ⟨3 * i + 1, []⟩ ⟨3 * i + 2, []⟩ },
     { body := (leafCountedStmts alloc (arity + i) [.v i]).toArray
       term := .jump ⟨3 * i + 3, [.v (arity + i)]⟩, cold := true },
     { body := #[.assign (2 * arity + i) (retag (.v i))]
       term := .jump ⟨3 * i + 3, [.v (2 * arity + i)]⟩ }]
  let r : VReg := 4 * arity
  let last : Lir.Block :=
    { params := if arity = 0 then [] else [tagged (arity - 1)]
      body := #[.call [r] root ((List.range arity).map (.v ∘ tagged))]
      term := .ret [.v r] }
  let blocks := (List.range arity).flatMap canon
  let blocks := blocks.mapIdx fun j b =>
    if j % 3 == 0 && j ≠ 0 then { b with params := [tagged (j / 3 - 1)] } else b
  { name := symbol, params := List.range arity, results := 1
    blocks := (blocks ++ [last]).toArray, conv := .sysvExport symbol }

end IxCC.Rt.NatCells
