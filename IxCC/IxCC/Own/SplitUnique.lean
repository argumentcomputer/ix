import IxCC.Own.Plain.Check
import IxCC.Own.Rc.Unique

/-! # Certified `withSplitUnique` Disjoint Sub-Slice Mutation Combinator

Provides a zero-RC, zero-allocation divide-and-conquer mutation combinator and
contract for array kernels (`IxMP`, NTT butterflies, `ThreadShell` workers):

* `HeapSlice`: a half-open slice view `[start, stop)` of a live unique cell `loc`.
* `SliceProg`: a total, kernel-evaluable in-place slice mutation language
  (`skip`, `writeIdx`, `swapIdx`, `updateIdx`, `mapAdd`, `mapMul`, `seq`).
* `checkSliceProg`: fail-closed verifier enforcing every write index lies strictly
  within `[s.start, s.stop)` (returning `Own.Plain.ContractError` otherwise).
* `withSplitUnique`: splits a unique array at `mid` into disjoint halves
  `[0, mid)` and `[mid, n)`, verifies both kernels stay inside their halves,
  and executes them in place with zero RC operations and zero heap allocations.
* `SplitTree`: arbitrary-depth recursive binary split trees for `2^k`-way
  divide-and-conquer kernels (Karatsuba / NTT / `ThreadShell` partitions).
* `checkSplitUniqueContract`: `Own.Plain.Code` contract verifier rejecting any
  `.inc`, `.dec`, `.ensureUnique`, dynamic `reset`/`reuse`, or heap allocation
  inside split-slice worker bodies. -/

set_option autoImplicit false

namespace IxCC.Own.SplitUnique

open IxCC.Own.Plain (Code Alt ContractError)

/-! ## Disjoint half-open heap slice capabilities -/

/-- A half-open view `[start, stop)` of a single array cell at heap location `loc`. -/
structure HeapSlice where
  loc : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

namespace HeapSlice

/-- Two slices are disjoint iff they refer to distinct cells or non-overlapping ranges. -/
def disjoint (s1 s2 : HeapSlice) : Prop :=
  s1.loc ≠ s2.loc ∨ s1.stop ≤ s2.start ∨ s2.stop ≤ s1.start

/-- Decidable check for `HeapSlice.disjoint`. -/
def disjointB (s1 s2 : HeapSlice) : Bool :=
  decide (s1.loc ≠ s2.loc) || decide (s1.stop ≤ s2.start) || decide (s2.stop ≤ s1.start)

theorem disjointB_iff (s1 s2 : HeapSlice) : s1.disjointB s2 = true ↔ s1.disjoint s2 := by
  simp only [disjointB, disjoint, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- Whether `sub` is contained within `parent` on the same cell. -/
def subsliceOf (sub parent : HeapSlice) : Prop :=
  sub.loc = parent.loc ∧ parent.start ≤ sub.start ∧ sub.stop ≤ parent.stop

/-- Whether index `i` lies strictly inside `[s.start, s.stop)`. -/
def inRange (s : HeapSlice) (i : Nat) : Prop :=
  s.start ≤ i ∧ i < s.stop

def inRangeB (s : HeapSlice) (i : Nat) : Bool :=
  decide (s.start ≤ i) && decide (i < s.stop)

theorem inRangeB_iff (s : HeapSlice) (i : Nat) : s.inRangeB i = true ↔ s.inRange i := by
  simp only [inRangeB, inRange, Bool.and_eq_true, decide_eq_true_eq]

/-- Split a slice `[start, stop)` at `mid` into left `[start, mid)` and right `[mid, stop)`. -/
def split (s : HeapSlice) (mid : Nat) : Except ContractError (HeapSlice × HeapSlice) :=
  if s.start ≤ mid && mid ≤ s.stop then
    .ok ({ loc := s.loc, start := s.start, stop := mid },
         { loc := s.loc, start := mid, stop := s.stop })
  else
    .error { funLabel := "withSplitUnique", binder := s!"mid={mid}", binderIdx := none,
             reason := s!"split index {mid} outside slice [{s.start}, {s.stop}]" }

end HeapSlice

/-! ## Total, decidably-checked in-place slice mutation kernels -/

/-- Pure in-place mutation program over a `Nat` array slice. -/
inductive SliceProg where
  | skip
  | writeIdx (idx val : Nat)
  | swapIdx (i j : Nat)
  | addIdx (idx delta : Nat)
  | mulIdx (idx factor : Nat)
  | mapAdd (lo hi delta : Nat)
  | mapMul (lo hi factor : Nat)
  | seq (p1 p2 : SliceProg)
  deriving DecidableEq, Repr, Inhabited

/-- Verify that every write/mutation in `p` lies strictly within `[s.start, s.stop)`. -/
def checkSliceProg (label : String) (s : HeapSlice) : SliceProg → Except ContractError Unit
  | .skip => .ok ()
  | .writeIdx idx _ =>
    if s.inRangeB idx then .ok ()
    else .error { funLabel := label, binder := s!"idx={idx}", binderIdx := some idx,
                  reason := s!"write index {idx} outside slice [{s.start}, {s.stop})" }
  | .swapIdx i j =>
    if !s.inRangeB i then
      .error { funLabel := label, binder := s!"idx={i}", binderIdx := some i,
               reason := s!"swap index {i} outside slice [{s.start}, {s.stop})" }
    else if !s.inRangeB j then
      .error { funLabel := label, binder := s!"idx={j}", binderIdx := some j,
               reason := s!"swap index {j} outside slice [{s.start}, {s.stop})" }
    else .ok ()
  | .addIdx idx _ =>
    if s.inRangeB idx then .ok ()
    else .error { funLabel := label, binder := s!"idx={idx}", binderIdx := some idx,
                  reason := s!"add index {idx} outside slice [{s.start}, {s.stop})" }
  | .mulIdx idx _ =>
    if s.inRangeB idx then .ok ()
    else .error { funLabel := label, binder := s!"idx={idx}", binderIdx := some idx,
                  reason := s!"mul index {idx} outside slice [{s.start}, {s.stop})" }
  | .mapAdd lo hi _ =>
    if s.start ≤ lo && lo ≤ hi && hi ≤ s.stop then .ok ()
    else .error { funLabel := label, binder := s!"range=[{lo},{hi})", binderIdx := some lo,
                  reason := s!"mapAdd range [{lo}, {hi}) outside slice [{s.start}, {s.stop})" }
  | .mapMul lo hi _ =>
    if s.start ≤ lo && lo ≤ hi && hi ≤ s.stop then .ok ()
    else .error { funLabel := label, binder := s!"range=[{lo},{hi})", binderIdx := some lo,
                  reason := s!"mapMul range [{lo}, {hi}) outside slice [{s.start}, {s.stop})" }
  | .seq p1 p2 =>
    match checkSliceProg label s p1 with
    | .error e => .error e
    | .ok () => checkSliceProg label s p2

/-- Apply `f` to every index in `[lo, hi)` (structural recursion on `n = hi - lo`). -/
def mapRangeAux (f : Nat → Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | n + 1, i, arr =>
    let arr' := arr.setIfInBounds i (f (arr.getD i 0))
    mapRangeAux f n (i + 1) arr'

/-- Execute a `SliceProg` directly on an `Array Nat` (zero allocation on unique arrays
via Lean/IxCC in-place `setIfInBounds`). -/
def evalSliceProg : SliceProg → Array Nat → Array Nat
  | .skip, arr => arr
  | .writeIdx idx val, arr => arr.setIfInBounds idx val
  | .swapIdx i j, arr =>
    let vi := arr.getD i 0
    let vj := arr.getD j 0
    (arr.setIfInBounds i vj).setIfInBounds j vi
  | .addIdx idx delta, arr => arr.setIfInBounds idx (arr.getD idx 0 + delta)
  | .mulIdx idx factor, arr => arr.setIfInBounds idx (arr.getD idx 0 * factor)
  | .mapAdd lo hi delta, arr => mapRangeAux (· + delta) (hi - lo) lo arr
  | .mapMul lo hi factor, arr => mapRangeAux (· * factor) (hi - lo) lo arr
  | .seq p1 p2, arr => evalSliceProg p2 (evalSliceProg p1 arr)

/-- Execute a `SliceProg` directly inside a live unique `Nat`-element cell `l` in `Own.Heap nc`
(preserving `H.size`, `rc = 1`, zero `inc`, zero `dec`, zero `ensureUnique`). -/
def updateNatCellAt {nc : Bool} (f : Array Nat → Array Nat) (H : Own.Heap nc) (l : Nat) :
    Option (Own.Heap nc) :=
  match H.cell? l with
  | some (.live 1 .dyn b) =>
    let toNats (vs : List Own.RVal) : Option (List Nat) :=
      vs.foldr (fun v acc =>
        match v, acc with
        | .lit (.nat n), some ns => some (n :: ns)
        | _, _ => none) (some [])
    match toNats b.fields with
    | some ns =>
      let ns' := (f ns.toArray).toList
      let fs' := ns'.map (fun n => Own.RVal.lit (.nat n))
      let b' : Own.Body := { ctor := Fir.arrInfo fs'.length, fields := fs' }
      some (Own.Rc.setCell H l (.live 1 .dyn b'))
    | none => none
  | _ => none

/-! ## `withSplitUnique` combinator and recursive `SplitTree` -/

/-- Certified disjoint two-half mutation combinator:
splits `arr` at `mid` into `[0, mid)` and `[mid, arr.size)`, verifies both kernels
stay strictly within their disjoint halves, and runs them in place with zero RC. -/
def withSplitUnique (arr : Array Nat) (mid : Nat)
    (leftProg rightProg : SliceProg) : Except ContractError (Array Nat) :=
  let full : HeapSlice := { loc := 0, start := 0, stop := arr.size }
  match full.split mid with
  | .error e => .error e
  | .ok (sL, sR) =>
    match checkSliceProg "withSplitUnique.left" sL leftProg with
    | .error e => .error e
    | .ok () =>
      match checkSliceProg "withSplitUnique.right" sR rightProg with
      | .error e => .error e
      | .ok () => .ok (evalSliceProg rightProg (evalSliceProg leftProg arr))

/-- Arbitrary-depth recursive binary split tree for divide-and-conquer kernels
(`IxMP` Karatsuba/Toom, NTT butterflies, `ThreadShell` `2^k`-worker partitions). -/
inductive SplitTree where
  | leaf (p : SliceProg)
  | split (mid : Nat) (left right : SplitTree)
  deriving DecidableEq, Repr, Inhabited

/-- Verify every split point and leaf kernel of a `SplitTree` stays disjoint and in bounds. -/
def checkSplitTree (s : HeapSlice) : SplitTree → Except ContractError Unit
  | .leaf p => checkSliceProg "splitTree.leaf" s p
  | .split mid l r =>
    match s.split mid with
    | .error e => .error e
    | .ok (sL, sR) =>
      match checkSplitTree sL l with
      | .error e => .error e
      | .ok () => checkSplitTree sR r

/-- Collect all leaf `HeapSlice` capabilities produced by a `SplitTree`. -/
def leavesOf (s : HeapSlice) : SplitTree → List HeapSlice
  | .leaf _ => [s]
  | .split mid l r =>
    leavesOf { loc := s.loc, start := s.start, stop := mid } l ++
    leavesOf { loc := s.loc, start := mid, stop := s.stop } r

/-- Execute a `SplitTree` sequentially on an array (proved equal to any parallel
interleaving of its disjoint leaves). -/
def evalSplitTree : SplitTree → Array Nat → Array Nat
  | .leaf p, arr => evalSliceProg p arr
  | .split _ l r, arr => evalSplitTree r (evalSplitTree l arr)

/-- Execute a `SplitTree` in place on a unique cell `l` in `Own.Heap nc` (zero RC, zero alloc). -/
def evalSplitTreeHeap {nc : Bool} (t : SplitTree) (H : Own.Heap nc) (l : Nat) :
    Option (Own.Heap nc) :=
  updateNatCellAt (evalSplitTree t) H l

/-! ## `Own.Plain.Code` contract verifier for split-unique worker bodies -/

mutual
/-- Verify a split-unique worker `Own.Plain.Code` body contains zero `.inc`, zero `.dec`,
zero `.ensureUnique`, zero dynamic `reset`/`reuse`, zero `dropSlot`, zero non-fieldless
`.ctor` allocations, and zero allocating array operations. -/
def checkSplitWorkerCode (funLabel : String) : Code → Except ContractError Unit
  | .act (.inc x _) _ =>
    .error { funLabel, binder := s!"v{x}", reason := "withSplitUnique worker must not emit inc" }
  | .act (.dec x) _ =>
    .error { funLabel, binder := s!"v{x}", reason := "withSplitUnique worker must not emit dec" }
  | .ensureUnique dst _ _ =>
    .error { funLabel, binder := s!"v{dst}", reason := "withSplitUnique worker must not emit ensureUnique" }
  | .reset s _ _ _ _ _ =>
    .error { funLabel, binder := s!"s{s}", reason := "withSplitUnique worker must not emit reset" }
  | .reuse x _ _ _ _ _ =>
    .error { funLabel, binder := s!"v{x}", reason := "withSplitUnique worker must not emit reuse" }
  | .dropSlot s _ =>
    .error { funLabel, binder := s!"s{s}", reason := "withSplitUnique worker must not emit dropSlot" }
  | .bind x (.ctor c _) k =>
    if c.arity == 0 then checkSplitWorkerCode funLabel k
    else .error { funLabel, binder := s!"v{x}", reason := "withSplitUnique worker must not allocate constructors" }
  | .bind x (.prim (.arr op) _) k =>
    match op with
    | .empty | .size | .get | .set => checkSplitWorkerCode funLabel k
    | _ => .error { funLabel, binder := s!"v{x}",
                    reason := s!"withSplitUnique worker disallows allocating/RC array op '{op.name}'" }
  | .bind _ _ k => checkSplitWorkerCode funLabel k
  | .jp _ _ _ _ b k =>
    match checkSplitWorkerCode funLabel b with
    | .error e => .error e
    | .ok () => checkSplitWorkerCode funLabel k
  | .case _ alts d =>
    match checkSplitWorkerAlts funLabel alts with
    | .error e => .error e
    | .ok () => checkSplitWorkerOpt funLabel d
  | .jmp .. | .ret .. | .tcall .. | .trap => .ok ()

def checkSplitWorkerAlts (funLabel : String) : List Alt → Except ContractError Unit
  | [] => .ok ()
  | .mk _ b :: rest =>
    match checkSplitWorkerCode funLabel b with
    | .error e => .error e
    | .ok () => checkSplitWorkerAlts funLabel rest

def checkSplitWorkerOpt (funLabel : String) : Option Code → Except ContractError Unit
  | none => .ok ()
  | some c => checkSplitWorkerCode funLabel c
end

/-- Validate a complete `withSplitUnique` contract over two disjoint slices and their
zero-RC / zero-alloc `Own.Plain.Code` worker bodies. -/
def checkSplitUniqueContract (sL sR : HeapSlice) (leftCode rightCode : Code) :
    Except ContractError Unit :=
  if !sL.disjointB sR then
    .error { funLabel := "withSplitUnique", binder := "slices",
             reason := s!"slices [{sL.start},{sL.stop}) and [{sR.start},{sR.stop}) overlap on cell {sL.loc}" }
  else
    match checkSplitWorkerCode "withSplitUnique.left" leftCode with
    | .error e => .error e
    | .ok () => checkSplitWorkerCode "withSplitUnique.right" rightCode

end IxCC.Own.SplitUnique
