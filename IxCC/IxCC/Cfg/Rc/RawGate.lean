import IxCC.Cfg.Rc.ArrayNative

/-! # Runtime procedures each machine-level annotation admits on the raw program

`Cfg.Rc.ArrayNative.rawProgram l funcs main ll` is the program the certified plain-RC lowering
builds before `ArrayInline` inlines its fast paths: the source functions (`< l.sourceCount`),
then the runtime procedures at fixed ids. In that program a source function's own blocks perform
no count operation and no allocation: `ArrayNative.consume` turns every count marker the lowering
keeps into a call of `l.incWrapper`/`l.decWrapper` (or `freeLeafId l` for a static drop), every
non-fieldless constructor allocation into a call of `l.allocWrapper i`, every reset/reuse marker
into a call of a reset/reuse wrapper, and every array primitive into a call of its wrapper. Under
the counted-cells `Nat` lowering (`natCells := true`), leaf-cell allocations likewise call the
packed 64-bit array allocator and slow edges call `l.incWrapper`, the `NatEntry` library entry,
and `ArrayUniq.ensureUniqId l (.packed .w64)`. Counting, allocation, uniqueness tests and
reset/reuse are therefore visible only as the runtime procedures a source function's call graph
reaches.

Each annotation admits an explicit list of runtime procedures, each paired with the procedure
that sits at its id (`allowProcs`; `Recheck.RawGate.allowProcs_rawProgram` proves the pairing
against `rawProgram`). The gate (`Recheck.DefAsserts.checkRaw`) refuses any reachable runtime
procedure outside the list. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.RawGate

open IxCC.Cfg.Rc.Native
open IxCC.Rt.Rc.Array

/-- The machine-level annotations whose guarantee is a statement about the runtime procedures
an annotated function's raw call graph reaches. -/
inductive Annot | noRc | noAlloc | inPlace | unboxed
  deriving DecidableEq, Repr

/-- The annotation as written in source. -/
def Annot.name : Annot → String
  | .noRc => "@[no_rc]"
  | .noAlloc => "@[no_alloc]"
  | .inPlace => "@[in_place]"
  | .unboxed => "@[unboxed]"

/-- Packed element widths in `ArrayNative`'s layout order. -/
def packedWidths : List X86.Width := [.w8, .w32, .w64, .w16]

/-- The kind-specific wrapper table of packed width `pw`. -/
abbrev packedWrappers (l : Layout) (pw : X86.Width) : ArrWrapperFns :=
  (ArrayNative.staticFns l).forKind (.packed pw)

/-- Procedures that read and write no reference count, allocate nothing and free nothing:
`Nat` power and gcd, the size-class arithmetic, word copies, array size and element reads, the
empty array (an immediate), and the in-place store into a statically unique packed array. -/
def pureProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  let A := ArrayNative.arrBase l
  [ (l.init + 1, Rt.Procs.natPow),
    (l.init + 2, Rt.Procs.natGcd),
    (A + 0, arrClassFor),
    (A + 1, arrClassWords),
    (A + 3, Ops.copy .boxed),
    (A + 5, Ops.size),
    (A + 6, Ops.get .boxed),
    (ArrayNative.arrOpWrapperId l 0, wrapEmpty),
    (ArrayNative.arrOpWrapperId l 2, wrapSize (ArrayNative.wrapperFns l)),
    (ArrayNative.arrOpWrapperId l 3, wrapGet (ArrayNative.wrapperFns l)) ] ++
  packedWidths.flatMap fun pw =>
    [ (ArrayNative.arrPackedOpsBase l pw + 1, Ops.copy (.packed pw)),
      (ArrayNative.arrPackedOpsBase l pw + 2, Ops.get (.packed pw)),
      (ArrayNative.arrPackedWrapperId l pw 1, wrapGetRawK (packedWrappers l pw) (.packed pw)),
      (ArrayUniq.setUniqId l (.packed pw), ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)) ]

/-- Procedures that allocate a fresh cell (writing its header) and perform no count operation on
any existing cell: the constructor allocation wrappers and allocators, the array and list-cell
allocators, the `Nat` limb wrappers (`wrapToLimbs`/`wrapOfLimbs`), and the packed `replicate` and
`extract`. -/
def allocProcs (l : Layout) (ll : ListLayout) : List (Lir.FunId × Lir.Func) :=
  let A := ArrayNative.arrBase l
  (l.ctors.zipIdx.flatMap fun (c, i) =>
    [ (l.allocWrapper i, allocationWrapper (l.allocProc i) c.arity),
      (l.allocProc i, Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag)) ]) ++
  [ (A + 2, Ops.alloc (ArrayNative.opsFns l) .boxed),
    (A + 13, Ops.allocCell ListLayout.consCls ll.consHeader),
    (ArrayNative.toLimbsId l, wrapToLimbs (packedWrappers l .w64)),
    (ArrayNative.ofLimbsId l, wrapOfLimbs (packedWrappers l .w64)) ] ++
  packedWidths.flatMap fun pw =>
    [ (ArrayNative.arrPackedOpsBase l pw + 0,
        Ops.alloc (ArrayNative.packedOpsFns l pw) (.packed pw)),
      (ArrayNative.arrPackedOpsBase l pw + 6,
        Ops.extract (ArrayNative.packedOpsFns l pw) (.packed pw)),
      (ArrayNative.arrPackedWrapperId l pw 0, wrapReplicateRawK (packedWrappers l pw) (.packed pw)),
      (ArrayNative.arrPackedWrapperId l pw 6, wrapExtractRawK (packedWrappers l pw) (.packed pw)) ]

/-- The static drop of a statically unique packed array: it returns the cell to its free list
and reads no count. -/
def freeProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  [(ArrayNative.freeLeafId l, Rt.Rc.Gen.freeLeaf)]

/-- Procedures that increment or decrement the reference count of one cell. -/
def cellCountProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  [ (l.incWrapper, incrementWrapper l.incProc),
    (l.decWrapper, decrementWrapper l.decProc),
    (l.incProc, Rt.Rc.Procs.inc),
    (l.decProc, Rt.Rc.Gen.decArr) ]

/-- Procedures that increment or decrement reference counts: the cell count procedures and the
increment of a boxed array's elements. -/
def countProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  cellCountProcs l ++ [(ArrayNative.arrBase l + 4, Ops.incs (ArrayNative.opsFns l))]

/-- The static reset and reuse wrappers (`uniq = true`): they act on a cell the ownership
certificate proves unique and perform no uniqueness test. -/
def staticReuseProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  l.ctors.zipIdx.flatMap fun (c, i) =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    [ (ArrayNative.arrResetUWrapper l i, mkResetUWrapper l.decProc lay (lay.cls?.getD 0)),
      (ArrayNative.arrReuseUWrapper l i, mkReuseUWrapper lay (lay.cls?.getD 0)) ]

/-- The releases the semantic `@[no_rc]` route admits in addition to `allowProcs l ll .noRc`:
the release procedures and the static reset/reuse wrappers. The Own-level check
(`Own.Plain.checkSemanticNoRc`) proves that every release they perform frees a unique cell. -/
def staticReleaseProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  [ (l.decWrapper, decrementWrapper l.decProc), (l.decProc, Rt.Rc.Gen.decArr) ] ++
  staticReuseProcs l

/-- The block of packed-kind array procedures (`arrPackedProcs`: the 40 packed `Ops` and the 40
packed wrappers, `arrBase l + 27 ..< arrBase l + 107`). -/
def packedBlock (l : Layout) (ll : ListLayout) : List (Lir.FunId × Lir.Func) :=
  (arrPackedProcs (ArrayNative.staticFns l) ll).zipIdx.map fun (fn, j) =>
    (ArrayNative.arrBase l + 27 + j, fn)

/-- The packed in-place stores and copy-on-write wrappers. -/
def packedUniqProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  packedWidths.flatMap fun pw =>
    [ (ArrayUniq.setUniqId l (.packed pw), ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)),
      (ArrayUniq.ensureUniqId l (.packed pw),
        ArrayUniq.wrapEnsureUniqFunc (ArrayNative.staticFns l) (.packed pw)) ]

/-- The count-free pushes (`Ops.pushUniq` and its wrapper, per packed width). -/
def pushUniqProcs (l : Layout) : List (Lir.FunId × Lir.Func) :=
  packedWidths.flatMap fun pw =>
    [ (ArrayNative.opsPushUniqId l pw, Ops.pushUniq (ArrayNative.packedOpsFns l pw) (.packed pw)),
      (ArrayNative.pushUniqWrapId l pw,
        wrapPushUniqRawK (packedWrappers l pw) (.packed pw) (ArrayNative.opsPushUniqId l pw)) ]

/-- The runtime procedures annotation `a` admits, each with the procedure at its id.
* `@[no_alloc]`: the pure procedures only.
* `@[no_rc]`: the pure procedures, the allocation-only procedures (with the count-free pushes)
  and the static drop.
* `@[in_place]`: the pure procedures, the count procedures, the static reset/reuse wrappers, the
  in-place stores (`setUniq`) of every kind and the static drop: no allocation, no uniqueness test,
  no dynamic reset/reuse, no copy-on-write.
* `@[unboxed]`: the size-class and `Nat` procedures, the array size read and its wrapper (they
  read the length word from the cell header, or answer the empty-array immediate, and allocate,
  box and count nothing; every kind shares them, and a boxed array operand is refused by
  `UnboxedCheck.funUnboxedFir` from the array layout), every packed-kind procedure, the count
  procedures on cells and the static drop: no constructor cell, no boxed array. -/
def allowProcs (l : Layout) (ll : ListLayout) : Annot → List (Lir.FunId × Lir.Func)
  | .noAlloc => pureProcs l
  | .noRc => pureProcs l ++ allocProcs l ll ++ pushUniqProcs l ++ freeProcs l
  | .inPlace =>
    pureProcs l ++ countProcs l ++ staticReuseProcs l ++
      [(ArrayUniq.setUniqId l .boxed, ArrayUniq.wrapSetUniqFunc l.decProc .boxed)] ++ freeProcs l
  | .unboxed =>
    [ (l.init + 1, Rt.Procs.natPow), (l.init + 2, Rt.Procs.natGcd),
      (ArrayNative.arrBase l + 0, arrClassFor), (ArrayNative.arrBase l + 1, arrClassWords),
      (ArrayNative.arrBase l + 5, Ops.size),
      (ArrayNative.arrOpWrapperId l 2, wrapSize (ArrayNative.wrapperFns l)) ] ++
      packedBlock l ll ++ packedUniqProcs l ++ pushUniqProcs l ++ cellCountProcs l ++ freeProcs l

/-- The ids annotation `a` admits. -/
def allow (l : Layout) (ll : ListLayout) (a : Annot) : List Lir.FunId :=
  (allowProcs l ll a).map (·.1)

/-- The ids the semantic `@[no_rc]` route admits. -/
def allowStaticRelease (l : Layout) (ll : ListLayout) : List Lir.FunId :=
  allow l ll .noRc ++ (staticReleaseProcs l).map (·.1)

/-- The first function of `reach` that is neither a source function nor admitted. -/
def firstRefused (sourceCount : Nat) (allowed reach : List Lir.FunId) : Option Lir.FunId :=
  reach.find? fun g => !(decide (g < sourceCount) || allowed.contains g)

theorem firstRefused_eq_none {sourceCount : Nat} {allowed reach : List Lir.FunId}
    (h : firstRefused sourceCount allowed reach = none) :
    ∀ g ∈ reach, g < sourceCount ∨ g ∈ allowed := by
  intro g hg
  have hn := List.find?_eq_none.mp h g hg
  by_cases hlt : g < sourceCount
  · exact Or.inl hlt
  · right
    cases hc : allowed.contains g with
    | true => exact List.contains_iff_mem.1 hc
    | false =>
      have hd : decide (g < sourceCount) = false := decide_eq_false hlt
      exact absurd (by rw [hd, hc]; rfl) hn

/-- Diagnostic only (messages): what the runtime procedure at `g` is. -/
def procRole (l : Layout) (g : Lir.FunId) : String :=
  let k := l.ctors.length
  let A := ArrayNative.arrBase l
  let R := ArrayNative.arrReuseBase l
  if g < l.sourceCount then "a source function"
  else if g == l.incWrapper then "the count increment wrapper"
  else if g == l.decWrapper then "the count release wrapper"
  else if g < l.incProc then s!"the allocation wrapper of constructor {g - l.allocWrapper 0}"
  else if g == l.incProc then "the count increment procedure"
  else if g == l.decProc then "the count release procedure"
  else if g < l.init then s!"the allocator of constructor {g - l.allocProc 0}"
  else if g == l.init then "the context initialiser"
  else if g == l.init + 1 then "Nat power"
  else if g == l.init + 2 then "Nat gcd"
  else if g == A + 4 then "the array element count increment"
  else if g == A + 2 then "the boxed array allocator"
  else if g < A + 27 then s!"boxed array procedure {g - A}"
  else if g < A + 107 then s!"packed array procedure {g - A}"
  else if g < A + 112 then "an in-place array store (setUniq)"
  else if g < A + 117 then "an array copy-on-write uniqueness test (ensureUnique)"
  else if g == A + 117 then "the static drop"
  else if g == ArrayNative.toLimbsId l then "the Nat.toLimbs wrapper"
  else if g == ArrayNative.ofLimbsId l then "the Nat.ofLimbs wrapper"
  else if g < R then "a count-free array push"
  else if g == R then "the uniqueness test (isUnique)"
  else if g < R + 1 + k then s!"the dynamic reset wrapper of constructor {g - (R + 1)}"
  else if g < R + 1 + 2 * k then s!"the static reset wrapper of constructor {g - (R + 1 + k)}"
  else if g < R + 1 + 3 * k then s!"the dynamic reuse wrapper of constructor {g - (R + 1 + 2 * k)}"
  else if g < R + 1 + 4 * k then s!"the static reuse wrapper of constructor {g - (R + 1 + 3 * k)}"
  else "outside the runtime layout"

end IxCC.Cfg.Rc.RawGate
