import IxCC.Src.Relevance.Check
import IxCC.Lam.Syntax
import IxCC.Src.Semantics

/-! # Erasure input

What erasure reads from a checked Src program:
the program's and the check's persistent `Nat`-keyed maps and lists (D17),
taken as they are (building the input costs nothing), so erasure indexes no
array on its path. Every query decides relevance at a universe profile (D18):
recursor kinds at the recursor's profile, parameter classes at the
callee's. Constructor layouts are the exception: a field whose class
depends on the profile is kept at every profile (`layoutClass`), so each
constructor has one layout and projections, which carry no universe
arguments, need none.

`unbox?` is reimplemented here on lists; `tests-lam` checks it equal to
`Relevance.Checked.unbox?` on every inductive whose field classes do not
depend on the profile, at every profile. -/

namespace IxCC.Lam.Erase

open IxCC.Src IxCC.Src.Relevance

structure Input where
  /-- The program's constants, by `CId`. -/
  decls : NatMap ConstEntry := .leaf
  resolve : NatMap Resolve := .leaf
  recKind : NatMap RecKind := .leaf
  lazy : NatMap Nat := .leaf
  opaqueByValue : NatSet := .leaf
  consts : NatMap ConstRel := .leaf
  ctors : NatMap CtorRel := .leaf
  known : Src.Known := {}
  roots : List CId := []
  /-- Inductives whose single-field unboxing is suppressed (DR3 `Array` and
  `ByteArray` when lowered to native contiguous cells). Empty by default. -/
  noUnbox : List CId := []
  deriving Inhabited

/-- The input of a program and its checked annotation: their maps as they
are. -/
def Input.ofProgram (p : Src.Program) (c : Checked) : Input :=
  { decls := p.consts, resolve := p.table.resolve, recKind := p.table.recKind
    lazy := p.table.lazy, opaqueByValue := p.table.opaqueByValue
    consts := c.consts, ctors := c.ctors, known := p.known, roots := p.roots.map (·.2) }

namespace Input

variable (I : Input)

def decl? (c : CId) : Option Decl := (I.decls.get? c).map (·.decl)

def lvls (c : CId) : Nat := ((I.decl? c).map Decl.lvls).getD 0

/-- A callee's profile, normalised to its level count. -/
def profileOf (c : CId) (prof : Profile) (us : List Ixon.Univ) : Profile :=
  (prof.inst us).normalize (I.lvls c)

def params (c : CId) : List Rel := ((I.consts.get? c).map (·.params)).getD []

/-- Parameter `i` of `c` is irrelevant at the callee's profile `q`
(a missing class reads as relevant). -/
def paramIrr (c : CId) (q : Profile) (i : Nat) : Bool := ((I.params c).getD i .rel).irrP q

/-- A field class for a constructor's **layout**: a class that depends on the
profile (a proof only where some universe parameters are zero) is kept, so
a constructor has one layout at every profile. Where such a field is a proof,
the construction site passes an irrelevant argument (S2) and Lam stores □
in its slot, as box-passing does for arguments. `CtorKey.src c` therefore
has one kept-field arity, and a projection needs no profile (`proj S i e`
carries none). -/
def layoutClass : FieldClass → FieldClass
  | .proof (.allZero (_ :: _)) => .keep
  | c => c

/-- Field classes of constructor `k`, for its layout. -/
def fields? (k : CId) : Option (List FieldClass) :=
  (I.ctors.get? k).map (·.fields.map layoutClass)

/-- Field `i` of constructor `k` is kept at profile `q` (unannotated: kept). -/
def kept (k : CId) (q : Profile) (i : Nat) : Bool :=
  match I.fields? k with
  | some fs => (fs[i]?.map fun cls => !cls.dropP q).getD false
  | none => true

/-- How many of the first `i` fields are kept. -/
def rank (k : CId) (q : Profile) (i : Nat) : Nat :=
  ((List.range i).filter (I.kept k q)).length

def keptCount (k : CId) (q : Profile) (nf : Nat) : Nat := I.rank k q nf

def kindAt (r : CId) (q : Profile) : Option RecKind := (I.recKind.get? r).map (·.atProfile q)

def rulesOf (r : CId) : List Rule :=
  match I.decl? r with
  | some (.recr _ _ _ _ _ _ _ _ rules _) => rules
  | _ => []

def ctorsOf (t : CId) : List CId :=
  match I.decl? t with
  | some (.induct _ _ _ _ _ ctors) => ctors
  | _ => []

def isOpaqueByValue (c : CId) : Bool := I.opaqueByValue.contains c

/-- Every field of `k` is dropped at every profile. -/
def fieldless (k : CId) : Bool :=
  match I.fields? k with
  | some fs => fs.all (·.alwaysDropped)
  | none => false

/-- `Decidable.isFalse`/`isTrue` retagged as `Bool.false`/`true` (D19) when all four constructors
are pinned and the `Decidable` one keeps no field (its proof), so both keys have the same layout. -/
def alias (c : CId) : CId :=
  match I.known.decIsFalse, I.known.decIsTrue, I.known.boolFalse, I.known.boolTrue with
  | some df, some dt, some bf, some bt =>
    if c == df && I.fieldless df then bf else if c == dt && I.fieldless dt then bt else c
  | _, _, _, _ => c

def ctorKey (c : CId) : Key.CtorKey := .src (I.alias c)

/-- The term SrcEval evaluates for δ on `c` (E8): the `csimp`
target, the `eqn` body, or the value of a safe definition or an
allowlisted opaque; `none` for special heads and constants without one. -/
def deltaBody (c : CId) : Option Src.Term :=
  match I.resolve.get? c with
  | some (.csimp g vs _) => some (.const g vs)
  | some (.eqn _ body) => some body
  | some _ => none
  | none =>
    match I.decl? c with
    | some (.defn .defn .safe _ _ v) => some v
    | some (.defn .opaq .safe _ _ v) => if I.isOpaqueByValue c then some v else none
    | _ => none

/-- Whether the program's unfolding table contains any `.array` primitive entry. -/
def hasArray : Bool :=
  I.resolve.toList.any fun (_, r) =>
    match r with
    | .array .. => true
    | _ => false

private def isArrResolve : Resolve → Bool
  | .array .. => true
  | _ => false

private def hasArrayMap : NatMap Resolve → Bool
  | .leaf => false
  | .node v z o => v.any isArrResolve || hasArrayMap z || hasArrayMap o

private theorem hasArrayMap_of_get? :
    ∀ (m : NatMap Resolve) (k : Nat) (r : Resolve),
      m.get? k = some r → isArrResolve r = true → hasArrayMap m = true
  | .leaf, _, _, h, _ => by simp [NatMap.get?] at h
  | .node v z o, k, r, h, hr => by
    simp only [NatMap.get?_node_eq] at h
    by_cases hk0 : k = 0
    · subst hk0
      simp only [BEq.rfl, ↓reduceIte] at h
      subst h
      simp [hasArrayMap, hr]
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases he : k % 2 = 0
      · have heb : (k % 2 == 0) = true := decide_eq_true he
        simp only [heb, ↓reduceIte] at h
        have hz := hasArrayMap_of_get? z (k / 2) r h hr
        simp [hasArrayMap, hz]
      · have heb : (k % 2 == 0) = false := decide_eq_false he
        simp only [heb, Bool.false_eq_true, ↓reduceIte] at h
        have ho := hasArrayMap_of_get? o (k / 2) r h hr
        simp [hasArrayMap, ho]

private theorem entriesAux_any_isArr :
    ∀ (m : NatMap Resolve) (k w : Nat) (acc : List (Nat × Resolve)),
      (m.entriesAux k w acc).any (fun x => isArrResolve x.2) =
        (hasArrayMap m || acc.any (fun x => isArrResolve x.2))
  | .leaf, _, _, _ => by simp [NatMap.entriesAux, hasArrayMap]
  | .node v z o, k, w, acc => by
    simp only [NatMap.entriesAux, hasArrayMap]
    cases v with
    | none =>
      simp only [Option.any_none, Bool.false_or]
      rw [entriesAux_any_isArr z, entriesAux_any_isArr o, Bool.or_assoc]
    | some r =>
      simp only [List.any_cons, Option.any_some]
      rw [entriesAux_any_isArr z, entriesAux_any_isArr o, Bool.or_assoc, Bool.or_assoc]

/-- Fast zero-allocation `hasArray` checking `known.arrayMk` in `O(log N)` first, then walking
the `resolve` trie directly without materializing `resolve.toList`. -/
def hasArrayFast (I : Input) : Bool :=
  (match I.known.arrayMk.bind I.resolve.get? with
   | some r => isArrResolve r
   | none => false) || hasArrayMap I.resolve

@[csimp] theorem hasArray_eq_fast : @hasArray = @hasArrayFast := by
  funext I
  have h1 : I.hasArray = hasArrayMap I.resolve := by
    have hpred : (fun (x : Nat × Resolve) => match x.2 with | .array .. => true | _ => false) =
        (fun x => isArrResolve x.2) := by
      funext ⟨_, r⟩; cases r <;> rfl
    show I.resolve.toList.any (fun x => match x.2 with | .array .. => true | _ => false) =
      hasArrayMap I.resolve
    rw [hpred, NatMap.toList, entriesAux_any_isArr]
    simp
  rw [h1]
  unfold hasArrayFast
  cases hm : I.known.arrayMk with
  | none => simp
  | some c =>
    cases hg : I.resolve.get? c with
    | none => simp [hg]
    | some r =>
      simp only [Option.bind_some, hg]
      cases hr : isArrResolve r with
      | false => simp
      | true =>
        simp [hasArrayMap_of_get? I.resolve c r hg hr]

/-- Whether inductive `t` is the pinned `Array` inductive when native array lowering is active. -/
def isArrayInd (t : CId) : Bool :=
  I.hasArray && I.known.arrayMk.any fun c => I.ctorsOf t == [c]

/-- Fast `isArrayInd`: checks the `O(1)` `arrayMk` match before `hasArray`. -/
def isArrayIndFast (I : Input) (t : CId) : Bool :=
  I.known.arrayMk.any (fun c => I.ctorsOf t == [c]) && I.hasArray

@[csimp] theorem isArrayInd_eq_fast : @isArrayInd = @isArrayIndFast := by
  funext I t
  exact Bool.and_comm _ _

/-- The special head a constant is, as SrcEval's δ dispatches (E8): a
primitive, word, array or `case` entry, else a constructor, recursor or quotient
declaration. -/
def headOf (c : CId) : Option Head :=
  match I.resolve.get? c with
  | some (.prim op) => some (.prim op)
  | some (.word w op _) => some (.word w op)
  | some (.array op _) => some (.array op)
  | some (.case _) => some (.cases c)
  | some _ => none
  | none =>
    match I.decl? c with
    | some (.ctor ..) => some (.ctor c)
    | some (.recr ..) => some (.recr c)
    | some (.quot .ctor ..) => some (.quotMk c)
    | some (.quot .lift ..) => some (.quotLift c)
    | _ => none

/-- The universe arguments of a recursor's major inductive. -/
def majorUnivs (r : CId) : Option (List Ixon.Univ) :=
  match I.decl? r with
  | some (.recr _ _ _ np nmot nmin ni _ _ ty) => ty.domainUnivs? (np + nmot + nmin + ni)
  | _ => none

/-- The profile of a recursor's constructors from the recursor's profile. -/
def ctorProfile (r : CId) (q : Profile) : Profile :=
  match I.majorUnivs r with
  | some us => q.inst us
  | none => q

/-- The Lam keys of the pinned constructors. `listNil`/`listCons` are populated when native array
lowering is active (`I.hasArray`), where `Erase.run` registers their constructor table rows. -/
def lamKnown : Lam.Known :=
  { natZero := I.known.natZero.map (Key.CtorKey.src ∘ I.alias)
    natSucc := I.known.natSucc.map (Key.CtorKey.src ∘ I.alias)
    boolFalse := I.known.boolFalse.map .src
    boolTrue := I.known.boolTrue.map .src
    listNil := if I.hasArray then I.known.listNil.map .src else none
    listCons := if I.hasArray then I.known.listCons.map .src else none }

end Input

/-! ## Types, structurally -/

/-- The result of a Π-telescope. -/
def piResult : Src.Term → Src.Term
  | .pi _ _ b => piResult b
  | t => t

/-- The domain of the `i`-th binder of a Π-telescope. -/
def piDomain? : Nat → Src.Term → Option Src.Term
  | 0, .pi _ d _ => some d
  | i + 1, .pi _ _ b => piDomain? i b
  | _, _ => none

/-- The result mode of the innermost Π (`shared` if none). -/
def lastRes : Src.Term → Ixon.V3.ResultMode
  | .pi b _ body =>
    match body with
    | .pi .. => lastRes body
    | _ => b.mode.result
  | _ => .shared

namespace Input

variable (I : Input)

/-- A constant's result mode. -/
def resultContract (c : CId) : Ixon.V3.ResultMode :=
  ((I.decl? c).map (lastRes ·.type)).getD .shared

/-- S3 `unbox?` at a profile, on lists: the one constructor of `t` keeps
exactly one field at `prof`, `t`'s result is not literally `sort 0`, and
the kept field's type does not mention `t`. -/
def unbox? (t : CId) (prof : Profile) : Option Nat := do
  if I.noUnbox.contains t || I.isArrayInd t then none
  let .induct _ _ np _ ty _ ← I.decl? t | none
  let [k] := I.ctorsOf t | none
  let fields ← I.fields? k
  let keptIdx := (fields.zipIdx.filter fun (c, _) => !c.dropP prof).map (·.2)
  let [j] := keptIdx | none
  if piResult ty matches .sort .zero then none
  let .ctor _ _ _ _ _ _ cty ← I.decl? k | none
  let fieldTy ← piDomain? (np + j) cty
  if fieldTy.mentions t then none
  return j

/-- Constructor `c` has `nf` fields and its inductive unboxes at field 0 (stage W1). -/
def unboxesAt0B (c : CId) (nf : Nat) : Bool :=
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) => nf' == nf && I.unbox? ind [] == some 0
  | _ => false

/-- **What erasure checks before it emits a word primitive at width `w`** (stage W1): the
pinned `UIntN.ofBitVec` of `w`, `BitVec.ofFin` and `Fin.mk` exist, have 1, 1 and 2 fields, and
their inductives unbox at field 0, so a tower of `w` erases to its number. Erasure checks it at an
operation's width and at its result width. -/
def wordUnboxAtB (w : Src.Width) : Bool :=
  (I.known.wordCtors.lookup w).any (I.unboxesAt0B · 1) &&
  I.known.bitVecOfFin.any (I.unboxesAt0B · 1) && I.known.finMk.any (I.unboxesAt0B · 2)

/-- **What erasure checks before emitting native array operations**: `Array.mk`, `List.nil`,
`List.cons`, `Bool.false`, and `Bool.true` are all pinned with their canonical constructor
signatures, kept fields, non-unboxed inductives, and disjoint non-aliased keys. -/
def arrayPinsOkB : Bool :=
  match I.known.arrayMk, I.known.listNil, I.known.listCons, I.known.boolFalse, I.known.boolTrue with
  | some cMk, some cNil, some cCons, some bf, some bt =>
    match I.decl? cMk, I.decl? cNil, I.decl? cCons, I.decl? bf, I.decl? bt with
    | some (.ctor _ _ indArr 0 1 1 _),
      some (.ctor _ _ indList 0 1 0 _),
      some (.ctor _ _ indList' 1 1 2 _),
      some (.ctor _ _ _ 0 0 0 _),
      some (.ctor _ _ _ 1 0 0 _) =>
      indList == indList' &&
      I.ctorsOf indArr == [cMk] &&
      I.unbox? indArr [] == none &&
      I.unbox? indList [] == none &&
      I.kept cMk [] 0 &&
      I.kept cCons [] 0 && I.kept cCons [] 1 &&
      I.alias cMk == cMk && I.alias cNil == cNil && I.alias cCons == cCons &&
      cMk != cNil && cMk != cCons && cNil != cCons &&
      I.known.natZero != some cMk && I.known.natSucc != some cMk &&
      I.known.natZero != some cNil && I.known.natSucc != some cNil &&
      I.known.natZero != some cCons && I.known.natSucc != some cCons &&
      I.known.boolFalse != some cMk && I.known.boolTrue != some cMk &&
      I.known.boolFalse != some cNil && I.known.boolTrue != some cNil &&
      I.known.boolFalse != some cCons && I.known.boolTrue != some cCons &&
      I.known.natZero != some bf && I.known.natSucc != some bf &&
      I.known.natZero != some bt && I.known.natSucc != some bt &&
      bf != bt &&
      (match I.resolve.get? cMk with | some (.array .mk _) => true | _ => false)
    | _, _, _, _, _ => false
  | _, _, _, _, _ => false

/-- **What erasure checks before it erases a string literal read as its constructor form (E9)**:
native arrays are active with their pinned layout, a `UInt8` tower erases to its number, and
`String.ofByteArray` (2 fields) and `ByteArray.mk` (1 field) unbox at field 0. The literal then
erases to the native array of its UTF-8 bytes. -/
def strArrB : Bool :=
  I.hasArray && I.arrayPinsOkB && I.wordUnboxAtB .w8 &&
  I.known.stringOfByteArray.any (I.unboxesAt0B · 2) && I.known.byteArrayMk.any (I.unboxesAt0B · 1)

/-- The source program of the pins alone: E9's constructor form (`Src.Program.strExpand?`) reads
nothing else. -/
def pinProg : Src.Program := { known := I.known }

end Input

end IxCC.Lam.Erase
