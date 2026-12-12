import IxCC.Fir.ShapeInfer
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Correct
import IxCC.Sem.ValModel
import IxCC.Src.Proof.NatMap

/-! # Certified Polyvariant Container Specialization (`IxCC.Fir.PolyShape`)

Eliminates monovariant `DataDecl` collapse in `IxCC.Fir.ShapeInfer` without altering
`Fir/Syntax.lean`, `Fir/Semantics.lean`, `Fir/ShapeInfer.lean`, or any downstream lowering.

When a `Fir.Program` uses the same polymorphic container (such as `Option`, `List`, `Prod`,
`Except`, or `NatMap`) at multiple concrete instantiations — for instance `Option UInt32`
alongside `Option (Prod Nat Nat)`, or `List Nat` alongside `List UInt32` — monovariant
shape inference groups all constructors under one `DataDecl`, joining heterogeneous field
shapes to `.any` and forcing universal boxed `Obj` fallback.

This module provides a purely additive, translation-validated polyvariant specialization
pass at `Fir`:

1. **Plan & erasure vocabulary (`PolyRepTag`, `PolyKey`, `CtorClone`, `PolyInstMap`,
   `FunSpec`, `PolyPlan`, `PolyError`)**: describes specialized constructor clones
   (fresh `Key.CtorKey` preserving `tag` and `arity`, assigned to a fresh `specInd` for
   `ShapeInfer.Config.indOf`) and specialized function clones.
2. **Checked transformation (`checkPolyPlan`, `specializeFir`)**: decidably validates
   constructor freshness, pinned-key preservation, function-clone mapping, and structural
   code rewriting (including `.trap` default-arm guards so no unspecialized clone can
   fall through into a default branch).
3. **Semantic soundness (`specializeFir_eval_backward`, `specializeFir_export_backward`,
   `specializeFir_eval_timeout`, `specializeFir_eval_equiv`)**: running `Fir.eval` / `Fir.run`
   on the specialized program `P'` produces the exact same value modulo constructor-key
   erasure `erasePolyVal` at the exact same clock as `Fir.eval` / `Fir.run` on `P`,
   covering literals, constructors, projections, case expressions, join points (recursive
   and non-recursive), calls, tail calls, scalar primitives, and all array primitives.
4. **Untrusted producer (`inferPolyPlan`, `inferPolyPlanWith`)**: demand-driven
   polyvariant container and function specializer that automatically clones polymorphic
   containers (`Option`, `List`, `Prod`, `Except`, `NatMap`) and polymorphic helper
   functions per concrete instantiation, always validated by `checkPolyPlan`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`. -/

set_option autoImplicit false

namespace IxCC.Fir.PolyShape

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Val Env Program CtorInfo JEntry
  evalArgs bindAll evalRhs eval evalAlts evalCall run lookupJ jweight)
open IxCC.Sem (Result Obs ValModel ModelRel Forall2)

/-! ## Section 1: Polyvariant Keys, Instantiation Maps, and Plans -/

/-- Coarse concrete representation tag distinguishing polyvariant container instantiations
(e.g., `List Nat` vs `List UInt32`, `Option Nat` vs `Option (Prod Nat Nat)`). -/
inductive PolyRepTag where
  | unknown
  | irr
  | nat
  | word (w : Src.Width)
  | enum (ind : Src.CId)
  | inst (ind : Src.CId) (instId : Nat)
  | self (ind : Src.CId)
  | any
  deriving DecidableEq, Repr, Inhabited

/-- A polyvariant constructor key: pairs an original `Fir` constructor key with its
concrete instantiation ID and field-representation tags. -/
structure PolyKey where
  orig : Key.CtorKey
  instId : Nat
  fieldTags : List PolyRepTag := []
  deriving DecidableEq, Repr, Inhabited

/-- One specialized constructor clone: maps fresh `Fir` constructor key `specKey` back to
original key `poly.orig` (preserving `tag` and `arity`), and assigns it to a dedicated
inductive group `specInd` so `Fir.ShapeInfer` builds a separate monomorphic `DataDecl`. -/
structure CtorClone where
  poly : PolyKey
  specKey : Key.CtorKey
  specInd : Src.CId
  deriving DecidableEq, Repr, Inhabited

/-- Map of specialized constructor clones together with key erasure and `ShapeInfer`
inductive-group extension. -/
structure PolyInstMap where
  clones : List CtorClone := []
  deriving DecidableEq, Repr, Inhabited

namespace PolyInstMap

/-- Erase a specialized constructor key back to its original `Fir` key.
Unmapped keys (including `Nat`, `Bool`, `.arr`, `.clo`) are unchanged. -/
def eraseKey (m : PolyInstMap) (k : Key.CtorKey) : Key.CtorKey :=
  match m.clones.find? (·.specKey == k) with
  | some cl => cl.poly.orig
  | none => k

/-- Erase a specialized `CtorInfo` back to its original key (preserving `tag`,
`nobj`, `nscalar`, `fieldKinds`, and hence `arity`). -/
def eraseCtorInfo (m : PolyInstMap) (c : CtorInfo) : CtorInfo :=
  { c with key := m.eraseKey c.key }

/-- Extend an inductive-family classifier `base : Src.CId → Option Src.CId` for
`Fir.ShapeInfer.Config.indOf`: each specialized `.src cid` constructor maps to its
dedicated `specInd`, giving each concrete container instantiation its own `DataDecl`, while
specialized original constructors are suppressed from `base` so `ShapeInfer` does not emit
dead unconstructed monovariant `DataDecl`s whose unseen fields collapse to `.any`. -/
def indOf (m : PolyInstMap) (base : Src.CId → Option Src.CId) (c : Src.CId) : Option Src.CId :=
  match m.clones.find? (·.specKey == .src c) with
  | some cl => some cl.specInd
  | none =>
    if m.clones.any (·.poly.orig == .src c) then none
    else base c

/-- All specialized keys in `m`. -/
def specKeys (m : PolyInstMap) : List Key.CtorKey :=
  m.clones.map (·.specKey)

/-- All keys (original + every clone) whose erasure is `origKey`. -/
def preimageKeys (m : PolyInstMap) (origKey : Key.CtorKey) : List Key.CtorKey :=
  origKey :: (m.clones.filter fun cl => cl.poly.orig == origKey).map (·.specKey)

end PolyInstMap

/-- One function entry in the specialized program `P'`, cloned from `origFun` in `P`. -/
structure FunSpec where
  origFun : FunId
  instId : Nat := 0
  body : Code
  deriving Inhabited

/-- Complete polyvariant specialization plan for a `Fir.Program`. -/
structure PolyPlan where
  instMap : PolyInstMap := {}
  funs : List FunSpec := []
  exports : List FunId := []
  deriving Inhabited

namespace PolyPlan

/-- Look up the original `FunId` in `P` corresponding to specialized function `f'`. -/
def origFun? (plan : PolyPlan) (f' : FunId) : Option FunId :=
  (plan.funs[f']?).map (·.origFun)

/-- Original `FunId` (defaulting to `0` when out of range). -/
def origFun (plan : PolyPlan) (f' : FunId) : FunId :=
  (plan.origFun? f').getD 0

/-- Trivial identity plan preserving `P` unchanged. -/
def identity (P : Program) : PolyPlan :=
  { instMap := {}
    funs := (List.range P.size).map fun f =>
      match P.fun? f with
      | some fd => { origFun := f, instId := 0, body := fd.body }
      | none => { origFun := f, instId := 0, body := .trap }
    exports := P.exports }

end PolyPlan

/-- Structured errors reported when `specializeFir` rejects an invalid `PolyPlan`. -/
inductive PolyError where
  | invalidInstMap (msg : String)
  | missingOrigFun (f' orig : FunId)
  | badCodeRewrite (f' orig : FunId)
  | badExports (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-! ## Section 2: Value Erasure (`erasePolyVal`) -/

mutual

/-- Erase all specialized constructor keys inside a `Fir.Val` back to their original
keys in `P`. Literals and `.erased` are preserved identically; every constructor
preserves its `tag`, `nobj`, `nscalar`, `fieldKinds`, and arity. -/
def erasePolyVal (m : PolyInstMap) : Val → Val
  | .lit l => .lit l
  | .erased => .erased
  | .ctor c fs => .ctor (m.eraseCtorInfo c) (erasePolyVals m fs)

def erasePolyVals (m : PolyInstMap) : List Val → List Val
  | [] => []
  | v :: vs => erasePolyVal m v :: erasePolyVals m vs

end

theorem erasePolyVals_eq_map (m : PolyInstMap) :
    ∀ vs : List Val, erasePolyVals m vs = vs.map (erasePolyVal m)
  | [] => rfl
  | v :: vs => by simp [erasePolyVals, erasePolyVals_eq_map m vs]

@[simp] theorem erasePolyVal_lit (m : PolyInstMap) (l : Lam.Lit) :
    erasePolyVal m (.lit l) = .lit l := rfl

@[simp] theorem erasePolyVal_erased (m : PolyInstMap) :
    erasePolyVal m .erased = .erased := rfl

theorem erasePolyVal_ctor (m : PolyInstMap) (c : CtorInfo) (fs : List Val) :
    erasePolyVal m (.ctor c fs) = .ctor (m.eraseCtorInfo c) (fs.map (erasePolyVal m)) := by
  simp [erasePolyVal, erasePolyVals_eq_map]

theorem erasePolyVal_natArgs (m : PolyInstMap) :
    ∀ vs : List Val, Fir.natArgs (vs.map (erasePolyVal m)) = Fir.natArgs vs
  | [] => rfl
  | v :: vs => by
    cases v with
    | lit l =>
      cases l with
      | nat n => simp [Fir.natArgs, erasePolyVal_natArgs m vs]
      | str s => rfl
    | ctor c fs => simp [erasePolyVal_ctor, Fir.natArgs]
    | erased => rfl

theorem erasePolyVal_map_natLits (m : PolyInstMap) (ns : List Nat) :
    (ns.map fun n => Val.lit (.nat n)).map (erasePolyVal m) =
      ns.map fun n => Val.lit (.nat n) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih]

/-! ## Section 3: Checked Verifier (`checkPolyPlan`) and Transformation (`specializeFir`) -/

/-- Decidable check that a list has pairwise-distinct elements. -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

private theorem contains_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α), xs.contains x = true ↔ x ∈ xs
  | [] => by simp [List.contains, List.elem]
  | y :: ys => by
    simp only [List.contains, List.elem, List.mem_cons]
    cases hxy : (x == y) with
    | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      simp [heq]
    | false =>
      have hne : x ≠ y := fun h => by rw [h, beq_self_eq_true] at hxy; cases hxy
      simp [hne]

private theorem contains_eq_false_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    xs.contains x = false ↔ x ∉ xs := by
  constructor
  · intro hf hmem
    have ht := (contains_eq_true_iff x xs).mpr hmem
    rw [hf] at ht; cases ht
  · intro hnot
    cases hc : xs.contains x with
    | false => rfl
    | true => exact False.elim (hnot ((contains_eq_true_iff x xs).mp hc))

theorem nodup_of_allDistinct {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, allDistinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨(contains_eq_false_iff x xs).mp h.1, nodup_of_allDistinct h.2⟩

/-- Check whether `k` is one of the pinned `Nat`/`Bool`/`List` keys of `P`. -/
def isPinnedKey (K : Lam.Known) (k : Key.CtorKey) : Bool :=
  K.natZero == some k || K.natSucc == some k || K.boolFalse == some k || K.boolTrue == some k ||
    K.listNil == some k || K.listCons == some k

/-- Validate `PolyInstMap` against `P`:
* every clone's `specKey` is distinct from all other clone `specKey`s;
* no clone `specKey` collides with any existing key in `P.ctors`, `.arr`, or `P.known`;
* every clone's `poly.orig` exists in `P.ctors`, is not `.arr`, and is not pinned in `P.known`. -/
def checkInstMap (P : Program) (m : PolyInstMap) : Bool :=
  let origKeys := P.ctors.map (·.key)
  allDistinct m.specKeys &&
  m.clones.all fun cl =>
    cl.specKey != .arr &&
    cl.poly.orig != .arr &&
    !isPinnedKey P.known cl.specKey &&
    !isPinnedKey P.known cl.poly.orig &&
    !origKeys.contains cl.specKey &&
    origKeys.contains cl.poly.orig

/-- Check whether every key in `m.preimageKeys origKey` appears in `ks'`.
Guarantees that if a runtime key `kv'` misses every arm in `alts'`, then its erasure
`m.eraseKey kv'` cannot equal `origKey` either! -/
def keyPreimageCovered (m : PolyInstMap) (origKey : Key.CtorKey) (ks' : List Key.CtorKey) : Bool :=
  ks'.contains origKey &&
  m.clones.all fun cl => cl.poly.orig != origKey || ks'.contains cl.specKey

/-- Check whether a `Rhs` in a specialized clone faithfully rewrites `r` from `P`. -/
def checkRhsRewrite (m : PolyInstMap) (origFunOf : FunId → Option FunId) : Rhs → Rhs → Bool
  | .arg a, .arg a' => a == a'
  | .ctor c as, .ctor c' as' => as == as' && m.eraseCtorInfo c' == c
  | .proj x k i, .proj x' k' i' => x == x' && i == i' && m.eraseKey k' == k
  | .prim op as, .prim op' as' => op == op' && as == as'
  | .call f as, .call f' as' => as == as' && origFunOf f' == some f
  | _, _ => false

/-- Check whether a `Code` body is literally `.trap`. -/
def isTrapCode : Code → Bool
  | .trap => true
  | _ => false

/-- Structural lookup of the first alternative with key `k`. -/
def findAlt (k : Key.CtorKey) : List Alt → Option Code
  | [] => none
  | .mk k' b :: rest => if k' == k then some b else findAlt k rest

mutual

/-- Structural translation-validation checker for a specialized `Fir.Code` body `c'`
against its original body `c` in `P`. -/
def checkCodeRewrite (m : PolyInstMap) (origFunOf : FunId → Option FunId) : Code → Code → Bool
  | .bind x r k, .bind x' r' k' =>
    x == x' && checkRhsRewrite m origFunOf r r' && checkCodeRewrite m origFunOf k k'
  | .jp j ps isRec b k, .jp j' ps' isRec' b' k' =>
    j == j' && ps == ps' && isRec == isRec' &&
    checkCodeRewrite m origFunOf b b' && checkCodeRewrite m origFunOf k k'
  | .jmp j as, .jmp j' as' => j == j' && as == as'
  | .case x alts d, .case x' alts' d' =>
    x == x' &&
    allDistinct (alts.map Alt.key) &&
    checkAltsRewrite m origFunOf alts alts' &&
    checkOptRewrite m origFunOf d d' &&
    (match d' with
     | none => true
     | some _ => (alts.map Alt.key).all fun ok => keyPreimageCovered m ok (alts'.map Alt.key))
  | .ret a, .ret a' => a == a'
  | .tcall f as, .tcall f' as' => as == as' && origFunOf f' == some f
  | .trap, .trap => true
  | _, _ => false

/-- Every non-trap arm `.mk k' b'` in `alts'` matches the unique arm for `m.eraseKey k'`
in `alts` and recursively validates its body. -/
def checkAltsRewrite (m : PolyInstMap) (origFunOf : FunId → Option FunId)
    (alts : List Alt) : List Alt → Bool
  | [] => true
  | .mk k' b' :: rest =>
    (isTrapCode b' ||
      match findAlt (m.eraseKey k') alts with
      | some b => checkCodeRewrite m origFunOf b b'
      | none => false) &&
    checkAltsRewrite m origFunOf alts rest

def checkOptRewrite (m : PolyInstMap) (origFunOf : FunId → Option FunId) :
    Option Code → Option Code → Bool
  | none, none => true
  | some _c, none => true
  | some c, some c' => checkCodeRewrite m origFunOf c c'
  | none, some _ => false

end

/-- Validate every function clone in `plan.funs`. -/
def checkFuns (P : Program) (plan : PolyPlan) : Bool :=
  plan.funs.all fun fs =>
    match P.fun? fs.origFun with
    | some fd => checkCodeRewrite plan.instMap plan.origFun? fd.body fs.body
    | none => false

/-- Validate that `plan.exports` preserves `P.exports` index-for-index. -/
def checkExports (P : Program) (plan : PolyPlan) : Bool :=
  plan.exports.length == P.exports.length &&
  (P.exports.zip plan.exports).all fun (f, f') =>
    decide (f' < plan.funs.length) && plan.origFun? f' == some f

/-- **Complete decidable plan verifier.** -/
def checkPolyPlan (P : Program) (plan : PolyPlan) : Bool :=
  checkInstMap P plan.instMap && checkFuns P plan && checkExports P plan

/-- Extra constructor table rows for the specialized clones in `m`. -/
def extraCtorRows (P : Program) (m : PolyInstMap) : List Lam.CtorInfo :=
  m.clones.filterMap fun cl =>
    (P.ctors.find? (·.key == cl.poly.orig)).map fun e => { e with key := cl.specKey }

/-- Build the specialized function entry list `(idx, fd')` for `plan.funs`. -/
def buildFunEntries (P : Program) (funs : List FunSpec) : List (FunId × Fir.Fun) :=
  (funs.zipIdx).filterMap fun (fs, idx) =>
    (P.fun? fs.origFun).map fun fd =>
      let key' := if fs.instId == 0 then fd.key else .spec fd.key [.lit fs.instId]
      (idx, { fd with key := key', body := fs.body })

/-- Assemble the specialized `Fir.Program` from a checked `PolyPlan`. -/
def buildSpecializedProgram (P : Program) (plan : PolyPlan) : Program :=
  { funs := Src.NatMap.ofList (buildFunEntries P plan.funs)
    size := plan.funs.length
    exports := plan.exports
    ctors := P.ctors ++ extraCtorRows P plan.instMap
    known := P.known }

/-- **Certified polyvariant specialization transformation**: checks `plan` against `P`
and emits the specialized `Fir.Program` `P'`. -/
def specializeFir (P : Program) (plan : PolyPlan) : Except PolyError Program :=
  if !checkInstMap P plan.instMap then
    .error (.invalidInstMap "invalid polyvariant constructor clone table")
  else if !checkFuns P plan then
    match (plan.funs.zipIdx).find? fun (fs, _) =>
      match P.fun? fs.origFun with
      | some fd => !checkCodeRewrite plan.instMap plan.origFun? fd.body fs.body
      | none => true with
    | some (fs, f') =>
      if (P.fun? fs.origFun).isNone then .error (.missingOrigFun f' fs.origFun)
      else .error (.badCodeRewrite f' fs.origFun)
    | none => .error (.badCodeRewrite 0 0)
  else if !checkExports P plan then
    .error (.badExports "export mapping mismatch")
  else
    .ok (buildSpecializedProgram P plan)

theorem specializeFir_ok_iff (P : Program) (plan : PolyPlan) (P' : Program) :
    specializeFir P plan = .ok P' ↔
      checkPolyPlan P plan = true ∧ P' = buildSpecializedProgram P plan := by
  unfold specializeFir checkPolyPlan
  cases checkInstMap P plan.instMap
  · simp
  · cases checkFuns P plan
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and, Bool.false_and, false_and, iff_false]
      split
      · split <;> simp
      · simp
    · cases checkExports P plan
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          true_and, Except.ok.injEq]
        exact Eq.comm

/-! ## Section 4: Structural Properties of `checkInstMap` and `buildSpecializedProgram` -/

theorem checkInstMap_spec {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true) :
    m.specKeys.Nodup ∧
    ∀ cl ∈ m.clones,
      cl.specKey ≠ .arr ∧
      cl.poly.orig ≠ .arr ∧
      isPinnedKey P.known cl.specKey = false ∧
      isPinnedKey P.known cl.poly.orig = false ∧
      cl.specKey ∉ P.ctors.map (·.key) ∧
      cl.poly.orig ∈ P.ctors.map (·.key) := by
  unfold checkInstMap at hm
  simp only [Bool.and_eq_true, List.all_eq_true] at hm
  refine ⟨nodup_of_allDistinct hm.1, fun cl hcl => ?_⟩
  have h := hm.2 cl hcl
  simp only [bne_iff_ne, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    (contains_eq_false_iff cl.specKey _).mp h.1.2,
    (contains_eq_true_iff cl.poly.orig _).mp h.2⟩

theorem eraseKey_of_not_specKey {m : PolyInstMap} {k : Key.CtorKey}
    (h : k ∉ m.specKeys) : m.eraseKey k = k := by
  unfold PolyInstMap.eraseKey
  cases hf : m.clones.find? (·.specKey == k) with
  | none => rfl
  | some cl =>
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (cl.specKey == k) = true := List.find?_some (p := fun (x : CtorClone) => x.specKey == k) hf
    have heq : cl.specKey = k := beq_iff_eq.mp hbeq
    exact False.elim (h (List.mem_map.mpr ⟨cl, hmem, heq⟩))

theorem eraseKey_arr {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true) :
    m.eraseKey .arr = .arr := by
  apply eraseKey_of_not_specKey
  intro hmem
  obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
  exact ((checkInstMap_spec hm).2 cl hcl).1 heq

theorem eraseKey_eq_arr_iff {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {k : Key.CtorKey} : m.eraseKey k = .arr ↔ k = .arr := by
  constructor
  · intro heq
    unfold PolyInstMap.eraseKey at heq
    cases hf : m.clones.find? (·.specKey == k) with
    | none => rw [hf] at heq; exact heq
    | some cl =>
      rw [hf] at heq
      have hmem := List.mem_of_find?_eq_some hf
      exact False.elim (((checkInstMap_spec hm).2 cl hmem).2.1 heq)
  · rintro rfl
    exact eraseKey_arr hm

theorem eraseKey_of_pinned {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {k : Key.CtorKey} (hp : isPinnedKey P.known k = true) : m.eraseKey k = k := by
  apply eraseKey_of_not_specKey
  intro hmem
  obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
  have hnp := ((checkInstMap_spec hm).2 cl hcl).2.2.1
  rw [heq, hp] at hnp
  cases hnp

theorem extraCtorRows_keys_subset {P : Program} {m : PolyInstMap} :
    ∀ e ∈ extraCtorRows P m, e.key ∈ m.specKeys := by
  intro e he
  unfold extraCtorRows at he
  obtain ⟨cl, hcl, hmap⟩ := List.mem_filterMap.mp he
  cases hf : P.ctors.find? (·.key == cl.poly.orig) with
  | none => rw [hf] at hmap; cases hmap
  | some orig =>
    rw [hf] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact List.mem_map.mpr ⟨cl, hcl, rfl⟩

theorem extraCtorRows_keys_nodup {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true) :
    ((extraCtorRows P m).map (·.key)).Nodup := by
  have hnd := (checkInstMap_spec hm).1
  unfold extraCtorRows
  have aux : ∀ (clones : List CtorClone),
      (clones.map (·.specKey)).Nodup →
      ((clones.filterMap fun cl =>
        (P.ctors.find? (·.key == cl.poly.orig)).map fun e => { e with key := cl.specKey }).map (·.key)).Nodup := by
    intro clones
    induction clones with
    | nil => intro _; exact .nil
    | cons cl rest ih =>
      intro hnd'
      rw [List.map_cons, List.nodup_cons] at hnd'
      simp only [List.filterMap_cons]
      cases P.ctors.find? (·.key == cl.poly.orig) with
      | none => exact ih hnd'.2
      | some e =>
        simp only [Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2⟩
        intro hmem
        obtain ⟨e', he', hk⟩ := List.mem_map.mp hmem
        obtain ⟨cl', hcl', hmap⟩ := List.mem_filterMap.mp he'
        cases hf' : P.ctors.find? (·.key == cl'.poly.orig) with
        | none => rw [hf'] at hmap; cases hmap
        | some e0 =>
          rw [hf'] at hmap
          simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap
          exact hnd'.1 (List.mem_map.mpr ⟨cl', hcl', hk⟩)
  exact aux m.clones hnd

/-- Preserving constructor-key distinctness through `specializeFir` (needed by `TypedLower`). -/
theorem specializeFir_ctors_nodup {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    (hnd : (P.ctors.map (·.key)).Nodup) :
    (P'.ctors.map (·.key)).Nodup := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  simp only [buildSpecializedProgram, List.map_append, List.nodup_append]
  refine ⟨hnd, extraCtorRows_keys_nodup hm, ?_⟩
  intro k hk1 k2 hk2 heq
  subst heq
  obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp hk2
  have hspecMem := extraCtorRows_keys_subset e2 he2
  obtain ⟨cl, hcl, hclk⟩ := List.mem_map.mp hspecMem
  rw [← hclk] at hk1
  exact ((checkInstMap_spec hm).2 cl hcl).2.2.2.2.1 hk1

theorem ctorInfo?_of_not_specKey {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P') {k : Key.CtorKey}
    (hk : k ∉ plan.instMap.specKeys) :
    P'.ctorInfo? k = P.ctorInfo? k := by
  obtain ⟨_, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  unfold Program.ctorInfo? CtorInfo.ofKey
  simp only [buildSpecializedProgram, List.find?_append]
  cases hf : P.ctors.find? (·.key == k) with
  | some e => simp
  | none =>
    simp only [Option.none_or]
    have hnone : (extraCtorRows P plan.instMap).find? (·.key == k) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp only [beq_iff_eq]
      intro hkeq
      rw [← hkeq] at hk
      exact hk (extraCtorRows_keys_subset e he)
    rw [hnone]

theorem boolVal_eq {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P') (b : Bool) :
    Fir.boolVal P' b = Fir.boolVal P b := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  unfold Fir.boolVal
  have hkn : (buildSpecializedProgram P plan).known = P.known := rfl
  rw [hkn]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : P.known.boolFalse with
    | none => rfl
    | some k =>
      dsimp only
      have hkNot : k ∉ plan.instMap.specKeys := by
        intro hmem
        obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
        have hnp := ((checkInstMap_spec hm).2 cl hcl).2.2.1
        rw [heq] at hnp
        simp [isPinnedKey, hb] at hnp
      rw [ctorInfo?_of_not_specKey hspec hkNot]
  · simp only [↓reduceIte]
    cases hb : P.known.boolTrue with
    | none => rfl
    | some k =>
      dsimp only
      have hkNot : k ∉ plan.instMap.specKeys := by
        intro hmem
        obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
        have hnp := ((checkInstMap_spec hm).2 cl hcl).2.2.1
        rw [heq] at hnp
        simp [isPinnedKey, hb] at hnp
      rw [ctorInfo?_of_not_specKey hspec hkNot]

theorem erasePolyVal_boolVal {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {b : Bool} {v : Val} (hv : Fir.boolVal P b = some v) :
    erasePolyVal m v = v := by
  unfold Fir.boolVal at hv
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv
    cases hb : P.known.boolFalse with
    | none => rw [hb] at hv; cases hv
    | some k =>
      rw [hb] at hv; dsimp only at hv
      cases hc : P.ctorInfo? k with
      | none => rw [hc] at hv; cases hv
      | some ci =>
        rw [hc] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        have hciKey : ci.key = k := by
          unfold Program.ctorInfo? CtorInfo.ofKey at hc
          cases hf : P.ctors.find? (·.key == k) with
          | none => rw [hf] at hc; cases hc
          | some e =>
            rw [hf] at hc
            simp only [Option.map_some, Option.some.injEq] at hc
            subst hc; rfl
        have hpin : isPinnedKey P.known ci.key = true := by simp [isPinnedKey, hciKey, hb]
        simp [erasePolyVal_ctor, PolyInstMap.eraseCtorInfo, eraseKey_of_pinned hm hpin]
  · simp only [↓reduceIte] at hv
    cases hb : P.known.boolTrue with
    | none => rw [hb] at hv; cases hv
    | some k =>
      rw [hb] at hv; dsimp only at hv
      cases hc : P.ctorInfo? k with
      | none => rw [hc] at hv; cases hv
      | some ci =>
        rw [hc] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        have hciKey : ci.key = k := by
          unfold Program.ctorInfo? CtorInfo.ofKey at hc
          cases hf : P.ctors.find? (·.key == k) with
          | none => rw [hf] at hc; cases hc
          | some e =>
            rw [hf] at hc
            simp only [Option.map_some, Option.some.injEq] at hc
            subst hc; rfl
        have hpin : isPinnedKey P.known ci.key = true := by simp [isPinnedKey, hciKey, hb]
        simp [erasePolyVal_ctor, PolyInstMap.eraseCtorInfo, eraseKey_of_pinned hm hpin]

/-- Exact lookup specification for `buildSpecializedProgram`'s function map. -/
theorem fun?_buildSpecializedProgram {P : Program} {plan : PolyPlan}
    (hfuns : checkFuns P plan = true) {f' : FunId} {fd' : Fir.Fun}
    (hget : (buildSpecializedProgram P plan).fun? f' = some fd') :
    ∃ (fs : FunSpec) (fd : Fir.Fun),
      plan.funs[f']? = some fs ∧
      P.fun? fs.origFun = some fd ∧
      fd'.params = fd.params ∧
      fd'.body = fs.body ∧
      checkCodeRewrite plan.instMap plan.origFun? fd.body fs.body = true := by
  have hall : ∀ fs ∈ plan.funs,
      (match P.fun? fs.origFun with
       | some fd => checkCodeRewrite plan.instMap plan.origFun? fd.body fs.body
       | none => false) = true := by
    intro fs hfs
    exact List.all_eq_true.mp hfuns fs hfs
  have hndEntries : ((buildFunEntries P plan.funs).map Prod.fst).Nodup := by
    have hzip : ∀ (l : List FunSpec) (n : Nat),
        (((l.zipIdx n).filterMap fun (fs, idx) =>
          (P.fun? fs.origFun).map fun fd =>
            (idx, { fd with key := if fs.instId == 0 then fd.key else .spec fd.key [.lit fs.instId],
                            body := fs.body })).map Prod.fst).Nodup ∧
        ∀ k ∈ ((l.zipIdx n).filterMap fun (fs, idx) =>
          (P.fun? fs.origFun).map fun fd =>
            (idx, { fd with key := if fs.instId == 0 then fd.key else .spec fd.key [.lit fs.instId],
                            body := fs.body })).map Prod.fst, n ≤ k := by
      intro l
      induction l with
      | nil => intro n; exact ⟨.nil, fun _ h => by cases h⟩
      | cons fs rest ih =>
        intro n
        obtain ⟨hndR, hgeR⟩ := ih (n + 1)
        simp only [List.zipIdx_cons, List.filterMap_cons]
        cases P.fun? fs.origFun with
        | none => exact ⟨hndR, fun k hk => Nat.le_of_succ_le (hgeR k hk)⟩
        | some fd =>
          simp only [Option.map_some, List.map_cons, List.nodup_cons]
          refine ⟨⟨fun hmem => by have := hgeR n hmem; omega, hndR⟩, ?_⟩
          intro k hk
          rcases List.mem_cons.mp hk with rfl | htl
          · exact Nat.le_refl _
          · exact Nat.le_of_succ_le (hgeR k htl)
    exact (hzip plan.funs 0).1
  -- Since `get? f' = some fd'`, `(f', fd')` must belong to `buildFunEntries P plan.funs`.
  have hmem : (f', fd') ∈ buildFunEntries P plan.funs := by
    by_cases hm : (f', fd') ∈ buildFunEntries P plan.funs
    · exact hm
    · exfalso
      have hnotKey : ∀ x, (f', x) ∈ buildFunEntries P plan.funs → x = fd' := by
        intro x hx
        have h1 := Src.NatMap.get?_ofList hndEntries hx
        change (buildSpecializedProgram P plan).fun? f' = some x at h1
        rw [hget, Option.some.injEq] at h1
        exact h1.symm
      have hnotin : f' ∉ (buildFunEntries P plan.funs).map Prod.fst := by
        intro hm'
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm'
        cases p with
        | mk k x =>
          simp only at hpeq
          subst hpeq
          have hxeq := hnotKey x hp
          subst hxeq
          exact hm hp
      have hnone := (Src.NatMap.get?_foldl_insert (fun _ _ => rfl)
        (buildFunEntries P plan.funs) .leaf hndEntries).1 f' hnotin
      change (buildSpecializedProgram P plan).fun? f' = none at hnone
      rw [hget] at hnone
      cases hnone
  obtain ⟨⟨fs, idx⟩, hmemZip, hmap⟩ := List.mem_filterMap.mp hmem
  dsimp only at hmap
  cases horig : P.fun? fs.origFun with
  | none => rw [horig] at hmap; cases hmap
  | some fd =>
    rw [horig] at hmap
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hgetFs : plan.funs[idx]? = some fs := by
      have hzipGet : ∀ (l : List FunSpec) (n : Nat) (fs0 : FunSpec) (i0 : Nat),
          (fs0, i0) ∈ l.zipIdx n → n ≤ i0 ∧ l[i0 - n]? = some fs0 := by
        intro l
        induction l with
        | nil => intro _ _ _ h; cases h
        | cons a tl ih =>
          intro n fs0 i0 hm
          simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | htl
          · exact ⟨Nat.le_refl _, by simp⟩
          · obtain ⟨hge, hg⟩ := ih (n + 1) fs0 i0 htl
            refine ⟨by omega, ?_⟩
            have hsub : i0 - n = (i0 - (n + 1)) + 1 := by omega
            rw [hsub]
            exact hg
      simpa using (hzipGet plan.funs 0 fs idx hmemZip).2
    have hfsMem : fs ∈ plan.funs := List.mem_of_getElem? hgetFs
    have hcr := hall fs hfsMem
    rw [horig] at hcr
    exact ⟨fs, fd, hgetFs, horig, rfl, rfl, hcr⟩

/-! ## Section 5: Backward Simulation & Semantic Equivalence Proofs -/

/-- Environment correspondence: every variable bound in `ρ'` is bound in `ρ` to its
key-erased value. -/
def EnvRel (m : PolyInstMap) (ρ ρ' : Env) : Prop :=
  ∀ x, ρ.get? x = (ρ'.get? x).map (erasePolyVal m)

theorem EnvRel.leaf (m : PolyInstMap) : EnvRel m .leaf .leaf := fun _ => rfl

theorem EnvRel.insert {m : PolyInstMap} {ρ ρ' : Env} (h : EnvRel m ρ ρ')
    (x : Var) (v' : Val) :
    EnvRel m (ρ.insert x (erasePolyVal m v')) (ρ'.insert x v') := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [Src.NatMap.get?_insert_self]
  · simp [Src.NatMap.get?_insert_ne _ _ hy, h y]

theorem EnvRel.bindAll {m : PolyInstMap} :
    ∀ (ps : List Var) (vs' : List Val) {ρ ρ' : Env}, EnvRel m ρ ρ' →
      EnvRel m (bindAll ρ ps (vs'.map (erasePolyVal m))) (bindAll ρ' ps vs')
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | x :: ps, v' :: vs', ρ, ρ', h => by
    simp only [List.map_cons, Fir.bindAll]
    exact EnvRel.bindAll ps vs' (h.insert x v')

theorem arg_eval_rel {m : PolyInstMap} {ρ ρ' : Env} (h : EnvRel m ρ ρ')
    {a : Arg} {v' : Val} (hev : a.eval ρ' = some v') :
    a.eval ρ = some (erasePolyVal m v') := by
  cases a with
  | var x =>
    simp only [Arg.eval] at hev ⊢
    rw [h x, hev]; rfl
  | lit l =>
    simp only [Arg.eval, Option.some.injEq] at hev ⊢
    subst hev; rfl
  | erased =>
    simp only [Arg.eval, Option.some.injEq] at hev ⊢
    subst hev; rfl

theorem evalArgs_rel {m : PolyInstMap} {ρ ρ' : Env} (h : EnvRel m ρ ρ') :
    ∀ {as : List Arg} {vs' : List Val}, evalArgs ρ' as = some vs' →
      evalArgs ρ as = some (vs'.map (erasePolyVal m))
  | [], vs', hev => by
    simp only [evalArgs, Option.some.injEq] at hev
    subst hev; rfl
  | a :: as, vs', hev => by
    rw [Fir.evalArgs_cons] at hev ⊢
    cases ha : a.eval ρ' with
    | none => rw [ha] at hev; cases hev
    | some v' =>
      rw [ha] at hev
      cases htl : evalArgs ρ' as with
      | none => rw [htl] at hev; cases hev
      | some rest' =>
        rw [htl] at hev
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hev
        subst hev
        rw [arg_eval_rel h ha, evalArgs_rel h htl]
        rfl

theorem asCtor_rel {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {v' : Val} {kv' : Key.CtorKey} {fs' : List Val}
    (has : v'.asCtor P.known = some (kv', fs')) :
    (erasePolyVal m v').asCtor P.known = some (m.eraseKey kv', fs'.map (erasePolyVal m)) := by
  cases v' with
  | ctor c fs =>
    simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    simp [erasePolyVal_ctor, Val.asCtor, PolyInstMap.eraseCtorInfo]
  | lit l =>
    cases l with
    | nat n =>
      cases n with
      | zero =>
        simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at has
        obtain ⟨kz, hkz, rfl, rfl⟩ := has
        have hpin : isPinnedKey P.known kz = true := by simp [isPinnedKey, hkz]
        simp [erasePolyVal_lit, Val.asCtor, hkz, eraseKey_of_pinned hm hpin]
      | succ n =>
        simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at has
        obtain ⟨ks, hks, rfl, rfl⟩ := has
        have hpin : isPinnedKey P.known ks = true := by simp [isPinnedKey, hks]
        simp [erasePolyVal_lit, Val.asCtor, hks, eraseKey_of_pinned hm hpin]
    | str s => simp [Val.asCtor] at has
  | erased => simp [Val.asCtor] at has

private theorem listCtors_eq {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P') :
    Fir.listCtors P'.ctors P'.known = Fir.listCtors P.ctors P.known := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  unfold Fir.listCtors
  have hkn : (buildSpecializedProgram P plan).known = P.known := rfl
  rw [hkn]
  cases hn : P.known.listNil with
  | none => rfl
  | some nilK =>
    cases hc : P.known.listCons with
    | none => rfl
    | some consK =>
      have hnilNot : nilK ∉ plan.instMap.specKeys := by
        intro hmem
        obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
        have hnp := ((checkInstMap_spec hm).2 cl hcl).2.2.1
        rw [heq] at hnp
        simp [isPinnedKey, hn] at hnp
      have hconsNot : consK ∉ plan.instMap.specKeys := by
        intro hmem
        obtain ⟨cl, hcl, heq⟩ := List.mem_map.mp hmem
        have hnp := ((checkInstMap_spec hm).2 cl hcl).2.2.1
        rw [heq] at hnp
        simp [isPinnedKey, hc] at hnp
      have h1 : CtorInfo.ofKey (buildSpecializedProgram P plan).ctors nilK = CtorInfo.ofKey P.ctors nilK :=
        ctorInfo?_of_not_specKey hspec hnilNot
      have h2 : CtorInfo.ofKey (buildSpecializedProgram P plan).ctors consK = CtorInfo.ofKey P.ctors consK :=
        ctorInfo?_of_not_specKey hspec hconsNot
      simp only [h1, h2]

private theorem eraseCtorInfo_of_pinned {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {c : CtorInfo} (hp : isPinnedKey P.known c.key = true) :
    m.eraseCtorInfo c = c := by
  simp [PolyInstMap.eraseCtorInfo, eraseKey_of_pinned hm hp]

private theorem erasePolyVal_ofList {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {nilC consC : CtorInfo}
    (hpN : isPinnedKey P.known nilC.key = true) (hpC : isPinnedKey P.known consC.key = true) :
    ∀ {xs ys : List Val}, Forall2 (fun x' x => erasePolyVal m x' = x) xs ys →
      erasePolyVal m (Val.ofList nilC consC xs) = Val.ofList nilC consC ys
  | [], [], .nil => by
    simp [Val.ofList, erasePolyVal_ctor, eraseCtorInfo_of_pinned hm hpN]
  | _ :: _, _ :: _, .cons h hs => by
    simp [Val.ofList, erasePolyVal_ctor, eraseCtorInfo_of_pinned hm hpC, h,
      erasePolyVal_ofList hm hpN hpC hs]

private theorem erasePolyVal_asList {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true)
    {nilC consC : CtorInfo}
    (hpN : isPinnedKey P.known nilC.key = true) (hpC : isPinnedKey P.known consC.key = true) :
    ∀ {v' : Val} {xs : List Val},
      Val.asList nilC consC v' = some xs →
      Val.asList nilC consC (erasePolyVal m v') = some (xs.map (erasePolyVal m))
  | .ctor c [], xs, h => by
    simp only [Val.asList] at h
    split at h
    · next heq =>
      subst heq; cases h
      simp [erasePolyVal_ctor, eraseCtorInfo_of_pinned hm hpN, Val.asList]
    · cases h
  | .ctor c [hd, tl], xs, h => by
    simp only [Val.asList] at h
    split at h
    · next heq =>
      subst heq
      obtain ⟨xs', hxs', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := erasePolyVal_asList hm hpN hpC hxs'
      simp [erasePolyVal_ctor, eraseCtorInfo_of_pinned hm hpC, Val.asList, ih]
    · cases h
  | .ctor _ [_], _, h => by simp [Val.asList] at h
  | .ctor _ (_ :: _ :: _ :: _), _, h => by simp [Val.asList] at h
  | .lit _, _, h => by simp [Val.asList] at h
  | .erased, _, h => by simp [Val.asList] at h

/-- Array-primitive value-model relation for `erasePolyVal`. -/
theorem arrModelRel {P : Program} {m : PolyInstMap} (hm : checkInstMap P m = true) :
    ModelRel (Fir.modelOf (Fir.listCtors P.ctors P.known))
      (Fir.modelOf (Fir.listCtors P.ctors P.known)) (fun v' v => erasePolyVal m v' = v) where
  nat _ := rfl
  asNat := by
    intro v' v n hrel has
    subst hrel
    cases v' with
    | lit l =>
      cases l with
      | nat m' => simpa [Fir.modelOf, Val.asNat] using has
      | str _ => simp [Fir.modelOf, Val.asNat] at has
    | ctor _ _ => simp [Fir.modelOf, Val.asNat] at has
    | erased => simp [Fir.modelOf, Val.asNat] at has
  arr := by
    intro xs ys hfor
    have hmap : xs.map (erasePolyVal m) = ys := by
      induction hfor with
      | nil => rfl
      | cons hd _ ih => simp [hd, ih]
    have hlen : xs.length = ys.length := by rw [← hmap, List.length_map]
    simp only [Fir.modelOf, erasePolyVal_ctor, hmap, hlen]
    congr 1
    simp [PolyInstMap.eraseCtorInfo, Fir.arrInfo, eraseKey_arr hm]
  asArr := by
    intro v' v xs hrel has
    subst hrel
    cases v' with
    | ctor c fs =>
      simp only [Fir.modelOf, Val.asArr] at has
      split at has
      · rename_i hkey
        simp only [Option.some.injEq] at has
        subst has
        refine ⟨fs.map (erasePolyVal m), ?_, ?_⟩
        · simp [Fir.modelOf, Val.asArr, erasePolyVal_ctor, PolyInstMap.eraseCtorInfo, hkey,
            eraseKey_arr hm]
        · induction fs with
          | nil => exact .nil
          | cons a tl ih => exact .cons rfl ih
      · cases has
    | lit _ | erased => simp [Fir.modelOf, Val.asArr] at has
  list := by
    intro xs ys hfor
    simp only [Fir.modelOf]
    cases hlc : Fir.listCtors P.ctors P.known with
    | none => rfl
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      have hpin : isPinnedKey P.known nilC.key = true ∧ isPinnedKey P.known consC.key = true := by
        unfold Fir.listCtors at hlc
        cases hn : P.known.listNil with
        | none => simp [hn] at hlc
        | some nilK =>
          cases hc : P.known.listCons with
          | none => simp [hn, hc] at hlc
          | some consK =>
            simp only [hn, hc] at hlc
            split at hlc
            · cases hN : CtorInfo.ofKey P.ctors nilK with
              | none => simp [hN] at hlc
              | some nc0 =>
                cases hC : CtorInfo.ofKey P.ctors consK with
                | none => simp [hN, hC] at hlc
                | some cc0 =>
                  simp only [hN, hC] at hlc
                  split at hlc
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hlc
                    obtain ⟨rfl, rfl⟩ := hlc
                    have hkN : nc0.key = nilK := by
                      unfold CtorInfo.ofKey at hN
                      cases hf : P.ctors.find? (·.key == nilK) with
                      | none => simp [hf] at hN
                      | some e => simp only [hf, Option.map_some, Option.some.injEq] at hN; rw [← hN]
                    have hkC : cc0.key = consK := by
                      unfold CtorInfo.ofKey at hC
                      cases hf : P.ctors.find? (·.key == consK) with
                      | none => simp [hf] at hC
                      | some e => simp only [hf, Option.map_some, Option.some.injEq] at hC; rw [← hC]
                    exact ⟨by simp [isPinnedKey, hkN, hn], by simp [isPinnedKey, hkC, hc]⟩
                  · cases hlc
            · cases hlc
      exact erasePolyVal_ofList hm hpin.1 hpin.2 hfor
  asList := by
    intro v' v xs hrel has
    subst hrel
    simp only [Fir.modelOf] at has ⊢
    cases hlc : Fir.listCtors P.ctors P.known with
    | none => simp [hlc] at has
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      simp only [hlc] at has
      have hpin : isPinnedKey P.known nilC.key = true ∧ isPinnedKey P.known consC.key = true := by
        unfold Fir.listCtors at hlc
        cases hn : P.known.listNil with
        | none => simp [hn] at hlc
        | some nilK =>
          cases hc : P.known.listCons with
          | none => simp [hn, hc] at hlc
          | some consK =>
            simp only [hn, hc] at hlc
            split at hlc
            · cases hN : CtorInfo.ofKey P.ctors nilK with
              | none => simp [hN] at hlc
              | some nc0 =>
                cases hC : CtorInfo.ofKey P.ctors consK with
                | none => simp [hN, hC] at hlc
                | some cc0 =>
                  simp only [hN, hC] at hlc
                  split at hlc
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hlc
                    obtain ⟨rfl, rfl⟩ := hlc
                    have hkN : nc0.key = nilK := by
                      unfold CtorInfo.ofKey at hN
                      cases hf : P.ctors.find? (·.key == nilK) with
                      | none => simp [hf] at hN
                      | some e => simp only [hf, Option.map_some, Option.some.injEq] at hN; rw [← hN]
                    have hkC : cc0.key = consK := by
                      unfold CtorInfo.ofKey at hC
                      cases hf : P.ctors.find? (·.key == consK) with
                      | none => simp [hf] at hC
                      | some e => simp only [hf, Option.map_some, Option.some.injEq] at hC; rw [← hC]
                    exact ⟨by simp [isPinnedKey, hkN, hn], by simp [isPinnedKey, hkC, hc]⟩
                  · cases hlc
            · cases hlc
      refine ⟨xs.map (erasePolyVal m), erasePolyVal_asList hm hpin.1 hpin.2 has, ?_⟩
      clear has
      induction xs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons rfl ih

theorem primResult_rel {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {op : Lam.Prim} {vs' : List Val} {v' : Val}
    (hprim : Fir.primResult P' op vs' = .ok v') :
    Fir.primResult P op (vs'.map (erasePolyVal plan.instMap)) =
      .ok (erasePolyVal plan.instMap v') := by
  obtain ⟨hchk, _⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  have hlc := listCtors_eq hspec
  have harr : ∀ (op' : Lam.Prim), Fir.arrResult (Fir.listCtors P'.ctors P'.known) op' vs' = .ok v' →
      Fir.arrResult (Fir.listCtors P.ctors P.known) op' (vs'.map (erasePolyVal plan.instMap)) =
        .ok (erasePolyVal plan.instMap v') := by
    intro op' ha
    rw [hlc] at ha
    cases op' with
    | arr aop =>
      simp only [Fir.arrResult] at ha ⊢
      have hfor : ∀ (l : List Val), Forall2 (fun x' x => erasePolyVal plan.instMap x' = x)
          l (l.map (erasePolyVal plan.instMap)) := by
        intro l
        induction l with
        | nil => exact .nil
        | cons _ _ ih => exact .cons rfl ih
      have href := Src.ArrOp.eval_refines (arrModelRel hm) aop (hfor vs')
      rw [ha] at href
      cases hres : Src.ArrOp.eval (Fir.modelOf (Fir.listCtors P.ctors P.known)) aop
          (vs'.map (erasePolyVal plan.instMap)) with
      | ok w =>
        rw [hres] at href
        cases href with
        | ok hrel => rw [hrel]
      | resource r =>
        exfalso
        unfold Src.ArrOp.eval at hres
        split at hres <;> (try split at hres) <;> (try split at hres) <;> cases hres
      | timeout | trap | stuck => rw [hres] at href; cases href
    | _ => simp [Fir.arrResult] at ha
  unfold Fir.primResult at hprim ⊢
  rw [erasePolyVal_natArgs]
  cases hna : Fir.natArgs vs' with
  | none =>
    rw [hna] at hprim; dsimp only at hprim ⊢
    exact harr op hprim
  | some ns =>
    rw [hna] at hprim; dsimp only at hprim ⊢
    cases hsem : op.sem ns with
    | none =>
      rw [hsem] at hprim
      exact harr op hprim
    | some sr =>
      rw [hsem] at hprim
      cases sr with
      | nat n =>
        dsimp only at hprim ⊢
        simp only [Result.ok.injEq] at hprim
        subst hprim; rfl
      | bool b =>
        dsimp only at hprim ⊢
        rw [boolVal_eq hspec b] at hprim
        cases hbv : Fir.boolVal P b with
        | none => rw [hbv] at hprim; cases hprim
        | some bv =>
          rw [hbv] at hprim
          simp only [Result.ofOption, Result.ok.injEq] at hprim
          subst hprim
          simp [Result.ofOption, erasePolyVal_boolVal hm hbv]

theorem evalRhs_rel {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {ρ ρ' : Env} (hEnv : EnvRel plan.instMap ρ ρ')
    {r r' : Rhs} (hr : checkRhsRewrite plan.instMap plan.origFun? r r' = true)
    {v' : Val} (hev : evalRhs P' ρ' r' = .ok v') :
    evalRhs P ρ r = .ok (erasePolyVal plan.instMap v') := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  cases r with
  | arg a =>
    cases r' <;> simp only [checkRhsRewrite, beq_iff_eq, Bool.false_eq_true] at hr
    subst hr
    simp only [evalRhs] at hev ⊢
    cases ha : a.eval ρ' with
    | none => rw [ha] at hev; cases hev
    | some w' =>
      rw [ha] at hev
      simp only [Result.ofOption, Result.ok.injEq] at hev
      subst hev
      rw [arg_eval_rel hEnv ha]; rfl
  | ctor c as =>
    cases r' <;> simp only [checkRhsRewrite, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hr
    obtain ⟨rfl, hci⟩ := hr
    simp only [evalRhs] at hev ⊢
    cases has : evalArgs ρ' as with
    | none => rw [has] at hev; cases hev
    | some vs' =>
      rw [has] at hev; dsimp only at hev
      split at hev
      · rename_i har
        simp only [Result.ok.injEq] at hev
        subst hev
        rw [evalArgs_rel hEnv has]; dsimp only
        have har' : (vs'.map (erasePolyVal plan.instMap)).length = c.arity := by
          rw [List.length_map, har, ← hci]; rfl
        simp [har', erasePolyVal_ctor, hci]
      · cases hev
  | proj x k i =>
    cases r' <;> simp only [checkRhsRewrite, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hr
    obtain ⟨⟨rfl, rfl⟩, hkeq⟩ := hr
    simp only [evalRhs] at hev ⊢
    cases hx : ρ'.get? x with
    | none => rw [hx] at hev; cases hev
    | some xv' =>
      rw [hx] at hev; dsimp only at hev
      rw [hEnv x, hx]; simp only [Option.map_some]
      cases hac : xv'.asCtor P.known with
      | none =>
        simp only [buildSpecializedProgram] at hev
        rw [hac] at hev; cases hev
      | some p =>
        obtain ⟨kv', fs'⟩ := p
        simp only [buildSpecializedProgram] at hev
        rw [hac] at hev; dsimp only at hev
        split at hev
        · rename_i hkmatch
          subst hkmatch
          cases hfi : fs'[i]? with
          | none => rw [hfi] at hev; cases hev
          | some fi' =>
            rw [hfi] at hev
            simp only [Result.ofOption, Result.ok.injEq] at hev
            subst hev
            rw [asCtor_rel hm hac, hkeq]; dsimp only
            simp [List.getElem?_map, hfi, Result.ofOption]
        · cases hev
  | prim op as =>
    cases r' <;> simp only [checkRhsRewrite, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [evalRhs] at hev ⊢
    cases has : evalArgs ρ' as with
    | none => rw [has] at hev; cases hev
    | some vs' =>
      rw [has] at hev; dsimp only at hev
      rw [evalArgs_rel hEnv has]; dsimp only
      exact primResult_rel hspec hev
  | call f as =>
    cases r' <;> simp only [checkRhsRewrite, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hr
    simp [evalRhs] at hev

/-- Join-stack correspondence between `J` (in `P`) and `J'` (in `P'`). -/
def JEntryRel (m : PolyInstMap) (origFunOf : FunId → Option FunId) (e e' : JEntry) : Prop :=
  e.id = e'.id ∧
  e.charged = e'.charged ∧
  e.params = e'.params ∧
  e.isRec = e'.isRec ∧
  EnvRel m e.env e'.env ∧
  checkCodeRewrite m origFunOf e.body e'.body = true

inductive JStackRel (m : PolyInstMap) (origFunOf : FunId → Option FunId) :
    List JEntry → List JEntry → Prop where
  | nil : JStackRel m origFunOf [] []
  | cons {e e' : JEntry} {rest rest' : List JEntry} :
      JEntryRel m origFunOf e e' → JStackRel m origFunOf rest rest' →
      JStackRel m origFunOf (e :: rest) (e' :: rest')

theorem lookupJ_rel {m : PolyInstMap} {origFunOf : FunId → Option FunId}
    {j : JoinId} {J J' : List JEntry} (hJ : JStackRel m origFunOf J J')
    {e' : JEntry} {rest' : List JEntry} (hlook : lookupJ j J' = some (e', rest')) :
    ∃ e rest, lookupJ j J = some (e, rest) ∧
      JEntryRel m origFunOf e e' ∧ JStackRel m origFunOf rest rest' := by
  induction hJ with
  | nil => simp [lookupJ] at hlook
  | cons hd tl ih =>
    rename_i e0 e0' r0 r0'
    simp only [lookupJ] at hlook ⊢
    rw [hd.1]
    by_cases hid : e0'.id = j
    · simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlook ⊢
      obtain ⟨rfl, rfl⟩ := hlook
      exact ⟨e0, r0, ⟨rfl, rfl⟩, hd, tl⟩
    · simp only [hid, ↓reduceIte] at hlook ⊢
      exact ih hlook

theorem JEntryRel.after {m : PolyInstMap} {origFunOf : FunId → Option FunId}
    {e e' : JEntry} {rest rest' : List JEntry}
    (he : JEntryRel m origFunOf e e') (hrest : JStackRel m origFunOf rest rest') :
    JStackRel m origFunOf (e.after rest) (e'.after rest') := by
  unfold JEntry.after
  rw [he.2.2.2.1]
  split
  · exact .cons ⟨he.1, rfl, he.2.2.1, rfl, he.2.2.2.2.1, he.2.2.2.2.2⟩ hrest
  · exact hrest

/-- Selecting an arm in `alts` when `findAlt k alts = some body` and keys are distinct. -/
theorem evalAlts_of_findAlt_nodup (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (d : Option Code) {key : Key.CtorKey} :
    ∀ {alts : List Alt} {body : Code},
      (alts.map Alt.key).Nodup →
      findAlt key alts = some body →
      evalAlts P k ρ J key alts d = eval P k ρ J body
  | [], _, _, h => by simp [findAlt] at h
  | .mk key' b' :: rest, body, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [findAlt] at h
    rw [Fir.evalAlts_cons]
    by_cases heq : key' = key
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · have hb : (key' == key) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_findAlt_nodup P k ρ J d hnd.2 h

/-- When `key` does not appear in `alts.map Alt.key`, `evalAlts` falls through to `d`. -/
theorem evalAlts_of_not_mem (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (d : Option Code) {key : Key.CtorKey} :
    ∀ {alts : List Alt},
      key ∉ alts.map Alt.key →
      evalAlts P k ρ J key alts d = (match d with | some c => eval P k ρ J c | none => .stuck)
  | [], _ => Fir.evalAlts_nil P k ρ J key d
  | .mk key' b' :: rest, hnot => by
    simp only [List.map_cons, Alt.key, List.mem_cons, not_or] at hnot
    rw [Fir.evalAlts_cons]
    have hne : key' ≠ key := Ne.symm hnot.1
    simp only [hne, ↓reduceIte]
    exact evalAlts_of_not_mem P k ρ J d hnot.2

/-- If `kv'` misses every arm in `alts'` and `keyPreimageCovered m origKey (alts'.map Alt.key)`
holds, then `m.eraseKey kv' ≠ origKey`. -/
theorem eraseKey_ne_of_covered {m : PolyInstMap} {origKey kv' : Key.CtorKey}
    {ks' : List Key.CtorKey} (hcov : keyPreimageCovered m origKey ks' = true)
    (hnot : kv' ∉ ks') : m.eraseKey kv' ≠ origKey := by
  unfold keyPreimageCovered at hcov
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hcov
  intro heq
  unfold PolyInstMap.eraseKey at heq
  cases hf : m.clones.find? (·.specKey == kv') with
  | none =>
    rw [hf] at heq
    subst heq
    exact hnot ((contains_eq_true_iff kv' ks').mp hcov.1)
  | some cl =>
    rw [hf] at heq
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (cl.specKey == kv') = true := List.find?_some (p := fun (x : CtorClone) => x.specKey == kv') hf
    have hspecEq : cl.specKey = kv' := beq_iff_eq.mp hbeq
    rcases hcov.2 cl hmem with hne | hin
    · exact hne heq
    · have hin' := (contains_eq_true_iff cl.specKey ks').mp hin
      rw [hspecEq] at hin'
      exact hnot hin'

/-- Find which arm (or default) `evalAlts` selected on `P'`. -/
theorem evalAlts_cases (P' : Program) (k : Nat) (ρ' : Env) (J' : List JEntry)
    (kv' : Key.CtorKey) (d' : Option Code) :
    ∀ {alts' : List Alt} {res : Result Val},
      evalAlts P' k ρ' J' kv' alts' d' = res →
      (∃ b', Alt.mk kv' b' ∈ alts' ∧ b'.size ≤ Code.altsSize alts' ∧
          eval P' k ρ' J' b' = res) ∨
      (kv' ∉ alts'.map Alt.key ∧
        match d' with
        | some c' => eval P' k ρ' J' c' = res
        | none => .stuck = res)
  | [], res, hev => by
    rw [Fir.evalAlts_nil] at hev
    right
    refine ⟨by simp, ?_⟩
    cases d' with
    | none => exact hev
    | some c' => exact hev
  | .mk k' b' :: rest, res, hev => by
    rw [Fir.evalAlts_cons] at hev
    by_cases hk : k' = kv'
    · subst hk
      simp only [↓reduceIte] at hev
      left
      exact ⟨b', List.mem_cons_self .., by simp [Code.altsSize], hev⟩
    · simp only [hk, ↓reduceIte] at hev
      rcases evalAlts_cases P' k ρ' J' kv' d' hev with
        ⟨b0, hmem, hsz, hev0⟩ | ⟨hnot, hd⟩
      · left
        exact ⟨b0, List.mem_cons_of_mem _ hmem,
          by simp only [Code.altsSize]; omega, hev0⟩
      · right
        refine ⟨?_, hd⟩
        simp only [List.map_cons, Alt.key, List.mem_cons, not_or]
        exact ⟨Ne.symm hk, hnot⟩

theorem checkAltsRewrite_mem {m : PolyInstMap} {origFunOf : FunId → Option FunId}
    {alts : List Alt} :
    ∀ {alts' : List Alt} {k' : Key.CtorKey} {b' : Code},
      checkAltsRewrite m origFunOf alts alts' = true →
      Alt.mk k' b' ∈ alts' →
      b' = .trap ∨ ∃ b, findAlt (m.eraseKey k') alts = some b ∧
        checkCodeRewrite m origFunOf b b' = true
  | [], _, _, _, hm => by cases hm
  | .mk k0 b0 :: rest, k', b', hchk, hm => by
    simp only [checkAltsRewrite, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      rcases Bool.or_eq_true _ _ |>.mp hchk.1 with ht | hf
      · left; cases b0 <;> first | rfl | cases ht
      · right
        cases hfa : findAlt (m.eraseKey k0) alts with
        | none => rw [hfa] at hf; cases hf
        | some b => rw [hfa] at hf; exact ⟨b, rfl, hf⟩
    · exact checkAltsRewrite_mem hchk.2 htl

/-- **Core backward simulation on `Fir.eval` and `Fir.evalCall`** (strong induction on
`(k, c'.size + jweight J')`, handling both `.ok` and `.timeout` at the exact same clock `k`!). -/
private theorem eval_and_call_backward_aux {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P') :
    ∀ (k : Nat),
      (∀ (n : Nat) (c c' : Code) (ρ ρ' : Env) (J J' : List JEntry),
        c'.size + jweight J' = n →
        EnvRel plan.instMap ρ ρ' →
        JStackRel plan.instMap plan.origFun? J J' →
        checkCodeRewrite plan.instMap plan.origFun? c c' = true →
        (∀ v', eval P' k ρ' J' c' = .ok v' →
            eval P k ρ J c = .ok (erasePolyVal plan.instMap v')) ∧
        (eval P' k ρ' J' c' = .timeout → eval P k ρ J c = .timeout)) ∧
      (∀ (f' : FunId) (f : FunId) (vs' : List Val),
        plan.origFun? f' = some f →
        (∀ v', evalCall P' k f' vs' = .ok v' →
            evalCall P k f (vs'.map (erasePolyVal plan.instMap)) =
              .ok (erasePolyVal plan.instMap v')) ∧
        (evalCall P' k f' vs' = .timeout →
            evalCall P k f (vs'.map (erasePolyVal plan.instMap)) = .timeout)) := by
  obtain ⟨hchk, hP'eq⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, Bool.and_eq_true] at hchk
  have hm := hchk.1.1
  have hfuns := hchk.1.2
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
    -- First prove the `evalCall` part at clock `k` using `ihk` at `k - 1`.
    have hcallK : ∀ (f' f : FunId) (vs' : List Val),
        plan.origFun? f' = some f →
        (∀ v', evalCall P' k f' vs' = .ok v' →
            evalCall P k f (vs'.map (erasePolyVal plan.instMap)) =
              .ok (erasePolyVal plan.instMap v')) ∧
        (evalCall P' k f' vs' = .timeout →
            evalCall P k f (vs'.map (erasePolyVal plan.instMap)) = .timeout) := by
      intro f' f vs' horig
      constructor
      · intro v' hev
        rw [Fir.evalCall_eq] at hev ⊢
        cases hfd' : P'.fun? f' with
        | none => rw [hfd'] at hev; cases hev
        | some fd' =>
          rw [hfd'] at hev
          rw [hP'eq] at hfd'
          obtain ⟨fs, fd, hgetFs, hfd, hparams, hbody, hcr⟩ :=
            fun?_buildSpecializedProgram hfuns hfd'
          have hfeq : fs.origFun = f := by
            unfold PolyPlan.origFun? at horig
            rw [hgetFs, Option.map_some, Option.some.injEq] at horig
            exact horig
          subst hfeq
          rw [hfd]
          simp only [Result.ofOption, Result.bind_ok, Fir.callFun] at hev ⊢
          split at hev
          · rename_i hlen
            have hlen' : (vs'.map (erasePolyVal plan.instMap)).length = fd.params.length := by
              rw [List.length_map, hlen, hparams]
            simp only [hlen', ↓reduceIte]
            cases k with
            | zero => simp [Sem.later] at hev
            | succ k0 =>
              simp only [Sem.later] at hev ⊢
              rw [hparams, hbody] at hev
              have hEnv0 : EnvRel plan.instMap
                  (bindAll .leaf (fd.params.map (·.1)) (vs'.map (erasePolyVal plan.instMap)))
                  (bindAll .leaf (fd.params.map (·.1)) vs') :=
                EnvRel.bindAll _ vs' (EnvRel.leaf plan.instMap)
              exact ((ihk k0 (Nat.lt_succ_self k0)).1 _ fd.body fs.body _ _ [] [] rfl
                hEnv0 .nil hcr).1 v' hev
          · cases hev
      · intro htmo
        rw [Fir.evalCall_eq] at htmo ⊢
        cases hfd' : P'.fun? f' with
        | none => rw [hfd'] at htmo; cases htmo
        | some fd' =>
          rw [hfd'] at htmo
          rw [hP'eq] at hfd'
          obtain ⟨fs, fd, hgetFs, hfd, hparams, hbody, hcr⟩ :=
            fun?_buildSpecializedProgram hfuns hfd'
          have hfeq : fs.origFun = f := by
            unfold PolyPlan.origFun? at horig
            rw [hgetFs, Option.map_some, Option.some.injEq] at horig
            exact horig
          subst hfeq
          rw [hfd]
          simp only [Result.ofOption, Result.bind_ok, Fir.callFun] at htmo ⊢
          split at htmo
          · rename_i hlen
            have hlen' : (vs'.map (erasePolyVal plan.instMap)).length = fd.params.length := by
              rw [List.length_map, hlen, hparams]
            simp only [hlen', ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k0 =>
              simp only [Sem.later] at htmo ⊢
              rw [hparams, hbody] at htmo
              have hEnv0 : EnvRel plan.instMap
                  (bindAll .leaf (fd.params.map (·.1)) (vs'.map (erasePolyVal plan.instMap)))
                  (bindAll .leaf (fd.params.map (·.1)) vs') :=
                EnvRel.bindAll _ vs' (EnvRel.leaf plan.instMap)
              exact ((ihk k0 (Nat.lt_succ_self k0)).1 _ fd.body fs.body _ _ [] [] rfl
                hEnv0 .nil hcr).2 htmo
          · cases htmo
    -- Now prove the `eval` part at clock `k` by strong induction on `n = c'.size + jweight J'`.
    have hevalK : ∀ (n : Nat) (c c' : Code) (ρ ρ' : Env) (J J' : List JEntry),
        c'.size + jweight J' = n →
        EnvRel plan.instMap ρ ρ' →
        JStackRel plan.instMap plan.origFun? J J' →
        checkCodeRewrite plan.instMap plan.origFun? c c' = true →
        (∀ v', eval P' k ρ' J' c' = .ok v' →
            eval P k ρ J c = .ok (erasePolyVal plan.instMap v')) ∧
        (eval P' k ρ' J' c' = .timeout → eval P k ρ J c = .timeout) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihn =>
        intro c c' ρ ρ' J J' hsz hEnv hJ hcr
        cases c with
        | bind x r cont =>
          cases c' with
          | bind x' r' cont' =>
            simp only [checkCodeRewrite, Bool.and_eq_true, beq_iff_eq] at hcr
            obtain ⟨⟨rfl, hr⟩, hcont⟩ := hcr
            have hszCont : cont'.size + jweight J' < n := by
              simp only [Code.size] at hsz; omega
            have hNonCall : (∀ g gs, r ≠ .call g gs) → (∀ g gs, r' ≠ .call g gs) →
                (∀ v', eval P' k ρ' J' (.bind x r' cont') = .ok v' →
                  eval P k ρ J (.bind x r cont) = .ok (erasePolyVal plan.instMap v')) ∧
                (eval P' k ρ' J' (.bind x r' cont') = .timeout →
                  eval P k ρ J (.bind x r cont) = .timeout) := by
              intro hrNotCall hr'NotCall
              constructor
              · intro v' hev
                rw [Fir.eval_bindRhs (hr := hr'NotCall)] at hev
                rw [Fir.eval_bindRhs (hr := hrNotCall)]
                cases he1 : evalRhs P' ρ' r' with
                | ok w' =>
                  rw [he1] at hev
                  simp only [Result.bind_ok] at hev
                  rw [evalRhs_rel hspec hEnv hr he1, Result.bind_ok]
                  exact (ihn _ hszCont cont cont' _ _ J J' rfl (hEnv.insert x w') hJ hcont).1 v' hev
                | timeout | resource _ | trap | stuck => rw [he1] at hev; cases hev
              · intro htmo
                rw [Fir.eval_bindRhs (hr := hr'NotCall)] at htmo
                rw [Fir.eval_bindRhs (hr := hrNotCall)]
                cases he1 : evalRhs P' ρ' r' with
                | ok w' =>
                  rw [he1] at htmo
                  simp only [Result.bind_ok] at htmo
                  rw [evalRhs_rel hspec hEnv hr he1, Result.bind_ok]
                  exact (ihn _ hszCont cont cont' _ _ J J' rfl (hEnv.insert x w') hJ hcont).2 htmo
                | timeout =>
                  exfalso
                  cases r' with
                  | arg a =>
                    simp only [evalRhs] at he1
                    cases h : a.eval ρ' with
                    | none => rw [h] at he1; cases he1
                    | some _ => rw [h] at he1; cases he1
                  | ctor c as =>
                    simp only [evalRhs] at he1
                    cases h : evalArgs ρ' as with
                    | none => rw [h] at he1; cases he1
                    | some vs => rw [h] at he1; dsimp only at he1; split at he1 <;> cases he1
                  | proj y ck i =>
                    simp only [evalRhs] at he1
                    cases h1 : ρ'.get? y with
                    | none => rw [h1] at he1; cases he1
                    | some v0 =>
                      rw [h1] at he1; dsimp only at he1
                      cases h2 : v0.asCtor P'.known with
                      | none => rw [h2] at he1; cases he1
                      | some p0 =>
                        rw [h2] at he1; dsimp only at he1
                        split at he1
                        · cases h3 : p0.2[i]? with
                          | none => rw [h3] at he1; cases he1
                          | some _ => rw [h3] at he1; cases he1
                        · cases he1
                  | prim op as =>
                    simp only [evalRhs] at he1
                    cases h1 : evalArgs ρ' as with
                    | none => rw [h1] at he1; cases he1
                    | some vs =>
                      rw [h1] at he1; dsimp only at he1
                      unfold Fir.primResult at he1
                      have harrT : ∀ (op' : Lam.Prim), Fir.arrResult (Fir.listCtors P'.ctors P'.known) op' vs ≠ .timeout := by
                        intro op' ht
                        cases op' with
                        | arr aop =>
                          unfold Fir.arrResult at ht
                          exact Src.ArrOp.eval_ne_timeout _ aop vs ht
                        | _ => simp [Fir.arrResult] at ht
                      cases h2 : Fir.natArgs vs with
                      | none => rw [h2] at he1; exact harrT op he1
                      | some ns =>
                        rw [h2] at he1; dsimp only at he1
                        cases h3 : op.sem ns with
                        | none => rw [h3] at he1; exact harrT op he1
                        | some sr =>
                          rw [h3] at he1
                          cases sr with
                          | nat _ => dsimp only at he1; cases he1
                          | bool b =>
                            dsimp only at he1
                            cases h4 : Fir.boolVal P' b with
                            | none => rw [h4] at he1; cases he1
                            | some _ => rw [h4] at he1; cases he1
                  | call _ _ => exact hr'NotCall _ _ rfl
                | resource _ | trap | stuck => rw [he1] at htmo; cases htmo
            cases r with
            | call f as =>
              cases r' with
              | call f' as' =>
                simp only [checkRhsRewrite, Bool.and_eq_true, beq_iff_eq] at hr
                obtain ⟨rfl, hforig⟩ := hr
                constructor
                · intro v' hev
                  rw [Fir.eval_bindCall] at hev ⊢
                  cases has : evalArgs ρ' as with
                  | none => rw [has] at hev; cases hev
                  | some vs' =>
                    rw [has] at hev
                    rw [evalArgs_rel hEnv has]
                    simp only [Result.ofOption, Result.bind_ok] at hev ⊢
                    cases hc1 : evalCall P' k f' vs' with
                    | ok w' =>
                      rw [hc1] at hev
                      simp only [Result.bind_ok] at hev
                      rw [(hcallK f' f vs' hforig).1 w' hc1, Result.bind_ok]
                      exact (ihn _ hszCont cont cont' _ _ J J' rfl (hEnv.insert x w') hJ hcont).1 v' hev
                    | timeout | resource _ | trap | stuck => rw [hc1] at hev; cases hev
                · intro htmo
                  rw [Fir.eval_bindCall] at htmo ⊢
                  cases has : evalArgs ρ' as with
                  | none => rw [has] at htmo; cases htmo
                  | some vs' =>
                    rw [has] at htmo
                    rw [evalArgs_rel hEnv has]
                    simp only [Result.ofOption, Result.bind_ok] at htmo ⊢
                    cases hc1 : evalCall P' k f' vs' with
                    | ok w' =>
                      rw [hc1] at htmo
                      simp only [Result.bind_ok] at htmo
                      rw [(hcallK f' f vs' hforig).1 w' hc1, Result.bind_ok]
                      exact (ihn _ hszCont cont cont' _ _ J J' rfl (hEnv.insert x w') hJ hcont).2 htmo
                    | timeout =>
                      rw [(hcallK f' f vs' hforig).2 hc1]; rfl
                    | resource _ | trap | stuck => rw [hc1] at htmo; cases htmo
              | _ => simp [checkRhsRewrite] at hr
            | arg a =>
              exact hNonCall (fun _ _ h => by cases h)
                (fun g gs h => by subst h; simp [checkRhsRewrite] at hr)
            | ctor c as =>
              exact hNonCall (fun _ _ h => by cases h)
                (fun g gs h => by subst h; simp [checkRhsRewrite] at hr)
            | proj y ck i =>
              exact hNonCall (fun _ _ h => by cases h)
                (fun g gs h => by subst h; simp [checkRhsRewrite] at hr)
            | prim op as =>
              exact hNonCall (fun _ _ h => by cases h)
                (fun g gs h => by subst h; simp [checkRhsRewrite] at hr)
          | _ => simp [checkCodeRewrite] at hcr
        | jp j ps isRec b cont =>
          cases c' with
          | jp j' ps' isRec' b' cont' =>
            simp only [checkCodeRewrite, Bool.and_eq_true, beq_iff_eq] at hcr
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hcont⟩ := hcr
            let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec }
            let e' : JEntry := { id := j, charged := false, env := ρ', params := ps, body := b', isRec }
            have hJ' : JStackRel plan.instMap plan.origFun? (e :: J) (e' :: J') :=
              .cons ⟨rfl, rfl, rfl, rfl, hEnv, hb⟩ hJ
            have hszNext : cont'.size + jweight (e' :: J') < n := by
              simp only [Code.size] at hsz
              simp only [e', jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
              omega
            constructor
            · intro v' hev
              rw [Fir.eval_jp] at hev ⊢
              exact (ihn _ hszNext cont cont' ρ ρ' (e :: J) (e' :: J') rfl hEnv hJ' hcont).1 v' hev
            · intro htmo
              rw [Fir.eval_jp] at htmo ⊢
              exact (ihn _ hszNext cont cont' ρ ρ' (e :: J) (e' :: J') rfl hEnv hJ' hcont).2 htmo
          | _ => simp [checkCodeRewrite] at hcr
        | jmp j as =>
          cases c' with
          | jmp j' as' =>
            simp only [checkCodeRewrite, Bool.and_eq_true, beq_iff_eq] at hcr
            obtain ⟨rfl, rfl⟩ := hcr
            constructor
            · intro v' hev
              rw [Fir.eval_jmp] at hev ⊢
              cases hlook : lookupJ j J' with
              | none => rw [hlook] at hev; cases hev
              | some p' =>
                obtain ⟨e', rest'⟩ := p'
                rw [hlook] at hev
                cases has : evalArgs ρ' as with
                | none => rw [has] at hev; cases hev
                | some vs' =>
                  rw [has] at hev
                  obtain ⟨e, rest, hlook0, heRel, hrestRel⟩ := lookupJ_rel hJ hlook
                  rw [hlook0, evalArgs_rel hEnv has]
                  simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo] at hev ⊢
                  split at hev
                  · rename_i hlen
                    have hlen' : (vs'.map (erasePolyVal plan.instMap)).length = e.params.length := by
                      rw [List.length_map, hlen, heRel.2.2.1]
                    simp only [hlen', ↓reduceIte]
                    rw [heRel.2.1]
                    have hEnvNext : EnvRel plan.instMap
                        (bindAll e.env e.params (vs'.map (erasePolyVal plan.instMap)))
                        (bindAll e'.env e'.params vs') := by
                      rw [heRel.2.2.1]
                      exact EnvRel.bindAll e'.params vs' heRel.2.2.2.2.1
                    have hJNext := heRel.after hrestRel
                    cases hc : e'.charged with
                    | true =>
                      simp only [hc, ↓reduceIte] at hev ⊢
                      cases k with
                      | zero => simp [Sem.later] at hev
                      | succ k0 =>
                        simp only [Sem.later] at hev ⊢
                        exact ((ihk k0 (Nat.lt_succ_self k0)).1 _ e.body e'.body _ _
                          (e.after rest) (e'.after rest') rfl hEnvNext hJNext heRel.2.2.2.2.2).1 v' hev
                    | false =>
                      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                      have hszNext : e'.body.size + jweight (e'.after rest') < n := by
                        have hw := Fir.lookupJ_weight j hlook
                        rw [JEntry.jweight_after]
                        simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
                        simp only [Code.size] at hsz
                        omega
                      exact (ihn _ hszNext e.body e'.body _ _ (e.after rest) (e'.after rest') rfl
                        hEnvNext hJNext heRel.2.2.2.2.2).1 v' hev
                  · cases hev
            · intro htmo
              rw [Fir.eval_jmp] at htmo ⊢
              cases hlook : lookupJ j J' with
              | none => rw [hlook] at htmo; cases htmo
              | some p' =>
                obtain ⟨e', rest'⟩ := p'
                rw [hlook] at htmo
                cases has : evalArgs ρ' as with
                | none => rw [has] at htmo; cases htmo
                | some vs' =>
                  rw [has] at htmo
                  obtain ⟨e, rest, hlook0, heRel, hrestRel⟩ := lookupJ_rel hJ hlook
                  rw [hlook0, evalArgs_rel hEnv has]
                  simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo] at htmo ⊢
                  split at htmo
                  · rename_i hlen
                    have hlen' : (vs'.map (erasePolyVal plan.instMap)).length = e.params.length := by
                      rw [List.length_map, hlen, heRel.2.2.1]
                    simp only [hlen', ↓reduceIte]
                    rw [heRel.2.1]
                    have hEnvNext : EnvRel plan.instMap
                        (bindAll e.env e.params (vs'.map (erasePolyVal plan.instMap)))
                        (bindAll e'.env e'.params vs') := by
                      rw [heRel.2.2.1]
                      exact EnvRel.bindAll e'.params vs' heRel.2.2.2.2.1
                    have hJNext := heRel.after hrestRel
                    cases hc : e'.charged with
                    | true =>
                      simp only [hc, ↓reduceIte] at htmo ⊢
                      cases k with
                      | zero => rfl
                      | succ k0 =>
                        simp only [Sem.later] at htmo ⊢
                        exact ((ihk k0 (Nat.lt_succ_self k0)).1 _ e.body e'.body _ _
                          (e.after rest) (e'.after rest') rfl hEnvNext hJNext heRel.2.2.2.2.2).2 htmo
                    | false =>
                      simp only [hc, Bool.false_eq_true, ↓reduceIte] at htmo ⊢
                      have hszNext : e'.body.size + jweight (e'.after rest') < n := by
                        have hw := Fir.lookupJ_weight j hlook
                        rw [JEntry.jweight_after]
                        simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
                        simp only [Code.size] at hsz
                        omega
                      exact (ihn _ hszNext e.body e'.body _ _ (e.after rest) (e'.after rest') rfl
                        hEnvNext hJNext heRel.2.2.2.2.2).2 htmo
                  · cases htmo
          | _ => simp [checkCodeRewrite] at hcr
        | case x alts d =>
          cases c' with
          | case x' alts' d' =>
            simp only [checkCodeRewrite, Bool.and_eq_true, beq_iff_eq] at hcr
            obtain ⟨⟨⟨⟨rfl, hndAlts⟩, hAltsChk⟩, hOptChk⟩, hCov⟩ := hcr
            have hnd : (alts.map Alt.key).Nodup := nodup_of_allDistinct hndAlts
            have hStep : ∀ (res : Result Val), (res ≠ .trap ∧ res ≠ .stuck) →
                (∀ (b b' : Code), b'.size + jweight J' < n →
                  checkCodeRewrite plan.instMap plan.origFun? b b' = true →
                  eval P' k ρ' J' b' = res →
                  ∃ res0, eval P k ρ J b = res0 ∧
                    (∀ v', res = .ok v' → res0 = .ok (erasePolyVal plan.instMap v')) ∧
                    (res = .timeout → res0 = .timeout)) →
                eval P' k ρ' J' (.case x alts' d') = res →
                ∃ res0, eval P k ρ J (.case x alts d) = res0 ∧
                  (∀ v', res = .ok v' → res0 = .ok (erasePolyVal plan.instMap v')) ∧
                  (res = .timeout → res0 = .timeout) := by
              intro res hne hsub hev
              rw [Fir.eval_case] at hev ⊢
              cases hx : ρ'.get? x with
              | none => rw [hx] at hev; exact False.elim (hne.2 hev.symm)
              | some xv' =>
                rw [hx] at hev
                rw [hEnv x, hx]
                simp only [Option.map_some, Result.ofOption, Result.bind_ok] at hev ⊢
                cases hac : xv'.asCtor P.known with
                | none =>
                  have hkn : P'.known = P.known := by rw [hP'eq]; rfl
                  rw [hkn, hac] at hev
                  exact False.elim (hne.2 hev.symm)
                | some p =>
                  obtain ⟨kv', fs'⟩ := p
                  have hkn : P'.known = P.known := by rw [hP'eq]; rfl
                  rw [hkn, hac] at hev
                  rw [asCtor_rel hm hac]
                  dsimp only at hev ⊢
                  rcases evalAlts_cases P' k ρ' J' kv' d' hev with
                    ⟨b', hmem', hszB', hevB'⟩ | ⟨hnot', hdEv⟩
                  · rcases checkAltsRewrite_mem hAltsChk hmem' with rfl | ⟨b, hfind, hcrB⟩
                    · rw [Fir.eval_trap] at hevB'
                      exact False.elim (hne.1 hevB'.symm)
                    · rw [evalAlts_of_findAlt_nodup P k ρ J d hnd hfind]
                      have hlt : b'.size + jweight J' < n := by
                        simp only [Code.size] at hsz; omega
                      exact hsub b b' hlt hcrB hevB'
                  · cases d' with
                    | none => exact False.elim (hne.2 hdEv.symm)
                    | some cd' =>
                      cases d with
                      | none => simp [checkOptRewrite] at hOptChk
                      | some cd =>
                        simp only [checkOptRewrite] at hOptChk
                        have hnotOrig : plan.instMap.eraseKey kv' ∉ alts.map Alt.key := by
                          intro hmemOrig
                          have hc := List.all_eq_true.mp hCov (plan.instMap.eraseKey kv') hmemOrig
                          exact eraseKey_ne_of_covered hc hnot' rfl
                        rw [evalAlts_of_not_mem P k ρ J (some cd) hnotOrig]
                        have hlt : cd'.size + jweight J' < n := by
                          simp only [Code.size, Code.optSize] at hsz; omega
                        exact hsub cd cd' hlt hOptChk hdEv
            constructor
            · intro v' hev
              obtain ⟨res0, hev0, hok, _⟩ := hStep (.ok v') ⟨by simp, by simp⟩
                (fun b b' hlt hcrB hevB =>
                  ⟨_, (ihn _ hlt b b' ρ ρ' J J' rfl hEnv hJ hcrB).1 v' hevB,
                    (fun _ he => by cases he; rfl), (fun h => by cases h)⟩) hev
              rw [hev0, hok v' rfl]
            · intro htmo
              obtain ⟨res0, hev0, _, ht⟩ := hStep .timeout ⟨by simp, by simp⟩
                (fun b b' hlt hcrB hevB =>
                  ⟨_, (ihn _ hlt b b' ρ ρ' J J' rfl hEnv hJ hcrB).2 hevB,
                    (fun _ h => by cases h), (fun _ => rfl)⟩) htmo
              rw [hev0, ht rfl]
          | _ => simp [checkCodeRewrite] at hcr
        | ret a =>
          cases c' with
          | ret a' =>
            simp only [checkCodeRewrite, beq_iff_eq] at hcr
            subst hcr
            constructor
            · intro v' hev
              rw [Fir.eval_ret] at hev ⊢
              cases ha : a.eval ρ' with
              | none => rw [ha] at hev; cases hev
              | some w' =>
                rw [ha] at hev
                simp only [Result.ofOption, Result.ok.injEq] at hev
                subst hev
                rw [arg_eval_rel hEnv ha]; rfl
            · intro htmo
              rw [Fir.eval_ret] at htmo
              cases ha : a.eval ρ' with
              | none => rw [ha] at htmo; cases htmo
              | some _ => rw [ha] at htmo; cases htmo
          | _ => simp [checkCodeRewrite] at hcr
        | tcall f as =>
          cases c' with
          | tcall f' as' =>
            simp only [checkCodeRewrite, Bool.and_eq_true, beq_iff_eq] at hcr
            obtain ⟨rfl, hforig⟩ := hcr
            constructor
            · intro v' hev
              rw [Fir.eval_tcall] at hev ⊢
              cases has : evalArgs ρ' as with
              | none => rw [has] at hev; cases hev
              | some vs' =>
                rw [has] at hev
                rw [evalArgs_rel hEnv has]
                simp only [Result.ofOption, Result.bind_ok] at hev ⊢
                exact (hcallK f' f vs' hforig).1 v' hev
            · intro htmo
              rw [Fir.eval_tcall] at htmo ⊢
              cases has : evalArgs ρ' as with
              | none => rw [has] at htmo; cases htmo
              | some vs' =>
                rw [has] at htmo
                rw [evalArgs_rel hEnv has]
                simp only [Result.ofOption, Result.bind_ok] at htmo ⊢
                exact (hcallK f' f vs' hforig).2 htmo
          | _ => simp [checkCodeRewrite] at hcr
        | trap =>
          cases c' with
          | trap =>
            constructor
            · intro v' hev; rw [Fir.eval_trap] at hev; cases hev
            · intro htmo; rw [Fir.eval_trap] at htmo; cases htmo
          | _ => simp [checkCodeRewrite] at hcr
    exact ⟨hevalK, hcallK⟩

/-- **Headline Backward Simulation (`specializeFir_eval_backward`)**:
Running `Fir.run` on the polyvariantly specialized program `P'` produces `.ok v'` only if
`Fir.run` on the original program `P` produces `.ok (erasePolyVal plan.instMap v')` at the
exact same clock `k`. Unconditional (no `ShapeCert` required). -/
theorem specializeFir_eval_backward {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {k : Nat} {f' f : FunId} (horig : plan.origFun? f' = some f)
    {vs' : List Val} {v' : Val}
    (hrun : Fir.run P' k f' vs' = .ok v') :
    Fir.run P k f (vs'.map (erasePolyVal plan.instMap)) =
      .ok (erasePolyVal plan.instMap v') :=
  ((eval_and_call_backward_aux hspec k).2 f' f vs' horig).1 v' hrun

/-- **Timeout Preservation (`specializeFir_eval_timeout`)**:
Any timeout at clock `k` in `P'` is a timeout at the exact same clock `k` in `P`. -/
theorem specializeFir_eval_timeout {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {k : Nat} {f' f : FunId} (horig : plan.origFun? f' = some f)
    {vs' : List Val}
    (htmo : Fir.run P' k f' vs' = .timeout) :
    Fir.run P k f (vs'.map (erasePolyVal plan.instMap)) = .timeout :=
  ((eval_and_call_backward_aux hspec k).2 f' f vs' horig).2 htmo

/-- **Export-Level Backward Simulation (`specializeFir_export_backward`)**:
For any export index `i` (`P.exports[i]? = some f` and `P'.exports[i]? = some f'`) on
`Nat` literal inputs, `Fir.run P' k f' lits = .ok v'` implies
`Fir.run P k f lits = .ok (erasePolyVal plan.instMap v')`. -/
theorem specializeFir_export_backward {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {i : Nat} {f f' : FunId}
    (hexp : P.exports[i]? = some f)
    (hexp' : P'.exports[i]? = some f')
    {k : Nat} {ns : List Nat} {v' : Val}
    (hrun : Fir.run P' k f' (ns.map fun n => .lit (.nat n)) = .ok v') :
    Fir.run P k f (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal plan.instMap v') := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, checkExports, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hmemZip : (f, f') ∈ P.exports.zip plan.exports :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hexp, hexp'⟩)
  have hpair := hchk.2.2 (f, f') hmemZip
  simp only [decide_eq_true_eq] at hpair
  have hback := specializeFir_eval_backward hspec hpair.2 hrun
  rwa [erasePolyVal_map_natLits] at hback

/-- **Semantic Equivalence on Successful Specialized Runs (`specializeFir_eval_equiv`)**:
Whenever `Fir.run P' k f' vs' = .ok v'`, the original program `P` evaluates to `.ok v` at
clock `k` if and only if `v = erasePolyVal plan.instMap v'`. -/
theorem specializeFir_eval_equiv {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P')
    {k : Nat} {f' f : FunId} (horig : plan.origFun? f' = some f)
    {vs' : List Val} {v' : Val}
    (hrun : Fir.run P' k f' vs' = .ok v') (v : Val) :
    Fir.run P k f (vs'.map (erasePolyVal plan.instMap)) = .ok v ↔
      v = erasePolyVal plan.instMap v' := by
  rw [specializeFir_eval_backward hspec horig hrun]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

/-- Export-index mapping lemma: `P.exports[i]? = some f` implies `P'.exports[i]? = some f'`
with `plan.origFun? f' = some f` and `f' < P'.size`. -/
theorem specializeFir_export_exists {P P' : Program} {plan : PolyPlan}
    (hspec : specializeFir P plan = .ok P') {i : Nat} {f : FunId}
    (hexp : P.exports[i]? = some f) :
    ∃ f', P'.exports[i]? = some f' ∧ f' < P'.size ∧ plan.origFun? f' = some f := by
  obtain ⟨hchk, rfl⟩ := (specializeFir_ok_iff P plan P').mp hspec
  simp only [checkPolyPlan, checkExports, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hi : i < plan.exports.length := by
    rw [hchk.2.1]; exact (List.getElem?_eq_some_iff.mp hexp).1
  let f' : FunId := plan.exports[i]
  have hexp' : plan.exports[i]? = some f' := List.getElem?_eq_getElem hi
  have hmemZip : (f, f') ∈ P.exports.zip plan.exports :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hexp, hexp'⟩)
  have hpair := hchk.2.2 (f, f') hmemZip
  simp only [decide_eq_true_eq] at hpair
  exact ⟨f', hexp', hpair.1, hpair.2⟩

/-- Erasure preserves `Nat` literal observations identically. -/
theorem obsV_erasePolyVal_nat (m : PolyInstMap) (n : Nat) :
    Fir.obsV (erasePolyVal m (.lit (.nat n))) = some (.nat n) := rfl

/-! ## Section 6: Untrusted Polyvariant Plan Producer (`inferPolyPlan`, `inferPolyPlanWith`)

Nothing in this section is trusted: every produced `PolyPlan` is verified by
`checkPolyPlan` (falling back to `PolyPlan.identity P` if ever rejected). -/

section Producer

/-- Compute the maximum `Src.CId` occurring in `P.ctors`. -/
private def maxCtorCId (P : Program) : Nat :=
  P.ctors.foldl (init := 0) fun acc e =>
    match e.key with
    | .src c => max acc c
    | _ => acc

/-! Collect all pairs of `.src` keys appearing in the same `.case` expression of `c`. -/
mutual

private def caseGroupsCode : Code → List (List Src.CId) → List (List Src.CId)
  | .bind _ _ k, acc => caseGroupsCode k acc
  | .jp _ _ _ b k, acc => caseGroupsCode k (caseGroupsCode b acc)
  | .case _ alts d, acc =>
    let ks := alts.filterMap fun a => match a.key with | .src c => some c | _ => none
    let acc1 := if ks.isEmpty then acc else ks :: acc
    caseGroupsOpt d (caseGroupsAlts alts acc1)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

private def caseGroupsAlts : List Alt → List (List Src.CId) → List (List Src.CId)
  | [], acc => acc
  | .mk _ b :: rest, acc => caseGroupsAlts rest (caseGroupsCode b acc)

private def caseGroupsOpt : Option Code → List (List Src.CId) → List (List Src.CId)
  | none, acc => acc
  | some c, acc => caseGroupsCode c acc

end

/-- Merge overlapping constructor groups into disjoint inductive equivalence classes. -/
private def mergeGroup (g : List Src.CId) : List (List Src.CId) → List (List Src.CId)
  | [] => [g]
  | h :: rest =>
    if g.any (fun c => h.contains c) then
      let merged := g.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) h
      mergeGroup merged rest
    else h :: mergeGroup g rest

/-- Infer a conservative `indOf : Src.CId → Option Src.CId` directly from a `Fir.Program`
when no `Src.Program` is available (grouping constructors that co-occur in `case` expressions). -/
def inferIndOf (P : Program) : Src.CId → Option Src.CId :=
  let raw := P.funList.foldl (init := []) fun acc (_, fd) => caseGroupsCode fd.body acc
  let merged := raw.foldl (init := []) fun gs g => mergeGroup g gs
  let allSrcs := P.ctors.filterMap fun e =>
    match e.key with
    | .src c => if isPinnedKey P.known e.key then none else some c
    | _ => none
  let full := allSrcs.foldl (init := merged) fun gs c =>
    if gs.any (·.contains c) then gs else gs ++ [[c]]
  fun c =>
    match full.find? (·.contains c) with
    | some (rep :: _) => some rep
    | _ => none

/-- Constructor family group for polyvariant specialization. -/
private structure IndGroup where
  ind : Src.CId
  ctors : List Lam.CtorInfo
  deriving Inhabited

/-- Group all non-pinned, non-enum `.src` constructors of `P` by their inductive ID. -/
private def dataGroups (P : Program) (indOf : Src.CId → Option Src.CId) : List IndGroup :=
  let rec add (ind : Src.CId) (e : Lam.CtorInfo) : List IndGroup → List IndGroup
    | [] => [{ ind, ctors := [e] }]
    | g :: rest =>
      if g.ind == ind then
        (if g.ctors.any (·.key == e.key) then g else { g with ctors := g.ctors ++ [e] }) :: rest
      else g :: add ind e rest
  let all := P.ctors.foldl (init := ([] : List IndGroup)) fun gs e =>
    match e.key with
    | .src c =>
      if isPinnedKey P.known e.key then gs
      else match indOf c with
        | some ind => add ind e gs
        | none => gs
    | _ => gs
  -- Only inductives with at least one field-bearing constructor can collapse fields to `.any`.
  all.filter fun g => !g.ctors.all (·.arity == 0)

/-- Lookup which `IndGroup` a key belongs to. -/
private def findGroup (gs : List IndGroup) (k : Key.CtorKey) : Option IndGroup :=
  gs.find? fun g => g.ctors.any (·.key == k)

/-- State of the untrusted polyvariant specializer. -/
private structure InfState where
  /-- Next fresh constructor `CId`. -/
  nextCId : Nat
  /-- Next fresh specialized inductive `CId`. -/
  nextInd : Nat
  /-- Next fresh `instId` per inductive. -/
  nextInst : Nat := 1
  /-- Registered concrete container instantiations:
  `(ind, sig, instId, specInd, ctorMap)` where `sig` is the list of `(origKey, fieldTags)`
  for all field-bearing constructors, and `ctorMap` maps each `origKey ↦ specKey`. -/
  insts : List (Src.CId × List (Key.CtorKey × List PolyRepTag) × Nat × Src.CId ×
    List (Key.CtorKey × Key.CtorKey)) := []
  /-- Registered constructor clones for `PolyInstMap`. -/
  clones : List CtorClone := []
  /-- Registered function clones: `(origFun, paramTags, newFunId, instId)`. -/
  funClones : List (FunId × List PolyRepTag × FunId × Nat) := []
  /-- Inferred return tag for each function clone `newFunId`. -/
  funRets : Src.NatMap PolyRepTag := .leaf
  deriving Inhabited

/-- Join two coarse `PolyRepTag`s. -/
private def joinTag : PolyRepTag → PolyRepTag → PolyRepTag
  | .unknown, t => t
  | t, .unknown => t
  | a, b => if a == b then a else .any

/-- Lookup or allocate a specialized container instantiation `(ind, sig)` in `InfState`.
Returns `(instId, updatedState)`. -/
private def internInst (g : IndGroup) (sig : List (Key.CtorKey × List PolyRepTag))
    (st : InfState) : Nat × InfState :=
  match st.insts.find? fun e => e.1 == g.ind && e.2.1 == sig with
  | some e => (e.2.2.1, st)
  | none =>
    let instId := st.nextInst
    let specInd := st.nextInd
    let (ctorMap, newClones, nextCId') :=
      g.ctors.foldl (init := ([], [], st.nextCId)) fun (cm, cls, cid) ci =>
        let sk := Key.CtorKey.src cid
        let ftags := (sig.find? (·.1 == ci.key)).map (·.2) |>.getD []
        let cl : CtorClone :=
          { poly := { orig := ci.key, instId, fieldTags := ftags }
            specKey := sk
            specInd }
        (cm ++ [(ci.key, sk)], cls ++ [cl], cid + 1)
    let entry := (g.ind, sig, instId, specInd, ctorMap)
    (instId,
      { st with
        nextCId := nextCId'
        nextInd := specInd + 1
        nextInst := instId + 1
        insts := st.insts ++ [entry]
        clones := st.clones ++ newClones })

/-- Lookup the specialized key for `(origKey, instId)` in `st.insts`. -/
private def specKeyFor (st : InfState) (ind : Src.CId) (instId : Nat)
    (origKey : Key.CtorKey) : Key.CtorKey :=
  match st.insts.find? fun e => e.1 == ind && e.2.2.1 == instId with
  | some e => (e.2.2.2.2.find? (·.1 == origKey)).map (·.2) |>.getD origKey
  | none => origKey

/-- Lookup field tags for `(ind, instId, origKey)` in `st.insts`. -/
private def fieldTagsFor (st : InfState) (ind : Src.CId) (instId : Nat)
    (origKey : Key.CtorKey) : List PolyRepTag :=
  match st.insts.find? fun e => e.1 == ind && e.2.2.1 == instId with
  | some e => (e.2.1.find? (·.1 == origKey)).map (·.2) |>.getD []
  | none => []

/-- Lookup or allocate a function clone `(origFun, paramTags)` in `InfState`. -/
private def internFun (origFun : FunId) (paramTags : List PolyRepTag)
    (st : InfState) : FunId × InfState :=
  match st.funClones.find? fun e => e.1 == origFun && e.2.1 == paramTags with
  | some e => (e.2.2.1, st)
  | none =>
    let newId := st.funClones.length
    let count := (st.funClones.filter fun e => e.1 == origFun).length
    let st' := { st with funClones := st.funClones ++ [(origFun, paramTags, newId, count)] }
    (newId, st')

/-- Coarse tag of an `Arg` under `vm`. -/
private def argTag (vm : Src.NatMap PolyRepTag) : Arg → PolyRepTag
  | .var x => vm.getD x .unknown
  | .lit (.nat _) => .nat
  | .lit (.str _) => .any
  | .erased => .irr

/-- Coarse tag of a primitive result. -/
private def primTag (P : Program) (indOf : Src.CId → Option Src.CId) : Lam.Prim → PolyRepTag
  | .word w op => .word (op.resultWidth w)
  | .natBeq | .natBle | .natBlt =>
    match P.known.boolTrue with
    | some (.src c) => match indOf c with | some ind => .enum ind | none => .any
    | _ => .any
  | .arr _ => .any
  | _ => .nat

/-- Local analysis state for one function clone: variable tags, join-point parameter tags,
and return tag. -/
private structure LocalSt where
  vm : Src.NatMap PolyRepTag := .leaf
  jps : Src.NatMap (List PolyRepTag) := .leaf
  ret : PolyRepTag := .unknown
  /-- For variables bound to nullary constructors of a data inductive (`Option.none`,
  `List.nil`), record `(var, ind)` so backward propagation from `ret`/`jmp`/`call`
  resolves their concrete `instId`. -/
  nullaryPending : List (Var × Src.CId) := []
  deriving Inhabited

private def updateVarTag (vm : Src.NatMap PolyRepTag) (x : Var) (t : PolyRepTag) :
    Src.NatMap PolyRepTag :=
  vm.insert x (joinTag (vm.getD x .unknown) t)

private def mergeTagList : List PolyRepTag → List PolyRepTag → List PolyRepTag
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => joinTag a b :: mergeTagList as bs

mutual

/-- Forward abstract pass over a function body to discover container instantiations
and callee signatures. -/
private def analyzeCode (P : Program) (indOf : Src.CId → Option Src.CId)
    (gs : List IndGroup) (fuel : Nat) :
    Code → LocalSt → InfState → LocalSt × InfState
  | .bind x r k, ls, st =>
    let (tag, ls1, st1) := match r with
      | .arg a => (argTag ls.vm a, ls, st)
      | .ctor c as =>
        match findGroup gs c.key with
        | some g =>
          if as.isEmpty then
            -- Nullary constructor of a data inductive (e.g. `Option.none`, `List.nil`):
            -- keep any already-propagated `.inst g.ind _` tag, otherwise record pending!
            match ls.vm.get? x with
            | some (.inst ind iid) =>
              if ind == g.ind then (.inst ind iid, ls, st)
              else (.unknown, { ls with nullaryPending := (x, g.ind) :: ls.nullaryPending }, st)
            | _ => (.unknown, { ls with nullaryPending := (x, g.ind) :: ls.nullaryPending }, st)
          else
            -- Normalize self-recursive fields (including pending `List.nil` of the same inductive)
            -- to `.self g.ind` so recursive lists unify `cons h nil` and `cons h (cons h' nil)`.
            let atags : List PolyRepTag := as.map fun (a : Arg) =>
              match a with
              | .var v =>
                if ls.nullaryPending.any (fun p => p.1 == v && p.2 == g.ind) then
                  PolyRepTag.self g.ind
                else
                  match argTag ls.vm a with
                  | .inst ind' _ => if ind' == g.ind then .self g.ind else argTag ls.vm a
                  | t => t
              | _ => argTag ls.vm a
            if atags.any (· == PolyRepTag.unknown) then (.unknown, ls, st)
            else
              let sig := [(c.key, atags)]
              let (iid, st') := internInst g sig st
              -- Back-propagate `.inst g.ind iid` to any pending nullary arg of `g.ind` (e.g. `nil`)!
              let vm' := as.foldl (init := ls.vm) fun (vm : Src.NatMap PolyRepTag) (a : Arg) =>
                match a with
                | .var v =>
                  if ls.nullaryPending.any (fun p => p.1 == v && p.2 == g.ind) then
                    vm.insert v (.inst g.ind iid)
                  else vm
                | _ => vm
              (.inst g.ind iid, { ls with vm := vm' }, st')
        | none =>
          match c.key with
          | .src cid =>
            match indOf cid with
            | some ind => if as.isEmpty then (.enum ind, ls, st) else (.any, ls, st)
            | none => (.any, ls, st)
          | _ => (.any, ls, st)
      | .proj y c i =>
        match ls.vm.get? y with
        | some (.inst ind iid) =>
          let ftags := fieldTagsFor st ind iid c
          let ft : PolyRepTag := match ftags.getD i PolyRepTag.any with
            | .self ind' => if ind' == ind then PolyRepTag.inst ind iid else PolyRepTag.any
            | t => t
          (ft, ls, st)
        | some .nat => if P.known.natSucc == some c && i == 0 then (.nat, ls, st) else (.any, ls, st)
        | some (.word w) => if P.known.natSucc == some c && i == 0 then (.word w, ls, st) else (.any, ls, st)
        | _ => (.unknown, ls, st)
      | .prim op _ => (primTag P indOf op, ls, st)
      | .call g as =>
        let ptags := as.map (argTag ls.vm)
        if ptags.any (· == PolyRepTag.unknown) then (.unknown, ls, st)
        else
          let (gid, st') := internFun g ptags st
          (st'.funRets.getD gid .unknown, ls, st')
    let ls2 := { ls1 with vm := updateVarTag ls1.vm x tag }
    analyzeCode P indOf gs fuel k ls2 st1
  | .jp j ps _ b k, ls, st =>
    let jtags := ls.jps.getD j (List.replicate ps.length .unknown)
    let vmB := (ps.zip jtags).foldl (fun m (p, t) => updateVarTag m p t) ls.vm
    let (lsB, st1) := analyzeCode P indOf gs fuel b { ls with vm := vmB } st
    analyzeCode P indOf gs fuel k lsB st1
  | .jmp j as, ls, st =>
    let atags := as.map (argTag ls.vm)
    let cur := ls.jps.getD j (List.replicate as.length .unknown)
    let merged := mergeTagList cur atags
    -- Back-propagate merged join parameter tags to any pending nullary arg variables!
    let vm' := (as.zip merged).foldl (init := ls.vm) fun vm (a, t) =>
      match a, t with
      | .var v, .inst ind iid =>
        if ls.nullaryPending.any (fun p => p.1 == v && p.2 == ind) then
          vm.insert v (.inst ind iid)
        else vm
      | _, _ => vm
    ({ ls with vm := vm', jps := ls.jps.insert j merged }, st)
  | .case _ alts d, ls, st =>
    let (ls1, st1) := analyzeAlts P indOf gs fuel alts ls st
    analyzeOpt P indOf gs fuel d ls1 st1
  | .ret a, ls, st =>
    let t := argTag ls.vm a
    let r' := joinTag ls.ret t
    let vm' := match a, r' with
      | .var v, .inst ind iid =>
        if ls.nullaryPending.any (fun p => p.1 == v && p.2 == ind) then
          ls.vm.insert v (.inst ind iid)
        else ls.vm
      | _, _ => ls.vm
    ({ ls with vm := vm', ret := r' }, st)
  | .tcall g as, ls, st =>
    let ptags := as.map (argTag ls.vm)
    if ptags.any (· == .unknown) then (ls, st)
    else
      let (gid, st') := internFun g ptags st
      let rt := st'.funRets.getD gid .unknown
      ({ ls with ret := joinTag ls.ret rt }, st')
  | .trap, ls, st => (ls, st)

private def analyzeAlts (P : Program) (indOf : Src.CId → Option Src.CId)
    (gs : List IndGroup) (fuel : Nat) :
    List Alt → LocalSt → InfState → LocalSt × InfState
  | [], ls, st => (ls, st)
  | .mk _ b :: rest, ls, st =>
    let (ls1, st1) := analyzeCode P indOf gs fuel b ls st
    analyzeAlts P indOf gs fuel rest ls1 st1

private def analyzeOpt (P : Program) (indOf : Src.CId → Option Src.CId)
    (gs : List IndGroup) (fuel : Nat) :
    Option Code → LocalSt → InfState → LocalSt × InfState
  | none, ls, st => (ls, st)
  | some c, ls, st => analyzeCode P indOf gs fuel c ls st

end

/-- Check whether `origInd` has ≥ 2 distinct instantiations in `st.insts` (or is referenced
by any instantiated container). We specialize every inductive with ≥ 1 concrete instantiation
whose `insts` count is ≥ 2, OR any inductive participating in a multi-instantiation graph.
Even simpler: cloning ALL discovered instantiations in `st.insts` guarantees every container
gets a monomorphic `DataDecl` while preserving exact `tag`/`arity`! -/
private def resolvePending (ls : LocalSt) (st : InfState) : Src.NatMap PolyRepTag :=
  ls.nullaryPending.foldl (init := ls.vm) fun vm (v, ind) =>
    match vm.get? v with
    | some (.inst ind' _) => if ind' == ind then vm else vm
    | _ =>
      -- Try the function's return tag if it has the same inductive, else first inst of `ind`.
      match ls.ret with
      | .inst rind riid =>
        if rind == ind then vm.insert v (.inst rind riid)
        else match st.insts.find? (·.1 == ind) with
          | some e => vm.insert v (.inst ind e.2.2.1)
          | none => vm
      | _ =>
        match st.insts.find? (·.1 == ind) with
        | some e => vm.insert v (.inst ind e.2.2.1)
        | none => vm

/-- Rewrite a `Rhs` using inferred local tags `vm` and finalized `st`. -/
private def rewriteRhs (gs : List IndGroup) (vm : Src.NatMap PolyRepTag) (st : InfState)
    (lhsVar : Var) : Rhs → Rhs
  | .arg a => .arg a
  | .ctor c as =>
    match findGroup gs c.key, vm.get? lhsVar with
    | some g, some (.inst ind iid) =>
      if ind == g.ind then
        let sk := specKeyFor st ind iid c.key
        .ctor { c with key := sk } as
      else .ctor c as
    | _, _ => .ctor c as
  | .proj y k i =>
    match findGroup gs k, vm.get? y with
    | some g, some (.inst ind iid) =>
      if ind == g.ind then
        let sk := specKeyFor st ind iid k
        .proj y sk i
      else .proj y k i
    | _, _ => .proj y k i
  | .prim op as => .prim op as
  | .call g as =>
    let ptags := as.map (argTag vm)
    match st.funClones.find? fun e => e.1 == g && e.2.1 == ptags with
    | some e => .call e.2.2.1 as
    | none =>
      match st.funClones.find? fun e => e.1 == g with
      | some e => .call e.2.2.1 as
      | none => .call g as

/-- Add `.trap` guards for all other keys in `m.preimageKeys origKey` when `d.isSome`,
so no unspecialized clone can fall through to the default arm. -/
private def guardAlts (m : PolyInstMap) (origAlts : List Alt) (rewrittenAlts : List Alt)
    (hasDefault : Bool) : List Alt :=
  if !hasDefault then rewrittenAlts
  else
    let present := rewrittenAlts.map Alt.key
    let missing := (origAlts.map Alt.key).flatMap fun ok =>
      (m.preimageKeys ok).filter fun k => !present.contains k
    let dedupMissing := missing.foldl (init := []) fun acc k =>
      if acc.contains k then acc else acc ++ [k]
    rewrittenAlts ++ dedupMissing.map fun k => Alt.mk k .trap

mutual

private def rewriteCode (gs : List IndGroup) (m : PolyInstMap)
    (vm : Src.NatMap PolyRepTag) (st : InfState) : Code → Code
  | .bind x r k =>
    .bind x (rewriteRhs gs vm st x r) (rewriteCode gs m vm st k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (rewriteCode gs m vm st b) (rewriteCode gs m vm st k)
  | .jmp j as => .jmp j as
  | .case x alts d =>
    let alts' := rewriteAlts gs m vm st x alts
    let d' := rewriteOpt gs m vm st d
    .case x (guardAlts m alts alts' d'.isSome) d'
  | .ret a => .ret a
  | .tcall g as =>
    let ptags := as.map (argTag vm)
    match st.funClones.find? fun e => e.1 == g && e.2.1 == ptags with
    | some e => .tcall e.2.2.1 as
    | none =>
      match st.funClones.find? fun e => e.1 == g with
      | some e => .tcall e.2.2.1 as
      | none => .tcall g as
  | .trap => .trap

private def rewriteAlts (gs : List IndGroup) (m : PolyInstMap)
    (vm : Src.NatMap PolyRepTag) (st : InfState) (scrut : Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    let k' := match findGroup gs k, vm.get? scrut with
      | some g, some (.inst ind iid) =>
        if ind == g.ind then specKeyFor st ind iid k else k
      | _, _ => k
    .mk k' (rewriteCode gs m vm st b) :: rewriteAlts gs m vm st scrut rest

private def rewriteOpt (gs : List IndGroup) (m : PolyInstMap)
    (vm : Src.NatMap PolyRepTag) (st : InfState) : Option Code → Option Code
  | none => none
  | some c => some (rewriteCode gs m vm st c)

end

/-- Run `rounds` passes of local + interprocedural polyvariant analysis over `st.funClones`. -/
private def runRounds (P : Program) (indOf : Src.CId → Option Src.CId) (gs : List IndGroup) :
    Nat → Src.NatMap LocalSt → InfState → Src.NatMap LocalSt × InfState
  | 0, locals, st => (locals, st)
  | fuel + 1, locals, st =>
    let clonesSnapshot := st.funClones
    let (locals', st') := clonesSnapshot.foldl (init := (locals, st)) fun (locMap, s) (origF, ptags, fid, _) =>
      match P.fun? origF with
      | none => (locMap, s)
      | some fd =>
        let ls0 := locMap.getD fid {}
        let vm0 := ((fd.params.map (·.1)).zip ptags).foldl (fun m (p, t) => updateVarTag m p t) ls0.vm
        let (ls1, s1) := analyzeCode P indOf gs fuel fd.body { ls0 with vm := vm0 } s
        let s2 := { s1 with funRets := s1.funRets.insert fid (joinTag (s1.funRets.getD fid .unknown) ls1.ret) }
        (locMap.insert fid ls1, s2)
    runRounds P indOf gs fuel locals' st'

/-- **Untrusted polyvariant plan producer** given an inductive-family classifier `indOf`.
Automatically discovers concrete container instantiations and clones polymorphic functions
per parameter-tag signature, validates the resulting plan with `checkPolyPlan`, and falls
back cleanly to `PolyPlan.identity P` if any check declines. -/
def inferPolyPlanWith (P : Program) (indOf : Src.CId → Option Src.CId)
    (rounds : Nat := 12) : PolyPlan :=
  let gs := dataGroups P indOf
  if gs.isEmpty then PolyPlan.identity P
  else
    let maxId := maxCtorCId P
    let maxInd := gs.foldl (fun acc g => max acc g.ind) maxId
    let initSt : InfState := { nextCId := maxId + 1, nextInd := maxInd + 1 }
    -- Seed all exports with `.nat` parameter tags (root ABI).
    let (exportIds, st0) := P.exports.foldl (init := ([], initSt)) fun (exps, s) f =>
      let arity := match P.fun? f with | some fd => fd.params.length | none => 0
      let (fid, s') := internFun f (List.replicate arity .nat) s
      (exps ++ [fid], s')
    let (locals, stFinal) := runRounds P indOf gs rounds .leaf st0
    let instMap : PolyInstMap := { clones := stFinal.clones }
    let funSpecs : List FunSpec := stFinal.funClones.map fun (origF, _, fid, instId) =>
      match P.fun? origF with
      | some fd =>
        let ls := locals.getD fid {}
        let vm := resolvePending ls stFinal
        { origFun := origF, instId, body := rewriteCode gs instMap vm stFinal fd.body }
      | none => { origFun := origF, instId, body := .trap }
    let candidate : PolyPlan := { instMap, funs := funSpecs, exports := exportIds }
    if checkPolyPlan P candidate then candidate else PolyPlan.identity P

/-- **Untrusted polyvariant plan producer** (`Fir.Program → PolyPlan`): infers inductive
groups directly from `P` via `inferIndOf P` and runs `inferPolyPlanWith`. -/
def inferPolyPlan (P : Program) : PolyPlan :=
  inferPolyPlanWith P (inferIndOf P)

/-- Convenience entry point: infer a polyvariant plan and specialize `P`, together with
the extended `indOf` classifier for `Fir.ShapeInfer`. -/
def specializeWithInfer (P : Program) (baseIndOf : Src.CId → Option Src.CId) :
    Except PolyError (Program × PolyPlan × (Src.CId → Option Src.CId)) := do
  let plan := inferPolyPlanWith P baseIndOf
  let P' ← specializeFir P plan
  return (P', plan, plan.instMap.indOf baseIndOf)

end Producer

/-! ## Section 7: `ShapeCert` Unboxed-Container Diagnostics -/

/-- Count the total number of `.any` field slots across all `DataDecl`s in a `ShapeCert`. -/
def countAnyDataFields (cert : Fir.Shape.ShapeCert) : Nat :=
  cert.datas.foldl (init := 0) fun acc D =>
    D.ctors.foldl (init := acc) fun acc2 (_, fl) =>
      acc2 + (fl.filter fun s => s == .any).length

/-- Count the total number of listed `.any` variables across all functions in `cert`. -/
def countAnyVars (P : Program) (cert : Fir.Shape.ShapeCert) : Nat :=
  P.funList.foldl (init := 0) fun acc (f, fd) =>
    let fsh := cert.fn f
    let paramAnys := (fd.params.map (·.1)).foldl (init := 0) fun n v =>
      if fsh.var v == .any then n + 1 else n
    let retAny := if fsh.ret == .any then 1 else 0
    acc + paramAnys + retAny

end IxCC.Fir.PolyShape
