import IxVM_A_Refinement.Ordinary.SpecializedFields
import IxVM_A_Refinement.Ordinary.RecordGate
import IxCK.Kernel.Checker.BlockFastGate

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr ixAddr)
open Ix.Kernel
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 120000

/-- A telescope ending in a sort, after binder annotation and ζ reduction. -/
inductive Telescope : Nat → KExpr → Prop
  | sort {u} : Telescope 0 (.sort u)
  | pi {n dom body bi} (rest : Telescope n body) : Telescope (n + 1) (.forallE dom body bi)

theorem Telescope.of_strip {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {u : Level}
    (read : e.stripPis n = some (bs, .sort u)) : Telescope n e := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at read
    rw [read.2]
    exact .sort
  | succ n ih =>
    cases e <;> simp only [Expr.stripPis] at read <;> try cases read
    obtain ⟨⟨_, _⟩, tail, endEq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨_, rfl⟩ := Prod.mk.inj endEq
    exact .pi (ih tail)

theorem Telescope.one {n : Nat} {e : KExpr} (spine : Telescope n e) (v : KExpr) (d : Nat) :
    Telescope n (e.instantiate1 v d) := by
  induction spine generalizing d with
  | sort => exact .sort
  | pi _ ih => exact .pi (ih (d + 1))

theorem Telescope.many {n : Nat} {e : KExpr} (spine : Telescope n e) (vs : List KExpr) (d : Nat) :
    Telescope n (e.instantiateList vs d) := by
  induction spine generalizing d with
  | sort => rw [Expr.instantiateList]; exact .sort
  | pi _ ih => rw [Expr.instantiateList]; exact .pi (ih (d + 1))

theorem Telescope.rev {n : Nat} {e : KExpr} (spine : Telescope n e)
    (vs : List KExpr) (count d : Nat) : Telescope n (instRev vs count d e) := by
  induction spine generalizing d with
  | sort => exact .sort
  | pi _ ih => exact .pi (ih (d + 1))

theorem Telescope.levels {n : Nat} {e : KExpr} (spine : Telescope n e)
    (us : List Level) : Telescope n (leanInstExpr us e) := by
  induction spine with
  | sort => exact .sort
  | pi _ ih => exact .pi ih

theorem Telescope.strip {p n : Nat} {e : KExpr} (spine : Telescope (p + n) e) :
    ∃ body, stripPiN p e = some body ∧ Telescope n body := by
  induction p generalizing e with
  | zero =>
    rw [Nat.zero_add] at spine
    exact ⟨e, rfl, spine⟩
  | succ p ih =>
    rw [Nat.succ_add] at spine
    cases spine with
    | pi rest =>
      obtain ⟨tail, eq, tel⟩ := ih rest
      exact ⟨tail, eq, tel⟩

theorem Telescope.container {p n : Nat} {e : KExpr} (spine : Telescope (p + n) e)
    (nl : Nat) (us : List Level) (ds : List KExpr) :
    ∃ aux, instContainer nl us p ds e = some aux ∧ Telescope n aux := by
  obtain ⟨body, same, tail⟩ := (spine.levels us).strip
  unfold instContainer
  rw [same]
  exact ⟨_, rfl, tail.rev ds p 0⟩

private theorem whnf_sort (ctx : FinalEnv .anon) (fuel d : Nat) (u : Level) :
    whnfFinal (fuel + 1) ctx d (.sort u) = .ok (.sort u) := by
  rw [whnfFinal]
  rfl

private theorem whnf_pi (ctx : FinalEnv .anon) (fuel d : Nat) (dom body : KExpr) (bi : BinderMeta) :
    whnfFinal (fuel + 1) ctx d (.forallE dom body bi) = .ok (.forallE dom body bi) := by
  rw [whnfFinal]
  rfl

/-- The first-order host pass computes the same count, including its
explicit fuel failure when the telescope is too long. -/
theorem Telescope.count {n : Nat} {e : KExpr} (spine : Telescope n e) (natOps : Bool)
    (trie : FinalTrie .anon) (fuel d : Nat) :
    gateWhnfPisFO natOps trie fuel d e = (if n < fuel then .ok n else .error ()) := by
  induction fuel generalizing n d e with
  | zero => simp [gateWhnfPisFO]
  | succ fuel ih =>
    have fuelEq : fastCheckFuel = 4611686018427387902 + 1 := rfl
    cases spine with
    | sort =>
      rw [gateWhnfPisFO, fuelEq, whnf_sort]
      simp
    | @pi n dom body bi tail =>
      rw [gateWhnfPisFO, fuelEq, whnf_pi]
      have recursed := ih (tail.one (.fvar d dom) 0) (d + 1)
      dsimp only
      rw [recursed]
      cases lt : decide (n < fuel) with
      | true => simp [of_decide_eq_true lt]
      | false => simp [of_decide_eq_false lt]

/-- Instantiating the annotated type as a nested container preserves its
index telescope under arbitrary occurrence levels and parameters. -/
def NormalizedFormer (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray)
    (b : ByteAddr) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive) : Prop :=
  ∃ declared ty,
    (exprReader t blob c id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok declared ∧
    Annotates ty declared ∧ Telescope (ind.params.toNat + ind.indices.toNat) ty ∧
    ∀ (us : List Level) (ds : List KExpr),
      ∃ aux, instContainer ind.lvls.toNat us ind.params.toNat ds ty = some aux ∧
        Telescope ind.indices.toNat aux ∧
        ∀ (ps : List KExpr) (natOps : Bool) (trie : FinalTrie .anon) (depth fuel : Nat),
          gateWhnfPisFO natOps trie fuel depth (aux.instantiateList ps) =
            if ind.indices.toNat < fuel then .ok ind.indices.toNat else .error ()

theorem Former.normalized {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    (checked : Former t blob b c ms ind) : NormalizedFormer t blob b c ms ind := by
  obtain ⟨declared, ty, _, _, read, _, _, ann, strip, _⟩ := checked
  have spine := Telescope.of_strip strip
  refine ⟨declared, ty, read, ann, spine, ?_⟩
  intro us ds
  obtain ⟨aux, type, tel⟩ := spine.container ind.lvls.toNat us ds
  exact ⟨aux, type, tel, fun ps natOps trie depth fuel =>
    (tel.many ps 0).count natOps trie fuel depth⟩

/-- The host gate's whole list loop. The only possible failure on
these class telescopes is its explicit per-telescope fuel boundary. -/
theorem auxiliaryCounts {aux : List (AuxType .anon)} {counts : List Nat}
    (natOps : Bool) (trie : FinalTrie .anon) (depth : Nat) (ps : List KExpr)
    (matched : List.Forall₂ (fun a n => Telescope n a.type) aux counts) :
    auxIdxFO natOps trie depth ps aux =
      if counts.all (fun n => decide (n < gateFuel)) then .ok counts else .error () := by
  induction matched with
  | nil => rfl
  | @cons a n xs ns head tail ih =>
    rw [auxIdxFO, (head.many ps 0).count]
    by_cases ok : n < gateFuel
    · simp only [ok, ↓reduceIte, ih, List.all_cons, decide_true, Bool.true_and]
      cases ns.all (fun k => decide (k < gateFuel)) <;> rfl
    · simp [ok]

/-- Both host shape operations are pinned for a checked member used
as a container, even under a different set of occurrence parameters. -/
def NormalizedMembers (calls : List (Call F)) (block : SV) (h : Heap F) : Prop :=
  ∃ (a : ByteAddr) (bytes : ByteArray) (source : Ixon.Constant) (ms : Array Ixon.MutConst)
      (first : Ixon.Inductive) (inds : List Ixon.Inductive),
    AddressRef h a block ∧ Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ixAddr a ∧
    Ixon.deConstantExact bytes = .ok source ∧ source.info = .muts ms ∧
    ms[0]? = some (.indc first) ∧ ms.toList = inds.map .indc ∧
    ∀ (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray),
      t.check = .ok () → BlobCoverage calls blob →
      (∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (.indc ind) →
        NormalizedFormer t blob a source ms ind) ∧
      ∃ records, (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t blob (ixAddr a) source ms)) =
        some records ∧ ∀ row ∈ records, StableFields first.params.toNat row

theorem WireGate.normalized {calls : List (Call F)} {block : SV} {h : Heap F}
    (gate : WireGate calls block h) : NormalizedMembers calls block h := by
  obtain ⟨a, _, _, _, bytes, source, ms, first, inds, _, _, _, _, _, _, _, base, hashed, key, decoded, shape,
    atZero, order, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read⟩ := gate
  refine ⟨a, bytes, source, ms, first, inds, base, hashed, key, decoded, shape, atZero, order, ?_⟩
  intro t blob ht cover
  obtain ⟨formers, records, seen, typed, _, passed⟩ := read t blob ht cover
  refine ⟨?_, records, seen, stableOfGate passed typed⟩
  intro i ind hit
  rw [← Array.getElem?_toList, order, List.getElem?_map] at hit
  obtain ⟨j, slot, same⟩ := Option.map_eq_some_iff.mp hit
  have member := Ixon.MutConst.indc.inj same
  subst j
  exact (formers ind (List.mem_of_getElem? slot)).normalized

def NormalizedChecks (calls : List (Call F)) (d : Digest) : Prop :=
  WireChecks calls d ∧
  (HashConflict calls ∨ ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
      NormalizedMembers calls block h)

theorem normalizedChecks_source : SourceSoundBounded NormalizedChecks := by
  intro d value heap calls observed bound
  have gate := wireChecks_source d value heap calls observed bound
  refine ⟨gate, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique rc block h member
  exact ((gate.2.resolve_left unique).2 rc block h member).normalized

theorem normalizedChecks_circuit : CircuitSound NormalizedChecks :=
  circuitSound_of_bounded circuitToSource normalizedChecks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.normalizedChecks_circuit [propext, Classical.choice, Quot.sound]
