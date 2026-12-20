import IxCCAiur.IxVM.PartitionGlue
import IxCK.Kernel.Verify.CheckerF
import IxCK.Kernel.Audit.Axioms

/-! # Comparing an assumed batch with its checked owners

The owner index retains complete constants, including constructor fields,
recursor rules and binder annotations. Only the canonicalization justified by
`ConstCoherent` applies. A former also requires agreement on the presence or
absence of its projection table, and the batch must not attach a new table to
a previously visible former.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open PartitionGlue

abbrev Index := FEnv .anon
abbrev Batch := List (ConstantInfo .anon)

def prepend (idx : Index) (cs : Batch) : Index :=
  cs.foldr (fun ci acc => acc.push ci) idx

theorem prepend_mk (env : Env .anon) (cs : Batch) :
    prepend (mkFEnv env) cs = mkFEnv ⟨cs ++ env.consts⟩ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold prepend at *
    rw [List.foldr_cons, ih]
    rfl

def install (idx : Index) : Batch → Index
  | [] => idx
  | ci :: cs =>
    match idx.find? ci.name with
    | none => install (idx.push ci) cs
    | some _ => install idx cs

theorem install_mk (env : Env .anon) (cs : Batch) :
    install (mkFEnv env) cs = mkFEnv (installIdempSpec env cs) := by
  induction cs generalizing env with
  | nil => rfl
  | cons c cs ih =>
    rw [install, installIdempSpec, mkFEnv_find?]
    cases env.find? c.name with
    | none => exact ih ⟨c :: env.consts⟩
    | some _ => exact ih env

private def noBack (before : Index) (ci : ConstantInfo .anon) : Bool :=
  match ci.name with
  | .aux parent .projTable =>
    match before.find? parent with
    | some (.indInfo ..) => false
    | _ => true
  | _ => true

private theorem noBack_iff (env : Env .anon) (ci : ConstantInfo .anon) :
    noBack (mkFEnv env) ci = true ↔
    ∀ T cv caps, env.find? T = some (.indInfo cv caps) → ci.name ≠ projTableName T := by
  constructor
  · intro h T cv caps he eq
    simp only [noBack, eq, projTableName, auxKey, mkFEnv_find?, he] at h
    contradiction
  · intro h
    unfold noBack
    split
    · rename_i parent eq
      rw [mkFEnv_find?]
      split
      · exact (h parent _ _ ‹_› eq).elim
      · rfl
    · rfl

private def tables (after owners : Index) (ci : ConstantInfo .anon) : Bool :=
  match ci with
  | .indInfo cv _ =>
    let k := projTableName cv.name
    decide ((after.find? k).map ConstantInfo.canonCoherent =
      (owners.find? k).map ConstantInfo.canonCoherent)
  | _ => true

private theorem tables_iff (env X : Env .anon) (ci : ConstantInfo .anon) :
    tables (mkFEnv env) (mkFEnv X) ci = true ↔
      ∀ cv caps, ci = .indInfo cv caps →
        (env.find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
          (X.find? (projTableName cv.name)).map ConstantInfo.canonCoherent := by
  cases ci <;> simp [tables, mkFEnv_find?]

private def covered (owners : Index) (ci : ConstantInfo .anon) : Bool :=
  match owners.find? ci.name with
  | none => false
  | some other => decide (ci.canonCoherent = other.canonCoherent)

private theorem covered_iff (X : Env .anon) (ci : ConstantInfo .anon) :
    covered (mkFEnv X) ci = true ↔ ∃ c, X.find? ci.name = some c ∧ ConstCoherent ci c := by
  unfold covered
  rw [mkFEnv_find?]
  cases X.find? ci.name <;> simp [ConstCoherent]

def compareBatch (before after owners : Index) (cs : Batch) : Bool :=
  cs.all fun ci => covered owners ci && tables after owners ci && noBack before ci

/-- Exact executable test for the kernel's three assumed-batch obligations. -/
def checkAssumed (leaf owners : Env .anon) (cs : Batch) : Bool :=
  let before := mkFEnv leaf
  compareBatch before (install before cs) (mkFEnv owners) cs

theorem checkAssumed_iff (leaf owners : Env .anon) (cs : Batch) :
    checkAssumed leaf owners cs = true ↔ CoherentAssumed leaf owners cs := by
  simp only [checkAssumed, compareBatch, install_mk, List.all_eq_true, Bool.and_eq_true,
    covered_iff, tables_iff, noBack_iff]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1.1, fun c hc => (h c hc).1.2, fun c hc => (h c hc).2⟩
  · intro h c hc
    exact ⟨⟨h.coherent c hc, h.tablesMatch c hc⟩, h.noBackTable c hc⟩

theorem checkAdded_iff (leaf owners : Env .anon) (cs : Batch) :
    compareBatch (mkFEnv leaf) (prepend (mkFEnv leaf) cs) (mkFEnv owners) cs = true ↔
      CoherentAdded leaf owners cs := by
  simp only [compareBatch, prepend_mk, List.all_eq_true, Bool.and_eq_true,
    covered_iff, tables_iff, noBack_iff]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1.1, fun c hc => (h c hc).1.2, fun c hc => (h c hc).2⟩
  · intro h c hc
    exact ⟨⟨h.coherent c hc, h.tablesMatch c hc⟩, h.noBackTable c hc⟩

private def resolveRule (after : Index) (r : RecRule .anon) : Bool :=
  r.rhs.constsResolveF after &&
    match r.fire with
    | .nested _ pins => pins.all (fun e => e.constsResolveF after)
    | _ => true

private def resolves (after : Index) (ci : ConstantInfo .anon) : Bool :=
  ci.toConstantVal.type.constsResolveF after &&
    match ci with
    | .defnInfo _ value _ => value.constsResolveF after
    | .recInfo _ _ _ rules => rules.all (resolveRule after)
    | .projInfo tbl => tbl.bodies.all (fun e => e.constsResolveF after)
    | _ => true

private theorem resolves_sound (env : Env .anon) (ci : ConstantInfo .anon)
    (h : resolves (mkFEnv env) ci = true) : ConstResolvesIn env ci := by
  obtain ⟨ty, body⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨(constsResolveF_eq env _).symm ▸ ty, ?_, ?_, ?_⟩
  · rintro cv value hint rfl
    exact (constsResolveF_eq env value).symm ▸ body
  · rintro cv mi rp rules rfl rule mem
    have ok := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp body rule mem)
    refine ⟨(constsResolveF_eq env _).symm ▸ ok.1, ?_⟩
    intro lvls pins eq pin used
    have fire := ok.2
    rw [eq] at fire
    exact (constsResolveF_eq env _).symm ▸ List.all_eq_true.mp fire pin used
  · rintro tbl rfl i b hb
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    simpa only [constsResolveF_eq] using Array.all_eq_true.mp body i hi

private def projHeads (after : Index) : ConstantInfo .anon → Bool
  | .projInfo tbl =>
    (after.find? tbl.structName).isSome && (after.find? tbl.ctor).isSome &&
      (decide (tbl.off ≤ 1) || (List.range tbl.numFields).all fun i =>
        (after.find? (projChainKey tbl.structName i)).isSome)
  | _ => true

private def natOps (after : Index) (prim : PrimEnable) (ci : ConstantInfo .anon) : Bool :=
  if prim.natAssumed && decide (ci.name ∈ natOpNames ∨ ci.name ∈ natDivModNames) &&
      natOpStored after.env ci.name then natOpGuard after.env ci.name else true

def assumed (before owners : Index) (prim : PrimEnable) (cs : Batch) : Bool :=
  let after := install before cs
  compareBatch before after owners cs &&
    cs.all fun c => resolves after c && projHeads after c && natOps after prim c

theorem assumed_sound {env X : Env .anon} {prim : PrimEnable} {cs : Batch}
    (h : assumed (mkFEnv env) (mkFEnv X) prim cs = true) :
    AssumedBatchCoherentMove1 env X prim cs := by
  unfold assumed at h
  dsimp only at h
  obtain ⟨coh, rest⟩ := (Bool.and_eq_true _ _).mp h
  rw [install_mk] at rest
  simp only [List.all_eq_true, Bool.and_eq_true] at rest
  refine ⟨(checkAssumed_iff env X cs).mp coh, fun c hc => resolves_sound _ _ (rest c hc).1.1, ?_, ?_⟩
  · rintro c hc tbl rfl
    have hp := (rest _ hc).1.2
    simpa only [projHeads, mkFEnv_find?, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, and_assoc] using hp
  · intro hen c hc hk hs
    have hp := (rest c hc).2
    simpa [natOps, hen, hk, hs, mkFEnv_env] using hp

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.checkAssumed_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.checkAdded_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.assumed_sound [propext, Classical.choice, Quot.sound]
