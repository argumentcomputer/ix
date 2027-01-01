import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.WireLift
import Mathlib.Data.List.Nodup

/-! # PartitionGlue Move 1 Base: `checkDeclTrieFinal` Helpers, `NonTwinDecl`, & `AuxOwnedByInd`/`BasisClosed`
(`IxCCAiur.IxVM.PartitionGlue.Move1Base`)

Independent kernel-level foundation for Move 1 and glued-primitive partition gluing
(compiles in parallel with `Core` and `Induction`):
- `checkDeclTrieFinal` non-identity helpers (`checkDeclTrieFinal_ne_env_of_*_cp`);
- Section 8.1: `NonTwinDecl`, `natOps` preservation, and `NoLateModel`-free / `NatOpt` glued steps;
- `addedSlice` and `OwnedDeclFreshMove1`;
- Section 8.6.2: `AuxOwnedByInd`, `BasisClosed`, and `checkDeclTrieFinal` added-slice case analysis. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u

private theorem listReverseInterleavedStepAux_mem (xs acc : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listReverseInterleavedStepAux]
  | cons x rest ih => simp only [listReverseInterleavedStepAux, ih, List.mem_cons]; tauto

private theorem listReverseInterleavedStep_mem (xs : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStep xs ↔ s ∈ xs := by
  unfold listReverseInterleavedStep
  rw [listReverseInterleavedStepAux_mem]
  simp

private theorem env_cons_ne_self_cp {env : Env .anon} (c : ConstantInfo .anon) :
    (⟨c :: env.consts⟩ : Env .anon) ≠ env := by
  intro h
  have hl := congrArg (fun e : Env .anon => e.consts.length) h
  simp only [List.length_cons] at hl
  omega

private theorem checkConstantValFinal_name_cp {fuel : Nat} {pre : Bool}
    {ctx : FinalEnv .anon} {limit : Nat} {cv cv' : ConstantVal .anon}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    cv'.name = cv.name := by
  unfold checkConstantValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok type' =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok stype =>
      simp only [hi] at h
      cases hs : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hs] at h; exact nomatch h
      | ok _ =>
        simp only [hs] at h
        obtain rfl := SilentM.ok.inj h
        rfl

private theorem checkDefnValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value jv : Expr .anon} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv value hint = .ok (ctx', limit', env', jv)) :
    env' = ⟨.defnInfo cv jv hint :: env.consts⟩ := by
  unfold checkDefnValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv jv0 hint) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2.1) ht
            have hj := congrArg (fun p => p.2.2.2) ht
            subst hj
            exact he.symm

private theorem checkThmValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkThmValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    ∃ jv, env' = ⟨.thmInfo cv jv :: env.consts⟩ := by
  unfold checkThmValFinal at h
  cases hi1 : inferFinal fuel ctx 0 cv.type with
  | error _ => simp only [hi1] at h; exact nomatch h
  | ok stype =>
    simp only [hi1] at h
    cases hs : ensureSortFinal fuel ctx 0 stype with
    | error _ => simp only [hs] at h; exact nomatch h
    | ok u =>
      simp only [hs] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases ha : annotateFinal fuel ctx pre 0 value with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok jv0 =>
        simp only [ha] at h
        split at h; · exact nomatch h
        cases hi2 : inferFinal fuel ctx 0 jv0 with
        | error _ => simp only [hi2] at h; exact nomatch h
        | ok vtype =>
          simp only [hi2] at h
          cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
          | error _ => simp only [hd] at h; exact nomatch h
          | ok ok =>
            simp only [hd] at h
            cases ok with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv jv0) with
              | none => simp only [hsl] at h; exact nomatch h
              | some lim' =>
                simp only [hsl] at h
                have ht := SilentM.ok.inj h
                have he := congrArg (fun p => p.2.2) ht
                exact ⟨jv0, he.symm⟩

private theorem checkOpaqueValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    env' = ⟨.axiomInfo cv :: env.consts⟩ := by
  unfold checkOpaqueValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2) ht
            exact he.symm

namespace Internal
theorem checkDeclTrieFinal_ne_env_of_defn_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon} {hint : ReducibilityHint}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) with
  | true => rw [hct] at h; exact nomatch h
  | false =>
    rw [hct] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => simp only [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        simp only [hdv] at h
        have hcons := checkDefnValFinal_env_cons_cp hdv
        have heq : env' = env2 := by
          cases hno : keyListContainsFO natOpNames cv'.name with
          | true =>
            rw [hno] at h; simp only [↓reduceIte] at h
            cases hev : evidenceDefeqOkFO ev cv'.name with
            | false => rw [hev] at h; exact nomatch h
            | true =>
              rw [hev] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : (natOpGuardIdx ctx.trie limit2 cv'.name &&
                  allNatOpStoredOkIdx ctx.trie limit2 (natOpDepsFO cv'.name)) with
              | false => rw [hg] at h; exact nomatch h
              | true =>
                rw [hg] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hr : allNatOpEqsResolveIdx ctx.trie limit
                    (substNatOpEqs cv'.name val2 (natOpEquationsFO 0 cv'.name)) with
                | false => rw [hr] at h; exact nomatch h
                | true =>
                  rw [hr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hcert : certifyNatEqsFinal fuel ctx
                      (substNatOpEqs cv'.name val2 (natOpEquationsFO 0 cv'.name)) with
                  | error _ => simp only [hcert] at h; exact nomatch h
                  | ok okB =>
                    simp only [hcert] at h
                    cases okB with
                    | false => exact nomatch h
                    | true =>
                      dsimp only at h
                      cases hdm : keyListContainsFO natDivModNames cv'.name with
                      | true =>
                        rw [hdm] at h; simp only [↓reduceIte] at h
                        cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
                        | error _ => simp only [hdmc] at h; exact nomatch h
                        | ok _ =>
                          simp only [hdmc] at h
                          exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
                      | false =>
                        rw [hdm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
          | false =>
            rw [hno] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hdm : keyListContainsFO natDivModNames cv'.name with
            | true =>
              rw [hdm] at h; simp only [↓reduceIte] at h
              cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
              | error _ => simp only [hdmc] at h; exact nomatch h
              | ok _ =>
                simp only [hdmc] at h
                exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
            | false =>
              rw [hdm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
        rw [heq, hcons]
        exact env_cons_ne_self_cp _
end Internal
open Internal

namespace Internal
theorem checkDeclTrieFinal_ne_env_of_thm_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · simp only [hct, ↓reduceIte] at h; exact nomatch h
  · simp only [hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      obtain ⟨_, hcons⟩ := checkThmValFinal_env_cons_cp h
      rw [hcons]
      exact env_cons_ne_self_cp _
end Internal

namespace Internal
theorem checkDeclTrieFinal_ne_env_of_opaque_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  simp only [hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · simp only [hct, ↓reduceIte] at h; exact nomatch h
  · simp only [hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      have hcons := checkOpaqueValFinal_env_cons_cp h
      rw [hcons]
      exact env_cons_ne_self_cp _
end Internal

namespace Internal
theorem checkDeclTrieFinal_ne_env_of_axiom_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon}
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  have hqF : keyEqFO cv.name quotSoundName = false := by
    rw [keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotQuot
  simp only [hqF, hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hco : keyIsCompilerTrustOpaqueFO cv.name = true
  · simp only [hco, ↓reduceIte] at h; exact nomatch h
  · simp only [hco] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cvA =>
      simp only [hcv] at h
      have hnm : cvA.name = cv.name := checkConstantValFinal_name_cp hcv
      by_cases hstd : stdAxiomOkIdx ctx.trie limit cvA = true
      · simp only [hstd, ↓reduceIte] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have he := congrArg (fun p => p.2.2) ht
          dsimp only at he
          rw [← he]
          exact env_cons_ne_self_cp _
      · simp only [hstd] at h
        by_cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) = true
        · simp only [hpc, ↓reduceIte] at h; exact nomatch h
        · simp only [hpc] at h
          have hsF : keyEqFO cvA.name sorryAxName = false := by
            rw [hnm, keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotSorry
          simp only [hsF, Bool.false_eq_true, ↓reduceIte] at h
          exact nomatch h
end Internal
namespace Internal
theorem list_append_cancel_right_pg {α : Type} {a b c : List α} (h : a ++ c = b ++ c) :
    a = b := by
  have hrev : c.reverse ++ a.reverse = c.reverse ++ b.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, h]
  simpa only [List.reverse_reverse] using congrArg List.reverse (List.append_cancel_left hrev)
end Internal


/-! ## Section 8: Wave 18 Move 1 — `VerifiedPartition → Glued Soundness & Coherent Partition Discharge`

Eliminates ALL FOUR remaining external/legacy bottlenecks of pre-Wave-18 sharded gluing:
1. **`AssumedBatchCoherent.primValid` eliminated:** native primitive validity is checked ONLY on
   the enclosing glued environment `X` (discharged automatically from `BindingLeafWitness`).
2. **`NoLateModel` eliminated for all `IxCCAiur.IxVM` declarations (`NonTwinDecl`):** every
   `.indDecl block nP` emitted by `convertMutsIndBlock` / `buildOwnedDeclsAt` / `buildDeclsFromLoaded`
   / `planInterleavedLoop` carries an `.indInfo` member (`NonTwinDecl`), ruling out the standalone
   twin-recursor route `DeclRecTwinRunJ` and weakening across `EnvExtCoherent` with ZERO `NoLateModel`!
3. **Validator `3`/`10` assumed-`Nat`-op `NatOpGuardInv` eliminated (`*_natOpt`):** using Stage 1
   `IxCK`'s `advanceAssumedListFinal_disables_natOps` and `checkDeclTrieFinal_step_rulesJNDIn_natOpt`,
   `ctx.natOps = true → NatOpGuardInv envLeaf` is preserved across every step with ZERO `natOpGuard`
   obligation whenever `ctx.prim.natAssumed = false` (validators `3`/`10`).
4. **Non-`Prop` structure `ProjTable.guards` coherence (F44 Gap 1):** `EnvExtCoherent` +
   `ConstCoherent` + `k2c_projInfo_nonProp_guards_coherent` allow assumed non-`Prop` structures
   (such as `Prod`) carrying dummy `[.zero, ...]` guards to cohere cleanly with owned `ProjTable`s.

Provides:
- `LeafStepMove1` / `LeafScheduleMove1` / `PartitionStepMove1` / `PartitionScheduleFromMove1`
  (strictly generalizing `LeafStepGluedPrim` / `PartitionScheduleFromGluedPrim`);
- `addedSlice`, `AssumedBatchCoherentMove1`, `OwnedDeclFreshMove1`, `DeclsMove1Covered`,
  `StepsMove1Covered`, `ShardMove1Step`, `PartitionMove1DAG`, and `PartitionMove1Closed`;
- Headline Move 1 theorems (`gluePartition_move1_sound`, `gluePartition_move1_no_assumed_only_const_in_glued`,
  `compiledPartitionCoherence_move1_of_partitionGlue`, `compiledPartitionCoherence_move1_VSet`,
  `gluePartition_move1_VSet_no_False`) directly discharging `CompiledPartitionCoherence` and `VSet.{u}`
  `no-False` from `VerifiedPartition` + `PartitionMove1Closed` (eliminating `PartitionOrderedCoherent`
  as an external assumption!);
- Constructive positive controls (`move1_prod_nonProp_coherence_witness`,
  `move1_validator3_assumed_natAdd_no_natOpGuard`, `partitionMove1_two_shard_VSet_witness`);
- Strict `#guard_msgs in #print axioms` fences `⊆ [propext, Classical.choice, Quot.sound]`. -/

section Move1PartitionDischarge

universe v

/-! ### 8.1 `NonTwinDecl`, `natOps` Preservation, & `NoLateModel`-Free / `NatOpt` Glued Steps -/

/-- A declaration is non-twin iff any non-basis `.indDecl block nP` contains at least one
`.indInfo` member (ruling out `DeclRecTwinRunJ`, where every member of `block` is a `.recInfo`).
Every declaration emitted by `IxCCAiur.IxVM` satisfies `NonTwinDecl` unconditionally. -/
def NonTwinDecl : Declaration .anon → Prop
  | .indDecl block _ => basisPinHit block ≠ none ∨ ∃ cv caps, ConstantInfo.indInfo cv caps ∈ block
  | _ => True

private theorem listAppendConstInfo_eq_append :
    ∀ (a b : List (ConstantInfo .anon)), listAppendConstInfo a b = a ++ b
  | [], _ => rfl
  | x :: xs, b => by
    unfold listAppendConstInfo
    rw [listAppendConstInfo_eq_append xs b, List.cons_append]

private theorem wSingletonToDeclPre_nonTwin {rt : WRoleTable}
    {addr : Addr64} {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie}
    {d : Declaration .anon} {p : Bool}
    (h : wSingletonToDeclPre rt addr c hint blobs = some (d, p)) :
    NonTwinDecl d := by
  unfold wSingletonToDeclPre at h
  dsimp only at h
  cases hinfo : c.info with
  | defn wd =>
    rw [hinfo] at h; dsimp only at h
    cases hk : wd.kind with
    | defn =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | safe =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; trivial
      | unsaf | part => rw [hs] at h; exact nomatch h
    | thm =>
      rw [hk] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h; trivial
    | opaq =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | unsaf => rw [hs] at h; exact nomatch h
      | safe | part =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; trivial
  | axio wa =>
    rw [hinfo] at h; dsimp only at h
    cases hu : wa.isUnsafe with
    | true => rw [hu] at h; exact nomatch h
    | false =>
      rw [hu] at h; dsimp only at h
      split at h
      · exact nomatch h
      · cases h; trivial
      · cases h; trivial
  | quot _ =>
    rw [hinfo] at h; dsimp only at h
    split at h
    · exact nomatch h
    · cases h; trivial
    · cases h; trivial
  | recr _ | muts _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at h; exact nomatch h

private theorem convertMutsIndBlock_collectInds_nonEmpty
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64) (blockAddr : Addr64)
    (numParams indLvls : Nat) (ctx : ConvCtx) (shareTree : IdxExprTree) :
    ∀ (idx0 : Nat) (ms' : List WMutConst)
      (indInfos ctorInfos : List (ConstantInfo .anon)) (ctorKeys : List (Key .anon)),
      mutsHasIndc ms' = true →
      convertMutsIndBlock.collectInds rt hashWordsFn blockAddr numParams indLvls ctx shareTree idx0 ms' =
        some (indInfos, ctorInfos, ctorKeys) →
      ∃ cv caps restInds, indInfos = ConstantInfo.indInfo cv caps :: restInds
  | _, [], _, _, _, hm, _ => nomatch hm
  | idx0, .indc ind :: rest, indInfos, ctorInfos, ctorKeys, _, hci => by
    unfold convertMutsIndBlock.collectInds at hci; dsimp only at hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    cases hci; exact ⟨_, _, _, rfl⟩
  | idx0, .recr _ :: rest, indInfos, ctorInfos, ctorKeys, hm, hci => by
    unfold convertMutsIndBlock.collectInds at hci
    unfold mutsHasIndc at hm
    exact convertMutsIndBlock_collectInds_nonEmpty rt hashWordsFn blockAddr numParams indLvls ctx shareTree
      (Nat.succ idx0) rest indInfos ctorInfos ctorKeys hm hci
  | _, .defn _ :: _, _, _, _, _, hci => by
    unfold convertMutsIndBlock.collectInds at hci; exact nomatch hci

theorem convertMutsIndBlock_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {trieOpt : Option (FinalTrie .anon)} {blockAddr : Addr64}
    {c : WConstant} {ms : List WMutConst} {natOps : Bool} {d : Declaration .anon}
    (hm : mutsHasIndc ms = true)
    (h : convertMutsIndBlock rt hashWordsFn st trieOpt blockAddr c ms natOps = some d) :
    NonTwinDecl d := by
  unfold convertMutsIndBlock at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
    rw [hnd] at h; dsimp only at h
    cases hmr : mutsHasRecr ms with
    | true => rw [hmr] at h; exact nomatch h
    | false =>
    rw [hmr] at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i firstPos firstInd _
    split at h; · exact nomatch h
    rename_i indInfos ctorInfos ctorKeys hci
    have hIndNonEmpty := convertMutsIndBlock_collectInds_nonEmpty rt hashWordsFn blockAddr
      firstInd.params firstInd.lvls _ _ 0 ms indInfos ctorInfos ctorKeys hm hci
    obtain ⟨cv, caps, restInds, hIndEq⟩ := hIndNonEmpty
    have hMemInd : ∀ tail : List (ConstantInfo .anon),
        ConstantInfo.indInfo cv caps ∈ listAppendConstInfo indInfos tail := fun tail => by
      rw [listAppendConstInfo_eq_append, hIndEq]
      exact List.mem_cons_self
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h
    · split at h
      · cases h; exact Or.inr ⟨cv, caps, hMemInd _⟩
      · exact nomatch h
    · cases h; exact Or.inr ⟨cv, caps, hMemInd _⟩

private theorem convertMutsDefnBlock_go_nonTwin
    (rt : WRoleTable) (hashWordsFn : ByteList → Addr64) (st : LoadedEnv)
    (blockAddr : Addr64) (rctx : RootConvCtx) :
    ∀ (idx0 ro0 : Nat) (ms' : List WMutConst) (ds : List (Declaration .anon)) (p : Bool),
      convertMutsDefnBlock.go rt hashWordsFn st blockAddr rctx idx0 ro0 ms' = some (ds, p) →
      ∀ d ∈ ds, NonTwinDecl d
  | _, _, [], _, _, h => by
    unfold convertMutsDefnBlock.go at h; cases h; intro _ hm; exact nomatch hm
  | idx0, ro0, .defn wd :: rest, ds, p, h => by
    unfold convertMutsDefnBlock.go at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i decl p1 hdOpt
    split at h; · exact nomatch h
    rename_i restDs pRest hrest
    cases h
    have hdNT : NonTwinDecl decl := by
      split at hdOpt; · exact nomatch hdOpt
      split at hdOpt; · exact nomatch hdOpt
      cases hdk : wd.kind with
      | defn =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | safe =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
        | unsaf | part => rw [hds] at hdOpt; exact nomatch hdOpt
      | thm =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
      | opaq =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | unsaf => rw [hds] at hdOpt; exact nomatch hdOpt
        | safe | part =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
    intro d hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hdNT
    · exact convertMutsDefnBlock_go_nonTwin rt hashWordsFn st blockAddr rctx
        (Nat.succ idx0) (Nat.add ro0 2) rest restDs pRest hrest d hmem
  | _, _, .indc _ :: _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h
  | _, _, .recr _ :: _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h

private theorem convertMutsDefnBlock_nonTwin {rt : WRoleTable}
    {hashWordsFn : ByteList → Addr64} {st : LoadedEnv} {blockAddr : Addr64}
    {c : WConstant} {ms : List WMutConst} {ds : List (Declaration .anon)} {p : Bool}
    (h : convertMutsDefnBlock rt hashWordsFn st blockAddr c ms = some (ds, p)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold convertMutsDefnBlock at h; dsimp only at h
  exact convertMutsDefnBlock_go_nonTwin rt hashWordsFn st blockAddr _ 0 0 ms ds p h

theorem buildOwnedDeclsAt_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : Addr64}
    {planTrie : FinalTrie .anon} {natOps : Bool}
    {ds : List (Declaration .anon)} {preOk : Bool}
    (h : buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie natOps = some (emitted', ds, preOk)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold buildOwnedDeclsAt at h
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at h; exact nomatch h
  | some lc =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : lc.c.info with
    | defn _ | axio _ | quot _ =>
      rw [hinfo] at h; dsimp only at h
      cases hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | none => rw [hw] at h; exact nomatch h
      | some res =>
        rw [hw] at h
        have hds : ds = [res.1] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
        rw [hds]; intro d hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; exact wSingletonToDeclPre_nonTwin hw
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      cases hmi : majorIndInfo rt hashWordsFn st lc.c r with
      | none => rw [hmi] at h; exact nomatch h
      | some mInfo =>
        rw [hmi] at h; dsimp only at h
        split at h; · exact nomatch h
        cases hasm : addrSetContains st.assumedSet mInfo.blockAddr with
        | false =>
          rw [hasm] at h; dsimp only at h
          have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
          rw [hds]; intro _ hm; exact nomatch hm
        | true =>
          rw [hasm] at h; dsimp only at h
          cases hpr : blockPromotedToOwned hashWordsFn st mInfo.blockAddr with
          | true =>
            rw [hpr] at h; dsimp only at h
            have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
            rw [hds]; intro _ hm; exact nomatch hm
          | false => rw [hpr] at h; exact nomatch h
    | cPrj _ _ b | rPrj _ b | iPrj _ b | dPrj _ b =>
      rw [hinfo] at h; dsimp only at h
      cases hbl : constTrieLookup st.consts b with
      | none => rw [hbl] at h; exact nomatch h
      | some blkLC =>
        rw [hbl] at h; dsimp only at h
        cases hu : wConstIsUnsafe blkLC.c with
        | true => rw [hu] at h; exact nomatch h
        | false =>
          rw [hu] at h; dsimp only at h
          cases hasm : addrSetContains st.assumedSet b with
          | false =>
            rw [hasm] at h; dsimp only at h
            have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
            rw [hds]; intro _ hm; exact nomatch hm
          | true =>
            rw [hasm] at h; dsimp only at h
            cases hpr : blockPromotedToOwned hashWordsFn st b with
            | true =>
              rw [hpr] at h; dsimp only at h
              have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
              rw [hds]; intro _ hm; exact nomatch hm
            | false => rw [hpr] at h; exact nomatch h
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases haem : addrSetContains emitted addr with
      | true => rw [haem] at h; cases h; intro _ hm; exact nomatch hm
      | false =>
        rw [haem] at h; dsimp only at h
        cases hi : mutsHasIndc ms with
        | true =>
          rw [hi] at h; dsimp only at h
          cases hu : wConstIsUnsafe lc.c with
          | true => rw [hu] at h; exact nomatch h
          | false =>
            rw [hu] at h; dsimp only at h
            cases hnd : (!wMutConstsNoDefn ms) with
            | true => rw [hnd] at h; exact nomatch h
            | false =>
              rw [hnd] at h; simp only [Bool.false_eq_true, ite_false] at h
              cases hcm : convertMutsIndBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps with
              | none => rw [hcm] at h; exact nomatch h
              | some dInd =>
                rw [hcm] at h; cases h
                intro d hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                subst hm; exact convertMutsIndBlock_nonTwin hi hcm
        | false =>
          rw [hi] at h; dsimp only at h
          cases har : mutsAllRecr ms with
          | true =>
            rw [har] at h; dsimp only at h
            split at h
            · cases h; intro _ hm; exact nomatch hm
            · exact nomatch h
          | false =>
            rw [har] at h; dsimp only at h
            cases hcd : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | none => rw [hcd] at h; exact nomatch h
            | some res =>
              rw [hcd] at h; cases h
              exact convertMutsDefnBlock_nonTwin hcd

private theorem listRevPrependDecl_mem_iff (xs acc : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons x rest ih =>
    unfold listRevPrependDecl
    rw [ih (x :: acc)]
    simp only [List.mem_cons]
    tauto

private theorem listReverseDecl_mem_iff (xs : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [listRevPrependDecl_mem_iff]
  simp

private theorem buildDeclsFromLoaded_buildList_nonTwin (rt : WRoleTable)
    (hashWordsFn : ByteList → Addr64) (st : LoadedEnv) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (pre0 : Bool)
      {ds : List (Declaration .anon)} {preOut : Bool},
      (∀ d ∈ revDs, NonTwinDecl d) →
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs pre0 xs = some (ds, preOut) →
      ∀ d ∈ ds, NonTwinDecl d
  | [], _, revDs, _, _, _, hrev, h => by
    unfold buildDeclsFromLoaded.buildList at h; cases h
    intro d hd; exact hrev d ((listReverseDecl_mem_iff revDs d).mp hd)
  | addr :: rest, em, revDs, pre0, _, _, hrev, h => by
    unfold buildDeclsFromLoaded.buildList at h
    cases hasm : addrSetContains st.assumedSet addr with
    | true => rw [hasm] at h; exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 hrev h
    | false =>
      rw [hasm] at h; dsimp only at h
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at h; exact nomatch h
      | some lc =>
        rw [hlk] at h; dsimp only at h
        cases hinfo : lc.c.info with
        | defn _ | axio _ | quot _ =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some res =>
            rw [hw] at h; dsimp only at h
            exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _
              (fun d hm => (List.mem_cons.mp hm).elim (fun he => he ▸ wSingletonToDeclPre_nonTwin hw) (hrev d)) h
        | recr _ =>
          rw [hinfo] at h; dsimp only at h
          split at h
          · split at h
            · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 hrev h
            · exact nomatch h
          · exact nomatch h
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at h; dsimp only at h
          exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 hrev h
        | muts ms =>
          rw [hinfo] at h; dsimp only at h
          cases haem : addrSetContains em addr with
          | true =>
            rw [haem] at h
            exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 hrev h
          | false =>
            rw [haem] at h; dsimp only at h
            cases hi : mutsHasIndc ms with
            | true =>
              rw [hi] at h; dsimp only at h
              cases hnd : (!wMutConstsNoDefn ms) with
              | true => rw [hnd] at h; exact nomatch h
              | false =>
                rw [hnd] at h; simp only [Bool.false_eq_true, ite_false] at h
                split at h
                · exact nomatch h
                · rename_i dInd hdOpt
                  have hdNT : NonTwinDecl dInd := by
                    cases hcm1 : convertMutsIndBlock rt hashWordsFn st none addr lc.c ms with
                    | some d1 =>
                      rw [hcm1] at hdOpt; obtain rfl := Option.some.inj hdOpt
                      exact convertMutsIndBlock_nonTwin hi hcm1
                    | none =>
                      rw [hcm1] at hdOpt; dsimp only at hdOpt
                      cases hpl : planDeclsFinalLoop false
                          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                          (listReverseDecl revDs) with
                      | none => rw [hpl] at hdOpt; exact nomatch hdOpt
                      | some acc =>
                        rw [hpl] at hdOpt; dsimp only at hdOpt
                        exact convertMutsIndBlock_nonTwin hi hdOpt
                  have hIndNT : ∀ d ∈ dInd :: revDs, NonTwinDecl d := fun d hm =>
                    (List.mem_cons.mp hm).elim (fun he => he ▸ hdNT) (hrev d)
                  exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ (dInd :: revDs) pre0 hIndNT h
            | false =>
              rw [hi] at h; dsimp only at h
              cases har : mutsAllRecr ms with
              | true =>
                rw [har] at h; dsimp only at h
                split at h
                · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ revDs pre0 hrev h
                · exact nomatch h
              | false =>
                rw [har] at h; dsimp only at h
                cases hcd : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                | none => rw [hcd] at h; exact nomatch h
                | some res =>
                  rw [hcd] at h; dsimp only at h
                  have hcdNT := convertMutsDefnBlock_nonTwin hcd
                  exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ _ _
                    (fun d hm => ((listRevPrependDecl_mem_iff _ _ d).mp hm).elim (hcdNT d) (hrev d)) h

theorem buildDeclsFromLoaded_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold buildDeclsFromLoaded at h
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true st.order with
  | none => rw [hbl] at h; exact nomatch h
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at h; dsimp only at h
    have hdsEq : ds = ds0 := by
      split at h
      · cases h; rfl
      · split at h
        · exact nomatch h
        · split at h
          · cases h; rfl
          · exact nomatch h
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st st.order .empty [] true
      (fun _ hm => nomatch hm) hbl

private theorem planInterleavedLoop_nonTwin_aux (rt : WRoleTable)
    (hashWordsFn : ByteList → Addr64) (st : LoadedEnv) (evPreOk : Bool) :
    ∀ (xs : List Addr64) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      (∀ ds effPre, InterleavedStep.owned ds effPre ∈ revSteps → ∀ d ∈ ds, NonTwinDecl d) →
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps → ∀ d ∈ ds, NonTwinDecl d
  | [], _, _, revSteps, _, _, hrev, h => by
    unfold planInterleavedLoop at h; cases h
    intro ds effPre hm
    exact hrev ds effPre ((listReverseInterleavedStep_mem revSteps _).mp hm)
  | addr :: rest, em, acc, revSteps, _, _, hrev, h => by
    unfold planInterleavedLoop at h
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hst] at h; exact nomatch h
      | some p =>
        obtain ⟨em', cis⟩ := p
        rw [hst] at h; dsimp only at h
        cases cis with
        | nil => exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' _ revSteps hrev h
        | cons c cs =>
          exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' _ _
            (fun ds effPre hm => by
              rcases List.mem_cons.mp hm with hEq | hMem
              · exact nomatch hEq
              · exact hrev ds effPre hMem) h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', dsA, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk dsA) acc dsA with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · have hntA := buildOwnedDeclsAt_nonTwin hbo
            cases dsA with
            | nil =>
              exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' acc' revSteps hrev h
            | cons dH dT =>
              exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' acc' _
                (fun ds effPre hm => by
                  rcases List.mem_cons.mp hm with hEq | hMem
                  · cases hEq; exact hntA
                  · exact hrev ds effPre hMem) h

theorem planInterleavedLoop_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → Addr64}
    {st : LoadedEnv} {evPreOk : Bool} {acc0 : PlanAcc}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    (h : planInterleavedLoop rt hashWordsFn st evPreOk .empty acc0 [] st.order = some (planned, steps)) :
    ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps → ∀ d ∈ ds, NonTwinDecl d :=
  planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk st.order .empty acc0 []
    (fun _ _ hm => nomatch hm) h

private theorem checkBasisDeclFinal_natOps {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
    {env env' : Env .anon} {kind : BasisKind}
    (h : checkBasisDeclFinal (ctx, limit, env) kind = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  split at h
  · exact nomatch h
  · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact refreshFinalEnvCaps_natOps ctx _

private theorem checkDefnValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val jv : Expr .anon} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv val hint = .ok (ctx', limit', env', jv)) :
    ctx'.natOps = ctx.natOps := by
  unfold checkDefnValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 val with
  | error _ => rw [ha] at h; exact nomatch h
  | ok jv0 =>
    rw [ha] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => rw [hi] at h; exact nomatch h
    | ok vty =>
      rw [hi] at h; dsimp only at h
      cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
      | error _ => rw [hd] at h; exact nomatch h
      | ok ok =>
        rw [hd] at h; cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv jv0 hint) with
          | none => rw [hsl] at h; exact nomatch h
          | some lim' =>
            rw [hsl] at h
            have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
            dsimp only at hcEq; rw [← hcEq]
            exact refreshFinalEnvCaps_natOps ctx lim'

private theorem checkThmValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkThmValFinal fuel pre ctx limit env cv val = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkThmValFinal at h
  cases hi1 : inferFinal fuel ctx 0 cv.type with
  | error _ => rw [hi1] at h; exact nomatch h
  | ok stype =>
    rw [hi1] at h; dsimp only at h
    cases hs : ensureSortFinal fuel ctx 0 stype with
    | error _ => rw [hs] at h; exact nomatch h
    | ok u =>
      rw [hs] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases ha : annotateFinal fuel ctx pre 0 val with
      | error _ => rw [ha] at h; exact nomatch h
      | ok jv0 =>
        rw [ha] at h; dsimp only at h
        split at h; · exact nomatch h
        cases hi2 : inferFinal fuel ctx 0 jv0 with
        | error _ => rw [hi2] at h; exact nomatch h
        | ok vty =>
          rw [hi2] at h; dsimp only at h
          cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
          | error _ => rw [hd] at h; exact nomatch h
          | ok ok =>
            rw [hd] at h; cases ok with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv jv0) with
              | none => rw [hsl] at h; exact nomatch h
              | some lim' =>
                rw [hsl] at h
                have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
                dsimp only at hcEq; rw [← hcEq]
                exact refreshFinalEnvCaps_natOps ctx lim'

private theorem checkOpaqueValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv val = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkOpaqueValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 val with
  | error _ => rw [ha] at h; exact nomatch h
  | ok jv0 =>
    rw [ha] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => rw [hi] at h; exact nomatch h
    | ok vty =>
      rw [hi] at h; dsimp only at h
      cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
      | error _ => rw [hd] at h; exact nomatch h
      | ok ok =>
        rw [hd] at h; cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv) with
          | none => rw [hsl] at h; exact nomatch h
          | some lim' =>
            rw [hsl] at h
            have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
            dsimp only at hcEq; rw [← hcEq]
            exact refreshFinalEnvCaps_natOps ctx lim'

theorem checkDeclTrieFinal_natOps {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {d : Declaration .anon}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkDeclTrieFinal at h; dsimp only at h
  split at h; · exact nomatch h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cv' =>
      rw [hcv] at h; dsimp only at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => rw [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        rw [hdv] at h; dsimp only at h
        have h2 := checkDefnValFinal_natOps hdv
        have hcEq : ctx' = ctx2 := by
          split at h; · exact nomatch h
          split at h
          · split at h
            · exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
            · exact nomatch h
          · exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
        rw [hcEq, h2]
  | thmDecl cv value =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cv' => rw [hcv] at h; exact checkThmValFinal_natOps h
  | opaqueDecl cv value =>
    dsimp only at h
    split at h
    · split at h
      · split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok _ => rw [hcv] at h; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
      · exact nomatch h
    · split at h; · exact nomatch h
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at h; exact nomatch h
      | ok cv' => rw [hcv] at h; exact checkOpaqueValFinal_natOps h
  | axiomDecl cv =>
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
      · exact nomatch h
    · split at h
      · split at h
        · split at h; · exact nomatch h
          split at h
          · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
            | error _ => rw [hcv] at h; exact nomatch h
            | ok _ => rw [hcv] at h; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
          · split at h; · exact nomatch h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
        · exact nomatch h
      · split at h; · exact nomatch h
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok cvA =>
          rw [hcv] at h; dsimp only at h
          split at h
          · split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
              exact refreshFinalEnvCaps_natOps ctx _
            · exact nomatch h
          · split at h; · exact nomatch h
            split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
            · exact nomatch h
  | basisDecl kind => exact checkBasisDeclFinal_natOps h
  | indDecl block nP =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hbp : basisPinHitFO block with
    | some kind => rw [hbp] at h; dsimp only at h; exact checkBasisDeclFinal_natOps h
    | none =>
      rw [hbp] at h; dsimp only at h
      split at h
      · split at h; · exact nomatch h
        split at h
        · split at h; · exact nomatch h
          split at h
          · split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
              exact refreshFinalEnvCaps_natOps ctx _
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact checkBasisDeclFinal_natOps h
      | ctor | lift | ind | sound =>
        obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
    · exact nomatch h

theorem advanceAssumedListFinal_natOps_of_true {ctx ctx' : FinalEnv .anon}
    {limit limit' : Nat} {env env' : Env .anon} {cis : List (ConstantInfo .anon)}
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (htrue : ctx'.natOps = true) :
    ctx.natOps = true ∧ (ctx.prim.natAssumed = false → listHasNatOpRoleFO cis = false) := by
  unfold advanceAssumedListFinal at hadv; dsimp only at hadv
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at hadv; exact nomatch hadv
  | some res =>
    obtain ⟨lim1, env1⟩ := res
    rw [hl] at hadv; dsimp only at hadv
    split at hadv
    · have hcEq := congrArg Prod.fst (Option.some.inj hadv)
      dsimp only at hcEq
      by_cases hdis : (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true
      · rw [ite_eq_left hdis] at hcEq
        rw [← hcEq, disableNatOpsFinalEnv_natOps] at htrue
        exact nomatch htrue
      · rw [ite_eq_right hdis] at hcEq
        rw [← hcEq, refreshFinalEnvCaps_natOps] at htrue
        refine ⟨htrue, fun hno => ?_⟩
        cases hhas : listHasNatOpRoleFO cis with
        | false => rfl
        | true =>
          have : (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true := by
            rw [hno, hhas]; rfl
          exact absurd this hdis
    · exact nomatch hadv

private theorem isNatOpRoleKeyFO_of_mem_natOpOrDivMod {k : Key .anon}
    (h : k ∈ natOpNames ∨ k ∈ natDivModNames) :
    isNatOpRoleKeyFO k = true := by
  rcases h with h1 | h2
  · simp only [natOpNames, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem listHasNatOpRoleFO_false_mem {cis : List (ConstantInfo .anon)}
    (hf : listHasNatOpRoleFO cis = false) {c : ConstantInfo .anon} (hc : c ∈ cis) :
    isNatOpRoleKeyFO c.name = false := by
  induction cis with
  | nil => exact nomatch hc
  | cons x xs ih =>
    unfold listHasNatOpRoleFO at hf
    have hboth := Bool.or_eq_false_iff.mp hf
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact hboth.1
    · exact ih hboth.2 hxs

theorem natOpGuardInv_installIdempSpec_of_noNatOpRole {env : Env .anon}
    {cis : List (ConstantInfo .anon)}
    (hf : listHasNatOpRoleFO cis = false)
    (hnop : NatOpGuardInv env) :
    NatOpGuardInv (installIdempSpec env cis) :=
  natOpGuardInv_installIdempSpec hnop fun c hc hnat _ => by
    have h1 := isNatOpRoleKeyFO_of_mem_natOpOrDivMod hnat
    have h2 := listHasNatOpRoleFO_false_mem hf hc
    rw [h2] at h1; exact nomatch h1

/-- **`twinModels`-free inductive-block freshness (`IndBlockFreshNonTwin`)**:
drops the unused `twinModels` and `projFns` fields of `IndBlockFresh` on the uniform route
(where `NoProjFnNames X` discharges projection-function freshness directly). -/
structure IndBlockFreshNonTwin (X : Env .anon) (block : List (ConstantInfo .anon)) (nP : Nat) : Prop where
  members : ∀ ci ∈ block, X.find? ci.name = none
  projTables : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
    X.find? (projTableName ci.name) = none

theorem IndBlockFresh.toNonTwin {X : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : IndBlockFresh X block nP) : IndBlockFreshNonTwin X block nP :=
  ⟨h.members, h.projTables⟩

theorem IndBlockFreshNonTwin.toUniform {X : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : IndBlockFreshNonTwin X block nP) (hnpf : NoProjFnNames X) :
    UniformBlockFresh X block nP where
  members := fun p₀ hp ms hms => by
    obtain ⟨caps, hmem⟩ := blockParts?_former_info hp hms
    exact h.members _ hmem
  projTables := fun p₀ hp ms hms => by
    obtain ⟨caps, hmem⟩ := blockParts?_former_info hp hms
    exact h.projTables _ hmem ⟨ms.cvT, caps, rfl⟩
  projFns := fun _ _ ms _ j => hnpf ms.cvT.name j
  ctors := fun p₀ hp c hc => by
    obtain ⟨_, hmem⟩ := blockParts?_ctor_mem hp hc
    exact h.members _ hmem
  recs := fun p₀ hp rc hrc => by
    obtain ⟨_, _, _, hmem⟩ := blockParts?_rec_info hp hrc
    exact h.members _ hmem

/-- **`NoLateModel`-free uniform inductive weakening (`declUniformRunJ_weaken_coherent_nonTwin`)**:
weakens `DeclUniformRunJ rulesJND Rules.RedND` along `EnvExtCoherent` using ONLY `EnvWF env`,
`IndBlockFreshNonTwin X block nP`, `NoProjFnNames X`, and `indShapeOk` — ZERO `NoLateModel`! -/
theorem declUniformRunJ_weaken_coherent_nonTwin {env env₂ X : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat}
    (hwf : EnvWF env)
    (hx : EnvExtCoherent env X)
    (hfresh : IndBlockFreshNonTwin X block nP)
    (hnpf : NoProjFnNames X)
    (hshape : indShapeOk env.find? block = true)
    (h : DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclUniformRunJ Semantics.rulesJND Rules.RedND X block nP ⟨added ++ X.consts⟩ :=
  DeclUniformRunJ.weakenU envRelU_envExtCoherent judgeRelU_rulesJND
    (fun hx' => thmProjStableU_envExtCoherent hx') hx
    (hfresh.toUniform hnpf)
    (fun hk => (hwf _ (List.mem_of_find?_eq_some hk)).2.2.1)
    hshape h

/-- **`NoLateModel`-free declaration weakening (`declRunJ_rulesJNDIn_weaken_nonTwin`)**:
weakens any `NonTwinDecl d` along `EnvExtCoherent env X` using ONLY `EnvWF env`, `DeclFresh X d`,
`IndBlockFreshNonTwin X block nP`, `NoProjFnNames X`, and `indShapeOk` — ZERO `NoLateModel`! -/
theorem declRunJ_rulesJNDIn_weaken_nonTwin {env env' X : Env .anon} {d : Declaration .anon}
    (hwf : EnvWF env) (hx : EnvExtCoherent env X)
    (_hnt : NonTwinDecl d)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFreshNonTwin X block nP)
    (hnpf : NoProjFnNames X)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env') :
    env' = env ∨
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      DeclRunJ Semantics.rulesJND (DeclUniformRunJ Semantics.rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
        (fun b _ heq => by cases heq; rw [hpin]; exact nofun) hrun
    | none =>
      have hrun' : DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP env' := by
        simp only [DeclRunJ, hpin] at hrun; exact hrun
      obtain ⟨added, henv', hX⟩ :=
        declUniformRunJ_weaken_coherent_nonTwin hwf hx (hfreshInd block nP rfl hpin) hnpf
          (hshape block nP rfl) hrun'
      exact Or.inr ⟨added, henv', by simp only [DeclRunJ, hpin]; exact hX⟩
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
      (fun _ _ h0 => nomatch h0) hrun

/-- **Move 1 single-declaration owned step gluing (`partition_owned_step_envModelT_move1`)**:
combines ALL Move 1 weakenings simultaneously:
- `EnvExtCoherent envLeaf X` (F44 Gap 1 — non-`Prop` `ProjTable.guards` canonized);
- `ctx.natOps = true → NatOpGuardInv envLeaf` (F55/F60 — vacuous when `ctx.natOps = false`);
- `PrimEnableValidND ctx.prim X` (glued-`X` only, ZERO leaf `primValid`);
- `NonTwinDecl d ∨ NoLateModel envLeaf X` (ZERO `NoLateModel` for every `IxCCAiur.IxVM` declaration!). -/
theorem partition_owned_step_envModelT_move1 {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {envLeaf envLeaf' X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hntOrNlm : (NonTwinDecl d ∧
        (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP)) ∨
      (NoLateModel envLeaf X ∧
        (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP)))
    (hfresh : DeclFresh X d)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      PrimEnableValidND ctx.prim X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  rcases hntOrNlm with ⟨hnt, hfreshInd⟩ | ⟨hnlm, hfreshInd⟩
  · have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
    obtain ⟨_, _, _, _, _, _, _, hpresAll, hstep⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hcheck
    rcases hstep with rfl | hrun
    · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, hprimX, Or.inl ⟨rfl, rfl⟩⟩
    · have hshape : ∀ block nP, d = .indDecl block nP → indShapeOk envLeaf.find? block = true :=
        fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hcheck
      rcases declRunJ_rulesJNDIn_weaken_nonTwin hwf hx hnt hfresh hfreshInd hnpf hshape hrun with
        rfl | ⟨added, rfl, hXrun⟩
      · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, hprimX, Or.inl ⟨rfl, rfl⟩⟩
      · have hExtX : EnvExt X ⟨added ++ X.consts⟩ := declRunJ_envExt_uniform hXrun
        refine ⟨⟨added ++ X.consts⟩, hExtX,
          hx.append_same (hfreshPt added rfl),
          declStep_preservesTU_rulesJND (uniformStepSound V .verified) hXrun hM,
          declRunJ_preserves_noProjFnNames_uniform hnpf hXrun,
          hprimX.weaken_of_preserved hExtX (hpresAll X added rfl),
          Or.inr ⟨added, rfl, rfl⟩⟩
  · exact partition_owned_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
      hprimX hcheck hx (twinEnvCompat_of_leaf_invariants hwf hrc hnlm) hfresh hfreshInd hfreshPt hnpf hM

/-- Move 1 atomic single-leaf step: strictly generalizes `Ix.Kernel.LeafStepGluedPrim` with
weakened `ctx.natOps = true → NatOpGuardInv envLeaf` AND `NonTwinDecl d ∨ NoLateModel envLeaf X`. -/
inductive LeafStepMove1 : Env .anon → Env .anon → Env .anon → Env .anon → Prop where
  | assumed {envLeaf envLeaf' X : Env .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {cis : List (ConstantInfo .anon)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed envLeaf X cis) :
      LeafStepMove1 envLeaf X envLeaf' X
  | owned {envLeaf envLeaf' X X' : Env .anon}
      {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {d : Declaration .anon}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hntOrNlm : (NonTwinDecl d ∧
          (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP)) ∨
        (NoLateModel envLeaf X ∧
          (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP)))
      (hfresh : DeclFresh X d)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = envLeaf ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      LeafStepMove1 envLeaf X envLeaf' X'
  | ownedIdemp {envLeaf envLeaf' X : Env .anon}
      {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {d : Declaration .anon} {added : List (ConstantInfo .anon)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added) :
      LeafStepMove1 envLeaf X envLeaf' X

/-- Every `LeafStepGluedPrim` embeds into `LeafStepMove1`. -/
theorem LeafStepGluedPrim.toMove1 {envLeaf envLeaf' X X' : Env .anon}
    (h : LeafStepGluedPrim envLeaf X envLeaf' X') :
    LeafStepMove1 envLeaf X envLeaf' X' := by
  cases h with
  | assumed hinv hag hcaps hrc hadv hcoh => exact .assumed hinv hag hcaps hrc hadv hcoh
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    exact .owned hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop) hprimX hcheck (Or.inr ⟨hnlm, hfreshInd⟩)
      hfresh hfreshPt hXeq
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hadded hcoh =>
    exact .ownedIdemp hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop) hprimX hcheck hadded hcoh

inductive LeafScheduleMove1 (envLeaf₀ X₀ : Env .anon) : Env .anon → Env .anon → Prop where
  | refl : LeafScheduleMove1 envLeaf₀ X₀ envLeaf₀ X₀
  | step {env₁ X₁ env₂ X₂ : Env .anon} :
      LeafScheduleMove1 envLeaf₀ X₀ env₁ X₁ →
      LeafStepMove1 env₁ X₁ env₂ X₂ →
      LeafScheduleMove1 envLeaf₀ X₀ env₂ X₂

theorem LeafScheduleMove1.trans {e0 X0 e1 X1 e2 X2 : Env .anon}
    (h1 : LeafScheduleMove1 e0 X0 e1 X1) (h2 : LeafScheduleMove1 e1 X1 e2 X2) :
    LeafScheduleMove1 e0 X0 e2 X2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

theorem leafStepMove1_envModelT {V : Type w} [SetTheory V]
    {envLeaf envLeaf' X X' : Env .anon}
    (hstep : LeafStepMove1 envLeaf X envLeaf' X')
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hcoh
    exact ⟨EnvExt.refl X, hM, hnpf, hx'⟩
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hntOrNlm hfresh hfreshPt hXeq =>
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, _, hrel₁⟩ :=
      partition_owned_step_envModelT_move1 hinv hwfT hag hnla hcaps hwf hrc hnop hprimX
        hcheck hx hntOrNlm hfresh hfreshPt hnpf hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env .anon => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env .anon => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have ha : a1 = a2 := list_append_cancel_right_pg (congrArg Env.consts (h1.symm.trans h2))
          subst ha; rfl
    subst hEqX
    exact ⟨hXX₁, hM₁, hnpf₁, hx₁⟩
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
        hprimX hcheck hx hadded hcoh hM
    exact ⟨EnvExt.refl X, hM', hnpf, hx'⟩

inductive PartitionStepMove1 (n : Nat) :
    (Fin n → Env .anon) → Env .anon → (Fin n → Env .anon) → Env .anon → Prop where
  | ofLeaf (k : Fin n) {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
      (hstep : LeafStepMove1 (leafEnvs k) X envLeaf' X') :
      PartitionStepMove1 n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X'

inductive PartitionScheduleFromMove1 (n : Nat) (X₀ : Env .anon) :
    (Fin n → Env .anon) → Env .anon → Prop where
  | empty : PartitionScheduleFromMove1 n X₀ (fun _ => Env.empty) X₀
  | step {leafEnvs leafEnvs' : Fin n → Env .anon} {X X' : Env .anon} :
      PartitionScheduleFromMove1 n X₀ leafEnvs X →
      PartitionStepMove1 n leafEnvs X leafEnvs' X' →
      PartitionScheduleFromMove1 n X₀ leafEnvs' X'

theorem LeafScheduleMove1.liftToPartitionFrom {n : Nat} {X₀ : Env .anon} (k : Fin n)
    {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
    (hpart : PartitionScheduleFromMove1 n X₀ leafEnvs X)
    (hleaf : LeafScheduleMove1 (leafEnvs k) X envLeaf' X') :
    PartitionScheduleFromMove1 n X₀ (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j; by_cases hjk : j = k <;> simp [hjk]
    rw [hfun]; exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStepMove1 ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionScheduleFromMove1.step ih (PartitionStepMove1.ofLeaf k hstepAt)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j; by_cases hjk : j = k <;> simp [hjk]
    rw [hfun] at hnext; exact hnext

theorem partitionScheduleFromMove1_envModelT (W : Type u) [SetTheory W] {n : Nat}
    {X₀ : Env .anon} {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hM0 : EnvModelTU W .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hsched : PartitionScheduleFromMove1 n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelTU W .verified X ∧ NoProjFnNames X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, hnpf0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih =>
      cases hstep with
      | ofLeaf k hleaf =>
        obtain ⟨hXX', hM', hnpf', hx'⟩ := leafStepMove1_envModelT hleaf ih.2.1 ih.1 (ih.2.2 k)
        refine ⟨hM', hnpf', fun j => ?_⟩
        dsimp only
        by_cases hjk : j = k
        · rw [ite_eq_left hjk]; exact hx'
        · rw [ite_eq_right hjk]; exact (ih.2.2 j).trans (EnvExtCoherent.of_envExt hXX')
  obtain ⟨hM, _, hExt⟩ := hcore
  have hMT : EnvModelT W .verified X := hM.toT
  have hM' := hMT
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hMT, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

theorem partitionScheduleFromMove1_const_origin {n : Nat} {X₀ X_final : Env .anon}
    {leafEnvs : Fin n → Env .anon}
    (hSched : PartitionScheduleFromMove1 n X₀ leafEnvs X_final) :
    ∀ c ∈ X_final.consts,
      c ∈ X₀.consts ∨
      ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
        (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
        (envLeaf envLeaf' : Env .anon) (d : Declaration .anon)
        (added : List (ConstantInfo .anon)),
        checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf') ∧
        envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
        c ∈ added := by
  induction hSched with
  | empty => intro c hc; exact Or.inl hc
  | @step _ _ _ _ _ hst ih =>
    intro c hc
    cases hst with
    | ofLeaf _ hleaf =>
      cases hleaf with
      | assumed _ _ _ _ _ _ => exact ih c hc
      | ownedIdemp _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
      | owned _ _ _ _ _ _ _ _ _ hcheck _ _ _ hXeq =>
        rcases hXeq with ⟨_, rfl⟩ | ⟨added, hEnvEq, hX'Eq⟩
        · exact ih c hc
        · rw [hX'Eq] at hc
          rcases List.mem_append.mp hc with hInAdd | hInPrev
          · exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, added, hcheck, hEnvEq, hInAdd⟩
          · exact ih c hInPrev

/-! ### 8.2 Constructive `addedSlice`, `AssumedBatchCoherentMove1`, & Step-Level Gluing Builders -/

/-- Exact slice of constants prepended when advancing a leaf environment from `envLeaf` to `env1`. -/
def addedSlice (envLeaf env1 : Env .anon) : List (ConstantInfo .anon) :=
  env1.consts.take (env1.consts.length - envLeaf.consts.length)

theorem addedSlice_append (envLeaf : Env .anon) (added : List (ConstantInfo .anon)) :
    addedSlice envLeaf ⟨added ++ envLeaf.consts⟩ = added := by
  unfold addedSlice
  simp only [List.length_append, Nat.add_sub_cancel]
  exact List.take_left

theorem addedSlice_self (envLeaf : Env .anon) : addedSlice envLeaf envLeaf = [] := by
  unfold addedSlice; simp only [Nat.sub_self, List.take_zero]

/-- **`NoLateModel`-free freshness predicate for a Move 1 owned declaration step.** -/
def OwnedDeclFreshMove1 (X : Env .anon) (d : Declaration .anon)
    (added : List (ConstantInfo .anon)) : Prop :=
  DeclFresh X d ∧
  (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP) ∧
  (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)


end Move1PartitionDischarge

section Move1ConstructiveDischarge

open Ix.Kernel.Cached

/-! ### 8.6.2 Pure Kernel Glued-Env Invariants (`AuxOwnedByInd`, `BasisClosed`) & `checkDeclTrieFinal` Added-Slice Characterization -/

/-- **Auxiliary-key ownership invariant (`AuxOwnedByInd`)**:
every `projTableName T` stored in `X` has its owning inductive `T` already stored in `X`,
and no `projFnName T j` is ever stored in `X` (`checkConstantValFinal` / `checkConstantValFast`
rejects both `projTableName` and `projFnName`, and `checkStructProjTableFast` only emits
`.projInfo` alongside its inductive `T`). -/
structure AuxOwnedByInd (X : Env .anon) : Prop where
  projTable : ∀ T, X.find? T = none → X.find? (projTableName T) = none
  noProjFn : ∀ T j, X.find? (projFnName T j) = none
  onlyProj : ∀ T c, X.find? (projTableName T) = some c → ∃ tbl, c = .projInfo tbl

/-- **Atomic basis-family invariant (`BasisClosed`)**:
every pinned `BasisKind` (`Nat`, `Eq`, `PUnit`, `Empty`, `False`, `Quot`) is either wholly installed
verbatim in `X` or wholly absent from `X`, and never carries a `projTableName` entry in `X`. -/
structure BasisClosed (X : Env .anon) : Prop where
  allOrNone : ∀ bk : BasisKind,
    (∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = some c) ∨
    (∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = none)
  noProjTable : ∀ bk : BasisKind, ∀ c ∈ (bk.declsA (md := .anon)),
    X.find? (projTableName c.name) = none

theorem auxOwnedByInd_empty : AuxOwnedByInd (Env.empty (md := .anon)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => nomatch h⟩

theorem basisClosed_empty : BasisClosed (Env.empty (md := .anon)) :=
  ⟨fun _ => Or.inr (fun _ _ => rfl), fun _ _ _ => rfl⟩

theorem keyIsProjFnShapeFO_projTableName (T : Key .anon) :
    keyIsProjFnShapeFO (projTableName T) = true := rfl

theorem keyIsProjFnShapeFO_projFnName (T : Key .anon) (j : Nat) :
    keyIsProjFnShapeFO (projFnName T j) = true := rfl

theorem ne_projTableName_of_keyIsProjFnShapeFO_false {k : Key .anon}
    (h : keyIsProjFnShapeFO k = false) (T : Key .anon) : k ≠ projTableName T := by
  intro hEq; rw [hEq, keyIsProjFnShapeFO_projTableName] at h; exact nomatch h

theorem ne_projFnName_of_keyIsProjFnShapeFO_false {k : Key .anon}
    (h : keyIsProjFnShapeFO k = false) (T : Key .anon) (j : Nat) : k ≠ projFnName T j := by
  intro hEq; rw [hEq, keyIsProjFnShapeFO_projFnName] at h; exact nomatch h

theorem projTableName_ne_projFnName (T₁ T₂ : Key .anon) (j : Nat) :
    projTableName T₁ ≠ projFnName T₂ j := by
  intro hEq; cases hEq

theorem basisKind_declsA_disjoint {bk₁ bk₂ : BasisKind} (hne : bk₁ ≠ bk₂) :
    ∀ c₁ ∈ (bk₁.declsA (md := .anon)), ∀ c₂ ∈ (bk₂.declsA (md := .anon)), c₁.name ≠ c₂.name := by
  cases bk₁ <;> cases bk₂
  all_goals first
    | exact absurd rfl hne
    | (intro c₁ h1 c₂ h2
       simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
       rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
         rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem basisKind_declsA_nodup (bk : BasisKind) :
    ((bk.declsA (md := .anon)).map ConstantInfo.name).Nodup := by
  cases bk <;> decide

theorem basisKind_declsA_keyIsProjFnShapeFO_false (bk : BasisKind) :
    ∀ c ∈ (bk.declsA (md := .anon)), keyIsProjFnShapeFO c.name = false := by
  cases bk <;> intro c hc <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ne_basis_of_not_reserved {k : Key .anon}
    (h : keyListContainsFO reservedBasisNames k = false) (bk : BasisKind) :
    ∀ b ∈ (bk.declsA (md := .anon)), k ≠ b.name := by
  intro b hb hEq
  rw [hEq] at h
  have hRes := basisKind_declsA_all_reserved bk b hb
  rw [hRes] at h; exact nomatch h

private theorem env_find?_append_of_mem_left_nodup {xs : List (ConstantInfo .anon)} {X : Env .anon}
    (hnodup : (xs.map ConstantInfo.name).Nodup) {c : ConstantInfo .anon} (hc : c ∈ xs) :
    (⟨xs ++ X.consts⟩ : Env .anon).find? c.name = some c := by
  induction xs with
  | nil => exact nomatch hc
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hc with rfl | hrest
    · rw [List.cons_append, Env.find?_cons]; simp only [↓reduceIte]
    · rw [List.cons_append, Env.find?_cons]
      have hne : a.name ≠ c.name := fun hEq =>
        hnodup.1 (hEq ▸ List.mem_map.mpr ⟨c, hrest, rfl⟩)
      simp only [hne, ↓reduceIte]
      exact ih hnodup.2 hrest

namespace Internal
theorem env_find?_append_eq_right {xs : List (ConstantInfo .anon)} {X : Env .anon}
    {k : Key .anon} (hnone : ∀ c ∈ xs, c.name ≠ k) :
    (⟨xs ++ X.consts⟩ : Env .anon).find? k = X.find? k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons]
    have hne : a.name ≠ k := hnone a List.mem_cons_self
    simp only [hne, ↓reduceIte]
    exact ih (fun c hc => hnone c (List.mem_cons_of_mem _ hc))
end Internal

namespace Internal
theorem env_find?_append_isSome_of_mem {xs : List (ConstantInfo .anon)} {X : Env .anon}
    {c : ConstantInfo .anon} (hc : c ∈ xs) :
    ((⟨xs ++ X.consts⟩ : Env .anon).find? c.name).isSome = true := by
  induction xs with
  | nil => exact nomatch hc
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons]
    by_cases hEq : a.name = c.name
    · simp only [hEq, ↓reduceIte]; rfl
    · simp only [hEq, ↓reduceIte]
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact absurd rfl hEq
      · exact ih hrest
end Internal

private theorem envExt_append_of_fresh_noBackTable {xs : List (ConstantInfo .anon)} {X : Env .anon}
    (hfresh : ∀ c ∈ xs, X.find? c.name = none)
    (hnoBack : ∀ c ∈ xs, ∀ T cv caps, X.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExt X ⟨xs ++ X.consts⟩ where
  find := fun {k} {c} hf => by
    rw [env_find?_append_eq_right]
    · exact hf
    · intro a ha hEq
      have hn := hfresh a ha
      rw [hEq, hf] at hn; exact nomatch hn
  tables := fun {T} {cv} {caps} hf =>
    env_find?_append_eq_right (fun c hc => hnoBack c hc T cv caps hf)

/-- Facts extracted directly from `checkConstantValFinal` (purely syntactic, zero `SetTheory`). -/
private theorem checkConstantValFinal_props {fuel : Nat} {pre : Bool} {ctx : FinalEnv .anon}
    {limit : Nat} {cv cvA : ConstantVal .anon}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cvA) :
    cvA.name = cv.name ∧
    (indexedFind? ctx.trie limit cv.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkConstantValFinal at h
  cases h1 : (indexedFind? ctx.trie limit cv.name).isSome with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : keyListContainsFO reservedBasisNames cv.name with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : keyIsProjFnShapeFO cv.name with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hname : cvA.name = cv.name := by
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          cases han : annotateFinal fuel ctx pre 0 cv.type with
          | error _ => rw [han] at h; exact nomatch h
          | ok ty' =>
            rw [han] at h; dsimp only at h
            split at h; · exact nomatch h
            cases hinf : inferFinal fuel ctx 0 ty' with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok st =>
              rw [hinf] at h; dsimp only at h
              cases hens : ensureSortFinal fuel ctx 0 st with
              | error _ => rw [hens] at h; exact nomatch h
              | ok _ =>
                rw [hens] at h
                obtain rfl := SilentM.ok.inj h
                rfl
        exact ⟨hname, rfl, rfl, rfl⟩

/-- Facts extracted directly from `checkConstantValFast` (purely syntactic, zero `SetTheory`). -/
private theorem checkConstantValFast_props {trie : FinalTrie .anon} {cv cvA : ConstantVal .anon}
    {natOps : Bool} (h : checkConstantValFast trie cv natOps = .ok cvA) :
    cvA.name = cv.name ∧
    (indexedFind? trie 0 cv.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkConstantValFast at h
  cases h1 : (indexedFind? trie 0 cv.name).isSome with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : keyListContainsFO reservedBasisNames cv.name with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : keyIsProjFnShapeFO cv.name with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hname : cvA.name = cv.name := by
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          cases han : annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false 0 cv.type with
          | error _ => rw [han] at h; exact nomatch h
          | ok ty' =>
            rw [han] at h; dsimp only at h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            cases hinf : inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 ty' with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok st =>
              rw [hinf] at h; dsimp only at h
              cases hens : ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 st with
              | error _ => rw [hens] at h; exact nomatch h
              | ok _ =>
                rw [hens] at h
                obtain rfl := SilentM.ok.inj h
                rfl
        exact ⟨hname, rfl, rfl, rfl⟩

private theorem checkSumTeleFallbackFast_props {trie : FinalTrie .anon}
    {cv cvTa0 cvTa : ConstantVal .anon} {nA : Nat} {s : Ix.Kernel.Level} {natOps : Bool}
    (h : checkSumTeleFallbackFast trie cv nA cvTa0 natOps = .ok (cvTa, s)) :
    cvTa.name = cv.name ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkSumTeleFallbackFast at h
  cases hwt : whnfTelescopeFast trie natOps 0 nA cvTa0.type with
  | error _ => rw [hwt] at h; exact nomatch h
  | ok r =>
    rw [hwt] at h; dsimp only at h
    cases hcv : checkConstantValFast trie { cv with type := closeTelescope r.1 0 (.sort r.2) } natOps with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cvA =>
      rw [hcv] at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have ⟨hn, _, hr, hp⟩ := checkConstantValFast_props hcv
      exact ⟨hn, hr, hp⟩

private theorem checkSumTeleFast_props {trie : FinalTrie .anon}
    {cv cvTa0 cvTa : ConstantVal .anon} {nA : Nat} {s : Ix.Kernel.Level} {natOps : Bool}
    (h0 : cvTa0.name = cv.name ∧ keyListContainsFO reservedBasisNames cv.name = false ∧
      keyIsProjFnShapeFO cv.name = false)
    (h : checkSumTeleFast trie cv nA cvTa0 natOps = .ok (cvTa, s)) :
    cvTa.name = cv.name ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkSumTeleFast at h
  cases hsp : stripPisFO nA cvTa0.type with
  | none => rw [hsp] at h; exact checkSumTeleFallbackFast_props h
  | some p =>
    obtain ⟨bs, e⟩ := p
    rw [hsp] at h; dsimp only at h
    cases e with
    | sort s' =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
      exact h0
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact checkSumTeleFallbackFast_props h

private theorem checkBlockTeleFast_props {trie : FinalTrie .anon} {nP : Nat}
    {ms : MemberShape .anon} {natOps : Bool} {cvTa : ConstantVal .anon} {s : Ix.Kernel.Level}
    (h : checkBlockTeleFast trie nP ms natOps = .ok (cvTa, s)) :
    cvTa.name = ms.cvT.name ∧
    (indexedFind? trie 0 ms.cvT.name).isSome = false ∧
    keyListContainsFO reservedBasisNames ms.cvT.name = false ∧
    keyIsProjFnShapeFO ms.cvT.name = false := by
  unfold checkBlockTeleFast at h
  cases hcv : checkConstantValFast trie ms.cvT natOps with
  | error _ => rw [hcv] at h; exact nomatch h
  | ok cvTa0 =>
    rw [hcv] at h; dsimp only at h
    obtain ⟨hn0, hfr0, hr0, hp0⟩ := checkConstantValFast_props hcv
    cases hst : checkSumTeleFast trie ms.cvT (nP + ms.nIdx) cvTa0 natOps with
    | error _ => rw [hst] at h; exact nomatch h
    | ok pr =>
      obtain ⟨cvTa', s'⟩ := pr
      rw [hst] at h; dsimp only at h
      obtain ⟨hn', hr', hp'⟩ := checkSumTeleFast_props ⟨hn0, hr0, hp0⟩ hst
      cases hsp : stripPisFO (nP + ms.nIdx) cvTa'.type with
      | none => rw [hsp] at h; exact nomatch h
      | some sp =>
        rw [hsp] at h; dsimp only at h
        cases heq : exprEqFO sp.2 (.sort s') with
        | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
        | true =>
          simp only [heq, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          exact ⟨hn', hfr0, hr', hp'⟩

private theorem checkBlockTelesFast_props {trie : FinalTrie .anon} {nP : Nat} {natOps : Bool} :
    ∀ (ms : List (MemberShape .anon)) {cvs : List (ConstantVal .anon × Ix.Kernel.Level)},
      checkBlockTelesFast trie nP natOps ms = .ok cvs →
      (mapCVPairFstFO cvs).length = ms.length ∧
      (∀ cv ∈ mapCVPairFstFO cvs, ∃ m ∈ ms,
        cv.name = m.cvT.name ∧
        keyListContainsFO reservedBasisNames m.cvT.name = false ∧
        keyIsProjFnShapeFO m.cvT.name = false) ∧
      (∀ m ∈ ms,
        (∃ cv ∈ mapCVPairFstFO cvs, cv.name = m.cvT.name) ∧
        (indexedFind? trie 0 m.cvT.name).isSome = false ∧
        keyListContainsFO reservedBasisNames m.cvT.name = false ∧
        keyIsProjFnShapeFO m.cvT.name = false)
  | [], cvs, h => by
    unfold checkBlockTelesFast at h
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | m :: rest, cvs, h => by
    unfold checkBlockTelesFast at h
    cases h1 : checkBlockTeleFast trie nP m natOps with
    | error _ => rw [h1] at h; exact nomatch h
    | ok r1 =>
      obtain ⟨cv1, s1⟩ := r1
      rw [h1] at h; dsimp only at h
      obtain ⟨hn1, hfr1, hr1, hp1⟩ := checkBlockTeleFast_props h1
      cases h2 : checkBlockTelesFast trie nP natOps rest with
      | error _ => rw [h2] at h; exact nomatch h
      | ok rs =>
        rw [h2] at h
        obtain rfl := SilentM.ok.inj h
        obtain ⟨hlenR, hcvR, hmR⟩ := checkBlockTelesFast_props rest h2
        refine ⟨?_, ?_, ?_⟩
        · simp only [mapCVPairFstFO, List.length_cons, hlenR]
        · intro cv hcv
          simp only [mapCVPairFstFO, List.mem_cons] at hcv
          rcases hcv with rfl | hInR
          · exact ⟨m, List.mem_cons_self, hn1, hr1, hp1⟩
          · obtain ⟨m', hm', h1', h2', h3'⟩ := hcvR cv hInR
            exact ⟨m', List.mem_cons_of_mem _ hm', h1', h2', h3'⟩
        · intro m0 hm0
          rcases List.mem_cons.mp hm0 with rfl | hInR
          · exact ⟨⟨cv1, List.mem_cons_self, hn1⟩, hfr1, hr1, hp1⟩
          · obtain ⟨⟨cv', hcv', hcn'⟩, hfr', hr', hp'⟩ := hmR m0 hInR
            exact ⟨⟨cv', List.mem_cons_of_mem _ hcv', hcn'⟩, hfr', hr', hp'⟩

private theorem consBlockIndsFO_append (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (env : Env .anon),
      ∃ xs, consBlockIndsFO p₁ isRec cvTas i env = ⟨xs ++ env.consts⟩ ∧
        (∀ c ∈ xs, ∃ cv ∈ cvTas, ∃ caps, c = .indInfo cv caps) ∧
        (∀ cv ∈ cvTas, ∃ c ∈ xs, c.name = cv.name)
  | [], _, env => ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cvTa :: rest, i, env => by
    obtain ⟨xs, hEq, hMem, hCov⟩ :=
      consBlockIndsFO_append p₁ isRec rest (i + 1) ⟨.indInfo cvTa (blockCapsAtFO p₁ i isRec) :: env.consts⟩
    refine ⟨xs ++ [.indInfo cvTa (blockCapsAtFO p₁ i isRec)], ?_, ?_, ?_⟩
    · simp only [consBlockIndsFO, hEq, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨cv, hcv, caps, rfl⟩ := hMem c h1
        exact ⟨cv, List.mem_cons_of_mem _ hcv, caps, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact ⟨cvTa, List.mem_cons_self, blockCapsAtFO p₁ i isRec, h2⟩
    · intro cv hcv
      rcases List.mem_cons.mp hcv with rfl | hInR
      · exact ⟨.indInfo cv (blockCapsAtFO p₁ i isRec),
          List.mem_append_right xs List.mem_cons_self, rfl⟩
      · obtain ⟨c, hc, hcn⟩ := hCov cv hInR
        exact ⟨c, List.mem_append_left _ hc, hcn⟩

private theorem checkBlockIndsFast_props {env env₁ : Env .anon} {p : BlockParts .anon}
    {isRec natOps : Bool} {cvTas : List (ConstantVal .anon)} {p₁ : BlockShape .anon}
    (h : checkBlockIndsFast env (mkTrieOfEnv env) p isRec natOps = .ok (env₁, cvTas, p₁)) :
    p₁.members = p.members ∧
    p₁.recs = p.recs ∧
    cvTas.length = p.members.length ∧
    ∃ adInds, env₁ = ⟨adInds ++ env.consts⟩ ∧
      (∀ c ∈ adInds, ∃ ms ∈ p.members, ∃ cv caps,
        c = .indInfo cv caps ∧ cv.name = ms.cvT.name ∧
        keyListContainsFO reservedBasisNames ms.cvT.name = false ∧
        keyIsProjFnShapeFO ms.cvT.name = false) ∧
      (∀ ms ∈ p.members,
        (∃ cT ∈ adInds, cT.name = ms.cvT.name) ∧
        env.find? ms.cvT.name = none ∧
        keyListContainsFO reservedBasisNames ms.cvT.name = false ∧
        keyIsProjFnShapeFO ms.cvT.name = false) := by
  unfold checkBlockIndsFast at h
  cases hm : p.members with
  | nil => rw [hm] at h; exact nomatch h
  | cons ms0 rest =>
    rw [hm] at h; dsimp only at h
    cases h0 : checkBlockTeleFast (mkTrieOfEnv env) p.nP ms0 natOps with
    | error _ => rw [h0] at h; exact nomatch h
    | ok pr0 =>
      obtain ⟨cvTa0, s0⟩ := pr0
      rw [h0] at h; dsimp only at h
      obtain ⟨hn0, hfr0, hr0, hp0⟩ := checkBlockTeleFast_props h0
      cases ht : checkBlockTelesFast (mkTrieOfEnv env) p.nP natOps rest with
      | error _ => rw [ht] at h; exact nomatch h
      | ok cvs =>
        rw [ht] at h; dsimp only at h
        obtain ⟨hlenR, hcvR, hmR⟩ := checkBlockTelesFast_props rest ht
        cases ha : checkBlockAgreeFast (mkTrieOfEnv env) p.nP cvTa0 s0 natOps cvs with
        | error _ => rw [ha] at h; exact nomatch h
        | ok _ =>
          rw [ha] at h; dsimp only at h
          have hinj := SilentM.ok.inj h
          have he1 : env₁ = consBlockIndsFO (blockWithSortFO p.toBlockShape s0) isRec (cvTa0 :: mapCVPairFstFO cvs) 0 env :=
            (congrArg Prod.fst hinj).symm
          have hcvEq : cvTas = cvTa0 :: mapCVPairFstFO cvs := (congrArg (fun x => x.2.1) hinj).symm
          have hpEq : p₁ = blockWithSortFO p.toBlockShape s0 := (congrArg (fun x => x.2.2) hinj).symm
          subst hcvEq; subst hpEq
          have hTrieNone : ∀ k, (indexedFind? (mkTrieOfEnv env) 0 k).isSome = false → env.find? k = none := by
            intro k hk
            rw [mkTrieOfEnv_agree env k] at hk
            cases hf : env.find? k with
            | none => rfl
            | some _ => rw [hf] at hk; exact nomatch hk
          obtain ⟨adInds, hAdEq, hAdMem, hAdCov⟩ :=
            consBlockIndsFO_append (blockWithSortFO p.toBlockShape s0) isRec (cvTa0 :: mapCVPairFstFO cvs) 0 env
          refine ⟨hm, rfl, ?_, adInds, he1.trans hAdEq, ?_, ?_⟩
          · simp only [List.length_cons, hlenR]
          · intro c hc
            obtain ⟨cv, hcv, caps, rfl⟩ := hAdMem c hc
            rcases List.mem_cons.mp hcv with rfl | hInR
            · exact ⟨ms0, List.mem_cons_self, cv, caps, rfl, hn0, hr0, hp0⟩
            · obtain ⟨m', hm', h1', h2', h3'⟩ := hcvR cv hInR
              exact ⟨m', List.mem_cons_of_mem _ hm', cv, caps, rfl, h1', h2', h3'⟩
          · intro ms hms
            rcases List.mem_cons.mp hms with rfl | hInR
            · obtain ⟨cT, hcT, hcTn⟩ := hAdCov cvTa0 List.mem_cons_self
              exact ⟨⟨cT, hcT, hcTn.trans hn0⟩, hTrieNone _ hfr0, hr0, hp0⟩
            · obtain ⟨⟨cv', hcv', hcn'⟩, hfr', hr', hp'⟩ := hmR ms hInR
              obtain ⟨cT, hcT, hcTn⟩ := hAdCov cv' (List.mem_cons_of_mem _ hcv')
              exact ⟨⟨cT, hcT, hcTn.trans hcn'⟩, hTrieNone _ hfr', hr', hp'⟩

private theorem checkBlockCtorFast_props {trie₀ trie₁ : FinalTrie .anon}
    {p : BlockShape .anon} {ms : MemberShape .anon} {cvTa cvC cvCa : ConstantVal .anon}
    {nF : Nat} {natOps sub : Bool} {sorts : List Ix.Kernel.Level}
    (h : checkBlockCtorFast trie₀ trie₁ p ms cvTa cvC nF natOps = .ok (cvCa, sorts, sub)) :
    cvCa.name = cvC.name ∧
    (indexedFind? trie₁ 0 cvC.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cvC.name = false ∧
    keyIsProjFnShapeFO cvC.name = false := by
  unfold checkBlockCtorFast at h
  cases hcv : checkConstantValFast trie₁ cvC natOps with
  | error _ => rw [hcv] at h; exact nomatch h
  | ok cvCa0 =>
    rw [hcv] at h; dsimp only at h
    obtain ⟨hn0, hfr0, hr0, hp0⟩ := checkConstantValFast_props hcv
    have hEq : cvCa = cvCa0 := by
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
    subst hEq
    exact ⟨hn0, hfr0, hr0, hp0⟩

private theorem checkBlockMemberCtorsFast_props {trie₀ trie₁ : FinalTrie .anon}
    {p : BlockShape .anon} {ms : MemberShape .anon} {cvTa : ConstantVal .anon} {natOps : Bool} :
    ∀ (cs : List (ConstantVal .anon × Nat)) {ctorsA : List (ConstantVal .anon × Nat)}
      {sortss : List (List Ix.Kernel.Level)} {sub : Bool},
      checkBlockMemberCtorsFast trie₀ trie₁ p ms cvTa natOps cs = .ok (ctorsA, sortss, sub) →
      (∀ c ∈ ctorsA, ∃ c₀ ∈ cs,
        c.1.name = c₀.1.name ∧
        keyListContainsFO reservedBasisNames c₀.1.name = false ∧
        keyIsProjFnShapeFO c₀.1.name = false) ∧
      (∀ c₀ ∈ cs, (indexedFind? trie₁ 0 c₀.1.name).isSome = false)
  | [], ctorsA, sortss, sub, h => by
    unfold checkBlockMemberCtorsFast at h
    have hinj := SilentM.ok.inj h
    have h1 : ctorsA = [] := (congrArg Prod.fst hinj).symm
    subst h1
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | c :: rest, ctorsA, sortss, sub, h => by
    unfold checkBlockMemberCtorsFast at h
    cases hc1 : checkBlockCtorFast trie₀ trie₁ p ms cvTa c.1 c.2 natOps with
    | error _ => rw [hc1] at h; exact nomatch h
    | ok pr1 =>
      obtain ⟨cvCa, sorts, sub1⟩ := pr1
      rw [hc1] at h; dsimp only at h
      obtain ⟨hn, hfr, hr, hp⟩ := checkBlockCtorFast_props hc1
      cases hrest : checkBlockMemberCtorsFast trie₀ trie₁ p ms cvTa natOps rest with
      | error _ => rw [hrest] at h; exact nomatch h
      | ok pr2 =>
        obtain ⟨ctorsRest, sortssRest, subRest⟩ := pr2
        rw [hrest] at h
        have hinj := SilentM.ok.inj h
        have h1 : ctorsA = (cvCa, c.2) :: ctorsRest := (congrArg Prod.fst hinj).symm
        subst h1
        obtain ⟨hMemR, hFrR⟩ := checkBlockMemberCtorsFast_props rest hrest
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hInR
          · exact ⟨c, List.mem_cons_self, hn, hr, hp⟩
          · obtain ⟨c₀, hc₀, h1', h2', h3'⟩ := hMemR x hInR
            exact ⟨c₀, List.mem_cons_of_mem _ hc₀, h1', h2', h3'⟩
        · intro c₀ hc₀
          rcases List.mem_cons.mp hc₀ with rfl | hInR
          · exact hfr
          · exact hFrR c₀ hInR

private theorem checkBlockCtorsFast_props {trie₀ trie₁ : FinalTrie .anon}
    {p : BlockShape .anon} {natOps : Bool} :
    ∀ (members : List (MemberShape .anon)) (cvTas : List (ConstantVal .anon))
      {ctorsAs : List (List (ConstantVal .anon × Nat))}
      {sortsss : List (List (List Ix.Kernel.Level))} {sub : Bool},
      cvTas.length = members.length →
      checkBlockCtorsFast trie₀ trie₁ p natOps members cvTas = .ok (ctorsAs, sortsss, sub) →
      (∀ ctorsA ∈ ctorsAs, ∀ c ∈ ctorsA, ∃ ms ∈ members, ∃ c₀ ∈ ms.ctors,
        c.1.name = c₀.1.name ∧
        keyListContainsFO reservedBasisNames c₀.1.name = false ∧
        keyIsProjFnShapeFO c₀.1.name = false) ∧
      (∀ ms ∈ members, ∀ c₀ ∈ ms.ctors, (indexedFind? trie₁ 0 c₀.1.name).isSome = false)
  | [], [], ctorsAs, sortsss, sub, _, h => by
    unfold checkBlockCtorsFast at h
    have h1 : ctorsAs = [] := (congrArg Prod.fst (SilentM.ok.inj h)).symm
    subst h1
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | [], _ :: _, _, _, _, hlen, _ => nomatch hlen
  | _ :: _, [], _, _, _, hlen, _ => nomatch hlen
  | ms :: restM, cvTa :: restC, ctorsAs, sortsss, sub, hlen, h => by
    unfold checkBlockCtorsFast at h; dsimp only at h
    cases hc1 : checkBlockMemberCtorsFast trie₀ trie₁ p ms cvTa natOps ms.ctors with
    | error _ => rw [hc1] at h; exact nomatch h
    | ok pr1 =>
      obtain ⟨ctorsA, sortss, sub1⟩ := pr1
      rw [hc1] at h; dsimp only at h
      obtain ⟨hMem1, hFr1⟩ := checkBlockMemberCtorsFast_props ms.ctors hc1
      cases hrest : checkBlockCtorsFast trie₀ trie₁ p natOps restM restC with
      | error _ => rw [hrest] at h; exact nomatch h
      | ok pr2 =>
        obtain ⟨restCtors, restSorts, restSub⟩ := pr2
        rw [hrest] at h
        have h1 : ctorsAs = ctorsA :: restCtors := (congrArg Prod.fst (SilentM.ok.inj h)).symm
        subst h1
        have hlenR : restC.length = restM.length := Nat.succ.inj hlen
        obtain ⟨hMemR, hFrR⟩ := checkBlockCtorsFast_props restM restC hlenR hrest
        refine ⟨?_, ?_⟩
        · intro cs hcs c hc
          rcases List.mem_cons.mp hcs with rfl | hInR
          · obtain ⟨c₀, hc₀, h1', h2', h3'⟩ := hMem1 c hc
            exact ⟨ms, List.mem_cons_self, c₀, hc₀, h1', h2', h3'⟩
          · obtain ⟨m', hm', c₀, hc₀, h1', h2', h3'⟩ := hMemR cs hInR c hc
            exact ⟨m', List.mem_cons_of_mem _ hm', c₀, hc₀, h1', h2', h3'⟩
        · intro m0 hm0 c₀ hc₀
          rcases List.mem_cons.mp hm0 with rfl | hInR
          · exact hFr1 c₀ hc₀
          · exact hFrR m0 hInR c₀ hc₀

private theorem consSumCtors_append (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal .anon × Nat)) (env : Env .anon),
      ∃ xs, consSumCtors nP ctorsA env = ⟨xs ++ env.consts⟩ ∧
        ∀ c ∈ xs, ∃ p ∈ ctorsA, c = .ctorInfo p.1 nP p.2
  | [], env => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | p :: rest, env => by
    obtain ⟨xs, hEq, hMem⟩ := consSumCtors_append nP rest ⟨.ctorInfo p.1 nP p.2 :: env.consts⟩
    refine ⟨xs ++ [.ctorInfo p.1 nP p.2], ?_, ?_⟩
    · simp only [consSumCtors, hEq, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := hMem c h1
        exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact ⟨p, List.mem_cons_self, h2⟩

private theorem consBlockCtors_append (nP : Nat) :
    ∀ (ctorsAs : List (List (ConstantVal .anon × Nat))) (env : Env .anon),
      ∃ xs, consBlockCtors nP ctorsAs env = ⟨xs ++ env.consts⟩ ∧
        ∀ c ∈ xs, ∃ ctorsA ∈ ctorsAs, ∃ p ∈ ctorsA, c = .ctorInfo p.1 nP p.2
  | [], env => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | ctorsA :: rest, env => by
    obtain ⟨xs1, hEq1, hMem1⟩ := consSumCtors_append nP ctorsA env
    obtain ⟨xs2, hEq2, hMem2⟩ := consBlockCtors_append nP rest (consSumCtors nP ctorsA env)
    refine ⟨xs2 ++ xs1, ?_, ?_⟩
    · simp only [consBlockCtors]; rw [hEq2, hEq1, List.append_assoc]
    · intro c hc
      rcases List.mem_append.mp hc with h2 | h1
      · obtain ⟨ca, hca, p, hp, rfl⟩ := hMem2 c h2
        exact ⟨ca, List.mem_cons_of_mem _ hca, p, hp, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hMem1 c h1
        exact ⟨ctorsA, List.mem_cons_self, p, hp, rfl⟩

private theorem classStreamRecsFast_props {trie : FinalTrie .anon} {natOps : Bool} :
    ∀ (rcs : List (RecShape .anon)) {cvRis : List (ConstantVal .anon)},
      classStreamRecsFast trie natOps rcs = .ok cvRis →
      ∀ rc ∈ rcs, (indexedFind? trie 0 rc.cvR.name).isSome = false
  | [], _, _, _, hm => nomatch hm
  | rc :: rest, cvRis, h, rc0, hm => by
    unfold classStreamRecsFast at h
    cases h1 : checkConstantValFast trie rc.cvR natOps with
    | error _ => rw [h1] at h; exact nomatch h
    | ok cv =>
      rw [h1] at h; dsimp only at h
      cases h2 : classStreamRecsFast trie natOps rest with
      | error _ => rw [h2] at h; exact nomatch h
      | ok cvs =>
        rcases List.mem_cons.mp hm with rfl | hInR
        · exact (checkConstantValFast_props h1).2.1
        · exact classStreamRecsFast_props rest h2 rc0 hInR

private theorem classRecTyOkFast_props {trie : FinalTrie .anon} {g : ClassGen .anon} {k c : Nat}
    {rc : RecShape .anon} {cvRi cvG : ConstantVal .anon} {natOps : Bool}
    (h : classRecTyOkFast trie g k rc cvRi c natOps = .ok cvG) :
    cvG.name = rc.cvR.name ∧
    keyListContainsFO reservedBasisNames rc.cvR.name = false ∧
    keyIsProjFnShapeFO rc.cvR.name = false := by
  unfold classRecTyOkFast at h; dsimp only at h
  cases hm : (g.cls.getD c default).member <;> rw [hm] at h <;> dsimp only at h
  all_goals
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · cases hg : classGenRecTyFO g c with
        | none => rw [hg] at h; exact nomatch h
        | some gty =>
          rw [hg] at h; dsimp only at h
          cases hcv : checkConstantValFast trie { name := rc.cvR.name, levelParams := rc.cvR.levelParams, type := gty } natOps with
          | error _ => rw [hcv] at h; exact nomatch h
          | ok cvG0 =>
            rw [hcv] at h; dsimp only at h
            obtain ⟨hn0, _, hr0, hp0⟩ := checkConstantValFast_props hcv
            split at h
            · exact nomatch h
            · cases hdeq : isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cvRi.type cvG0.type with
              | error _ => rw [hdeq] at h; exact nomatch h
              | ok ok =>
                rw [hdeq] at h; dsimp only at h
                cases ok with
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
                | true =>
                  simp only [↓reduceIte] at h
                  obtain rfl := SilentM.ok.inj h
                  exact ⟨hn0, hr0, hp0⟩

private theorem classRecTysOkFast_props {trie : FinalTrie .anon} {g : ClassGen .anon} {k : Nat}
    {natOps : Bool} :
    ∀ (rcs : List (RecShape .anon)) (cvs : List (ConstantVal .anon)) (cs : List Nat)
      {cvGs : List (ConstantVal .anon)},
      classRecTysOkFast trie g k natOps rcs cvs cs = .ok cvGs →
      ∀ cvG ∈ cvGs, ∃ rc ∈ rcs,
        cvG.name = rc.cvR.name ∧
        keyListContainsFO reservedBasisNames rc.cvR.name = false ∧
        keyIsProjFnShapeFO rc.cvR.name = false
  | [], [], [], cvGs, h, cvG, hm => by
    unfold classRecTysOkFast at h
    obtain rfl := SilentM.ok.inj h
    exact nomatch hm
  | [], [], _ :: _, _, h, _, _ => nomatch h
  | [], _ :: _, _, _, h, _, _ => nomatch h
  | _ :: _, [], _, _, h, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, h, _, _ => nomatch h
  | rc :: rcs, cvRi :: cvs, c :: cs, cvGs, h, cvG, hm => by
    unfold classRecTysOkFast at h; dsimp only at h
    cases h1 : classRecTyOkFast trie g k rc cvRi c natOps with
    | error _ => rw [h1] at h; exact nomatch h
    | ok x =>
      rw [h1] at h; dsimp only at h
      cases h2 : classRecTysOkFast trie g k natOps rcs cvs cs with
      | error _ => rw [h2] at h; exact nomatch h
      | ok xs =>
        rw [h2] at h
        obtain rfl := SilentM.ok.inj h
        rcases List.mem_cons.mp hm with rfl | hInR
        · obtain ⟨hn, hr, hp⟩ := classRecTyOkFast_props h1
          exact ⟨rc, List.mem_cons_self, hn, hr, hp⟩
        · obtain ⟨rc', hrc', hn, hr, hp⟩ := classRecTysOkFast_props rcs cvs cs h2 cvG hInR
          exact ⟨rc', List.mem_cons_of_mem _ hrc', hn, hr, hp⟩

private theorem classRecsRulesOkFast_props {trieT trieR : FinalTrie .anon} {g : ClassGen .anon}
    {recCls : List Nat} {cvGsAll : List (ConstantVal .anon)} {pw : PropWhen} {natOps : Bool} :
    ∀ (cvs : List (ConstantVal .anon)) (cs : List Nat)
      {out : List (ConstantVal .anon × TargetMajor .anon × List (Ix.Kernel.Expr .anon))},
      classRecsRulesOkFast trieT trieR g recCls cvGsAll pw natOps cvs cs = .ok out →
      ∀ x ∈ out, x.1 ∈ cvs
  | [], _, out, h, _, hm => by
    unfold classRecsRulesOkFast at h; obtain rfl := SilentM.ok.inj h; exact nomatch hm
  | _ :: _, [], out, h, _, hm => by
    unfold classRecsRulesOkFast at h; obtain rfl := SilentM.ok.inj h; exact nomatch hm
  | cvG :: cvs, c :: cs, out, h, x, hm => by
    unfold classRecsRulesOkFast at h; dsimp only at h
    cases h1 : classRulesOkFast trieT trieR g recCls cvGsAll cvG pw c natOps (g.ctors.getD c []) with
    | error _ => rw [h1] at h; exact nomatch h
    | ok rhss =>
      rw [h1] at h; dsimp only at h
      cases h2 : classRecsRulesOkFast trieT trieR g recCls cvGsAll pw natOps cvs cs with
      | error _ => rw [h2] at h; exact nomatch h
      | ok xs =>
        rw [h2] at h
        obtain rfl := SilentM.ok.inj h
        rcases List.mem_cons.mp hm with rfl | hInR
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (classRecsRulesOkFast_props cvs cs h2 x hInR)

private theorem consBlockRecsTIdx_append (trie : FinalTrie .anon) (p : BlockShape .anon) :
    ∀ (m : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Ix.Kernel.Expr .anon)))
      (env : Env .anon),
      ∃ xs, consBlockRecsTIdx trie p m out env = ⟨xs ++ env.consts⟩ ∧
        ∀ c ∈ xs, ∃ x ∈ out, ∃ mI rP rls, c = .recInfo x.1 mI rP rls
  | _, [], env => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | m, (cv, M, rhss) :: rest, env => by
    obtain ⟨xs, hEq, hMem⟩ := consBlockRecsTIdx_append trie p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRulesIdx trie cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: env.consts⟩
    refine ⟨xs ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
      (tgtStoredRulesIdx trie cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)], ?_, ?_⟩
    · simp only [consBlockRecsTIdx, hEq, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨x, hx, mI, rP, rls, rfl⟩ := hMem c h1
        exact ⟨x, List.mem_cons_of_mem _ hx, mI, rP, rls, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact ⟨(cv, M, rhss), List.mem_cons_self, _, _, _, h2⟩

private theorem checkStructProjTableFast_props {T C : Key .anon} {lps : List LevelParam}
    {nP nF off : Nat} {resSort : Ix.Kernel.Level} {guards : List Ix.Kernel.Level}
    {cvCa : ConstantVal .anon} {env env' : Env .anon}
    (h : checkStructProjTableFast T C lps nP nF resSort guards off cvCa env = .ok env') :
    ∃ tbl, env' = ⟨.projInfo tbl :: env.consts⟩ ∧ tbl.structName = T := by
  unfold checkStructProjTableFast at h
  cases hb : structProjBodiesFO T nP nF cvCa.type with
  | none => rw [hb] at h; exact nomatch h
  | some bodies =>
    rw [hb] at h; dsimp only at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    obtain rfl := SilentM.ok.inj h
    exact ⟨⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩, rfl, rfl⟩

private theorem checkBlockTablesFast_append (p : BlockShape .anon) (lps : List LevelParam) :
    ∀ (members : List (MemberShape .anon)) (ctorsAss : List (List (ConstantVal .anon × Nat)))
      (sortsss : List (List (List Ix.Kernel.Level))) {env env' : Env .anon},
      checkBlockTablesFast p lps members ctorsAss sortsss env = .ok env' →
      ∃ xs, env' = ⟨xs ++ env.consts⟩ ∧
        ∀ c ∈ xs, ∃ ms ∈ members, ∃ tbl, c = .projInfo tbl ∧ tbl.structName = ms.cvT.name
  | [], _, _, env, env', h => by
    unfold checkBlockTablesFast at h; obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, fun _ hm => nomatch hm⟩
  | ms :: restM, ctorsAss, sortsss, env, env', h => by
    unfold checkBlockTablesFast at h
    have hLift : ∀ {xs}, env' = ⟨xs ++ env.consts⟩ →
        (∀ c ∈ xs, ∃ m ∈ restM, ∃ tbl, c = .projInfo tbl ∧ tbl.structName = m.cvT.name) →
        ∃ ys, env' = ⟨ys ++ env.consts⟩ ∧
          ∀ c ∈ ys, ∃ m ∈ ms :: restM, ∃ tbl, c = .projInfo tbl ∧ tbl.structName = m.cvT.name :=
      fun hEq hM => ⟨_, hEq, fun c hc => by
        obtain ⟨m, hm, tbl, h1, h2⟩ := hM c hc
        exact ⟨m, List.mem_cons_of_mem _ hm, tbl, h1, h2⟩⟩
    cases ctorsAss with
    | nil => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
    | cons ctorsA restC =>
      cases sortsss with
      | nil => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, fun _ hm => nomatch hm⟩
      | cons sortss restS =>
        cases ctorsA with
        | nil =>
          obtain ⟨xs, hEq, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
          exact hLift hEq hM
        | cons cA restCA =>
          cases restCA with
          | cons _ _ =>
            obtain ⟨xs, hEq, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
            exact hLift hEq hM
          | nil =>
            cases sortss with
            | nil =>
              obtain ⟨xs, hEq, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
              exact hLift hEq hM
            | cons sorts restSO =>
              cases restSO with
              | cons _ _ =>
                obtain ⟨xs, hEq, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
                exact hLift hEq hM
              | nil =>
                dsimp only at h
                split at h
                · cases ht : checkStructProjTableFast ms.cvT.name cA.1.name lps p.nP cA.2 p.resSort
                      (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 env with
                  | error _ => rw [ht] at h; exact nomatch h
                  | ok env1 =>
                    rw [ht] at h
                    obtain ⟨tbl, hEq1, hTn⟩ := checkStructProjTableFast_props ht
                    obtain ⟨xs, hEq2, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
                    refine ⟨xs ++ [.projInfo tbl], ?_, ?_⟩
                    · rw [hEq2, hEq1, List.append_assoc, List.singleton_append]
                    · intro c hc
                      rcases List.mem_append.mp hc with h1 | h2
                      · obtain ⟨m, hm, tbl', h1', h2'⟩ := hM c h1
                        exact ⟨m, List.mem_cons_of_mem _ hm, tbl', h1', h2'⟩
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                        exact ⟨ms, List.mem_cons_self, tbl, h2, hTn⟩
                · obtain ⟨xs, hEq, hM⟩ := checkBlockTablesFast_append p lps restM restC restS h
                  exact hLift hEq hM

private theorem blockSplitFO_eq_pg :
    ∀ (bs : List (ConstantInfo .anon)), blockSplitFO bs = blockSplit bs
  | [] => rfl
  | ci :: rest => by
    cases ci with
    | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
      unfold blockSplitFO blockSplit; dsimp only
      rw [blockSplitFO_eq_pg rest]
      cases blockSplit rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | projInfo _ => rfl

private theorem blockSplit_mem_pg :
    ∀ {bs : List (ConstantInfo .anon)} {cvTs cs rs},
      blockSplit bs = some (cvTs, cs, rs) →
      ∀ ci ∈ bs,
        (∃ cv caps, ci = .indInfo cv caps ∧ cv ∈ cvTs) ∨
        (∃ cv nPc nF, ci = .ctorInfo cv nPc nF ∧ (cv, nPc, nF) ∈ cs) ∨
        (∃ cv mI rP rls, ci = .recInfo cv mI rP rls ∧ (cv, mI, rP, rls) ∈ rs)
  | [], _, _, _, _, _, hm => nomatch hm
  | ci0 :: rest, cvTs, cs, rs, hsp, ci, hm => by
    cases ci0 with
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | projInfo _ => exact nomatch hsp
    | indInfo cv caps =>
      unfold blockSplit at hsp
      cases hr : blockSplit rest with
      | none => rw [hr] at hsp; exact nomatch hsp
      | some pr =>
        obtain ⟨ts0, cs0, rs0⟩ := pr; rw [hr] at hsp
        have h0 := Option.some.inj hsp; cases h0
        rcases List.mem_cons.mp hm with rfl | hR
        · exact Or.inl ⟨cv, caps, rfl, List.mem_cons_self⟩
        · rcases blockSplit_mem_pg hr ci hR with ⟨a, b, h1, h2⟩ | ⟨a, b, c, h1, h2⟩ | ⟨a, b, c, d, h1, h2⟩
          · exact Or.inl ⟨a, b, h1, List.mem_cons_of_mem _ h2⟩
          · exact Or.inr (Or.inl ⟨a, b, c, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨a, b, c, d, h1, h2⟩)
    | ctorInfo cv nPc nF =>
      unfold blockSplit at hsp
      cases hr : blockSplit rest with
      | none => rw [hr] at hsp; exact nomatch hsp
      | some pr =>
        obtain ⟨ts0, cs0, rs0⟩ := pr; rw [hr] at hsp
        have h0 := Option.some.inj hsp; cases h0
        rcases List.mem_cons.mp hm with rfl | hR
        · exact Or.inr (Or.inl ⟨cv, nPc, nF, rfl, List.mem_cons_self⟩)
        · rcases blockSplit_mem_pg hr ci hR with ⟨a, b, h1, h2⟩ | ⟨a, b, c, h1, h2⟩ | ⟨a, b, c, d, h1, h2⟩
          · exact Or.inl ⟨a, b, h1, h2⟩
          · exact Or.inr (Or.inl ⟨a, b, c, h1, List.mem_cons_of_mem _ h2⟩)
          · exact Or.inr (Or.inr ⟨a, b, c, d, h1, h2⟩)
    | recInfo cv mI rP rls =>
      unfold blockSplit at hsp
      cases hr : blockSplit rest with
      | none => rw [hr] at hsp; exact nomatch hsp
      | some pr =>
        obtain ⟨ts0, cs0, rs0⟩ := pr; rw [hr] at hsp
        have h0 := Option.some.inj hsp; cases h0
        rcases List.mem_cons.mp hm with rfl | hR
        · exact Or.inr (Or.inr ⟨cv, mI, rP, rls, rfl, List.mem_cons_self⟩)
        · rcases blockSplit_mem_pg hr ci hR with ⟨a, b, h1, h2⟩ | ⟨a, b, c, h1, h2⟩ | ⟨a, b, c, d, h1, h2⟩
          · exact Or.inl ⟨a, b, h1, h2⟩
          · exact Or.inr (Or.inl ⟨a, b, c, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨a, b, c, d, h1, List.mem_cons_of_mem _ h2⟩)

private theorem blockAllCtorsFO_eq_pg :
    ∀ (ms : List (MemberShape .anon)), blockAllCtorsFO ms = (ms.map (·.ctors)).flatten
  | [] => rfl
  | _ :: rest => by simp only [blockAllCtorsFO, List.map_cons, List.flatten_cons, blockAllCtorsFO_eq_pg rest]

private theorem mapRawCtorNamesFO_eq_pg :
    ∀ (cs : List (ConstantVal .anon × Nat × Nat)), mapRawCtorNamesFO cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [mapRawCtorNamesFO, List.map_cons, mapRawCtorNamesFO_eq_pg rest]

private theorem mapCtorNames_eq_pg :
    ∀ (cs : List (ConstantVal .anon × Nat)), mapCtorNames cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [mapCtorNames, List.map_cons, mapCtorNames_eq_pg rest]

private theorem keyListEqFO_eq_pg :
    ∀ (xs ys : List (Key .anon)), keyListEqFO xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold keyListEqFO at h
    rw [Bool.and_eq_true] at h
    have hxy : x = y := beq_iff_eq.mp (by simpa only [keyEqFO_eq] using h.1)
    rw [hxy, keyListEqFO_eq_pg xs ys h.2]

namespace Internal
theorem checkBlockFast_added_props {env env' : Env .anon}
    {nP : Nat} {block : List (ConstantInfo .anon)} {p₀ : BlockParts .anon} {natOps : Bool}
    (hp₀ : blockParts?FO nP block = some p₀)
    (h : checkBlockFast env block p₀ natOps = .ok env') :
    ∃ added,
      env' = ⟨added ++ env.consts⟩ ∧
      (∀ ci ∈ block, env.find? ci.name = none) ∧
      (∀ c ∈ added,
        (c.name ∈ block.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false) ∨
        (∃ T ∈ block.map ConstantInfo.name,
          keyListContainsFO reservedBasisNames T = false ∧
          c.name = projTableName T ∧
          (∃ tbl, c = .projInfo tbl) ∧
          ∃ cT ∈ added, cT.name = T)) ∧
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → cv.name ∈ block.map ConstantInfo.name) := by
  have hp₀' : Ix.Kernel.blockParts? nP block = some p₀ := by rwa [← blockParts?FO_eq]
  have hFindAppendNone : ∀ (xs : List (ConstantInfo .anon)) (e : Env .anon) (k : Key .anon),
      (⟨xs ++ e.consts⟩ : Env .anon).find? k = none → e.find? k = none := by
    intro xs e k hfn
    induction xs with
    | nil => exact hfn
    | cons x rest ih =>
      rw [List.cons_append, Env.find?_cons] at hfn
      split at hfn
      · exact nomatch hfn
      · exact ih hfn
  have hTrieNone : ∀ (e : Env .anon) (k : Key .anon),
      (indexedFind? (mkTrieOfEnv e) 0 k).isSome = false → e.find? k = none := by
    intro e k hk
    rw [mkTrieOfEnv_agree e k] at hk
    cases hf : e.find? k with
    | none => rfl
    | some _ => rw [hf] at hk; exact nomatch hk
  unfold checkBlockFast at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases hpass : checkBlockPassFast env p₀ (blockRawRecFO p₀) natOps with
  | error _ => rw [hpass] at h; exact nomatch h
  | ok q =>
    rw [hpass] at h
    unfold checkBlockPassFast at hpass; dsimp only at hpass
    cases hind : checkBlockIndsFast env (mkTrieOfEnv env) p₀ (blockRawRecFO p₀) natOps with
    | error _ => rw [hind] at hpass; exact nomatch hpass
    | ok prInd =>
      obtain ⟨env₁, cvTas, p₁⟩ := prInd
      rw [hind] at hpass; dsimp only at hpass
      obtain ⟨hp1Mem, hp1Rec, hcvLen, adInds, hEnv1, hIndAd, hIndCov⟩ := checkBlockIndsFast_props hind
      have hpCMem : (p₀.complete p₁).members = p₀.members := hp1Mem
      have hpCRec : (p₀.complete p₁).recs = p₀.recs := hp1Rec
      cases hct : checkBlockCtorsFast (mkTrieOfEnv env) (mkTrieOfEnv env₁) (p₀.complete p₁).toBlockShape
          natOps (p₀.complete p₁).members cvTas with
      | error _ => rw [hct] at hpass; exact nomatch hpass
      | ok prCt =>
        obtain ⟨ctorsAs, sortsss, singleCtorSub⟩ := prCt
        rw [hct] at hpass; dsimp only at hpass
        obtain ⟨hCtMem, hCtFr⟩ := checkBlockCtorsFast_props (p₀.complete p₁).members cvTas
          (by rw [hpCMem]; exact hcvLen) hct
        have hqEq : q.env₁ = env₁ ∧ q.p = p₀.complete p₁ ∧ q.ctorsAs = ctorsAs ∧ q.sortsss = sortsss := by
          split at hpass; · exact nomatch hpass
          split at hpass; · exact nomatch hpass
          split at hpass; · exact nomatch hpass
          split at hpass; · exact nomatch hpass
          obtain rfl := SilentM.ok.inj hpass
          exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hqE1, hqP, hqCt, hqSo⟩ := hqEq
        unfold checkBlockTailFast at h; dsimp only at h
        rw [hqE1, hqP, hqCt, hqSo] at h
        split at h; · exact nomatch h
        cases hgen : genRecCheckFast (mkTrieOfEnv (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁))
            (p₀.complete p₁).toBlockShape (blockNestedBitFO (p₀.complete p₁).toBlockShape q.kinds)
            q.singleCtorSub q.params q.tbl q.rd q.cls q.auxList q.cvTas block natOps with
        | error _ => rw [hgen] at h; exact nomatch h
        | ok prGen =>
          obtain ⟨out, trieR, cvRis⟩ := prGen
          rw [hgen] at h; dsimp only at h
          cases hstr : streamRecsCheckFast trieR (p₀.complete p₁).toBlockShape q.auxList.length
              natOps (p₀.complete p₁).recs out with
          | error _ => rw [hstr] at h; exact nomatch h
          | ok _ =>
            rw [hstr] at h; dsimp only at h
            have hGenFacts :
                targetRecPinsFO (p₀.complete p₁).toBlockShape block = .ok () ∧
                (∀ rc ∈ p₀.recs, (indexedFind? (mkTrieOfEnv (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)) 0 rc.cvR.name).isSome = false) ∧
                (∀ x ∈ out, ∃ rc ∈ p₀.recs,
                  x.1.name = rc.cvR.name ∧
                  keyListContainsFO reservedBasisNames rc.cvR.name = false ∧
                  keyIsProjFnShapeFO rc.cvR.name = false) := by
              unfold genRecCheckFast at hgen; dsimp only at hgen
              cases hpin : targetRecPinsFO (p₀.complete p₁).toBlockShape block with
              | error _ => rw [hpin] at hgen; exact nomatch hgen
              | ok u =>
                cases u
                rw [hpin] at hgen; dsimp only at hgen
                cases hsr : classStreamRecsFast (mkTrieOfEnv (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁))
                    natOps (p₀.complete p₁).recs with
                | error _ => rw [hsr] at hgen; exact nomatch hgen
                | ok cvRis' =>
                  rw [hsr] at hgen; dsimp only at hgen
                  have hRecFr := classStreamRecsFast_props (p₀.complete p₁).recs hsr
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  split at hgen; · exact nomatch hgen
                  cases hrt : classRecTysOkFast _ _ _ natOps (p₀.complete p₁).recs cvRis' q.rd.recCls with
                  | error _ => rw [hrt] at hgen; exact nomatch hgen
                  | ok cvGs =>
                    rw [hrt] at hgen; dsimp only at hgen
                    have hCvGs := classRecTysOkFast_props (p₀.complete p₁).recs cvRis' q.rd.recCls hrt
                    cases hrr : classRecsRulesOkFast _ _ _ q.rd.recCls cvGs _ natOps cvGs q.rd.recCls with
                    | error _ => rw [hrr] at hgen; exact nomatch hgen
                    | ok out' =>
                      rw [hrr] at hgen
                      have hOutEq : out = out' := (congrArg Prod.fst (SilentM.ok.inj hgen)).symm
                      subst hOutEq
                      have hOutIn := classRecsRulesOkFast_props cvGs q.rd.recCls hrr
                      refine ⟨rfl, fun rc hrc => hRecFr rc (hpCRec ▸ hrc), fun x hx => ?_⟩
                      obtain ⟨rc, hrc, hn, hr, hp⟩ := hCvGs x.1 (hOutIn x hx)
                      exact ⟨rc, hpCRec ▸ hrc, hn, hr, hp⟩
            obtain ⟨hPins, hRecFr, hOutMem⟩ := hGenFacts
            obtain ⟨adCtors, hEnv2, hCtAd⟩ := consBlockCtors_append (p₀.complete p₁).nP ctorsAs env₁
            obtain ⟨adRecs, hEnv3, hRecAd⟩ :=
              consBlockRecsTIdx_append (mkTrieOfEnv (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁))
                (p₀.complete p₁).toBlockShape 0 out (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁)
            obtain ⟨adTables, hEnv4, hTabAd⟩ :=
              checkBlockTablesFast_append (p₀.complete p₁).toBlockShape
                (blockLpsFO (p₀.complete p₁).toBlockShape)
                (p₀.complete p₁).members ctorsAs sortsss h
            refine ⟨adTables ++ adRecs ++ adCtors ++ adInds, ?_, ?_, ?_, ?_⟩
            · rw [hEnv4, hEnv3, hEnv2, hEnv1]
              simp only [List.append_assoc]
            · obtain ⟨cvTs, cs, rs, _, _, hs, _, _⟩ := blockShape?_members (blockParts?_shape hp₀')
              obtain ⟨cvTs', cs', rs', hs', hrecsEq⟩ := blockShape?_recs (blockParts?_shape hp₀')
              have hTriEq := Option.some.inj (hs'.symm.trans hs)
              cases hTriEq
              intro ci hci
              rcases blockSplit_mem_pg hs ci hci with
                ⟨cv, caps, rfl, hcv⟩ | ⟨cv, nPc, nF, rfl, hcs⟩ | ⟨cv, mI, rP, rls, rfl, hrs⟩
              · have hFMem : cv.name ∈ indFormerNames block := by
                  rw [blockSplit_formerNames hs]
                  exact List.mem_map.mpr ⟨cv, hcv, rfl⟩
                have hPMem := blockParts?_former_mem hp₀' hFMem
                obtain ⟨ms, hms, hmsn⟩ := List.mem_map.mp hPMem
                change env.find? cv.name = none
                rw [← hmsn]
                exact (hIndCov ms hms).2.1
              · unfold targetRecPinsFO at hPins
                split at hPins; · exact nomatch hPins
                split at hPins; · exact nomatch hPins
                split at hPins; · exact nomatch hPins
                rw [blockSplitFO_eq_pg, hs] at hPins; dsimp only at hPins
                split at hPins; swap; · exact nomatch hPins
                rename_i hPinCond
                simp only [Bool.and_eq_true] at hPinCond
                have hCtorNamesEq := keyListEqFO_eq_pg _ _ hPinCond.2
                rw [mapCtorNames_eq_pg, mapRawCtorNamesFO_eq_pg, blockAllCtorsFO_eq_pg, hpCMem] at hCtorNamesEq
                have hInAll : cv.name ∈ (p₀.members.map (·.ctors)).flatten.map (·.1.name) := by
                  rw [hCtorNamesEq]
                  exact List.mem_map.mpr ⟨(cv, nPc, nF), hcs, rfl⟩
                obtain ⟨c₀, hc₀Flat, hc₀Name⟩ := List.mem_map.mp hInAll
                obtain ⟨g, hg, hc₀g⟩ := List.mem_flatten.mp hc₀Flat
                obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
                have hFr1 : env₁.find? c₀.1.name = none :=
                  hTrieNone env₁ c₀.1.name (hCtFr ms (hpCMem ▸ hms) c₀ hc₀g)
                rw [hEnv1] at hFr1
                change env.find? cv.name = none
                rw [← hc₀Name]
                exact hFindAppendNone adInds env c₀.1.name hFr1
              · have hrcMem : (⟨cv, rP, mI, recTargetOf (cvTs.map (·.name)) mI cv.type, rls⟩ : RecShape .anon) ∈ p₀.recs := by
                  show _ ∈ p₀.toBlockShape.recs
                  rw [hrecsEq]
                  exact List.mem_map.mpr ⟨(cv, mI, rP, rls), hrs, rfl⟩
                have hFr2 : (consBlockCtors (p₀.complete p₁).nP ctorsAs env₁).find? cv.name = none :=
                  hTrieNone _ cv.name (hRecFr _ hrcMem)
                rw [hEnv2] at hFr2
                have hFr1 : env₁.find? cv.name = none := hFindAppendNone adCtors env₁ cv.name hFr2
                rw [hEnv1] at hFr1
                exact hFindAppendNone adInds env cv.name hFr1
            · intro c hc
              rcases List.mem_append.mp hc with h123 | h4
              · rcases List.mem_append.mp h123 with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨ms, hms, tbl, rfl, hTn⟩ := hTabAd c h1
                    have hms0 : ms ∈ p₀.members := hpCMem ▸ hms
                    obtain ⟨caps0, hTmem⟩ := blockParts?_former_info hp₀' hms0
                    obtain ⟨⟨cT, hcT, hcTn⟩, _, hrT, _⟩ := hIndCov ms hms0
                    right
                    refine ⟨ms.cvT.name, List.mem_map.mpr ⟨.indInfo ms.cvT caps0, hTmem, rfl⟩,
                      hrT, by rw [← hTn]; rfl, ⟨tbl, rfl⟩, cT,
                      List.mem_append_right _ hcT, hcTn⟩
                  · obtain ⟨x, hx, mI, rP, rls, rfl⟩ := hRecAd c h2
                    obtain ⟨rc, hrc, hn, hr, hp⟩ := hOutMem x hx
                    obtain ⟨mI0, rP0, rls0, hRmem⟩ := blockParts?_rec_info hp₀' hrc
                    left
                    refine ⟨?_, ?_, ?_⟩
                    · change x.1.name ∈ block.map ConstantInfo.name
                      rw [hn]; exact List.mem_map.mpr ⟨.recInfo rc.cvR mI0 rP0 rls0, hRmem, rfl⟩
                    · change keyListContainsFO reservedBasisNames x.1.name = false; rw [hn]; exact hr
                    · change keyIsProjFnShapeFO x.1.name = false; rw [hn]; exact hp
                · obtain ⟨ctorsA, hca, p, hp, rfl⟩ := hCtAd c h3
                  obtain ⟨ms, hms, c₀, hc₀, hn, hr, hpf⟩ := hCtMem ctorsA hca p hp
                  have hms0 : ms ∈ p₀.members := hpCMem ▸ hms
                  have hc₀All : c₀ ∈ p₀.allCtors := by
                    show c₀ ∈ (p₀.members.map (·.ctors)).flatten
                    exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map.mpr ⟨ms, hms0, rfl⟩, hc₀⟩
                  obtain ⟨nPc, hCmem⟩ := blockParts?_ctor_mem hp₀' hc₀All
                  left
                  refine ⟨?_, ?_, ?_⟩
                  · change p.1.name ∈ block.map ConstantInfo.name
                    rw [hn]; exact List.mem_map.mpr ⟨.ctorInfo c₀.1 nPc c₀.2, hCmem, rfl⟩
                  · change keyListContainsFO reservedBasisNames p.1.name = false; rw [hn]; exact hr
                  · change keyIsProjFnShapeFO p.1.name = false; rw [hn]; exact hpf
              · obtain ⟨ms, hms, cv, caps, rfl, hn, hr, hpf⟩ := hIndAd c h4
                obtain ⟨caps0, hTmem⟩ := blockParts?_former_info hp₀' hms
                left
                refine ⟨?_, ?_, ?_⟩
                · change cv.name ∈ block.map ConstantInfo.name
                  rw [hn]; exact List.mem_map.mpr ⟨.indInfo ms.cvT caps0, hTmem, rfl⟩
                · change keyListContainsFO reservedBasisNames cv.name = false; rw [hn]; exact hr
                · change keyIsProjFnShapeFO cv.name = false; rw [hn]; exact hpf
            · intro c hc cv caps hEq
              rcases List.mem_append.mp hc with h123 | h4
              · rcases List.mem_append.mp h123 with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨_, _, tbl, hC, _⟩ := hTabAd c h1; rw [hC] at hEq; exact nomatch hEq
                  · obtain ⟨_, _, _, _, _, hC⟩ := hRecAd c h2; rw [hC] at hEq; exact nomatch hEq
                · obtain ⟨_, _, _, _, hC⟩ := hCtAd c h3; rw [hC] at hEq; exact nomatch hEq
              · obtain ⟨ms, hms, cv', caps', hC, hn, _, _⟩ := hIndAd c h4
                rw [hC] at hEq; cases hEq
                obtain ⟨caps0, hTmem⟩ := blockParts?_former_info hp₀' hms
                rw [hn]; exact List.mem_map.mpr ⟨.indInfo ms.cvT caps0, hTmem, rfl⟩
end Internal

/-- Helper: `installBasisListFinal` prepends `xs.reverse` onto `env.consts`. -/
private theorem installBasisListFinal_env_eq {trie : FinalTrie .anon} :
    ∀ (xs : List (ConstantInfo .anon)) {limit limit1 : Nat} {env env1 : Env .anon},
      installBasisListFinal trie (limit, env) xs = .ok (limit1, env1) →
      env1 = ⟨xs.reverse ++ env.consts⟩
  | [], _, _, _, _, h => by
    unfold installBasisListFinal at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
  | ci :: rest, limit, limit1, env, env1, h => by
    unfold installBasisListFinal installBasisDeclFinal at h; dsimp only at h
    cases hfr : (indexedFind? trie limit ci.name).isNone with
    | false => simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [hfr, ↓reduceIte] at h
      cases hs : slotAdvance? trie limit ci with
      | none => rw [hs] at h; exact nomatch h
      | some l1 =>
        rw [hs] at h; dsimp only at h
        have hR := installBasisListFinal_env_eq rest h
        rw [hR, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem checkBasisDeclFinal_env_eq {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
    {env env1 : Env .anon} {bk : BasisKind}
    (h : checkBasisDeclFinal (ctx, limit, env) bk = .ok (ctx1, limit1, env1)) :
    env1 = ⟨(bk.declsA (md := .anon)).reverse ++ env.consts⟩ := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  cases hq : basisKindIsQuotFO bk with
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
    | error _ => rw [hi] at h; exact nomatch h
    | ok pr =>
      obtain ⟨l1, e1⟩ := pr
      rw [hi] at h
      simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact installBasisListFinal_env_eq bk.declsA hi
  | true =>
    simp only [hq, ↓reduceIte] at h
    cases heq : optIsEqAFO (indexedFind? ctx.trie limit eqName) with
    | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [heq, ↓reduceIte] at h
      cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
      | error _ => rw [hi] at h; exact nomatch h
      | ok pr =>
        obtain ⟨l1, e1⟩ := pr
        rw [hi] at h
        simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact installBasisListFinal_env_eq bk.declsA hi

/-- **Exhaustive 4-way pure-kernel characterization of `addedSlice envLeaf env1` for EVERY
accepted `checkDeclTrieFinal` step (zero `SetTheory`, universe-free).** -/
inductive CheckDeclAddedCase (envLeaf env1 : Env .anon) (d : Declaration .anon) : Prop where
  | noop (hEq : env1 = envLeaf)
  | basis (bk : BasisKind)
      (hEnv : env1 = ⟨(bk.declsA (md := .anon)).reverse ++ envLeaf.consts⟩)
      (hDecl : d = .basisDecl bk ∨ (bk = .quotK ∧ ∃ cv, d = .quotDecl .type cv) ∨
        ∃ block nP, d = .indDecl block nP ∧ basisPinHit block = some bk)
  | singleton (cv : ConstantVal .anon) (ci : ConstantInfo .anon)
      (hEnv : env1 = ⟨ci :: envLeaf.consts⟩)
      (hName : ci.name = cv.name)
      (hNotRes : keyListContainsFO reservedBasisNames cv.name = false)
      (hNotAux : keyIsProjFnShapeFO cv.name = false)
      (hFreshLeaf : envLeaf.find? cv.name = none)
      (hNoInd : ∀ cv' caps, ci ≠ .indInfo cv' caps)
      (hNoProj : ∀ tbl, ci ≠ .projInfo tbl)
      (hDecl : (∃ val hint, d = .defnDecl cv val hint) ∨ (∃ val, d = .thmDecl cv val) ∨
        (∃ val, d = .opaqueDecl cv val) ∨ d = .axiomDecl cv)
  | nonBasisInd (block : List (ConstantInfo .anon)) (nP : Nat)
      (hDecl : d = .indDecl block nP)
      (hNoPin : basisPinHit block = none)
      (hEnv : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩)
      (hFreshLeaf : ∀ ci ∈ block, envLeaf.find? ci.name = none)
      (hAdded : ∀ c ∈ addedSlice envLeaf env1,
        (c.name ∈ block.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false) ∨
        (∃ T ∈ block.map ConstantInfo.name,
          keyListContainsFO reservedBasisNames T = false ∧
          c.name = projTableName T ∧
          (∃ tbl, c = .projInfo tbl) ∧
          ∃ cT ∈ addedSlice envLeaf env1, cT.name = T))
      (hIndMem : ∀ c ∈ addedSlice envLeaf env1, ∀ cv caps, c = .indInfo cv caps →
        cv.name ∈ block.map ConstantInfo.name)

theorem checkDeclTrieFinal_added_characterization
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    CheckDeclAddedCase envLeaf env1 d := by
  unfold checkDeclTrieFinal at hchk
  cases hanc : declAnchorOkFO d with
  | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
  | true =>
    simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hLeafNone : ∀ k, (indexedFind? ctx.trie limit k).isSome = false → envLeaf.find? k = none := by
      intro k hk
      rw [hag k] at hk
      cases hf : envLeaf.find? k with
      | none => rfl
      | some _ => rw [hf] at hk; exact nomatch hk
    cases d with
    | defnDecl cv value hint =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
        cases hdv : checkDefnValFinal fuel pre ctx limit envLeaf cvA value hint with
        | error _ => rw [hdv] at hchk; exact nomatch hchk
        | ok res =>
          obtain ⟨c0, l0, e0, v0⟩ := res
          rw [hdv] at hchk; dsimp only at hchk
          have he0 : e0 = ⟨.defnInfo cvA v0 hint :: envLeaf.consts⟩ := by
            unfold checkDefnValFinal at hdv
            split at hdv; · exact nomatch hdv
            split at hdv; · exact nomatch hdv
            split at hdv; · exact nomatch hdv
            cases han : annotateFinal fuel ctx pre 0 value with
            | error _ => rw [han] at hdv; exact nomatch hdv
            | ok val' =>
              rw [han] at hdv; dsimp only at hdv
              split at hdv; · exact nomatch hdv
              cases hinf : inferFinal fuel ctx 0 val' with
              | error _ => rw [hinf] at hdv; exact nomatch hdv
              | ok vty =>
                rw [hinf] at hdv; dsimp only at hdv
                cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
                | error _ => rw [hdeq] at hdv; exact nomatch hdv
                | ok okB =>
                  rw [hdeq] at hdv; dsimp only at hdv
                  cases okB with
                  | false => exact nomatch hdv
                  | true =>
                    dsimp only at hdv
                    cases hsl : slotAdvance? ctx.trie limit (.defnInfo cvA val' hint) with
                    | none => rw [hsl] at hdv; exact nomatch hdv
                    | some l' =>
                      rw [hsl] at hdv
                      have hinj := SilentM.ok.inj hdv
                      have hvEq : v0 = val' := (congrArg (fun x => x.2.2.2) hinj).symm
                      have heEq : e0 = ⟨.defnInfo cvA val' hint :: envLeaf.consts⟩ :=
                        (congrArg (fun x => x.2.2.1) hinj).symm
                      rw [hvEq]; exact heEq
          have hEnv1 : env1 = e0 := by
            split at hchk; · exact nomatch hchk
            split at hchk
            · cases hce : checkDivModEvidenceFinal fuel pre ev ctx limit l0 cvA.name v0 with
              | error _ => rw [hce] at hchk; exact nomatch hchk
              | ok _ =>
                rw [hce] at hchk
                exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hchk)).symm
            · exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hchk)).symm
          exact .singleton cv (.defnInfo cvA v0 hint) (hEnv1.trans he0) hnA hrA hpA
            (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
            (Or.inl ⟨value, hint, rfl⟩)
    | thmDecl cv value =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
        unfold checkThmValFinal at hchk
        cases hinfT : inferFinal fuel ctx 0 cvA.type with
        | error _ => rw [hinfT] at hchk; exact nomatch hchk
        | ok sty =>
          rw [hinfT] at hchk; dsimp only at hchk
          cases hens : ensureSortFinal fuel ctx 0 sty with
          | error _ => rw [hens] at hchk; exact nomatch hchk
          | ok u =>
            rw [hens] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            cases han : annotateFinal fuel ctx pre 0 value with
            | error _ => rw [han] at hchk; exact nomatch hchk
            | ok val' =>
              rw [han] at hchk; dsimp only at hchk
              split at hchk; · exact nomatch hchk
              cases hinfV : inferFinal fuel ctx 0 val' with
              | error _ => rw [hinfV] at hchk; exact nomatch hchk
              | ok vty =>
                rw [hinfV] at hchk; dsimp only at hchk
                cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
                | error _ => rw [hdeq] at hchk; exact nomatch hchk
                | ok okB =>
                  rw [hdeq] at hchk; dsimp only at hchk
                  cases okB with
                  | false => exact nomatch hchk
                  | true =>
                    dsimp only at hchk
                    cases hsl : slotAdvance? ctx.trie limit (.thmInfo cvA val') with
                    | none => rw [hsl] at hchk; exact nomatch hchk
                    | some l' =>
                      rw [hsl] at hchk
                      obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                      exact .singleton cv (.thmInfo cvA val') rfl hnA hrA hpA
                        (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                        (Or.inr (Or.inl ⟨value, rfl⟩))
    | opaqueDecl cv value =>
      dsimp only at hchk
      split at hchk
      · split at hchk; swap; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok _ =>
          rw [hcv] at hchk
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact .noop rfl
      · split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk; dsimp only at hchk
          obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
          unfold checkOpaqueValFinal at hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          cases han : annotateFinal fuel ctx pre 0 value with
          | error _ => rw [han] at hchk; exact nomatch hchk
          | ok val' =>
            rw [han] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            cases hinfV : inferFinal fuel ctx 0 val' with
            | error _ => rw [hinfV] at hchk; exact nomatch hchk
            | ok vty =>
              rw [hinfV] at hchk; dsimp only at hchk
              cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
              | error _ => rw [hdeq] at hchk; exact nomatch hchk
              | ok okB =>
                rw [hdeq] at hchk; dsimp only at hchk
                cases okB with
                | false => exact nomatch hchk
                | true =>
                  dsimp only at hchk
                  cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
                  | none => rw [hsl] at hchk; exact nomatch hchk
                  | some l' =>
                    rw [hsl] at hchk
                    obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                    exact .singleton cv (.axiomInfo cvA) rfl hnA hrA hpA
                      (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                      (Or.inr (Or.inr (Or.inl ⟨value, rfl⟩)))
    | axiomDecl cv =>
      dsimp only at hchk
      split at hchk
      · split at hchk
        · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
        · exact nomatch hchk
      · split at hchk
        · split at hchk
          · split at hchk; · exact nomatch hchk
            split at hchk
            · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
              | error _ => rw [hcv] at hchk; exact nomatch hchk
              | ok _ => rw [hcv] at hchk; obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
            · split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
          · exact nomatch hchk
        · split at hchk; · exact nomatch hchk
          cases hcv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => rw [hcv] at hchk; exact nomatch hchk
          | ok cvA =>
            rw [hcv] at hchk; dsimp only at hchk
            obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
            split at hchk
            · cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk
                obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                exact .singleton cv (.axiomInfo cvA) rfl hnA hrA hpA
                  (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                  (Or.inr (Or.inr (Or.inr rfl)))
            · split at hchk; · exact nomatch hchk
              split at hchk
              · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
              · exact nomatch hchk
    | basisDecl bk =>
      exact .basis bk (checkBasisDeclFinal_env_eq hchk) (Or.inl rfl)
    | quotDecl k cv =>
      dsimp only at hchk
      split at hchk
      · cases k with
        | type =>
          exact .basis .quotK (checkBasisDeclFinal_env_eq hchk) (Or.inr (Or.inl ⟨rfl, cv, rfl⟩))
        | ctor | lift | ind | sound =>
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact .noop rfl
      · exact nomatch hchk
    | indDecl block nP =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hpin : basisPinHitFO block with
      | some bk =>
        rw [hpin] at hchk
        have hpin' : basisPinHit block = some bk := by rwa [← basisPinHitFO_eq]
        exact .basis bk (checkBasisDeclFinal_env_eq hchk) (Or.inr (Or.inr ⟨block, nP, rfl, hpin'⟩))
      | none =>
        rw [hpin] at hchk; dsimp only at hchk
        have hpin' : basisPinHit block = none := by rwa [← basisPinHitFO_eq]
        split at hchk
        · have hFinish : ∀ (envP : Env .anon),
              (if constantInfoListEqFO (envP.consts.drop (envP.consts.length - envLeaf.consts.length)) envLeaf.consts then
                 if !addedNoBackAuxIdx ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) ||
                     (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (envP.consts.take (envP.consts.length - envLeaf.consts.length))) then
                   SilentM.error ()
                 else
                   match slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
                   | some l1 =>
                     if addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - envLeaf.consts.length)) then
                       SilentM.ok (refreshFinalEnvCaps ctx l1, l1, envP)
                     else SilentM.error ()
                   | none => SilentM.error ()
               else SilentM.error ()) = (SilentM.ok (ctx1, limit1, env1) : SilentM .anon _) →
              env1 = envP := by
            intro envP hc
            split at hc; swap; · exact nomatch hc
            split at hc; · exact nomatch hc
            cases hs : slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
            | none => rw [hs] at hc; exact nomatch hc
            | some l1 =>
              rw [hs] at hc
              cases hrc : addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
              | false => simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hc; exact nomatch hc
              | true =>
                simp only [hrc, ↓reduceIte] at hc
                exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hc)).symm
          cases hbp : blockParts?FO nP block with
          | none =>
            rw [hbp] at hchk; exact nomatch hchk
          | some p₀ =>
            rw [hbp] at hchk; dsimp only at hchk
            cases hres : checkBlockFast envLeaf block p₀ ctx.natOps with
            | error _ => rw [hres] at hchk; exact nomatch hchk
            | ok envP =>
              rw [hres] at hchk
              have hEq1 := hFinish envP hchk; subst hEq1
              obtain ⟨ad, hadEq, hFr, hMem, hIndM⟩ := checkBlockFast_added_props hbp hres
              have hSl : addedSlice envLeaf env1 = ad := by rw [hadEq, addedSlice_append]
              rw [← hSl] at hadEq hMem hIndM
              exact .nonBasisInd block nP rfl hpin' hadEq hFr hMem hIndM
        · exact nomatch hchk

/-- **Basis-family fresh step preserves `AuxOwnedByInd`, `BasisClosed`, `EnvExt`, and `EnvExtCoherent`.** -/
theorem basis_fresh_preserves_invariants {envLeaf X : Env .anon} {bk : BasisKind}
    (hx : EnvExtCoherent envLeaf X)
    (hAux : AuxOwnedByInd X) (hBas : BasisClosed X)
    (hAbsent : ∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = none) :
    let added := (bk.declsA (md := .anon)).reverse
    let X' : Env .anon := ⟨added ++ X.consts⟩
    EnvExt X X' ∧
    EnvExtCoherent ⟨added ++ envLeaf.consts⟩ X' ∧
    AuxOwnedByInd X' ∧
    BasisClosed X' := by
  intro added X'
  have hAddedMem : ∀ c ∈ added, c ∈ (bk.declsA (md := .anon)) := fun c hc => List.mem_reverse.mp hc
  have hExt : EnvExt X X' :=
    envExt_append_of_fresh_noBackTable
      (fun c hc => hAbsent c (hAddedMem c hc))
      (fun c hc T _ _ _ => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)
  have hCoh : EnvExtCoherent ⟨added ++ envLeaf.consts⟩ X' :=
    hx.append_same (fun c hc cv caps hEq => by
      have hNone := hBas.noProjTable bk c (hAddedMem c hc)
      rw [hEq] at hNone; exact hNone)
  have hAux' : AuxOwnedByInd X' := by
    refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
    · have hXT : X.find? T = none := by
        cases hf : X.find? T with
        | none => rfl
        | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
      rw [env_find?_append_eq_right (fun c hc => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)]
      exact hAux.projTable T hXT
    · rw [env_find?_append_eq_right (fun c hc =>
        ne_projFnName_of_keyIsProjFnShapeFO_false (basisKind_declsA_keyIsProjFnShapeFO_false bk c (hAddedMem c hc)) T j)]
      exact hAux.noProjFn T j
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) T)] at hc
      exact hAux.onlyProj T c hc
  have hBas' : BasisClosed X' := by
    refine ⟨fun bk2 => ?_, fun bk2 c hc => ?_⟩
    · by_cases hEq : bk2 = bk
      · subst hEq; left
        intro c hc
        have hnd : (added.map ConstantInfo.name).Nodup := by
          simp only [added, List.map_reverse, List.nodup_reverse]
          exact basisKind_declsA_nodup bk2
        exact env_find?_append_of_mem_left_nodup hnd (List.mem_reverse.mpr hc)
      · rcases hBas.allOrNone bk2 with hIn | hOut
        · left; intro c hc; exact hExt.find (hIn c hc)
        · right; intro c hc
          rw [env_find?_append_eq_right (fun a ha =>
            basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hOut c hc
    · rw [env_find?_append_eq_right (fun a ha =>
        basisKind_declsA_no_projTableName bk a (hAddedMem a ha) c.name)]
      exact hBas.noProjTable bk2 c hc
  exact ⟨hExt, hCoh, hAux', hBas'⟩

/-- **Automatic `OwnedDeclFreshMove1` + invariant preservation for EVERY fresh non-basis declaration**:
under `AuxOwnedByInd X` and `BasisClosed X`, pure member-key freshness (`X.find? k = none`)
AUTOMATICALLY discharges `OwnedDeclFreshMove1` (including `IndBlockFreshNonTwin` AND `hfreshPt`!)
and preserves `EnvExt`, `EnvExtCoherent`, `AuxOwnedByInd`, and `BasisClosed`! -/
theorem nonBasis_fresh_preserves_invariants
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 X : Env .anon}
    {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hx : EnvExtCoherent envLeaf X)
    (hAux : AuxOwnedByInd X) (hBas : BasisClosed X)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
    (hFreshNonBasis :
      env1 ≠ envLeaf →
      (∀ cv val hint, d = .defnDecl cv val hint → X.find? cv.name = none) ∧
      (∀ cv val, d = .thmDecl cv val → X.find? cv.name = none) ∧
      (∀ cv val, d = .opaqueDecl cv val → X.find? cv.name = none) ∧
      (∀ cv, d = .axiomDecl cv → X.find? cv.name = none) ∧
      (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, X.find? ci.name = none)) :
    (env1 = envLeaf ∧ CoherentAdded envLeaf X (addedSlice envLeaf env1)) ∨
    (∃ bk : BasisKind, addedSlice envLeaf env1 = (bk.declsA (md := .anon)).reverse ∧
      CoherentAdded envLeaf X (addedSlice envLeaf env1)) ∨
    (OwnedDeclFreshMove1 X d (addedSlice envLeaf env1) ∧
     EnvExt X ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     EnvExtCoherent env1 ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     AuxOwnedByInd ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     BasisClosed ⟨addedSlice envLeaf env1 ++ X.consts⟩) := by
  rcases checkDeclTrieFinal_added_characterization hag hchk with
    ⟨rfl⟩
    | ⟨bk, hEnv, hDecl⟩
    | ⟨cv, ci, hEnv, hName, hNotRes, hNotAux, _, hNoInd, hNoProj, hDecl⟩
    | ⟨block, nP, hDecl, hNoPin, hEnv, _, hAdded, hIndMem⟩
  · left
    refine ⟨rfl, ?_⟩
    rw [addedSlice_self]
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  · have hSl : addedSlice envLeaf env1 = (bk.declsA (md := .anon)).reverse := by
      rw [hEnv, addedSlice_append]
    rcases hBas.allOrNone bk with hIn | hOut
    · right; left
      refine ⟨bk, hSl, ?_⟩
      rw [hSl]
      exact basisKind_declsA_coherentAdded bk hx hIn (hBas.noProjTable bk)
    · right; right
      obtain ⟨hExt, hCoh, hAux', hBas'⟩ := basis_fresh_preserves_invariants hx hAux hBas hOut
      rw [← hEnv] at hCoh
      rw [← hSl] at hExt hCoh hAux' hBas'
      refine ⟨?_, hExt, hCoh, hAux', hBas'⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hDecl with rfl | ⟨rfl, cv, rfl⟩ | ⟨block, nP, rfl, hpin⟩
        · exact hOut
        · exact hOut
        · unfold DeclFresh; rw [hpin]; exact hOut
      · intro block nP hEq hNoPin
        rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨b', n', rfl, hpin⟩
        · exact nomatch hEq
        · exact nomatch hEq
        · cases hEq; rw [hpin] at hNoPin; exact nomatch hNoPin
      · intro c hc cv' caps' hEq
        rw [hSl] at hc
        have hNone := hBas.noProjTable bk c (List.mem_reverse.mp hc)
        rw [hEq] at hNone; exact hNone
  · right; right
    have hNe : env1 ≠ envLeaf := by
      intro hEq
      have hLen := congrArg (fun e : Env .anon => e.consts.length) (hEq.symm.trans hEnv)
      simp only [List.length_cons] at hLen; omega
    obtain ⟨hFD, hFT, hFO, hFA, _⟩ := hFreshNonBasis hNe
    have hSl : addedSlice envLeaf env1 = [ci] := by
      rw [hEnv]; exact addedSlice_append envLeaf [ci]
    have hXNone : X.find? cv.name = none := by
      rcases hDecl with ⟨val, hint, rfl⟩ | ⟨val, rfl⟩ | ⟨val, rfl⟩ | rfl
      · exact hFD cv val hint rfl
      · exact hFT cv val rfl
      · exact hFO cv val rfl
      · exact hFA cv rfl
    have hFresh : OwnedDeclFreshMove1 X d [ci] := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hDecl with ⟨val, hint, rfl⟩ | ⟨val, rfl⟩ | ⟨val, rfl⟩ | rfl
        · exact hXNone
        · exact hXNone
        · exact hXNone
        · intro _; exact hXNone
      · intro block nP hEq _
        rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact nomatch hEq
      · intro c hc cv' caps' hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact absurd hEq (hNoInd cv' caps')
    have hExt : EnvExt X ⟨[ci] ++ X.consts⟩ :=
      envExt_append_of_fresh_noBackTable
        (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hName]; exact hXNone)
        (fun c hc T _ _ _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)
    have hCoh : EnvExtCoherent env1 ⟨[ci] ++ X.consts⟩ := by
      rw [hEnv]
      exact hx.append_same (added := [ci]) (fun c hc cv' caps' hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact absurd hEq (hNoInd cv' caps'))
    have hAux' : AuxOwnedByInd ⟨[ci] ++ X.consts⟩ := by
      refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
      · have hXT : X.find? T = none := by
          cases hf : X.find? T with
          | none => rfl
          | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
        rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)]
        exact hAux.projTable T hXT
      · rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projFnName_of_keyIsProjFnShapeFO_false hNotAux T j)]
        exact hAux.noProjFn T j
      · rw [env_find?_append_eq_right (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)] at hc
        exact hAux.onlyProj T c hc
    have hBas' : BasisClosed ⟨[ci] ++ X.consts⟩ := by
      refine ⟨fun bk => ?_, fun bk b hb => ?_⟩
      · rcases hBas.allOrNone bk with hIn | hOut
        · left; intro b hb; exact hExt.find (hIn b hb)
        · right; intro b hb
          rw [env_find?_append_eq_right (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hName]; exact ne_basis_of_not_reserved hNotRes bk b hb)]
          exact hOut b hb
      · rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux b.name)]
        exact hBas.noProjTable bk b hb
    rw [hSl]; exact ⟨hFresh, hExt, hCoh, hAux', hBas'⟩
  · by_cases hEq : env1 = envLeaf
    · left
      refine ⟨hEq, ?_⟩
      rw [hEq, addedSlice_self]
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    · right; right
      obtain ⟨_, _, _, _, hFI⟩ := hFreshNonBasis hEq
      subst hDecl
      have hBlkNone : ∀ ci ∈ block, X.find? ci.name = none := hFI block nP rfl hNoPin
      have hNameNone : ∀ k ∈ block.map ConstantInfo.name, X.find? k = none := by
        intro k hk
        obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hk
        exact hBlkNone ci hci
      have hFresh : OwnedDeclFreshMove1 X (.indDecl block nP) (addedSlice envLeaf env1) := by
        refine ⟨by unfold DeclFresh; rw [hNoPin]; trivial, ?_, ?_⟩
        · intro b' n' hEq0 _
          cases hEq0
          refine ⟨hBlkNone, fun ci hci _ => hAux.projTable ci.name (hBlkNone ci hci)⟩
        · intro c hc cv caps hEq0
          exact hAux.projTable cv.name (hNameNone cv.name (hIndMem c hc cv caps hEq0))
      have hExt : EnvExt X ⟨addedSlice envLeaf env1 ++ X.consts⟩ :=
        envExt_append_of_fresh_noBackTable
          (fun c hc => by
            rcases hAdded c hc with ⟨hm, _, _⟩ | ⟨T, hT, _, hPt, _⟩
            · exact hNameNone c.name hm
            · rw [hPt]; exact hAux.projTable T (hNameNone T hT))
          (fun c hc T cv caps hT => by
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', hT', _, hPt, _⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna T
            · rw [hPt]
              intro hEq0
              have hEqT : T' = T := projTableName_inj hEq0
              subst hEqT
              have hn := hNameNone T' hT'
              rw [hT] at hn; exact nomatch hn)
      have hCoh : EnvExtCoherent env1 ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        have h1 := hx.append_same hFresh.2.2
        rwa [← hEnv] at h1
      have hAux' : AuxOwnedByInd ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
        · have hXT : X.find? T = none := by
            cases hf : X.find? T with
            | none => rfl
            | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
          rw [env_find?_append_eq_right]
          · exact hAux.projTable T hXT
          · intro c hc hEq0
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, _, hPt, _, cT, hcT, hcTn⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna T hEq0
            · have hEqT : T' = T := projTableName_inj (hPt.symm.trans hEq0)
              subst hEqT
              have hSome := env_find?_append_isSome_of_mem (X := X) hcT
              rw [hcTn, hNone] at hSome; exact nomatch hSome
        · rw [env_find?_append_eq_right]
          · exact hAux.noProjFn T j
          · intro c hc
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, _, hPt, _⟩
            · exact ne_projFnName_of_keyIsProjFnShapeFO_false hna T j
            · rw [hPt]; exact projTableName_ne_projFnName T' T j
        · have hFindMem : ∀ (ys : List (ConstantInfo .anon)),
              (⟨ys ++ X.consts⟩ : Env .anon).find? (projTableName T) = some c →
              (c ∈ ys ∧ c.name = projTableName T) ∨ X.find? (projTableName T) = some c := by
            intro ys hy
            induction ys with
            | nil => exact Or.inr hy
            | cons y yr ihy =>
              rw [List.cons_append, Env.find?_cons] at hy
              split at hy
              · rename_i hye
                obtain rfl := Option.some.inj hy
                exact Or.inl ⟨List.mem_cons_self, hye⟩
              · rcases ihy hy with ⟨hm, hn⟩ | hR
                · exact Or.inl ⟨List.mem_cons_of_mem _ hm, hn⟩
                · exact Or.inr hR
          rcases hFindMem (addedSlice envLeaf env1) hc with ⟨hcIn, hcN⟩ | hcOld
          · rcases hAdded c hcIn with ⟨_, _, hna⟩ | ⟨_, _, _, _, hProj, _⟩
            · exact absurd hcN (ne_projTableName_of_keyIsProjFnShapeFO_false hna T)
            · exact hProj
          · exact hAux.onlyProj T c hcOld
      have hBas' : BasisClosed ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        refine ⟨fun bk => ?_, fun bk b hb => ?_⟩
        · rcases hBas.allOrNone bk with hIn | hOut
          · left; intro b hb; exact hExt.find (hIn b hb)
          · right; intro b hb
            rw [env_find?_append_eq_right]
            · exact hOut b hb
            · intro c hc
              rcases hAdded c hc with ⟨_, hnr, _⟩ | ⟨T', _, _, hPt, _⟩
              · exact ne_basis_of_not_reserved hnr bk b hb
              · rw [hPt]; exact (basisKind_declsA_no_projTableName bk b hb T').symm
        · rw [env_find?_append_eq_right]
          · exact hBas.noProjTable bk b hb
          · intro c hc
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, hnr, hPt, _⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna b.name
            · rw [hPt]
              intro hEq0
              have hEqT : T' = b.name := projTableName_inj hEq0
              exact ne_basis_of_not_reserved hnr bk b hb hEqT
      exact ⟨hFresh, hExt, hCoh, hAux', hBas'⟩

namespace Internal
/-- Every `checkDeclTrieFinal` step preserves `AuxOwnedByInd` and `BasisClosed`
on the leaf environment itself (purely syntactic, zero `SetTheory`). -/
theorem checkDeclTrieFinal_self_auxOwned_basisClosed {fuel : Nat} {pre : Bool}
    {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon} {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit env)
    (hAux : AuxOwnedByInd env) (hBas : BasisClosed env)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx1, limit1, env1)) :
    AuxOwnedByInd env1 ∧ BasisClosed env1 := by
  have hFreshSelf :
      env1 ≠ env →
      (∀ cv val hint, d = .defnDecl cv val hint → env.find? cv.name = none) ∧
      (∀ cv val, d = .thmDecl cv val → env.find? cv.name = none) ∧
      (∀ cv val, d = .opaqueDecl cv val → env.find? cv.name = none) ∧
      (∀ cv, d = .axiomDecl cv → env.find? cv.name = none) ∧
      (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, env.find? ci.name = none) := by
    intro hNe
    rcases checkDeclTrieFinal_added_characterization hag hchk with
      ⟨rfl⟩
      | ⟨bk, _, hDecl⟩
      | ⟨cv, _, _, _, _, _, hFrL, _, _, hDecl⟩
      | ⟨block, nP, rfl, hNoPin, _, hFrL, _, _⟩
    · exact absurd rfl hNe
    · refine ⟨(fun _ _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
              (fun _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
              (fun _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
              (fun _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
              (fun b n h hnp => by
                rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨b', n', rfl, hpin⟩
                · exact nomatch h
                · exact nomatch h
                · cases h; rw [hpin] at hnp; exact nomatch hnp)⟩
    · refine ⟨(fun cv' _ _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun _ _ h _ => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact nomatch h)⟩
    · refine ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h),
              (fun b n h _ => by cases h; exact hFrL)⟩
  rcases nonBasis_fresh_preserves_invariants hag (EnvExtCoherent.refl env) hAux hBas hchk hFreshSelf with
    ⟨rfl, _⟩ | ⟨bk, hSl, _⟩ | ⟨_, _, _, hAux', hBas'⟩
  · exact ⟨hAux, hBas⟩
  · -- Basis decl prepends `bk.declsA.reverse`: even if `bk` was already present, both invariants hold!
    have hEnv1 : env1 = ⟨(bk.declsA (md := .anon)).reverse ++ env.consts⟩ := by
      rcases checkDeclTrieFinal_added_characterization hag hchk with
        ⟨rfl⟩ | ⟨bk', hEnv, _⟩ | ⟨_, ci, hEnv, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, hEnv, _, _, _⟩
      · rw [addedSlice_self] at hSl
        cases bk <;> simp [BasisKind.declsA] at hSl
      · rw [hEnv, addedSlice_append] at hSl
        rw [hEnv, hSl]
      · have hSl1 : addedSlice env env1 = [ci] := by rw [hEnv]; exact addedSlice_append env [ci]
        rw [hSl1] at hSl
        cases bk <;> simp [BasisKind.declsA] at hSl
      · rw [hEnv, hSl]
    rw [hEnv1]
    have hAddedMem : ∀ c ∈ (bk.declsA (md := .anon)).reverse, c ∈ (bk.declsA (md := .anon)) :=
      fun c hc => List.mem_reverse.mp hc
    refine ⟨⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩, ⟨fun bk2 => ?_, fun bk2 c hc => ?_⟩⟩
    · have hEnvT : env.find? T = none := by
        cases hf : env.find? T with
        | none => rfl
        | some c =>
          by_cases hIn : ∃ b ∈ (bk.declsA (md := .anon)).reverse, b.name = T
          · obtain ⟨b, hb, rfl⟩ := hIn
            have hS := env_find?_append_isSome_of_mem (X := env) hb
            rw [hNone] at hS; exact nomatch hS
          · rw [env_find?_append_eq_right (fun a ha hEq => hIn ⟨a, ha, hEq⟩), hf] at hNone
            exact nomatch hNone
      rw [env_find?_append_eq_right (fun c hc => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)]
      exact hAux.projTable T hEnvT
    · rw [env_find?_append_eq_right (fun c hc =>
        ne_projFnName_of_keyIsProjFnShapeFO_false (basisKind_declsA_keyIsProjFnShapeFO_false bk c (hAddedMem c hc)) T j)]
      exact hAux.noProjFn T j
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) T)] at hc
      exact hAux.onlyProj T c hc
    · by_cases hEq : bk2 = bk
      · subst hEq; left
        intro c hc
        have hnd : (((bk2.declsA (md := .anon)).reverse).map ConstantInfo.name).Nodup := by
          simp only [List.map_reverse, List.nodup_reverse]; exact basisKind_declsA_nodup bk2
        exact env_find?_append_of_mem_left_nodup hnd (List.mem_reverse.mpr hc)
      · rcases hBas.allOrNone bk2 with hIn | hOut
        · left; intro c hc
          rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hIn c hc
        · right; intro c hc
          rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hOut c hc
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) c.name)]
      exact hBas.noProjTable bk2 c hc
  · have hEnv1 : env1 = ⟨addedSlice env env1 ++ env.consts⟩ := by
      rcases checkDeclTrieFinal_added_characterization hag hchk with
        ⟨rfl⟩ | ⟨bk, hEnv, _⟩ | ⟨_, ci, hEnv, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, hEnv, _, _, _⟩
      · rw [addedSlice_self]; rfl
      · rw [hEnv, addedSlice_append]
      · have hSl1 : addedSlice env env1 = [ci] := by rw [hEnv]; exact addedSlice_append env [ci]
        rw [hSl1]; exact hEnv
      · exact hEnv
    rw [← hEnv1] at hAux' hBas'
    exact ⟨hAux', hBas'⟩
end Internal

end Move1ConstructiveDischarge

end IxCCAiur.IxVM.PartitionGlue
