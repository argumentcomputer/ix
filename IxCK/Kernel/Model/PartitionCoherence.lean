module

public import IxCK.Kernel.Model.PartitionCoherenceBase
public import IxCK.Kernel.Model.PartitionCoherenceU
public import IxCK.Kernel.Model.FoldUJND
public import IxCK.Kernel.Model.StoreCompanionsU

set_option maxHeartbeats 2400000

@[expose] public section

/-!
# Partition coherence (`K1–K5`) and multi-leaf gluing over the circuit step

Every leaf runs `checkDeclTrieFinal` using only syntactic leaf invariants (no model and no
`ThmValOk` on individual leaves). Its non-basis inductive blocks go to the uniform
installer, so an owned step is a `DeclRunJ rulesJND (BlockRouteJ rulesJND env)` run.
The model lives on the glued environment `X` as `EnvModelUT`, and every theorem that
extends it takes the uniform installer's model step `BlockStepJ V .verified rulesJ`.

1. **Owned-step gluing**: `partition_owned_step_envModelT` weakens the leaf's run to `X`
   (`DeclRunJ.weaken_coherent_indRoutesU`) and steps the model there
   (`declStep_preservesUT_rulesJND`); `partition_owned_idemp_step_envModelT` leaves `X`.
2. **Explicit `K1–K5` coherence laws & `C1–C6` assumed-step preservation**:
   * `K1`: theorem placeholder coherence (`ConstCoherent (.thmInfo cv (.sort .zero)) (.thmInfo cv jv)`);
   * `K2`: native inductive `IndCaps` determination (including default `{}` caps for
     multi-constructor and zero-constructor inductives);
   * `K3`: modeled inductive blocks install default `{}` caps and zero projection tables;
   * `K4`: recursor records agree verbatim (`RecRule` fields including `fire`, `k`, `eta`, `paramsBlind`);
   * `K5`: `Rules.Annot` is environment-free and `ConstCoherent` preserves `ConstantVal`;
   * `advanceAssumed_preserves_envExtThmBlind`: `advanceAssumedListFinal` /
     `installIdempSpec` preserves `EnvExtThmBlind env X` across coherent assumed batches.
3. **Cross-leaf isolation (`Rename`/`Frame` and `.model` keys)**:
   connects `EnvFrame` (`Rename/Frame.lean`) with `EnvExtThmBlind` and proves
   leaf-local `auxKey _ .model` isolation (`twinEnvCompat_of_leaf_invariants`).
4. **Multi-leaf DAG gluing capstone**:
   `PartitionStep`, `PartitionSchedule`, `partition_fold_envModelT`,
   `partition_glued_model_sound`, `partition_no_proof_of_False`, and
   `partition_no_proof_of_Empty` (both on the glued union `X` and on every leaf).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Rules

universe w

private theorem list_append_cancel_right {α : Type} {a b c : List α} (h : a ++ c = b ++ c) :
    a = b := by
  have hrev : c.reverse ++ a.reverse = c.reverse ++ b.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, h]
  have hrev2 : a.reverse = b.reverse := List.append_cancel_left hrev
  simpa only [List.reverse_reverse] using congrArg List.reverse hrev2

/-- **Single-declaration owned step gluing**:
a leaf running `checkDeclTrieFinal` with ONLY syntactic invariants (`FinalTrieInv`, `ctx.trie.WF`,
`EnvAgree`, `NoLateAux`, `FinalCapsMatch`, `EnvWF`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) — no model and no `ThmValOk` on the leaf — extends the glued global
environment `X` preserving `EnvModelUT V .verified`, `EnvExt X X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem partition_owned_step_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d recs? = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      BlockProjFnsFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hM : EnvModelUT V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelUT V .verified X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with rfl | hrun
  · exact ⟨X, EnvExt.refl X, hx, hM, Or.inl ⟨rfl, rfl⟩⟩
  · rcases Model.DeclRunJ.weaken_coherent_indRoutesU hx hfresh hfreshInd hprojFns hrun with
      rfl | ⟨added, rfl, hXrun⟩
    · exact ⟨X, EnvExt.refl X, hx, hM, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨added ++ X.consts⟩, declRunJ_envExt_routesU hXrun,
        hx.append_same (hfreshPt added rfl),
        declStep_preservesUT_rulesJND hblock hXrun hM,
        Or.inr ⟨added, rfl, rfl⟩⟩

/-! ## Part 3: Explicit `K1–K5` coherence laws and `C1–C6` assumed-step preservation -/

/-- Two stored constants are **partition-coherent** iff they agree after erasing stored
theorem values AND semantically vacuous `guards` lists on non-`Prop` projection tables
(`ConstantInfo.canonCoherent`). Exact match on all non-theorem, non-non-`Prop`-proj constants
and on all `Prop`-structure projection tables. -/
def ConstCoherent (c₁ c₂ : ConstantInfo md) : Prop :=
  c₁.canonCoherent = c₂.canonCoherent

theorem ConstCoherent.refl (c : ConstantInfo md) : ConstCoherent c c := rfl

theorem ConstCoherent.symm {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    ConstCoherent c₂ c₁ := Eq.symm h

theorem ConstCoherent.trans {c₁ c₂ c₃ : ConstantInfo md}
    (h₁ : ConstCoherent c₁ c₂) (h₂ : ConstCoherent c₂ c₃) : ConstCoherent c₁ c₃ :=
  Eq.trans h₁ h₂

theorem ConstCoherent.of_eraseThmVal_eq {c₁ c₂ : ConstantInfo md}
    (h : c₁.eraseThmVal = c₂.eraseThmVal) : ConstCoherent c₁ c₂ := by
  unfold ConstCoherent
  rw [← ConstantInfo.canonCoherent_eraseThmVal c₁, h, ConstantInfo.canonCoherent_eraseThmVal]

/-- **`K1` (Theorem placeholder coherence)**: an assumed theorem carrying any placeholder value
(in particular `.sort .zero`) is coherent with the owning leaf's real annotated proof term `jv`. -/
theorem k1_thm_placeholder_coherent (cv : ConstantVal md) (placeholder jv : Expr md) :
    ConstCoherent (.thmInfo cv placeholder) (.thmInfo cv jv) := rfl

/-- **`K2c` (Non-`Prop` projection-table guard coherence)**: on every non-`Prop` structure
(`tbl.structSort.evalOne ≠ 0`, such as `Prod`, `Sigma`, `Subtype`, `String`, `Char`, `ByteArray`),
projection tables agreeing on all fields except `guards` (e.g. owning leaf's `structProjGuardsFO`
vs assuming leaf's `[.zero, ..., .zero]`) are partition-coherent (`ConstCoherent`). -/
theorem k2c_projInfo_nonProp_guards_coherent (tbl : ProjTable md)
    (g₁ g₂ : List Level) (hnz : tbl.structSort.evalOne ≠ 0) :
    ConstCoherent (.projInfo { tbl with guards := g₁ }) (.projInfo { tbl with guards := g₂ }) := by
  unfold ConstCoherent ConstantInfo.canonCoherent ProjTable.canonNonPropGuards
  have hbf : (tbl.structSort.evalOne == 0) = false := beq_false_of_ne hnz
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]

/-- **`K2` (Native inductive capability determination)**: `nativeCapsAt p isRec` is determined
purely by the inductive shape and recursiveness bit, and collapses to default `{}` for every
zero-constructor or multi-constructor inductive (`p.ctors.length ≠ 1`). -/
theorem k2_nativeCaps_multiCtor_default {p : InductiveShape md} (isRec : Bool)
    (h : p.ctors.length ≠ 1) : nativeCapsAt p isRec = {} := by
  unfold nativeCapsAt
  cases hc : p.ctors with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | nil => rw [hc] at h; exact absurd rfl h
    | cons _ _ => rfl

/-- **`K3` (Modeled inductive block capabilities and absence of projection tables)**:
every constant installed by `IndMembersRunJ` under default `{}` caps installs `.indInfo`
with default `{}` caps and installs zero `.projInfo` entries. -/
theorem k3_modeled_members_default_caps_no_table {J : Judgements md}
    {blockNames : List (Key md)} :
    ∀ {env envM : Env md} {nonrecs : List (ConstantInfo md)},
      IndMembersRunJ J blockNames {} env nonrecs envM →
      ∀ c ∈ envM.consts, c ∈ env.consts ∨
        ((∀ cv caps, c = .indInfo cv caps → caps = {}) ∧ ∀ tbl, c ≠ .projInfo tbl)
  | env, envM, [], h, c, hc => by subst h; exact Or.inl hc
  | env, envM, ci :: rest, ⟨cvA, _, hrest⟩, c, hc => by
    cases ci with
    | indInfo _ _ =>
      rcases k3_modeled_members_default_caps_no_table hrest c hc with hmem | hprop
      · rcases List.mem_cons.mp hmem with rfl | hold
        · exact Or.inr ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
        · exact Or.inl hold
      · exact Or.inr hprop
    | ctorInfo _ nP nF =>
      rcases k3_modeled_members_default_caps_no_table hrest c hc with hmem | hprop
      · rcases List.mem_cons.mp hmem with rfl | hold
        · exact Or.inr ⟨(fun _ _ h => nomatch h), fun _ h => nomatch h⟩
        · exact Or.inl hold
      · exact Or.inr hprop
    | _ => exact nomatch hrest

/-- **`K4` (Recursor coherence is verbatim equality)**: two `.recInfo` records are
partition-coherent iff their `ConstantVal`, `majorIdx`, `rulePrefix`, and every `RecRule`
(including `fire`, `k`, `eta`, `paramsBlind`) match identically. -/
theorem k4_recInfo_coherent_iff_eq {cv₁ cv₂ : ConstantVal md} {mI₁ mI₂ rP₁ rP₂ : Nat}
    {rs₁ rs₂ : List (RecRule md)} :
    ConstCoherent (.recInfo cv₁ mI₁ rP₁ rs₁) (.recInfo cv₂ mI₂ rP₂ rs₂) ↔
      cv₁ = cv₂ ∧ mI₁ = mI₂ ∧ rP₁ = rP₂ ∧ rs₁ = rs₂ := by
  simp only [ConstCoherent, ConstantInfo.canonCoherent, ConstantInfo.recInfo.injEq]

/-- **`K5` (Annotation and `ConstantVal` coherence)**: `ConstCoherent` forces identical
`ConstantVal` (name, level parameters, annotated type), and `Rules.Annot d e e'` is
completely environment-independent. -/
theorem k5_coherent_toConstantVal_eq {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    c₁.toConstantVal = c₂.toConstantVal := by
  rw [← ConstantInfo.canonCoherent_toConstantVal c₁, h, ConstantInfo.canonCoherent_toConstantVal]

/-- Coherence of a chronological batch of assumed constants `cis` against the glued
environment `X` (discharging `C1–C6`):
1. every assumed constant `ci ∈ cis` is already present in `X` coherently (`ConstCoherent`);
2. for every assumed `.indInfo cv caps ∈ cis` whose projection table exists in `X`,
   the projection table is also present coherently in `env` or in `cis` (so the leaf
   sees the same projection table as `X` up to `ConstantInfo.canonCoherent`);
3. installing `cis` never overwrites an existing structure's projection table in `env`. -/
structure CoherentAssumed (env X : Env md) (cis : List (ConstantInfo md)) : Prop where
  coherent : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX
  tablesMatch : ∀ ci ∈ cis, ∀ cv caps, ci = .indInfo cv caps →
    ((installIdempSpec env cis).find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
      (X.find? (projTableName cv.name)).map ConstantInfo.canonCoherent
  noBackTable : ∀ ci ∈ cis, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
    ci.name ≠ projTableName T

private theorem installIdempSpec_find_mem {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      (installIdempSpec env cis).find? k = some c →
      env.find? k = some c ∨ (c ∈ cis ∧ c.name = k)
  | [], _, _, h => Or.inl h
  | ci :: rest, k, c, h => by
    unfold installIdempSpec at h
    cases hf : env.find? ci.name with
    | some _ =>
      rw [hf] at h
      rcases installIdempSpec_find_mem h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem ci h1, h2⟩
    | none =>
      rw [hf] at h
      rcases installIdempSpec_find_mem h with h1 | ⟨h1, h2⟩
      · rw [Env.find?_cons] at h1
        by_cases hck : ci.name = k
        · rw [if_pos hck] at h1
          obtain rfl := Option.some.inj h1
          exact Or.inr ⟨List.mem_cons_self, hck⟩
        · rw [if_neg hck] at h1
          exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem ci h1, h2⟩

private theorem installIdempSpec_find_of_ne {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md},
      (∀ ci ∈ cis, ci.name ≠ k) → (installIdempSpec env cis).find? k = env.find? k
  | [], _, _ => rfl
  | ci :: rest, k, hne => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_of_ne (fun x hx => hne x (List.mem_cons_of_mem ci hx))
    | none =>
      rw [installIdempSpec_find_of_ne (fun x hx => hne x (List.mem_cons_of_mem ci hx)),
        Env.find?_cons, if_neg (hne ci List.mem_cons_self)]

/-- **`C1–C6` Assumed-constant idempotent installation preserves `EnvExtCoherent`**:
installing any `CoherentAssumed env X cis` batch via `installIdempSpec` preserves
`EnvExtCoherent (installIdempSpec env cis) X`. -/
theorem installIdempSpec_preserves_envExtCoherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis) :
    EnvExtCoherent (installIdempSpec env cis) X where
  find := fun {k} {c} hf => by
    rcases installIdempSpec_find_mem hf with hold | ⟨hmem, rfl⟩
    · exact hx.find hold
    · exact hcoh.coherent c hmem
  tables := fun {T} {cv} {caps} hT => by
    rcases installIdempSpec_find_mem hT with hold | ⟨hmem, rfl⟩
    · rw [installIdempSpec_find_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
      exact hx.tables hold
    · exact (hcoh.tablesMatch (.indInfo cv caps) hmem cv caps rfl).symm

/-- **`advanceAssumedListFinal` preserves `EnvExtCoherent`**:
connects the executable shard-immutable assumed-constant advance (`FinalCheck.lean`)
directly to `EnvExtCoherent` preservation against the glued environment `X`. -/
theorem advanceAssumed_preserves_envExtCoherent
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' X : Env md}
    {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis) :
    ctx'.trie = ctx.trie ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    EnvExtCoherent env' X := by
  obtain ⟨ht, hle, hag', hcaps', hrc', henv', _⟩ :=
    advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
  refine ⟨ht, hle, hag', hcaps', hrc', ?_⟩
  rw [henv']
  exact installIdempSpec_preserves_envExtCoherent hx hcoh

/-- Backwards-compatible `EnvExtThmBlind` specialization of `advanceAssumed_preserves_envExtCoherent`
when every assumed constant matches `X` verbatim up to theorem-value erasure (no non-`Prop`
projection-table guard elision). -/
theorem advanceAssumed_preserves_envExtThmBlind
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' X : Env md}
    {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (hx : EnvExtThmBlind env X) (hcoh : CoherentAssumed env X cis)
    (hExact : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ci.eraseThmVal = cX.eraseThmVal)
    (hTablesExact : ∀ ci ∈ cis, ∀ cv caps, ci = .indInfo cv caps →
      ((installIdempSpec env cis).find? (projTableName cv.name)).map ConstantInfo.eraseThmVal =
        (X.find? (projTableName cv.name)).map ConstantInfo.eraseThmVal) :
    ctx'.trie = ctx.trie ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    EnvExtThmBlind env' X := by
  obtain ⟨ht, hle, hag', hcaps', hrc', henv', _⟩ :=
    advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
  refine ⟨ht, hle, hag', hcaps', hrc', ?_⟩
  rw [henv']
  exact
    { find := fun {k} {c} hf => by
        rcases installIdempSpec_find_mem hf with hold | ⟨hmem, rfl⟩
        · exact hx.find hold
        · obtain ⟨cX, hcX, hcEq⟩ := hExact c hmem
          cases c with
          | thmInfo cv _ =>
            obtain ⟨-, vX, rfl⟩ := ConstantInfo.eraseThmVal_eq_thmInfo_iff.mp hcEq.symm
            exact ⟨vX, hcX⟩
          | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _
          | recInfo _ _ _ _ | projInfo _ =>
            rw [ConstantInfo.eraseThmVal_eq_nonThm_mp hcEq.symm rfl] at hcX
            exact hcX
      tables := fun {T} {cv} {caps} hT => by
        rcases installIdempSpec_find_mem hT with hold | ⟨hmem, rfl⟩
        · rw [installIdempSpec_find_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
          exact hx.tables hold
        · exact (hTablesExact (.indInfo cv caps) hmem cv caps rfl).symm }

/-! ### Non-semantic field invariance (`K2b`, `K5b`) and idempotent owned steps (`A3-F7`) -/

/-- `unfoldDefinition` is completely blind to the `ReducibilityHint` stored on `.defnInfo`
(unauthenticated prover `hintTag` differences across leaves have zero effect on `Rules.Red`). -/
theorem unfoldDefinition_hint_irrel {env₁ env₂ : Env md}
    (h : ∀ k, match env₁.find? k, env₂.find? k with
      | some (.defnInfo cv₁ v₁ _), some (.defnInfo cv₂ v₂ _) => cv₁ = cv₂ ∧ v₁ = v₂
      | o₁, o₂ => o₁ = o₂)
    (e : Expr md) : unfoldDefinition env₁ e = unfoldDefinition env₂ e := by
  unfold unfoldDefinition
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    have hk := h n
    cases hf1 : env₁.find? n with
    | none =>
      cases hf2 : env₂.find? n with
      | none => rfl
      | some _ => rw [hf1, hf2] at hk; cases hk
    | some c1 =>
      cases hf2 : env₂.find? n with
      | none => rw [hf1, hf2] at hk; cases c1 <;> cases hk
      | some c2 =>
        rw [hf1, hf2] at hk
        cases c1 <;> cases c2 <;> dsimp only at hk ⊢
        all_goals first
          | rfl
          | (obtain ⟨rfl, rfl⟩ := hk; rfl)
          | (cases hk; try rfl)
  | _ => rfl

/-- Coherence of a prepended `added` constant list (produced by a re-checked / idempotent owned
declaration such as a promoted inductive block, `PUnit` basis injection, or shared dependency
checked by multiple leaves) against the already-populated glued environment `X`:
1. every constant `ci ∈ added` is already present in `X` coherently (`ConstCoherent`);
2. for every `.indInfo cv caps ∈ added`, the projection table visible in `⟨added ++ env.consts⟩`
   matches `X` up to `ConstantInfo.canonCoherent`;
3. `added` never retroactively attaches a projection table to an inductive already in `env`. -/
structure CoherentAdded (env X : Env md) (added : List (ConstantInfo md)) : Prop where
  coherent : ∀ ci ∈ added, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX
  tablesMatch : ∀ ci ∈ added, ∀ cv caps, ci = .indInfo cv caps →
    ((⟨added ++ env.consts⟩ : Env md).find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
      (X.find? (projTableName cv.name)).map ConstantInfo.canonCoherent
  noBackTable : ∀ ci ∈ added, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
    ci.name ≠ projTableName T

theorem CoherentAdded.nil (env X : Env md) : CoherentAdded env X [] where
  coherent := fun _ h => nomatch h
  tablesMatch := fun _ h => nomatch h
  noBackTable := fun _ h => nomatch h

private theorem env_find?_append_mem {env : Env md} :
    ∀ {added : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      (⟨added ++ env.consts⟩ : Env md).find? k = some c →
      env.find? k = some c ∨ (c ∈ added ∧ c.name = k)
  | [], _, _, h => Or.inl h
  | a :: rest, k, c, h => by
    have hcons : (⟨a :: (rest ++ env.consts)⟩ : Env md).find? k = some c := h
    rw [Env.find?_cons] at hcons
    by_cases hak : a.name = k
    · rw [if_pos hak] at hcons
      obtain rfl := Option.some.inj hcons
      exact Or.inr ⟨List.mem_cons_self, hak⟩
    · rw [if_neg hak] at hcons
      rcases env_find?_append_mem (added := rest) hcons with hold | ⟨hmem, hnm⟩
      · exact Or.inl hold
      · exact Or.inr ⟨List.mem_cons_of_mem a hmem, hnm⟩

private theorem env_find?_append_of_ne {env : Env md} :
    ∀ {added : List (ConstantInfo md)} {k : Key md},
      (∀ ci ∈ added, ci.name ≠ k) →
      (⟨added ++ env.consts⟩ : Env md).find? k = env.find? k
  | [], _, _ => rfl
  | a :: rest, k, hne => by
    show (⟨a :: (rest ++ env.consts)⟩ : Env md).find? k = env.find? k
    rw [Env.find?_cons, if_neg (hne a List.mem_cons_self)]
    exact env_find?_append_of_ne (added := rest) (fun x hx => hne x (List.mem_cons_of_mem a hx))

/-- Prepending any `CoherentAdded env X added` batch onto `env` preserves `EnvExtCoherent`
against the unchanged glued environment `X`. -/
theorem EnvExtCoherent.append_coherent {env X : Env md} {added : List (ConstantInfo md)}
    (hx : EnvExtCoherent env X) (hcoh : CoherentAdded env X added) :
    EnvExtCoherent ⟨added ++ env.consts⟩ X where
  find := fun {k} {c} hf => by
    rcases env_find?_append_mem hf with hold | ⟨hmem, rfl⟩
    · exact hx.find hold
    · exact hcoh.coherent c hmem
  tables := fun {T} {cv} {caps} hT => by
    rcases env_find?_append_mem hT with hold | ⟨hmem, rfl⟩
    · rw [env_find?_append_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
      exact hx.tables hold
    · exact (hcoh.tablesMatch (.indInfo cv caps) hmem cv caps rfl).symm

/-- **Idempotent / re-checked single-declaration owned step gluing (`A3-F7`)**:
when a leaf checks an owned declaration `d` via `checkDeclTrieFinal` (e.g. a promoted block,
`PUnit` basis injection, or shared dependency checked by multiple leaves) whose newly added
constants `added` are already coherently present in the glued environment `X`, the glued
environment `X` stays unchanged — preserving `EnvModelUT V .verified X`, `EnvExtCoherent envLeaf' X`,
and all syntactic leaf invariants without requiring `DeclFresh X d` or `IndBlockFresh X`. -/
theorem partition_owned_idemp_step_envModelT {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md} {added : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d recs? = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
    (hcoh : CoherentAdded envLeaf X added)
    (hM : EnvModelUT V .verified X) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    PrimOpsPreserved ctx.prim envLeaf envLeaf' ∧
    EnvExtCoherent envLeaf' X ∧
    EnvModelUT V .verified X := by
  obtain ⟨ht, hp, hle, hag', hcaps', hrc', hpres, _⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  refine ⟨ht, hp, hle, hag', hcaps', hrc', hpres, ?_, hM⟩
  rw [hadded]
  exact hx.append_coherent hcoh

/-! ### Syntactic leaf-invariant propagation (`StoreInv`, `NatOpGuardInv`) across assumed & owned steps -/

theorem EnvModelT.storeInv {V : Type w} [SetTheory V] {μ : CheckMode} {X : Env md}
    (hM : EnvModelT V μ X) : Ix.Kernel.Open.StoreInv X :=
  let ⟨⟨mp, _⟩, _⟩ := hM
  ⟨mp.base2.wf, mp.base2.rec_ctors, mp.base2.proj_ok⟩

theorem EnvModelT.natOpGuardInv {V : Type w} [SetTheory V] {μ : CheckMode} {X : Env md}
    (hM : EnvModelT V μ X) : NatOpGuardInv X :=
  let ⟨⟨mp, _⟩, _⟩ := hM
  mp.toEnvFacts.nat_op_guard

theorem NatOpGuardInv.empty : NatOpGuardInv (md := md) Env.empty := by
  intro c _ hst
  unfold natOpStored at hst
  simp [Env.find?, Env.empty] at hst

theorem EnvExtThmBlind.find?_isSome_eq_nonThm {env X : Env md} (hx : EnvExtThmBlind env X)
    {k : Key md} {cX : ConstantInfo md}
    (hX : X.find? k = some cX) (hnt : cX.isThm = false)
    (hs : (env.find? k).isSome = true) : env.find? k = some cX := by
  cases hf : env.find? k with
  | none => rw [hf] at hs; exact nomatch hs
  | some c =>
    have hE := hx.toEnvExt_eraseThmVals.find (by rw [Env.find?_eraseThmVals, hf]; rfl)
    rw [Env.find?_eraseThmVals, hX] at hE
    have hEq := Option.some.inj hE
    have hcX : cX.eraseThmVal = cX :=
      ConstantInfo.eraseThmVal_of_nonThm (ConstantInfo.isThm_false_iff.mp hnt)
    rw [hcX] at hEq
    have hcEq : c = cX := ConstantInfo.eraseThmVal_eq_nonThm_mp hEq.symm hnt
    rw [hcEq]

/-- The `env`-local resolution clause of `ConstWF env c` (the only field of `ConstWF` that is
not already implied by `EnvWF X` and `ConstCoherent c cX`). -/
def ConstResolvesIn (env : Env md) (c : ConstantInfo md) : Prop :=
  c.toConstantVal.type.constsResolve env = true ∧
  (∀ cv v hint, c = .defnInfo cv v hint → v.constsResolve env = true) ∧
  (∀ cv mI rP rules, c = .recInfo cv mI rP rules → ∀ r ∈ rules,
    r.rhs.constsResolve env = true ∧
    ∀ lvls pins, r.fire = .nested lvls pins → ∀ pin ∈ pins, pin.constsResolve env = true) ∧
  (∀ tbl, c = .projInfo tbl → ∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
    b.constsResolve env = true)

/-- Every non-resolution clause of `ConstWF env c` is inherited from `EnvWF X` across
`ConstCoherent c cX`. -/
theorem constWF_of_constCoherent_resolves {env X : Env md} {c cX : ConstantInfo md}
    (hwfX : EnvWF X) (hX : X.find? c.name = some cX) (hcoh : ConstCoherent c cX)
    (hres : ConstResolvesIn env c) : ConstWF env c := by
  have hwfC := hwfX cX (List.mem_of_find?_eq_some hX)
  have hcvEq : c.toConstantVal = cX.toConstantVal := k5_coherent_toConstantVal_eq hcoh
  obtain ⟨ht1, ht2, _, ht4, hdX, hrX, hpX, hiX⟩ := hwfC
  obtain ⟨hrT, hrD, hrR, hrP⟩ := hres
  refine ⟨hcvEq ▸ ht1, hcvEq ▸ ht2, hrT, hcvEq ▸ ht4, ?_, ?_, ?_, ?_⟩
  · intro cv v hint hc
    subst hc
    have hcX : cX = .defnInfo cv v hint := ConstantInfo.canonCoherent_eq_nonThmProj_mp hcoh.symm rfl
    obtain ⟨g1, g2, _, g4⟩ := hdX cv v hint hcX
    exact ⟨g1, g2, hrD cv v hint rfl, g4⟩
  · intro cv mI rP rules hc r hr
    subst hc
    have hcX : cX = .recInfo cv mI rP rules := ConstantInfo.canonCoherent_eq_nonThmProj_mp hcoh.symm rfl
    obtain ⟨g1, g2, _, g4, g5⟩ := hrX cv mI rP rules hcX r hr
    obtain ⟨rrhs, rpins⟩ := hrR cv mI rP rules rfl r hr
    refine ⟨g1, g2, rrhs, g4, fun lvls pins hfr => ?_⟩
    obtain ⟨n1, n2, n3, n4⟩ := g5 lvls pins hfr
    exact ⟨n1, n2, fun pin hpin =>
      let ⟨p1, p2, _, p4⟩ := n3 pin hpin
      ⟨p1, p2, rpins lvls pins hfr pin hpin, p4⟩, n4⟩
  · intro tbl hc
    subst hc
    obtain ⟨tblX, rfl, hcg⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hcoh.symm
    obtain ⟨_, hlps, hnP, _, hnF, _, hbod, _, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
    obtain ⟨gsz, gbody⟩ := hpX tblX rfl
    refine ⟨by rw [← hbod, ← hnF]; exact gsz, fun i b hb => ?_⟩
    obtain ⟨b1, b2, _, b4⟩ := gbody i b (by rw [hbod]; exact hb)
    exact ⟨b1, by rw [← hlps]; exact b2, hrP tbl rfl i b hb, by rw [← hnP]; exact b4⟩
  · intro cv caps hc
    subst hc
    have hcX : cX = .indInfo cv caps := ConstantInfo.canonCoherent_eq_nonThmProj_mp hcoh.symm rfl
    exact hiX cv caps hcX

private theorem installIdempSpec_consts_mem {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {c : ConstantInfo md},
      c ∈ (installIdempSpec env cis).consts → c ∈ env.consts ∨ c ∈ cis
  | [], _, h => Or.inl h
  | ci :: rest, c, h => by
    unfold installIdempSpec at h
    cases hf : env.find? ci.name with
    | some _ =>
      rw [hf] at h
      rcases installIdempSpec_consts_mem h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem ci h2)
    | none =>
      rw [hf] at h
      rcases installIdempSpec_consts_mem h with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hold
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hold
      · exact Or.inr (List.mem_cons_of_mem ci h2)

private theorem installIdempSpec_find?_isSome_mono {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md},
      (env.find? k).isSome = true → ((installIdempSpec env cis).find? k).isSome = true
  | [], _, h => h
  | ci :: rest, k, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find?_isSome_mono h
    | none =>
      apply installIdempSpec_find?_isSome_mono
      rw [Env.find?_cons_of_isSome hf h]; exact h

/-- `EnvWF` is preserved across any coherent assumed batch whose constants resolve in the
post-install leaf environment. -/
theorem envWF_installIdempSpec_of_coherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hwf : EnvWF env) (hwfX : EnvWF X) (hcoh : CoherentAssumed env X cis)
    (hres : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec env cis) c) :
    EnvWF (installIdempSpec env cis) := by
  intro c hc
  rcases installIdempSpec_consts_mem hc with hold | hnew
  · exact Ix.Kernel.Model.constWF_mono (fun n hn => installIdempSpec_find?_isSome_mono hn) (hwf c hold)
  · obtain ⟨cX, hcX, hcEq⟩ := hcoh.coherent c hnew
    exact constWF_of_constCoherent_resolves hwfX hcX hcEq (hres c hnew)

/-- `RecCtorsStored` transfers from `X` to any leaf `env` satisfying `EnvExtCoherent env X`,
`EnvWF env`, and `RecCtorsResolved env`. -/
theorem recCtorsStored_of_envExtCoherent {env X : Env md}
    (hX : RecCtorsStored X) (hx : EnvExtCoherent env X)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) : RecCtorsStored env := by
  intro n cv mI rP rules hf r hr
  have hfX : X.find? n = some (.recInfo cv mI rP rules) := hx.find_nonThmProj hf rfl
  obtain ⟨hruleX, hKX, hEtaX⟩ := hX n cv mI rP rules hfX r hr
  obtain ⟨cvj, hctorX, hpl, hnest, hne, htele⟩ := hruleX
  have hctorIsSome : (env.find? r.ctor).isSome = true := hrc.of_find hf r hr
  have hctorE : env.find? r.ctor = some (.ctorInfo cvj r.ctorParams r.nfields) :=
    hx.find?_isSome_eq_nonThmProj hctorX rfl hctorIsSome
  have hTmatch : ∀ {T : Key md} {us : List Level} {cvT : ConstantVal md} {caps : IndCaps md},
      (cvj.type.piResult).getAppFn = .const T us →
      X.find? T = some (.indInfo cvT caps) →
      env.find? T = some (.indInfo cvT caps) := by
    intro T us cvT caps hhead hTX
    have htyRes : cvj.type.constsResolve env = true :=
      (hwf _ (List.mem_of_find?_eq_some hctorE)).2.2.1
    have hfnRes : (cvj.type.piResult).getAppFn.constsResolve env = true :=
      constsResolve_getAppFn (constsResolve_piResult cvj.type htyRes)
    rw [hhead] at hfnRes
    exact hx.find?_isSome_eq_nonThmProj hTX rfl hfnRes
  refine ⟨⟨cvj, hctorE, hpl, hnest, hne, htele⟩, ?_, ?_⟩
  · intro hk
    have hkx := hKX hk
    unfold recRuleKOf at hkx ⊢
    rw [hctorX] at hkx; rw [hctorE]; dsimp only at hkx ⊢
    cases hhd : (cvj.type.piResult).getAppFn with
    | const T us =>
      rw [hhd] at hkx; dsimp only at hkx ⊢
      cases hTX : X.find? T with
      | none => rw [hTX] at hkx; exact nomatch hkx
      | some ciT =>
        rw [hTX] at hkx
        cases ciT with
        | indInfo cvT caps =>
          rw [hTmatch hhd hTX]; exact hkx
        | _ => exact nomatch hkx
    | _ => rw [hhd] at hkx; exact nomatch hkx
  · intro heta
    have hex := hEtaX heta
    unfold recRuleEtaOf at hex ⊢
    rw [hctorX] at hex; rw [hctorE]; dsimp only at hex ⊢
    cases hhd : (cvj.type.piResult).getAppFn with
    | const T us =>
      rw [hhd] at hex; dsimp only at hex ⊢
      cases hTX : X.find? T with
      | none => rw [hTX] at hex; exact nomatch hex
      | some ciT =>
        rw [hTX] at hex
        cases ciT with
        | indInfo cvT caps =>
          rw [hTmatch hhd hTX]; exact hex
        | _ => exact nomatch hex
    | _ => rw [hhd] at hex; exact nomatch hex

/-- Backwards-compatible `EnvExtThmBlind` corollary of `recCtorsStored_of_envExtCoherent`. -/
theorem recCtorsStored_of_envExtThmBlind {env X : Env md}
    (hX : RecCtorsStored X) (hx : EnvExtThmBlind env X)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) : RecCtorsStored env :=
  recCtorsStored_of_envExtCoherent hX (EnvExtCoherent.of_envExtThmBlind hx) hwf hrc

/-- Head-presence condition for every stored projection table in `env`: the structure's
inductive former, its single constructor, and (if `tbl.off ≥ 2`) its chain axioms are present. -/
def ProjHeadsPresent (env : Env md) : Prop :=
  ∀ n tbl, env.find? n = some (.projInfo tbl) →
    (env.find? tbl.structName).isSome = true ∧
    (env.find? tbl.ctor).isSome = true ∧
    (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields → (env.find? (projChainKey tbl.structName i)).isSome = true)

/-- `ProjOkT` transfers from `X` to any leaf `env` satisfying `EnvExtCoherent env X` and
`ProjHeadsPresent env`. -/
theorem projOkT_of_envExtCoherent {env X : Env md}
    (hX : ProjOkT X) (hx : EnvExtCoherent env X) (hph : ProjHeadsPresent env) : ProjOkT env := by
  intro n tbl hf i hi
  obtain ⟨tblX, hfX, hcg⟩ := hx.find_proj_coh hf
  obtain ⟨hsn, hlps, hnP, hct, hnF, hss, _, hoff, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
  obtain ⟨h1, h2, h3, ⟨cvT, caps, hTX, hTlps, hTsp⟩, ⟨cvC, hCX, hClps, hCsp⟩, hch⟩ :=
    hX n tblX hfX i (hnF ▸ hi)
  obtain ⟨hsT, hsC, hsCh⟩ := hph n tbl hf
  dsimp only [ProjTable.entry] at h1 h2 h3 hTX hTlps hTsp hCX hClps hCsp hch ⊢
  rw [← hsn] at h1 hTX hCsp hch
  rw [← hct] at h2 hCX
  rw [← hnF] at h3 hCX hCsp
  rw [← hlps] at hTlps hClps hCsp
  rw [← hnP] at hTsp hCX hCsp
  rw [← hss] at hTsp
  rw [← hoff] at hch
  refine ⟨h1, h2, h3,
    ⟨cvT, caps, hx.find?_isSome_eq_nonThmProj hTX rfl hsT, hTlps, hTsp⟩,
    ⟨cvC, hx.find?_isSome_eq_nonThmProj hCX rfl hsC, hClps, hCsp⟩, ?_⟩
  rcases hch with hle | ⟨cv, hchX⟩
  · exact Or.inl hle
  · rcases hsCh with hle | hall
    · exact Or.inl hle
    · exact Or.inr ⟨cv, hx.find?_isSome_eq_nonThmProj hchX rfl (hall i hi)⟩

/-- Backwards-compatible `EnvExtThmBlind` corollary of `projOkT_of_envExtCoherent`. -/
theorem projOkT_of_envExtThmBlind {env X : Env md}
    (hX : ProjOkT X) (hx : EnvExtThmBlind env X) (hph : ProjHeadsPresent env) : ProjOkT env :=
  projOkT_of_envExtCoherent hX (EnvExtCoherent.of_envExtThmBlind hx) hph

theorem installIdempSpec_find_old {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      env.find? k = some c → (installIdempSpec env cis).find? k = some c
  | [], _, _, h => h
  | ci :: rest, k, c, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_old h
    | none =>
      apply installIdempSpec_find_old
      exact Env.find?_cons_of_fresh hf h

/-- Combined `StoreInv` preservation across a coherent assumed batch installed via
`installIdempSpec`. -/
theorem storeInv_installIdempSpec_of_coherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hS : Ix.Kernel.Open.StoreInv env) (hSX : Ix.Kernel.Open.StoreInv X)
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis)
    (hrc' : RecCtorsResolved (installIdempSpec env cis))
    (hres : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec env cis) c)
    (hph : ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
      ((installIdempSpec env cis).find? tbl.structName).isSome = true ∧
      ((installIdempSpec env cis).find? tbl.ctor).isSome = true ∧
      (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields →
        ((installIdempSpec env cis).find? (projChainKey tbl.structName i)).isSome = true)) :
    Ix.Kernel.Open.StoreInv (installIdempSpec env cis) := by
  have hx' : EnvExtCoherent (installIdempSpec env cis) X :=
    installIdempSpec_preserves_envExtCoherent hx hcoh
  have hwf' : EnvWF (installIdempSpec env cis) :=
    envWF_installIdempSpec_of_coherent hS.wf hSX.wf hcoh hres
  have hrcS' : RecCtorsStored (installIdempSpec env cis) :=
    recCtorsStored_of_envExtCoherent hSX.rec_ctors hx' hwf' hrc'
  have hproj' : ProjOkT (installIdempSpec env cis) := by
    intro n tbl hf i hi
    rcases installIdempSpec_find_mem hf with hold | ⟨hmem, _⟩
    · exact TowerHead.mono (fun _ _ _ hf0 => installIdempSpec_find_old hf0)
        (hS.proj_ok n tbl hold i hi)
    · obtain ⟨tblX, hfX, hcg⟩ := hx'.find_proj_coh hf
      obtain ⟨hsn, hlps, hnP, hct, hnF, hss, _, hoff, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      obtain ⟨h1, h2, h3, ⟨cvT, caps, hTX, hTlps, hTsp⟩, ⟨cvC, hCX, hClps, hCsp⟩, hch⟩ :=
        hSX.proj_ok n tblX hfX i (hnF ▸ hi)
      obtain ⟨hsT, hsC, hsCh⟩ := hph _ hmem tbl rfl
      dsimp only [ProjTable.entry] at h1 h2 h3 hTX hTlps hTsp hCX hClps hCsp hch ⊢
      rw [← hsn] at h1 hTX hCsp hch
      rw [← hct] at h2 hCX
      rw [← hnF] at h3 hCX hCsp
      rw [← hlps] at hTlps hClps hCsp
      rw [← hnP] at hTsp hCX hCsp
      rw [← hss] at hTsp
      rw [← hoff] at hch
      refine ⟨h1, h2, h3,
        ⟨cvT, caps, hx'.find?_isSome_eq_nonThmProj hTX rfl hsT, hTlps, hTsp⟩,
        ⟨cvC, hx'.find?_isSome_eq_nonThmProj hCX rfl hsC, hClps, hCsp⟩, ?_⟩
      rcases hch with hle | ⟨cv, hchX⟩
      · exact Or.inl hle
      · rcases hsCh with hle | hall
        · exact Or.inl hle
        · exact Or.inr ⟨cv, hx'.find?_isSome_eq_nonThmProj hchX rfl (hall i hi)⟩
  exact ⟨hwf', hrcS', hproj'⟩

/-- `NatOpGuardInv` preservation across `installIdempSpec` given `natOpGuard` on any newly
installed `Nat` op. -/
theorem natOpGuardInv_installIdempSpec {env : Env md} {cis : List (ConstantInfo md)}
    (hnop : NatOpGuardInv env)
    (hnew : ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
      natOpStored (installIdempSpec env cis) c.name = true →
      natOpGuard (installIdempSpec env cis) c.name = true) :
    NatOpGuardInv (installIdempSpec env cis) := by
  intro c hc hst
  unfold natOpStored at hst
  cases hf : (installIdempSpec env cis).find? c with
  | none => rw [hf] at hst; exact nomatch hst
  | some ci =>
    rw [hf] at hst
    cases ci with
    | defnInfo cv v hint =>
      rcases installIdempSpec_find_mem hf with hold | ⟨hmem, hnm⟩
      · have hg0 : natOpGuard env c = true := hnop c hc (by unfold natOpStored; rw [hold])
        have hextFind : ∀ {k : Key md} {x : ConstantInfo md},
            env.find? k = some x → (installIdempSpec env cis).find? k = some x :=
          fun h0 => installIdempSpec_find_old h0
        unfold natOpGuard at hg0 ⊢
        simp only [Bool.and_eq_true] at hg0 ⊢
        obtain ⟨⟨hlit, hdeps⟩, hbool⟩ := hg0
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · unfold natLitSupported at hlit ⊢
          simp only [Bool.and_eq_true] at hlit ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := hlit
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · cases hfn : env.find? natName with
            | none => rw [hfn] at h1; exact nomatch h1
            | some x => rw [hextFind hfn]; rw [hfn] at h1; exact h1
          · cases hfz : env.find? natZeroName with
            | none => rw [hfz] at h2; exact nomatch h2
            | some x => rw [hextFind hfz]; rw [hfz] at h2; exact h2
          · cases hfs : env.find? natSuccName with
            | none => rw [hfs] at h3; exact nomatch h3
            | some x => rw [hextFind hfs]; rw [hfs] at h3; exact h3
        · rw [List.all_eq_true] at hdeps ⊢
          intro n hn
          have hdn := hdeps n hn
          cases hfn : env.find? n with
          | none => rw [hfn] at hdn; exact nomatch hdn
          | some _ => rw [hextFind hfn]; rw [hfn] at hdn; exact hdn
        · split
          · next hcond =>
            rw [if_pos hcond] at hbool
            simp only [Bool.and_eq_true] at hbool ⊢
            refine ⟨?_, ?_⟩
            · cases hft : env.find? boolTrueName with
              | none => rw [hft] at hbool; exact nomatch hbool.1
              | some _ => rw [hextFind hft]; rw [hft] at hbool; exact hbool.1
            · cases hff : env.find? boolFalseName with
              | none => rw [hff] at hbool; exact nomatch hbool.2
              | some _ => rw [hextFind hff]; rw [hff] at hbool; exact hbool.2
          · rfl
      · rw [← hnm] at hc hf ⊢
        exact hnew (.defnInfo cv v hint) hmem hc (by unfold natOpStored; rw [hf])
    | _ => exact nomatch hst

/-- Every `rulesJND` declaration step preserves `StoreInv` (`EnvWF ∧ RecCtorsStored ∧ ProjOkT`)
with zero model on the leaf. -/
theorem declRunJ_preserves_storeInv_rulesJND {env env₂ : Env md} {d : Declaration md}
    (hS : Ix.Kernel.Open.StoreInv env)
    (hrun : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    Ix.Kernel.Open.StoreInv env₂ :=
  storeFoldRoutes (.cons hrun.nd_to_rulesJ_indRoutes .nil) hS

private theorem natOp_not_reserved {c : Key md} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    reservedBasisNames.contains c = false := by
  have hall1 : (natOpNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  have hall2 : (natDivModNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  rcases hc with h | h
  · have h1 := List.all_eq_true.mp hall1 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1
  · have h2 := List.all_eq_true.mp hall2 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h2; exact nomatch h2

private theorem natOp_is_role {c : Key md} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    keyIsRole c = true := by
  have hall1 : (natOpNames (md := md)).all keyIsRole = true := by cases md <;> decide
  have hall2 : (natDivModNames (md := md)).all keyIsRole = true := by cases md <;> decide
  rcases hc with h | h
  · exact List.all_eq_true.mp hall1 c h
  · exact List.all_eq_true.mp hall2 c h

private theorem natOpGuardInv_of_noNewNatOpDefn {env env₂ : Env md}
    (hnop : NatOpGuardInv env) (hext : EnvExt env env₂)
    (hno : ∀ c, (c ∈ natOpNames ∨ c ∈ natDivModNames) →
      ∀ cv v hint, env₂.find? c = some (.defnInfo cv v hint) →
        env.find? c = some (.defnInfo cv v hint)) :
    NatOpGuardInv env₂ := by
  intro c hc hst
  unfold natOpStored at hst
  cases hf : env₂.find? c with
  | none => rw [hf] at hst; exact nomatch hst
  | some ci =>
    rw [hf] at hst
    cases ci with
    | defnInfo cv v hint =>
      have hold := hno c hc cv v hint hf
      exact natOpGuard_ext hext (hnop c hc (by unfold natOpStored; rw [hold]))
    | _ => exact nomatch hst

private theorem natOpGuardInv_of_basis {env env₂ : Env md} {kind : BasisKind}
    (hnop : NatOpGuardInv env) (hrun : DeclBasisRun env kind env₂) :
    NatOpGuardInv env₂ := by
  refine natOpGuardInv_of_noNewNatOpDefn hnop (basisRun_envExt hrun) ?_
  intro c hc cv v hint hf
  have hns : NewSat env env₂ (fun ci =>
      (match ci with | .projInfo _ => true | _ => reservedBasisNames.contains ci.name) = true) :=
    basis_newSat (basis_declsA_reserved kind) hrun
  rcases hns c (.defnInfo cv v hint) hf with hold | hres
  · exact hold
  · have hnm : cv.name = c := Ix.Kernel.Semantics.Env.find?_name hf
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hres
    rw [hnm, natOp_not_reserved hc] at hres
    exact nomatch hres

/-- Every `rulesJND` declaration step preserves `NatOpGuardInv` with zero model on the leaf. -/
theorem declRunJ_preserves_natOpGuardInv {env env₂ : Env md} {d : Declaration md}
    (hnop : NatOpGuardInv env)
    (hrun : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    NatOpGuardInv env₂ := by
  have hext : EnvExt env env₂ := declRunJ_envExt_routes hrun
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', _, _, rfl, hnat, hdm⟩ := hrun
    intro c hc hst
    by_cases hceq : cv.name = c
    · subst hceq
      rcases hc with hn | hd
      · exact (hnat (List.contains_iff_mem.mpr hn)).1
      · have hdiv := (hdm (List.contains_iff_mem.mpr hd)).1
        unfold divModEnvGuard at hdiv
        simp only [Bool.and_eq_true] at hdiv
        exact hdiv.1.1.1.1
    · have hst0 : natOpStored env c = true := by
        unfold natOpStored at hst ⊢
        have hfEq : Env.find? ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: env.consts⟩ c =
            env.find? c := by
          rw [Env.find?_cons]
          split
          · next heq => exact absurd heq hceq
          · rfl
        rw [hfEq] at hst
        exact hst
      exact natOpGuard_ext hext (hnop c hc hst0)
  | thmDecl _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | opaqueDecl _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨_, _, hbr⟩
    · exact hnop
    · rcases hbr with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
        rw [Env.find?_cons] at hf
        split at hf
        · exact nomatch hf
        · exact hf
      · exact hnop
  | basisDecl _ => exact natOpGuardInv_of_basis hnop hrun
  | quotDecl k _ =>
    cases k with
    | type => exact natOpGuardInv_of_basis hnop hrun
    | ctor | lift | ind | sound => subst hrun; exact hnop
  | indDecl block _ =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some _ => rw [hpin] at hrun; exact natOpGuardInv_of_basis hnop hrun
    | none =>
      rw [hpin] at hrun
      refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun c hc cv v hint hf => ?_
      rcases hrun with ⟨_, _, hN⟩ | hM | ⟨_, _, hN⟩ | hT
      · have hns := native_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ hh => nomatch hh) hN
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · have hns := modeled_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ _ _ _ hh => nomatch hh) hM
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · have hns := nativeNoRec_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ hh => nomatch hh) hN
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · obtain ⟨ws, _, _, _, rfl, _⟩ := hT
        have hf' : (⟨(twinRecs ws ++ twinModels ws) ++ env.consts⟩ : Env md).find? c =
            some (.defnInfo cv v hint) := by
          simpa [List.append_assoc] using hf
        rcases env_find?_append_mem hf' with hold | ⟨hmem, hnm⟩
        · exact hold
        · rcases List.mem_append.mp hmem with hrec | hmod
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hrec
            exact nomatch heq
          · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hmod
            unfold TwinRecPart.modelInfo? at hw
            obtain ⟨⟨_, _, _⟩, _, heq⟩ := Option.map_eq_some_iff.mp hw
            have hnmEq : (ConstantInfo.defnInfo cv v hint).name = auxKey w.cvW.name .model := by
              rw [← heq]; rfl
            have hcEq : c = auxKey w.cvW.name .model := hnm.symm.trans hnmEq
            have hr := natOp_is_role hc
            rw [hcEq] at hr
            simp [keyIsRole, auxKey] at hr

/-! ## Part 4: `Rename`/`Frame` cross-leaf isolation and leaf-local `.model` keys -/

/-- Every `EnvFrame P env X` (`Rename/Frame.lean`) on a `P`-good environment `env`
is an `EnvExtThmBlind env X`. -/
theorem EnvExtThmBlind.of_envFrame {P : KeyScope md} {env X : Env md}
    (hfr : EnvFrame P env X)
    (hdom : ∀ k c, env.find? k = some c → k.Good P)
    (hpt : ∀ T cv caps, env.find? T = some (.indInfo cv caps) → (projTableName T).Good P) :
    EnvExtThmBlind env X where
  find := fun {k} {c} hf => by
    have hEq := hfr.find_eq (hdom k c hf)
    rw [hf] at hEq
    cases c with
    | thmInfo _ v => exact ⟨v, hEq⟩
    | _ => exact hEq
  tables := fun hT => congrArg (Option.map ConstantInfo.eraseThmVal) (hfr.find_eq (hpt _ _ _ hT))

/-- A leaf-local `.model` key `auxKey k .model` is distinct from every user `.id` or `.role` key. -/
theorem auxKey_model_ne_id (k : Key md) (a : md.Id) : auxKey k .model ≠ .id a :=
  fun h => nomatch h

theorem auxKey_model_ne_role (k : Key md) (r : Role) : auxKey k .model ≠ .role r :=
  fun h => nomatch h

/-- Leaf-local `.model` isolation condition: no recursor already present on the leaf
without a `.model` definition acquires one retroactively in `X`. -/
def NoLateModel (env X : Env md) : Prop :=
  ∀ {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
    env.find? k = some (.recInfo cv mI rP rules) →
    (∀ cvm mval hint, env.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)) →
    ∀ cvm mval hint, X.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)

/-- Construct `TwinEnvCompat env X` directly from syntactic leaf invariants (`EnvWF`,
`RecCtorsResolved`) and `NoLateModel env X`. -/
theorem twinEnvCompat_of_leaf_invariants {env X : Env md}
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnlm : NoLateModel env X) :
    TwinEnvCompat env X where
  ctorTypesResolve := ctorTypesResolve_of_envWF hwf
  recCtorsResolve := fun hf => hrc.of_find hf
  noLateModel := hnlm

/-! ## Part 5: Multi-leaf DAG gluing capstone -/

/-- One atomic step in a topological multi-leaf partition schedule over `n` leaves,
advancing either an assuming leaf (leaving the glued environment `X` unchanged) or
an owning leaf (checking one declaration via `checkDeclTrieFinal` using only syntactic
leaf invariants and advancing both the leaf and the glued environment `X`). -/
inductive PartitionStep (n : Nat) :
    (Fin n → Env md) → Env md → (Fin n → Env md) → Env md → Prop where
  /-- Leaf `k` advances a coherent batch of assumed constants via `advanceAssumedListFinal`. -/
  | assumed (k : Fin n) {leafEnvs : Fin n → Env md} {X : Env md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {cis : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hadv : advanceAssumedListFinal (ctx, limit, leafEnvs k) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed (leafEnvs k) X cis) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X
  /-- Leaf `k` checks an owned declaration `d` via `checkDeclTrieFinal` under syntactic
  leaf invariants only, adding the exact same `added` constants to both `leafEnvs k`
  and the glued environment `X`. -/
  | owned (k : Fin n) {leafEnvs : Fin n → Env md} {X X' : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {d : Declaration md}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hwf : EnvWF (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hnop : NatOpGuardInv (leafEnvs k))
      (hprim : PrimEnableValidND ctx.prim (leafEnvs k))
      {recs? : Option (BlockRecords md)}
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, leafEnvs k) d recs? = .ok (ctx', limit', envLeaf'))
      (hnlm : NoLateModel (leafEnvs k) X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        BlockProjFnsFresh X block nP)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ (leafEnvs k).consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = leafEnvs k ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ (leafEnvs k).consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X'
  /-- **Idempotent / re-checked owned declaration step (`A3-F7`)**: leaf `k` checks an
  owned declaration `d` via `checkDeclTrieFinal` (e.g. a promoted inductive block, `PUnit`
  basis injection, or shared dependency checked by multiple leaves) whose added constants
  `added` are already coherently present in the glued environment `X` (`CoherentAdded`).
  Leaves `X` unchanged without requiring `DeclFresh X d` or `IndBlockFresh X`. -/
  | ownedIdemp (k : Fin n) {leafEnvs : Fin n → Env md} {X : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {d : Declaration md} {added : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hwf : EnvWF (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hnop : NatOpGuardInv (leafEnvs k))
      (hprim : PrimEnableValidND ctx.prim (leafEnvs k))
      {recs? : Option (BlockRecords md)}
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, leafEnvs k) d recs? = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ (leafEnvs k).consts⟩)
      (hcoh : CoherentAdded (leafEnvs k) X added) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X

/-- A complete multi-leaf partition schedule starting from empty leaf environments and
the empty glued environment. -/
inductive PartitionSchedule (n : Nat) : (Fin n → Env md) → Env md → Prop where
  | empty : PartitionSchedule n (fun _ => Env.empty) Env.empty
  | step {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md} :
      PartitionSchedule n leafEnvs X →
      PartitionStep n leafEnvs X leafEnvs' X' →
      PartitionSchedule n leafEnvs' X'

/-- **Single-step preservation of the multi-leaf gluing invariant**:
`EnvModelUT V .verified X ∧ ∀ j, EnvExtCoherent (leafEnvs j) X`. -/
theorem partition_step_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md}
    (hstep : PartitionStep n leafEnvs X leafEnvs' X')
    (hM : EnvModelUT V .verified X)
    (hExt : ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) :
    EnvModelUT V .verified X' ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs' j) X' := by
  cases hstep with
  | assumed k hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv (hExt k) hcoh
    refine ⟨hM, fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact hExt j
  | owned k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ hfresh hfreshInd hprojFns
      hfreshPt hXeq =>
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hrel₁⟩ :=
      partition_owned_step_envModelT hblock hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
        (hExt k) hfresh hfreshInd hprojFns hfreshPt hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ (leafEnvs k).consts = a2 ++ (leafEnvs k).consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right hc
          subst ha; rfl
    subst hEqX
    refine ⟨hM₁, fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx₁
    · rw [if_neg hjk]; exact (hExt j).trans (EnvExtCoherent.of_envExt hXX₁)
  | ownedIdemp k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT hinv hwfT hag hnla hcaps hwf hrc hnop hprim
        hcheck (hExt k) hadded hcoh hM
    refine ⟨hM', fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact hExt j

/-- **Multi-leaf DAG gluing theorem (`EnvModelUT`)**:
every completed `PartitionSchedule` yields a full verified model `EnvModelUT V .verified X`
(with `ThmValOk`, `LfpCover` and `EtaFamiliesClosed`) on the glued union `X`, and every leaf's
environment embeds into `X` via `EnvExtCoherent`. -/
theorem partition_fold_envModelT (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelUT V .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
  induction hsched with
  | empty => exact ⟨EnvModelUT.empty, fun _ => EnvExtCoherent.refl Env.empty⟩
  | step _ hstep ih => exact partition_step_envModelT hblock hstep ih.1 ih.2

/-- **Public `Ix.Kernel.Model` soundness for a glued multi-leaf partition**. -/
theorem partition_glued_model_sound (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    Nonempty (Ix.Kernel.Model V X) := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hblock hsched
  exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩

/-- **Consistency (`False`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `False`. -/
theorem partition_no_proof_of_False (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hblock hsched
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- **Consistency (`Empty`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `Empty`. -/
theorem partition_no_proof_of_Empty (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hblock hsched
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- **Per-leaf consistency (`False`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `False`. -/
theorem partition_leaf_no_proof_of_False (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT V hblock hsched
  obtain ⟨cX, hcX, hcc⟩ := (hExt k).find hf
  have hcv : cX.toConstantVal = c.toConstantVal := (k5_coherent_toConstantVal_eq hcc).symm
  exact no_constant_of_False mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

/-- **Per-leaf consistency (`Empty`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `Empty`. -/
theorem partition_leaf_no_proof_of_Empty (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md))) {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT V hblock hsched
  obtain ⟨cX, hcX, hcc⟩ := (hExt k).find hf
  have hcv : cX.toConstantVal = c.toConstantVal := (k5_coherent_toConstantVal_eq hcc).symm
  exact no_constant_of_Empty mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

/-! ## Part 6: Single-leaf schedules (`LeafStep`, `LeafScheduleFrom`) and multi-leaf lifting -/

/-- One atomic step of a single leaf against an evolving glued environment `X`
(supporting assumed-constant advancement, fresh owned declarations, and idempotent /
re-checked owned declarations). -/
inductive LeafStep : Env md → Env md → Env md → Env md → Prop where
  | assumed {envLeaf envLeaf' X : Env md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {cis : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed envLeaf X cis) :
      LeafStep envLeaf X envLeaf' X
  | owned {envLeaf envLeaf' X X' : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprim : PrimEnableValidND ctx.prim envLeaf)
      {recs? : Option (BlockRecords md)}
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d recs? = .ok (ctx', limit', envLeaf'))
      (hnlm : NoLateModel envLeaf X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        BlockProjFnsFresh X block nP)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = envLeaf ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      LeafStep envLeaf X envLeaf' X'
  | ownedIdemp {envLeaf envLeaf' X : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md} {added : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprim : PrimEnableValidND ctx.prim envLeaf)
      {recs? : Option (BlockRecords md)}
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d recs? = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added) :
      LeafStep envLeaf X envLeaf' X

/-- A multi-step execution trace of a single leaf starting from `(envLeaf₀, X₀)` and ending at
`(envLeaf', X')`. -/
inductive LeafScheduleFrom (envLeaf₀ X₀ : Env md) : Env md → Env md → Prop where
  | refl : LeafScheduleFrom envLeaf₀ X₀ envLeaf₀ X₀
  | step {env₁ X₁ env₂ X₂ : Env md} :
      LeafScheduleFrom envLeaf₀ X₀ env₁ X₁ →
      LeafStep env₁ X₁ env₂ X₂ →
      LeafScheduleFrom envLeaf₀ X₀ env₂ X₂

theorem LeafScheduleFrom.trans {e0 X0 e1 X1 e2 X2 : Env md}
    (h1 : LeafScheduleFrom e0 X0 e1 X1) (h2 : LeafScheduleFrom e1 X1 e2 X2) :
    LeafScheduleFrom e0 X0 e2 X2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

/-- Single-leaf step preserves `EnvExt X X'`, `EnvModelUT V .verified X'`, and
`EnvExtCoherent envLeaf' X'`. -/
theorem leafStep_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStep envLeaf X envLeaf' X')
    (hM : EnvModelUT V .verified X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelUT V .verified X' ∧ EnvExtCoherent envLeaf' X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hcoh
    exact ⟨EnvExt.refl X, hM, hx'⟩
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ hfresh hfreshInd hprojFns
      hfreshPt hXeq =>
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hrel₁⟩ :=
      partition_owned_step_envModelT hblock hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
        hx hfresh hfreshInd hprojFns hfreshPt hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ envLeaf.consts = a2 ++ envLeaf.consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right hc
          subst ha; rfl
    subst hEqX
    exact ⟨hXX₁, hM₁, hx₁⟩
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT hinv hwfT hag hnla hcaps hwf hrc hnop hprim
        hcheck hx hadded hcoh hM
    exact ⟨EnvExt.refl X, hM', hx'⟩

/-- Multi-step single-leaf schedule preserves `EnvExt X₀ X'`, `EnvModelUT V .verified X'`,
and `EnvExtCoherent envLeaf' X'`. -/
theorem leafScheduleFrom_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleFrom envLeaf₀ X₀ envLeaf' X')
    (hM : EnvModelUT V .verified X₀)
    (hx : EnvExtCoherent envLeaf₀ X₀) :
    EnvExt X₀ X' ∧ EnvModelUT V .verified X' ∧ EnvExtCoherent envLeaf' X' := by
  induction hsched with
  | refl => exact ⟨EnvExt.refl X₀, hM, hx⟩
  | step _ hstep ih =>
    obtain ⟨hExt1, hM1, hx1⟩ := ih
    obtain ⟨hExt2, hM2, hx2⟩ := leafStep_envModelT hblock hstep hM1 hx1
    exact ⟨hExt1.trans hExt2, hM2, hx2⟩

/-- Embed a single-leaf step at slot `k : Fin n` into a multi-leaf `PartitionStep n`. -/
theorem LeafStep.toPartitionStep {n : Nat} (k : Fin n)
    {leafEnvs : Fin n → Env md} {envLeaf' X X' : Env md}
    (hstep : LeafStep (leafEnvs k) X envLeaf' X') :
    PartitionStep n leafEnvs X (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    exact .assumed k hinv hag hcaps hrc hadv hcoh
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hprojFns
      hfreshPt hXeq =>
    exact .owned k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd
      hprojFns hfreshPt hXeq
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    exact .ownedIdemp k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh

/-- Lift any single-leaf schedule `LeafScheduleFrom (leafEnvs k) X envLeaf' X'` at slot `k`
directly onto an existing `PartitionSchedule n leafEnvs X`, updating only slot `k` and
advancing `X` to `X'`. -/
theorem LeafScheduleFrom.liftToPartition {n : Nat} (k : Fin n)
    {leafEnvs : Fin n → Env md} {X envLeaf' X' : Env md}
    (hpart : PartitionSchedule n leafEnvs X)
    (hleaf : LeafScheduleFrom (leafEnvs k) X envLeaf' X') :
    PartitionSchedule n (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j
      by_cases hjk : j = k
      · rw [if_pos hjk, hjk]
      · rw [if_neg hjk]
    rw [hfun]
    exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStep ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionSchedule.step ih (hstepAt.toPartitionStep k)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun] at hnext
    exact hnext

/-! ## Part 7: Declaration Kept-In Extraction & Leaf-Schedule Monotonicity -/

/-- Annotation preserves bare `.const n us` expressions identically. -/
theorem annot_const_eq {d : Nat} {n : Key md} {us : List Level} {e' : Expr md}
    (h : Rules.Annot d (.const n us) e') : e' = .const n us := by
  cases h
  rfl

/-- Every lookup in `env` transfers across `EnvExtCoherent env X` to a coherent entry `cX`
in `X` with identical `toConstantVal` (name, level parameters, and annotated type). -/
theorem EnvExtCoherent.find?_coherent {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {c : ConstantInfo md} (hf : env.find? k = some c) :
    ∃ cX, X.find? k = some cX ∧ ConstCoherent c cX ∧ cX.toConstantVal = c.toConstantVal := by
  obtain ⟨cX, hcX, hcc⟩ := hx.find hf
  exact ⟨cX, hcX, hcc, (k5_coherent_toConstantVal_eq hcc).symm⟩

/-- Every lookup in `env` transfers across `EnvExtThmBlind env X` to a coherent entry `cX`
in `X` with identical `toConstantVal` (name, level parameters, and annotated type). -/
theorem EnvExtThmBlind.find?_coherent {env X : Env md} (hx : EnvExtThmBlind env X)
    {k : Key md} {c : ConstantInfo md} (hf : env.find? k = some c) :
    ∃ cX, X.find? k = some cX ∧ ConstCoherent c cX ∧ cX.toConstantVal = c.toConstantVal :=
  (EnvExtCoherent.of_envExtThmBlind hx).find?_coherent hf

/-- Every `LeafStep` is lookup-monotone on the leaf environment (`envLeaf → envLeaf'`). -/
theorem LeafStep.find?_mono {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStep envLeaf X envLeaf' X') {k : Key md} {c : ConstantInfo md}
    (hf : envLeaf.find? k = some c) : envLeaf'.find? k = some c := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv _ =>
    obtain ⟨_, _, _, _, _, henv', _⟩ := advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
    rw [henv']
    exact installIdempSpec_find_old hf
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hres⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    rcases hres with rfl | hrun
    · exact hf
    · exact (declRunJ_envExt_routesU hrun).find hf
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hres⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    rcases hres with rfl | hrun
    · exact hf
    · exact (declRunJ_envExt_routesU hrun).find hf

/-- Multi-step `LeafScheduleFrom` is lookup-monotone on the leaf environment. -/
theorem LeafScheduleFrom.find?_mono {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleFrom envLeaf₀ X₀ envLeaf' X') {k : Key md} {c : ConstantInfo md}
    (hf : envLeaf₀.find? k = some c) : envLeaf'.find? k = some c := by
  induction hsched with
  | refl => exact hf
  | step _ hstep ih => exact hstep.find?_mono ih

private theorem env_cons_ne_self {env : Env md} (ci : ConstantInfo md) :
    (⟨ci :: env.consts⟩ : Env md) ≠ env := by
  intro h
  have hl := congrArg (fun e : Env md => e.consts.length) h
  simp only [List.length_cons] at hl
  omega

private theorem checkConstantValFinal_name_lps {fuel : Nat} {pre : Bool}
    {ctx : FinalEnv md} {limit : Nat} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams := by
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
        exact ⟨rfl, rfl⟩

private theorem checkDefnValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value jv : Expr md} {hint : ReducibilityHint}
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

private theorem checkThmValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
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

private theorem checkOpaqueValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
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

private theorem checkDeclTrieFinal_ne_env_of_defn {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    {recs? : Option (BlockRecords md)}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) recs? =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.defnDecl cv value hint) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => simp only [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        simp only [hdv] at h
        have hcons := checkDefnValFinal_env_cons hdv
        have htail : ∀ (natOk : SilentM md Unit),
            ((match natOk with
              | SilentM.error _ => SilentM.error ()
              | SilentM.ok _ =>
                if keyListContainsFO natDivModNames cv'.name then
                  match checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
                  | SilentM.ok _ => SilentM.ok (ctx2, limit2, env2)
                  | SilentM.error _ => SilentM.error ()
                else SilentM.ok (ctx2, limit2, env2)) : SilentM md (FinalEnv md × Nat × Env md)) =
              SilentM.ok (ctx', limit', env') →
            env' = env2 := by
          intro natOk hno
          cases natOk with
          | error _ => exact nomatch hno
          | ok _ =>
            dsimp only at hno
            by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
            · rw [if_pos hdm] at hno
              cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
              | error _ => simp only [hdmc] at hno; exact nomatch hno
              | ok _ =>
                simp only [hdmc] at hno
                exact (congrArg (fun p => p.2.2) (SilentM.ok.inj hno)).symm
            · rw [if_neg hdm] at hno
              exact (congrArg (fun p => p.2.2) (SilentM.ok.inj hno)).symm
        have heq := htail _ h
        rw [heq, hcons]
        exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_thm {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    {recs? : Option (BlockRecords md)}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) recs? =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.thmDecl cv value) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      obtain ⟨jv, hcons⟩ := checkThmValFinal_env_cons h
      rw [hcons]
      exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_opaque {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    {recs? : Option (BlockRecords md)}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) recs? =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.opaqueDecl cv value) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      have hcons := checkOpaqueValFinal_env_cons h
      rw [hcons]
      exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_axiom {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md}
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    {recs? : Option (BlockRecords md)}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) recs? =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.axiomDecl cv) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hqF : keyEqFO cv.name quotSoundName = false := by
    rw [keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotQuot
  simp only [hqF, hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hco : keyIsCompilerTrustOpaqueFO cv.name = true
  · rw [if_pos hco] at h; exact nomatch h
  · rw [if_neg hco] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cvA =>
      simp only [hcv] at h
      have hnm : cvA.name = cv.name := (checkConstantValFinal_name_lps hcv).1
      by_cases hstd : stdAxiomOkIdx ctx.trie limit cvA = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have he := congrArg (fun p => p.2.2) ht
          dsimp only at he
          rw [← he]
          exact env_cons_ne_self _
      · rw [if_neg hstd] at h
        by_cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        · rw [if_neg hpc] at h
          have hsF : keyEqFO cvA.name sorryAxName = false := by
            rw [hnm, keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotSorry
          simp only [hsF, Bool.false_eq_true, ↓reduceIte] at h
          exact nomatch h

/-- **Declaration kept-in extraction for `.defnDecl`**: an accepted `checkDeclTrieFinal` step
on `.defnDecl cv value hint` always installs `.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint`
at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_defn
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) recs? =
      .ok (ctx', limit', env')) :
    ∃ type' value',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: env.consts⟩ ∧
      env'.find? cv.name = some (.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_defn hcheck)
  · obtain ⟨type', value', hcv, _, henv', _, _⟩ := hrun
    refine ⟨type', value', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for `.thmDecl`**: an accepted `checkDeclTrieFinal` step
on `.thmDecl cv value` always installs `.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'`
at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_thm
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) recs? =
      .ok (ctx', limit', env')) :
    ∃ type' value',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value' :: env.consts⟩ ∧
      env'.find? cv.name = some (.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value') := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_thm hcheck)
  · obtain ⟨type', value', hcv, _, _, henv'⟩ := hrun
    refine ⟨type', rulesJND.thmValue value value', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for non-compiler-trust `.opaqueDecl`**: installs
`.axiomInfo ⟨cv.name, cv.levelParams, type'⟩` at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_opaque
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) recs? =
      .ok (ctx', limit', env')) :
    ∃ type',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ ∧
      env'.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_opaque hnotTrust hcheck)
  · obtain ⟨type', _, hcv, _, henv'⟩ := hrun
    refine ⟨type', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for non-special `.axiomDecl`**: installs
`.axiomInfo ⟨cv.name, cv.levelParams, type'⟩` at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_axiom
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    {recs? : Option (BlockRecords md)}
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) recs? =
      .ok (ctx', limit', env')) :
    ∃ type',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ ∧
      env'.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_axiom hnotTrust hnotQuot hnotSorry hcheck)
  · rcases hrun with ⟨hq, _⟩ | ⟨type', hcv, hbr⟩
    · exact absurd hq hnotQuot
    · rcases hbr with ⟨_, henv'⟩ | ⟨_, _, _, hsor, _⟩
      · refine ⟨type', hcv.2.2.2.2.2.2.1, henv', ?_⟩
        rw [henv', Env.find?_cons]
        simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
      · exact absurd hsor hnotSorry

/-! ## Part 8: Finding 44 Non-`Prop` Projection-Guard Coherence Witnesses & Controls -/

section Finding44Controls

def f44ProdKey : Key .source := .id (.str .anonymous "Prod")
def f44ProdMkKey : Key .source := .id (.str (.str .anonymous "Prod") "mk")

/-- `Prod.{u, v}`-shaped non-`Prop` structure projection table as installed by the owning leaf
(`NativeFast.checkNativeTableFast` / `structProjGuardsFO`, carrying `[.succ (.param 0), .succ (.param 1)]`). -/
def f44ProdTblOwned : ProjTable .source :=
  { structName := f44ProdKey
    levelParams := [0, 1]
    numParams := 2
    ctor := f44ProdMkKey
    numFields := 2
    structSort := .succ (.max (.param 0) (.param 1))
    bodies := #[.bvar 2, .bvar 1]
    guards := [.succ (.param 0), .succ (.param 1)]
    off := 1 }

/-- Same `Prod.{u, v}` projection table as constructed by an assuming leaf (`ClaimVerify.lean`),
carrying elided `[.zero, .zero]` guards because `structSort.evalOne = 2 ≠ 0`. -/
def f44ProdTblAssumed : ProjTable .source :=
  { f44ProdTblOwned with guards := [.zero, .zero] }

/-- `Prod.{u, v}` inductive header constant. -/
def f44ProdIndCi : ConstantInfo .source :=
  .indInfo ⟨f44ProdKey, [0, 1],
    .forallE (.sort (.succ (.param 0)))
      (.forallE (.sort (.succ (.param 1)))
        (.sort (.succ (.max (.param 0) (.param 1)))) .leanNever)
      .leanNever⟩ {}

/-- **Positive witness (Finding 44 Gap 1)**: a non-`Prop` `Prod`-shaped structure with elided
`[.zero, .zero]` assumed guards is `ConstCoherent` with the owning leaf's full-guard table. -/
theorem posControl_prod_nonProp_constCoherent :
    ConstCoherent (.projInfo f44ProdTblAssumed) (.projInfo f44ProdTblOwned) := by
  exact k2c_projInfo_nonProp_guards_coherent f44ProdTblOwned
    [.zero, .zero] [.succ (.param 0), .succ (.param 1)] (by decide)

/-- **Positive witness (Finding 44 Gap 1)**: `CoherentAssumed` holds for a batch containing the
`Prod`-shaped `.indInfo` + `.projInfo` with `[.zero, .zero]` guards against an owning `X`
carrying `[.succ (.param 0), .succ (.param 1)]` guards. -/
theorem posControl_prod_nonProp_coherentAssumed :
    CoherentAssumed Env.empty
      (⟨[.projInfo f44ProdTblOwned, f44ProdIndCi]⟩ : Env .source)
      [f44ProdIndCi, .projInfo f44ProdTblAssumed] := by
  refine ⟨?_, ?_, fun _ _ _ _ _ h => nomatch h⟩
  · intro ci hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨f44ProdIndCi, ?_, ConstCoherent.refl _⟩
      rfl
    · refine ⟨.projInfo f44ProdTblOwned, ?_, posControl_prod_nonProp_constCoherent⟩
      rfl
  · intro ci hmem cv caps hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · dsimp only [f44ProdIndCi] at hci
      cases hci
      have hfindL : (installIdempSpec Env.empty [f44ProdIndCi, .projInfo f44ProdTblAssumed]).find?
          (projTableName f44ProdKey) = some (.projInfo f44ProdTblAssumed) := rfl
      have hfind2 : (⟨[.projInfo f44ProdTblOwned, f44ProdIndCi]⟩ : Env .source).find?
          (projTableName f44ProdKey) = some (.projInfo f44ProdTblOwned) := rfl
      rw [hfindL, hfind2]
      exact congrArg some posControl_prod_nonProp_constCoherent
    · exact nomatch hci

/-- **Negative control (Finding 44 Gap 1 soundness)**: on a `Prop` structure (`structSort = .zero`),
`ConstCoherent` STILL requires verbatim `guards` equality — elided `[.zero, .zero]` guards are
NOT coherent with non-zero field-sort guards `[.succ .zero, .zero]`. -/
def f44PropTblOwned : ProjTable .source :=
  { f44ProdTblOwned with
    structSort := .zero
    guards := [.succ .zero, .zero] }

def f44PropTblForged : ProjTable .source :=
  { f44PropTblOwned with guards := [.zero, .zero] }

theorem negControl_prop_guards_not_constCoherent :
    ¬ ConstCoherent (.projInfo f44PropTblForged) (.projInfo f44PropTblOwned) := by
  intro h
  unfold ConstCoherent ConstantInfo.canonCoherent ProjTable.canonNonPropGuards at h
  have hg := congrArg (fun ci => match ci with | .projInfo t => t.guards | _ => []) h
  exact nomatch hg

theorem posControl_f44_prod_evalOne_nonzero :
    f44ProdTblAssumed.structSort.evalOne ≠ 0 := by decide

theorem posControl_f44_prod_canonGuards_eq :
    f44ProdTblAssumed.canonNonPropGuards.guards = f44ProdTblOwned.canonNonPropGuards.guards := rfl

theorem negControl_f44_prop_canonGuards_ne :
    f44PropTblForged.canonNonPropGuards.guards ≠ f44PropTblOwned.canonNonPropGuards.guards := by decide

end Finding44Controls

end Ix.Kernel

/-- info: 'Ix.Kernel.posControl_prod_nonProp_constCoherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.posControl_prod_nonProp_constCoherent

/-- info: 'Ix.Kernel.posControl_prod_nonProp_coherentAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.posControl_prod_nonProp_coherentAssumed

/-- info: 'Ix.Kernel.negControl_prop_guards_not_constCoherent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.negControl_prop_guards_not_constCoherent
