import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Verify.Cached.FinalRef

/-! # Conditional Per-Leaf Soundness for `runInterleaved` & Five-Kind Builder Coherence (`S1`, `S4`, `A3-F4`, `A3-F6`, `S5`)

Retires the unsatisfiable `AssumedStepsSound` predicate (`IxVM/Soundness.lean`) and proves
the real compositional soundness theorem directly for `ClaimVerify.runInterleaved` (used by
`IxCCAiur.IxVM.verify` on every sharded claim where `claimStoreFrontier = some _`):

1. **Planner & Executor Witness Extraction (§1):**
   - `planInterleavedLoop_steps_witnessed`: every `.assumed cis` step in `planInterleavedLoop`
     is witnessed by a concrete `stepAssumedAt` call on some `addr ∈ st.order`, and every
     `.owned ds effPre` step is witnessed by a concrete `buildOwnedDeclsAt` call.
   - `execInterleavedFinalLoop_noLateAux`: `FinalTrieInv`-only backward `NoLateAux`
     propagation along `execInterleavedFinalLoop`.
2. **Real Compositional Leaf Contracts (§2):**
   - `AssumedBatchCoherent envLeaf X prim cis`: requires assumed constants only to be
     `ConstCoherent` with the glued environment `X` (`CoherentAssumed`), resolving in the
     leaf (`ConstResolvesIn`), with projection-table heads and `Nat`-op guards, and
     preserving `PrimEnableValidND prim` (automatic when `prim = PrimEnable.none`).
     Requires **zero** `EnvModelT` / **zero** `ThmValOk` on `envLeaf`!
   - `OwnedDeclGlue envLeaf envLeaf' X d`: permits EVERY owned declaration checked by
     `checkDeclTrieFinal` to be EITHER fresh in `X` (`LeafStep.owned`) OR already coherently
     present in `X` (`LeafStep.ownedIdemp` — closing `A3-F7` for promoted blocks, `PUnit`
     basis injections, and shared dependencies checked by multiple leaves).
3. **Per-Leaf Conditional Soundness Directly for `runInterleaved` & `runCertifiedKernelTrie` (§3):**
   - `checkDeclsTrieFinalLoop_leafSchedule`: declaration-by-declaration decomposition into
     `LeafScheduleFrom`, automatically propagating `StoreInv`, `NatOpGuardInv`,
     `RecCtorsResolved`, and `PrimEnableValidND` with zero `EnvModelT` on the leaf.
   - `execInterleavedFinalLoop_leafSchedule`: arbitrary `prim : PrimEnable` interleaved
     schedule construction (supporting both validator 4/11 `primEnableForPlan` and
     validator 3/10 `PrimEnable.none`).
   - `runInterleaved_conditional_sound`: given `EnvModelT V .verified X` and
     `InterleavedLeafCoherent`, `runInterleaved rt hashWordsFn st = some res` constructs a
     concrete `LeafScheduleFrom Env.empty X res.2 X'` extending `X` to `X'` with
     `EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`, and exact
     final-trie agreement `finalFind? res.1.trie = res.2.find?`.
   - `runCertifiedKernelTrie_leafSchedule`: matching `LeafScheduleFrom` theorem for
     self-contained leaves (`claimStoreFrontier = none`).
4. **Seed Storage Transfer into Glued `X'` (§4):**
   - `SeedStoredInEnv rt hashWordsFn st env addr` (strictly false on `Env.empty`, covering
     strict `keyOfAddr rt` keys for singletons and all member + constructor keys of `.muts`
     blocks).
   - `seedsStored_to_glued` & `runInterleaved_conditional_sound_with_seeds`: proves that
     `seedsStored rt hashWordsFn st res.1.trie seeds = true` implies every seed `s ∈ seeds`
     is stored in the glued environment `X'`.
5. **Builder-Level Five-Kind Coherence (`A3-F6`, §5):**
   Direct theorems about `ClaimVerify`'s actual assumed builders (`buildAssumedSingletonCis`,
   `buildAssumedOneMutsDefnCis`, `buildAssumedMutsIndCis`, `buildAssumedStandaloneRecCis`,
   `buildAssumedRecRules`, `ctorFieldMentionsConst`, `finalizeAssumedExpr`) connected to
   `IxCK`'s owning-leaf checks (`ConstCoherent`, `nativeCapsAtFO`, `classifyFixKindsFast`,
   `nativeIsRecFO`, `sumRulesIdx`, `annotateFinal`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.ConditionalSound

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify

universe w

/-! ## Section 1: Planner Witness Extraction & Backward `NoLateAux` -/

/-- Every `.assumed cis` step in `steps` is witnessed by a `stepAssumedAt` call on some
`addr ∈ st.order`. -/
def StepsAssumedWitnessedGen (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (steps : List InterleavedStep) : Prop :=
  ∀ cis, InterleavedStep.assumed cis ∈ steps →
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie,
      stepAssumedAt rt hashWordsFn st emitted addr planTrie = some (emitted', cis)

/-- Every `.owned ds effPre` step in `steps` is witnessed by a `buildOwnedDeclsAt` call on
some `addr ∈ st.order`. -/
def StepsOwnedWitnessedGen (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (steps : List InterleavedStep) : Prop :=
  ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie preOk,
      buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie = some (emitted', ds, preOk)

private theorem listReverseInterleavedStepAux_mem :
    ∀ (xs acc : List InterleavedStep) (s : InterleavedStep),
      s ∈ listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc
  | [], acc, s => by
    simp only [listReverseInterleavedStepAux, List.not_mem_nil, false_or]
  | x :: xs, acc, s => by
    simp only [listReverseInterleavedStepAux]
    rw [listReverseInterleavedStepAux_mem xs (x :: acc) s, List.mem_cons, List.mem_cons]
    exact ⟨fun h => by
        rcases h with hxs | (rfl | hacc)
        · exact Or.inl (Or.inr hxs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc,
      fun h => by
        rcases h with (rfl | hxs) | hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hacc)⟩

/-- Every step emitted by `planInterleavedLoop` is witnessed by either `stepAssumedAt` or
`buildOwnedDeclsAt` on an address in `st.order`. -/
theorem planInterleavedLoop_steps_witnessed
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {evPreOk : Bool} :
    ∀ (addrs : List DigestWords) (emitted : AddrNatTrie)
      (acc : PlanAcc) (revSteps : List InterleavedStep)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
      (∀ a ∈ addrs, a ∈ st.order) →
      StepsAssumedWitnessedGen rt hashWordsFn st revSteps →
      StepsOwnedWitnessedGen rt hashWordsFn st revSteps →
      planInterleavedLoop rt hashWordsFn st evPreOk emitted acc revSteps addrs =
        some (planned, steps) →
      StepsAssumedWitnessedGen rt hashWordsFn st steps ∧
      StepsOwnedWitnessedGen rt hashWordsFn st steps
  | [], _, _, revSteps, _, steps, _, hrevA, hrevO, h => by
    unfold planInterleavedLoop at h
    cases h
    refine ⟨fun cis hmem => ?_, fun ds effPre hmem => ?_⟩
    · unfold listReverseInterleavedStep at hmem
      rw [listReverseInterleavedStepAux_mem] at hmem
      rcases hmem with h1 | h2
      · exact hrevA cis h1
      · exact nomatch h2
    · unfold listReverseInterleavedStep at hmem
      rw [listReverseInterleavedStepAux_mem] at hmem
      rcases hmem with h1 | h2
      · exact hrevO ds effPre h1
      · exact nomatch h2
  | addr :: rest, emitted, acc, revSteps, planned, steps, hsub, hrevA, hrevO, h => by
    unfold planInterleavedLoop at h
    dsimp only at h
    have hmem : addr ∈ st.order := hsub addr List.mem_cons_self
    have hsub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hsub a (List.mem_cons_of_mem addr ha)
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hstep : stepAssumedAt rt hashWordsFn st emitted addr acc.trie with
      | none => rw [hstep] at h; cases h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        cases cis with
        | nil =>
          dsimp only at h
          exact planInterleavedLoop_steps_witnessed rest emitted'
            (planPushCisIdemp acc []) revSteps planned steps hsub' hrevA hrevO h
        | cons c cs =>
          dsimp only at h
          have hrevA' : StepsAssumedWitnessedGen rt hashWordsFn st (.assumed (c :: cs) :: revSteps) := by
            intro cis' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
              exact ⟨addr, hmem, emitted, emitted', acc.trie, hstep⟩
            · exact hrevA cis' hold
          have hrevO' : StepsOwnedWitnessedGen rt hashWordsFn st (.assumed (c :: cs) :: revSteps) := by
            intro ds' eff' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
            · exact hrevO ds' eff' hold
          exact planInterleavedLoop_steps_witnessed rest emitted'
            (planPushCisIdemp acc (c :: cs)) (.assumed (c :: cs) :: revSteps)
            planned steps hsub' hrevA' hrevO' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : buildOwnedDeclsAt rt hashWordsFn st emitted addr acc.trie with
      | none => rw [hbuild] at h; cases h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; cases h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          cases ds with
          | nil =>
            dsimp only at h
            exact planInterleavedLoop_steps_witnessed rest emitted' acc'
              revSteps planned steps hsub' hrevA hrevO h
          | cons d ds' =>
            dsimp only at h
            let eff := effPreForDecls preOk evPreOk (d :: ds')
            have hrevA' : StepsAssumedWitnessedGen rt hashWordsFn st (.owned (d :: ds') eff :: revSteps) := by
              intro cis' hm'
              rcases List.mem_cons.mp hm' with heq | hold
              · cases heq
              · exact hrevA cis' hold
            have hrevO' : StepsOwnedWitnessedGen rt hashWordsFn st (.owned (d :: ds') eff :: revSteps) := by
              intro ds0 eff0 hm'
              rcases List.mem_cons.mp hm' with heq | hold
              · cases heq
                exact ⟨addr, hmem, emitted, emitted', acc.trie, preOk, hbuild⟩
              · exact hrevO ds0 eff0 hold
            exact planInterleavedLoop_steps_witnessed rest emitted' acc'
              (.owned (d :: ds') eff :: revSteps) planned steps hsub' hrevA' hrevO' h

private theorem indexedFind?_isNone_of_le_cs {final : FinalTrie .anon} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key .anon}
    (h : (indexedFind? final limit' k).isNone = true) :
    (indexedFind? final limit k).isNone = true := by
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, _⟩ := p
    rw [hf] at h
    dsimp only at h ⊢
    by_cases h1 : c ≤ limit
    · have h2 : c ≤ limit' := Nat.le_trans h1 hle
      simp only [h2, ↓reduceIte] at h; exact nomatch h
    · simp only [h1, ↓reduceIte]; rfl

private theorem advanceAssumedIdempLoop_noLateAux_cs {final : FinalTrie .anon}
    (hinv : FinalTrieInv final) (limit0 : Nat) :
    ∀ {cis : List (ConstantInfo .anon)} {limit limit' : Nat} {env env' : Env .anon},
      advanceAssumedIdempLoop final limit0 limit env cis = some (limit', env') →
      limit ≤ limit' ∧
      (∀ k c ci', final.find? k = some (c, ci') → limit < c → c ≤ limit' →
        addedNoBackAuxOneIdx final limit0 ci' = true)
  | [], limit, limit', env, env', h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.le_refl _, fun _ _ _ _ h1 h2 => by omega⟩
  | ci :: rest, limit, limit', _, _, h => by
    unfold advanceAssumedIdempLoop at h
    cases hf : indexedFind? final limit ci.name with
    | some _ =>
      rw [hf] at h
      exact advanceAssumedIdempLoop_noLateAux_cs hinv limit0 h
    | none =>
      rw [hf] at h
      by_cases hnb : addedNoBackAuxOneIdx final limit0 ci = true
      · simp only [hnb, ↓reduceIte] at h
        cases hsl : slotAdvance? final limit ci with
        | none => rw [hsl] at h; exact nomatch h
        | some lim1 =>
          rw [hsl] at h
          have h1 : lim1 = limit + 1 := slotAdvance?_eq_succ hsl
          subst h1
          obtain ⟨hle1, hno1⟩ := advanceAssumedIdempLoop_noLateAux_cs hinv limit0 h
          refine ⟨Nat.le_trans (Nat.le_succ limit) hle1, ?_⟩
          intro k c ci' hk hgt hle'
          by_cases hceq : c = limit + 1
          · subst hceq
            unfold slotAdvance? at hsl
            cases hfi : final.find? ci.name with
            | none => rw [hfi] at hsl; exact nomatch hsl
            | some p =>
              obtain ⟨c0, ci0⟩ := p
              rw [hfi] at hsl
              dsimp only at hsl
              by_cases hcond : (Nat.beq c0 (limit + 1) && constantInfoEqFO ci0 ci) = true
              · simp only [hcond, ↓reduceIte] at hsl
                simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq,
                  beq_iff_eq] at hcond
                have hkEq : k = ci.name :=
                  hinv.unique k ci.name (limit + 1) ci' ci0 hk (hcond.1 ▸ hfi)
                subst hkEq
                rw [hfi] at hk
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
                rw [hcond.2]
                exact hnb
              · simp only [hcond] at hsl; exact nomatch hsl
          · exact hno1 k c ci' hk (by omega) hle'
      · simp only [hnb] at h; exact nomatch h

private theorem advanceAssumedListFinal_noLateAux_cs {ctx ctx' : FinalEnv .anon}
    {limit limit' : Nat} {env env' : Env .anon} {cis : List (ConstantInfo .anon)}
    (hinv : FinalTrieInv ctx.trie)
    (h : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
    (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
  unfold advanceAssumedListFinal at h
  dsimp only at h
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at h; exact nomatch h
  | some res =>
    obtain ⟨lim1, _⟩ := res
    rw [hl] at h
    dsimp only at h
    by_cases hrcOk : addedRecCtorsOkIdx ctx.trie lim1 cis = true
    · simp only [hrcOk, ↓reduceIte] at h
      have ht := Option.some.inj h
      have hcEq : refreshFinalEnvCaps ctx lim1 = ctx' := congrArg Prod.fst ht
      have hlEq : lim1 = limit' := congrArg (fun p => p.2.1) ht
      subst hcEq; subst hlEq
      obtain ⟨hle, hno⟩ := advanceAssumedIdempLoop_noLateAux_cs hinv limit hl
      refine ⟨refreshFinalEnvCaps_trie ctx lim1, hle, fun hnext k c ci' hk hgt => ?_⟩
      by_cases hc : c ≤ lim1
      · exact addedNoBackAuxOneIdx_spec (hno k c ci' hk hgt hc)
      · have hn := hnext k c ci' hk (by omega)
        exact ⟨fun tbl heq => indexedFind?_isNone_of_le_cs hle (hn.1 tbl heq),
          fun cv mI rP rules T j h1 h2 =>
            indexedFind?_isNone_of_le_cs hle (hn.2 cv mI rP rules T j h1 h2)⟩
    · simp only [hrcOk] at h; exact nomatch h

/-- `FinalTrieInv`-only backward `NoLateAux` propagation across `execInterleavedFinalLoop`. -/
theorem execInterleavedFinalLoop_noLateAux {ev : Evidences .anon} :
    ∀ (steps : List InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
      (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit)
  | [], ctx, ctx', limit, limit', _, _, _, h => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    subst hcEq; subst hlEq
    exact ⟨rfl, Nat.le_refl _, id⟩
  | step :: rest, ctx, ctx', limit, limit', env, env', hinv, h => by
    unfold execInterleavedFinalLoop at h
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        obtain ⟨ht1, hle1, hnla1⟩ := advanceAssumedListFinal_noLateAux_cs hinv hadv
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨ht2, hle2, hnla2⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        refine ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
        rw [← ht1] at hn
        exact hnla1 (ht1 ▸ hnla2 hn)
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        obtain ⟨ht1, hle1, hnla1⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        obtain ⟨ht2, hle2, hnla2⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        refine ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
        rw [← ht1] at hn
        exact hnla1 (ht1 ▸ hnla2 hn)

/-! ## Section 2: Real Compositional Leaf Contracts (Retiring `AssumedStepsSound`) -/

/-- Coherence and syntactic-closure contract for one assumed-constant batch `cis` installed
into leaf environment `envLeaf` against glued environment `X` under primitive configuration
`prim`. Requires ZERO `EnvModelT` and ZERO `ThmValOk` on `envLeaf`. -/
structure AssumedBatchCoherent (envLeaf X : Env .anon) (prim : PrimEnable)
    (cis : List (ConstantInfo .anon)) : Prop where
  coh : CoherentAssumed envLeaf X cis
  resolves : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec envLeaf cis) c
  projHeads : ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
    ((installIdempSpec envLeaf cis).find? tbl.structName).isSome = true ∧
    ((installIdempSpec envLeaf cis).find? tbl.ctor).isSome = true ∧
    (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields →
      ((installIdempSpec envLeaf cis).find? (projChainKey tbl.structName i)).isSome = true)
  natOps : ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
    natOpStored (installIdempSpec envLeaf cis) c.name = true →
    natOpGuard (installIdempSpec envLeaf cis) c.name = true
  primValid : PrimEnableValidND prim envLeaf →
    PrimEnableValidND prim (installIdempSpec envLeaf cis)

/-- Per-declaration gluing condition for an owned declaration `d` checked from `envLeaf` to
`envLeaf'` against glued environment `X`:
- **Fresh branch (`LeafStep.owned`):** `d` is fresh in `X` (`NoLateModel`, `DeclFresh`,
  `IndBlockFresh`, projection-table freshness); both `envLeaf` and `X` prepend `added`.
- **Idempotent / re-checked branch (`LeafStep.ownedIdemp`, `A3-F7`):** `envLeaf' = ⟨added ++ envLeaf.consts⟩`
  with `CoherentAdded envLeaf X added` (covers promoted blocks, `PUnit` basis injections,
  checker no-ops, and shared dependencies checked by multiple leaves); `X` stays unchanged. -/
def OwnedDeclGlue (envLeaf envLeaf' X : Env .anon) (d : Declaration .anon) : Prop :=
  (NoLateModel envLeaf X ∧
    DeclFresh X d ∧
    (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP) ∧
    (∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)) ∨
  (∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ CoherentAdded envLeaf X added)

/-- Any checker no-op (`envLeaf' = envLeaf`) satisfies `OwnedDeclGlue` unconditionally. -/
theorem OwnedDeclGlue.of_noop {envLeaf X : Env .anon} {d : Declaration .anon} :
    OwnedDeclGlue envLeaf envLeaf X d :=
  Or.inr ⟨[], rfl, CoherentAdded.nil envLeaf X⟩

/-- Complete compositional leaf contract relative to starting glued environment `X₀` and
primitive configuration `prim` for an interleaved shard `(rt, hashWordsFn, st)`:
1. Every `.assumed cis` step witnessed by `stepAssumedAt` on `addr ∈ st.order` satisfies
   `AssumedBatchCoherent envLeaf X prim cis` against every glued extension `X` of `X₀`;
2. Every owned declaration `d` emitted by `buildOwnedDeclsAt` on `addr ∈ st.order` satisfies
   `OwnedDeclGlue envLeaf envLeaf' X d` (either fresh or coherently re-checked in `X`). -/
structure InterleavedLeafCoherent (V : Type w) [SetTheory V]
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (X₀ : Env .anon) (prim : PrimEnable) : Prop where
  assumedOk : ∀ (addr : DigestWords) (emitted emitted' : AddrNatTrie) (planTrie : FinalTrie .anon)
      (envLeaf X : Env .anon) (cis : List (ConstantInfo .anon)),
    addr ∈ st.order →
    stepAssumedAt rt hashWordsFn st emitted addr planTrie = some (emitted', cis) →
    EnvExt X₀ X →
    EnvModelT V .verified X →
    EnvExtThmBlind envLeaf X →
    AssumedBatchCoherent envLeaf X prim cis
  ownedOk : ∀ (addr : DigestWords) (emitted emitted' : AddrNatTrie) (planTrie : FinalTrie .anon)
      (ds : List (Declaration .anon)) (preOk : Bool) (d : Declaration .anon)
      (envLeaf envLeaf' X : Env .anon),
    addr ∈ st.order →
    buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie = some (emitted', ds, preOk) →
    d ∈ ds →
    EnvExt X₀ X →
    EnvModelT V .verified X →
    EnvExtThmBlind envLeaf X →
    OwnedDeclGlue envLeaf envLeaf' X d

/-- Compositional leaf contract for a self-contained declaration list `ds` (no assumed steps,
`prim = PrimEnable.none`) glued onto starting environment `X₀`. -/
def SelfContainedLeafCoherent (V : Type w) [SetTheory V]
    (ds : List (Declaration .anon)) (X₀ : Env .anon) : Prop :=
  ∀ d ∈ ds, ∀ (envLeaf envLeaf' X : Env .anon),
    EnvExt X₀ X →
    EnvModelT V .verified X →
    EnvExtThmBlind envLeaf X →
    OwnedDeclGlue envLeaf envLeaf' X d

/-! ## Section 3: Per-Leaf Conditional Soundness for `execInterleavedFinalLoop` & `runInterleaved` -/

/-- Declaration-by-declaration schedule construction for `checkDeclsTrieFinalLoop`, using only
syntactic invariants on the leaf (`StoreInv`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) and extending the glued environment `X` to `X'` via `LeafStep.owned` /
`LeafStep.ownedIdemp` steps. -/
theorem checkDeclsTrieFinalLoop_leafSchedule {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} {X₀ : Env .anon} :
    ∀ (ds : List (Declaration .anon))
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X : Env .anon},
      FinalTrieInv ctx.trie →
      ctx.trie.WF →
      EnvAgree ctx.trie limit envLeaf →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx envLeaf →
      StoreInv envLeaf →
      RecCtorsResolved envLeaf →
      NatOpGuardInv envLeaf →
      PrimEnableValidND ctx.prim envLeaf →
      EnvExt X₀ X →
      EnvModelT V .verified X →
      EnvExtThmBlind envLeaf X →
      (∀ d ∈ ds, ∀ eL eL' Y, EnvExt X₀ Y → EnvModelT V .verified Y → EnvExtThmBlind eL Y →
        OwnedDeclGlue eL eL' Y d) →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf') →
      ∃ X',
        ctx'.trie = ctx.trie ∧
        ctx'.prim = ctx.prim ∧
        limit ≤ limit' ∧
        EnvAgree ctx.trie limit' envLeaf' ∧
        FinalCapsMatch ctx' envLeaf' ∧
        StoreInv envLeaf' ∧
        RecCtorsResolved envLeaf' ∧
        NatOpGuardInv envLeaf' ∧
        PrimEnableValidND ctx'.prim envLeaf' ∧
        EnvExt X X' ∧
        EnvModelT V .verified X' ∧
        EnvExtThmBlind envLeaf' X' ∧
        LeafScheduleFrom envLeaf X envLeaf' X'
  | [], ctx, ctx', limit, limit', envLeaf, envLeaf', X,
    _, _, hag, _, hcaps, hS, hrc, hnop, hprim, _, hM, hx, _, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨X, rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hprim,
      EnvExt.refl X, hM, hx, .refl⟩
  | d :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', X,
    hinv, hwfT, hag, hnlaEnd, hcaps, hS, hrc, hnop, hprim, hX0, hM, hx, hglue, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
        checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hd
      have hS1 : StoreInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hS
        · exact declRunJ_preserves_storeInv_rulesJND hS hrun
      have hnop1 : NatOpGuardInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hnop
        · exact declRunJ_preserves_natOpGuardInv hnop hrun
      have hprim1 : PrimEnableValidND ctx1.prim env1 := by
        rw [hp1]
        rcases hstep1 with rfl | hrun
        · exact hprim
        · exact hprim.weaken_thmBlind (EnvExtThmBlind.of_envExt (declRunJ_envExt_routes hrun)) hpres1
      have hStepGlue : ∃ X1, EnvExt X X1 ∧ EnvModelT V .verified X1 ∧ EnvExtThmBlind env1 X1 ∧
          LeafStep envLeaf X env1 X1 := by
        rcases hglue d List.mem_cons_self envLeaf env1 X hX0 hM hx with
          ⟨hnlm, hfresh, hfreshInd, hfreshPt⟩ | ⟨added, hadded, hcoh⟩
        · have hcompat : TwinEnvCompat envLeaf X :=
            twinEnvCompat_of_leaf_invariants hS.wf hrc hnlm
          obtain ⟨X1, hXX1, hx1, hM1, hrel1⟩ :=
            partition_owned_step_envModelT hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hd
              hx hcompat hfresh hfreshInd hfreshPt hM
          exact ⟨X1, hXX1, hM1, hx1,
            .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hd
              hnlm hfresh hfreshInd hfreshPt hrel1⟩
        · obtain ⟨_, _, _, _, _, _, _, hx1, hM1⟩ :=
            partition_owned_idemp_step_envModelT hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hd
              hx hadded hcoh hM
          exact ⟨X, EnvExt.refl X, hM1, hx1,
            .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hd hadded hcoh⟩
      obtain ⟨X1, hXX1, hM1, hx1, hlstep1⟩ := hStepGlue
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      have hglueRest : ∀ d' ∈ rest, ∀ eL eL' Y, EnvExt X₀ Y → EnvModelT V .verified Y →
          EnvExtThmBlind eL Y → OwnedDeclGlue eL eL' Y d' :=
        fun d' hd' => hglue d' (List.mem_cons_of_mem d hd')
      obtain ⟨X2, ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprim2, hX12, hM2, hx2, hsched2⟩ :=
        checkDeclsTrieFinalLoop_leafSchedule rest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1
          hnop1 hprim1 (hX0.trans hXX1) hM1 hx1 hglueRest h
      exact ⟨X2, ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
        hS2, hrc2, hnop2, hprim2, hXX1.trans hX12, hM2, hx2,
        LeafScheduleFrom.trans (.step .refl hlstep1) hsched2⟩

/-- **Core interleaved executor conditional soundness (`execInterleavedFinalLoop`)** for
arbitrary primitive configuration `prim := ctx.prim` (works identically for validator 4/11
`primEnableForPlan` and validator 3/10 `PrimEnable.none`). Completely eliminates
`AssumedStepsSound`. -/
theorem execInterleavedFinalLoop_leafSchedule {V : Type w} [SetTheory V]
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {ev : Evidences .anon} {X₀ : Env .anon} {prim : PrimEnable}
    (hLeaf : InterleavedLeafCoherent V rt hashWordsFn st X₀ prim) :
    ∀ (steps : List InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X : Env .anon},
      ctx.prim = prim →
      StepsAssumedWitnessedGen rt hashWordsFn st steps →
      StepsOwnedWitnessedGen rt hashWordsFn st steps →
      FinalTrieInv ctx.trie →
      ctx.trie.WF →
      EnvAgree ctx.trie limit envLeaf →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx envLeaf →
      StoreInv envLeaf →
      RecCtorsResolved envLeaf →
      NatOpGuardInv envLeaf →
      PrimEnableValidND ctx.prim envLeaf →
      EnvExt X₀ X →
      EnvModelT V .verified X →
      EnvExtThmBlind envLeaf X →
      execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', envLeaf') →
      ∃ X',
        ctx'.trie = ctx.trie ∧
        ctx'.prim = ctx.prim ∧
        limit ≤ limit' ∧
        EnvAgree ctx.trie limit' envLeaf' ∧
        FinalCapsMatch ctx' envLeaf' ∧
        RecCtorsResolved envLeaf' ∧
        FinalEnvAgree envLeaf' ctx' ∧
        EnvExt X X' ∧
        EnvModelT V .verified X' ∧
        EnvExtThmBlind envLeaf' X' ∧
        LeafScheduleFrom envLeaf X envLeaf' X'
  | [], ctx, ctx', limit, limit', envLeaf, envLeaf', X,
    _, _, _, hinv, _, hag, hnlaEnd, hcaps, _, hrc, _, _, _, hM, hx, h => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨X, rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, EnvExt.refl X, hM, hx, .refl⟩
  | step :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', X,
    hprimEq, hwitA, hwitO, hinv, hwfT, hag, hnlaEnd, hcaps, hS, hrc, hnop, hprim, hX0, hM, hx, h => by
    unfold execInterleavedFinalLoop at h
    have hwitARest : StepsAssumedWitnessedGen rt hashWordsFn st rest :=
      fun cis hm => hwitA cis (List.mem_cons_of_mem step hm)
    have hwitORest : StepsOwnedWitnessedGen rt hashWordsFn st rest :=
      fun ds eff hm => hwitO ds eff (List.mem_cons_of_mem step hm)
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
          advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
        have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
        obtain ⟨addr, haddrMem, emitted, emitted', planTrie, hstep⟩ :=
          hwitA cis List.mem_cons_self
        have hbatch := hLeaf.assumedOk addr emitted emitted' planTrie envLeaf X cis
          haddrMem hstep hX0 hM hx
        have hx1 : EnvExtThmBlind env1 X :=
          henv1 ▸ installIdempSpec_preserves_envExtThmBlind hx hbatch.coh
        have hS1 : StoreInv env1 :=
          henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM) hx hbatch.coh
            (henv1 ▸ hrc1) hbatch.resolves hbatch.projHeads
        have hnop1 : NatOpGuardInv env1 :=
          henv1 ▸ natOpGuardInv_installIdempSpec hnop hbatch.natOps
        have hprim1 : PrimEnableValidND ctx1.prim env1 :=
          hp1.symm ▸ henv1 ▸ (hprimEq.symm ▸ hbatch.primValid (hprimEq ▸ hprim))
        have hlstep1 : LeafStep envLeaf X env1 X :=
          .assumed hinv hag hcaps hrc hadv hbatch.coh
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        obtain ⟨X2, ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hX12, hM2, hx2, hsched2⟩ :=
          execInterleavedFinalLoop_leafSchedule hLeaf rest (hp1.trans hprimEq) hwitARest hwitORest
            hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hX0 hM hx1 h
        exact ⟨X2, ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hX12, hM2, hx2,
          LeafScheduleFrom.trans (.step .refl hlstep1) hsched2⟩
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
        obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
        obtain ⟨addr, haddrMem, emitted, emitted', planTrie, preOk, hbuild⟩ :=
          hwitO ds effPre List.mem_cons_self
        have hglueDs : ∀ d ∈ ds, ∀ eL eL' Y, EnvExt X₀ Y → EnvModelT V .verified Y →
            EnvExtThmBlind eL Y → OwnedDeclGlue eL eL' Y d :=
          fun d hd eL eL' Y hY hMY hxY =>
            hLeaf.ownedOk addr emitted emitted' planTrie ds preOk d eL eL' Y
              haddrMem hbuild hd hY hMY hxY
        obtain ⟨X1, _, hp1, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprim1, hXX1, hM1, hx1, hsched1⟩ :=
          checkDeclsTrieFinalLoop_leafSchedule ds hinv hwfT hag hnlaLim1 hcaps hS hrc hnop hprim
            hX0 hM hx hglueDs hchk
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        obtain ⟨X2, ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hX12, hM2, hx2, hsched2⟩ :=
          execInterleavedFinalLoop_leafSchedule hLeaf rest (hp1.trans hprimEq) hwitARest hwitORest
            hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 (hX0.trans hXX1) hM1 hx1 h
        exact ⟨X2, ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
          hcaps2, hrc2, hfa2, hXX1.trans hX12, hM2, hx2, hsched1.trans hsched2⟩

/-- `Env.empty` embeds into every environment `X`. -/
theorem envExt_empty (X : Env .anon) : EnvExt Env.empty X where
  find := fun hf => nomatch hf
  tables := fun hT => nomatch hT

/-- Exact lookup equality between `finalFind? (mkFinalTrie planned)` and `env'.find?` once the
slot counter reaches `planned.length`. -/
theorem finalFind?_eq_env_find?_of_bound {planned : List (ConstantInfo .anon)}
    {limit' : Nat} {env' : Env .anon}
    (hag : EnvAgree (mkFinalTrie planned) limit' env')
    (hlim : limit' = planned.length) (k : Key .anon) :
    finalFind? (mkFinalTrie planned) k = env'.find? k := by
  have h1 : indexedFind? (mkFinalTrie planned) limit' k = env'.find? k := hag k
  rw [← h1]
  unfold finalFind? indexedFind?
  cases hf : (mkFinalTrie planned).find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, _⟩ := p
    dsimp only
    have hle : c ≤ limit' := hlim ▸ mkFinalTrie_bound planned hf
    simp only [hle, ↓reduceIte]

/-- **Per-leaf conditional soundness directly for `ClaimVerify.runInterleavedWith`** (`S1`, `A3-F4`, `S5`):
Given a glued environment `X` satisfying `EnvModelT V .verified X` and per-leaf coherence
`InterleavedLeafCoherent` (with native prims gated by `allowNativePrims`), an accepted
`runInterleavedWith allowNativePrims rt hashWordsFn st = some res` produces a concrete
`LeafScheduleFrom` extending `X` to `X'` with `EnvExt X X'`, `EnvModelT V .verified X'`,
`EnvExtThmBlind res.2 X'`, and exact final-trie lookup agreement
`∀ k, finalFind? res.1.trie k = res.2.find? k`. -/
theorem runInterleavedWith_conditional_sound (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent V rt hashWordsFn st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (h : runInterleavedWith allowNativePrims rt hashWordsFn st = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' := by
  unfold runInterleavedWith at h
  dsimp only at h
  cases hplan : planInterleavedLoop rt hashWordsFn st
      (resolveEvEntries rt hashWordsFn st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h; dsimp only at h
    let p := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have h' : (match execInterleavedFinalLoop (resolveEvEntries rt hashWordsFn st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact h
    have hLeafP : InterleavedLeafCoherent V rt hashWordsFn st X p := by
      cases allowNativePrims <;> exact hLeaf planned steps hplan
    cases hexec : execInterleavedFinalLoop (resolveEvEntries rt hashWordsFn st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hexec] at h'; exact nomatch h'
    | some fin =>
      obtain ⟨ctx', limit', env'⟩ := fin
      rw [hexec] at h'; dsimp only at h'
      cases hlim : Nat.beq limit' planned.length with
      | false => rw [hlim] at h'; exact nomatch h'
      | true =>
        rw [hlim] at h'
        cases h'
        have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
        obtain ⟨hwitA, hwitO⟩ := planInterleavedLoop_steps_witnessed st.order .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] planned steps
          (fun _ ha => ha) (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm) hplan
        have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
          mkFinalTrie_inv planned
        have hwfT : (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie.WF :=
          mkFinalTrie_wf planned
        have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
          mkFinalTrie_agree planned
        have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
          FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
        have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        have hprim0 : (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).prim = p := rfl
        have hExt0 : EnvExtThmBlind Env.empty X := EnvExtThmBlind.of_envExt (envExt_empty X)
        obtain ⟨X', ht', _, _, hag', _, _, hfa', hXX', hM', hx', hsched⟩ :=
          execInterleavedFinalLoop_leafSchedule hLeafP steps hprim0
            hwitA hwitO hinv hwfT hag0 hnlaEnd hcaps0 StoreInv.empty RecCtorsResolved.empty
            NatOpGuardInv.empty (PrimEnableValidND.empty p) (EnvExt.refl X) hM hExt0 hexec
        refine ⟨X', hXX', hM', hx', ht'.symm ▸ hinv, hfa', ?_, hsched⟩
        intro k
        rw [ht']
        exact finalFind?_eq_env_find?_of_bound hag' hlimEq k

/-- **Per-leaf conditional soundness directly for `ClaimVerify.runInterleaved`** (`S1`, `A3-F4`, `S5`):
`allowNativePrims = true` specialization of `runInterleavedWith_conditional_sound`. -/
theorem runInterleaved_conditional_sound (V : Type w) [SetTheory V]
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent V rt hashWordsFn st X (primEnableForPlan (mkFinalTrie planned) steps))
    (h : runInterleaved rt hashWordsFn st = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' :=
  runInterleavedWith_conditional_sound V (allowNativePrims := true) hM hLeaf h

private theorem addedRecCtorsOkIdx_empty_false (final : FinalTrie .anon) :
    (!addedRecCtorsOkIdx final (Env.empty (md := .anon)).consts.length
      (Env.empty (md := .anon)).consts) = false := rfl

/-- **Self-contained leaf gluing (`runCertifiedKernelTrie`)**: extends any glued environment
`X` with `EnvModelT V .verified X` across a self-contained leaf (`claimStoreFrontier = none`,
e.g. a self-contained `Check` / `CheckEnv` shard) via `LeafScheduleFrom`. -/
theorem runCertifiedKernelTrie_leafSchedule (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hCoh : SelfContainedLeafCoherent V ds X)
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' := by
  unfold runCertifiedKernelTrie at h
  cases hplan : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; exact nomatch h
  | some planned =>
    rw [hplan] at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok res0 =>
      rw [hchk] at h
      obtain rfl := Option.some.inj h
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      rw [addedRecCtorsOkIdx_empty_false] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
      have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
      rw [hmkEq, hlen0, Nat.zero_add] at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => simp only [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        simp only [hl] at hchk
        by_cases hlim : Nat.beq limit' planned.length = true
        · simp only [hlim, ↓reduceIte] at hchk
          obtain rfl := SilentM.ok.inj hchk
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          have hinv : FinalTrieInv (mkFinalEnv (mkFinalTrie planned) 0).trie :=
            mkFinalTrie_inv planned
          have hwfT : (mkFinalEnv (mkFinalTrie planned) 0).trie.WF :=
            mkFinalTrie_wf planned
          have hag0 : EnvAgree (mkFinalEnv (mkFinalTrie planned) 0).trie 0 Env.empty :=
            mkFinalTrie_agree planned
          have hcaps0 : FinalCapsMatch (mkFinalEnv (mkFinalTrie planned) 0) Env.empty :=
            FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalEnv (mkFinalTrie planned) 0).trie limit' :=
            NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
          have hExt0 : EnvExtThmBlind Env.empty X := EnvExtThmBlind.of_envExt (envExt_empty X)
          obtain ⟨X', ht', _, _, hag', hcaps', _, _, _, _, hXX', hM', hx', hsched⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule ds hinv hwfT hag0 hnlaEnd hcaps0 StoreInv.empty
              RecCtorsResolved.empty NatOpGuardInv.empty (PrimEnableValidND.none Env.empty)
              (EnvExt.refl X) hM hExt0 hCoh hl
          have hfa' : FinalEnvAgree env' ctx' :=
            FinalEnvAgree.of_caps (ht'.symm ▸ hinv) (ht'.symm ▸ hag') (ht'.symm ▸ hnlaEnd) hcaps'
          refine ⟨X', hXX', hM', hx', ht'.symm ▸ hinv, hfa', ?_, hsched⟩
          intro k
          rw [ht']
          exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        · simp only [hlim] at hchk
          exact nomatch hchk

/-! ## Section 4: Concrete Seed Storage in the Glued Environment `X'` -/

/-- Every constructor projection of `ind` at `(blockAddr, idx)` is stored in `env` under its
strict role-table key `keyOfAddr rt`. -/
def SeedCtorKeysStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (env : Env .anon) (blockAddr : DigestWords) (idx : Nat) (ctors : List WCtor) : Prop :=
  ∀ ct ∈ ctors, (env.find? (keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr idx ct.cidx))).isSome = true

/-- Every member projection (and every constructor of every `.indc` member) of a `.muts` block
is stored in `env` under its strict role-table key `keyOfAddr rt`. -/
def SeedMutsKeysStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (env : Env .anon) (blockAddr : DigestWords) : Nat → List WMutConst → Prop
  | _, [] => True
  | idx, m :: rest =>
    (env.find? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr idx m))).isSome = true ∧
    (match m with
     | .indc ind => SeedCtorKeysStored rt hashWordsFn env blockAddr idx ind.ctors
     | .defn _ | .recr _ => True) ∧
    SeedMutsKeysStored rt hashWordsFn env blockAddr (Nat.succ idx) rest

/-- **Concrete, non-vacuous seed coverage predicate (`SeedStoredInEnv`)**:
the seed `addr` is loaded in `st.consts` and its strict role-table key(s) — including every
member and constructor key of a non-empty `.muts` block — are present in `env`.
Strictly false on `Env.empty` (`SeedStoredInEnv.not_empty`). -/
def SeedStoredInEnv (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (env : Env .anon) (addr : DigestWords) : Prop :=
  ∃ lc, constTrieLookup st.consts addr = some lc ∧
    match lc.c.info with
    | .muts ms => ms ≠ [] ∧ SeedMutsKeysStored rt hashWordsFn env addr 0 ms
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
      (env.find? (keyOfAddr rt addr)).isSome = true

/-- `SeedStoredInEnv` is strictly false on `Env.empty` (closing `A3-F2` vacuity). -/
theorem SeedStoredInEnv.not_empty (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) :
    ¬ SeedStoredInEnv rt hashWordsFn st Env.empty addr := by
  rintro ⟨lc, _, h⟩
  cases hinfo : lc.c.info with
  | muts ms =>
    rw [hinfo] at h
    cases ms with
    | nil => exact h.1 rfl
    | cons m rest =>
      have h0 := h.2.1
      simp [Env.find?, Env.empty] at h0
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at h
    simp [Env.find?, Env.empty] at h

private theorem find?_isSome_of_envExtThmBlind {env X : Env .anon} (hx : EnvExtThmBlind env X)
    {k : Key .anon} (h : (env.find? k).isSome = true) : (X.find? k).isSome = true := by
  have h1 : (env.eraseThmVals.find? k).isSome = true := by
    rw [Env.find?_eraseThmVals_isSome]; exact h
  cases hf : env.eraseThmVals.find? k with
  | none => rw [hf] at h1; exact nomatch h1
  | some c =>
    have hfX := hx.toEnvExt_eraseThmVals.find hf
    rw [← Env.find?_eraseThmVals_isSome, hfX]; rfl

theorem SeedCtorKeysStored.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtThmBlind env X) {blockAddr : DigestWords} {idx : Nat}
    {ctors : List WCtor} (h : SeedCtorKeysStored rt hashWordsFn env blockAddr idx ctors) :
    SeedCtorKeysStored rt hashWordsFn X blockAddr idx ctors :=
  fun ct hct => find?_isSome_of_envExtThmBlind hx (h ct hct)

theorem SeedMutsKeysStored.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtThmBlind env X) {blockAddr : DigestWords} :
    ∀ {idx : Nat} {ms : List WMutConst},
      SeedMutsKeysStored rt hashWordsFn env blockAddr idx ms →
      SeedMutsKeysStored rt hashWordsFn X blockAddr idx ms
  | _, [], _ => trivial
  | idx, m :: rest, ⟨h1, h2, h3⟩ => by
    refine ⟨find?_isSome_of_envExtThmBlind hx h1, ?_, weaken_thmBlind hx h3⟩
    cases m with
    | indc ind => exact h2.weaken_thmBlind hx
    | defn _ | recr _ => trivial

theorem SeedStoredInEnv.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {env X : Env .anon} (hx : EnvExtThmBlind env X) {addr : DigestWords}
    (h : SeedStoredInEnv rt hashWordsFn st env addr) :
    SeedStoredInEnv rt hashWordsFn st X addr := by
  obtain ⟨lc, hlk, hinfo⟩ := h
  refine ⟨lc, hlk, ?_⟩
  cases hci : lc.c.info with
  | muts ms =>
    rw [hci] at hinfo
    exact ⟨hinfo.1, hinfo.2.weaken_thmBlind hx⟩
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hci] at hinfo
    exact find?_isSome_of_envExtThmBlind hx hinfo

theorem SeedStoredInEnv.weaken {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X X' : Env .anon} (hExt : EnvExt X X') {addr : DigestWords}
    (h : SeedStoredInEnv rt hashWordsFn st X addr) :
    SeedStoredInEnv rt hashWordsFn st X' addr :=
  h.weaken_thmBlind (EnvExtThmBlind.of_envExt hExt)

private theorem seedCtorsStored_spec {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {trie : FinalTrie .anon} {env : Env .anon} (hEq : ∀ k, finalFind? trie k = env.find? k)
    {blockAddr : DigestWords} {idx : Nat} :
    ∀ {ctors : List WCtor},
      seedCtorsStored rt hashWordsFn trie blockAddr idx ctors = true →
      SeedCtorKeysStored rt hashWordsFn env blockAddr idx ctors
  | [], _, _, hmem => nomatch hmem
  | ct :: rest, h, c, hmem => by
    unfold seedCtorsStored at h
    cases hf : (finalFind? trie (keyOfAddr rt (mutCtorProjAddr hashWordsFn blockAddr idx ct.cidx))).isSome with
    | false => rw [hf] at h; exact nomatch h
    | true =>
      rw [hf] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [← hEq]; exact hf
      · exact seedCtorsStored_spec hEq h c hrest

private theorem seedMutsStored_spec {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {trie : FinalTrie .anon} {env : Env .anon} (hEq : ∀ k, finalFind? trie k = env.find? k)
    {blockAddr : DigestWords} :
    ∀ {idx : Nat} {ms : List WMutConst},
      seedMutsStored rt hashWordsFn trie blockAddr idx ms = true →
      SeedMutsKeysStored rt hashWordsFn env blockAddr idx ms
  | _, [], _ => trivial
  | idx, m :: rest, h => by
    unfold seedMutsStored at h
    dsimp only at h
    cases hf : (finalFind? trie (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr idx m))).isSome with
    | false => rw [hf] at h; exact nomatch h
    | true =>
      rw [hf] at h
      dsimp only at h
      cases m with
      | indc ind =>
        dsimp only at h
        cases hc : seedCtorsStored rt hashWordsFn trie blockAddr idx ind.ctors with
        | false => rw [hc] at h; exact nomatch h
        | true =>
          rw [hc] at h
          exact ⟨by rw [← hEq]; exact hf, seedCtorsStored_spec hEq hc, seedMutsStored_spec hEq h⟩
      | defn _ =>
        dsimp only at h
        exact ⟨by rw [← hEq]; exact hf, trivial, seedMutsStored_spec hEq h⟩
      | recr _ =>
        dsimp only at h
        exact ⟨by rw [← hEq]; exact hf, trivial, seedMutsStored_spec hEq h⟩

/-- Every seed accepted by `seedsStored rt hashWordsFn st trie seeds = true` is stored in the
glued environment `X'` under `SeedStoredInEnv`. -/
theorem seedsStored_to_glued {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {trie : FinalTrie .anon} {envLeaf X' : Env .anon}
    (hEq : ∀ k, finalFind? trie k = envLeaf.find? k)
    (hx : EnvExtThmBlind envLeaf X') :
    ∀ {seeds : List DigestWords},
      seedsStored rt hashWordsFn st trie seeds = true →
      ∀ s ∈ seeds, SeedStoredInEnv rt hashWordsFn st X' s
  | [], _, _, hmem => nomatch hmem
  | a :: rest, h, s, hmem => by
    unfold seedsStored at h
    cases ha : seedStored rt hashWordsFn st trie a with
    | false => rw [ha] at h; exact nomatch h
    | true =>
      rw [ha] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · apply SeedStoredInEnv.weaken_thmBlind hx
        unfold seedStored at ha
        cases hlk : constTrieLookup st.consts s with
        | none => rw [hlk] at ha; exact nomatch ha
        | some lc =>
          rw [hlk] at ha; dsimp only at ha
          refine ⟨lc, hlk, ?_⟩
          cases hci : lc.c.info with
          | muts ms =>
            rw [hci] at ha; dsimp only at ha
            cases ms with
            | nil => exact nomatch ha
            | cons m rs =>
              exact ⟨List.cons_ne_nil m rs, seedMutsStored_spec hEq ha⟩
          | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
            rw [hci] at ha; dsimp only at ha
            rw [← hEq]
            exact ha
      · exact seedsStored_to_glued hEq hx h s hrest

/-- **Headline per-leaf conditional soundness with seed coverage (`runInterleavedWith` + `seedsStored`)**:
given a glued `X` with `EnvModelT V .verified X`, an accepted
`runInterleavedWith allowNativePrims rt blake3PureWords st = some res` passing
`seedsStored rt blake3PureWords st res.1.trie seeds = true` produces a `LeafScheduleFrom`
extending `X` to `X'` with `EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`,
AND every seed `s ∈ seeds` stored in `X'`! -/
theorem runInterleavedWith_conditional_sound_with_seeds (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent V rt blake3PureWords st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (hRun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
    (hSeeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      (∀ s ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' s) ∧
      LeafScheduleFrom Env.empty X res.2 X' := by
  obtain ⟨X', hXX', hM', hx', _, _, hFindEq, hsched⟩ :=
    runInterleavedWith_conditional_sound V hM hLeaf hRun
  exact ⟨X', hXX', hM', hx', seedsStored_to_glued hFindEq hx' hSeeds, hsched⟩

/-- **Headline per-leaf conditional soundness with seed coverage (`runInterleaved` + `seedsStored`)**:
`allowNativePrims = true` specialization of `runInterleavedWith_conditional_sound_with_seeds`. -/
theorem runInterleaved_conditional_sound_with_seeds (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent V rt blake3PureWords st X (primEnableForPlan (mkFinalTrie planned) steps))
    (hRun : runInterleaved rt blake3PureWords st = some res)
    (hSeeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      (∀ s ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' s) ∧
      LeafScheduleFrom Env.empty X res.2 X' :=
  runInterleavedWith_conditional_sound_with_seeds V (allowNativePrims := true) hM hLeaf hRun hSeeds

/-! ## Section 5: Builder-Level Five-Kind Coherence (`S4`, `A3-F6`)

Directly connects `ClaimVerify`'s actual assumed builders (`buildAssumedSingletonCis`,
`buildAssumedOneMutsDefnCis`, `buildAssumedMutsIndCis`, `buildAssumedStandaloneRecCis`,
`buildAssumedRecRules`, `ctorFieldMentionsConst`, `finalizeAssumedExpr`) to what the
owning leaf checks and installs in `IxCK`. -/

/-! ### Kind 1: Assumed Theorems, Opaques, Axioms & Quotients (`buildAssumedSingletonCis`, `buildAssumedOneMutsDefnCis`) -/

/-- **Kind 1 (`buildAssumedSingletonCis` on a theorem)**:
whenever `buildAssumedSingletonCis` succeeds on a `.defn d` with `d.kind = .thm`, it produces
either `[]` (already present) or `[.thmInfo cv (.sort .zero)]`, which is `ConstCoherent` with
ANY owning leaf's checked `.thmInfo cv jv` (for any real annotated proof term `jv`) and
satisfies `CoherentAssumed env X cis`. -/
theorem buildAssumedSingletonCis_thm_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {d : WDef} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hinfo : lc.c.info = .defn d) (hkind : d.kind = .thm)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie = some cis)
    (hOwn : ∀ tyA, cis = [.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ (.sort .zero)] →
      ∃ jv, X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedSingletonCis at hb
  dsimp only at hb
  rw [hinfo] at hb
  dsimp only at hb
  cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
  | some _ =>
    rw [hlk] at hb; cases hb
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | none =>
    rw [hlk] at hb; dsimp only at hb
    rw [hkind] at hb; dsimp only at hb
    cases hfin : finalizeAssumedExpr trie _ with
    | none => rw [hfin] at hb; exact nomatch hb
    | some tyA =>
      rw [hfin] at hb; dsimp only at hb
      cases hb
      obtain ⟨jv, hX⟩ := hOwn tyA rfl
      refine ⟨?_, ?_, ?_⟩
      · intro ci hci
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv,
          hX, k1_thm_placeholder_coherent _ (.sort .zero) jv⟩
      · intro ci hci _ _ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      · intro ci hci T _ _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact hNotPt T

/-- **Kind 1 (`buildAssumedSingletonCis` on an opaque definition)**:
produces either `[]` or `[.axiomInfo cv]`, matching `checkOpaqueValFinal` verbatim. -/
theorem buildAssumedSingletonCis_opaq_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {d : WDef} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hinfo : lc.c.info = .defn d) (hkind : d.kind = .opaq)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie = some cis)
    (hOwn : ∀ tyA, cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩] →
      X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedSingletonCis at hb
  dsimp only at hb
  rw [hinfo] at hb; dsimp only at hb
  cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
  | some _ =>
    rw [hlk] at hb; cases hb
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | none =>
    rw [hlk] at hb; dsimp only at hb
    rw [hkind] at hb; dsimp only at hb
    cases hfin : finalizeAssumedExpr trie _ with
    | none => rw [hfin] at hb; exact nomatch hb
    | some tyA =>
      rw [hfin] at hb; dsimp only at hb
      cases hb
      have hX := hOwn tyA rfl
      refine ⟨?_, ?_, ?_⟩
      · intro ci hci
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨_, hX, ConstCoherent.refl _⟩
      · intro ci hci _ _ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      · intro ci hci T _ _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact hNotPt T

/-- **Kind 1 (`buildAssumedSingletonCis` on a quotient record)**:
emits the canonical `BasisKind.quotK.declsA` verbatim, identical to `.quotDecl .type`. -/
theorem buildAssumedSingletonCis_quot_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {q : WQuot} {trie : FinalTrie .anon}
    (hinfo : lc.c.info = .quot q) :
    buildAssumedSingletonCis rt hashWordsFn st addr lc trie = some BasisKind.quotK.declsA := by
  unfold buildAssumedSingletonCis
  dsimp only
  rw [hinfo]

/-- **Kind 1 (`buildAssumedOneMutsDefnCis` on a mutual theorem projection)**:
produces either `[]` or `[.thmInfo cv (.sort .zero)]`, coherent with ANY owning leaf's checked
`.thmInfo cv jv` in `X`. -/
theorem buildAssumedOneMutsDefnCis_thm_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr blockAddr : DigestWords} {lc blkLC : LoadedConst} {idx : Nat}
    {ms : List WMutConst} {d : WDef} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hblk : constTrieLookup st.consts blockAddr = some blkLC)
    (hmuts : blkLC.c.info = .muts ms) (hnth : nthMutConst? idx ms = some (.defn d))
    (hkind : d.kind = .thm)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blockAddr trie = some cis)
    (hOwn : ∀ tyA, cis = [.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ (.sort .zero)] →
      ∃ jv, X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedOneMutsDefnCis at hb
  dsimp only at hb
  cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
  | some _ =>
    rw [hlk] at hb; cases hb
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | none =>
    rw [hlk, hblk] at hb; dsimp only at hb
    cases huns : wConstIsUnsafe blkLC.c with
    | true => rw [huns] at hb; exact nomatch hb
    | false =>
      rw [huns] at hb; dsimp only at hb
      rw [hmuts] at hb; dsimp only at hb
      rw [hnth] at hb; dsimp only at hb
      cases hrec : buildRecurKeysForIdxs rt hashWordsFn st.modelKeys blockAddr idx ms _ _ with
      | none => rw [hrec] at hb; exact nomatch hb
      | some rk =>
        rw [hrec] at hb; dsimp only at hb
        cases hfin : finalizeAssumedExpr trie _ with
        | none => rw [hfin] at hb; exact nomatch hb
        | some tyA =>
          rw [hfin] at hb; dsimp only at hb
          rw [hkind] at hb; dsimp only at hb
          cases hb
          obtain ⟨jv, hX⟩ := hOwn tyA rfl
          refine ⟨?_, ?_, ?_⟩
          · intro ci hci
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci
            exact ⟨.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv,
              hX, k1_thm_placeholder_coherent _ (.sort .zero) jv⟩
          · intro ci hci _ _ hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact nomatch hEq
          · intro ci hci T _ _ _
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci
            exact hNotPt T

/-! ### Kind 2 & Kind 3: Inductive Blocks (`buildAssumedMutsIndCis`), Single-Ctor `isRec` & `IndCaps` -/

/-- **Kind 2 (Pinned basis blocks in `buildAssumedMutsIndCis`)**:
when the first inductive key hits one of the 5 pinned basis kinds (`Nat`, `Eq`, `PUnit`,
`Empty`, `False`), `buildAssumedMutsIndCis` emits `bKind.declsA` verbatim, identical to
`checkDeclTrieFinal`'s `basisPinHitFO` -> `checkBasisDeclFinal` path. -/
theorem buildAssumedMutsIndCis_basis_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {trie : FinalTrie .anon} {firstPos : Nat} {firstInd : WInd} {bKind : BasisKind}
    (hfirst : findFirstIndc 0 ms = some (firstPos, firstInd))
    (hbasis : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))) =
      some bKind) :
    buildAssumedMutsIndCis rt hashWordsFn st blockAddr c ms trie = some bKind.declsA := by
  unfold buildAssumedMutsIndCis
  rw [hfirst]
  dsimp only
  rw [hbasis]

/-- `recPositivityFO` never returns `.ordinary` when `dom` syntactically mentions `T`. -/
theorem recPositivityFO_ne_ordinary {T : Key .anon} {lps : List LevelParam} {nP nIdx o : Nat} :
    ∀ (dom : Expr .anon) (k : Nat),
      exprMentionsConstFO T dom = true →
      recPositivityFO T lps nP nIdx o dom k ≠ .ordinary
  | .forallE d b _, k, hm => by
    unfold recPositivityFO
    simp only [exprMentionsConstFO, Bool.or_eq_true] at hm
    by_cases hd : exprMentionsConstFO T d = true
    · simp only [hd, ↓reduceIte]; intro h; exact nomatch h
    · simp only [hd]
      rcases hm with h1 | h2
      · exact absurd h1 hd
      · exact recPositivityFO_ne_ordinary b (k + 1) h2
  | .bvar _, k, hm | .fvar _ _, k, hm | .sort _, k, hm | .const _ _, k, hm
  | .app _ _, k, hm | .lam _ _ _, k, hm | .letE _ _ _ _, k, hm
  | .lit _, k, hm | .proj _ _ _, k, hm => by
    unfold recPositivityFO recPositivityLeafFO
    rw [hm]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · split
        · split <;> (intro h; exact nomatch h)
        · intro h; exact nomatch h
      · intro h; exact nomatch h
    · split <;> first | (split <;> (intro h; exact nomatch h)) | (intro h; exact nomatch h)

/-- `recFieldKindFO` returns `.ordinary` if and only if `dom` does not syntactically mention `T`. -/
theorem recFieldKindFO_eq_ordinary_iff {T : Key .anon} {lps : List LevelParam} {nP nIdx o : Nat}
    (dom : Expr .anon) :
    recFieldKindFO T lps nP nIdx o dom = .ordinary ↔ exprMentionsConstFO T dom = false := by
  unfold recFieldKindFO
  cases hm : exprMentionsConstFO T dom with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    exact recPositivityFO_ne_ordinary dom 0 hm

private theorem recCtorKindsAcc_length (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr .anon) (cbs : List (Expr .anon × BinderMeta)) :
    ∀ (n : Nat) (acc : List RecFieldKind),
      (recCtorKindsAcc T lps nP nIdx cty cbs n acc).length = n + acc.length
  | 0, acc => by simp [recCtorKindsAcc]
  | n + 1, acc => by
    unfold recCtorKindsAcc
    rw [recCtorKindsAcc_length T lps nP nIdx cty cbs n]
    simp only [List.length_cons]
    omega

private theorem kindListAnyNeg_cons_of_tail (k : RecFieldKind) {acc : List RecFieldKind}
    (h : kindListAnyNeg acc = true) : kindListAnyNeg (k :: acc) = true := by
  cases k <;> simp [kindListAnyNeg, h]

private theorem kindListAnyUnsup_cons_of_tail (k : RecFieldKind) {acc : List RecFieldKind}
    (h : kindListAnyUnsup acc = true) : kindListAnyUnsup (k :: acc) = true := by
  cases k <;> simp [kindListAnyUnsup, h]

private theorem recCtorKindsAcc_anyNeg_acc (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr .anon) (cbs : List (Expr .anon × BinderMeta)) :
    ∀ (n : Nat) (acc : List RecFieldKind),
      kindListAnyNeg acc = true →
      kindListAnyNeg (recCtorKindsAcc T lps nP nIdx cty cbs n acc) = true
  | 0, _, h => h
  | n + 1, _, h => by
    unfold recCtorKindsAcc
    exact recCtorKindsAcc_anyNeg_acc T lps nP nIdx cty cbs n _ (kindListAnyNeg_cons_of_tail _ h)

private theorem recCtorKindsAcc_anyUnsup_acc (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr .anon) (cbs : List (Expr .anon × BinderMeta)) :
    ∀ (n : Nat) (acc : List RecFieldKind),
      kindListAnyUnsup acc = true →
      kindListAnyUnsup (recCtorKindsAcc T lps nP nIdx cty cbs n acc) = true
  | 0, _, h => h
  | n + 1, _, h => by
    unfold recCtorKindsAcc
    exact recCtorKindsAcc_anyUnsup_acc T lps nP nIdx cty cbs n _ (kindListAnyUnsup_cons_of_tail _ h)

private def recCtorStepKind (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr .anon) (cbs : List (Expr .anon × BinderMeta)) (i : Nat) : RecFieldKind :=
  match recFieldKindFO T lps nP nIdx i (cbs.getD (nP + i) default).1 with
  | .recursive => if structUsedLaterFO cty nP i then .unsupported else .recursive
  | .reflexive => if structUsedLaterFO cty nP i then .unsupported else .reflexive
  | .ordinary => .ordinary
  | .negative => .negative
  | .unsupported => .unsupported

private theorem recCtorKindsAcc_isRec_iff (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr .anon) (cbs : List (Expr .anon × BinderMeta)) :
    ∀ (n : Nat) (acc : List RecFieldKind),
      kindListAnyNeg (recCtorKindsAcc T lps nP nIdx cty cbs n acc) = false →
      kindListAnyUnsup (recCtorKindsAcc T lps nP nIdx cty cbs n acc) = false →
      (kindListIsRec (recCtorKindsAcc T lps nP nIdx cty cbs n acc) = true ↔
        kindListIsRec acc = true ∨ ∃ i, i < n ∧ exprMentionsConstFO T (cbs.getD (nP + i) default).1 = true)
  | 0, acc, _, _ => by
    simp [recCtorKindsAcc]
  | n + 1, acc, hneg, hunsup => by
    have hstepEq : recCtorKindsAcc T lps nP nIdx cty cbs (n + 1) acc =
        recCtorKindsAcc T lps nP nIdx cty cbs n (recCtorStepKind T lps nP nIdx cty cbs n :: acc) := rfl
    rw [hstepEq] at hneg hunsup ⊢
    generalize hkDef : recCtorStepKind T lps nP nIdx cty cbs n = k at hneg hunsup ⊢
    have hkNeg : kindListAnyNeg (k :: acc) = false := by
      cases h : kindListAnyNeg (k :: acc) with
      | false => rfl
      | true =>
        have h1 := recCtorKindsAcc_anyNeg_acc T lps nP nIdx cty cbs n (k :: acc) h
        rw [h1] at hneg; exact nomatch hneg
    have hkUnsup : kindListAnyUnsup (k :: acc) = false := by
      cases h : kindListAnyUnsup (k :: acc) with
      | false => rfl
      | true =>
        have h1 := recCtorKindsAcc_anyUnsup_acc T lps nP nIdx cty cbs n (k :: acc) h
        rw [h1] at hunsup; exact nomatch hunsup
    have hneNeg : k ≠ .negative := by
      intro heq; subst heq; simp [kindListAnyNeg] at hkNeg
    have hneUnsup : k ≠ .unsupported := by
      intro heq; subst heq; simp [kindListAnyUnsup] at hkUnsup
    have hkRec : (k = .recursive ∨ k = .reflexive) ↔
        exprMentionsConstFO T (cbs.getD (nP + n) default).1 = true := by
      unfold recCtorStepKind at hkDef
      have hrf := recFieldKindFO_eq_ordinary_iff (T := T) (lps := lps) (nP := nP) (nIdx := nIdx)
        (o := n) (cbs.getD (nP + n) default).1
      cases hfk : recFieldKindFO T lps nP nIdx n (cbs.getD (nP + n) default).1 with
      | ordinary =>
        rw [hfk] at hkDef; dsimp only at hkDef
        have hmF : exprMentionsConstFO T (cbs.getD (nP + n) default).1 = false := hrf.mp hfk
        rw [← hkDef, hmF]; simp
      | negative =>
        rw [hfk] at hkDef; dsimp only at hkDef
        exact absurd hkDef.symm hneNeg
      | unsupported =>
        rw [hfk] at hkDef; dsimp only at hkDef
        exact absurd hkDef.symm hneUnsup
      | recursive =>
        have hmT : exprMentionsConstFO T (cbs.getD (nP + n) default).1 = true := by
          cases hm : exprMentionsConstFO T (cbs.getD (nP + n) default).1 with
          | true => rfl
          | false => rw [hrf.mpr hm] at hfk; exact nomatch hfk
        rw [hfk] at hkDef; dsimp only at hkDef
        by_cases hu : structUsedLaterFO cty nP n = true
        · simp only [hu, ↓reduceIte] at hkDef
          exact absurd hkDef.symm hneUnsup
        · simp only [hu] at hkDef
          rw [← hkDef, hmT]; simp
      | reflexive =>
        have hmT : exprMentionsConstFO T (cbs.getD (nP + n) default).1 = true := by
          cases hm : exprMentionsConstFO T (cbs.getD (nP + n) default).1 with
          | true => rfl
          | false => rw [hrf.mpr hm] at hfk; exact nomatch hfk
        rw [hfk] at hkDef; dsimp only at hkDef
        by_cases hu : structUsedLaterFO cty nP n = true
        · simp only [hu, ↓reduceIte] at hkDef
          exact absurd hkDef.symm hneUnsup
        · simp only [hu] at hkDef
          rw [← hkDef, hmT]; simp
    have hkList : kindListIsRec (k :: acc) = true ↔
        (k = .recursive ∨ k = .reflexive) ∨ kindListIsRec acc = true := by
      cases k <;> simp [kindListIsRec]
    rw [recCtorKindsAcc_isRec_iff T lps nP nIdx cty cbs n (k :: acc) hneg hunsup, hkList, hkRec]
    constructor
    · rintro ((hm | ha) | ⟨i, hi, hm⟩)
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hm⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hm⟩
    · rintro (ha | ⟨i, hi, hm⟩)
      · exact Or.inl (Or.inr ha)
      · by_cases hlt : i < n
        · exact Or.inr ⟨i, hlt, hm⟩
        · have heq : i = n := by omega
          subst heq; exact Or.inl (Or.inl hm)

private theorem stripPisFO_fields_mentions (T : Key .anon) :
    ∀ (nF : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      stripPisFO nF e = some (bs, body) →
      (ctorFieldMentionsConstFields T nF e = true ↔
        ∃ i, i < nF ∧ exprMentionsConstFO T (bs.getD i default).1 = true)
  | 0, _, _, _, _ => by simp [ctorFieldMentionsConstFields]
  | nF + 1, .forallE dom b _, bs, body, h => by
    unfold stripPisFO at h
    dsimp only at h
    cases hs : stripPisFO nF b with
    | none => rw [hs] at h; exact nomatch h
    | some p =>
      rw [hs] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold ctorFieldMentionsConstFields
      cases hm : exprMentionsConstFO T dom with
      | true =>
        simp only [true_iff]
        exact ⟨0, Nat.zero_lt_succ nF, hm⟩
      | false =>
        rw [stripPisFO_fields_mentions T nF hs]
        constructor
        · rintro ⟨i, hi, hmi⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, hmi⟩
        · rintro ⟨i, hi, hmi⟩
          cases i with
          | zero => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hmi; rw [hm] at hmi; exact nomatch hmi
          | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hi, hmi⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    unfold stripPisFO at h; exact nomatch h

private theorem stripPisFO_params_fields (T : Key .anon) :
    ∀ (nP nF : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      stripPisFO (nP + nF) e = some (bs, body) →
      (ctorFieldMentionsConst T nP nF e = true ↔
        ∃ i, i < nF ∧ exprMentionsConstFO T (bs.getD (nP + i) default).1 = true)
  | 0, nF, e, bs, body, h => by
    rw [Nat.zero_add] at h
    unfold ctorFieldMentionsConst
    simpa only [Nat.zero_add] using stripPisFO_fields_mentions T nF h
  | nP + 1, nF, .forallE _ b _, bs, body, h => by
    rw [Nat.succ_add] at h
    unfold stripPisFO at h
    dsimp only at h
    cases hs : stripPisFO (nP + nF) b with
    | none => rw [hs] at h; exact nomatch h
    | some p =>
      rw [hs] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold ctorFieldMentionsConst
      rw [stripPisFO_params_fields T nP nF hs]
      constructor
      · rintro ⟨i, hi, hmi⟩
        refine ⟨i, hi, ?_⟩
        rw [Nat.succ_add]; exact hmi
      · rintro ⟨i, hi, hmi⟩
        refine ⟨i, hi, ?_⟩
        rw [Nat.succ_add] at hmi; exact hmi
  | _ + 1, nF, .bvar _, _, _, h | _ + 1, nF, .fvar _ _, _, _, h | _ + 1, nF, .sort _, _, _, h
  | _ + 1, nF, .const _ _, _, _, h | _ + 1, nF, .app _ _, _, _, h | _ + 1, nF, .lam _ _ _, _, _, h
  | _ + 1, nF, .letE _ _ _ _, _, _, h | _ + 1, nF, .lit _, _, _, h | _ + 1, nF, .proj _ _ _, _, _, h => by
    rw [Nat.succ_add] at h; unfold stripPisFO at h; exact nomatch h

/-- **Kind 2 (`isRec` agreement between assumer's `ctorFieldMentionsConst` and owner's
`classifyFixKindsFast` / `nativeIsRecFO`)**:
for any single-constructor inductive whose normalized constructor type `(cvC, nF)` passes the
owner's `classifyFixKindsFast T lps nP nIdx [(cvC, nF)] = .ok kinds`, the assumer's syntactic
`ctorFieldMentionsConst T nP nF cvC.type` equals `nativeIsRecFO kinds` identically! -/
theorem ctorFieldMentionsConst_eq_nativeIsRec
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat}
    {cvC : ConstantVal .anon} {nF : Nat} {kinds : List (List RecFieldKind)}
    (hcls : classifyFixKindsFast T lps nP nIdx [(cvC, nF)] = .ok kinds) :
    nativeIsRecFO kinds = ctorFieldMentionsConst T nP nF cvC.type := by
  unfold classifyFixKindsFast at hcls
  unfold mapRecCtorKinds at hcls
  cases hrc : recCtorKindsFO T lps nP nIdx (cvC, nF) with
  | none => rw [hrc] at hcls; exact nomatch hcls
  | some ks =>
    rw [hrc] at hcls
    dsimp only [mapRecCtorKinds] at hcls
    by_cases hneg : kindsAnyNeg [ks] = true
    · simp only [hneg, ↓reduceIte] at hcls; exact nomatch hcls
    · simp only [hneg] at hcls
      by_cases hunsup : kindsAnyUnsup [ks] = true
      · simp only [hunsup, ↓reduceIte] at hcls; exact nomatch hcls
      · simp only [hunsup] at hcls
        obtain rfl := SilentM.ok.inj hcls
        have hnegF : kindListAnyNeg ks = false := by
          cases h : kindListAnyNeg ks with
          | false => rfl
          | true => exfalso; exact hneg (by simp [kindsAnyNeg, h])
        have hunsupF : kindListAnyUnsup ks = false := by
          cases h : kindListAnyUnsup ks with
          | false => rfl
          | true => exfalso; exact hunsup (by simp [kindsAnyUnsup, h])
        unfold recCtorKindsFO at hrc
        cases hsp : stripPisFO (nP + nF) cvC.type with
        | none => rw [hsp] at hrc; exact nomatch hrc
        | some p =>
          rw [hsp] at hrc
          dsimp only at hrc
          by_cases hnoM : allNoMentionsConst T (p.2.getAppArgsFast.drop nP) = true
          · simp only [hnoM, ↓reduceIte] at hrc
            obtain rfl := Option.some.inj hrc
            apply Bool.eq_iff_iff.mpr
            simp only [nativeIsRecFO, Bool.or_false]
            rw [recCtorKindsAcc_isRec_iff T lps nP nIdx cvC.type p.1 nF [] hnegF hunsupF,
              stripPisFO_params_fields T nP nF hsp]
            simp [kindListIsRec]
          · simp only [hnoM] at hrc
            obtain rfl := Option.some.inj hrc
            cases nF with
            | zero =>
              have hnil : recCtorKindsAcc T lps nP nIdx cvC.type p.1 0 [] = [] := rfl
              rw [hnil]
              have hcm : ctorFieldMentionsConst T nP 0 cvC.type = false := by
                cases h : ctorFieldMentionsConst T nP 0 cvC.type with
                | false => rfl
                | true =>
                  obtain ⟨i, hi, _⟩ := (stripPisFO_params_fields T nP 0 hsp).mp h
                  omega
              simp [negateKindList, nativeIsRecFO, kindListIsRec, hcm]
            | succ m =>
              exfalso
              have hlen := recCtorKindsAcc_length T lps nP nIdx cvC.type p.1 (m + 1) []
              cases hacc : recCtorKindsAcc T lps nP nIdx cvC.type p.1 (m + 1) [] with
              | nil => rw [hacc] at hlen; simp at hlen
              | cons _ _ =>
                rw [hacc] at hnegF
                simp [negateKindList, kindListAnyNeg] at hnegF

/-- **Kind 2 (Single-ctor native `IndCaps` exact field-for-field match with `nativeCapsAtFO`)**:
when `nInds = 1`, `isModeledBlock = false`, and the assumer's `resSort` and `isRec` agree with
the owning leaf's `InductiveShape p`, the `IndCaps` record computed in `buildAssumedMutsIndCis`
equals `nativeCapsAtFO p isRec` identically! -/
theorem assumedSingleCtorCaps_eq_nativeCapsAtFO
    (p : InductiveShape .anon) (cvC : ConstantVal .anon) (nF : Nat) (isRec : Bool)
    (hctors : p.ctors = [(cvC, nF)]) (hprop : p.isProp = levelIsZeroFO p.resSort) :
    ({ eta := Nat.beq 1 1 && Nat.beq p.nIdx 0 && !levelIsZeroFO p.resSort && !isRec
       etaCtor := some cvC.name
       etaParams := p.nP
       etaFields := nF
       unitlike := Nat.beq 1 1 && Nat.beq p.nIdx 0 && Nat.beq nF 0
       unitParams := p.nP
       ruleK := Nat.beq nF 0 && levelIsZeroFO p.resSort
       sortZ := Level.zeronessOf p.resSort } : IndCaps .anon) =
      nativeCapsAtFO p isRec := by
  unfold nativeCapsAtFO
  rw [hctors, hprop]
  rfl

/-- **Kind 2 & Kind 3 (`buildAssumedMutsIndCis` on a single-inductive 0/≥2-ctor OR modeled block)**:
for any non-basis single-inductive block `ms = [.indc ind]` that is EITHER 0/≥2-constructor
(`ind.ctors.length ≠ 1`) OR modeled (`blockIsModeled = true`), every `.indInfo` emitted by
`buildAssumedMutsIndCis` carries default `{}` caps and ZERO `.projInfo` entries are emitted,
matching `k2_nativeCaps_multiCtor_default` and `k3_modeled_members_default_caps_no_table`! -/
private theorem listReverseConstInfoAux_mem :
    ∀ (xs acc : List (ConstantInfo .anon)) (ci : ConstantInfo .anon),
      ci ∈ listReverseConstInfoAux xs acc ↔ ci ∈ xs ∨ ci ∈ acc
  | [], acc, ci => by simp [listReverseConstInfoAux]
  | x :: xs, acc, ci => by
    simp only [listReverseConstInfoAux]
    rw [listReverseConstInfoAux_mem xs (x :: acc) ci, List.mem_cons, List.mem_cons]
    exact ⟨fun h => by
        rcases h with hxs | (rfl | hacc)
        · exact Or.inl (Or.inr hxs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc,
      fun h => by
        rcases h with (rfl | hxs) | hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hacc)⟩

private theorem pushAssumedCtorsLocal_mem :
    ∀ (t : FinalTrie .anon) (revAcc : List (ConstantInfo .anon))
      (ctors : List (ConstantVal .anon × Nat × Nat)) (ci : ConstantInfo .anon),
      ci ∈ (pushAssumedCtorsLocal t revAcc ctors).2 →
      ci ∈ revAcc ∨ ∃ cv nP nF, ci = .ctorInfo cv nP nF
  | _, _, [], _, h => Or.inl h
  | t, revAcc, (cv, nP, nF) :: rest, ci, h => by
    unfold pushAssumedCtorsLocal at h
    rcases pushAssumedCtorsLocal_mem _ _ rest ci h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hold
      · exact Or.inr ⟨cv, nP, nF, rfl⟩
      · exact Or.inl hold
    · exact Or.inr h2

private theorem convertAssumedCtors_length
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (trieTmp : FinalTrie .anon) (rctx : RootConvCtx) :
    ∀ (rootOff : Nat) (ctors : List WCtor) (out : List (ConstantVal .anon × Nat × Nat)),
      convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp rctx rootOff ctors = some out →
      out.length = ctors.length
  | _, [], out, h => by unfold convertAssumedCtors at h; cases h; rfl
  | rootOff, ct :: rest, out, h => by
    unfold convertAssumedCtors at h
    dsimp only at h
    cases h1 : finalizeAssumedExpr trieTmp _ with
    | none => rw [h1] at h; exact nomatch h
    | some kty =>
      rw [h1] at h; dsimp only at h
      cases h2 : convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp rctx (Nat.succ rootOff) rest with
      | none => rw [h2] at h; exact nomatch h
      | some restCs =>
        rw [h2] at h; cases h
        simp [convertAssumedCtors_length rt hashWordsFn blockAddr indIdx trieTmp rctx _ rest restCs h2]

theorem buildAssumedMutsIndCis_singleInd_default_caps_no_table
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ind : WInd}
    {trie : FinalTrie .anon} {cis : List (ConstantInfo .anon)}
    (hNotBasis : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr 0 (.indc ind))) = none)
    (hCase : ind.ctors.length ≠ 1 ∨ blockIsModeled hashWordsFn st blockAddr c [.indc ind] = true)
    (hb : buildAssumedMutsIndCis rt hashWordsFn st blockAddr c [.indc ind] trie = some cis) :
    ∀ ci ∈ cis, (∀ cv caps, ci = .indInfo cv caps → caps = {}) ∧ ∀ tbl, ci ≠ .projInfo tbl := by
  unfold buildAssumedMutsIndCis at hb
  simp only [findFirstIndc, hNotBasis, mutsIndcCount] at hb
  dsimp only [buildAssumedMutsIndCis.prepInds] at hb
  cases hfin : finalizeAssumedExpr trie _ with
  | none => rw [hfin] at hb; exact nomatch hb
  | some kty =>
    rw [hfin] at hb
    dsimp only [buildAssumedMutsIndCis.prepInds, buildAssumedMutsIndCis.buildInds] at hb
    cases hct : convertAssumedCtors rt hashWordsFn blockAddr 0 _ _ 1 ind.ctors with
    | none => rw [hct] at hb; exact nomatch hb
    | some ctorList =>
      have hlen : ctorList.length = ind.ctors.length :=
        convertAssumedCtors_length rt hashWordsFn blockAddr 0 _ _ 1 ind.ctors ctorList hct
      rw [hct] at hb
      dsimp only at hb
      cases ctorList with
      | nil =>
        dsimp only [buildAssumedMutsIndCis.buildInds] at hb
        cases hb
        intro ci hci
        rw [listReverseConstInfo, listReverseConstInfoAux_mem] at hci
        rcases hci with h1 | h2
        · rcases pushAssumedCtorsLocal_mem _ _ [] ci h1 with hmem | ⟨_, _, _, rfl⟩
          · rcases List.mem_cons.mp hmem with rfl | hnil
            · exact ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
            · exact nomatch hnil
          · exact ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
        · exact nomatch h2
      | cons c0 moreCs =>
        cases moreCs with
        | nil =>
          have hmod : blockIsModeled hashWordsFn st blockAddr c [.indc ind] = true := by
            rcases hCase with hne | hm
            · exfalso; exact hne (by simpa using hlen.symm)
            · exact hm
          dsimp only [buildAssumedMutsIndCis.buildInds] at hb
          rw [hmod] at hb
          cases hb
          intro ci hci
          rw [listReverseConstInfo, listReverseConstInfoAux_mem] at hci
          rcases hci with h1 | h2
          · rcases pushAssumedCtorsLocal_mem _ _ [c0] ci h1 with hmem | ⟨_, _, _, rfl⟩
            · rcases List.mem_cons.mp hmem with rfl | hnil
              · exact ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
              · exact nomatch hnil
            · exact ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
          · exact nomatch h2
        | cons c1 restCs =>
          dsimp only [buildAssumedMutsIndCis.buildInds] at hb
          cases hb
          intro ci hci
          rw [listReverseConstInfo, listReverseConstInfoAux_mem] at hci
          rcases hci with h1 | h2
          · rcases pushAssumedCtorsLocal_mem _ _ (c0 :: c1 :: restCs) ci h1 with hmem | ⟨_, _, _, rfl⟩
            · rcases List.mem_cons.mp hmem with rfl | hnil
              · exact ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
              · exact nomatch hnil
            · exact ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
          · exact nomatch h2

/-! ### Kind 4: Recursor Builders (`buildAssumedRecRules`, `buildAssumedStandaloneRecCis`) -/

/-- **Kind 4 (`buildAssumedRecRules` exact equality with owner's `sumRulesIdx`)**:
for a native single-former inductive recursor (`singleFormer = true`) whose converted rule
RHSs match the owner's generated `rhss`, whose constructors match `cs` in `trie₀`, where
`recRulePlainFO` holds on every constructor (enforced by `checkNativeTailFast`'s
`allRecRulePlain`), and where `recRuleBitsIdx` agrees between `trie₀` and `trie₂`,
`buildAssumedRecRules` produces the EXACT SAME `List (RecRule .anon)` as `sumRulesIdx`! -/
theorem buildAssumedRecRules_native_eq_sumRulesIdx
    (trie₀ trieRule trie₂ : FinalTrie .anon) (rctx : RootConvCtx)
    (rKey : Key .anon) (kty : Expr .anon) (nP majorIdx rulePrefix : Nat)
    (hBits : ∀ rl, recRuleBitsIdx trie₀ rKey rl = recRuleBitsIdx trie₂ rKey rl) :
    ∀ (rootIdx : Nat) (cs : List (ConstantVal .anon × Nat))
      (rules : List WRecRule) (rhss : List (Expr .anon)),
      cs.length = rules.length →
      cs.length = rhss.length →
      (∀ (i : Nat) (c : ConstantVal .anon × Nat) (rr : WRecRule) (rhs : Expr .anon),
        cs[i]? = some c → rules[i]? = some rr → rhss[i]? = some rhs →
        finalizeAssumedExpr trieRule (convertRootSlotCtx rctx (rootIdx + i) rr.rhs) = some rhs ∧
        indexedFind? trie₀ 0 c.1.name = some (.ctorInfo c.1 nP c.2) ∧
        rr.fields = c.2 ∧
        recRulePlainFO kty majorIdx rulePrefix nP c.1.levelParams = true) →
      buildAssumedRecRules trie₀ trieRule rctx rKey kty majorIdx rulePrefix true rootIdx
          (cs.map (·.1.name)) rules =
        some (sumRulesIdx trie₂ rKey nP majorIdx rulePrefix kty cs rhss)
  | _, [], [], [], _, _, _ => rfl
  | _, [], _ :: _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, h1, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | rootIdx, c :: cs, rr :: rrs, rhs :: rhss, h1, h2, hall => by
    simp only [List.map_cons]
    unfold buildAssumedRecRules sumRulesIdx
    dsimp only
    obtain ⟨hfin, hlk, hnf, hplain⟩ :=
      hall 0 c rr rhs rfl rfl rfl
    rw [Nat.add_zero] at hfin
    rw [hfin]
    dsimp only
    rw [hlk]
    dsimp only
    rw [hplain]
    simp only [↓reduceIte]
    have hrest := buildAssumedRecRules_native_eq_sumRulesIdx trie₀ trieRule trie₂ rctx rKey kty
      nP majorIdx rulePrefix hBits (Nat.succ rootIdx) cs rrs rhss
      (Nat.succ.inj h1) (Nat.succ.inj h2)
      (fun i c' rr' rhs' hc' hrr' hrhs' => by
        have hstep := hall (i + 1) c' rr' rhs' hc' hrr' hrhs'
        rwa [Nat.add_succ, ← Nat.succ_add] at hstep)
    rw [hrest]
    dsimp only
    rw [hnf, hBits]

/-- **Kind 4 (`buildAssumedRecRules` on modeled recursors always sets `paramsBlind := false`)**,
matching `checkIotaRuleFast` (`NativeFast.lean:1922, 1930`) verbatim! -/
theorem buildAssumedRecRules_modeled_paramsBlind_false
    (trie₀ trieRule : FinalTrie .anon) (rctx : RootConvCtx)
    (rKey : Key .anon) (kty : Expr .anon) (majorIdx rulePrefix : Nat) :
    ∀ (rootIdx : Nat) (cKeys : List (Key .anon)) (rules : List WRecRule)
      (kRules : List (RecRule .anon)),
      buildAssumedRecRules trie₀ trieRule rctx rKey kty majorIdx rulePrefix false rootIdx cKeys rules =
        some kRules →
      ∀ rl ∈ kRules, rl.paramsBlind = false
  | _, [], [], kRules, h => by
    unfold buildAssumedRecRules at h; cases h; intro _ hm; exact nomatch hm
  | _, [], _ :: _, _, h => by unfold buildAssumedRecRules at h; exact nomatch h
  | _, _ :: _, [], _, h => by unfold buildAssumedRecRules at h; exact nomatch h
  | rootIdx, cKey :: cks, rr :: rrs, kRules, h => by
    unfold buildAssumedRecRules at h
    dsimp only at h
    cases hfin : finalizeAssumedExpr trieRule _ with
    | none => rw [hfin] at h; exact nomatch h
    | some krhs =>
      rw [hfin] at h; dsimp only at h
      cases hlk : indexedFind? trie₀ 0 cKey with
      | none => rw [hlk] at h; exact nomatch h
      | some cInfo =>
        rw [hlk] at h; dsimp only at h
        cases cInfo with
        | ctorInfo _ _ _ =>
          dsimp only at h
          cases hrest : buildAssumedRecRules trie₀ trieRule rctx rKey kty majorIdx rulePrefix false
              (Nat.succ rootIdx) cks rrs with
          | none => rw [hrest] at h; exact nomatch h
          | some rest =>
            rw [hrest] at h; cases h
            intro rl hrl
            rcases List.mem_cons.mp hrl with rfl | hmem
            · unfold recRuleBitsIdx
              dsimp only
              split <;> rfl
            · exact buildAssumedRecRules_modeled_paramsBlind_false trie₀ trieRule rctx rKey kty
                majorIdx rulePrefix (Nat.succ rootIdx) cks rrs rest hrest rl hmem
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
          exact nomatch h

/-- **Kind 4 (`buildAssumedStandaloneRecCis` coherence against owning leaf's `.recInfo`)**:
connects `buildAssumedStandaloneRecCis` directly to `ConstCoherent` via `k4_recInfo_coherent_iff_eq`. -/
theorem buildAssumedStandaloneRecCis_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {recC : WConstant} {r : WRec} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedStandaloneRecCis rt hashWordsFn st addr recC r trie = some cis)
    (hOwn : ∀ cvR mI rP kRules, cis = [.recInfo cvR mI rP kRules] →
      X.find? cvR.name = some (.recInfo cvR mI rP kRules)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedStandaloneRecCis at hb
  dsimp only at hb
  cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
  | some _ =>
    rw [hlk] at hb; cases hb
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | none =>
    rw [hlk] at hb; dsimp only at hb
    cases hm : majorIndInfo rt hashWordsFn st recC r with
    | none => rw [hm] at hb; exact nomatch hb
    | some mInfo =>
      rw [hm] at hb; dsimp only at hb
      cases hfin : finalizeAssumedExpr trie _ with
      | none => rw [hfin] at hb; exact nomatch hb
      | some kty =>
        rw [hfin] at hb; dsimp only at hb
        cases hrules : buildAssumedRecRules trie _ _ _ kty _ _ mInfo.singleFormer 1 mInfo.ctorKeys r.rules with
        | none => rw [hrules] at hb; exact nomatch hb
        | some kRules =>
          rw [hrules] at hb; cases hb
          have hX := hOwn _ _ _ kRules rfl
          refine ⟨?_, ?_, ?_⟩
          · intro ci hci
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci
            exact ⟨_, hX, (k4_recInfo_coherent_iff_eq).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
          · intro ci hci _ _ hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact nomatch hEq
          · intro ci hci T _ _ _
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci
            exact hNotPt T

/-! ### Kind 5: Binder Annotations (`finalizeAssumedExpr` vs `annotateFinal`) -/

/-- **Kind 5a (Unannotated roots)**: `finalizeAssumedExpr` runs the exact same `annotateFinal`
pass (`preAnnotated = false`) that the owning leaf runs in `checkConstantValFinal`/`checkDefnValFinal`. -/
theorem finalizeAssumedExpr_unannot_iff_annotateFinal (trie₀ : FinalTrie .anon)
    (e eA : Expr .anon) :
    finalizeAssumedExpr trie₀ (.okUnannot e) = some eA ↔
      annotateFinal claimKernelFuel (mkFinalEnvAt0 trie₀) false 0 e = .ok eA := by
  unfold finalizeAssumedExpr
  dsimp only
  cases annotateFinal claimKernelFuel (mkFinalEnvAt0 trie₀) false 0 e with
  | ok _ => constructor <;> (intro h; cases h; rfl)
  | error _ => constructor <;> (intro h; cases h)

/-- **Kind 5b (Pre-annotated let-free roots)**: `finalizeAssumedExpr trie₀ (.okPre e)` keeps
`e` unchanged when `hasLetFO e = false`. -/
theorem finalizeAssumedExpr_pre_noLet_eq (trie₀ : FinalTrie .anon) {e : Expr .anon}
    (hNoLet : hasLetFO e = false) :
    finalizeAssumedExpr trie₀ (.okPre e) = some e := by
  unfold finalizeAssumedExpr
  dsimp only
  rw [hNoLet]

/-- **Kind 5c (Exact agreement between `finalizeAssumedExpr (.okPre e)` and owning
`annotateFinal (fuel + 1) ctx true 0 e`)**: for any closed let-free pre-annotated expression
`e` (with `ctx.hasNat` / `ctx.hasStr` satisfied when `e` is a literal), the owning leaf's
`annotateFinal` fast path returns `.ok e`, matching `finalizeAssumedExpr trie₀ (.okPre e) = some e`
identically! -/
theorem annotateFinal_pre_noLet_eq_self {fuel : Nat} {ctx : FinalEnv .anon} {e : Expr .anon}
    (hNoLet : hasLetFO e = false)
    (hBb : (exprMetaFO e).bvarBound = 0)
    (hFb : (exprMetaFO e).fvarBound = 0)
    (hNat : ∀ n, e = .lit (.natVal n) → ctx.hasNat = true)
    (hStr : ∀ s, e = .lit (.strVal s) → ctx.hasStr = true) :
    annotateFinal (fuel + 1) ctx true 0 e = .ok e := by
  cases e with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | fvar _ _ => simp [exprMetaFO] at hFb
  | lit l =>
    cases l with
    | natVal n => unfold annotateFinal; simp only [hNat n rfl, ↓reduceIte]
    | strVal s => unfold annotateFinal; simp only [hStr s rfl, ↓reduceIte]
  | app f a =>
    unfold annotateFinal
    have hL : (exprMetaFO (.app f a)).hasLet = false := hNoLet
    simp only [hL, hBb, hFb, Bool.not_false, Bool.true_and, Nat.beq, Nat.ble, ↓reduceIte]
  | forallE ty b mb =>
    unfold annotateFinal
    have hL : (exprMetaFO (.forallE ty b mb)).hasLet = false := hNoLet
    simp only [hL, hBb, hFb, Bool.not_false, Bool.true_and, Nat.beq, Nat.ble, ↓reduceIte]
  | lam ty b mb =>
    unfold annotateFinal
    have hL : (exprMetaFO (.lam ty b mb)).hasLet = false := hNoLet
    simp only [hL, hBb, hFb, Bool.not_false, Bool.true_and, Nat.beq, Nat.ble, ↓reduceIte]
  | letE _ _ _ _ =>
    simp [hasLetFO, exprMetaFO] at hNoLet
  | proj sn i pe =>
    unfold annotateFinal
    have hL : (exprMetaFO (.proj sn i pe)).hasLet = false := hNoLet
    simp only [hL, hBb, hFb, Bool.not_false, Bool.true_and, Nat.beq, Nat.ble, ↓reduceIte]

/-! ## Section 6: Axiom Hygiene Fences (`[propext, Classical.choice, Quot.sound]` only) -/

/--
info: 'IxCCAiur.IxVM.ConditionalSound.checkDeclsTrieFinalLoop_leafSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checkDeclsTrieFinalLoop_leafSchedule

/--
info: 'IxCCAiur.IxVM.ConditionalSound.execInterleavedFinalLoop_leafSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_leafSchedule

/--
info: 'IxCCAiur.IxVM.ConditionalSound.runInterleaved_conditional_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runInterleaved_conditional_sound

/--
info: 'IxCCAiur.IxVM.ConditionalSound.runCertifiedKernelTrie_leafSchedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_leafSchedule

/--
info: 'IxCCAiur.IxVM.ConditionalSound.runInterleaved_conditional_sound_with_seeds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runInterleaved_conditional_sound_with_seeds

end IxCCAiur.IxVM.ConditionalSound

