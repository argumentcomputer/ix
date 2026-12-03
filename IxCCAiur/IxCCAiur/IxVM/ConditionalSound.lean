import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Verify.Cached.FinalRef

/-! # Conditional Per-Leaf Soundness for `runInterleaved`, Wired Builders & Non-Vacuity (`S1`, `S4`, `A1`, `A2`, `A6`)

Proves the compositional soundness theorem directly for `ClaimVerify.runInterleavedWith` /
`runInterleaved` (used by `IxCCAiur.IxVM.verify` on every sharded claim where
`claimStoreFrontier = some _`) and `ClaimVerify.runCertifiedKernelTrie` (self-contained leaves),
with **execution-coupled, non-vacuous leaf contracts** (`DeclsGlueFrom`, `InterleavedStepsGlue`,
`InterleavedLeafCoherent`, `SelfContainedLeafCoherent`) that never universally quantify over
arbitrary `envLeaf`, `envLeaf'`, or `X`:

1. **Planner & Executor Witness Extraction (§1):**
   - `planInterleavedLoop_steps_witnessed`: every `.assumed cis` step in `planInterleavedLoop`
     is witnessed by a concrete `stepAssumedAt` call on some `addr ∈ st.order`, and every
     `.owned ds effPre` step is witnessed by a concrete `buildOwnedDeclsAt` call.
   - `execInterleavedFinalLoop_noLateAux`: `FinalTrieInv`-only backward `NoLateAux`
     propagation along `execInterleavedFinalLoop`.
2. **Real, Non-Vacuous Execution-Coupled Leaf Contracts (§2):**
   - `AssumedBatchCoherent envLeaf X prim cis`: requires assumed constants only to be
     `ConstCoherent` with the current glued environment `X` (`CoherentAssumed`), resolving in
     the current leaf (`ConstResolvesIn`), with projection-table heads and `Nat`-op guards, and
     preserving `PrimEnableValidND prim` (automatic when `prim = PrimEnable.none`).
     Requires **zero** `EnvModelT` / **zero** `ThmValOk` on `envLeaf`.
   - `AssumedBatchCoherentGlued envLeaf X cis` & `AssumedBatchCoherent.of_glued_binding`:
     factors out the `primValid` obligation and discharges `PrimEnableValidND prim` for
     **arbitrary** `prim : PrimEnable` (including `PrimEnable.all`) directly from a verified
     binding's `Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals` whenever `installIdempSpec envLeaf cis`
     extends `envB` theorem-blindly (`EnvExtThmBlind envB (installIdempSpec envLeaf cis)`).
     **Honest scope note (`IxCK` leaf-prim seam):** for partial compositional leaves whose
     `envLeaf` omits `envB`'s certificate theorems (e.g. `Int.pow` equation witnesses that live
     in `envB ⊆ X` rather than in `envLeaf`), `IxCK/Kernel/Verify/{CoreFast,CoreFinal,CoreFastThmBlind}`
     currently requires `PrimEnableValidND ctx.prim envLeaf` on `envLeaf` itself rather than on
     the enclosing glued `X`; removing `primValid` for such partial leaves requires generalizing
     those `IxCK` verification modules to separate the primitive-equation environment `X` from
     the leaf lookup environment `envLeaf`.
   - `DeclsGlueFrom` & `InterleavedStepsGlue`: inductive execution-coupled step relations tied
     to the checker's ACTUAL `(ctx, limit, envLeaf)` and ACTUAL evolving glued environment
     `X → X'` (supporting both fresh `LeafStep.owned` and idempotent `LeafStep.ownedIdemp`).
   - `InterleavedLeafCoherent` & `SelfContainedLeafCoherent`: universe-free, non-vacuous leaf
     gluing contracts parameterized by the concrete starting glued environment `X₀`.
   - `DeclKeptIn`: declaration kept-in predicate tying every checked owned singleton declaration
     (`defn`, `thm`, non-compiler-trust `opaque`, non-special `axiom`) directly to `env.find?`
     with exact `name`, `levelParams`, kind, and `Rules.Annot 0 cv.type type'`.
3. **Per-Leaf Conditional Soundness Directly for `runInterleavedWith` & `runCertifiedKernelTrie` (§3):**
   - `checkDeclsTrieFinalLoop_leafSchedule`: declaration-by-declaration schedule construction
     from `DeclsGlueFrom`, propagating `StoreInv`, `NatOpGuardInv`, `RecCtorsResolved`,
     `PrimEnableValidND`, and `DeclKeptIn` into both `envLeaf'` and `X'`.
   - `execInterleavedFinalLoop_leafSchedule`: arbitrary `prim : PrimEnable` interleaved
     schedule construction from `InterleavedStepsGlue`, propagating `DeclKeptIn` across every
     `.owned ds effPre` step.
   - `runInterleavedWith_conditional_sound`, `runInterleaved_conditional_sound`, and
     `runCertifiedKernelTrie_leafSchedule` (plus `*_keptIn` variants).
4. **Seed Storage Transfer into Glued `X'` (§4):**
   - `SeedStoredInEnv rt hashWordsFn st env addr` (strictly false on `Env.empty`).
   - `seedsStored_to_glued` & `runInterleavedWith_conditional_sound_with_seeds`.
5. **Wired Builder-Level Five-Kind Coherence (§5, `A6`):**
   - Direct theorems for `buildAssumedSingletonCis` (`.defn`, `.thm`, `.opaq`, `.axio`, `.quot`),
     `buildAssumedOneMutsDefnCis` (`.thm`, `.opaq`), `buildAssumedMutsIndCis`,
     `buildAssumedStandaloneRecCis`, `buildAssumedRecRules`, `ctorFieldMentionsConst`, and
     `finalizeAssumedExpr`, wired together through the unified `stepAssumedAt_coherent_of_builders`
     and `assumedBatchCoherent_of_singleton` dispatchers.
6. **Concrete Fuel-Independent Non-Vacuity Witnesses (§6, `A1`/`A2`/`§3.3`):**
   - Proves `SelfContainedLeafCoherent` and `InterleavedLeafCoherent` are constructively inhabited
     (positive control against vacuity, NOT a full production native-prim shard) on five synthetic
     `LoadedEnv` leaves running under `PrimEnable.none`: defn, opaque, theorem
     (`∀ P : Prop, P → P`), compositional assumed+owned (exercising
     `stepAssumedAt_coherent_of_builders`), and idempotent re-check — parametric in `fuel ≥ 5` so
     immune to fuel constant changes (`2^40 → 2^55+`).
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

/-! ## Section 2: Real Execution-Coupled Leaf Contracts (`A1`, `A2`, `§3.3`) & `DeclKeptIn` -/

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

/-- **Prim-free assumed-batch coherence contract (`AssumedBatchCoherentGlued`, `B2`):**
carries the four structural/coherence obligations of `AssumedBatchCoherent` without `primValid`.
Discharges `AssumedBatchCoherent` unconditionally for `PrimEnable.none` (`of_glued_none`), and
for **arbitrary** `prim : PrimEnable` (including `PrimEnable.all`) whenever the leaf after
installing `cis` extends a verified binding environment `envB` satisfying
`Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals` (`of_glued_binding`).

**Honest scope note (`IxCK` leaf-prim seam):** `IxCK/Kernel/Verify/{CoreFast,CoreFinal,CoreFastThmBlind}`
currently parameterizes `checkDeclTrieFinal_step_rulesJND` by `PrimEnableValidND ctx.prim envLeaf`
on the leaf environment itself. For a partial leaf whose `envLeaf` omits `envB`'s certificate
theorems (e.g. `Int.pow` equation witnesses stored in `envB ⊆ X` rather than in `envLeaf`),
`of_glued_binding`'s `EnvExtThmBlind envB (installIdempSpec envLeaf cis)` premise does not hold;
eliminating `primValid` for such partial leaves requires generalizing those `IxCK` modules to
evaluate native-primitive validity against the enclosing glued environment `X`. -/
structure AssumedBatchCoherentGlued (envLeaf X : Env .anon)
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

/-- Every `AssumedBatchCoherentGlued` upgrades to `AssumedBatchCoherent` under `PrimEnable.none`. -/
theorem AssumedBatchCoherent.of_glued_none {envLeaf X : Env .anon}
    {cis : List (ConstantInfo .anon)}
    (h : AssumedBatchCoherentGlued envLeaf X cis) :
    AssumedBatchCoherent envLeaf X PrimEnable.none cis where
  coh := h.coh
  resolves := h.resolves
  projHeads := h.projHeads
  natOps := h.natOps
  primValid := fun _ => PrimEnableValidND.none _

/-- **Binding-Backed Native-Primitive Discharge (`AssumedBatchCoherent.of_glued_binding`, `B2`):**
upgrades `AssumedBatchCoherentGlued` to `AssumedBatchCoherent envLeaf X prim cis` for ANY
`prim : PrimEnable` (including `PrimEnable.all` / `validator = 3`/`4`) whenever `envB` carries
verified primitive equations (`Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals`, discharged from
`BindingLeafWitness` in `PartitionGlue.bindingLeafWitness_primEqnEnv`) and
`installIdempSpec envLeaf cis` extends `envB` theorem-blindly. -/
theorem AssumedBatchCoherent.of_glued_binding {envB envLeaf X : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hExtB : EnvExtThmBlind envB (installIdempSpec envLeaf cis))
    (h : AssumedBatchCoherentGlued envLeaf X cis) :
    AssumedBatchCoherent envLeaf X prim cis where
  coh := h.coh
  resolves := h.resolves
  projHeads := h.projHeads
  natOps := h.natOps
  primValid := fun _ => PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim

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

/-- **Execution-coupled declaration-list gluing relation (`DeclsGlueFrom`)**:
tracks the checker's ACTUAL `(ctx, limit, envLeaf)` and the ACTUAL evolving glued environment
`X → X'` declaration-by-declaration across `checkDeclsTrieFinalLoop`:
- `consFresh`: `checkDeclTrieFinal` advances `(ctx, limit, envLeaf)` to `(ctx1, limit1, env1)`
  on a declaration fresh in `X`, advancing `X` to `X1` by the exact same `added` constants;
- `consIdemp`: `checkDeclTrieFinal` advances `(ctx, limit, envLeaf)` to `(ctx1, limit1, env1)`
  on a re-checked declaration whose `added` constants are already coherently present in `X`
  (`CoherentAdded envLeaf X added`), leaving `X` unchanged.

Never quantifies universally over arbitrary `envLeaf`, `envLeaf'`, or `X` (closing `A1`/`A2`/`§3.3`). -/
inductive DeclsGlueFrom (fuel : Nat) (pre : Bool) (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List (Declaration .anon) → Env .anon → Prop where
  | nil (ctx : FinalEnv .anon) (limit : Nat) (envLeaf X : Env .anon) :
      DeclsGlueFrom fuel pre ev ctx limit envLeaf X [] X
  | consFresh {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X1 X2 : Env .anon} {d : Declaration .anon} {rest : List (Declaration .anon)}
      (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
      (hnlm : NoLateModel envLeaf X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hfreshPt : ∀ added, env1 = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hX1 : (env1 = envLeaf ∧ X1 = X) ∨
        ∃ added, env1 = ⟨added ++ envLeaf.consts⟩ ∧ X1 = ⟨added ++ X.consts⟩)
      (hrest : DeclsGlueFrom fuel pre ev ctx1 limit1 env1 X1 rest X2) :
      DeclsGlueFrom fuel pre ev ctx limit envLeaf X (d :: rest) X2
  | consIdemp {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon} {d : Declaration .anon} {rest : List (Declaration .anon)}
      {added : List (ConstantInfo .anon)}
      (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
      (hadded : env1 = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added)
      (hrest : DeclsGlueFrom fuel pre ev ctx1 limit1 env1 X rest X2) :
      DeclsGlueFrom fuel pre ev ctx limit envLeaf X (d :: rest) X2

/-- **Execution-coupled interleaved-step gluing relation (`InterleavedStepsGlue`)**:
tracks the checker's ACTUAL `(ctx, limit, envLeaf)` and the ACTUAL evolving glued environment
`X → X'` step-by-step across `execInterleavedFinalLoop`:
- `assumed`: `advanceAssumedListFinal` advances the actual leaf state on a batch `cis` satisfying
  `AssumedBatchCoherent envLeaf X ctx.prim cis` at that exact `(envLeaf, X)`;
- `owned`: `checkDeclsTrieFinalLoop` checks `ds` and glues declaration-by-declaration via
  `DeclsGlueFrom` from `(envLeaf, X)` to `(env1, X1)`.

Never quantifies universally over arbitrary `envLeaf`, `envLeaf'`, or `X` (closing `A1`/`A2`/`§3.3`). -/
inductive InterleavedStepsGlue (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List InterleavedStep → Env .anon → Prop where
  | nil (ctx : FinalEnv .anon) (limit : Nat) (envLeaf X : Env .anon) :
      InterleavedStepsGlue ev ctx limit envLeaf X [] X
  | assumed {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon}
      {cis : List (ConstantInfo .anon)} {rest : List InterleavedStep}
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx1, limit1, env1))
      (hbatch : AssumedBatchCoherent envLeaf X ctx.prim cis)
      (hrest : InterleavedStepsGlue ev ctx1 limit1 env1 X rest X2) :
      InterleavedStepsGlue ev ctx limit envLeaf X (.assumed cis :: rest) X2
  | owned {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X1 X2 : Env .anon}
      {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep}
      (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds =
        .ok (ctx1, limit1, env1))
      (hglue : DeclsGlueFrom claimKernelFuel effPre ev ctx limit envLeaf X ds X1)
      (hrest : InterleavedStepsGlue ev ctx1 limit1 env1 X1 rest X2) :
      InterleavedStepsGlue ev ctx limit envLeaf X (.owned ds effPre :: rest) X2

/-- **Non-vacuous, universe-free compositional leaf contract (`InterleavedLeafCoherent`)**:
whenever `planInterleavedLoop` produces `(planned, steps)` for `(rt, hashWordsFn, st)`, the
concrete interleaved execution from `(mkFinalEnvWithPrim prim (mkFinalTrie planned) 0, 0, Env.empty)`
glues step-by-step onto the concrete starting glued environment `X₀` via `InterleavedStepsGlue`.
Constructively witnessed on defn, opaque, theorem, assumed+owned, and idempotent leaves in §6. -/
def InterleavedLeafCoherent (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (X₀ : Env .anon) (prim : PrimEnable) : Prop :=
  ∀ planned steps,
    planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
      .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
      some (planned, steps) →
    ∃ X',
      InterleavedStepsGlue (resolveEvEntries rt hashWordsFn st rt.evidence).1
        (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) 0 Env.empty X₀ steps X'

/-- **Non-vacuous, universe-free self-contained leaf contract (`SelfContainedLeafCoherent`)**:
whenever `planDeclsFinalFrom pre KeyTrie.empty Env.empty ds` produces `planned`, the concrete
declaration execution from `(mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty)` glues
declaration-by-declaration onto `X₀` via `DeclsGlueFrom`. -/
def SelfContainedLeafCoherent (pre : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) (X₀ : Env .anon) : Prop :=
  ∀ planned,
    planDeclsFinalFrom pre KeyTrie.empty Env.empty ds = some planned →
    ∃ X',
      DeclsGlueFrom claimKernelFuel pre ev
        (mkFinalEnv (mkFinalTrie planned) 0) 0 Env.empty X₀ ds X'

/-- **Kept-in declaration semantics (`DeclKeptIn`, `A3`)**:
every checked owned singleton declaration (`defn`, `thm`, non-compiler-trust `opaque`, or
non-special `axiom`) is stored in `env` at its exact `cv.name` with matching `levelParams`,
matching constant kind (`.defnInfo` / `.thmInfo` / `.axiomInfo`), and an annotated type `type'`
satisfying `Rules.Annot 0 cv.type type'`. -/
def DeclKeptIn (env : Env .anon) : Declaration .anon → Prop
  | .defnDecl cv _ hint =>
      ∃ type' value', Rules.Annot 0 cv.type type' ∧
        env.find? cv.name = some (.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint)
  | .thmDecl cv _ =>
      ∃ type' value', Rules.Annot 0 cv.type type' ∧
        env.find? cv.name = some (.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value')
  | .opaqueDecl cv _ =>
      keyIsCompilerTrustOpaqueFO cv.name = false →
      ∃ type', Rules.Annot 0 cv.type type' ∧
        env.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
  | .axiomDecl cv =>
      keyIsCompilerTrustAxiomFO cv.name = false →
      cv.name ≠ quotSoundName →
      cv.name ≠ sorryAxName →
      ∃ type', Rules.Annot 0 cv.type type' ∧
        env.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩)
  | .basisDecl _ | .indDecl _ _ | .quotDecl _ _ => True

theorem DeclKeptIn.mono_find {env env' : Env .anon}
    (hmono : ∀ {k : Key .anon} {c : ConstantInfo .anon}, env.find? k = some c → env'.find? k = some c)
    {d : Declaration .anon} (h : DeclKeptIn env d) : DeclKeptIn env' d := by
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', hann, hf⟩ := h
    exact ⟨type', value', hann, hmono hf⟩
  | thmDecl cv _ =>
    obtain ⟨type', value', hann, hf⟩ := h
    exact ⟨type', value', hann, hmono hf⟩
  | opaqueDecl cv _ =>
    intro hnt
    obtain ⟨type', hann, hf⟩ := h hnt
    exact ⟨type', hann, hmono hf⟩
  | axiomDecl cv =>
    intro hnt hnq hns
    obtain ⟨type', hann, hf⟩ := h hnt hnq hns
    exact ⟨type', hann, hmono hf⟩
  | basisDecl _ | indDecl _ _ | quotDecl _ _ => trivial

theorem DeclKeptIn.to_glued {env X : Env .anon} (hx : EnvExtThmBlind env X)
    {d : Declaration .anon} (h : DeclKeptIn env d) : DeclKeptIn X d := by
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', hann, hf⟩ := h
    exact ⟨type', value', hann, hx.find hf⟩
  | thmDecl cv _ =>
    obtain ⟨type', value', hann, hf⟩ := h
    obtain ⟨valueX, hfX⟩ := hx.find hf
    exact ⟨type', valueX, hann, hfX⟩
  | opaqueDecl cv _ =>
    intro hnt
    obtain ⟨type', hann, hf⟩ := h hnt
    exact ⟨type', hann, hx.find hf⟩
  | axiomDecl cv =>
    intro hnt hnq hns
    obtain ⟨type', hann, hf⟩ := h hnt hnq hns
    exact ⟨type', hann, hx.find hf⟩
  | basisDecl _ | indDecl _ _ | quotDecl _ _ => trivial

theorem DeclKeptIn.weaken {X X' : Env .anon} (hExt : EnvExt X X')
    {d : Declaration .anon} (h : DeclKeptIn X d) : DeclKeptIn X' d :=
  h.to_glued (EnvExtThmBlind.of_envExt hExt)

theorem checkDeclTrieFinal_keptIn
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env env' : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    DeclKeptIn env' d := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hann, _, hf⟩ :=
      checkDeclTrieFinal_stores_defn hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    exact ⟨type', value', hann, hf⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hann, _, hf⟩ :=
      checkDeclTrieFinal_stores_thm hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    exact ⟨type', value', hann, hf⟩
  | opaqueDecl cv value =>
    intro hnt
    obtain ⟨type', hann, _, hf⟩ :=
      checkDeclTrieFinal_stores_opaque hinv hwfT hag hnla hcaps hwf hrc hnop hprim hnt hcheck
    exact ⟨type', hann, hf⟩
  | axiomDecl cv =>
    intro hnt hnq hns
    obtain ⟨type', hann, _, hf⟩ :=
      checkDeclTrieFinal_stores_axiom hinv hwfT hag hnla hcaps hwf hrc hnop hprim hnt hnq hns hcheck
    exact ⟨type', hann, hf⟩
  | basisDecl _ | indDecl _ _ | quotDecl _ _ => trivial

/-! ## Section 3: Per-Leaf Conditional Soundness for `execInterleavedFinalLoop` & `runInterleaved` -/

/-- Declaration-by-declaration schedule construction for `checkDeclsTrieFinalLoop`, using only
syntactic invariants on the leaf (`StoreInv`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) and extending the glued environment `X` to `X'` via `DeclsGlueFrom`
(propagating `DeclKeptIn` into both `envLeaf'` and `X'`). -/
theorem checkDeclsTrieFinalLoop_leafSchedule {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ds : List (Declaration .anon)}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hglue : DeclsGlueFrom fuel pre ev ctx limit envLeaf X ds X')
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hM : EnvModelT V .verified X)
    (hx : EnvExtThmBlind envLeaf X)
    (h : checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf')) :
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
    LeafScheduleFrom envLeaf X envLeaf' X' ∧
    (∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hglue generalizing ctx' limit' envLeaf' with
  | nil ctx limit envLeaf X =>
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hprim,
      EnvExt.refl X, hM, hx, .refl, fun _ hm => nomatch hm⟩
  | @consFresh ctx ctx1 limit limit1 envLeaf env1 X X1 X2 d rest hchk hnlm hfresh hfreshInd
      hfreshPt hX1 hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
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
    have hlstep1 : LeafStep envLeaf X env1 X1 :=
      .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
        hnlm hfresh hfreshInd hfreshPt hX1
    obtain ⟨hXX1, hM1, hx1⟩ := leafStep_envModelT hlstep1 hM hx
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprim2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprim2, hXX1.trans hX12, hM2, hx2,
      LeafScheduleFrom.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => hsched2.find?_mono hf)
      exact ⟨hkEnd, hkEnd.to_glued hx2⟩
    · exact hkeptRest d' hmem
  | @consIdemp ctx ctx1 limit limit1 envLeaf env1 X X2 d rest added hchk hadded hcoh hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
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
    have hlstep1 : LeafStep envLeaf X env1 X :=
      .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk hadded hcoh
    obtain ⟨hXX1, hM1, hx1⟩ := leafStep_envModelT hlstep1 hM hx
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprim2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprim2, hXX1.trans hX12, hM2, hx2,
      LeafScheduleFrom.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => hsched2.find?_mono hf)
      exact ⟨hkEnd, hkEnd.to_glued hx2⟩
    · exact hkeptRest d' hmem

/-- **Core interleaved executor conditional soundness (`execInterleavedFinalLoop`)** for
arbitrary primitive configuration `ctx.prim` (works identically for validator 4/11
`primEnableForPlan` and validator 3/10 `PrimEnable.none`), driven by execution-coupled
`InterleavedStepsGlue` and propagating `DeclKeptIn` for every checked owned declaration. -/
theorem execInterleavedFinalLoop_leafSchedule {V : Type w} [SetTheory V]
    {ev : Evidences .anon} {steps : List InterleavedStep}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hglue : InterleavedStepsGlue ev ctx limit envLeaf X steps X')
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hM : EnvModelT V .verified X)
    (hx : EnvExtThmBlind envLeaf X)
    (h : execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', envLeaf')) :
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
    LeafScheduleFrom envLeaf X envLeaf' X' ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hglue generalizing ctx' limit' envLeaf' with
  | nil ctx limit envLeaf X =>
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, EnvExt.refl X, hM, hx, .refl,
      fun _ _ hm => nomatch hm⟩
  | @assumed ctx ctx1 limit limit1 envLeaf env1 X X2 cis rest hadv hbatch hrest ih =>
    unfold execInterleavedFinalLoop at h
    dsimp only at h
    rw [hadv] at h
    obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
      advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
    have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
    have hx1 : EnvExtThmBlind env1 X :=
      henv1 ▸ installIdempSpec_preserves_envExtThmBlind hx hbatch.coh
    have hS1 : StoreInv env1 :=
      henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM) hx hbatch.coh
        (henv1 ▸ hrc1) hbatch.resolves hbatch.projHeads
    have hnop1 : NatOpGuardInv env1 :=
      henv1 ▸ natOpGuardInv_installIdempSpec hnop hbatch.natOps
    have hprim1 : PrimEnableValidND ctx1.prim env1 :=
      hp1.symm ▸ henv1 ▸ hbatch.primValid hprim
    have hlstep1 : LeafStep envLeaf X env1 X :=
      .assumed hinv hag hcaps hrc hadv hbatch.coh
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hX12, hM2, hx2,
      LeafScheduleFrom.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro ds0 eff0 hm
    rcases List.mem_cons.mp hm with hEq | hmem
    · cases hEq
    · exact hkeptRest ds0 eff0 hmem
  | @owned ctx ctx1 limit limit1 envLeaf env1 X X1 X2 ds effPre rest hchk hdsGlue hrest ih =>
    unfold execInterleavedFinalLoop at h
    dsimp only at h
    rw [hchk] at h
    obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprim1, hXX1, hM1, hx1, hsched1, hkept1⟩ :=
      checkDeclsTrieFinalLoop_leafSchedule hdsGlue hinv hwfT hag hnlaLim1 hcaps hS hrc hnop hprim
        hM hx hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hXX1.trans hX12, hM2, hx2, hsched1.trans hsched2, ?_⟩
    intro ds0 eff0 hm
    rcases List.mem_cons.mp hm with hEq | hmem
    · cases hEq
      intro d hd
      have hkEnd : DeclKeptIn envLeaf' d :=
        (hkept1 d hd).1.mono_find (fun hf => hsched2.find?_mono hf)
      exact ⟨hkEnd, hkEnd.to_glued hx2⟩
    · exact hkeptRest ds0 eff0 hmem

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

/-- **Per-leaf conditional soundness with kept-in extraction for `ClaimVerify.runInterleavedWith`**:
returns the planned `(planned, steps)` together with `X'`, `EnvExt X X'`, `EnvModelT V .verified X'`,
`EnvExtThmBlind res.2 X'`, exact final-trie agreement, `LeafScheduleFrom`, AND `DeclKeptIn` for
every declaration in every `.owned ds effPre ∈ steps`! -/
theorem runInterleavedWith_conditional_sound_keptIn (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt hashWordsFn st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (h : runInterleavedWith allowNativePrims rt hashWordsFn st = some res) :
    ∃ planned steps X',
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) ∧
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' ∧
      (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
        ∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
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
    have hLeafP : InterleavedLeafCoherent rt hashWordsFn st X p := by
      cases allowNativePrims <;> exact hLeaf planned steps hplan
    obtain ⟨X', hStepsGlue⟩ := hLeafP planned steps hplan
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
        have hExt0 : EnvExtThmBlind Env.empty X := EnvExtThmBlind.of_envExt (envExt_empty X)
        obtain ⟨ht', _, _, hag', _, _, hfa', hXX', hM', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_leafSchedule hStepsGlue hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (PrimEnableValidND.empty p) hM hExt0 hexec
        refine ⟨planned, steps, X', rfl, hXX', hM', hx', ht'.symm ▸ hinv, hfa', ?_, hsched, hkept⟩
        intro k
        rw [ht']
        exact finalFind?_eq_env_find?_of_bound hag' hlimEq k

/-- **Per-leaf conditional soundness directly for `ClaimVerify.runInterleavedWith`** (`S1`, `A1`, `A2`):
Given a glued environment `X` satisfying `EnvModelT V .verified X` and non-vacuous per-leaf coherence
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
      InterleavedLeafCoherent rt hashWordsFn st X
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
  obtain ⟨_, _, X', _, hXX', hM', hx', hinv', hfa', hfind', hsched, _⟩ :=
    runInterleavedWith_conditional_sound_keptIn V hM hLeaf h
  exact ⟨X', hXX', hM', hx', hinv', hfa', hfind', hsched⟩

/-- **Per-leaf conditional soundness directly for `ClaimVerify.runInterleaved`** (`S1`, `A1`, `A2`):
`allowNativePrims = true` specialization of `runInterleavedWith_conditional_sound`. -/
theorem runInterleaved_conditional_sound (V : Type w) [SetTheory V]
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt hashWordsFn st X (primEnableForPlan (mkFinalTrie planned) steps))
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

/-- **Self-contained leaf gluing with kept-in extraction (`runCertifiedKernelTrie`)**:
extends any glued environment `X` with `EnvModelT V .verified X` across a self-contained leaf
(`claimStoreFrontier = none`) via `SelfContainedLeafCoherent`, yielding `LeafScheduleFrom`
and `DeclKeptIn` for every `d ∈ ds` in both `res.2` and `X'`. -/
theorem runCertifiedKernelTrie_leafSchedule_keptIn (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hCoh : SelfContainedLeafCoherent pre ev ds X)
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' ∧
      (∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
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
          obtain ⟨X', hdsGlue⟩ := hCoh planned hplan
          obtain ⟨ht', _, _, hag', hcaps', _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule hdsGlue hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
              (PrimEnableValidND.none Env.empty) hM hExt0 hl
          have hfa' : FinalEnvAgree env' ctx' :=
            FinalEnvAgree.of_caps (ht'.symm ▸ hinv) (ht'.symm ▸ hag') (ht'.symm ▸ hnlaEnd) hcaps'
          refine ⟨X', hXX', hM', hx', ht'.symm ▸ hinv, hfa', ?_, hsched, hkept⟩
          intro k
          rw [ht']
          exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        · simp only [hlim] at hchk
          exact nomatch hchk

/-- **Self-contained leaf gluing (`runCertifiedKernelTrie`)**: extends any glued environment
`X` with `EnvModelT V .verified X` across a self-contained leaf (`claimStoreFrontier = none`,
e.g. a self-contained `Check` / `CheckEnv` shard) via `LeafScheduleFrom`. -/
theorem runCertifiedKernelTrie_leafSchedule (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hCoh : SelfContainedLeafCoherent pre ev ds X)
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' := by
  obtain ⟨X', hXX', hM', hx', hinv', hfa', hfind', hsched, _⟩ :=
    runCertifiedKernelTrie_leafSchedule_keptIn V hM hCoh h
  exact ⟨X', hXX', hM', hx', hinv', hfa', hfind', hsched⟩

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

/-- **Headline per-leaf conditional soundness with seed coverage & kept-in extraction
(`runInterleavedWith` + `seedsStored`)**: returns `(planned, steps, X')` with `EnvExt X X'`,
`EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`, every seed `s ∈ seeds` stored in `X'`,
`LeafScheduleFrom`, AND `DeclKeptIn` for every checked owned declaration in `steps`! -/
theorem runInterleavedWith_conditional_sound_with_seeds_keptIn (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt blake3PureWords st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (hRun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
    (hSeeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
    ∃ planned steps X',
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
        some (planned, steps) ∧
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      (∀ s ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' s) ∧
      LeafScheduleFrom Env.empty X res.2 X' ∧
      (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
        ∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
  obtain ⟨planned, steps, X', hplan, hXX', hM', hx', _, _, hFindEq, hsched, hkept⟩ :=
    runInterleavedWith_conditional_sound_keptIn V hM hLeaf hRun
  exact ⟨planned, steps, X', hplan, hXX', hM', hx',
    seedsStored_to_glued hFindEq hx' hSeeds, hsched, hkept⟩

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
      InterleavedLeafCoherent rt blake3PureWords st X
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
  obtain ⟨_, _, X', _, hXX', hM', hx', hcov, hsched, _⟩ :=
    runInterleavedWith_conditional_sound_with_seeds_keptIn V hM hLeaf hRun hSeeds
  exact ⟨X', hXX', hM', hx', hcov, hsched⟩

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
      InterleavedLeafCoherent rt blake3PureWords st X (primEnableForPlan (mkFinalTrie planned) steps))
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

/-! ### Wired Section-5 Builder Coherence Dispatch (`A6`)

Completes the remaining singleton/projection arms (`.defn`, `.axio`, `.dPrj` opaque, nil)
and wires Section 5's builder theorems directly into `stepAssumedAt_coherent_of_builders`
and `assumedBatchCoherent_of_singleton`. -/

/-- **Kind 1 (`buildAssumedSingletonCis` on a definition `d.kind = .defn`)**:
handles both the direct `[.defnInfo cv valA hint]` branch and the `tryProjRewriteDefn` +
optional `punitK` branch. -/
theorem buildAssumedSingletonCis_defn_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {d : WDef} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hinfo : lc.c.info = .defn d) (hkind : d.kind = .defn)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie = some cis)
    (hOwn : ∀ tyA valA,
      cis = [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
              valA (hintOfTag lc.hintTag)] →
      X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
              valA (hintOfTag lc.hintTag)))
    (hOwnPU : ∀ tyA valA,
      cis = listAppendConstInfo BasisKind.punitK.declsA
              [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                valA (hintOfTag lc.hintTag)] →
      CoherentAssumed env X cis) :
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
    cases hty : finalizeAssumedExpr trie _ with
    | none => rw [hty] at hb; exact nomatch hb
    | some tyA =>
      rw [hty] at hb; dsimp only at hb
      have hsingle : ∀ valA,
          cis = [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                  valA (hintOfTag lc.hintTag)] →
          CoherentAssumed env X cis := by
        intro valA hcis
        have hX := hOwn tyA valA hcis
        subst hcis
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
          subst hci; exact hNotPt T
      split at hb
      · cases hfv : finalizeAssumedExpr _ _ with
        | none => rw [hfv] at hb; exact nomatch hb
        | some valA =>
          rw [hfv] at hb; dsimp only at hb
          cases hpu : (indexedFind? trie 0 punitName).isNone with
          | true =>
            rw [hpu] at hb; cases hb
            exact hOwnPU tyA valA rfl
          | false =>
            rw [hpu] at hb; cases hb
            exact hsingle valA rfl
      · cases hfv : finalizeAssumedExpr trie _ with
        | none => rw [hfv] at hb; exact nomatch hb
        | some valA =>
          rw [hfv] at hb; cases hb
          exact hsingle valA rfl

/-- **Kind 1 (`buildAssumedSingletonCis` on an axiom `lc.c.info = .axio a`)**:
handles `isQuotSoundKey` (`BasisKind.quotK.declsA`), already-present (`[]`), and standard
`[.axiomInfo cv]`. -/
theorem buildAssumedSingletonCis_axio_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {a : WAxiom} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hinfo : lc.c.info = .axio a)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie = some cis)
    (hQuot : isQuotSoundKey (keyOfAddrWith rt st.modelKeys addr) = true →
      CoherentAssumed env X BasisKind.quotK.declsA)
    (hOwn : ∀ tyA,
      cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩] →
      X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedSingletonCis at hb
  dsimp only at hb
  rw [hinfo] at hb; dsimp only at hb
  cases hqs : isQuotSoundKey (keyOfAddrWith rt st.modelKeys addr) with
  | true =>
    rw [hqs] at hb; cases hb
    exact hQuot hqs
  | false =>
    rw [hqs] at hb; dsimp only at hb
    cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
    | some _ =>
      rw [hlk] at hb; cases hb
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | none =>
      rw [hlk] at hb; dsimp only at hb
      cases hty : finalizeAssumedExpr trie _ with
      | none => rw [hty] at hb; exact nomatch hb
      | some tyA =>
        rw [hty] at hb; cases hb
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
          subst hci; exact hNotPt T

/-- **Kind 1 (`buildAssumedOneMutsDefnCis` on a mutual opaque projection)**:
produces either `[]` or `[.axiomInfo cv]`, matching `checkOpaqueValFinal` verbatim. -/
theorem buildAssumedOneMutsDefnCis_opaq_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr blockAddr : DigestWords} {lc blkLC : LoadedConst} {idx : Nat}
    {ms : List WMutConst} {d : WDef} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hblk : constTrieLookup st.consts blockAddr = some blkLC)
    (hmuts : blkLC.c.info = .muts ms) (hnth : nthMutConst? idx ms = some (.defn d))
    (hkind : d.kind = .opaq)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blockAddr trie = some cis)
    (hOwn : ∀ tyA, cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩] →
      X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩)) :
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
            subst hci; exact hNotPt T

/-- Empty assumed batches (`[]`, e.g. `.cPrj`, `.iPrj`, already-emitted `.muts`) satisfy
`CoherentAssumed` unconditionally. -/
theorem stepAssumedAt_nil_coherent (env X : Env .anon) :
    CoherentAssumed env X [] where
  coherent := fun _ h => nomatch h
  tablesMatch := fun _ h => nomatch h
  noBackTable := fun _ h => nomatch h

/-- **Unified `stepAssumedAt` builder-coherence dispatcher (`A6`)**:
actually wires Section 5's `buildAssumedSingletonCis_{defn,thm,opaq,axio}_coherent`,
`buildAssumedSingletonCis_quot_eq`, `buildAssumedOneMutsDefnCis_{thm,opaq}_coherent`,
`buildAssumedStandaloneRecCis_coherent`, and `stepAssumedAt_nil_coherent` directly into
`stepAssumedAt`, producing `CoherentAssumed env X cis` whenever the owning environment `X`
holds the matching checked constant(s). -/
theorem stepAssumedAt_coherent_of_builders
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {emitted emitted' : AddrNatTrie} {addr : DigestWords} {trie : FinalTrie .anon}
    {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie = some (emitted', cis))
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hDefn : ∀ lc d, constTrieLookup st.consts addr = some lc → lc.c.info = .defn d →
      d.kind = .defn →
      (∀ tyA valA,
        cis = [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                valA (hintOfTag lc.hintTag)] →
        X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                valA (hintOfTag lc.hintTag))) ∧
      (∀ tyA valA,
        cis = listAppendConstInfo BasisKind.punitK.declsA
                [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                  valA (hintOfTag lc.hintTag)] →
        CoherentAssumed env X cis))
    (hThm : ∀ lc d, constTrieLookup st.consts addr = some lc → lc.c.info = .defn d →
      d.kind = .thm →
      ∀ tyA, cis = [.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ (.sort .zero)] →
        ∃ jv, X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv))
    (hOpaq : ∀ lc d, constTrieLookup st.consts addr = some lc → lc.c.info = .defn d →
      d.kind = .opaq →
      ∀ tyA, cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩] →
        X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩))
    (hAxio : ∀ lc a, constTrieLookup st.consts addr = some lc → lc.c.info = .axio a →
      (isQuotSoundKey (keyOfAddrWith rt st.modelKeys addr) = true →
        CoherentAssumed env X BasisKind.quotK.declsA) ∧
      (∀ tyA, cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩] →
        X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩)))
    (hQuot : ∀ lc q, constTrieLookup st.consts addr = some lc → lc.c.info = .quot q →
      CoherentAssumed env X BasisKind.quotK.declsA)
    (hRecr : ∀ lc r, constTrieLookup st.consts addr = some lc → lc.c.info = .recr r →
      ∀ cvR mI rP kRules, cis = [.recInfo cvR mI rP kRules] →
        X.find? cvR.name = some (.recInfo cvR mI rP kRules))
    (hDPrj : ∀ lc idx blk blkLC ms d, constTrieLookup st.consts addr = some lc →
      lc.c.info = .dPrj idx blk →
      constTrieLookup st.consts blk = some blkLC →
      blkLC.c.info = .muts ms →
      nthMutConst? idx ms = some (.defn d) →
      (d.kind = .thm → ∀ tyA,
        cis = [.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ (.sort .zero)] →
        ∃ jv, X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.thmInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩ jv)) ∧
      (d.kind = .opaq → ∀ tyA,
        cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩] →
        X.find? (keyOfAddrWith rt st.modelKeys addr) =
          some (.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩)) ∧
      (d.kind = .defn → CoherentAssumed env X cis))
    (hOther : ∀ lc, constTrieLookup st.consts addr = some lc →
      ((∃ idx blk, lc.c.info = .rPrj idx blk) ∨ (∃ ms, lc.c.info = .muts ms ∧ addrSetContains emitted addr = false)) →
      CoherentAssumed env X cis) :
    CoherentAssumed env X cis := by
  unfold stepAssumedAt at hstep
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at hstep; exact nomatch hstep
  | some lc =>
    rw [hlk] at hstep; dsimp only at hstep
    cases hbad : (addrIsInertRole rt addr || wConstIsUnsafe lc.c) with
    | true => rw [hbad] at hstep; exact nomatch hstep
    | false =>
      rw [hbad] at hstep; dsimp only at hstep
      have hres : ∀ p : AddrNatTrie × List (ConstantInfo .anon),
          (match anyCiNeverInstalled p.2 with
           | true => none
           | false => some p) = some (emitted', cis) → p.2 = cis := by
        intro p hp
        cases hni : anyCiNeverInstalled p.2 with
        | true => rw [hni] at hp; exact nomatch hp
        | false => rw [hni] at hp; exact congrArg Prod.snd (Option.some.inj hp)
      cases hinfo : lc.c.info with
      | defn d =>
        rw [hinfo] at hstep; dsimp only at hstep
        cases hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
          cases hk : d.kind with
          | defn =>
            obtain ⟨hO, hPU⟩ := hDefn lc d hlk hinfo hk
            exact buildAssumedSingletonCis_defn_coherent hinfo hk hNotPt hb hO hPU
          | thm =>
            exact buildAssumedSingletonCis_thm_coherent hinfo hk hNotPt hb (hThm lc d hlk hinfo hk)
          | opaq =>
            exact buildAssumedSingletonCis_opaq_coherent hinfo hk hNotPt hb (hOpaq lc d hlk hinfo hk)
      | axio a =>
        rw [hinfo] at hstep; dsimp only at hstep
        cases hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
          obtain ⟨hQ, hO⟩ := hAxio lc a hlk hinfo
          exact buildAssumedSingletonCis_axio_coherent hinfo hNotPt hb hQ hO
      | quot q =>
        rw [hinfo] at hstep; dsimp only at hstep
        have hqEq := buildAssumedSingletonCis_quot_eq (rt := rt) (hashWordsFn := hashWordsFn)
          (st := st) (addr := addr) (trie := trie) hinfo
        rw [hqEq] at hstep; dsimp only at hstep
        have hEq := hres (emitted, BasisKind.quotK.declsA) hstep; dsimp only at hEq; subst hEq
        exact hQuot lc q hlk hinfo
      | recr r =>
        rw [hinfo] at hstep; dsimp only at hstep
        cases hb : buildAssumedStandaloneRecCis rt hashWordsFn st addr lc.c r trie with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
          exact buildAssumedStandaloneRecCis_coherent hNotPt hb (hRecr lc r hlk hinfo)
      | dPrj idx blk =>
        rw [hinfo] at hstep; dsimp only at hstep
        cases hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blk trie with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
          have hbUn := hb
          unfold buildAssumedOneMutsDefnCis at hbUn
          dsimp only at hbUn
          cases hlkT : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
          | some _ =>
            rw [hlkT] at hbUn; cases hbUn
            exact stepAssumedAt_nil_coherent env X
          | none =>
            rw [hlkT] at hbUn; dsimp only at hbUn
            cases hblk : constTrieLookup st.consts blk with
            | none => rw [hblk] at hbUn; exact nomatch hbUn
            | some blkLC =>
              rw [hblk] at hbUn; dsimp only at hbUn
              cases huns : wConstIsUnsafe blkLC.c with
              | true => rw [huns] at hbUn; exact nomatch hbUn
              | false =>
                rw [huns] at hbUn; dsimp only at hbUn
                cases hmuts : blkLC.c.info with
                | muts ms =>
                  rw [hmuts] at hbUn; dsimp only at hbUn
                  cases hnth : nthMutConst? idx ms with
                  | some mc =>
                    rw [hnth] at hbUn
                    cases mc with
                    | defn d =>
                      obtain ⟨hDT, hDO, hDD⟩ := hDPrj lc idx blk blkLC ms d hlk hinfo hblk hmuts hnth
                      cases hk : d.kind with
                      | thm =>
                        exact buildAssumedOneMutsDefnCis_thm_coherent hblk hmuts hnth hk hNotPt hb (hDT hk)
                      | opaq =>
                        exact buildAssumedOneMutsDefnCis_opaq_coherent hblk hmuts hnth hk hNotPt hb (hDO hk)
                      | defn => exact hDD hk
                    | indc _ | recr _ => exact nomatch hbUn
                  | none => rw [hnth] at hbUn; exact nomatch hbUn
                | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
                  rw [hmuts] at hbUn; exact nomatch hbUn
      | cPrj _ _ _ | iPrj _ _ =>
        rw [hinfo] at hstep; dsimp only at hstep
        have hEq := hres (emitted, []) hstep; dsimp only at hEq; subst hEq
        exact stepAssumedAt_nil_coherent env X
      | rPrj idx blk =>
        exact hOther lc hlk (Or.inl ⟨idx, blk, hinfo⟩)
      | muts ms =>
        rw [hinfo] at hstep; dsimp only at hstep
        cases hem : addrSetContains emitted addr with
        | true =>
          rw [hem] at hstep; dsimp only at hstep
          have hEq := hres (emitted, []) hstep; dsimp only at hEq; subst hEq
          exact stepAssumedAt_nil_coherent env X
        | false =>
          exact hOther lc hlk (Or.inr ⟨ms, hinfo, hem⟩)

/-- Construct `AssumedBatchCoherent envLeaf X PrimEnable.none [ci]` directly from a wired
`CoherentAssumed` proof and syntactic resolution/non-proj/non-natOp guards. -/
theorem assumedBatchCoherent_of_singleton {envLeaf X : Env .anon} {ci : ConstantInfo .anon}
    (hcoh : CoherentAssumed envLeaf X [ci])
    (hres : ConstResolvesIn (installIdempSpec envLeaf [ci]) ci)
    (hnotProj : ∀ tbl, ci ≠ .projInfo tbl)
    (hnotNat : ci.name ∉ natOpNames ∧ ci.name ∉ natDivModNames) :
    AssumedBatchCoherent envLeaf X PrimEnable.none [ci] where
  coh := hcoh
  resolves := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact hres
  projHeads := fun c hc tbl hEq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact absurd hEq (hnotProj tbl)
  natOps := fun c hc hnat _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    rcases hnat with h1 | h2
    · exact absurd h1 hnotNat.1
    · exact absurd h2 hnotNat.2
  primValid := fun _ => PrimEnableValidND.none _

/-- Construct `AssumedBatchCoherent envLeaf X prim [ci]` for **arbitrary** `prim : PrimEnable`
from a verified binding environment `envB` satisfying `Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals`
whenever `installIdempSpec envLeaf [ci]` extends `envB` theorem-blindly (`B2`). -/
theorem assumedBatchCoherent_of_singleton_prim {envB envLeaf X : Env .anon} {prim : PrimEnable}
    {ci : ConstantInfo .anon}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hExtB : EnvExtThmBlind envB (installIdempSpec envLeaf [ci]))
    (hcoh : CoherentAssumed envLeaf X [ci])
    (hres : ConstResolvesIn (installIdempSpec envLeaf [ci]) ci)
    (hnotProj : ∀ tbl, ci ≠ .projInfo tbl)
    (hnotNat : ci.name ∉ natOpNames ∧ ci.name ∉ natDivModNames) :
    AssumedBatchCoherent envLeaf X prim [ci] :=
  AssumedBatchCoherent.of_glued_binding hpe hExtB
    { coh := hcoh
      resolves := fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact hres
      projHeads := fun c hc tbl hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact absurd hEq (hnotProj tbl)
      natOps := fun c hc hnat _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        rcases hnat with h1 | h2
        · exact absurd h1 hnotNat.1
        · exact absurd h2 hnotNat.2 }

/-! ## Section 6: Concrete Fuel-Independent Non-Vacuity Witnesses (`A1`, `A2`, `§3.3`)

Proves that `SelfContainedLeafCoherent` and `InterleavedLeafCoherent` are constructively
inhabited (NOT vacuous!) on five real leaves:
1. Fresh owned definition (`d₁ : Type 0 := Prop`);
2. Fresh owned opaque (`o₁ : Type 0 := Prop`);
3. Fresh owned theorem (`t₁ : ∀ P : Prop, P → P := fun P h => h`);
4. Compositional leaf assuming `d₁` (wired via `stepAssumedAt_coherent_of_builders` +
   `buildAssumedSingletonCis_defn_coherent`!) and owning `d₄ : Type 0 := d₁`;
5. Idempotent re-check leaf re-checking `d₁` onto `X₁ = ⟨[witnessCi1]⟩` (`DeclsGlueFrom.consIdemp`).

All fuel reductions are proved symbolically for `f + 8` and instantiated via `omega`,
remaining immune to future increases of `claimKernelFuel` or `wExprDepthFuel`. -/

theorem claimKernelFuel_eq_add16 : ∃ fk, claimKernelFuel = fk + 16 :=
  ⟨claimKernelFuel - 16, by unfold claimKernelFuel; omega⟩

private theorem wExprDepthFuel_eq_add8 : ∃ fw, wExprDepthFuel = fw + 8 :=
  ⟨wExprDepthFuel - 8, by unfold wExprDepthFuel; omega⟩

private theorem list_append_eq_cons_self {α : Type} {added xs : List α} {x : α}
    (h : added ++ xs = x :: xs) : added = [x] := by
  cases added with
  | nil =>
    have hl := congrArg List.length h
    simp only [List.nil_append, List.length_cons] at hl
    omega
  | cons a rest =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    have hl := congrArg List.length hrest
    simp only [List.length_append] at hl
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl

private theorem convertRootSlotCtx_sort_eq (rctx : RootConvCtx) (rootIdx uIdx : Nat) (u : Level)
    (hnb : lookupBinderTree rctx.rootTree rootIdx 0 = none)
    (hu : idxLevelLookup rctx.actx.conv.univsTree uIdx = some u) :
    convertRootSlotCtx rctx rootIdx (.sort uIdx) = .okPre (.sort u) := by
  obtain ⟨fw, hfw⟩ := wExprDepthFuel_eq_add8
  unfold convertRootSlotCtx
  rw [hnb, hfw]
  dsimp only [convPlainSlotFuel, convPlainSlotColdFuel]
  rw [hu]

private theorem convertRootSlotCtx_ref0_eq (rctx : RootConvCtx) (rootIdx : Nat) (k : Key .anon)
    (hnb : lookupBinderTree rctx.rootTree rootIdx 0 = none)
    (hk : idxKeyLookup rctx.actx.conv.refKeysTree 0 = some k) :
    convertRootSlotCtx rctx rootIdx (.ref 0 .nil) = .okPre (.const k []) := by
  obtain ⟨fw, hfw⟩ := wExprDepthFuel_eq_add8
  unfold convertRootSlotCtx
  rw [hnb, hfw]
  dsimp only [convPlainSlotFuel]
  rw [hk]
  rfl

def witnessAddr1 : DigestWords := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def witnessAddr2 : DigestWords := ⟨2, 0, 0, 0, 0, 0, 0, 0⟩
def witnessAddr3 : DigestWords := ⟨3, 0, 0, 0, 0, 0, 0, 0⟩
def witnessAddr4 : DigestWords := ⟨4, 0, 0, 0, 0, 0, 0, 0⟩

def witnessKey1 : Key .anon := .id (addressOfDigestWords witnessAddr1)
def witnessKey2 : Key .anon := .id (addressOfDigestWords witnessAddr2)
def witnessKey3 : Key .anon := .id (addressOfDigestWords witnessAddr3)
def witnessKey4 : Key .anon := .id (addressOfDigestWords witnessAddr4)

def witnessWConst1 : WConstant :=
  { info := .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0))
    sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }

def witnessWConst2 : WConstant :=
  { info := .defn (WDef.mk .opaq .safe 0 0 (.sort 1) (.sort 0))
    sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }

def witnessWConst3 : WConstant :=
  { info := .defn (WDef.mk .thm .safe 0 0
      (.all (.sort 0) (.all (.var 0) (.var 1)))
      (.lam (.sort 0) (.lam (.var 0) (.var 0))))
    sharing := [], refs := [], univs := [.zero],
    binders := [
      { shared := false, index := 0, variant := 0, nodes := [.zero 0, .zero 0] },
      { shared := false, index := 1, variant := 0, nodes := [.zero 0, .zero 0] }
    ] }

def witnessWConst4 : WConstant :=
  { info := .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.ref 0 .nil))
    sharing := [], refs := [witnessAddr1], univs := [.zero, .succ .zero], binders := [] }

def witnessDecl1 : Declaration .anon :=
  .defnDecl ⟨witnessKey1, [], .sort (.succ .zero)⟩ (.sort .zero) .opaque

def witnessCi1 : ConstantInfo .anon :=
  .defnInfo ⟨witnessKey1, [], .sort (.succ .zero)⟩ (.sort .zero) .opaque

def witnessDecl2 : Declaration .anon :=
  .opaqueDecl ⟨witnessKey2, [], .sort (.succ .zero)⟩ (.sort .zero)

def witnessCi2 : ConstantInfo .anon :=
  .axiomInfo ⟨witnessKey2, [], .sort (.succ .zero)⟩

def witnessThmTy : Expr .anon :=
  .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1) BinderMeta.leanAlways) BinderMeta.leanAlways

def witnessThmVal : Expr .anon :=
  .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0) BinderMeta.leanAlways) BinderMeta.leanAlways

def witnessDecl3 : Declaration .anon :=
  .thmDecl ⟨witnessKey3, [], witnessThmTy⟩ witnessThmVal

def witnessCi3 : ConstantInfo .anon :=
  .thmInfo ⟨witnessKey3, [], witnessThmTy⟩ witnessThmVal

def witnessDecl4 : Declaration .anon :=
  .defnDecl ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque

def witnessCi4 : ConstantInfo .anon :=
  .defnInfo ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque

def witnessStDefn : LoadedEnv :=
  { (default : LoadedEnv) with
    consts := constTrieInsert .empty witnessAddr1 { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 }
    order := [witnessAddr1] }

def witnessStOpaq : LoadedEnv :=
  { (default : LoadedEnv) with
    consts := constTrieInsert .empty witnessAddr2 { addr := witnessAddr2, c := witnessWConst2, hintTag := 0 }
    order := [witnessAddr2] }

def witnessStThm : LoadedEnv :=
  { (default : LoadedEnv) with
    consts := constTrieInsert .empty witnessAddr3 { addr := witnessAddr3, c := witnessWConst3, hintTag := 0 }
    order := [witnessAddr3] }

def witnessStAssumedAndOwned : LoadedEnv :=
  { (default : LoadedEnv) with
    consts := constTrieInsert
      (constTrieInsert .empty witnessAddr1 { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 })
      witnessAddr4 { addr := witnessAddr4, c := witnessWConst4, hintTag := 0 }
    order := [witnessAddr1, witnessAddr4]
    assumedSet := addrSetInsert .empty witnessAddr1 }

private theorem wSingleton_witness1 :
    wSingletonToDeclPreWith default .empty witnessAddr1 witnessWConst1 .opaque .empty =
      some (witnessDecl1, true) := by
  unfold wSingletonToDeclPreWith
  dsimp only [witnessWConst1]
  rw [convertRootSlotCtx_sort_eq _ 0 1 (.succ .zero) rfl rfl]
  rw [convertRootSlotCtx_sort_eq _ 1 0 .zero rfl rfl]
  rfl

private theorem wSingleton_witness2 :
    wSingletonToDeclPreWith default .empty witnessAddr2 witnessWConst2 .opaque .empty =
      some (witnessDecl2, true) := by
  unfold wSingletonToDeclPreWith
  dsimp only [witnessWConst2]
  rw [convertRootSlotCtx_sort_eq _ 0 1 (.succ .zero) rfl rfl]
  rw [convertRootSlotCtx_sort_eq _ 1 0 .zero rfl rfl]
  rfl

private theorem wSingleton_witness3 :
    wSingletonToDeclPreWith default .empty witnessAddr3 witnessWConst3 .opaque .empty =
      some (witnessDecl3, true) := by
  obtain ⟨fw, hfw⟩ := wExprDepthFuel_eq_add8
  unfold wSingletonToDeclPreWith
  dsimp only [witnessWConst3]
  have ht : ∀ rctx : RootConvCtx,
      lookupBinderTree rctx.rootTree 0 0 = some [.zero 0, .zero 0] →
      idxLevelLookup rctx.actx.conv.univsTree 0 = some .zero →
      convertRootSlotCtx rctx 0 (.all (.sort 0) (.all (.var 0) (.var 1))) = .okPre witnessThmTy := by
    intro rctx hlb hu
    unfold convertRootSlotCtx
    rw [hlb, hfw]
    dsimp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel, wBinderNodeToMetaWith?]
    rw [hu]
    rfl
  have hv : ∀ rctx : RootConvCtx,
      lookupBinderTree rctx.rootTree 1 0 = some [.zero 0, .zero 0] →
      idxLevelLookup rctx.actx.conv.univsTree 0 = some .zero →
      convertRootSlotCtx rctx 1 (.lam (.sort 0) (.lam (.var 0) (.var 0))) = .okPre witnessThmVal := by
    intro rctx hlb hu
    unfold convertRootSlotCtx
    rw [hlb, hfw]
    dsimp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel, wBinderNodeToMetaWith?]
    rw [hu]
    rfl
  rw [ht _ rfl rfl, hv _ rfl rfl]
  rfl

private theorem wSingleton_witness4 :
    wSingletonToDeclPreWith default .empty witnessAddr4 witnessWConst4 .opaque .empty =
      some (witnessDecl4, true) := by
  unfold wSingletonToDeclPreWith
  dsimp only [witnessWConst4]
  rw [convertRootSlotCtx_sort_eq _ 0 1 (.succ .zero) rfl rfl]
  rw [convertRootSlotCtx_ref0_eq _ 1 witnessKey1 rfl rfl]
  rfl

private theorem buildAssumed_witness1 (trie : FinalTrie .anon)
    (hnone : indexedFind? trie 0 witnessKey1 = none) :
    buildAssumedSingletonCis default blake3PureWords witnessStAssumedAndOwned witnessAddr1
      { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } trie =
      some [witnessCi1] := by
  unfold buildAssumedSingletonCis
  dsimp only [witnessWConst1, witnessStAssumedAndOwned]
  have hkey : keyOfAddrWith default (default : LoadedEnv).modelKeys witnessAddr1 = witnessKey1 := rfl
  rw [hkey, hnone]
  dsimp only
  rw [convertRootSlotCtx_sort_eq _ 0 1 (.succ .zero) rfl rfl]
  rw [convertRootSlotCtx_sort_eq _ 1 0 .zero rfl rfl]
  rfl

theorem plan_witnessDefn :
    planInterleavedLoop default blake3PureWords witnessStDefn true .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] witnessStDefn.order =
      some ([witnessCi1], [.owned [witnessDecl1] true]) := by
  have hord : witnessStDefn.order = [witnessAddr1] := rfl
  rw [hord]
  unfold planInterleavedLoop
  have his : isAssumedStepNode blake3PureWords witnessStDefn witnessAddr1 = false := rfl
  have hbuild : buildOwnedDeclsAt default blake3PureWords witnessStDefn .empty witnessAddr1 KeyTrie.empty =
      some (.empty, [witnessDecl1], true) := by
    unfold buildOwnedDeclsAt
    have hlk : constTrieLookup witnessStDefn.consts witnessAddr1 =
        some { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } := rfl
    rw [hlk]
    dsimp only [hintOfTag]
    have hinfo : witnessWConst1.info = .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0)) := rfl
    have hmk : witnessStDefn.modelKeys = .empty := rfl
    have hbl : witnessStDefn.blobs = .empty := rfl
    rw [hinfo, hmk, hbl]
    dsimp only
    rw [wSingleton_witness1]
    rfl
  rw [his]; dsimp only
  rw [hbuild]
  rfl

private theorem plan_witnessOpaq :
    planInterleavedLoop default blake3PureWords witnessStOpaq true .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] witnessStOpaq.order =
      some ([witnessCi2], [.owned [witnessDecl2] true]) := by
  have hord : witnessStOpaq.order = [witnessAddr2] := rfl
  rw [hord]
  unfold planInterleavedLoop
  have his : isAssumedStepNode blake3PureWords witnessStOpaq witnessAddr2 = false := rfl
  have hbuild : buildOwnedDeclsAt default blake3PureWords witnessStOpaq .empty witnessAddr2 KeyTrie.empty =
      some (.empty, [witnessDecl2], true) := by
    unfold buildOwnedDeclsAt
    have hlk : constTrieLookup witnessStOpaq.consts witnessAddr2 =
        some { addr := witnessAddr2, c := witnessWConst2, hintTag := 0 } := rfl
    rw [hlk]
    dsimp only [hintOfTag]
    have hinfo : witnessWConst2.info = .defn (WDef.mk .opaq .safe 0 0 (.sort 1) (.sort 0)) := rfl
    have hmk : witnessStOpaq.modelKeys = .empty := rfl
    have hbl : witnessStOpaq.blobs = .empty := rfl
    rw [hinfo, hmk, hbl]
    dsimp only
    rw [wSingleton_witness2]
    rfl
  rw [his]; dsimp only
  rw [hbuild]
  rfl

private theorem plan_witnessThm :
    planInterleavedLoop default blake3PureWords witnessStThm true .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] witnessStThm.order =
      some ([witnessCi3], [.owned [witnessDecl3] true]) := by
  have hord : witnessStThm.order = [witnessAddr3] := rfl
  rw [hord]
  unfold planInterleavedLoop
  have his : isAssumedStepNode blake3PureWords witnessStThm witnessAddr3 = false := rfl
  have hbuild : buildOwnedDeclsAt default blake3PureWords witnessStThm .empty witnessAddr3 KeyTrie.empty =
      some (.empty, [witnessDecl3], true) := by
    unfold buildOwnedDeclsAt
    have hlk : constTrieLookup witnessStThm.consts witnessAddr3 =
        some { addr := witnessAddr3, c := witnessWConst3, hintTag := 0 } := rfl
    rw [hlk]
    dsimp only [hintOfTag]
    have hinfo : witnessWConst3.info = .defn (WDef.mk .thm .safe 0 0
        (.all (.sort 0) (.all (.var 0) (.var 1)))
        (.lam (.sort 0) (.lam (.var 0) (.var 0)))) := rfl
    have hmk : witnessStThm.modelKeys = .empty := rfl
    have hbl : witnessStThm.blobs = .empty := rfl
    rw [hinfo, hmk, hbl]
    dsimp only
    rw [wSingleton_witness3]
    rfl
  rw [his]; dsimp only
  rw [hbuild]
  rfl

private theorem stepAssumed_witness1 :
    stepAssumedAt default blake3PureWords witnessStAssumedAndOwned .empty witnessAddr1 KeyTrie.empty =
      some (.empty, [witnessCi1]) := by
  unfold stepAssumedAt
  have hlk : constTrieLookup witnessStAssumedAndOwned.consts witnessAddr1 =
      some { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } := rfl
  rw [hlk]; dsimp only
  have hbad : (addrIsInertRole default witnessAddr1 || wConstIsUnsafe witnessWConst1) = false := rfl
  have hinfo : witnessWConst1.info = .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0)) := rfl
  rw [hbad, hinfo]; dsimp only
  rw [buildAssumed_witness1 KeyTrie.empty rfl]
  rfl

theorem plan_witnessAssumedAndOwned :
    planInterleavedLoop default blake3PureWords witnessStAssumedAndOwned true .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] witnessStAssumedAndOwned.order =
      some ([witnessCi1, witnessCi4], [.assumed [witnessCi1], .owned [witnessDecl4] true]) := by
  have hord : witnessStAssumedAndOwned.order = [witnessAddr1, witnessAddr4] := rfl
  rw [hord]
  unfold planInterleavedLoop
  have his1 : isAssumedStepNode blake3PureWords witnessStAssumedAndOwned witnessAddr1 = true := rfl
  have his4 : isAssumedStepNode blake3PureWords witnessStAssumedAndOwned witnessAddr4 = false := rfl
  rw [his1]; dsimp only
  rw [stepAssumed_witness1]; dsimp only
  unfold planInterleavedLoop
  rw [his4]; dsimp only
  have hbuild4 : buildOwnedDeclsAt default blake3PureWords witnessStAssumedAndOwned .empty witnessAddr4
      (planPushCisIdemp { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [witnessCi1]).trie =
      some (.empty, [witnessDecl4], true) := by
    unfold buildOwnedDeclsAt
    have hlk4 : constTrieLookup witnessStAssumedAndOwned.consts witnessAddr4 =
        some { addr := witnessAddr4, c := witnessWConst4, hintTag := 0 } := rfl
    rw [hlk4]
    dsimp only [hintOfTag]
    have hinfo4 : witnessWConst4.info = .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.ref 0 .nil)) := rfl
    have hmk4 : witnessStAssumedAndOwned.modelKeys = .empty := rfl
    have hbl4 : witnessStAssumedAndOwned.blobs = .empty := rfl
    rw [hinfo4, hmk4, hbl4]
    dsimp only
    rw [wSingleton_witness4]
    rfl
  rw [hbuild4]
  rfl

private theorem annotateFinal_sort (f : Nat) (ctx : FinalEnv .anon) (pre : Bool) (d : Nat) (u : Level) :
    annotateFinal (f + 1) ctx pre d (.sort u) = .ok (.sort u) := by
  rw [annotateFinal]

private theorem annotateFinal_const (f : Nat) (ctx : FinalEnv .anon) (pre : Bool) (d : Nat)
    (k : Key .anon) (us : List Level) :
    annotateFinal (f + 1) ctx pre d (.const k us) = .ok (.const k us) := by
  rw [annotateFinal]

private theorem inferFinal_sort (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Level) :
    inferFinal (f + 1) ctx d (.sort u) = .ok (.sort (.succ u)) := by
  rw [inferFinal]

private theorem inferFinal_fvar (f : Nat) (ctx : FinalEnv .anon) (d i : Nat) (ty : Expr .anon)
    (hlt : i < d) :
    inferFinal (f + 1) ctx d (.fvar i ty) = .ok ty := by
  rw [inferFinal]
  simp only [hlt, ↓reduceIte]

private theorem inferFinal_const (f : Nat) (ctx : FinalEnv .anon) (d : Nat)
    (k : Key .anon) (us : List Level) (ci : ConstantInfo .anon)
    (hf : finalFind? ctx.trie k = some ci) (hnt : ci.isTowerEntry = false)
    (hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true) :
    inferFinal (f + 1) ctx d (.const k us) =
      .ok (exprInstLevelParamsFO ci.toConstantVal.levelParams us ci.toConstantVal.type) := by
  rw [inferFinal]
  simp only [hf, hnt, Bool.false_eq_true, ↓reduceIte, hlen]

private theorem whnfFinal_sort (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Level) :
    whnfFinal (f + 1) ctx d (.sort u) = .ok (.sort u) := by
  rw [whnfFinal]; rfl

private theorem ensureSortFinal_sort (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Level) :
    ensureSortFinal (f + 1) ctx d (.sort u) = .ok u := by
  unfold ensureSortFinal
  rw [whnfFinal_sort]
  rfl

private theorem isDefEqFinal_refl (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (e : Expr .anon)
    (heq : exprEqFO e e = true) :
    isDefEqFinal (f + 1) ctx d e e = .ok true := by
  unfold isDefEqFinal
  rw [defeqFinal]
  simp only [heq, ↓reduceIte]

private theorem inferFinal_witnessThmTy (n : Nat) (ctx : FinalEnv .anon) :
    inferFinal (n + 1 + 1 + 1 + 1) ctx 0 witnessThmTy =
      .ok (.sort (.imax (.succ .zero) (.imax .zero .zero))) := by
  unfold witnessThmTy
  rw [inferFinal]
  have hblt : Nat.blt (clampDepthFO 0
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1) BinderMeta.leanAlways)
        BinderMeta.leanAlways : Expr .anon)) 0 = false := rfl
  rw [hblt]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [inferFinal_sort]; dsimp only
  rw [whnfFinal_sort]; dsimp only [exprAsSort?]
  rw [inferForallTeleFinal]
  dsimp only [exprAsForall?]
  have hsub1 : instantiateListClosedFO (.bvar 0) [.fvar 0 (.sort .zero)] 0 =
      (.fvar 0 (.sort .zero) : Expr .anon) := rfl
  rw [hsub1, inferFinal_fvar _ _ _ _ _ (by omega)]; dsimp only
  rw [whnfFinal_sort]; dsimp only [exprAsSort?]
  rw [inferForallTeleFinal]
  dsimp only [exprAsForall?]
  have hsub2 : instantiateListClosedFO (.bvar 1)
      [.fvar 1 (.fvar 0 (.sort .zero)), .fvar 0 (.sort .zero)] 0 =
      (.fvar 0 (.sort .zero) : Expr .anon) := rfl
  rw [hsub2, inferFinal_fvar _ _ _ _ _ (by omega)]; dsimp only
  rw [whnfFinal_sort]; dsimp only [exprAsSort?]
  rfl

private theorem inferFinal_witnessThmVal (n : Nat) (ctx : FinalEnv .anon) :
    inferFinal (n + 1 + 1 + 1 + 1) ctx 0 witnessThmVal = .ok witnessThmTy := by
  unfold witnessThmVal
  rw [inferFinal]
  have hblt : Nat.blt (clampDepthWithFO 0
      (exprMetaFO (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0) BinderMeta.leanAlways)
        BinderMeta.leanAlways : Expr .anon)).fvarBound
      (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0) BinderMeta.leanAlways)
        BinderMeta.leanAlways : Expr .anon)) 0 = false := rfl
  have htele : (Nat.beq (exprMetaFO (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0) BinderMeta.leanAlways)
      BinderMeta.leanAlways : Expr .anon)).bvarBound 0 &&
      Nat.ble (exprMetaFO (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0) BinderMeta.leanAlways)
      BinderMeta.leanAlways : Expr .anon)).fvarBound 0) = true := rfl
  rw [hblt, htele]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [inferLamTeleFinal]
  dsimp only [exprAsLam?]
  simp only [Nat.zero_add]
  have hsub0 : instantiateListClosedFO (.sort .zero) [] 0 = (.sort .zero : Expr .anon) := rfl
  rw [hsub0, inferFinal_sort]; dsimp only
  rw [whnfFinal_sort]; dsimp only [exprAsSort?, Expr.lamPw]
  have hpw1 : pwEqFO BinderMeta.leanAlways.pw BinderMeta.leanAlways.pw = true := rfl
  rw [hpw1]; simp only [↓reduceIte]
  rw [inferLamTeleFinal]
  dsimp only [exprAsLam?]
  simp only [Nat.zero_add]
  have hsub1 : instantiateListClosedFO (.bvar 0) [.fvar 0 (.sort .zero)] 0 =
      (.fvar 0 (.sort .zero) : Expr .anon) := rfl
  rw [hsub1, inferFinal_fvar _ _ _ _ _ (by omega)]; dsimp only
  rw [whnfFinal_sort]; dsimp only [exprAsSort?, Expr.lamPw]
  have hsub2 : instantiateListClosedFO (.bvar 0)
      [.fvar 1 (.fvar 0 (.sort .zero)), .fvar 0 (.sort .zero)] 0 =
      (.fvar 1 (.fvar 0 (.sort .zero)) : Expr .anon) := rfl
  rw [hsub2, inferFinal_fvar _ _ _ _ _ (by omega)]
  dsimp only [typeSortPWFinal, headTypePWFinal]
  rfl

private theorem checkDecl_witness1_of (f : Nat) (ctx0 : FinalEnv .anon)
    (htrie : ctx0.trie = mkFinalTrie [witnessCi1]) (hprim : ctx0.prim = PrimEnable.none) :
    checkDeclTrieFinal (f + 16) true [] (ctx0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi1]⟩) := by
  have h16 : f + 16 = (f + 15) + 1 := rfl
  rw [h16]
  unfold checkDeclTrieFinal
  dsimp only [witnessDecl1]
  have hguard : (keyIsCompilerTrustFO witnessKey1 ||
      (ctx0.prim.any && keyIsEnabledPrimOpFO ctx0.prim witnessKey1)) = false := by
    rw [hprim]; rfl
  rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hcv : checkConstantValFinal (f + 15 + 1) true ctx0 0
      ⟨witnessKey1, [], .sort (.succ .zero)⟩ = .ok ⟨witnessKey1, [], .sort (.succ .zero)⟩ := by
    unfold checkConstantValFinal; dsimp only
    rw [htrie]
    have hidx : (indexedFind? (mkFinalTrie [witnessCi1]) 0 witnessKey1).isSome = false := rfl
    have hrb : keyListContainsFO reservedBasisNames witnessKey1 = false := rfl
    have hpf : keyIsProjFnShapeFO witnessKey1 = false := rfl
    have hnd : natListNodupFO [] = true := rfl
    have hlb : looseBVarsBoundedFO 0 (.sort (.succ .zero) : Expr .anon) = true := rfl
    have hfv : hasFvarFO (.sort (.succ .zero) : Expr .anon) = false := rfl
    have hres : constsResolveIdx (mkFinalTrie [witnessCi1]) 0 (.sort (.succ .zero)) = true := rfl
    rw [hidx, hrb, hpf, hnd, hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [annotateFinal_sort]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] (.sort (.succ .zero) : Expr .anon) = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [inferFinal_sort]; dsimp only
    rw [ensureSortFinal_sort]
  rw [hcv]; dsimp only
  have hdv : checkDefnValFinal (f + 15 + 1) true ctx0 0 Env.empty
      ⟨witnessKey1, [], .sort (.succ .zero)⟩ (.sort .zero) .opaque =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi1]⟩, .sort .zero) := by
    unfold checkDefnValFinal; dsimp only
    rw [htrie]
    have hlb : looseBVarsBoundedFO 0 (.sort .zero : Expr .anon) = true := rfl
    have hfv : hasFvarFO (.sort .zero : Expr .anon) = false := rfl
    have hres : constsResolveIdx (mkFinalTrie [witnessCi1]) 0 (.sort .zero) = true := rfl
    rw [hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [annotateFinal_sort]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] (.sort .zero : Expr .anon) = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [inferFinal_sort]; dsimp only
    rw [isDefEqFinal_refl _ _ _ _ rfl]; dsimp only
    have hsa : slotAdvance? (mkFinalTrie [witnessCi1]) 0
        (.defnInfo ⟨witnessKey1, [], .sort (.succ .zero)⟩ (.sort .zero) .opaque) = some 1 := rfl
    rw [hsa]; rfl
  rw [hdv]; dsimp only
  have hno : keyListContainsFO natOpNames witnessKey1 = false := rfl
  have hdm : keyListContainsFO natDivModNames witnessKey1 = false := rfl
  rw [hno, hdm]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem checkDecl_witness1 (f : Nat) :
    checkDeclTrieFinal (f + 16) true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) :=
  checkDecl_witness1_of f _ rfl rfl

private theorem checkDecl_witness1_basic (f : Nat) :
    checkDeclTrieFinal (f + 16) true []
      (mkFinalEnv (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnv (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) :=
  checkDecl_witness1_of f _ rfl rfl

private theorem checkDecl_witness2 (f : Nat) :
    checkDeclTrieFinal (f + 16) true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0, 0, Env.empty) witnessDecl2 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0) 1,
        1, ⟨[witnessCi2]⟩) := by
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0
  have h16 : f + 16 = (f + 15) + 1 := rfl
  rw [h16]
  change checkDeclTrieFinal (f + 15 + 1) true [] (ctx0, 0, Env.empty) witnessDecl2 =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi2]⟩)
  unfold checkDeclTrieFinal
  dsimp only [witnessDecl2]
  have hg1 : keyIsCompilerTrustOpaqueFO witnessKey2 = false := rfl
  have hg2 : (keyIsCompilerTrustAxiomFO witnessKey2 ||
      (ctx0.prim.any && keyIsEnabledPrimOpFO ctx0.prim witnessKey2)) = false := rfl
  rw [hg1, hg2]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hcv : checkConstantValFinal (f + 15 + 1) true ctx0 0
      ⟨witnessKey2, [], .sort (.succ .zero)⟩ = .ok ⟨witnessKey2, [], .sort (.succ .zero)⟩ := by
    unfold checkConstantValFinal; dsimp only
    have hidx : (indexedFind? ctx0.trie 0 witnessKey2).isSome = false := rfl
    have hrb : keyListContainsFO reservedBasisNames witnessKey2 = false := rfl
    have hpf : keyIsProjFnShapeFO witnessKey2 = false := rfl
    have hnd : natListNodupFO [] = true := rfl
    have hlb : looseBVarsBoundedFO 0 (.sort (.succ .zero) : Expr .anon) = true := rfl
    have hfv : hasFvarFO (.sort (.succ .zero) : Expr .anon) = false := rfl
    have hres : constsResolveIdx ctx0.trie 0 (.sort (.succ .zero)) = true := rfl
    rw [hidx, hrb, hpf, hnd, hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [annotateFinal_sort]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] (.sort (.succ .zero) : Expr .anon) = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [inferFinal_sort]; dsimp only
    rw [ensureSortFinal_sort]
  rw [hcv]; dsimp only
  unfold checkOpaqueValFinal; dsimp only
  have hlb : looseBVarsBoundedFO 0 (.sort .zero : Expr .anon) = true := rfl
  have hfv : hasFvarFO (.sort .zero : Expr .anon) = false := rfl
  have hres : constsResolveIdx ctx0.trie 0 (.sort .zero) = true := rfl
  rw [hlb, hfv, hres]
  simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  rw [annotateFinal_sort]; dsimp only
  have hlp : exprAllLevelParamsDefinedFO [] (.sort .zero : Expr .anon) = true := rfl
  rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [inferFinal_sort]; dsimp only
  rw [isDefEqFinal_refl _ _ _ _ rfl]; dsimp only
  have hsa : slotAdvance? ctx0.trie 0 (.axiomInfo ⟨witnessKey2, [], .sort (.succ .zero)⟩) = some 1 := rfl
  rw [hsa]; rfl

private theorem checkDecl_witness3 (f : Nat) :
    checkDeclTrieFinal (f + 16) true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0, 0, Env.empty) witnessDecl3 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0) 1,
        1, ⟨[witnessCi3]⟩) := by
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0
  have h16 : f + 16 = (f + 12) + 1 + 1 + 1 + 1 := rfl
  rw [h16]
  change checkDeclTrieFinal ((f + 12) + 1 + 1 + 1 + 1) true [] (ctx0, 0, Env.empty) witnessDecl3 =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi3]⟩)
  unfold checkDeclTrieFinal
  dsimp only [witnessDecl3]
  have hguard : (keyIsCompilerTrustFO witnessKey3 ||
      (ctx0.prim.any && keyIsEnabledPrimOpFO ctx0.prim witnessKey3)) = false := rfl
  rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hannTy : annotateFinal ((f + 12) + 1 + 1 + 1 + 1) ctx0 true 0 witnessThmTy = .ok witnessThmTy := by
    unfold witnessThmTy; rw [annotateFinal]; rfl
  have hannVal : annotateFinal ((f + 12) + 1 + 1 + 1 + 1) ctx0 true 0 witnessThmVal = .ok witnessThmVal := by
    unfold witnessThmVal; rw [annotateFinal]; rfl
  have hcv : checkConstantValFinal ((f + 12) + 1 + 1 + 1 + 1) true ctx0 0
      ⟨witnessKey3, [], witnessThmTy⟩ = .ok ⟨witnessKey3, [], witnessThmTy⟩ := by
    unfold checkConstantValFinal; dsimp only
    have hidx : (indexedFind? ctx0.trie 0 witnessKey3).isSome = false := rfl
    have hrb : keyListContainsFO reservedBasisNames witnessKey3 = false := rfl
    have hpf : keyIsProjFnShapeFO witnessKey3 = false := rfl
    have hnd : natListNodupFO [] = true := rfl
    have hlb : looseBVarsBoundedFO 0 witnessThmTy = true := rfl
    have hfv : hasFvarFO witnessThmTy = false := rfl
    have hres : constsResolveIdx ctx0.trie 0 witnessThmTy = true := rfl
    rw [hidx, hrb, hpf, hnd, hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [hannTy]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] witnessThmTy = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [inferFinal_witnessThmTy]; dsimp only
    rw [ensureSortFinal_sort]
  rw [hcv]; dsimp only
  unfold checkThmValFinal; dsimp only
  rw [inferFinal_witnessThmTy]; dsimp only
  rw [ensureSortFinal_sort]; dsimp only
  have hiz : Level.isAlwaysZero (.imax (.succ .zero) (.imax .zero .zero)) = true := rfl
  have hlb : looseBVarsBoundedFO 0 witnessThmVal = true := rfl
  have hfv : hasFvarFO witnessThmVal = false := rfl
  have hres : constsResolveIdx ctx0.trie 0 witnessThmVal = true := rfl
  rw [hiz, hlb, hfv, hres]
  simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  rw [hannVal]; dsimp only
  have hlp : exprAllLevelParamsDefinedFO [] witnessThmVal = true := rfl
  rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [inferFinal_witnessThmVal]; dsimp only
  rw [isDefEqFinal_refl _ _ _ _ rfl]; dsimp only
  have hsa : slotAdvance? ctx0.trie 0 (.thmInfo ⟨witnessKey3, [], witnessThmTy⟩ witnessThmVal) = some 1 := rfl
  rw [hsa]; rfl

theorem checkDecl_witness4 (f : Nat) :
    let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
    let ctx1 := refreshFinalEnvCaps ctx0 1
    checkDeclTrieFinal (f + 16) true [] (ctx1, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (refreshFinalEnvCaps ctx1 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
  dsimp only
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1 := refreshFinalEnvCaps ctx0 1
  have h16 : f + 16 = (f + 15) + 1 := rfl
  rw [h16]
  change checkDeclTrieFinal (f + 15 + 1) true [] (ctx1, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (refreshFinalEnvCaps ctx1 2, 2, ⟨[witnessCi4, witnessCi1]⟩)
  unfold checkDeclTrieFinal
  dsimp only [witnessDecl4]
  have hguard : (keyIsCompilerTrustFO witnessKey4 ||
      (ctx1.prim.any && keyIsEnabledPrimOpFO ctx1.prim witnessKey4)) = false := rfl
  rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hcv : checkConstantValFinal (f + 15 + 1) true ctx1 1
      ⟨witnessKey4, [], .sort (.succ .zero)⟩ = .ok ⟨witnessKey4, [], .sort (.succ .zero)⟩ := by
    unfold checkConstantValFinal; dsimp only
    have hidx : (indexedFind? ctx1.trie 1 witnessKey4).isSome = false := rfl
    have hrb : keyListContainsFO reservedBasisNames witnessKey4 = false := rfl
    have hpf : keyIsProjFnShapeFO witnessKey4 = false := rfl
    have hnd : natListNodupFO [] = true := rfl
    have hlb : looseBVarsBoundedFO 0 (.sort (.succ .zero) : Expr .anon) = true := rfl
    have hfv : hasFvarFO (.sort (.succ .zero) : Expr .anon) = false := rfl
    have hres : constsResolveIdx ctx1.trie 1 (.sort (.succ .zero)) = true := rfl
    rw [hidx, hrb, hpf, hnd, hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [annotateFinal_sort]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] (.sort (.succ .zero) : Expr .anon) = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [inferFinal_sort]; dsimp only
    rw [ensureSortFinal_sort]
  rw [hcv]; dsimp only
  have hdv : checkDefnValFinal (f + 15 + 1) true ctx1 1 ⟨[witnessCi1]⟩
      ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque =
      .ok (refreshFinalEnvCaps ctx1 2, 2, ⟨[witnessCi4, witnessCi1]⟩, .const witnessKey1 []) := by
    unfold checkDefnValFinal; dsimp only
    have hlb : looseBVarsBoundedFO 0 (.const witnessKey1 [] : Expr .anon) = true := rfl
    have hfv : hasFvarFO (.const witnessKey1 [] : Expr .anon) = false := rfl
    have hres : constsResolveIdx ctx1.trie 1 (.const witnessKey1 []) = true := rfl
    rw [hlb, hfv, hres]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    rw [annotateFinal_const]; dsimp only
    have hlp : exprAllLevelParamsDefinedFO [] (.const witnessKey1 [] : Expr .anon) = true := rfl
    rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hinf : inferFinal (f + 15 + 1) ctx1 0 (.const witnessKey1 []) = .ok (.sort (.succ .zero)) := by
      have hf1 : finalFind? ctx1.trie witnessKey1 = some witnessCi1 := rfl
      exact inferFinal_const (f + 15) ctx1 0 witnessKey1 [] witnessCi1 hf1 rfl rfl
    rw [hinf]; dsimp only
    rw [isDefEqFinal_refl _ _ _ _ rfl]; dsimp only
    have hsa : slotAdvance? ctx1.trie 1
        (.defnInfo ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque) = some 2 := rfl
    rw [hsa]; rfl
  rw [hdv]; dsimp only
  have hno : keyListContainsFO natOpNames witnessKey4 = false := rfl
  have hdm : keyListContainsFO natDivModNames witnessKey4 = false := rfl
  rw [hno, hdm]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Positive Control 1 (`SelfContainedLeafCoherent` non-vacuity)**:
concrete self-contained definition leaf (`d₁ : Type 0 := Prop`) satisfies
`SelfContainedLeafCoherent` AND is accepted by `runCertifiedKernelTrie`! -/
theorem selfContainedLeafCoherent_inhabited_defn :
    SelfContainedLeafCoherent true [] [witnessDecl1] Env.empty ∧
    ∃ res, runCertifiedKernelTrie true [] [witnessDecl1] = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk1 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnv (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnv (mkFinalTrie [witnessCi1]) 0) 1, 1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1_basic fk
  have hplan : planDeclsFinalFrom true KeyTrie.empty Env.empty [witnessDecl1] = some [witnessCi1] := rfl
  constructor
  · intro planned hp
    have hEq : planned = [witnessCi1] := Option.some.inj (hp.symm.trans hplan)
    subst hEq
    refine ⟨⟨[witnessCi1]⟩, .consFresh hchk1 (fun hf => nomatch hf) rfl (fun _ _ h => nomatch h)
      (fun added ha c hc _ _ hEq => by
        have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
        subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq)
      (Or.inr ⟨[witnessCi1], rfl, rfl⟩) (.nil _ _ _ _)⟩
  · refine ⟨(refreshFinalEnvCaps (mkFinalEnv (mkFinalTrie [witnessCi1]) 0) 1, ⟨[witnessCi1]⟩), ?_⟩
    unfold runCertifiedKernelTrie
    rw [hplan]
    dsimp only
    unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal
    dsimp only
    rw [addedRecCtorsOkIdx_empty_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) [witnessCi1] = mkFinalTrie [witnessCi1] := rfl
    have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
    rw [hmkEq, hlen0, Nat.zero_add]
    unfold checkDeclsTrieFinalLoop
    rw [hchk1]
    rfl

/-- **Positive Control 2 (`InterleavedLeafCoherent` on a fresh definition leaf)**. -/
theorem interleavedLeafCoherent_inhabited_defn :
    InterleavedLeafCoherent default blake3PureWords witnessStDefn Env.empty PrimEnable.none ∧
    ∃ res, runInterleavedWith false default blake3PureWords witnessStDefn = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk1 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  constructor
  · intro planned steps hp
    have hEq := Option.some.inj (hp.symm.trans plan_witnessDefn)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hds : DeclsGlueFrom claimKernelFuel true []
        (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 0 Env.empty Env.empty
        [witnessDecl1] ⟨[witnessCi1]⟩ :=
      .consFresh hchk1 (fun hf => nomatch hf) rfl (fun _ _ h => nomatch h)
        (fun added ha c hc _ _ hEq => by
          have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
          subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hEq)
        (Or.inr ⟨[witnessCi1], rfl, rfl⟩) (.nil _ _ _ _)
    exact ⟨⟨[witnessCi1]⟩, .owned hloop1 hds (.nil _ _ _ _)⟩
  · refine ⟨(refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
      ⟨[witnessCi1]⟩), ?_⟩
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith
    dsimp only
    rw [hev]
    dsimp only
    rw [plan_witnessDefn]
    dsimp only [execInterleavedFinalLoop]
    rw [hloop1]
    rfl

/-- **Positive Control 3 (`InterleavedLeafCoherent` on a fresh opaque leaf)**. -/
theorem interleavedLeafCoherent_inhabited_opaque :
    InterleavedLeafCoherent default blake3PureWords witnessStOpaq Env.empty PrimEnable.none ∧
    ∃ res, runInterleavedWith false default blake3PureWords witnessStOpaq = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk2 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0, 0, Env.empty) witnessDecl2 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0) 1,
        1, ⟨[witnessCi2]⟩) := by
    rw [hfk]; exact checkDecl_witness2 fk
  have hloop2 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0, 0, Env.empty) [witnessDecl2] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0) 1,
        1, ⟨[witnessCi2]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk2]
  constructor
  · intro planned steps hp
    have hEq := Option.some.inj (hp.symm.trans plan_witnessOpaq)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hds : DeclsGlueFrom claimKernelFuel true []
        (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0) 0 Env.empty Env.empty
        [witnessDecl2] ⟨[witnessCi2]⟩ :=
      .consFresh hchk2 (fun hf => nomatch hf) rfl (fun _ _ h => nomatch h)
        (fun added ha c hc _ _ hEq => by
          have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
          subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hEq)
        (Or.inr ⟨[witnessCi2], rfl, rfl⟩) (.nil _ _ _ _)
    exact ⟨⟨[witnessCi2]⟩, .owned hloop2 hds (.nil _ _ _ _)⟩
  · refine ⟨(refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi2]) 0) 1,
      ⟨[witnessCi2]⟩), ?_⟩
    have hev : resolveEvEntries default blake3PureWords witnessStOpaq
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith
    dsimp only
    rw [hev]
    dsimp only
    rw [plan_witnessOpaq]
    dsimp only [execInterleavedFinalLoop]
    rw [hloop2]
    rfl

/-- **Positive Control 4 (`InterleavedLeafCoherent` on a fresh theorem leaf `∀ P : Prop, P → P`)**. -/
theorem interleavedLeafCoherent_inhabited_thm :
    InterleavedLeafCoherent default blake3PureWords witnessStThm Env.empty PrimEnable.none ∧
    ∃ res, runInterleavedWith false default blake3PureWords witnessStThm = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk3 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0, 0, Env.empty) witnessDecl3 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0) 1,
        1, ⟨[witnessCi3]⟩) := by
    rw [hfk]; exact checkDecl_witness3 fk
  have hloop3 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0, 0, Env.empty) [witnessDecl3] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0) 1,
        1, ⟨[witnessCi3]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk3]
  constructor
  · intro planned steps hp
    have hEq := Option.some.inj (hp.symm.trans plan_witnessThm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hds : DeclsGlueFrom claimKernelFuel true []
        (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0) 0 Env.empty Env.empty
        [witnessDecl3] ⟨[witnessCi3]⟩ :=
      .consFresh hchk3 (fun hf => nomatch hf) rfl (fun _ _ h => nomatch h)
        (fun added ha c hc _ _ hEq => by
          have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
          subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hEq)
        (Or.inr ⟨[witnessCi3], rfl, rfl⟩) (.nil _ _ _ _)
    exact ⟨⟨[witnessCi3]⟩, .owned hloop3 hds (.nil _ _ _ _)⟩
  · refine ⟨(refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi3]) 0) 1,
      ⟨[witnessCi3]⟩), ?_⟩
    have hev : resolveEvEntries default blake3PureWords witnessStThm
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith
    dsimp only
    rw [hev]
    dsimp only
    rw [plan_witnessThm]
    dsimp only [execInterleavedFinalLoop]
    rw [hloop3]
    rfl

/-- **Positive Control 5 (`InterleavedLeafCoherent` on a genuine compositional assumed+owned leaf)**:
assumes `d₁` (discharged by calling our wired `stepAssumedAt_coherent_of_builders` +
`assumedBatchCoherent_of_singleton`!) and owns `d₄ : Type 0 := d₁` against `X₁ = ⟨[witnessCi1]⟩`! -/
theorem interleavedLeafCoherent_inhabited_assumed_and_owned :
    InterleavedLeafCoherent default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi1]⟩ PrimEnable.none ∧
    ∃ res, runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1 := refreshFinalEnvCaps ctx0 1
  let ctx2 := refreshFinalEnvCaps ctx1 2
  have hadv1 : advanceAssumedListFinal (ctx0, 0, Env.empty) [witnessCi1] =
      some (ctx1, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness4 fk
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩) [witnessDecl4] =
      .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  have hcoh1 : CoherentAssumed Env.empty ⟨[witnessCi1]⟩ [witnessCi1] := by
    refine stepAssumedAt_coherent_of_builders stepAssumed_witness1
      (fun T h => nomatch h)
      (fun lc d hlk hinfo _ => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc
        have hd : d = WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0) :=
          WConstInfo.defn.inj hinfo.symm
        subst hd
        refine ⟨fun tyA valA hEq => ?_, fun _ _ hEq => by cases hEq⟩
        have hci := (List.cons.inj hEq).1
        have hinj := ConstantInfo.defnInfo.inj hci
        obtain ⟨hcv, rfl, _⟩ := hinj
        have hty : tyA = .sort (.succ .zero) := (ConstantVal.mk.inj hcv).2.2.symm
        subst hty
        decide)
      (fun lc d hlk hinfo hk => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc
        have hd : d = WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0) :=
          WConstInfo.defn.inj hinfo.symm
        subst hd; exact nomatch hk)
      (fun lc d hlk hinfo hk => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc
        have hd : d = WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0) :=
          WConstInfo.defn.inj hinfo.symm
        subst hd; exact nomatch hk)
      (fun lc _ hlk hinfo => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc; exact nomatch hinfo)
      (fun lc _ hlk hinfo => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc; exact nomatch hinfo)
      (fun lc _ hlk hinfo => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc; exact nomatch hinfo)
      (fun lc _ _ _ _ _ hlk hinfo => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc; exact nomatch hinfo)
      (fun lc hlk hor => by
        have hlc : lc = { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } :=
          Option.some.inj hlk.symm
        subst hlc
        rcases hor with ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> exact nomatch h)
  have hbatch1 : AssumedBatchCoherent Env.empty ⟨[witnessCi1]⟩ PrimEnable.none [witnessCi1] :=
    assumedBatchCoherent_of_singleton hcoh1
      ⟨rfl, (fun _ _ _ h => by cases h; rfl), (fun _ _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩
      (fun _ h => nomatch h)
      ⟨by decide, by decide⟩
  constructor
  · intro planned steps hp
    have hEq := Option.some.inj (hp.symm.trans plan_witnessAssumedAndOwned)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hnlm : NoLateModel ⟨[witnessCi1]⟩ ⟨[witnessCi1]⟩ := by
      intro k cv mI rP rules hf
      unfold Env.find? at hf
      simp only [List.find?_cons, witnessCi1, ConstantInfo.name, ConstantInfo.toConstantVal] at hf
      split at hf
      · exact nomatch hf
      · exact nomatch hf
    have hfresh4 : DeclFresh (⟨[witnessCi1]⟩ : Env .anon) witnessDecl4 := by
      unfold DeclFresh witnessDecl4; decide
    have hds4 : DeclsGlueFrom claimKernelFuel true [] ctx1 1 ⟨[witnessCi1]⟩ ⟨[witnessCi1]⟩
        [witnessDecl4] ⟨[witnessCi4, witnessCi1]⟩ :=
      .consFresh hchk4 hnlm hfresh4 (fun _ _ h => nomatch h)
        (fun added ha c hc _ _ hEq => by
          have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
          subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hEq)
        (Or.inr ⟨[witnessCi4], rfl, rfl⟩) (.nil _ _ _ _)
    exact ⟨⟨[witnessCi4, witnessCi1]⟩, .assumed hadv1 hbatch1 (.owned hloop4 hds4 (.nil _ _ _ _))⟩
  · refine ⟨(ctx2, ⟨[witnessCi4, witnessCi1]⟩), ?_⟩
    have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith
    dsimp only
    rw [hev]
    dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop
    dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop
    dsimp only
    rw [hloop4]
    rfl

/-- **Positive Control 6 (`InterleavedLeafCoherent` on an idempotent re-check leaf)**:
re-checks `d₁` as owned against `X₁ = ⟨[witnessCi1]⟩` via `DeclsGlueFrom.consIdemp`! -/
theorem interleavedLeafCoherent_inhabited_idemp :
    InterleavedLeafCoherent default blake3PureWords witnessStDefn ⟨[witnessCi1]⟩ PrimEnable.none ∧
    ∃ res, runInterleavedWith false default blake3PureWords witnessStDefn = some res := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk1 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hcohAdd : CoherentAdded Env.empty ⟨[witnessCi1]⟩ [witnessCi1] :=
    { coherent := fun ci hci => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨witnessCi1, by decide, ConstCoherent.refl _⟩
      tablesMatch := fun ci hci _ _ hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      noBackTable := fun _ _ _ _ _ hf => nomatch hf }
  constructor
  · intro planned steps hp
    have hEq := Option.some.inj (hp.symm.trans plan_witnessDefn)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hds : DeclsGlueFrom claimKernelFuel true []
        (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 0 Env.empty ⟨[witnessCi1]⟩
        [witnessDecl1] ⟨[witnessCi1]⟩ :=
      .consIdemp hchk1 rfl hcohAdd (.nil _ _ _ _)
    exact ⟨⟨[witnessCi1]⟩, .owned hloop1 hds (.nil _ _ _ _)⟩
  · exact interleavedLeafCoherent_inhabited_defn.2

/-- **Combined Non-Vacuity Capstone (`interleavedLeafCoherent_inhabited`, closing `A1`/`A2`/`§3.3`)**:
bundles all concrete witnesses — fresh definition, fresh opaque, fresh theorem (`∀ P : Prop, P → P`),
compositional assumed+owned leaf (wired through `stepAssumedAt_coherent_of_builders`), and
idempotent re-check leaf — together with a concrete end-to-end execution of
`runInterleavedWith_conditional_sound` producing a glued model `EnvModelT V .verified X'` in every
set theory `V`. -/
theorem interleavedLeafCoherent_inhabited (V : Type w) [SetTheory V] :
    (SelfContainedLeafCoherent true [] [witnessDecl1] Env.empty) ∧
    (InterleavedLeafCoherent default blake3PureWords witnessStDefn Env.empty PrimEnable.none) ∧
    (InterleavedLeafCoherent default blake3PureWords witnessStOpaq Env.empty PrimEnable.none) ∧
    (InterleavedLeafCoherent default blake3PureWords witnessStThm Env.empty PrimEnable.none) ∧
    (InterleavedLeafCoherent default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi1]⟩ PrimEnable.none) ∧
    (InterleavedLeafCoherent default blake3PureWords witnessStDefn ⟨[witnessCi1]⟩ PrimEnable.none) ∧
    ∃ res1 res2 X1 X2,
      runInterleavedWith false default blake3PureWords witnessStDefn = some res1 ∧
      runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned = some res2 ∧
      EnvModelT V .verified X1 ∧
      EnvExt X1 X2 ∧
      EnvModelT V .verified X2 ∧
      X2.find? witnessKey1 = some witnessCi1 ∧
      X2.find? witnessKey4 = some witnessCi4 := by
  obtain ⟨hSC, _⟩ := selfContainedLeafCoherent_inhabited_defn
  obtain ⟨hDefn, res1, hRun1⟩ := interleavedLeafCoherent_inhabited_defn
  obtain ⟨hOpaq, _⟩ := interleavedLeafCoherent_inhabited_opaque
  obtain ⟨hThm, _⟩ := interleavedLeafCoherent_inhabited_thm
  obtain ⟨hComp, res2, hRun2⟩ := interleavedLeafCoherent_inhabited_assumed_and_owned
  obtain ⟨hIdemp, _⟩ := interleavedLeafCoherent_inhabited_idemp
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk1 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hds1 : DeclsGlueFrom claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 0 Env.empty Env.empty
      [witnessDecl1] ⟨[witnessCi1]⟩ :=
    .consFresh hchk1 (fun hf => nomatch hf) rfl (fun _ _ h => nomatch h)
      (fun added ha c hc _ _ hEq => by
        have h1 := list_append_eq_cons_self (congrArg Env.consts ha).symm
        subst h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq)
      (Or.inr ⟨[witnessCi1], rfl, rfl⟩) (.nil _ _ _ _)
  have hinv1 := mkFinalTrie_inv [witnessCi1]
  have hwfT1 := mkFinalTrie_wf [witnessCi1]
  have hag01 := mkFinalTrie_agree [witnessCi1]
  have hcaps01 := FinalCapsMatch.mkFinalEnvWithPrim (prim := PrimEnable.none) hag01
  have hnlaEnd1 : NoLateAux (mkFinalTrie [witnessCi1]) 1 :=
    NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound [witnessCi1] hf)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM1, _, _, _⟩ :=
    checkDeclsTrieFinalLoop_leafSchedule hds1 hinv1 hwfT1 hag01 hnlaEnd1 hcaps01
      StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
      (PrimEnableValidND.empty PrimEnable.none) (EnvModelT.empty (V := V))
      (EnvExtThmBlind.of_envExt (envExt_empty Env.empty)) hloop1
  obtain ⟨X2, hExt12, hM2, hx2, _, _, _, _⟩ :=
    runInterleavedWith_conditional_sound V (allowNativePrims := false)
      hM1 (fun _ _ _ => hComp) hRun2
  have hres2Eq : res2.2 = ⟨[witnessCi4, witnessCi1]⟩ := by
    have hrunExact : runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned =
        some (refreshFinalEnvCaps
          (refreshFinalEnvCaps
            (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1) 2,
          ⟨[witnessCi4, witnessCi1]⟩) := by
      have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
          (default : WRoleTable).evidence = ([], true) := rfl
      unfold runInterleavedWith
      dsimp only
      rw [hev]
      dsimp only
      rw [plan_witnessAssumedAndOwned]
      unfold execInterleavedFinalLoop
      dsimp only
      have hadv1 : advanceAssumedListFinal
          (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0, 0, Env.empty)
          [witnessCi1] =
          some (refreshFinalEnvCaps
            (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1,
            1, ⟨[witnessCi1]⟩) := rfl
      rw [hadv1]
      unfold execInterleavedFinalLoop
      dsimp only
      have hchk4 : checkDeclTrieFinal claimKernelFuel true []
          (refreshFinalEnvCaps
            (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1,
            1, ⟨[witnessCi1]⟩) witnessDecl4 =
          .ok (refreshFinalEnvCaps
            (refreshFinalEnvCaps
              (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1) 2,
            2, ⟨[witnessCi4, witnessCi1]⟩) := by
        rw [hfk]; exact checkDecl_witness4 fk
      have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true []
          (refreshFinalEnvCaps
            (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1,
            1, ⟨[witnessCi1]⟩) [witnessDecl4] =
          .ok (refreshFinalEnvCaps
            (refreshFinalEnvCaps
              (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0) 1) 2,
            2, ⟨[witnessCi4, witnessCi1]⟩) := by
        simp only [checkDeclsTrieFinalLoop, hchk4]
      rw [hloop4]
      rfl
    exact congrArg Prod.snd (Option.some.inj (hRun2.symm.trans hrunExact))
  have hres2Find4 : res2.2.find? witnessKey4 = some witnessCi4 := by
    rw [hres2Eq]; decide
  have hfind4 : X2.find? witnessKey4 = some witnessCi4 :=
    hx2.find hres2Find4
  have hfind1Init : (⟨[witnessCi1]⟩ : Env .anon).find? witnessKey1 = some witnessCi1 := by
    decide
  exact ⟨hSC, hDefn, hOpaq, hThm, hComp, hIdemp,
    res1, res2, ⟨[witnessCi1]⟩, X2, hRun1, hRun2, hM1, hExt12, hM2,
    hExt12.find hfind1Init, hfind4⟩

/-! ## Section 7: Axiom Hygiene Fences (`[propext, Classical.choice, Quot.sound]` only) -/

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

/--
info: 'IxCCAiur.IxVM.ConditionalSound.runInterleavedWith_conditional_sound_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runInterleavedWith_conditional_sound_keptIn

/--
info: 'IxCCAiur.IxVM.ConditionalSound.runCertifiedKernelTrie_leafSchedule_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runCertifiedKernelTrie_leafSchedule_keptIn

/--
info: 'IxCCAiur.IxVM.ConditionalSound.interleavedLeafCoherent_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms interleavedLeafCoherent_inhabited

/--
info: 'IxCCAiur.IxVM.ConditionalSound.AssumedBatchCoherent.of_glued_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AssumedBatchCoherent.of_glued_binding

/--
info: 'IxCCAiur.IxVM.ConditionalSound.assumedBatchCoherent_of_singleton_prim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherent_of_singleton_prim

end IxCCAiur.IxVM.ConditionalSound

