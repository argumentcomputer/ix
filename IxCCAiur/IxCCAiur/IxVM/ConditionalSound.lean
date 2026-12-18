import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.VerifySemantics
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
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie natOps natAssumed,
      stepAssumedAt rt hashWordsFn st emitted addr planTrie natOps natAssumed = some (emitted', cis)

/-- Every `.owned ds effPre` step in `steps` is witnessed by a `buildOwnedDeclsAt` call on
some `addr ∈ st.order`. -/
def StepsOwnedWitnessedGen (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (steps : List InterleavedStep) : Prop :=
  ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
    ∃ addr ∈ st.order, ∃ emitted emitted' planTrie natOps preOk,
      buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie natOps = some (emitted', ds, preOk)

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
      cases hstep : stepAssumedAt rt hashWordsFn st emitted addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hstep] at h; cases h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        cases cis with
        | nil =>
          dsimp only at h
          exact planInterleavedLoop_steps_witnessed rest emitted' _
            revSteps planned steps hsub' hrevA hrevO h
        | cons c cs =>
          dsimp only at h
          have hrevA' : StepsAssumedWitnessedGen rt hashWordsFn st (.assumed (c :: cs) :: revSteps) := by
            intro cis' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
              exact ⟨addr, hmem, emitted, emitted', acc.trie, acc.natOps, acc.natAssumed, hstep⟩
            · exact hrevA cis' hold
          have hrevO' : StepsOwnedWitnessedGen rt hashWordsFn st (.assumed (c :: cs) :: revSteps) := by
            intro ds' eff' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
            · exact hrevO ds' eff' hold
          exact planInterleavedLoop_steps_witnessed rest emitted' _
            (.assumed (c :: cs) :: revSteps)
            planned steps hsub' hrevA' hrevO' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : buildOwnedDeclsAt rt hashWordsFn st emitted addr acc.trie acc.natOps with
      | none => rw [hbuild] at h; cases h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; cases h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · cases ds with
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
                  exact ⟨addr, hmem, emitted, emitted', acc.trie, acc.natOps, preOk, hbuild⟩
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
    by_cases hrcOk : (addedRecCtorsOkIdx ctx.trie lim1 cis && assumedReservedBasisListOkFO cis) = true
    · simp only [hrcOk, ↓reduceIte] at h
      have ht := Option.some.inj h
      have hcEq : (if (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true then
          disableNatOpsFinalEnv (refreshFinalEnvCaps ctx lim1)
        else refreshFinalEnvCaps ctx lim1) = ctx' := congrArg Prod.fst ht
      have hlEq : lim1 = limit' := congrArg (fun p => p.2.1) ht
      subst hcEq; subst hlEq
      obtain ⟨hle, hno⟩ := advanceAssumedIdempLoop_noLateAux_cs hinv limit hl
      have htrieEq : (if (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true then
          disableNatOpsFinalEnv (refreshFinalEnvCaps ctx lim1)
        else refreshFinalEnvCaps ctx lim1).trie = ctx.trie := by
        split
        · unfold disableNatOpsFinalEnv
          cases (refreshFinalEnvCaps ctx lim1).caps with
          | basic _ _ b => cases b <;> exact refreshFinalEnvCaps_trie ctx lim1
          | withPrim _ _ _ _ _ _ _ b => cases b <;> exact refreshFinalEnvCaps_trie ctx lim1
        · exact refreshFinalEnvCaps_trie ctx lim1
      refine ⟨htrieEq, hle, fun hnext k c ci' hk hgt => ?_⟩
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
private theorem primDisableByKey_natAssumed (p : PrimEnable) (k : Key .anon) :
    (primDisableByKey p k).natAssumed = p.natAssumed := by
  unfold primDisableByKey
  cases k with
  | role r =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | id _ => rfl
  | aux _ _ => rfl

private theorem primDisableByConstList_natAssumed :
    ∀ (p : PrimEnable) (cis : List (ConstantInfo .anon)),
      (primDisableByConstList p cis).natAssumed = p.natAssumed
  | _, [] => rfl
  | p, ci :: rest => by
    unfold primDisableByConstList
    rw [primDisableByConstList_natAssumed, primDisableByKey_natAssumed]

private theorem primDisableByDecl_natAssumed (p : PrimEnable) (d : Declaration .anon) :
    (primDisableByDecl p d).natAssumed = p.natAssumed := by
  cases d <;> simp only [primDisableByDecl, primDisableByKey_natAssumed, primDisableByConstList_natAssumed]

private theorem primDisableByDecls_natAssumed :
    ∀ (p : PrimEnable) (ds : List (Declaration .anon)),
      (primDisableByDecls p ds).natAssumed = p.natAssumed
  | _, [] => rfl
  | p, d :: rest => by
    unfold primDisableByDecls
    rw [primDisableByDecls_natAssumed, primDisableByDecl_natAssumed]

private theorem primDisableBySteps_natAssumed :
    ∀ (p : PrimEnable) (steps : List InterleavedStep),
      (primDisableBySteps p steps).natAssumed = p.natAssumed
  | _, [] => rfl
  | p, .assumed _ :: rest => primDisableBySteps_natAssumed p rest
  | p, .owned ds _ :: rest => by
    unfold primDisableBySteps
    rw [primDisableBySteps_natAssumed, primDisableByDecls_natAssumed]

theorem primEnableForPlan_natAssumed (final : FinalTrie .anon) (steps : List InterleavedStep) :
    (primEnableForPlan final steps).natAssumed = true := by
  unfold primEnableForPlan
  dsimp only
  split
  · exact primDisableBySteps_natAssumed _ steps
  · rfl

def InterleavedLeafCoherent (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (X₀ : Env .anon) (prim : PrimEnable) : Prop :=
  ∀ planned steps,
    planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
      .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
               natOps := true, natAssumed := prim.natAssumed } [] st.order =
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

theorem DeclKeptIn.to_glued_coherent {env X : Env .anon} (hx : EnvExtCoherent env X)
    {d : Declaration .anon} (h : DeclKeptIn env d) : DeclKeptIn X d := by
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', hann, hf⟩ := h
    exact ⟨type', value', hann, hx.find_nonThmProj hf rfl⟩
  | thmDecl cv _ =>
    obtain ⟨type', value', hann, hf⟩ := h
    obtain ⟨cX, hfX, hcoh, _⟩ := hx.find?_coherent hf
    rcases (ConstantInfo.canonCoherent_eq_iff).mp hcoh with
      ⟨_, _, v₂, h1, h2⟩ | ⟨_, _, h1, _⟩ | hEq
    · cases h1; subst h2; exact ⟨type', v₂, hann, hfX⟩
    · exact nomatch h1
    · subst hEq; exact ⟨type', value', hann, hfX⟩
  | opaqueDecl cv _ =>
    intro hnt
    obtain ⟨type', hann, hf⟩ := h hnt
    exact ⟨type', hann, hx.find_nonThmProj hf rfl⟩
  | axiomDecl cv =>
    intro hnt hnq hns
    obtain ⟨type', hann, hf⟩ := h hnt hnq hns
    exact ⟨type', hann, hx.find_nonThmProj hf rfl⟩
  | basisDecl _ | indDecl _ _ | quotDecl _ _ => trivial

theorem DeclKeptIn.to_glued {env X : Env .anon} (hx : EnvExtThmBlind env X)
    {d : Declaration .anon} (h : DeclKeptIn env d) : DeclKeptIn X d :=
  h.to_glued_coherent (EnvExtCoherent.of_envExtThmBlind hx)

theorem DeclKeptIn.weaken {X X' : Env .anon} (hExt : EnvExt X X')
    {d : Declaration .anon} (h : DeclKeptIn X d) : DeclKeptIn X' d :=
  h.to_glued_coherent (EnvExtCoherent.of_envExt hExt)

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
    (hx : EnvExtCoherent envLeaf X)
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
    EnvExtCoherent envLeaf' X' ∧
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
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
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
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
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
    (hx : EnvExtCoherent envLeaf X)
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
    EnvExtCoherent envLeaf' X' ∧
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
    have hx1 : EnvExtCoherent env1 X :=
      henv1 ▸ installIdempSpec_preserves_envExtCoherent hx hbatch.coh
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
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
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
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt hashWordsFn st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (h : runInterleavedWith allowNativePrims rt hashWordsFn st = some res) :
    ∃ planned steps X',
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) ∧
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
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
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h; dsimp only at h
    let p := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have hpNat : p.natAssumed = allowNativePrims := by
      cases allowNativePrims
      · rfl
      · exact primEnableForPlan_natAssumed (mkFinalTrie planned) steps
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
    obtain ⟨X', hStepsGlue⟩ := hLeafP planned steps (hpNat.symm ▸ hplan)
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
        have hExt0 : EnvExtCoherent Env.empty X := EnvExtCoherent.of_envExt (envExt_empty X)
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
`EnvExtCoherent res.2 X'`, and exact final-trie lookup agreement
`∀ k, finalFind? res.1.trie k = res.2.find? k`. -/
theorem runInterleavedWith_conditional_sound (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt hashWordsFn st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (h : runInterleavedWith allowNativePrims rt hashWordsFn st = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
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
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := true } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt hashWordsFn st X (primEnableForPlan (mkFinalTrie planned) steps))
    (h : runInterleaved rt hashWordsFn st = some res) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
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
      EnvExtCoherent res.2 X' ∧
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
      have hctx0 : mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts)
          (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
      rw [hmkEq, hlen0, hctx0, Nat.zero_add] at hchk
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
          have hExt0 : EnvExtCoherent Env.empty X := EnvExtCoherent.of_envExt (envExt_empty X)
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
      EnvExtCoherent res.2 X' ∧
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

private theorem find?_isSome_of_envExtCoherent {env X : Env .anon} (hx : EnvExtCoherent env X)
    {k : Key .anon} (h : (env.find? k).isSome = true) : (X.find? k).isSome = true := by
  cases hf : env.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some c =>
    obtain ⟨cX, hfX, _⟩ := hx.find?_coherent hf
    rw [hfX]; rfl

theorem SeedCtorKeysStored.weaken_coherent {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtCoherent env X) {blockAddr : DigestWords} {idx : Nat}
    {ctors : List WCtor} (h : SeedCtorKeysStored rt hashWordsFn env blockAddr idx ctors) :
    SeedCtorKeysStored rt hashWordsFn X blockAddr idx ctors :=
  fun ct hct => find?_isSome_of_envExtCoherent hx (h ct hct)

theorem SeedMutsKeysStored.weaken_coherent {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtCoherent env X) {blockAddr : DigestWords} :
    ∀ {idx : Nat} {ms : List WMutConst},
      SeedMutsKeysStored rt hashWordsFn env blockAddr idx ms →
      SeedMutsKeysStored rt hashWordsFn X blockAddr idx ms
  | _, [], _ => trivial
  | idx, m :: rest, ⟨h1, h2, h3⟩ => by
    refine ⟨find?_isSome_of_envExtCoherent hx h1, ?_, weaken_coherent hx h3⟩
    cases m with
    | indc ind => exact h2.weaken_coherent hx
    | defn _ | recr _ => trivial

theorem SeedStoredInEnv.weaken_coherent {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {env X : Env .anon} (hx : EnvExtCoherent env X) {addr : DigestWords}
    (h : SeedStoredInEnv rt hashWordsFn st env addr) :
    SeedStoredInEnv rt hashWordsFn st X addr := by
  obtain ⟨lc, hlk, hinfo⟩ := h
  refine ⟨lc, hlk, ?_⟩
  cases hci : lc.c.info with
  | muts ms =>
    rw [hci] at hinfo
    exact ⟨hinfo.1, hinfo.2.weaken_coherent hx⟩
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hci] at hinfo
    exact find?_isSome_of_envExtCoherent hx hinfo

theorem SeedCtorKeysStored.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtThmBlind env X) {blockAddr : DigestWords} {idx : Nat}
    {ctors : List WCtor} (h : SeedCtorKeysStored rt hashWordsFn env blockAddr idx ctors) :
    SeedCtorKeysStored rt hashWordsFn X blockAddr idx ctors :=
  h.weaken_coherent (EnvExtCoherent.of_envExtThmBlind hx)

theorem SeedMutsKeysStored.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env X : Env .anon} (hx : EnvExtThmBlind env X) {blockAddr : DigestWords}
    {idx : Nat} {ms : List WMutConst}
    (h : SeedMutsKeysStored rt hashWordsFn env blockAddr idx ms) :
    SeedMutsKeysStored rt hashWordsFn X blockAddr idx ms :=
  h.weaken_coherent (EnvExtCoherent.of_envExtThmBlind hx)
theorem SeedStoredInEnv.weaken_thmBlind {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {env X : Env .anon} (hx : EnvExtThmBlind env X) {addr : DigestWords}
    (h : SeedStoredInEnv rt hashWordsFn st env addr) :
    SeedStoredInEnv rt hashWordsFn st X addr :=
  h.weaken_coherent (EnvExtCoherent.of_envExtThmBlind hx)

theorem SeedStoredInEnv.weaken {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {X X' : Env .anon} (hExt : EnvExt X X') {addr : DigestWords}
    (h : SeedStoredInEnv rt hashWordsFn st X addr) :
    SeedStoredInEnv rt hashWordsFn st X' addr :=
  h.weaken_coherent (EnvExtCoherent.of_envExt hExt)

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
theorem seedsStored_to_glued_coherent {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {trie : FinalTrie .anon} {envLeaf X' : Env .anon}
    (hEq : ∀ k, finalFind? trie k = envLeaf.find? k)
    (hx : EnvExtCoherent envLeaf X') :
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
      · apply SeedStoredInEnv.weaken_coherent hx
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
      · exact seedsStored_to_glued_coherent hEq hx h s hrest

theorem seedsStored_to_glued {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {trie : FinalTrie .anon} {envLeaf X' : Env .anon}
    (hEq : ∀ k, finalFind? trie k = envLeaf.find? k)
    (hx : EnvExtThmBlind envLeaf X')
    {seeds : List DigestWords}
    (h : seedsStored rt hashWordsFn st trie seeds = true) :
    ∀ s ∈ seeds, SeedStoredInEnv rt hashWordsFn st X' s :=
  seedsStored_to_glued_coherent hEq (EnvExtCoherent.of_envExtThmBlind hx) h

/-- **Headline per-leaf conditional soundness with seed coverage & kept-in extraction
(`runInterleavedWith` + `seedsStored`)**: returns `(planned, steps, X')` with `EnvExt X X'`,
`EnvModelT V .verified X'`, `EnvExtCoherent res.2 X'`, every seed `s ∈ seeds` stored in `X'`,
`LeafScheduleFrom`, AND `DeclKeptIn` for every checked owned declaration in `steps`! -/
theorem runInterleavedWith_conditional_sound_with_seeds_keptIn (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt blake3PureWords st X
        (match allowNativePrims with
         | true => primEnableForPlan (mkFinalTrie planned) steps
         | false => PrimEnable.none))
    (hRun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
    (hSeeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
    ∃ planned steps X',
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) ∧
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
      (∀ s ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' s) ∧
      LeafScheduleFrom Env.empty X res.2 X' ∧
      (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
        ∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
  obtain ⟨planned, steps, X', hplan, hXX', hM', hx', _, _, hFindEq, hsched, hkept⟩ :=
    runInterleavedWith_conditional_sound_keptIn V hM hLeaf hRun
  exact ⟨planned, steps, X', hplan, hXX', hM', hx',
    seedsStored_to_glued_coherent hFindEq hx' hSeeds, hsched, hkept⟩

/-- **Headline per-leaf conditional soundness with seed coverage (`runInterleavedWith` + `seedsStored`)**:
given a glued `X` with `EnvModelT V .verified X`, an accepted
`runInterleavedWith allowNativePrims rt blake3PureWords st = some res` passing
`seedsStored rt blake3PureWords st res.1.trie seeds = true` produces a `LeafScheduleFrom`
extending `X` to `X'` with `EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtCoherent res.2 X'`,
AND every seed `s ∈ seeds` stored in `X'`! -/
theorem runInterleavedWith_conditional_sound_with_seeds (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hLeaf : ∀ planned steps,
      planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := allowNativePrims } [] st.order =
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
      EnvExtCoherent res.2 X' ∧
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
        .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := true, natAssumed := true } [] st.order =
        some (planned, steps) →
      InterleavedLeafCoherent rt blake3PureWords st X (primEnableForPlan (mkFinalTrie planned) steps))
    (hRun : runInterleaved rt blake3PureWords st = some res)
    (hSeeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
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
  split at hb; · exact nomatch hb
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
  split at hb; · exact nomatch hb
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
    {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hinfo : lc.c.info = .quot q)
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie natOps = some cis) :
    cis = BasisKind.quotK.declsA := by
  unfold buildAssumedSingletonCis at hb
  dsimp only at hb
  rw [hinfo] at hb; dsimp only at hb
  split at hb
  · cases hb; rfl
  · exact nomatch hb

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
  split at hb; · exact nomatch hb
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
      split at hb; · exact nomatch hb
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
    {trie : FinalTrie .anon} {natOps : Bool} {firstPos : Nat} {firstInd : WInd} {bKind : BasisKind}
    {cis : List (ConstantInfo .anon)}
    (hNoDefn : wMutConstsNoDefn ms = true)
    (hfirst : findFirstIndc 0 ms = some (firstPos, firstInd))
    (hbasis : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))) =
      some bKind)
    (hb : buildAssumedMutsIndCis rt hashWordsFn st blockAddr c ms trie natOps = some cis) :
    cis = bKind.declsA := by
  unfold buildAssumedMutsIndCis at hb
  simp only [hNoDefn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
  rw [hfirst] at hb
  dsimp only at hb
  rw [hbasis] at hb
  dsimp only at hb
  split at hb
  · cases hb; rfl
  · exact nomatch hb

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
    (blockAddr : DigestWords) (indIdx : Nat) (trieTmp : FinalTrie .anon) (rctx : RootConvCtx)
    (natOps : Bool := true) :
    ∀ (rootOff pos : Nat) (ctors : List WCtor) (out : List (ConstantVal .anon × Nat × Nat)),
      convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp rctx rootOff ctors natOps pos = some out →
      out.length = ctors.length
  | _, _, [], out, h => by unfold convertAssumedCtors at h; cases h; rfl
  | rootOff, pos, ct :: rest, out, h => by
    unfold convertAssumedCtors at h
    dsimp only at h
    cases h0 : Nat.beq ct.cidx pos with
    | false => rw [h0] at h; exact nomatch h
    | true =>
      rw [h0] at h; dsimp only at h
      cases h1 : finalizeAssumedExpr trieTmp _ natOps with
      | none => rw [h1] at h; exact nomatch h
      | some kty =>
        rw [h1] at h; dsimp only at h
        cases h2 : convertAssumedCtors rt hashWordsFn blockAddr indIdx trieTmp rctx (Nat.succ rootOff) rest natOps (Nat.succ pos) with
        | none => rw [h2] at h; exact nomatch h
        | some restCs =>
          rw [h2] at h; cases h
          simp [convertAssumedCtors_length rt hashWordsFn blockAddr indIdx trieTmp rctx natOps _ _ rest restCs h2]

private theorem normAssumedCtorList_length (trie : FinalTrie .anon) (T : Key .anon) (natOps : Bool) :
    ∀ (raw out : List (ConstantVal .anon × Nat × Nat)),
      normAssumedCtorList trie T natOps raw = some out → out.length = raw.length
  | [], out, h => by
    unfold normAssumedCtorList at h; cases h; rfl
  | (cvC, nP, nF) :: rest, out, h => by
    unfold normAssumedCtorList at h
    cases h1 : normAssumedCtor trie T nP nF cvC natOps with
    | none => rw [h1] at h; exact nomatch h
    | some cvCa =>
      rw [h1] at h
      cases h2 : normAssumedCtorList trie T natOps rest with
      | none => rw [h2] at h; exact nomatch h
      | some restN =>
        rw [h2] at h; cases h
        simp [normAssumedCtorList_length trie T natOps rest restN h2]

theorem buildAssumedMutsIndCis_singleInd_default_caps_no_table
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ind : WInd}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hNotBasis : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr 0 (.indc ind))) = none)
    (hCase : ind.ctors.length ≠ 1 ∨ blockIsModeled hashWordsFn st blockAddr c [.indc ind] = some true)
    (hb : buildAssumedMutsIndCis rt hashWordsFn st blockAddr c [.indc ind] trie natOps = some cis) :
    ∀ ci ∈ cis, (∀ cv caps, ci = .indInfo cv caps → caps = {}) ∧ ∀ tbl, ci ≠ .projInfo tbl := by
  unfold buildAssumedMutsIndCis at hb
  simp only [wMutConstsNoDefn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    findFirstIndc, hNotBasis, mutsIndcCount] at hb
  cases hmod : blockIsModeled hashWordsFn st blockAddr c [.indc ind] with
  | none => rw [hmod] at hb; exact nomatch hb
  | some isMod =>
    rw [hmod] at hb
    dsimp only [buildAssumedMutsIndCis.prepInds] at hb
    cases hfin : finalizeAssumedExpr trie _ natOps with
    | none => rw [hfin] at hb; exact nomatch hb
    | some kty =>
      rw [hfin] at hb
      dsimp only at hb
      have hfinList : ∀ (cvT : ConstantVal .anon) (ctorList : List (ConstantVal .anon × Nat × Nat)),
          listReverseConstInfo (pushAssumedCtorsLocal (trie.overlay (.indInfo cvT {})) [.indInfo cvT {}] ctorList).2 = cis →
          ∀ ci ∈ cis, (∀ cv caps, ci = .indInfo cv caps → caps = {}) ∧ ∀ tbl, ci ≠ .projInfo tbl := by
        intro cvT ctorList hEq ci hci
        rw [← hEq, listReverseConstInfo, listReverseConstInfoAux_mem] at hci
        rcases hci with h1 | h2
        · rcases pushAssumedCtorsLocal_mem _ _ ctorList ci h1 with hmem | ⟨_, _, _, rfl⟩
          · rcases List.mem_cons.mp hmem with rfl | hnil
            · exact ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
            · exact nomatch hnil
          · exact ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
        · exact nomatch h2
      cases isMod with
      | true =>
        have hfB : ((Nat.succ 0).beq 1 && !true) = false := rfl
        rw [hfB] at hb
        dsimp only [buildAssumedMutsIndCis.prepInds, buildAssumedMutsIndCis.buildInds] at hb
        cases hct : convertAssumedCtors rt hashWordsFn blockAddr 0 _ _ 1 ind.ctors natOps with
        | none => rw [hct] at hb; exact nomatch hb
        | some ctorList =>
          rw [hct] at hb; dsimp only at hb
          cases ctorList with
          | nil =>
            dsimp only [buildAssumedMutsIndCis.buildInds] at hb; cases hb
            exact hfinList _ [] rfl
          | cons c0 moreCs =>
            cases moreCs with
            | nil =>
              dsimp only [buildAssumedMutsIndCis.buildInds] at hb; cases hb
              exact hfinList _ [c0] rfl
            | cons c1 restCs =>
              dsimp only [buildAssumedMutsIndCis.buildInds] at hb; cases hb
              exact hfinList _ (c0 :: c1 :: restCs) rfl
      | false =>
        have hne1 : ind.ctors.length ≠ 1 := by
          rcases hCase with hne | hm
          · exact hne
          · rw [hm] at hmod; exact nomatch hmod
        have htB : ((Nat.succ 0).beq 1 && !false) = true := rfl
        rw [htB] at hb
        dsimp only at hb
        cases hnorm : normAssumedIndType trie
            { name := keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr 0 (.indc ind)),
              levelParams := levelParamsRange ind.lvls, type := kty }
            (ind.params.add ind.indices) natOps with
        | none => rw [hnorm] at hb; exact nomatch hb
        | some pNorm =>
          rcases pNorm with ⟨cvTa, resSort⟩
          rw [hnorm] at hb
          dsimp only [buildAssumedMutsIndCis.prepInds, buildAssumedMutsIndCis.buildInds] at hb
          cases hct : convertAssumedCtors rt hashWordsFn blockAddr 0 _ _ 1 ind.ctors natOps with
          | none => rw [hct] at hb; exact nomatch hb
          | some rawCtorList =>
            have hlenRaw : rawCtorList.length = ind.ctors.length :=
              convertAssumedCtors_length rt hashWordsFn blockAddr 0 _ _ natOps 1 0 ind.ctors rawCtorList hct
            rw [hct] at hb; dsimp only at hb
            cases hnl : normAssumedCtorList _ _ natOps rawCtorList with
            | none => rw [hnl] at hb; exact nomatch hb
            | some ctorList =>
              have hlen : ctorList.length = ind.ctors.length :=
                (normAssumedCtorList_length _ _ natOps rawCtorList ctorList hnl).trans hlenRaw
              rw [hnl] at hb; dsimp only at hb
              cases ctorList with
              | nil =>
                dsimp only [buildAssumedMutsIndCis.buildInds] at hb; cases hb
                exact hfinList _ [] rfl
              | cons c0 moreCs =>
                cases moreCs with
                | nil =>
                  exfalso; exact hne1 (by simpa using hlen.symm)
                | cons c1 restCs =>
                  dsimp only [buildAssumedMutsIndCis.buildInds] at hb; cases hb
                  exact hfinList _ (c0 :: c1 :: restCs) rfl

/-- **Finding 39 (Cross-shard determinism of fail-closed `blockIsModeled`)**:
whenever two content-addressed `LoadedEnv`s `st₁` and `st₂` agree on every constant record
loaded in both (`hAgree`), if `blockIsModeled` succeeds on `st₁` with `some b₁` and on `st₂`
with `some b₂`, then **`b₁ = b₂`** — making any modeled↔native flip across shards mathematically
impossible regardless of Channel-8 skip hints or `Store.absent` omissions! -/
private theorem addrIsInductive_agree {st₁ st₂ : LoadedEnv} {a : DigestWords} {b₁ b₂ : Bool}
    (hAgree : ∀ addr lc₁ lc₂,
      constTrieLookup st₁.consts addr = some lc₁ →
      constTrieLookup st₂.consts addr = some lc₂ → lc₁.c = lc₂.c)
    (h1 : addrIsInductive st₁ a = some b₁)
    (h2 : addrIsInductive st₂ a = some b₂) : b₁ = b₂ := by
  unfold addrIsInductive at h1 h2
  cases hlk1 : constTrieLookup st₁.consts a with
  | none => rw [hlk1] at h1; exact nomatch h1
  | some lc1 =>
    cases hlk2 : constTrieLookup st₂.consts a with
    | none => rw [hlk2] at h2; exact nomatch h2
    | some lc2 =>
      rw [hlk1] at h1; rw [hlk2] at h2
      dsimp only at h1 h2
      have heq := hAgree a lc1 lc2 hlk1 hlk2
      rw [heq] at h1
      rw [h1] at h2
      exact Option.some.inj h2

private theorem wExprHasNestedStackFuel_yes_ne_no
    {rawTree : IdxWExprTree} {mentionsTree nested1 miss1 nested2 miss2 : IdxBoolTree}
    {refsTree : IdxDigestTree} {st₁ st₂ : LoadedEnv} {selfPos : Nat} {selfAddr : DigestWords}
    (hAgree : ∀ addr lc₁ lc₂,
      constTrieLookup st₁.consts addr = some lc₁ →
      constTrieLookup st₂.consts addr = some lc₂ → lc₁.c = lc₂.c)
    (hShare : ∀ i, idxBoolLookup nested1 i = true →
      idxBoolLookup nested2 i = true ∨ idxBoolLookup miss2 i = true) :
    ∀ (fuel : Nat) (stk : List WExpr),
      wExprHasNestedStackFuel rawTree mentionsTree nested1 miss1 refsTree st₁ selfPos selfAddr fuel stk = .yes →
      wExprHasNestedStackFuel rawTree mentionsTree nested2 miss2 refsTree st₂ selfPos selfAddr fuel stk ≠ .no
  | 0, [], h => by simp [wExprHasNestedStackFuel] at h
  | 0, _ :: _, h => by simp [wExprHasNestedStackFuel] at h
  | _ + 1, [], h => by simp [wExprHasNestedStackFuel] at h
  | fuel + 1, e :: rest, h => by
    unfold wExprHasNestedStackFuel at h ⊢
    cases e with
    | share i =>
      dsimp only at h ⊢
      cases hn1 : idxBoolLookup nested1 i with
      | true =>
        rcases hShare i hn1 with hn2 | hm2
        · rw [hn2]; intro hc; exact nomatch hc
        · cases hn2 : idxBoolLookup nested2 i with
          | true => intro hc; exact nomatch hc
          | false => rw [hm2]; intro hc; exact nomatch hc
      | false =>
        rw [hn1] at h
        cases hm1 : idxBoolLookup miss1 i with
        | true => rw [hm1] at h; exact nomatch h
        | false =>
          rw [hm1] at h
          cases hn2 : idxBoolLookup nested2 i with
          | true => intro hc; exact nomatch hc
          | false =>
            cases hm2 : idxBoolLookup miss2 i with
            | true => intro hc; exact nomatch hc
            | false =>
              exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel rest h
    | app f a =>
      dsimp only at h ⊢
      cases hsp : collectWExprSpineFuel rawTree wExprDepthFuel (.app f a) [] with
      | mk head args =>
        rw [hsp] at h
        dsimp only at h ⊢
        have hHere : ∀ (hd : WExpr) (as : List WExpr),
            (match hd with
             | .ref rIdx _ =>
               match idxDigestLookup refsTree rIdx with
               | none => NestedScanRes.missing
               | some ha =>
                 match digestWordsEq ha selfAddr with
                 | true => NestedScanRes.no
                 | false =>
                   match wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr wExprDepthFuel as with
                   | false => NestedScanRes.no
                   | true =>
                     match addrIsInductive st₁ ha with
                     | none => NestedScanRes.missing
                     | some true => NestedScanRes.yes
                     | some false => NestedScanRes.no
             | _ => NestedScanRes.no) = NestedScanRes.yes →
            (match hd with
             | .ref rIdx _ =>
               match idxDigestLookup refsTree rIdx with
               | none => NestedScanRes.missing
               | some ha =>
                 match digestWordsEq ha selfAddr with
                 | true => NestedScanRes.no
                 | false =>
                   match wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr wExprDepthFuel as with
                   | false => NestedScanRes.no
                   | true =>
                     match addrIsInductive st₂ ha with
                     | none => NestedScanRes.missing
                     | some true => NestedScanRes.yes
                     | some false => NestedScanRes.no
             | _ => NestedScanRes.no) ≠ NestedScanRes.no := by
          intro hd as hy
          cases hd with
          | ref rIdx uIdxs =>
            dsimp only at hy ⊢
            cases hlk : idxDigestLookup refsTree rIdx with
            | none => rw [hlk] at hy; exact nomatch hy
            | some ha =>
              rw [hlk] at hy; dsimp only at hy ⊢
              cases heqS : digestWordsEq ha selfAddr with
              | true => rw [heqS] at hy; exact nomatch hy
              | false =>
                rw [heqS] at hy; dsimp only at hy ⊢
                cases hmS : wExprMentionsSelfStackFuel mentionsTree refsTree selfPos selfAddr wExprDepthFuel as with
                | false => rw [hmS] at hy; exact nomatch hy
                | true =>
                  rw [hmS] at hy; dsimp only at hy ⊢
                  cases hai1 : addrIsInductive st₁ ha with
                  | none => rw [hai1] at hy; exact nomatch hy
                  | some b1 =>
                    rw [hai1] at hy
                    cases b1 with
                    | false => exact nomatch hy
                    | true =>
                      cases hai2 : addrIsInductive st₂ ha with
                      | none => intro hc; exact nomatch hc
                      | some b2 =>
                        have hbeq := addrIsInductive_agree hAgree hai1 hai2
                        subst hbeq; intro hc; exact nomatch hc
          | sort _ | var _ | recur _ _ | prj _ _ | prjTail _ _ | str _ | nat _
          | app _ _ | lam _ _ | all _ _ | letE _ _ | letTail _ _ | share _ =>
            exact nomatch hy
        split at h
        · rename_i hh1
          have hne := hHere head args hh1
          split
          · intro hc; exact nomatch hc
          · intro hc; exact nomatch hc
          · rename_i hh2; exact absurd hh2 hne
        · exact nomatch h
        · split
          · intro hc; exact nomatch hc
          · intro hc; exact nomatch hc
          · exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel _ h
    | lam t b => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (t :: b :: rest) h
    | all t b => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (t :: b :: rest) h
    | letE _ args => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (args :: rest) h
    | letTail a b => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (a :: b :: rest) h
    | prj _ tail => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (tail :: rest) h
    | prjTail _ x => exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel (x :: rest) h
    | sort _ | var _ | ref _ _ | recur _ _ | nat _ | str _ =>
      exact wExprHasNestedStackFuel_yes_ne_no hAgree hShare fuel rest h

private theorem idxBoolLookup_insertFuel_mono :
    ∀ (fuel : Nat) (t : IdxBoolTree) (i j : Nat),
      idxBoolLookup t j = true →
      idxBoolLookup (idxBoolInsertFuel fuel t i) j = true
  | 0, _, _, _, h => h
  | fuel + 1, .empty, _, _, h => by simp [idxBoolLookup] at h
  | fuel + 1, .node p c0 c1 c2 c3, 0, j, h => by
    cases j with
    | zero => rfl
    | succ j' => exact h
  | fuel + 1, .node p c0 c1 c2 c3, i' + 1, 0, h => by
    unfold idxBoolInsertFuel; dsimp only
    cases (splitQuad i').r <;> exact h
  | fuel + 1, .node p c0 c1 c2 c3, i' + 1, j' + 1, h => by
    unfold idxBoolInsertFuel; dsimp only
    unfold idxBoolLookup at h ⊢; dsimp only at h ⊢
    cases hi : (splitQuad i').r <;> cases hj : (splitQuad j').r <;> simp only [hj] at h ⊢
    all_goals first | exact h | exact idxBoolLookup_insertFuel_mono fuel _ _ _ h

private theorem idxBoolLookup_insertFuel_new :
    ∀ (fuel : Nat) (t₁ t₂ : IdxBoolTree) (i j : Nat),
      idxBoolLookup (idxBoolInsertFuel fuel t₁ i) j = true →
      idxBoolLookup t₁ j = true ∨ idxBoolLookup (idxBoolInsertFuel fuel t₂ i) j = true
  | 0, _, _, _, _, h => Or.inl h
  | fuel + 1, t₁, t₂, 0, 0, _ => by
    right; cases t₂ <;> rfl
  | fuel + 1, t₁, _, 0, j' + 1, h => by
    left
    cases t₁ with
    | empty =>
      unfold idxBoolInsertFuel idxBoolLookup at h; dsimp only at h
      cases hj : (splitQuad j').r <;> rw [hj] at h <;> exact nomatch h
    | node _ _ _ _ _ => exact h
  | fuel + 1, t₁, _, i' + 1, 0, h => by
    left
    cases t₁ with
    | empty =>
      unfold idxBoolInsertFuel at h; dsimp only at h
      cases hi : (splitQuad i').r <;> rw [hi] at h <;> exact nomatch h
    | node _ _ _ _ _ =>
      unfold idxBoolInsertFuel at h; dsimp only at h
      cases hi : (splitQuad i').r <;> rw [hi] at h <;> exact h
  | fuel + 1, t₁, t₂, i' + 1, j' + 1, h => by
    cases t₁ with
    | empty =>
      unfold idxBoolInsertFuel at h; dsimp only at h
      cases hi : (splitQuad i').r <;> rw [hi] at h <;>
        unfold idxBoolLookup at h <;> dsimp only at h <;>
        cases hj : (splitQuad j').r <;> rw [hj] at h <;>
        try (simp [idxBoolLookup] at h)
      all_goals
        right
        cases t₂ with
        | empty =>
          unfold idxBoolInsertFuel; dsimp only; rw [hi]
          unfold idxBoolLookup; dsimp only; rw [hj]
          exact (idxBoolLookup_insertFuel_new fuel .empty .empty _ _ h).resolve_left (by simp [idxBoolLookup])
        | node p c0 c1 c2 c3 =>
          unfold idxBoolInsertFuel; dsimp only; rw [hi]
          unfold idxBoolLookup; dsimp only; rw [hj]
          exact (idxBoolLookup_insertFuel_new fuel .empty _ _ _ h).resolve_left (by simp [idxBoolLookup])
    | node p1 a0 a1 a2 a3 =>
      unfold idxBoolInsertFuel at h; dsimp only at h
      cases hi : (splitQuad i').r <;> rw [hi] at h <;>
        unfold idxBoolLookup at h <;> dsimp only at h <;>
        cases hj : (splitQuad j').r <;> rw [hj] at h
      all_goals
        try (left; unfold idxBoolLookup; dsimp only; rw [hj]; exact h)
      all_goals
        cases t₂ with
        | empty =>
          rcases idxBoolLookup_insertFuel_new fuel _ .empty _ _ h with hold | hnew
          · left; unfold idxBoolLookup; dsimp only; rw [hj]; exact hold
          · right; unfold idxBoolInsertFuel; dsimp only; rw [hi]
            unfold idxBoolLookup; dsimp only; rw [hj]; exact hnew
        | node p2 b0 b1 b2 b3 =>
          rcases idxBoolLookup_insertFuel_new fuel _ _ _ _ h with hold | hnew
          · left; unfold idxBoolLookup; dsimp only; rw [hj]; exact hold
          · right; unfold idxBoolInsertFuel; dsimp only; rw [hi]
            unfold idxBoolLookup; dsimp only; rw [hj]; exact hnew

private theorem idxBoolLookup_insert_mono {t : IdxBoolTree} {i j : Nat}
    (h : idxBoolLookup t j = true) : idxBoolLookup (idxBoolInsert t i) j = true :=
  idxBoolLookup_insertFuel_mono 17 t i j h

private theorem idxBoolLookup_insert_new {t₁ t₂ : IdxBoolTree} {i j : Nat}
    (h : idxBoolLookup (idxBoolInsert t₁ i) j = true) :
    idxBoolLookup t₁ j = true ∨ idxBoolLookup (idxBoolInsert t₂ i) j = true :=
  idxBoolLookup_insertFuel_new 17 t₁ t₂ i j h

private theorem buildModelScanTablesAux_agree
    {refsTree : IdxDigestTree} {st₁ st₂ : LoadedEnv} {selfPos : Nat} {selfAddr : DigestWords}
    (hAgree : ∀ addr lc₁ lc₂,
      constTrieLookup st₁.consts addr = some lc₁ →
      constTrieLookup st₂.consts addr = some lc₂ → lc₁.c = lc₂.c) :
    ∀ (idx : Nat) (acc1 acc2 : ModelScanTables) (sharing : List WExpr),
      acc1.rawTree = acc2.rawTree →
      acc1.mentionsTree = acc2.mentionsTree →
      (∀ i, idxBoolLookup acc1.nestedTree i = true →
        idxBoolLookup acc2.nestedTree i = true ∨ idxBoolLookup acc2.missingTree i = true) →
      (∀ i, idxBoolLookup acc2.nestedTree i = true →
        idxBoolLookup acc1.nestedTree i = true ∨ idxBoolLookup acc1.missingTree i = true) →
      let t1 := buildModelScanTablesAux refsTree st₁ selfPos selfAddr idx acc1 sharing
      let t2 := buildModelScanTablesAux refsTree st₂ selfPos selfAddr idx acc2 sharing
      t1.rawTree = t2.rawTree ∧
      t1.mentionsTree = t2.mentionsTree ∧
      (∀ i, idxBoolLookup t1.nestedTree i = true →
        idxBoolLookup t2.nestedTree i = true ∨ idxBoolLookup t2.missingTree i = true) ∧
      (∀ i, idxBoolLookup t2.nestedTree i = true →
        idxBoolLookup t1.nestedTree i = true ∨ idxBoolLookup t1.missingTree i = true)
  | _, acc1, acc2, [], hraw, hmen, h12, h21 => ⟨hraw, hmen, h12, h21⟩
  | idx, acc1, acc2, se :: rest, hraw, hmen, h12, h21 => by
    unfold buildModelScanTablesAux
    dsimp only
    rw [hraw, hmen]
    have hAgreeSym : ∀ addr lc₁ lc₂,
        constTrieLookup st₂.consts addr = some lc₁ →
        constTrieLookup st₁.consts addr = some lc₂ → lc₁.c = lc₂.c :=
      fun a l1 l2 h1 h2 => (hAgree a l2 l1 h2 h1).symm
    let raw' := idxWExprInsert acc2.rawTree idx se
    let m := wExprMentionsSelfStackFuel acc2.mentionsTree refsTree selfPos selfAddr wExprDepthFuel [se]
    let mTree' := match m with | true => idxBoolInsert acc2.mentionsTree idx | false => acc2.mentionsTree
    let n1 : NestedScanRes := match m with
      | false => .no
      | true => wExprHasNestedStackFuel raw' acc2.mentionsTree acc1.nestedTree acc1.missingTree refsTree st₁ selfPos selfAddr wExprDepthFuel [se]
    let n2 : NestedScanRes := match m with
      | false => .no
      | true => wExprHasNestedStackFuel raw' acc2.mentionsTree acc2.nestedTree acc2.missingTree refsTree st₂ selfPos selfAddr wExprDepthFuel [se]
    let acc1' : ModelScanTables :=
      { rawTree := raw', mentionsTree := mTree',
        nestedTree := match n1 with | .yes => idxBoolInsert acc1.nestedTree idx | .no | .missing => acc1.nestedTree,
        missingTree := match n1 with | .missing => idxBoolInsert acc1.missingTree idx | .no | .yes => acc1.missingTree }
    let acc2' : ModelScanTables :=
      { rawTree := raw', mentionsTree := mTree',
        nestedTree := match n2 with | .yes => idxBoolInsert acc2.nestedTree idx | .no | .missing => acc2.nestedTree,
        missingTree := match n2 with | .missing => idxBoolInsert acc2.missingTree idx | .no | .yes => acc2.missingTree }
    have h12' : ∀ i, idxBoolLookup acc1'.nestedTree i = true →
        idxBoolLookup acc2'.nestedTree i = true ∨ idxBoolLookup acc2'.missingTree i = true := by
      intro i hi
      dsimp only [acc1', acc2'] at hi ⊢
      have hOld : idxBoolLookup acc1.nestedTree i = true →
          idxBoolLookup (match n2 with | .yes => idxBoolInsert acc2.nestedTree idx | .no | .missing => acc2.nestedTree) i = true ∨
          idxBoolLookup (match n2 with | .missing => idxBoolInsert acc2.missingTree idx | .no | .yes => acc2.missingTree) i = true := by
        intro hold
        rcases h12 i hold with hn2 | hm2
        · cases n2 with
          | yes => exact Or.inl (idxBoolLookup_insert_mono hn2)
          | no | missing => exact Or.inl hn2
        · cases n2 with
          | missing => exact Or.inr (idxBoolLookup_insert_mono hm2)
          | no | yes => exact Or.inr hm2
      cases hn1 : n1 with
      | no | missing => rw [hn1] at hi; exact hOld hi
      | yes =>
        rw [hn1] at hi
        cases hm : m with
        | false => simp [n1, hm] at hn1
        | true =>
          have hn1' : wExprHasNestedStackFuel raw' acc2.mentionsTree acc1.nestedTree acc1.missingTree
              refsTree st₁ selfPos selfAddr wExprDepthFuel [se] = .yes := by
            simpa [n1, hm] using hn1
          have hne := wExprHasNestedStackFuel_yes_ne_no hAgree h12 wExprDepthFuel [se] hn1'
          cases hn2 : n2 with
          | no =>
            have hn2' : wExprHasNestedStackFuel raw' acc2.mentionsTree acc2.nestedTree acc2.missingTree
                refsTree st₂ selfPos selfAddr wExprDepthFuel [se] = .no := by
              simpa [n2, hm] using hn2
            exact absurd hn2' hne
          | yes =>
            rcases idxBoolLookup_insert_new (t₂ := acc2.nestedTree) hi with hold | hnew
            · exact hOld hold |> fun h => by simpa [hn2] using h
            · exact Or.inl hnew
          | missing =>
            rcases idxBoolLookup_insert_new (t₂ := acc2.missingTree) hi with hold | hnew
            · exact hOld hold |> fun h => by simpa [hn2] using h
            · exact Or.inr hnew
    have h21' : ∀ i, idxBoolLookup acc2'.nestedTree i = true →
        idxBoolLookup acc1'.nestedTree i = true ∨ idxBoolLookup acc1'.missingTree i = true := by
      intro i hi
      dsimp only [acc1', acc2'] at hi ⊢
      have hOld : idxBoolLookup acc2.nestedTree i = true →
          idxBoolLookup (match n1 with | .yes => idxBoolInsert acc1.nestedTree idx | .no | .missing => acc1.nestedTree) i = true ∨
          idxBoolLookup (match n1 with | .missing => idxBoolInsert acc1.missingTree idx | .no | .yes => acc1.missingTree) i = true := by
        intro hold
        rcases h21 i hold with hn1 | hm1
        · cases n1 with
          | yes => exact Or.inl (idxBoolLookup_insert_mono hn1)
          | no | missing => exact Or.inl hn1
        · cases n1 with
          | missing => exact Or.inr (idxBoolLookup_insert_mono hm1)
          | no | yes => exact Or.inr hm1
      cases hn2 : n2 with
      | no | missing => rw [hn2] at hi; exact hOld hi
      | yes =>
        rw [hn2] at hi
        cases hm : m with
        | false => simp [n2, hm] at hn2
        | true =>
          have hn2' : wExprHasNestedStackFuel raw' acc2.mentionsTree acc2.nestedTree acc2.missingTree
              refsTree st₂ selfPos selfAddr wExprDepthFuel [se] = .yes := by
            simpa [n2, hm] using hn2
          have hne := wExprHasNestedStackFuel_yes_ne_no hAgreeSym h21 wExprDepthFuel [se] hn2'
          cases hn1 : n1 with
          | no =>
            have hn1' : wExprHasNestedStackFuel raw' acc2.mentionsTree acc1.nestedTree acc1.missingTree
                refsTree st₁ selfPos selfAddr wExprDepthFuel [se] = .no := by
              simpa [n1, hm] using hn1
            exact absurd hn1' hne
          | yes =>
            rcases idxBoolLookup_insert_new (t₂ := acc1.nestedTree) hi with hold | hnew
            · exact hOld hold |> fun h => by simpa [hn1] using h
            · exact Or.inl hnew
          | missing =>
            rcases idxBoolLookup_insert_new (t₂ := acc1.missingTree) hi with hold | hnew
            · exact hOld hold |> fun h => by simpa [hn1] using h
            · exact Or.inr hnew
    exact buildModelScanTablesAux_agree hAgree (Nat.succ idx) acc1' acc2' rest rfl rfl h12' h21'

private theorem ctorsHaveNested_agree
    {scan1 scan2 : ModelScanTables} {refsTree : IdxDigestTree} {st₁ st₂ : LoadedEnv}
    {selfPos : Nat} {selfAddr : DigestWords} {nP : Nat}
    (hAgree : ∀ addr lc₁ lc₂,
      constTrieLookup st₁.consts addr = some lc₁ →
      constTrieLookup st₂.consts addr = some lc₂ → lc₁.c = lc₂.c)
    (hraw : scan1.rawTree = scan2.rawTree)
    (hmen : scan1.mentionsTree = scan2.mentionsTree)
    (h12 : ∀ i, idxBoolLookup scan1.nestedTree i = true →
      idxBoolLookup scan2.nestedTree i = true ∨ idxBoolLookup scan2.missingTree i = true)
    (h21 : ∀ i, idxBoolLookup scan2.nestedTree i = true →
      idxBoolLookup scan1.nestedTree i = true ∨ idxBoolLookup scan1.missingTree i = true) :
    ∀ (ctors : List WCtor) {b₁ b₂ : Bool},
      ctorsHaveNested scan1 refsTree st₁ selfPos selfAddr nP ctors = some b₁ →
      ctorsHaveNested scan2 refsTree st₂ selfPos selfAddr nP ctors = some b₂ →
      b₁ = b₂
  | [], _, _, h1, h2 => by
    unfold ctorsHaveNested at h1 h2; cases h1; cases h2; rfl
  | ct :: rest, b₁, b₂, h1, h2 => by
    unfold ctorsHaveNested at h1 h2
    rw [hraw, hmen] at h1
    dsimp only at h1 h2
    have hAgreeSym : ∀ addr lc₁ lc₂,
        constTrieLookup st₂.consts addr = some lc₁ →
        constTrieLookup st₁.consts addr = some lc₂ → lc₁.c = lc₂.c :=
      fun a l1 l2 ha hb => (hAgree a l2 l1 hb ha).symm
    cases hm : wExprMentionsSelfStackFuel scan2.mentionsTree refsTree selfPos selfAddr wExprDepthFuel
        [peelForallsWExprFuel scan2.rawTree wExprDepthFuel nP ct.typ] with
    | false =>
      rw [hm] at h1 h2; dsimp only at h1 h2
      exact ctorsHaveNested_agree hAgree hraw hmen h12 h21 rest h1 h2
    | true =>
      rw [hm] at h1 h2; dsimp only at h1 h2
      cases hn1 : wExprHasNestedStackFuel scan2.rawTree scan2.mentionsTree scan1.nestedTree scan1.missingTree
          refsTree st₁ selfPos selfAddr wExprDepthFuel
          [peelForallsWExprFuel scan2.rawTree wExprDepthFuel nP ct.typ] with
      | missing => rw [hn1] at h1; exact nomatch h1
      | yes =>
        rw [hn1] at h1; cases h1
        have hne := wExprHasNestedStackFuel_yes_ne_no hAgree h12 wExprDepthFuel _ hn1
        cases hn2 : wExprHasNestedStackFuel scan2.rawTree scan2.mentionsTree scan2.nestedTree scan2.missingTree
            refsTree st₂ selfPos selfAddr wExprDepthFuel
            [peelForallsWExprFuel scan2.rawTree wExprDepthFuel nP ct.typ] with
        | missing => rw [hn2] at h2; exact nomatch h2
        | no => exact absurd hn2 hne
        | yes => rw [hn2] at h2; cases h2; rfl
      | no =>
        rw [hn1] at h1
        cases hn2 : wExprHasNestedStackFuel scan2.rawTree scan2.mentionsTree scan2.nestedTree scan2.missingTree
            refsTree st₂ selfPos selfAddr wExprDepthFuel
            [peelForallsWExprFuel scan2.rawTree wExprDepthFuel nP ct.typ] with
        | missing => rw [hn2] at h2; exact nomatch h2
        | yes =>
          have hne := wExprHasNestedStackFuel_yes_ne_no hAgreeSym h21 wExprDepthFuel _ hn2
          exact absurd hn1 hne
        | no =>
          rw [hn2] at h2
          exact ctorsHaveNested_agree hAgree hraw hmen h12 h21 rest h1 h2

theorem blockIsModeled_cross_shard_deterministic
    {hashWordsFn : ByteList → DigestWords} {st₁ st₂ : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst} {b₁ b₂ : Bool}
    (hAgree : ∀ a lc₁ lc₂,
      constTrieLookup st₁.consts a = some lc₁ →
      constTrieLookup st₂.consts a = some lc₂ → lc₁.c = lc₂.c)
    (h1 : blockIsModeled hashWordsFn st₁ blockAddr c ms = some b₁)
    (h2 : blockIsModeled hashWordsFn st₂ blockAddr c ms = some b₂) :
    b₁ = b₂ := by
  unfold blockIsModeled at h1 h2
  dsimp only at h1 h2
  cases hge2 : Nat.ble 2 (mutsIndcCount ms) with
  | true => rw [hge2] at h1 h2; cases h1; cases h2; rfl
  | false =>
    rw [hge2] at h1 h2; dsimp only at h1 h2
    cases heq1 : Nat.beq (mutsIndcCount ms) 1 with
    | false => rw [heq1] at h1 h2; cases h1; cases h2; rfl
    | true =>
      rw [heq1] at h1 h2; dsimp only at h1 h2
      cases hfi : findFirstIndc 0 ms with
      | none => rw [hfi] at h1; exact nomatch h1
      | some p =>
        obtain ⟨pos, ind⟩ := p
        rw [hfi] at h1 h2; dsimp only at h1 h2
        have htab := buildModelScanTablesAux_agree
          (refsTree := buildIdxDigestTree c.refs) (selfPos := pos)
          (selfAddr := mutMemberProjAddr hashWordsFn blockAddr pos (.indc ind)) hAgree 0
          { rawTree := .empty, mentionsTree := .empty, nestedTree := .empty, missingTree := .empty }
          { rawTree := .empty, mentionsTree := .empty, nestedTree := .empty, missingTree := .empty }
          c.sharing rfl rfl (fun _ h => Or.inl h) (fun _ h => Or.inl h)
        exact ctorsHaveNested_agree hAgree htab.1 htab.2.1 htab.2.2.1 htab.2.2.2 ind.ctors h1 h2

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
private theorem buildAssumedNativeRecCi_shape {trie : FinalTrie .anon}
    {tKey rKey : Key .anon} {indLvls nP nIdx : Nat} {ctorKeys : List (Key .anon)}
    {r : WRec} {cis : List (ConstantInfo .anon)}
    (h : buildAssumedNativeRecCi trie tKey rKey indLvls nP nIdx ctorKeys r = some cis) :
    ∃ cvR mI rP kRules, cis = [.recInfo cvR mI rP kRules] ∧ cvR.name = rKey := by
  unfold buildAssumedNativeRecCi at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  rename_i ciT _
  cases ciT with
  | indInfo cvTa caps =>
    dsimp only at h
    split at h; · exact nomatch h
    rename_i sp _
    cases hsp2 : sp.2 with
    | sort resSort =>
      rw [hsp2] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h
      exact ⟨_, _, _, _, rfl, rfl⟩
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [hsp2] at h; exact nomatch h
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    exact nomatch h

theorem buildAssumedStandaloneRecCis_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {recC : WConstant} {r : WRec} {trie : FinalTrie .anon}
    {natOps : Bool} {cis : List (ConstantInfo .anon)} {env X : Env .anon}
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedStandaloneRecCis rt hashWordsFn st addr recC r trie natOps = some cis)
    (hOwn : ∀ cvR mI rP kRules, cis = [.recInfo cvR mI rP kRules] →
      X.find? cvR.name = some (.recInfo cvR mI rP kRules)) :
    CoherentAssumed env X cis := by
  unfold buildAssumedStandaloneRecCis at hb
  dsimp only at hb
  cases hbk : basisKindOfRoleKey? (keyOfAddrWith rt st.modelKeys addr) with
  | some bk =>
    rw [hbk] at hb; dsimp only at hb
    split at hb
    · cases hb
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · exact nomatch hb
  | none =>
    rw [hbk] at hb; dsimp only at hb
    cases hlk : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
    | some _ =>
      rw [hlk] at hb; cases hb
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | none =>
      rw [hlk] at hb; dsimp only at hb
      split at hb; · exact nomatch hb
      cases hm : majorIndInfo rt hashWordsFn st recC r with
      | none => rw [hm] at hb; exact nomatch hb
      | some mInfo =>
        rw [hm] at hb; dsimp only at hb
        cases hsf : mInfo.singleFormer with
        | true =>
          rw [hsf] at hb; dsimp only at hb
          obtain ⟨cvR, mI, rP, kRules, rfl, hname⟩ := buildAssumedNativeRecCi_shape hb
          have hX := hOwn cvR mI rP kRules rfl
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
            change cvR.name ≠ projTableName T
            rw [hname]; exact hNotPt T
        | false =>
          rw [hsf] at hb; dsimp only at hb
          split at hb; · exact nomatch hb
          cases hfin : finalizeAssumedExpr trie _ natOps with
          | none => rw [hfin] at hb; exact nomatch hb
          | some kty =>
            rw [hfin] at hb; dsimp only at hb
            cases hrules : buildAssumedRecRules trie _ _ _ kty _ _ false 1 mInfo.ctorKeys r.rules natOps with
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
    (e eA : Expr .anon) (natOps : Bool := true) :
    finalizeAssumedExpr trie₀ (.okUnannot e) natOps = some eA ↔
      annotateFinal claimKernelFuel (mkFinalEnvAt0With natOps trie₀) false 0 e = .ok eA := by
  unfold finalizeAssumedExpr
  dsimp only
  cases annotateFinal claimKernelFuel (mkFinalEnvAt0With natOps trie₀) false 0 e with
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
  split at hb; · exact nomatch hb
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
    rw [hqs] at hb; dsimp only at hb
    split at hb
    · cases hb; exact hQuot hqs
    · exact nomatch hb
  | false =>
    rw [hqs] at hb; dsimp only at hb
    split at hb; · exact nomatch hb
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
  split at hb; · exact nomatch hb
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
      split at hb; · exact nomatch hb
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
        cases hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
          have hqEq := buildAssumedSingletonCis_quot_eq hinfo hb
          subst hqEq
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
          split at hbUn; · exact nomatch hbUn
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
                  split at hbUn; · exact nomatch hbUn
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
    dsimp only [annotateWExprSlotFuel, annotateWExprSlotAppFuel, annotateWExprSlotBinderFuel, annotateWExprSlotColdFuel, wBinderNodeToMetaWith?]
    rw [hu]
    rfl
  have hv : ∀ rctx : RootConvCtx,
      lookupBinderTree rctx.rootTree 1 0 = some [.zero 0, .zero 0] →
      idxLevelLookup rctx.actx.conv.univsTree 0 = some .zero →
      convertRootSlotCtx rctx 1 (.lam (.sort 0) (.lam (.var 0) (.var 0))) = .okPre witnessThmVal := by
    intro rctx hlb hu
    unfold convertRootSlotCtx
    rw [hlb, hfw]
    dsimp only [annotateWExprSlotFuel, annotateWExprSlotAppFuel, annotateWExprSlotBinderFuel, annotateWExprSlotColdFuel, wBinderNodeToMetaWith?]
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
  have hnotres : keyListContainsFO reservedBasisNames witnessKey1 = false := rfl
  rw [hkey, hnotres, hnone]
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
  have hno1 : (!(planPushCisIdemp { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
      [witnessCi1]).natAssumed && listHasNatOpRoleFO [witnessCi1]) = false := rfl
  rw [hno1]; dsimp only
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
  have hnat1 : (planPushCisIdemp { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
      [witnessCi1]).natOps = true := rfl
  rw [hnat1, hbuild4]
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
  rfl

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
  rfl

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
    have hctx0 : mkFinalEnvWith (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts)
        (mkFinalTrie [witnessCi1]) 0 = mkFinalEnv (mkFinalTrie [witnessCi1]) 0 := rfl
    rw [hmkEq, hlen0, hctx0, Nat.zero_add]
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
      (EnvExtCoherent.of_envExt (envExt_empty Env.empty)) hloop1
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
    hx2.find_nonThmProj hres2Find4 rfl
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

/-! # Sharded claim soundness over `VerifySemantics` (from `sb/ixcc-e2e`)

The sections below come from the incoming side's rewrite of this module (`7c6e15a064`): an
execution-coupled step contract (`ShardedStepsSound`, `ShardedLeafContract`), soundness of
`execInterleavedFinalLoop` / `runInterleavedWith`, `SeedStoredInEnvOfLoaded`, the sharded
`verify_{check,checkEnv,eval}_sharded_semantic` headlines and the unified `verify_kernel_semantic`.
They are kept beside the declarations above, which they do not replace. -/

section ShardedOverVerifySemantics

open IxCCAiur.IxVM.Soundness (KernelModelBundle kernelModelBundle_of_envModelT)
open IxCCAiur.IxVM.VerifySemantics

/-! ## Section 1: Execution-Coupled Sharded Step Contract -/

/-- Execution-coupled soundness contract along an actual `execInterleavedFinalLoop` run:
constrains only the concrete `(ctx, limit, env)` reached at each step. -/
inductive ShardedStepsSound (V : Type w) [SetTheory V]
    (ev : Evidences .anon) :
    FinalEnv .anon × Nat × Env .anon → List InterleavedStep → Prop where
  | nil (st : FinalEnv .anon × Nat × Env .anon) :
      ShardedStepsSound V ev st []
  | assumed {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon}
      {cis : List (ConstantInfo .anon)} {rest : List InterleavedStep} :
      advanceAssumedListFinal (ctx, limit, env) cis = some (ctx1, limit1, env1) →
      EnvModelT V .verified env1 →
      ShardedStepsSound V ev (ctx1, limit1, env1) rest →
      ShardedStepsSound V ev (ctx, limit, env) (.assumed cis :: rest)
  | owned {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon}
      {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep} :
      PrimEnableValid ctx.prim env →
      checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds = .ok (ctx1, limit1, env1) →
      ShardedStepsSound V ev (ctx1, limit1, env1) rest →
      ShardedStepsSound V ev (ctx, limit, env) (.owned ds effPre :: rest)

/-- Constructor for an `.owned` step when `ctx.prim = PrimEnable.none` (validators `3`/`10`). -/
theorem ShardedStepsSound.owned_of_primNone {V : Type w} [SetTheory V]
    {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon}
    {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep}
    (hp : ctx.prim = PrimEnable.none)
    (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds = .ok (ctx1, limit1, env1))
    (hrest : ShardedStepsSound V ev (ctx1, limit1, env1) rest) :
    ShardedStepsSound V ev (ctx, limit, env) (.owned ds effPre :: rest) :=
  .owned (hp ▸ PrimEnableValid.none env) hchk hrest

/-- Constructor for an `.owned` step when `env` extends a `Binding`-certified environment `envB`
satisfying `PrimEqnEnv envB` (validators `4`/`11`). -/
theorem ShardedStepsSound.owned_of_bindingExt {V : Type w} [SetTheory V]
    {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envB env env1 : Env .anon}
    {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB)
    (hext : EnvExt envB env)
    (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds = .ok (ctx1, limit1, env1))
    (hrest : ShardedStepsSound V ev (ctx1, limit1, env1) rest) :
    ShardedStepsSound V ev (ctx, limit, env) (.owned ds effPre :: rest) :=
  .owned (PrimEqnsBridge.primEnableValid_of_primEqnEnv_weaken hpe hext ctx.prim) hchk hrest

/-- Per-leaf sharded contract for `ClaimVerify.runInterleavedWith allowNativePrims rt blake3PureWords st`:
binds `ShardedStepsSound` directly to the exact `(planned, steps)` planned from `(rt, st)`. -/
def ShardedLeafContract (V : Type w) [SetTheory V]
    (allowNativePrims : Bool) (rt : WRoleTable) (st : LoadedEnv) : Prop :=
  ∀ planned steps,
    let evRes := resolveEvEntries rt blake3PureWords st rt.evidence
    planInterleavedLoop rt blake3PureWords st evRes.2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
      some (planned, steps) →
    let final := mkFinalTrie planned
    let prim := match allowNativePrims with
      | true => primEnableForPlan final steps
      | false => PrimEnable.none
    let ctx0 := mkFinalEnvWithPrim prim final 0
    ShardedStepsSound V evRes.1 (ctx0, 0, Env.empty) steps

/-! ## Section 2: `execInterleavedFinalLoop` and `runInterleavedWith` Soundness -/

/-- Execution-coupled soundness of `execInterleavedFinalLoop` under `ShardedStepsSound`. -/
theorem execInterleavedFinalLoop_sound (V : Type w) [SetTheory V] {ev : Evidences .anon} :
    ∀ (steps : List InterleavedStep)
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      execInterleavedFinalLoop ev (ctx, limit, env) steps = some (ctx', limit', env') →
      ShardedStepsSound V ev (ctx, limit, env) steps →
      NoLateAux ctx.trie limit' →
      EnvModelT V .verified env →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      EnvModelT V .verified env'
  | [], ctx, ctx', limit, limit', env, env', hinv, hag, hcaps, hrc, h, _, hnlaEnd, hm => by
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hm⟩
  | step :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, hcaps, hrc, h, hss, hnlaEnd, hm => by
    unfold execInterleavedFinalLoop at h
    cases step with
    | assumed cis =>
      dsimp only at h
      cases hadv : advanceAssumedListFinal (ctx, limit, env) cis with
      | none => rw [hadv] at h; exact nomatch h
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at h
        cases hss with
        | assumed hadv' hm1 hrest =>
          have hstEq : (ctx1, limit1, env1) = _ := Option.some.inj (hadv.symm.trans hadv')
          obtain ⟨rfl, rfl, rfl⟩ := hstEq
          obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, _, _⟩ :=
            advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
          have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
          have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
          have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
          have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
          obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hm2⟩ :=
            execInterleavedFinalLoop_sound V rest hinv1 hag1' hcaps1 hrc1 h hrest hnlaEnd1 hm1
          exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
            hcaps2, hrc2, hfa2, hm2⟩
    | owned ds effPre =>
      dsimp only at h
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, env) ds with
      | error _ => rw [hchk] at h; exact nomatch h
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at h
        cases hss with
        | owned hprim hchk' hrest =>
          have hstEq : (ctx1, limit1, env1) = _ := SilentM.ok.inj (hchk.symm.trans hchk')
          obtain ⟨rfl, rfl, rfl⟩ := hstEq
          obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
          have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
          obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
          have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
          have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
          obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hm1⟩ :=
            checkDeclsTrieFinalLoop_envModelT hinv hag hnlaLim1 hcaps hrc hprim hm hchk
          have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
          obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hm2⟩ :=
            execInterleavedFinalLoop_sound V rest hinv1 hag1' hcaps1 hrc1 h hrest hnlaEnd1 hm1
          exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
            hcaps2, hrc2, hfa2, hm2⟩

/-- Soundness of `ClaimVerify.runInterleavedWith` under `ShardedLeafContract`:
delivers `FinalTrieInv`, `FinalEnvAgree`, bi-directional `finalFind? = env.find?`,
`RecCtorsResolved`, `EnvModelT V .verified env`, `KernelModelBundle V env`,
`Nonempty (Ix.Kernel.Model V env)`, and `Ix.Kernel.Consistent env`. -/
theorem runInterleavedWith_sound (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : WRoleTable} {st : LoadedEnv}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (hContract : ShardedLeafContract V allowNativePrims rt st)
    (h : runInterleavedWith allowNativePrims rt blake3PureWords st = some (ctx, env)) :
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (allowNativePrims = false → ctx.prim = PrimEnable.none) := by
  unfold runInterleavedWith at h
  dsimp only at h
  cases hplan : planInterleavedLoop rt blake3PureWords st
      (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h
    dsimp only at h
    have hss := hContract planned steps hplan
    dsimp only at hss
    have hcore (prim : PrimEnable)
        (hssP : ShardedStepsSound V (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0, 0, Env.empty) steps)
        (hExec : (match execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
            (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0, 0, Env.empty) steps with
          | none => none
          | some (ctx', limit', env') =>
            match Nat.beq limit' planned.length with
            | true => some (ctx', env')
            | false => none) = some (ctx, env)) :
        FinalTrieInv ctx.trie ∧
        FinalEnvAgree env ctx ∧
        (∀ k, finalFind? ctx.trie k = env.find? k) ∧
        RecCtorsResolved env ∧
        EnvModelT V .verified env ∧
        KernelModelBundle V env ∧
        Nonempty (Ix.Kernel.Model V env) ∧
        Ix.Kernel.Consistent env ∧
        ctx.prim = prim := by
      cases hexec : execInterleavedFinalLoop
          (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0, 0, Env.empty) steps with
      | none => rw [hexec] at hExec; exact nomatch hExec
      | some fin =>
        obtain ⟨ctx', limit', env'⟩ := fin
        rw [hexec] at hExec
        dsimp only at hExec
        cases hlim : Nat.beq limit' planned.length with
        | false => rw [hlim] at hExec; exact nomatch hExec
        | true =>
          rw [hlim] at hExec
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hExec)
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          subst hlimEq
          have hinv0 : FinalTrieInv (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0).trie :=
            mkFinalTrie_inv planned
          have hag0 : EnvAgree (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0).trie 0 Env.empty :=
            mkFinalTrie_agree planned
          have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) Env.empty :=
            FinalCapsMatch.mkFinalEnvWithPrim (prim := prim) hag0
          have hnlaEnd : NoLateAux (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0).trie planned.length :=
            NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound planned hf)
          obtain ⟨htEq, hpEq, _, hag', _, hrc', hfa', hm'⟩ :=
            execInterleavedFinalLoop_sound V steps hinv0 hag0 hcaps0 RecCtorsResolved.empty
              hexec hssP hnlaEnd EnvModelT.empty
          have hinv' : FinalTrieInv ctx'.trie := htEq ▸ hinv0
          have hfind : ∀ k, finalFind? ctx'.trie k = env'.find? k := by
            intro k
            rw [htEq]
            exact finalFind?_eq_env_find?_of_bound hag' rfl k
          have hB := kernelModelBundle_of_envModelT V hm'
          obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
          exact ⟨hinv', hfa', hfind, hrc', hm', hB, hMod, hCons, hpEq⟩
    cases allowNativePrims with
    | false =>
      dsimp only at h hss
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcore PrimEnable.none hss h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => h9⟩
    | true =>
      dsimp only at h hss
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
        hcore (primEnableForPlan (mkFinalTrie planned) steps) hss h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun hf => nomatch hf⟩

/-! ## Section 3: Non-Vacuous Sharded Seed Storage (`SeedStoredInEnvOfLoaded`) -/

/-- Concrete, non-vacuous seed coverage predicate tied to the loaded store `st`:
the seed `addr` is present in `st.consts` and its strict role-table key(s) — including
every member and constructor projection of a non-empty `.muts` block — are present in `env`.
Strictly false on `Env.empty`. -/
def SeedStoredInEnvOfLoaded (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon)
    (addr : DigestWords) : Prop :=
  ∃ lc, constTrieLookup st.consts addr = some lc ∧
    match lc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords addr idx m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords addr idx ct.cidx)) = some ci
        | .defn _ | .recr _ => True)
    | _ =>
      ∃ ci, env.find? (keyOfAddr rt addr) = some ci

/-- Anti-vacuity: `Env.empty` never satisfies `SeedStoredInEnvOfLoaded`. -/
theorem not_seedStoredInEnvOfLoaded_empty {rt : WRoleTable} {st : LoadedEnv} {addr : DigestWords} :
    ¬ SeedStoredInEnvOfLoaded rt st Env.empty addr := by
  rintro ⟨lc, _, hstore⟩
  cases hinfo : lc.c.info with
  | muts ms =>
    rw [hinfo] at hstore
    obtain ⟨hne, hall⟩ := hstore
    cases ms with
    | nil => exact hne rfl
    | cons m _ =>
      obtain ⟨⟨_, hci⟩, _⟩ := hall 0 m rfl
      exact nomatch hci
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at hstore
    obtain ⟨_, hci⟩ := hstore
    exact nomatch hci

/-- Every environment witnessing `SeedStoredInEnvOfLoaded` is strictly non-empty (`env.consts ≠ []`). -/
theorem seedStoredInEnvOfLoaded_env_nonempty {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon}
    {addr : DigestWords} (h : SeedStoredInEnvOfLoaded rt st env addr) :
    env.consts ≠ [] := by
  intro hemp
  cases env with
  | mk consts =>
    dsimp only at hemp
    subst hemp
    exact not_seedStoredInEnvOfLoaded_empty h

private theorem seedCtorsStored_sound_loaded {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : DigestWords} {idx : Nat}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ctors : List WCtor},
      seedCtorsStored rt blake3PureWords trie blockAddr idx ctors = true →
      ∀ ct ∈ ctors,
        ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr idx ct.cidx)) = some ci
  | [], _, _, hm => nomatch hm
  | ct :: rest, h, ct', hm => by
    unfold seedCtorsStored at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr idx ct.cidx))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases hm with
      | head =>
        rw [hfind] at hs
        exact Option.isSome_iff_exists.mp hs
      | tail _ htl => exact seedCtorsStored_sound_loaded hfind h ct' htl

private theorem seedMutsStored_sound_loaded {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : DigestWords}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ms : List WMutConst} (base : Nat),
      seedMutsStored rt blake3PureWords trie blockAddr base ms = true →
      ∀ (i : Nat) (m : WMutConst), ms[i]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords blockAddr (base + i) m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr (base + i) ct.cidx)) = some ci
        | .defn _ | .recr _ => True
  | [], _, _, _, _, hget => by simp at hget
  | m :: rest, base, h, i, m', hget => by
    unfold seedMutsStored at h
    dsimp only at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutMemberProjAddr blake3PureWords blockAddr base m))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases m with
      | indc ind =>
        dsimp only at h
        cases hct : seedCtorsStored rt blake3PureWords trie blockAddr base ind.ctors with
        | false => rw [hct] at h; exact nomatch h
        | true =>
          rw [hct] at h
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            rw [Nat.add_zero]
            rw [hfind] at hs
            exact ⟨Option.isSome_iff_exists.mp hs, seedCtorsStored_sound_loaded hfind hct⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hget
            have ih := seedMutsStored_sound_loaded hfind (Nat.succ base) h j m' hget
            have heq : Nat.succ base + j = base + Nat.succ j := by omega
            rw [heq] at ih
            exact ih
      | defn _ | recr _ =>
        dsimp only at h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rw [Nat.add_zero]
          rw [hfind] at hs
          exact ⟨Option.isSome_iff_exists.mp hs, trivial⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          have ih := seedMutsStored_sound_loaded hfind (Nat.succ base) h j m' hget
          have heq : Nat.succ base + j = base + Nat.succ j := by omega
          rw [heq] at ih
          exact ih

theorem seedStored_sound_loaded {rt : WRoleTable} {st : LoadedEnv}
    {trie : FinalTrie .anon} {env : Env .anon} {addr : DigestWords}
    (hfind : ∀ k, finalFind? trie k = env.find? k)
    (hseed : seedStored rt blake3PureWords st trie addr = true) :
    SeedStoredInEnvOfLoaded rt st env addr := by
  unfold seedStored at hseed
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at hseed; exact nomatch hseed
  | some lc =>
    rw [hlk] at hseed; dsimp only at hseed
    refine ⟨lc, hlk, ?_⟩
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hseed
      cases ms with
      | nil => exact nomatch hseed
      | cons _ _ =>
        refine ⟨by simp, fun idx m' hget => ?_⟩
        have hs := seedMutsStored_sound_loaded hfind 0 hseed idx m' hget
        simpa only [Nat.zero_add] using hs
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hseed
      rw [hfind] at hseed
      exact Option.isSome_iff_exists.mp hseed

theorem seedsStored_sound_loaded {rt : WRoleTable} {st : LoadedEnv}
    {trie : FinalTrie .anon} {env : Env .anon}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {seeds : List DigestWords},
      seedsStored rt blake3PureWords st trie seeds = true →
      ∀ a ∈ seeds, SeedStoredInEnvOfLoaded rt st env a
  | [], _, _, hm => nomatch hm
  | a :: rest, h, a', hm => by
    unfold seedsStored at h
    cases h1 : seedStored rt blake3PureWords st trie a with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h
      cases hm with
      | head => exact seedStored_sound_loaded hfind h1
      | tail _ htl => exact seedsStored_sound_loaded hfind h a' htl

/-- `checkEvalEnvPair ctx inKey outKey = 1` guarantees both `inKey` and `outKey` exist in `env`,
making `env.consts ≠ []` unconditional even for sharded `Eval` claims. -/
theorem checkEvalEnvPair_keys_present {ctx : FinalEnv .anon} {env : Env .anon}
    {inKey outKey : Key .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (h : checkEvalEnvPair ctx inKey outKey = 1) :
    (∃ ciIn, env.find? inKey = some ciIn) ∧
    (∃ ciOut, env.find? outKey = some ciOut) ∧
    env.consts ≠ [] := by
  unfold checkEvalEnvPair at h
  cases hin : finalFind? ctx.trie inKey with
  | none =>
    rw [hin] at h
    simp [evalInputConst?] at h
  | some ciIn =>
    rw [hin] at h
    cases heIn : evalInputConst? (some ciIn) with
    | none => rw [heIn] at h; exact nomatch h
    | some pIn =>
      rw [heIn] at h
      cases hout : finalFind? ctx.trie outKey with
      | none =>
        rw [hout] at h
        simp [evalOutputConst?] at h
      | some ciOut =>
        rw [hfind inKey] at hin
        rw [hfind outKey] at hout
        refine ⟨⟨ciIn, hin⟩, ⟨ciOut, hout⟩, ?_⟩
        intro hemp
        cases env with
        | mk consts =>
          dsimp only at hemp
          subst hemp
          exact nomatch hin

/-! ## Section 4: Sharded `IxCCAiur.IxVM.verify` Soundness & Unified Headline -/

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P := by cases h

/-- Exact semantic conclusion of an accepted sharded `Check` claim (`pAsm.hasAddr = true`). -/
def CheckShardedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext)
    (pTarget : ParseAddrWords) (pAsm : ParseOptAddrWords)
    (rt : WRoleTable) (st : LoadedEnv) (asmLeaves : List DigestWords)
    (ctx : FinalEnv .anon) (env : Env .anon),
    hdr = parseClaimHeader p.claim ∧
    hdr.ok = true ∧
    hdr.kind = .check ∧
    isCheckValidator hdr.validator = true ∧
    pCtx = parseClaimContext hdr.rest ∧ pCtx.ok = true ∧
    pTarget = parseAddrWords pCtx.rest ∧ pTarget.ok = true ∧
    pAsm = parseOptAddrWords pTarget.rest ∧ pAsm.ok = true ∧
    pAsm.hasAddr = true ∧
    (hdr.validator = 3 ∨ hdr.validator = 4 → pAsm.rest = .nil) ∧
    (hdr.validator = 10 ∨ hdr.validator = 11 →
      ∃ (pEval : ParseAddrWords) (evalLeaves : List DigestWords),
        pEval = parseAddrWords pAsm.rest ∧ pEval.ok = true ∧ pEval.rest = .nil ∧
        AuthATreeIn p pEval.addr evalLeaves ∧ evalLeaves ≠ []) ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    AuthATreeIn p pAsm.addr asmLeaves ∧
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    SeedStoredInEnvOfLoaded rt st env pTarget.addr

/-- Exact semantic conclusion of an accepted sharded `CheckEnv` claim (`pAsm.hasAddr = true`). -/
def CheckEnvShardedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext)
    (pRoot : ParseAddrWords) (pAsm : ParseOptAddrWords)
    (rt : WRoleTable) (st : LoadedEnv)
    (seeds asmLeaves : List DigestWords)
    (ctx : FinalEnv .anon) (env : Env .anon),
    hdr = parseClaimHeader p.claim ∧
    hdr.ok = true ∧
    hdr.kind = .checkEnv ∧
    isCheckValidator hdr.validator = true ∧
    pCtx = parseClaimContext hdr.rest ∧ pCtx.ok = true ∧
    pRoot = parseAddrWords pCtx.rest ∧ pRoot.ok = true ∧
    pAsm = parseOptAddrWords pRoot.rest ∧ pAsm.ok = true ∧
    pAsm.hasAddr = true ∧
    (hdr.validator = 3 ∨ hdr.validator = 4 → pAsm.rest = .nil) ∧
    (hdr.validator = 10 ∨ hdr.validator = 11 →
      ∃ (pEval : ParseAddrWords) (evalLeaves : List DigestWords),
        pEval = parseAddrWords pAsm.rest ∧ pEval.ok = true ∧ pEval.rest = .nil ∧
        AuthATreeIn p pEval.addr evalLeaves ∧ evalLeaves ≠ []) ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    AuthATreeIn p pRoot.addr seeds ∧
    seeds ≠ [] ∧
    AuthATreeIn p pAsm.addr asmLeaves ∧
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ a ∈ seeds, SeedStoredInEnvOfLoaded rt st env a)

/-- Exact semantic conclusion of an accepted sharded `Eval` claim (`pAsm.hasAddr = true`). -/
def EvalShardedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext)
    (pIn pOut : ParseAddrWords) (pAsm : ParseOptAddrWords)
    (rt : WRoleTable) (_st : LoadedEnv) (asmLeaves : List DigestWords)
    (ctx : FinalEnv .anon) (env : Env .anon),
    hdr = parseClaimHeader p.claim ∧
    hdr.ok = true ∧
    hdr.kind = .eval ∧
    hdr.validator = 3 ∧
    pCtx = parseClaimContext hdr.rest ∧ pCtx.ok = true ∧
    pIn = parseAddrWords pCtx.rest ∧ pIn.ok = true ∧
    pOut = parseAddrWords pIn.rest ∧ pOut.ok = true ∧
    pAsm = parseOptAddrWords pOut.rest ∧ pAsm.ok = true ∧
    pAsm.hasAddr = true ∧
    pAsm.rest = .nil ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    AuthATreeIn p pAsm.addr asmLeaves ∧
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    ctx.prim = PrimEnable.none ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    checkEvalEnvPair ctx (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr) = 1 ∧
    (∃ ciIn, env.find? (keyOfAddr rt pIn.addr) = some ciIn) ∧
    (∃ ciOut, env.find? (keyOfAddr rt pOut.addr) = some ciOut)

private theorem axiomsTreeOkStore_sound_cs {p : VerifyParams} {hasAx : Bool} {axAddr : DigestWords}
    (h : axiomsTreeOkStore p.index hasAx axAddr = true) :
    hasAx = true → ∃ leaves, AuthATreeIn p axAddr leaves := by
  intro hT
  subst hT
  unfold axiomsTreeOkStore at h
  dsimp only at h
  cases hres : loadAssumptionTreeStore p.index axAddr with
  | mk ok leaves =>
    rw [hres] at h
    dsimp only at h
    subst h
    exact ⟨digestWordsListToList leaves, loadAssumptionTreeStore_sound hres rfl⟩

private theorem trailingEvalRoot_sound_cs {p : VerifyParams} {validator : Nat} {rest : ByteList}
    (htr : checkTrailingEvalRootStore p.index validator rest = true) :
    (validator = 3 ∨ validator = 4 → rest = .nil) ∧
    (validator = 10 ∨ validator = 11 →
      ∃ (pEval : ParseAddrWords) (evalLeaves : List DigestWords),
        pEval = parseAddrWords rest ∧ pEval.ok = true ∧ pEval.rest = .nil ∧
        AuthATreeIn p pEval.addr evalLeaves ∧ evalLeaves ≠ []) := by
  refine ⟨fun hv => (checkTrailingEvalRootStore_3_4 hv).mp htr, fun hv => ?_⟩
  obtain ⟨pEval, evalRes, hpEq, hok, hrest, hload, heok, hne⟩ :=
    (checkTrailingEvalRootStore_10_11 hv).mp htr
  have hAuth := loadAssumptionTreeStore_sound hload heok
  have hListNe : digestWordsListToList evalRes.leaves ≠ [] := by
    cases hlv : evalRes.leaves with
    | nil => exact absurd hlv hne
    | cons _ _ => simp [digestWordsListToList]
  exact ⟨pEval, digestWordsListToList evalRes.leaves, hpEq.symm, hok, hrest, hAuth, hListNe⟩

/-- Sharded `Check` soundness directly from `IxCCAiur.IxVM.verify = 1`, parameterized by
`ShardedLeafContract` at the frontier `(rt, st)` returned by `claimStoreFrontier`. -/
theorem verify_check_sharded_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    {rt0 : WRoleTable} {st0 : LoadedEnv}
    (hFront : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = some (rt0, st0))
    (hContract : ShardedLeafContract V
      (validatorAllowsNativePrims (parseClaimHeader p.claim).validator) rt0 st0) :
    CheckShardedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact absurd_zero_eq_one h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    cases hhdr : parseClaimHeader p.claim with
    | mk ok kind validator rest =>
      rw [hhdr] at h hKind hContract
      dsimp only at h hKind hContract
      cases ok with
      | false => exact absurd_zero_eq_one h
      | true =>
        dsimp only at h
        subst hKind
        dsimp only at h
        unfold claimStoreFrontier at hFront
        rw [hrc] at hFront
        dsimp only at hFront
        rw [hhdr] at hFront
        dsimp only at hFront
        unfold verifyCheckStore at h
        unfold checkStoreFrontier at hFront
        cases hprep : prepareCheckStore p.index validator rest with
        | none => rw [hprep] at h; exact absurd_zero_eq_one h
        | some pk =>
          rw [hprep] at h hFront
          cases pk with
          | selfContained _ _ _ _ _ _ => exact nomatch hFront
          | compositional rt st seeds =>
            dsimp only at h hFront
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hFront)
            cases hrun : runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
            | none => rw [hrun] at h; exact absurd_zero_eq_one h
            | some res =>
              obtain ⟨ctx, env⟩ := res
              rw [hrun] at h; dsimp only at h
              cases hss : seedsStored rt blake3PureWords st ctx.trie seeds with
              | false => rw [hss] at h; exact absurd_zero_eq_one h
              | true =>
                rw [hss] at h
                unfold prepareCheckStore at hprep
                cases hv : isCheckValidator validator with
                | false => rw [hv] at hprep; exact nomatch hprep
                | true =>
                  rw [hv] at hprep; dsimp only at hprep
                  cases hpCtx : parseClaimContext rest with
                  | mk cok bAddr hasAx axAddr crest =>
                    rw [hpCtx] at hprep; dsimp only at hprep
                    cases cok with
                    | false => exact nomatch hprep
                    | true =>
                      dsimp only at hprep
                      cases hpTarget : parseAddrWords crest with
                      | mk tok tAddr trest =>
                        rw [hpTarget] at hprep; dsimp only at hprep
                        cases tok with
                        | false => exact nomatch hprep
                        | true =>
                          dsimp only at hprep
                          cases hpAsm : parseOptAddrWords trest with
                          | mk aok hasAsm aAddr arest =>
                            rw [hpAsm] at hprep; dsimp only at hprep
                            cases aok with
                            | false => exact nomatch hprep
                            | true =>
                              dsimp only at hprep
                              cases htr : checkTrailingEvalRootStore p.index validator arest with
                              | false => rw [htr] at hprep; exact nomatch hprep
                              | true =>
                                rw [htr] at hprep; dsimp only at hprep
                                cases hax : axiomsTreeOkStore p.index hasAx axAddr with
                                | false => rw [hax] at hprep; exact nomatch hprep
                                | true =>
                                  rw [hax] at hprep; dsimp only at hprep
                                  cases hrt : loadRoleTableStore p.index bAddr with
                                  | none => rw [hrt] at hprep; exact nomatch hprep
                                  | some rt' =>
                                    rw [hrt] at hprep; dsimp only at hprep
                                    cases hinert : addrIsInertRole rt' tAddr with
                                    | true => rw [hinert] at hprep; exact nomatch hprep
                                    | false =>
                                      rw [hinert] at hprep; dsimp only at hprep
                                      cases hasAsm with
                                      | false =>
                                        dsimp only at hprep
                                        repeat any_goals (first | split at hprep | exact nomatch hprep)
                                      | true =>
                                        dsimp only at hprep
                                        cases hasmLoad : loadAssumptionTreeStore p.index aAddr with
                                        | mk asmOk asmLeaves =>
                                          rw [hasmLoad] at hprep; dsimp only at hprep
                                          cases asmOk with
                                          | false => exact nomatch hprep
                                          | true =>
                                            dsimp only at hprep
                                            cases hmem : addrSetContains (addrSetOfDigestWordsList .empty asmLeaves) tAddr with
                                            | true => rw [hmem] at hprep; exact nomatch hprep
                                            | false =>
                                              rw [hmem] at hprep; dsimp only at hprep
                                              cases hprepO : collectOwnedSetEnvStoreFuel p.index rt' false
                                                  (addrSetOfDigestWordsList .empty asmLeaves) .empty claimWalkFuel
                                                  [.enter tAddr false] .empty default with
                                              | none => rw [hprepO] at hprep; exact nomatch hprep
                                              | some po =>
                                                obtain ⟨ownedSet, stPre⟩ := po
                                                rw [hprepO] at hprep; dsimp only at hprep
                                                cases hcol : collectStoreFuel p.index rt' true false
                                                    (addrSetOfDigestWordsList .empty asmLeaves) ownedSet claimWalkFuel
                                                    [.enter tAddr false false] .empty
                                                    { (default : LoadedEnv) with
                                                      consts := stPre.consts, blobs := stPre.blobs,
                                                      recsByMajor := stPre.recsByMajor } with
                                                | none => rw [hcol] at hprep; exact nomatch hprep
                                                | some st1 =>
                                                  rw [hcol] at hprep; dsimp only at hprep
                                                  cases hprom : promoteAssumedModeledLoopStore p.index rt' false .empty
                                                      [tAddr] 8
                                                      (addrSetOfDigestWordsList .empty asmLeaves) ownedSet .empty
                                                      stPre st1 with
                                                  | none => rw [hprom] at hprep; exact nomatch hprep
                                                  | some st2 =>
                                                    rw [hprom] at hprep; dsimp only at hprep
                                                    cases hasmT : addrSetContains st2.assumedSet tAddr with
                                                    | true => rw [hasmT] at hprep; exact nomatch hprep
                                                    | false =>
                                                      rw [hasmT] at hprep; dsimp only at hprep
                                                      cases hprep
                                                      obtain ⟨hinv, hfa, hfind, hrc', hm', hB, hMod, hCons, _⟩ :=
                                                        runInterleavedWith_sound V hContract hrun
                                                      have hSeed :=
                                                        seedsStored_sound_loaded hfind hss tAddr List.mem_cons_self
                                                      obtain ⟨htr34, htr1011⟩ := trailingEvalRoot_sound_cs htr
                                                      exact ⟨hhash, _, _, _, _, rt, st, digestWordsListToList asmLeaves, ctx, env,
                                                        hhdr.symm, rfl, rfl, hv, hpCtx.symm, rfl,
                                                        hpTarget.symm, rfl, hpAsm.symm, rfl, rfl,
                                                        htr34, htr1011,
                                                        axiomsTreeOkStore_sound_cs hax,
                                                        loadRoleTableStore_sound hrt,
                                                        loadAssumptionTreeStore_sound hasmLoad rfl,
                                                        hinv, hfa, hfind, hrc', hm', hB, hMod, hCons, hSeed⟩

/-- Sharded `CheckEnv` soundness directly from `IxCCAiur.IxVM.verify = 1`, parameterized by
`ShardedLeafContract` at the frontier `(rt, st)` returned by `claimStoreFrontier`. -/
theorem verify_checkEnv_sharded_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    {rt0 : WRoleTable} {st0 : LoadedEnv}
    (hFront : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = some (rt0, st0))
    (hContract : ShardedLeafContract V
      (validatorAllowsNativePrims (parseClaimHeader p.claim).validator) rt0 st0) :
    CheckEnvShardedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact absurd_zero_eq_one h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    cases hhdr : parseClaimHeader p.claim with
    | mk ok kind validator rest =>
      rw [hhdr] at h hKind hContract
      dsimp only at h hKind hContract
      cases ok with
      | false => exact absurd_zero_eq_one h
      | true =>
        dsimp only at h
        subst hKind
        dsimp only at h
        unfold claimStoreFrontier at hFront
        rw [hrc] at hFront
        dsimp only at hFront
        rw [hhdr] at hFront
        dsimp only at hFront
        unfold verifyCheckEnvStore at h
        unfold checkEnvStoreFrontier at hFront
        cases hprep : prepareCheckEnvStore p.index validator rest with
        | none => rw [hprep] at h; exact absurd_zero_eq_one h
        | some pk =>
          rw [hprep] at h hFront
          cases pk with
          | selfContained _ _ _ _ _ _ => exact nomatch hFront
          | compositional rt st seeds =>
            dsimp only at h hFront
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hFront)
            cases hrun : runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
            | none => rw [hrun] at h; exact absurd_zero_eq_one h
            | some res =>
              obtain ⟨ctx, env⟩ := res
              rw [hrun] at h; dsimp only at h
              cases hss : seedsStored rt blake3PureWords st ctx.trie seeds with
              | false => rw [hss] at h; exact absurd_zero_eq_one h
              | true =>
                rw [hss] at h
                unfold prepareCheckEnvStore at hprep
                cases hv : isCheckValidator validator with
                | false => rw [hv] at hprep; exact nomatch hprep
                | true =>
                  rw [hv] at hprep; dsimp only at hprep
                  cases hpCtx : parseClaimContext rest with
                  | mk cok bAddr hasAx axAddr crest =>
                    rw [hpCtx] at hprep; dsimp only at hprep
                    cases cok with
                    | false => exact nomatch hprep
                    | true =>
                      dsimp only at hprep
                      cases hpRoot : parseAddrWords crest with
                      | mk rok rAddr rrest =>
                        rw [hpRoot] at hprep; dsimp only at hprep
                        cases rok with
                        | false => exact nomatch hprep
                        | true =>
                          dsimp only at hprep
                          cases hpAsm : parseOptAddrWords rrest with
                          | mk aok hasAsm aAddr arest =>
                            rw [hpAsm] at hprep; dsimp only at hprep
                            cases aok with
                            | false => exact nomatch hprep
                            | true =>
                              dsimp only at hprep
                              cases htr : checkTrailingEvalRootStore p.index validator arest with
                              | false => rw [htr] at hprep; exact nomatch hprep
                              | true =>
                                rw [htr] at hprep; dsimp only at hprep
                                cases hax : axiomsTreeOkStore p.index hasAx axAddr with
                                | false => rw [hax] at hprep; exact nomatch hprep
                                | true =>
                                  rw [hax] at hprep; dsimp only at hprep
                                  cases hrt : loadRoleTableStore p.index bAddr with
                                  | none => rw [hrt] at hprep; exact nomatch hprep
                                  | some rt' =>
                                    rw [hrt] at hprep; dsimp only at hprep
                                    cases hroot : loadAssumptionTreeStore p.index rAddr with
                                    | mk rootOk rootLeaves =>
                                      rw [hroot] at hprep; dsimp only at hprep
                                      cases rootOk with
                                      | false => exact nomatch hprep
                                      | true =>
                                        dsimp only at hprep
                                        cases rootLeaves with
                                        | nil => exact nomatch hprep
                                        | cons s0 srest =>
                                          dsimp only at hprep
                                          cases hinert : anyAddrIsInertRole rt' (digestWordsListToList (.cons s0 srest)) with
                                          | true => rw [hinert] at hprep; exact nomatch hprep
                                          | false =>
                                            rw [hinert] at hprep; dsimp only at hprep
                                            cases hasAsm with
                                            | false =>
                                              dsimp only at hprep
                                              repeat any_goals (first | split at hprep | exact nomatch hprep)
                                            | true =>
                                              dsimp only at hprep
                                              cases hasmLoad : loadAssumptionTreeStore p.index aAddr with
                                              | mk asmOk asmLeaves =>
                                                rw [hasmLoad] at hprep; dsimp only at hprep
                                                cases asmOk with
                                                | false => exact nomatch hprep
                                                | true =>
                                                  dsimp only at hprep
                                                  cases hany : anyDigestInSet (addrSetOfDigestWordsList .empty asmLeaves)
                                                      (digestWordsListToList (.cons s0 srest)) with
                                                  | true => rw [hany] at hprep; exact nomatch hprep
                                                  | false =>
                                                    rw [hany] at hprep; dsimp only at hprep
                                                    cases hprepO : collectOwnedSetEnvStoreFuel p.index rt' true
                                                        (addrSetOfDigestWordsList .empty asmLeaves)
                                                        (addrSetOfDigestWordsList .empty (.cons s0 srest)) claimWalkFuel
                                                        (mkOwnedSetItems true (digestWordsListToList (.cons s0 srest))) .empty default with
                                                    | none => rw [hprepO] at hprep; exact nomatch hprep
                                                    | some po =>
                                                      obtain ⟨ownedSet, stPre⟩ := po
                                                      rw [hprepO] at hprep; dsimp only at hprep
                                                      cases hcol : collectStoreFuel p.index rt' true true
                                                          (addrSetOfDigestWordsList .empty asmLeaves) ownedSet claimWalkFuel
                                                          (mkWorkItems true (digestWordsListToList (.cons s0 srest))) .empty
                                                          { (default : LoadedEnv) with
                                                            consts := stPre.consts, blobs := stPre.blobs,
                                                            recsByMajor := stPre.recsByMajor } with
                                                      | none => rw [hcol] at hprep; exact nomatch hprep
                                                      | some st1 =>
                                                        rw [hcol] at hprep; dsimp only at hprep
                                                        cases hprom : promoteAssumedModeledLoopStore p.index rt' true
                                                            (addrSetOfDigestWordsList .empty (.cons s0 srest))
                                                            (digestWordsListToList (.cons s0 srest)) 8
                                                            (addrSetOfDigestWordsList .empty asmLeaves) ownedSet .empty
                                                            stPre st1 with
                                                        | none => rw [hprom] at hprep; exact nomatch hprep
                                                        | some st2 =>
                                                          rw [hprom] at hprep; dsimp only at hprep
                                                          cases hasmS : anyDigestInSet st2.assumedSet
                                                              (digestWordsListToList (.cons s0 srest)) with
                                                          | true => rw [hasmS] at hprep; exact nomatch hprep
                                                          | false =>
                                                            rw [hasmS] at hprep; dsimp only at hprep
                                                            cases hprep
                                                            obtain ⟨hinv, hfa, hfind, hrc', hm', hB, hMod, hCons, _⟩ :=
                                                              runInterleavedWith_sound V hContract hrun
                                                            have hAllSeeds := seedsStored_sound_loaded hfind hss
                                                            obtain ⟨htr34, htr1011⟩ := trailingEvalRoot_sound_cs htr
                                                            exact ⟨hhash, _, _, _, _, rt, st,
                                                              digestWordsListToList (.cons s0 srest),
                                                              digestWordsListToList asmLeaves, ctx, env,
                                                              hhdr.symm, rfl, rfl, hv, hpCtx.symm, rfl,
                                                              hpRoot.symm, rfl, hpAsm.symm, rfl, rfl,
                                                              htr34, htr1011,
                                                              axiomsTreeOkStore_sound_cs hax,
                                                              loadRoleTableStore_sound hrt,
                                                              loadAssumptionTreeStore_sound hroot rfl,
                                                              by simp [digestWordsListToList],
                                                              loadAssumptionTreeStore_sound hasmLoad rfl,
                                                              hinv, hfa, hfind, hrc', hm', hB, hMod, hCons,
                                                              hAllSeeds⟩

/-- Sharded `Eval` soundness directly from `IxCCAiur.IxVM.verify = 1`, parameterized by
`ShardedLeafContract` at the frontier `(rt, st)` returned by `claimStoreFrontier`. -/
theorem verify_eval_sharded_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .eval)
    {rt0 : WRoleTable} {st0 : LoadedEnv}
    (hFront : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = some (rt0, st0))
    (hContract : ShardedLeafContract V
      (validatorAllowsNativePrims (parseClaimHeader p.claim).validator) rt0 st0) :
    EvalShardedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact absurd_zero_eq_one h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    cases hhdr : parseClaimHeader p.claim with
    | mk ok kind validator rest =>
      rw [hhdr] at h hKind hContract
      dsimp only at h hKind hContract
      cases ok with
      | false => exact absurd_zero_eq_one h
      | true =>
        dsimp only at h
        subst hKind
        dsimp only at h
        unfold claimStoreFrontier at hFront
        rw [hrc] at hFront
        dsimp only at hFront
        rw [hhdr] at hFront
        dsimp only at hFront
        unfold verifyEvalStore at h
        unfold evalStoreFrontier at hFront
        cases hprep : prepareEvalStore p.index validator rest with
        | none => rw [hprep] at h; exact absurd_zero_eq_one h
        | some pe =>
          rw [hprep] at h hFront
          dsimp only at h hFront
          cases hk0 : pe.kernel with
          | selfContained _ _ _ _ _ _ => rw [hk0] at hFront; exact nomatch hFront
          | compositional rt st seeds =>
            rw [hk0] at h hFront
            dsimp only at h hFront
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hFront)
            cases hrun : runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
            | none => rw [hrun] at h; exact absurd_zero_eq_one h
            | some res =>
              obtain ⟨ctx, env⟩ := res
              rw [hrun] at h; dsimp only at h
              unfold prepareEvalStore at hprep
              cases hv : Nat.beq validator 3 with
              | false => rw [hv] at hprep; exact nomatch hprep
              | true =>
                rw [hv] at hprep; dsimp only at hprep
                have hvEq : validator = 3 := Nat.eq_of_beq_eq_true hv
                subst hvEq
                cases hpCtx : parseClaimContext rest with
                | mk cok bAddr hasAx axAddr crest =>
                  rw [hpCtx] at hprep; dsimp only at hprep
                  cases cok with
                  | false => exact nomatch hprep
                  | true =>
                    dsimp only at hprep
                    cases hpIn : parseAddrWords crest with
                    | mk iok inAddr irest =>
                      rw [hpIn] at hprep; dsimp only at hprep
                      cases iok with
                      | false => exact nomatch hprep
                      | true =>
                        dsimp only at hprep
                        cases hpOut : parseAddrWords irest with
                        | mk ook outAddr orest =>
                          rw [hpOut] at hprep; dsimp only at hprep
                          cases ook with
                          | false => exact nomatch hprep
                          | true =>
                            dsimp only at hprep
                            cases hpAsm : parseOptAddrWords orest with
                            | mk aok hasAsm aAddr arest =>
                              rw [hpAsm] at hprep; dsimp only at hprep
                              cases aok with
                              | false => exact nomatch hprep
                              | true =>
                                dsimp only at hprep
                                cases arest with
                                | cons _ _ => exact nomatch hprep
                                | nil =>
                                  dsimp only at hprep
                                  cases hax : axiomsTreeOkStore p.index hasAx axAddr with
                                  | false => rw [hax] at hprep; exact nomatch hprep
                                  | true =>
                                    rw [hax] at hprep; dsimp only at hprep
                                    cases hrt : loadRoleTableStore p.index bAddr with
                                    | none => rw [hrt] at hprep; exact nomatch hprep
                                    | some rt' =>
                                      rw [hrt] at hprep; dsimp only at hprep
                                      cases hasAsm with
                                      | false =>
                                        dsimp only at hprep
                                        cases hmemF : (addrSetContains (addrSetOfDigestWordsList .empty .nil) inAddr ||
                                            addrSetContains (addrSetOfDigestWordsList .empty .nil) outAddr) with
                                        | true => rw [hmemF] at hprep; exact nomatch hprep
                                        | false =>
                                          rw [hmemF] at hprep; dsimp only at hprep
                                          cases hcolF : collectStoreFuel p.index rt' false false
                                              (addrSetOfDigestWordsList .empty .nil) .empty claimWalkFuel
                                              [.enter inAddr false false, .enter outAddr false false] .empty
                                              { (default : LoadedEnv) with
                                                consts := (default : LoadedEnv).consts,
                                                blobs := (default : LoadedEnv).blobs,
                                                recsByMajor := (default : LoadedEnv).recsByMajor } with
                                          | none => rw [hcolF] at hprep; exact nomatch hprep
                                          | some st1 =>
                                            rw [hcolF] at hprep; dsimp only at hprep
                                            cases hasmF : (addrSetContains st1.assumedSet inAddr ||
                                                addrSetContains st1.assumedSet outAddr) with
                                            | true => rw [hasmF] at hprep; exact nomatch hprep
                                            | false =>
                                              rw [hasmF] at hprep; dsimp only at hprep
                                              cases hbdF : buildDeclsFromLoaded rt' blake3PureWords st1 with
                                              | none => rw [hbdF] at hprep; exact nomatch hprep
                                              | some bd =>
                                                obtain ⟨ds, ev, preOk⟩ := bd
                                                rw [hbdF] at hprep; dsimp only at hprep
                                                have hEq := Option.some.inj hprep
                                                rw [← hEq] at hk0
                                                exact nomatch hk0
                                      | true =>
                                        dsimp only at hprep
                                        cases hasmLoad : loadAssumptionTreeStore p.index aAddr with
                                        | mk asmOk asmLeaves =>
                                          rw [hasmLoad] at hprep; dsimp only at hprep
                                          cases asmOk with
                                          | false => exact nomatch hprep
                                          | true =>
                                            dsimp only at hprep
                                            cases hmem : (addrSetContains (addrSetOfDigestWordsList .empty asmLeaves) inAddr ||
                                                addrSetContains (addrSetOfDigestWordsList .empty asmLeaves) outAddr) with
                                            | true => rw [hmem] at hprep; exact nomatch hprep
                                            | false =>
                                              rw [hmem] at hprep; dsimp only at hprep
                                              cases hprepO : collectOwnedSetEnvStoreFuel p.index rt' false
                                                  (addrSetOfDigestWordsList .empty asmLeaves) .empty claimWalkFuel
                                                  [.enter inAddr false, .enter outAddr false] .empty default with
                                              | none => rw [hprepO] at hprep; exact nomatch hprep
                                              | some po =>
                                                obtain ⟨ownedSet, stPre⟩ := po
                                                rw [hprepO] at hprep; dsimp only at hprep
                                                cases hcol : collectStoreFuel p.index rt' true false
                                                    (addrSetOfDigestWordsList .empty asmLeaves) ownedSet claimWalkFuel
                                                    [.enter inAddr false false, .enter outAddr false false] .empty
                                                    { (default : LoadedEnv) with
                                                      consts := stPre.consts, blobs := stPre.blobs,
                                                      recsByMajor := stPre.recsByMajor } with
                                                | none => rw [hcol] at hprep; exact nomatch hprep
                                                | some st1 =>
                                                  rw [hcol] at hprep; dsimp only at hprep
                                                  cases hprom : promoteAssumedModeledLoopStore p.index rt' false .empty
                                                      [inAddr, outAddr] 8
                                                      (addrSetOfDigestWordsList .empty asmLeaves) ownedSet .empty
                                                      stPre st1 with
                                                  | none => rw [hprom] at hprep; exact nomatch hprep
                                                  | some st2 =>
                                                    rw [hprom] at hprep; dsimp only at hprep
                                                    cases hasmIO : (addrSetContains st2.assumedSet inAddr ||
                                                        addrSetContains st2.assumedSet outAddr) with
                                                    | true => rw [hasmIO] at hprep; exact nomatch hprep
                                                    | false =>
                                                      rw [hasmIO] at hprep; dsimp only at hprep
                                                      cases hprep
                                                      dsimp only at hk0 h
                                                      cases hk0
                                                      obtain ⟨hinv, hfa, hfind, hrc', hm', hB, hMod, hCons, hprimNone⟩ :=
                                                        runInterleavedWith_sound V hContract hrun
                                                      have hPrim : ctx.prim = PrimEnable.none :=
                                                        hprimNone (by rfl)
                                                      obtain ⟨hInP, hOutP, _⟩ := checkEvalEnvPair_keys_present hfind h
                                                      exact ⟨hhash, _, _, _, _, _, rt, st,
                                                        digestWordsListToList asmLeaves, ctx, env,
                                                        hhdr.symm, rfl, rfl, rfl, hpCtx.symm, rfl,
                                                        hpIn.symm, rfl, hpOut.symm, rfl, hpAsm.symm, rfl, rfl, rfl,
                                                        axiomsTreeOkStore_sound_cs hax,
                                                        loadRoleTableStore_sound hrt,
                                                        loadAssumptionTreeStore_sound hasmLoad rfl,
                                                        hinv, hfa, hfind, hrc', hPrim, hm', hB, hMod, hCons,
                                                        h, hInP, hOutP⟩

/-- Unified non-vacuous semantic conclusion covering ALL kernel claim kinds
(`Check`, `CheckEnv`, `Eval`, `Binding`), in BOTH self-contained and sharded modes. -/
inductive VerifyKernelSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop where
  | checkSelfContained : CheckSelfContainedSemantic V p d → VerifyKernelSemantic V p d
  | checkEnvSelfContained : CheckEnvSelfContainedSemantic V p d → VerifyKernelSemantic V p d
  | evalSelfContained : EvalSelfContainedSemantic V p d → VerifyKernelSemantic V p d
  | binding : BindingSemantic V p d → VerifyKernelSemantic V p d
  | checkSharded : CheckShardedSemantic V p d → VerifyKernelSemantic V p d
  | checkEnvSharded : CheckEnvShardedSemantic V p d → VerifyKernelSemantic V p d
  | evalSharded : EvalShardedSemantic V p d → VerifyKernelSemantic V p d

/-- **Unified non-vacuous kernel soundness for `IxCCAiur.IxVM.verify`**:
covers both self-contained (`claimStoreFrontier = none`, no sharded assumption needed) and
sharded (`claimStoreFrontier = some (rt, st)`, parameterized by `ShardedLeafContract`) claims
across all four kernel claim variants (`Check`, `CheckEnv`, `Eval`, `Binding`). -/
theorem verify_kernel_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding)
    (hSharded : ∀ rt st,
      claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = some (rt, st) →
      ShardedLeafContract V
        (validatorAllowsNativePrims (parseClaimHeader p.claim).validator) rt st) :
    VerifyKernelSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  cases hFront : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 with
  | none =>
    rcases hKind with hk | hk | hk | hk
    · exact .checkSelfContained (verify_check_selfContained_semantic V h hk hFront)
    · exact .checkEnvSelfContained (verify_checkEnv_selfContained_semantic V h hk hFront)
    · exact .evalSelfContained (verify_eval_selfContained_semantic V h hk hFront)
    · exact .binding (verify_binding_semantic V h hk)
  | some pFront =>
    obtain ⟨rt, st⟩ := pFront
    have hC := hSharded rt st hFront
    rcases hKind with hk | hk | hk | hk
    · exact .checkSharded (verify_check_sharded_semantic V h hk hFront hC)
    · exact .checkEnvSharded (verify_checkEnv_sharded_semantic V h hk hFront hC)
    · exact .evalSharded (verify_eval_sharded_semantic V h hk hFront hC)
    · exact .binding (verify_binding_semantic V h hk)

/-- **Anti-vacuity**: every branch of `VerifyKernelSemantic` authenticates the claim digest
`blake3PureWords p.claim = d` and produces a strictly non-empty environment (`env.consts ≠ []`)
with a full `KernelModelBundle V env`, `Nonempty (Ix.Kernel.Model V env)`, and
`Ix.Kernel.Consistent env`. -/
theorem verifyKernelSemantic_nonempty_env {V : Type w} [SetTheory V]
    {p : VerifyParams} {d : DigestWords}
    (h : VerifyKernelSemantic V p d) :
    blake3PureWords p.claim = d ∧
    ∃ env : Env .anon,
      env.consts ≠ [] ∧
      KernelModelBundle V env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env := by
  cases h with
  | checkSelfContained hS =>
    obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
      verifySelfContainedSemantic_nonempty_env V (VerifySelfContainedSemantic.check hS)
    exact ⟨hS.1, env, hNe, hB, hMod, hCons⟩
  | checkEnvSelfContained hS =>
    obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
      verifySelfContainedSemantic_nonempty_env V (VerifySelfContainedSemantic.checkEnv hS)
    exact ⟨hS.1, env, hNe, hB, hMod, hCons⟩
  | evalSelfContained hS =>
    obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
      verifySelfContainedSemantic_nonempty_env V (VerifySelfContainedSemantic.eval hS)
    exact ⟨hS.1, env, hNe, hB, hMod, hCons⟩
  | binding hS =>
    obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
      verifySelfContainedSemantic_nonempty_env V (VerifySelfContainedSemantic.binding hS)
    exact ⟨hS.1, env, hNe, hB, hMod, hCons⟩
  | checkSharded hS =>
    obtain ⟨hhash, _, _, _, _, _, _, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hB, hMod, hCons, hSeed⟩ := hS
    exact ⟨hhash, env, seedStoredInEnvOfLoaded_env_nonempty hSeed, hB, hMod, hCons⟩
  | checkEnvSharded hS =>
    obtain ⟨hhash, _, _, _, _, _, _, seeds, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hNe, _, _, _, _, _, _, hB, hMod, hCons, hAll⟩ := hS
    cases seeds with
    | nil => exact absurd rfl hNe
    | cons a _ =>
      exact ⟨hhash, env,
        seedStoredInEnvOfLoaded_env_nonempty (hAll a List.mem_cons_self),
        hB, hMod, hCons⟩
  | evalSharded hS =>
    obtain ⟨hhash, _, _, _, _, _, _, _, _, ctx, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hfind, _, _, _, hB, hMod, hCons, hEval, _, _⟩ := hS
    obtain ⟨_, _, hNe⟩ := checkEvalEnvPair_keys_present hfind hEval
    exact ⟨hhash, env, hNe, hB, hMod, hCons⟩

/-! ## Section 5: Constructive Inhabitation of `ShardedLeafContract` -/

/-- `ShardedLeafContract` is constructively inhabited on an empty loaded frontier (validating
consistency of the contract's preconditions). -/
theorem shardedLeafContract_inhabited_empty (V : Type w) [SetTheory V]
    (allowNativePrims : Bool) (rt : WRoleTable) :
    ShardedLeafContract V allowNativePrims rt default := by
  intro planned steps
  dsimp only
  intro hplan
  have hplan' :
      planInterleavedLoop rt blake3PureWords default
        (resolveEvEntries rt blake3PureWords default rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] [] =
      some (planned, steps) := hplan
  unfold planInterleavedLoop at hplan'
  cases hplan'
  exact .nil _

/-- `ShardedLeafContract` is constructively inhabited on the non-empty owned frontier
`witnessStDefn` (1 owned declaration `d₁ : Type 0 := Prop`, zero assumptions), witnessing
non-vacuity on real owned sharded runs. -/
theorem shardedLeafContract_inhabited_defn (V : Type w) [SetTheory V] :
    ShardedLeafContract V false default witnessStDefn := by
  intro planned steps
  dsimp only
  intro hplan
  have hev : resolveEvEntries default blake3PureWords witnessStDefn
      (default : WRoleTable).evidence = ([], true) := rfl
  rw [hev] at hplan ⊢
  dsimp only at hplan ⊢
  have hp := Option.some.inj (hplan.symm.trans plan_witnessDefn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hchk1 : checkDeclTrieFinal claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty)
      witnessDecl1 =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty)
      [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  exact .owned_of_primNone rfl hloop1 (.nil _)

/-- `ShardedLeafContract` is constructively inhabited on the non-empty conditional frontier
`witnessStAssumedAndOwned` (1 assumed constant `d₁ : Type 0 := Prop` discharged from
`witnessStDefn` plus 1 owned declaration `d₄ : Type 0 := d₁`), witnessing non-vacuity on
real sharded frontiers with both `.assumed` and `.owned` steps. -/
theorem shardedLeafContract_inhabited_assumed_and_owned (V : Type w) [SetTheory V] :
    ShardedLeafContract V false default witnessStAssumedAndOwned := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  have hchk1 : checkDeclTrieFinal claimKernelFuel true [] (ctx0_1, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx0_1, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hrun1 : runInterleavedWith false default blake3PureWords witnessStDefn =
      some (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩) := by
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessDefn]; dsimp only [execInterleavedFinalLoop]
    rw [hloop1]; rfl
  have hM1 : EnvModelT V .verified ⟨[witnessCi1]⟩ :=
    (runInterleavedWith_sound V (shardedLeafContract_inhabited_defn V) hrun1).2.2.2.2.1
  intro planned steps
  dsimp only
  intro hplan
  have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
      (default : WRoleTable).evidence = ([], true) := rfl
  rw [hev] at hplan ⊢
  dsimp only at hplan ⊢
  have hp := Option.some.inj (hplan.symm.trans plan_witnessAssumedAndOwned)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1_2 := refreshFinalEnvCaps ctx0_2 1
  have hadv1 : advanceAssumedListFinal (ctx0_2, 0, Env.empty) [witnessCi1] =
      some (ctx1_2, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness4 fk
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) [witnessDecl4] =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  exact .assumed hadv1 hM1 (.owned_of_primNone rfl hloop4 (.nil _))

/-! ## Section 6: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.ConditionalSound.shardedLeafContract_inhabited_defn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardedLeafContract_inhabited_defn

/-- info: 'IxCCAiur.IxVM.ConditionalSound.shardedLeafContract_inhabited_assumed_and_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardedLeafContract_inhabited_assumed_and_owned

/-- info: 'IxCCAiur.IxVM.ConditionalSound.runInterleavedWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runInterleavedWith_sound

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verify_check_sharded_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_sharded_semantic

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verify_checkEnv_sharded_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_sharded_semantic

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verify_eval_sharded_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eval_sharded_semantic

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verify_kernel_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_kernel_semantic

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verifyKernelSemantic_nonempty_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyKernelSemantic_nonempty_env


end ShardedOverVerifySemantics

/-! ## Section 7: Move 1 Constructive Builder Bridges, Native Recursor, `projHeads`, & Synced Plan-Exec -/

section Move1BuilderBridges

/-! ### 7.1 Synchronized Plan-to-Execution Tracking (`PlanAccInv`, `StepsPlanChain`, `ExecPlanSync`) -/

/-- Exact structural invariant maintained across `planInterleavedLoop`'s `PlanAcc`:
`acc.trie` is well-formed, agrees with `acc.env` at slot ceiling `0`, and `acc.revPlanned`
equals `acc.env.consts`. -/
structure PlanAccInv (acc : PlanAcc) : Prop where
  wf : acc.trie.WF
  agree : EnvAgree acc.trie 0 acc.env
  revEq : acc.revPlanned = acc.env.consts

theorem PlanAccInv.empty (natOps natAssumed : Bool) :
    PlanAccInv { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
                 natOps := natOps, natAssumed := natAssumed } where
  wf := KeyTrie.WF_empty
  agree := fun k => by
    show indexedFind? KeyTrie.empty 0 k = Env.empty.find? k
    unfold indexedFind?
    rw [KeyTrie.find?_empty]
    rfl
  revEq := rfl

private theorem PlanAccInv.with_natOps {acc : PlanAcc} (h : PlanAccInv acc) (b : Bool) :
    PlanAccInv { acc with natOps := b } :=
  ⟨h.wf, h.agree, h.revEq⟩

private theorem apply_ite_eq {α β : Type*} (f : α → β) {p : Prop} [Decidable p] {a b : α} {c : β}
    (ha : f a = c) (hb : f b = c) : f (if p then a else b) = c := by
  by_cases h : p <;> simp [h, ha, hb]

private theorem refreshFinalEnvCaps_fields (ctx : FinalEnv .anon) (l : Nat) :
    (refreshFinalEnvCaps ctx l).trie = ctx.trie ∧
    (refreshFinalEnvCaps ctx l).prim = ctx.prim ∧
    (refreshFinalEnvCaps ctx l).natOps = ctx.natOps := by
  unfold refreshFinalEnvCaps
  cases hc : ctx.caps with
  | basic hStr0 hPUnit0 hNatOps =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨apply_ite_eq FinalEnv.trie rfl rfl,
        apply_ite_eq FinalEnv.prim rfl (by simp [FinalEnv.prim, hc]),
        apply_ite_eq FinalEnv.natOps rfl (by simp [FinalEnv.natOps, hc])⟩
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨apply_ite_eq FinalEnv.trie rfl rfl,
        apply_ite_eq FinalEnv.prim rfl (by simp [FinalEnv.prim, hc]),
        apply_ite_eq FinalEnv.natOps rfl (by simp [FinalEnv.natOps, hc])⟩

private theorem disableNatOpsFinalEnv_fields (ctx : FinalEnv .anon) :
    (disableNatOpsFinalEnv ctx).trie = ctx.trie ∧
    (disableNatOpsFinalEnv ctx).prim = ctx.prim ∧
    (disableNatOpsFinalEnv ctx).natOps = false := by
  unfold disableNatOpsFinalEnv
  cases hc : ctx.caps with
  | basic hStr hPU hNO =>
    cases hNO <;> exact ⟨rfl, by simp [FinalEnv.prim, hc], by simp [FinalEnv.natOps, hc]⟩
  | withPrim hStr hPU prim hInt hBool hToBA hDecEq hNO =>
    cases hNO <;> exact ⟨rfl, by simp [FinalEnv.prim, hc], by simp [FinalEnv.natOps, hc]⟩

theorem planPushCisIdemp_inv :
    ∀ (cis : List (ConstantInfo .anon)) (acc : PlanAcc),
      PlanAccInv acc →
      let acc' := planPushCisIdemp acc cis
      PlanAccInv acc' ∧
      acc'.env = installIdempSpec acc.env cis ∧
      acc'.natOps = acc.natOps ∧
      acc'.natAssumed = acc.natAssumed
  | [], acc, hinv => ⟨hinv, rfl, rfl, rfl⟩
  | ci :: rest, acc, hinv => by
    unfold planPushCisIdemp installIdempSpec
    have hag := hinv.agree ci.name
    cases hlk : indexedFind? acc.trie 0 ci.name with
    | some c0 =>
      rw [hlk] at hag
      rw [← hag]
      exact planPushCisIdemp_inv rest acc hinv
    | none =>
      rw [hlk] at hag
      rw [← hag]
      have hinv1 : PlanAccInv
          { acc with
            trie := acc.trie.overlay ci
            env := ⟨ci :: acc.env.consts⟩
            revPlanned := ci :: acc.revPlanned } :=
        { wf := FinalTrie.WF_overlay hinv.wf ci
          agree := EnvAgree.overlay hinv.wf hinv.agree ci
          revEq := congrArg (ci :: ·) hinv.revEq }
      exact planPushCisIdemp_inv rest _ hinv1

theorem planPushCisStrict_inv :
    ∀ (cis : List (ConstantInfo .anon)) (acc acc' : PlanAcc),
      PlanAccInv acc →
      planPushCisStrict acc cis = some acc' →
      PlanAccInv acc' ∧
      acc'.env = ⟨cis.reverse ++ acc.env.consts⟩ ∧
      acc'.natOps = acc.natOps ∧
      acc'.natAssumed = acc.natAssumed
  | [], acc, acc', hinv, h => by
    unfold planPushCisStrict at h
    obtain rfl := Option.some.inj h
    exact ⟨hinv, rfl, rfl, rfl⟩
  | ci :: rest, acc, acc', hinv, h => by
    unfold planPushCisStrict at h
    cases hlk : indexedFind? acc.trie 0 ci.name with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h
      have hinv1 : PlanAccInv
          { acc with
            trie := acc.trie.overlay ci
            env := ⟨ci :: acc.env.consts⟩
            revPlanned := ci :: acc.revPlanned } :=
        { wf := FinalTrie.WF_overlay hinv.wf ci
          agree := EnvAgree.overlay hinv.wf hinv.agree ci
          revEq := congrArg (ci :: ·) hinv.revEq }
      obtain ⟨hinv', henv', hno, hna⟩ := planPushCisStrict_inv rest _ acc' hinv1 h
      refine ⟨hinv', ?_, hno, hna⟩
      rw [henv', List.reverse_cons, List.append_assoc, List.singleton_append]

theorem planDeclCisFinal_inv {pre : Bool} {acc acc' : PlanAcc} {d : Declaration .anon}
    (hinv : PlanAccInv acc)
    (h : planDeclCisFinal pre acc d = some acc') :
    PlanAccInv acc' ∧
    acc'.natOps = acc.natOps ∧
    acc'.natAssumed = acc.natAssumed ∧
    ∃ added, acc'.env = ⟨added ++ acc.env.consts⟩ := by
  unfold planDeclCisFinal at h
  cases hanc : declAnchorOkFO d with
  | false => rw [hanc] at h; exact nomatch h
  | true =>
    rw [hanc] at h; dsimp only at h
    cases d with
    | defnDecl cv value hint =>
      dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
      exact ⟨hi, hno, hna, _, he⟩
    | thmDecl cv value =>
      dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
      exact ⟨hi, hno, hna, _, he⟩
    | opaqueDecl cv value =>
      dsimp only at h
      split at h
      · obtain rfl := Option.some.inj h; exact ⟨hinv, rfl, rfl, [], rfl⟩
      · split at h; · exact nomatch h
        split at h; · exact nomatch h
        obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
        exact ⟨hi, hno, hna, _, he⟩
    | axiomDecl cv =>
      dsimp only at h
      split at h
      · obtain rfl := Option.some.inj h; exact ⟨hinv, rfl, rfl, [], rfl⟩
      · split at h
        · obtain rfl := Option.some.inj h; exact ⟨hinv, rfl, rfl, [], rfl⟩
        · split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h
          · obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
            exact ⟨hi, hno, hna, _, he⟩
          · split at h; · exact nomatch h
            split at h
            · obtain rfl := Option.some.inj h; exact ⟨hinv, rfl, rfl, [], rfl⟩
            · exact nomatch h
    | basisDecl kind =>
      obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
      exact ⟨hi, hno, hna, _, he⟩
    | indDecl block nP =>
      dsimp only at h
      split at h; · exact nomatch h
      split at h
      · obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
        exact ⟨hi, hno, hna, _, he⟩
      · split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
        exact ⟨hi, hno, hna, _, he⟩
    | quotDecl k cv =>
      dsimp only at h
      split at h; · exact nomatch h
      cases k with
      | type =>
        obtain ⟨hi, he, hno, hna⟩ := planPushCisStrict_inv _ acc acc' hinv h
        exact ⟨hi, hno, hna, _, he⟩
      | ctor | lift | ind | sound =>
        obtain rfl := Option.some.inj h; exact ⟨hinv, rfl, rfl, [], rfl⟩

theorem planDeclsFinalLoop_inv {pre : Bool} :
    ∀ (ds : List (Declaration .anon)) {acc acc' : PlanAcc},
      PlanAccInv acc →
      planDeclsFinalLoop pre acc ds = some acc' →
      PlanAccInv acc' ∧
      acc'.natOps = acc.natOps ∧
      acc'.natAssumed = acc.natAssumed ∧
      ∃ added, acc'.env = ⟨added ++ acc.env.consts⟩
  | [], acc, acc', hinv, h => by
    unfold planDeclsFinalLoop at h
    obtain rfl := Option.some.inj h
    exact ⟨hinv, rfl, rfl, [], rfl⟩
  | d :: rest, acc, acc', hinv, h => by
    unfold planDeclsFinalLoop at h
    cases h1 : planDeclCisFinal pre acc d with
    | none => rw [h1] at h; exact nomatch h
    | some acc1 =>
      rw [h1] at h
      obtain ⟨hi1, hno1, hna1, a1, he1⟩ := planDeclCisFinal_inv hinv h1
      obtain ⟨hi2, hno2, hna2, a2, he2⟩ := planDeclsFinalLoop_inv rest hi1 h
      refine ⟨hi2, hno2.trans hno1, hna2.trans hna1, a2 ++ a1, ?_⟩
      rw [he2, he1, List.append_assoc]

/-- One synchronized step record emitted by `planInterleavedLoop`, preserving exact planner
state `(acc, acc')` alongside the wire address `addr ∈ st.order`. -/
inductive StepPlanRecord (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : InterleavedStep → PlanAcc → PlanAcc → Prop where
  | assumed {addr : DigestWords} {emitted emitted' : AddrNatTrie}
      {acc acc' : PlanAcc} {cis : List (ConstantInfo .anon)}
      (hmem : addr ∈ st.order)
      (his : isAssumedStepNode hashWordsFn st addr = true)
      (hstep : stepAssumedAt rt hashWordsFn st emitted addr acc.trie acc.natOps acc.natAssumed =
        some (emitted', cis))
      (hacc' : acc' = (let acc1 := planPushCisIdemp acc cis
        match !acc1.natAssumed && listHasNatOpRoleFO cis with
        | true => { acc1 with natOps := false }
        | false => acc1)) :
      StepPlanRecord rt hashWordsFn st (.assumed cis) acc acc'
  | owned {addr : DigestWords} {emitted emitted' : AddrNatTrie}
      {acc acc' : PlanAcc} {ds : List (Declaration .anon)} {preOk effPre : Bool}
      (hmem : addr ∈ st.order)
      (his : isAssumedStepNode hashWordsFn st addr = false)
      (hbuild : buildOwnedDeclsAt rt hashWordsFn st emitted addr acc.trie acc.natOps =
        some (emitted', ds, preOk))
      (hplan : planDeclsFinalLoop effPre acc ds = some acc')
      (hf42 : effPre = false →
        checkOwnedPreSlotsAt rt hashWordsFn st acc.trie acc'.trie acc.natOps addr = true) :
      StepPlanRecord rt hashWordsFn st (.owned ds effPre) acc acc'

/-- Synchronized chronological chain of `StepPlanRecord`s for `steps`. -/
inductive StepsPlanChain (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : PlanAcc → List InterleavedStep → PlanAcc → Prop where
  | nil (acc : PlanAcc) : StepsPlanChain rt hashWordsFn st acc [] acc
  | cons {acc acc1 acc2 : PlanAcc} {s : InterleavedStep} {rest : List InterleavedStep}
      (hhead : StepPlanRecord rt hashWordsFn st s acc acc1)
      (hrest : StepsPlanChain rt hashWordsFn st acc1 rest acc2) :
      StepsPlanChain rt hashWordsFn st acc (s :: rest) acc2

theorem StepsPlanChain.trans {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {a0 a1 a2 : PlanAcc} {s1 s2 : List InterleavedStep}
    (h1 : StepsPlanChain rt hashWordsFn st a0 s1 a1)
    (h2 : StepsPlanChain rt hashWordsFn st a1 s2 a2) :
    StepsPlanChain rt hashWordsFn st a0 (s1 ++ s2) a2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hh _ ih => exact .cons hh (ih h2)

private theorem listReverseConstInfoAux_eq (xs acc : List (ConstantInfo .anon)) :
    listReverseConstInfoAux xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [listReverseConstInfoAux, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (x :: acc)

private theorem listReverseConstInfo_eq (xs : List (ConstantInfo .anon)) :
    listReverseConstInfo xs = xs.reverse := by
  unfold listReverseConstInfo
  rw [listReverseConstInfoAux_eq, List.append_nil]

private theorem listReverseInterleavedStepAux_eq (xs acc : List InterleavedStep) :
    listReverseInterleavedStepAux xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [listReverseInterleavedStepAux, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (x :: acc)

private theorem listReverseInterleavedStep_eq (xs : List InterleavedStep) :
    listReverseInterleavedStep xs = xs.reverse := by
  unfold listReverseInterleavedStep
  rw [listReverseInterleavedStepAux_eq, List.append_nil]

private theorem listTakeConstInfo_eq :
    ∀ (k : Nat) (xs : List (ConstantInfo .anon)), listTakeConstInfo k xs = xs.take k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (x :: ·) (listTakeConstInfo_eq k xs)

private theorem planInterleavedLoop_planChain_aux
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {evPreOk : Bool} :
    ∀ (addrs : List DigestWords) (emitted : AddrNatTrie)
      (acc0 acc : PlanAcc) (revSteps : List InterleavedStep)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
      (∀ a ∈ addrs, a ∈ st.order) →
      PlanAccInv acc →
      StepsPlanChain rt hashWordsFn st acc0 revSteps.reverse acc →
      planInterleavedLoop rt hashWordsFn st evPreOk emitted acc revSteps addrs =
        some (planned, steps) →
      ∃ accFin,
        PlanAccInv accFin ∧
        StepsPlanChain rt hashWordsFn st acc0 steps accFin ∧
        planned = accFin.env.consts.reverse
  | [], _, acc0, acc, revSteps, planned, steps, _, hinv, hchain, h => by
    unfold planInterleavedLoop at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [listReverseConstInfo_eq, listReverseInterleavedStep_eq, hinv.revEq]
    exact ⟨acc, hinv, hchain, rfl⟩
  | addr :: rest, emitted, acc0, acc, revSteps, planned, steps, hsub, hinv, hchain, h => by
    unfold planInterleavedLoop at h; dsimp only at h
    have hmem : addr ∈ st.order := hsub addr List.mem_cons_self
    have hsub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hsub a (List.mem_cons_of_mem addr ha)
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hstep : stepAssumedAt rt hashWordsFn st emitted addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hstep] at h; exact nomatch h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        obtain ⟨hinv1, _, _, _⟩ := planPushCisIdemp_inv cis acc hinv
        let acc1 := planPushCisIdemp acc cis
        let acc' := match !acc1.natAssumed && listHasNatOpRoleFO cis with
          | true => { acc1 with natOps := false }
          | false => acc1
        have hinv' : PlanAccInv acc' := by
          dsimp only [acc']
          cases (!acc1.natAssumed && listHasNatOpRoleFO cis)
          · exact hinv1
          · exact hinv1.with_natOps false
        cases cis with
        | nil =>
          have haccEq : acc' = acc := by
            simp only [acc', acc1, planPushCisIdemp, listHasNatOpRoleFO, Bool.and_false]
          dsimp only at h
          have hchain' : StepsPlanChain rt hashWordsFn st acc0 revSteps.reverse acc' := by
            rw [haccEq]; exact hchain
          exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc' revSteps planned steps
            hsub' hinv' hchain' h
        | cons c cs =>
          dsimp only at h
          have hrec : StepPlanRecord rt hashWordsFn st (.assumed (c :: cs)) acc acc' :=
            .assumed hmem his hstep rfl
          have hchain' : StepsPlanChain rt hashWordsFn st acc0 (.assumed (c :: cs) :: revSteps).reverse acc' := by
            rw [List.reverse_cons]
            exact hchain.trans (.cons hrec (.nil _))
          exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc'
            (.assumed (c :: cs) :: revSteps) planned steps hsub' hinv' hchain' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : buildOwnedDeclsAt rt hashWordsFn st emitted addr acc.trie acc.natOps with
      | none => rw [hbuild] at h; exact nomatch h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases heff : effPreForDecls preOk evPreOk ds with
        | true =>
          rw [heff] at h; dsimp only at h
          cases hpl : planDeclsFinalLoop true acc ds with
          | none => rw [hpl] at h; exact nomatch h
          | some acc' =>
            rw [hpl] at h; dsimp only at h
            obtain ⟨hinv', _, _, _⟩ := planDeclsFinalLoop_inv ds hinv hpl
            cases ds with
            | nil =>
              have haccEq : acc' = acc := by
                unfold planDeclsFinalLoop at hpl; exact (Option.some.inj hpl).symm
              dsimp only at h
              have hchain' : StepsPlanChain rt hashWordsFn st acc0 revSteps.reverse acc' := by
                rw [haccEq]; exact hchain
              exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc' revSteps planned steps
                hsub' hinv' hchain' h
            | cons d ds' =>
              dsimp only at h
              have hrec : StepPlanRecord rt hashWordsFn st (.owned (d :: ds') true) acc acc' :=
                .owned hmem his hbuild hpl (fun hf => nomatch hf)
              have hchain' : StepsPlanChain rt hashWordsFn st acc0
                  (.owned (d :: ds') true :: revSteps).reverse acc' := by
                rw [List.reverse_cons]
                exact hchain.trans (.cons hrec (.nil _))
              exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc'
                (.owned (d :: ds') true :: revSteps) planned steps hsub' hinv' hchain' h
        | false =>
          rw [heff] at h; dsimp only at h
          cases hpl : planDeclsFinalLoop false acc ds with
          | none => rw [hpl] at h; exact nomatch h
          | some acc' =>
            rw [hpl] at h; dsimp only at h
            obtain ⟨hinv', _, _, _⟩ := planDeclsFinalLoop_inv ds hinv hpl
            cases hok : checkOwnedPreSlotsAt rt hashWordsFn st acc.trie acc'.trie acc.natOps addr with
            | false => rw [hok] at h; exact nomatch h
            | true =>
              rw [hok] at h; dsimp only at h
              cases ds with
              | nil =>
                have haccEq : acc' = acc := by
                  unfold planDeclsFinalLoop at hpl; exact (Option.some.inj hpl).symm
                dsimp only at h
                have hchain' : StepsPlanChain rt hashWordsFn st acc0 revSteps.reverse acc' := by
                  rw [haccEq]; exact hchain
                exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc' revSteps planned steps
                  hsub' hinv' hchain' h
              | cons d ds' =>
                dsimp only at h
                have hrec : StepPlanRecord rt hashWordsFn st (.owned (d :: ds') false) acc acc' :=
                  .owned hmem his hbuild hpl (fun _ => hok)
                have hchain' : StepsPlanChain rt hashWordsFn st acc0
                    (.owned (d :: ds') false :: revSteps).reverse acc' := by
                  rw [List.reverse_cons]
                  exact hchain.trans (.cons hrec (.nil _))
                exact planInterleavedLoop_planChain_aux rest emitted' acc0 acc'
                  (.owned (d :: ds') false :: revSteps) planned steps hsub' hinv' hchain' h

/-- Every successful `planInterleavedLoop` run from `Env.empty` yields a synchronized
`StepsPlanChain` with `PlanAccInv` and `planned = accFin.env.consts.reverse`. -/
theorem planInterleavedLoop_planChain
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {evPreOk allowNativePrims : Bool}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    (h : planInterleavedLoop rt hashWordsFn st evPreOk .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps)) :
    ∃ accFin,
      PlanAccInv accFin ∧
      StepsPlanChain rt hashWordsFn st
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims }
        steps accFin ∧
      planned = accFin.env.consts.reverse :=
  planInterleavedLoop_planChain_aux st.order .empty _ _ [] planned steps
    (fun _ ha => ha) (PlanAccInv.empty true allowNativePrims) (.nil _) h

private theorem installIdempSpec_suffix :
    ∀ (cis : List (ConstantInfo .anon)) (env : Env .anon),
      ∃ added, (installIdempSpec env cis).consts = added ++ env.consts
  | [], _ => ⟨[], rfl⟩
  | ci :: rest, env => by
    unfold installIdempSpec
    cases env.find? ci.name with
    | some _ => exact installIdempSpec_suffix rest env
    | none =>
      obtain ⟨a, ha⟩ := installIdempSpec_suffix rest ⟨ci :: env.consts⟩
      exact ⟨a ++ [ci], by rw [ha, List.append_assoc, List.singleton_append]⟩

theorem StepsPlanChain.suffix {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {acc0 acc1 : PlanAcc} {steps : List InterleavedStep}
    (hinv : PlanAccInv acc0)
    (hchain : StepsPlanChain rt hashWordsFn st acc0 steps acc1) :
    PlanAccInv acc1 ∧
    acc1.natAssumed = acc0.natAssumed ∧
    ∃ added, acc1.env.consts = added ++ acc0.env.consts := by
  induction hchain with
  | nil _ => exact ⟨hinv, rfl, [], rfl⟩
  | @cons a0 a1 a2 s rest hhead _ ih =>
    cases hhead with
    | @assumed _ _ _ _ _ cis _ _ _ hacc' =>
      obtain ⟨hi1, he1, _, hna1⟩ := planPushCisIdemp_inv cis a0 hinv
      have hinv1 : PlanAccInv a1 := by
        rw [hacc']; dsimp only
        cases (!(planPushCisIdemp a0 cis).natAssumed && listHasNatOpRoleFO cis)
        · exact hi1
        · exact hi1.with_natOps false
      have hna1' : a1.natAssumed = a0.natAssumed := by
        rw [hacc']; dsimp only
        cases (!(planPushCisIdemp a0 cis).natAssumed && listHasNatOpRoleFO cis) <;> exact hna1
      have henv1 : a1.env = (planPushCisIdemp a0 cis).env := by
        rw [hacc']; dsimp only
        cases (!(planPushCisIdemp a0 cis).natAssumed && listHasNatOpRoleFO cis) <;> rfl
      obtain ⟨ad1, had1⟩ := installIdempSpec_suffix cis a0.env
      obtain ⟨hi2, hna2, ad2, had2⟩ := ih hinv1
      refine ⟨hi2, hna2.trans hna1', ad2 ++ ad1, ?_⟩
      rw [had2, henv1, he1, had1, List.append_assoc]
    | owned _ _ _ hplan _ =>
      obtain ⟨hi1, _, hna1, ad1, had1⟩ := planDeclsFinalLoop_inv _ hinv hplan
      obtain ⟨hi2, hna2, ad2, had2⟩ := ih hi1
      refine ⟨hi2, hna2.trans hna1, ad2 ++ ad1, ?_⟩
      rw [had2, had1, List.append_assoc]

private theorem mkFinalTrieGo_slot_val :
    ∀ (xs : List (ConstantInfo .anon)) (t : FinalTrie .anon) (k : Nat),
      t.WF →
      (∀ key s c, t.find? key = some (s, c) → s < k) →
      ∀ key s c, (mkFinalTrieGo t k xs).find? key = some (s, c) →
        s < k ∨ (k ≤ s ∧ xs[s - k]? = some c)
  | [], t, k, _, hlt, key, s, c, hf => Or.inl (hlt key s c hf)
  | x :: xs, t, k, hwf, hlt, key, s, c, hf => by
    simp only [mkFinalTrieGo] at hf
    cases hnone : (t.find? x.name).isNone with
    | true =>
      simp only [hnone, ↓reduceIte] at hf
      have hwf' : (t.insert x.name (k, x)).WF := KeyTrie.WF_insert hwf x.name (k, x)
      have hlt' : ∀ key' s' c', (t.insert x.name (k, x)).find? key' = some (s', c') → s' < k + 1 := by
        intro key' s' c' hf'
        rw [KeyTrie.find?_insert hwf] at hf'
        by_cases hEq : key' = x.name
        · rw [beq_iff_eq.mpr hEq] at hf'; simp only [↓reduceIte] at hf'
          have hs : s' = k := (congrArg Prod.fst (Option.some.inj hf')).symm
          omega
        · rw [beq_false_of_ne hEq] at hf'; simp only [Bool.false_eq_true, ↓reduceIte] at hf'
          exact Nat.lt_succ_of_lt (hlt key' s' c' hf')
      rcases mkFinalTrieGo_slot_val xs (t.insert x.name (k, x)) (k + 1) hwf' hlt' key s c hf with hlt1 | ⟨hge, hget⟩
      · by_cases hsk : s = k
        · subst hsk
          by_cases hkEq : key = x.name
          · have hins : (t.insert x.name (s, x)).find? key = some (s, x) := by
              rw [KeyTrie.find?_insert hwf, beq_iff_eq.mpr hkEq]; rfl
            have hpres := mkFinalTrieGo_preserves xs _ (s + 1) key (s, x) hwf' hins
            rw [hpres] at hf
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
            exact Or.inr ⟨Nat.le_refl _, by simp⟩
          · cases hOld : t.find? key with
            | some v =>
              have hins : (t.insert x.name (s, x)).find? key = some v := by
                rw [KeyTrie.find?_insert hwf, beq_false_of_ne hkEq]; exact hOld
              have hpres := mkFinalTrieGo_preserves xs _ (s + 1) key v hwf' hins
              rw [hpres] at hf
              obtain rfl := Option.some.inj hf
              exact Or.inl (hlt key s c hOld)
            | none =>
              have hnone' : (t.insert x.name (s, x)).find? key = none := by
                rw [KeyTrie.find?_insert hwf, beq_false_of_ne hkEq]; exact hOld
              have hge1 := mkFinalTrieGo_new_ge xs _ (s + 1) key s c hwf' hnone' hf
              omega
        · exact Or.inl (by omega)
      · right
        refine ⟨Nat.le_of_succ_le hge, ?_⟩
        have hpos : s - k = (s - (k + 1)) + 1 := by omega
        rw [hpos]; exact hget
    | false =>
      simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hf
      have hlt' : ∀ key' s' c', t.find? key' = some (s', c') → s' < k + 1 :=
        fun key' s' c' hf' => Nat.lt_succ_of_lt (hlt key' s' c' hf')
      rcases mkFinalTrieGo_slot_val xs t (k + 1) hwf hlt' key s c hf with hlt1 | ⟨hge, hget⟩
      · cases hOld : t.find? key with
        | some v =>
          have hpres := mkFinalTrieGo_preserves xs t (k + 1) key v hwf hOld
          rw [hpres] at hf; obtain rfl := Option.some.inj hf
          exact Or.inl (hlt key s c hOld)
        | none =>
          have hge1 := mkFinalTrieGo_new_ge xs t (k + 1) key s c hwf hOld hf
          omega
      · right
        refine ⟨Nat.le_of_succ_le hge, ?_⟩
        have hpos : s - k = (s - (k + 1)) + 1 := by omega
        rw [hpos]; exact hget

private theorem slotAdvance?_mkFinalTrie_getElem {planned : List (ConstantInfo .anon)}
    {limit limit' : Nat} {ci : ConstantInfo .anon}
    (h : slotAdvance? (mkFinalTrie planned) limit ci = some limit') :
    limit' = limit + 1 ∧ planned[limit]? = some ci := by
  unfold slotAdvance? at h
  cases hf : (mkFinalTrie planned).find? ci.name with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rw [hf] at h; dsimp only at h
    cases hcond : (Nat.beq p.1 (limit + 1) && constantInfoEqFO p.2 ci) with
    | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [hcond, ↓reduceIte] at h
      obtain rfl := Option.some.inj h
      rw [Bool.and_eq_true] at hcond
      have hp1 : p.1 = limit + 1 := Nat.eq_of_beq_eq_true hcond.1
      have hp2 : p.2 = ci := beq_iff_eq.mp ((constantInfoEqFO_eq p.2 ci).symm.trans hcond.2)
      have hslot := mkFinalTrieGo_slot_val planned KeyTrie.empty 1 KeyTrie.WF_empty
        (fun _ _ _ hf0 => by rw [KeyTrie.find?_empty] at hf0; exact nomatch hf0)
        ci.name p.1 p.2 hf
      rcases hslot with hlt | ⟨_, hget⟩
      · omega
      · rw [hp1, Nat.add_sub_cancel, hp2] at hget
        exact ⟨rfl, hget⟩

private theorem list_reverse_take_step {α : Type} {xs planned : List α} {limit : Nat} {x : α}
    (htake : xs.reverse = planned.take limit) (hget : planned[limit]? = some x) :
    (x :: xs).reverse = planned.take (limit + 1) := by
  rw [List.reverse_cons, htake, List.take_add_one, hget]
  simp

private theorem env_eq_of_take_eq {planned : List (ConstantInfo .anon)}
    {envLeaf envAcc : Env .anon} {limit : Nat}
    (h1 : envLeaf.consts.reverse = planned.take limit)
    (h2 : envAcc.consts.reverse = planned.take envAcc.consts.length)
    (hLen : limit = envAcc.consts.length) :
    envLeaf = envAcc := by
  rw [hLen] at h1
  have hrev := h1.trans h2.symm
  have hcs : envLeaf.consts = envAcc.consts := by
    have := congrArg List.reverse hrev
    simpa only [List.reverse_reverse] using this
  cases envLeaf; cases envAcc; simp only at hcs; subst hcs; rfl

private theorem slotAdvanceList?_take_sync {planned : List (ConstantInfo .anon)} :
    ∀ (cis : List (ConstantInfo .anon)) {limit limit' : Nat} {env : Env .anon},
      env.consts.reverse = planned.take limit →
      slotAdvanceList? (mkFinalTrie planned) limit cis = some limit' →
      limit' = limit + cis.length ∧
      (cis.reverse ++ env.consts).reverse = planned.take limit'
  | [], limit, limit', env, htake, h => by
    unfold slotAdvanceList? at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, htake⟩
  | ci :: rest, limit, limit', env, htake, h => by
    unfold slotAdvanceList? at h
    cases h1 : slotAdvance? (mkFinalTrie planned) limit ci with
    | none => rw [h1] at h; exact nomatch h
    | some l1 =>
      rw [h1] at h
      obtain ⟨rfl, hget⟩ := slotAdvance?_mkFinalTrie_getElem h1
      have htake1 : (ci :: env.consts).reverse = planned.take (limit + 1) :=
        list_reverse_take_step htake hget
      obtain ⟨hl2, htake2⟩ := slotAdvanceList?_take_sync rest (env := ⟨ci :: env.consts⟩) htake1 h
      refine ⟨by simp [hl2]; omega, ?_⟩
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using htake2

private theorem installBasisListFinal_take_agree {planned : List (ConstantInfo .anon)} :
    ∀ (cis : List (ConstantInfo .anon)) {limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv (mkFinalTrie planned) →
      EnvAgree (mkFinalTrie planned) limit env →
      env.consts.reverse = planned.take limit →
      installBasisListFinal (mkFinalTrie planned) (limit, env) cis = .ok (limit', env') →
      limit' = limit + cis.length ∧
      env'.consts.reverse = planned.take limit' ∧
      EnvAgree (mkFinalTrie planned) limit' env'
  | [], limit, limit', env, env', _, hag, htake, h => by
    unfold installBasisListFinal at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨rfl, htake, hag⟩
  | ci :: rest, limit, limit', env, env', hinvT, hag, htake, h => by
    unfold installBasisListFinal at h
    cases h1 : installBasisDeclFinal (mkFinalTrie planned) (limit, env) ci with
    | error _ => rw [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨l1, env1⟩ := st1
      rw [h1] at h
      unfold installBasisDeclFinal at h1; dsimp only at h1
      cases hnone : (indexedFind? (mkFinalTrie planned) limit ci.name).isNone with
      | false => simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h1; exact nomatch h1
      | true =>
        simp only [hnone, ↓reduceIte] at h1
        cases hs : slotAdvance? (mkFinalTrie planned) limit ci with
        | none => rw [hs] at h1; exact nomatch h1
        | some l1' =>
          rw [hs] at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h1)
          obtain ⟨rfl, hget⟩ := slotAdvance?_mkFinalTrie_getElem hs
          obtain ⟨_, hag1⟩ := hag.step_slot hinvT hs
          have htake1 := list_reverse_take_step htake hget
          obtain ⟨hl2, htake2, hag2⟩ := installBasisListFinal_take_agree rest hinvT hag1 htake1 h
          exact ⟨by simp [hl2]; omega, htake2, hag2⟩

private theorem checkBasisDeclFinal_take_agree {planned : List (ConstantInfo .anon)}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon} {kind : BasisKind}
    (htrie : ctx.trie = mkFinalTrie planned)
    (hinvT : FinalTrieInv ctx.trie)
    (hag : EnvAgree ctx.trie limit env)
    (htake : env.consts.reverse = planned.take limit)
    (h : checkBasisDeclFinal (ctx, limit, env) kind = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ ctx'.natOps = ctx.natOps ∧
    limit' = limit + (kind.declsA (md := .anon)).length ∧
    env'.consts.reverse = planned.take limit' ∧
    EnvAgree ctx'.trie limit' env' := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  rw [htrie] at h
  have hInst : installBasisListFinal (mkFinalTrie planned) (limit, env) kind.declsA = .ok (limit', env') ∧
      ctx' = refreshFinalEnvCaps ctx limit' := by
    cases hq : basisKindIsQuotFO kind with
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      cases hi : installBasisListFinal (mkFinalTrie planned) (limit, env) kind.declsA with
      | error _ => rw [hi] at h; exact nomatch h
      | ok p =>
        obtain ⟨l1, e1⟩ := p
        rw [hi] at h
        simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | true =>
      simp only [hq, ↓reduceIte] at h
      cases heq : optIsEqAFO (indexedFind? (mkFinalTrie planned) limit eqName) with
      | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
      | true =>
        simp only [heq, ↓reduceIte] at h
        cases hi : installBasisListFinal (mkFinalTrie planned) (limit, env) kind.declsA with
        | error _ => rw [hi] at h; exact nomatch h
        | ok p =>
          obtain ⟨l1, e1⟩ := p
          rw [hi] at h
          simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩
  obtain ⟨hInst, rfl⟩ := hInst
  obtain ⟨hl, htk, hag'⟩ := installBasisListFinal_take_agree kind.declsA (htrie ▸ hinvT) (htrie ▸ hag) htake hInst
  obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx limit'
  exact ⟨ht, hp, hno, hl, htk, ht.symm ▸ htrie.symm ▸ hag'⟩

private theorem checkConstantValFinal_name {fuel : Nat} {pre : Bool} {ctx : FinalEnv .anon}
    {limit : Nat} {cv cvA : ConstantVal .anon}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cvA) : cvA.name = cv.name := by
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
        cases h4 : (!natListNodupFO cv.levelParams) with
        | true => simp only [h4, ↓reduceIte] at h; exact nomatch h
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          cases h5 : (!looseBVarsBoundedFO 0 cv.type) with
          | true => simp only [h5, ↓reduceIte] at h; exact nomatch h
          | false =>
            simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            cases h6 : hasFvarFO cv.type with
            | true => simp only [h6, ↓reduceIte] at h; exact nomatch h
            | false =>
              simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              cases h7 : (!constsResolveIdx ctx.trie limit cv.type) with
              | true => simp only [h7, ↓reduceIte] at h; exact nomatch h
              | false =>
                simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                cases han : annotateFinal fuel ctx pre 0 cv.type with
                | error _ => rw [han] at h; exact nomatch h
                | ok type' =>
                  rw [han] at h; dsimp only at h
                  cases h8 : (!(exprAllLevelParamsDefinedFO cv.levelParams type' &&
                      Bool.casesOn (motive := fun _ => Bool) pre
                        (exprAllLevelParamsDefinedFO cv.levelParams cv.type) true)) with
                  | true => simp only [h8, ↓reduceIte] at h; exact nomatch h
                  | false =>
                    simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                    cases hinf : inferFinal fuel ctx 0 type' with
                    | error _ => rw [hinf] at h; exact nomatch h
                    | ok stype =>
                      rw [hinf] at h; dsimp only at h
                      cases hens : ensureSortFinal fuel ctx 0 stype with
                      | error _ => rw [hens] at h; exact nomatch h
                      | ok _ =>
                        rw [hens] at h
                        have hEq := SilentM.ok.inj h
                        rw [← hEq]

private theorem checkDefnValFinal_slot {fuel : Nat} {pre : Bool} {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {cv : ConstantVal .anon}
    {val val' : Expr .anon} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv val hint = .ok (ctx1, limit1, env1, val')) :
    ctx1 = refreshFinalEnvCaps ctx limit1 ∧
    ∃ ci, slotAdvance? ctx.trie limit ci = some limit1 ∧ env1 = ⟨ci :: env.consts⟩ := by
  unfold checkDefnValFinal at h
  cases h1 : (!looseBVarsBoundedFO 0 val) with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : hasFvarFO val with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (!constsResolveIdx ctx.trie limit val) with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases han : annotateFinal fuel ctx pre 0 val with
        | error _ => rw [han] at h; exact nomatch h
        | ok jv =>
          rw [han] at h; dsimp only at h
          cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
              Bool.casesOn (motive := fun _ => Bool) pre
                (exprAllLevelParamsDefinedFO cv.levelParams val) true)) with
          | true => simp only [h4, ↓reduceIte] at h; exact nomatch h
          | false =>
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            cases hinf : inferFinal fuel ctx 0 jv with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok vt =>
              rw [hinf] at h; dsimp only at h
              cases hdeq : isDefEqFinal fuel ctx 0 vt cv.type with
              | error _ => rw [hdeq] at h; exact nomatch h
              | ok b =>
                rw [hdeq] at h; dsimp only at h
                cases b with
                | false => exact nomatch h
                | true =>
                  dsimp only at h
                  cases hs : slotAdvance? ctx.trie limit (.defnInfo cv jv hint) with
                  | none => rw [hs] at h; exact nomatch h
                  | some l1 =>
                    rw [hs] at h
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                    exact ⟨rfl, .defnInfo cv val' hint, hs, rfl⟩

private theorem checkThmValFinal_slot {fuel : Nat} {pre : Bool} {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkThmValFinal fuel pre ctx limit env cv val = .ok (ctx1, limit1, env1)) :
    ctx1 = refreshFinalEnvCaps ctx limit1 ∧
    ∃ ci, slotAdvance? ctx.trie limit ci = some limit1 ∧ env1 = ⟨ci :: env.consts⟩ := by
  unfold checkThmValFinal at h
  cases hinf : inferFinal fuel ctx 0 cv.type with
  | error _ => rw [hinf] at h; exact nomatch h
  | ok st =>
    rw [hinf] at h; dsimp only at h
    cases hens : ensureSortFinal fuel ctx 0 st with
    | error _ => rw [hens] at h; exact nomatch h
    | ok u =>
      rw [hens] at h; dsimp only at h
      cases hu : (!Level.isAlwaysZero u) with
      | true => simp only [hu, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        cases h1 : (!looseBVarsBoundedFO 0 val) with
        | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          cases h2 : hasFvarFO val with
          | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
          | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            cases h3 : (!constsResolveIdx ctx.trie limit val) with
            | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
            | false =>
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
              cases han : annotateFinal fuel ctx pre 0 val with
              | error _ => rw [han] at h; exact nomatch h
              | ok jv =>
                rw [han] at h; dsimp only at h
                cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
                    Bool.casesOn (motive := fun _ => Bool) pre
                      (exprAllLevelParamsDefinedFO cv.levelParams val) true)) with
                | true => simp only [h4, ↓reduceIte] at h; exact nomatch h
                | false =>
                  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
                  cases hinfV : inferFinal fuel ctx 0 jv with
                  | error _ => rw [hinfV] at h; exact nomatch h
                  | ok vt =>
                    rw [hinfV] at h; dsimp only at h
                    cases hdeq : isDefEqFinal fuel ctx 0 vt cv.type with
                    | error _ => rw [hdeq] at h; exact nomatch h
                    | ok b =>
                      rw [hdeq] at h; dsimp only at h
                      cases b with
                      | false => exact nomatch h
                      | true =>
                        dsimp only at h
                        cases hs : slotAdvance? ctx.trie limit (.thmInfo cv jv) with
                        | none => rw [hs] at h; exact nomatch h
                        | some l1 =>
                          rw [hs] at h
                          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                          exact ⟨rfl, .thmInfo cv jv, hs, rfl⟩

private theorem checkOpaqueValFinal_slot {fuel : Nat} {pre : Bool} {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv val = .ok (ctx1, limit1, env1)) :
    ctx1 = refreshFinalEnvCaps ctx limit1 ∧
    ∃ ci, slotAdvance? ctx.trie limit ci = some limit1 ∧ env1 = ⟨ci :: env.consts⟩ := by
  unfold checkOpaqueValFinal at h
  cases h1 : (!looseBVarsBoundedFO 0 val) with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : hasFvarFO val with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (!constsResolveIdx ctx.trie limit val) with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases han : annotateFinal fuel ctx pre 0 val with
        | error _ => rw [han] at h; exact nomatch h
        | ok jv =>
          rw [han] at h; dsimp only at h
          cases h4 : (!(exprAllLevelParamsDefinedFO cv.levelParams jv &&
              Bool.casesOn (motive := fun _ => Bool) pre
                (exprAllLevelParamsDefinedFO cv.levelParams val) true)) with
          | true => simp only [h4, ↓reduceIte] at h; exact nomatch h
          | false =>
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            cases hinfV : inferFinal fuel ctx 0 jv with
            | error _ => rw [hinfV] at h; exact nomatch h
            | ok vt =>
              rw [hinfV] at h; dsimp only at h
              cases hdeq : isDefEqFinal fuel ctx 0 vt cv.type with
              | error _ => rw [hdeq] at h; exact nomatch h
              | ok b =>
                rw [hdeq] at h; dsimp only at h
                cases b with
                | false => exact nomatch h
                | true =>
                  dsimp only at h
                  cases hs : slotAdvance? ctx.trie limit (.axiomInfo cv) with
                  | none => rw [hs] at h; exact nomatch h
                  | some l1 =>
                    rw [hs] at h
                    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                    exact ⟨rfl, .axiomInfo cv, hs, rfl⟩

private theorem checkDeclTrieFinal_take_and_len_sync
    {planned : List (ConstantInfo .anon)} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' : Env .anon}
    {acc acc' : PlanAcc} {d : Declaration .anon}
    (htrie : ctx.trie = mkFinalTrie planned)
    (hinvT : FinalTrieInv ctx.trie)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hinv : PlanAccInv acc)
    (hEnvEq : envLeaf = acc.env)
    (hLenEq : limit = acc.env.consts.length)
    (hNatEq : ctx.natOps = acc.natOps)
    (hTake : envLeaf.consts.reverse = planned.take limit)
    (hplan : planDeclCisFinal pre acc d = some acc')
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    ctx'.natOps = ctx.natOps ∧
    limit' = acc'.env.consts.length ∧
    envLeaf'.consts.reverse = planned.take limit' ∧
    EnvAgree ctx'.trie limit' envLeaf' := by
  subst hEnvEq
  have hCheckStep : ∀ (ci : ConstantInfo .anon) {l1 : Nat} {e1 : Env .anon},
      slotAdvance? ctx.trie limit ci = some l1 → e1 = ⟨ci :: acc.env.consts⟩ →
      l1 = limit + 1 ∧ e1.consts.reverse = planned.take l1 ∧ EnvAgree ctx.trie l1 e1 := by
    intro ci l1 e1 hs he1
    obtain ⟨_, hag1⟩ := hag.step_slot hinvT hs
    rw [htrie] at hs
    obtain ⟨rfl, hget⟩ := slotAdvance?_mkFinalTrie_getElem hs
    rw [he1]
    exact ⟨rfl, list_reverse_take_step hTake hget, hag1⟩
  unfold planDeclCisFinal at hplan
  cases hanc : declAnchorOkFO d with
  | false => rw [hanc] at hplan; exact nomatch hplan
  | true =>
    rw [hanc] at hplan; dsimp only at hplan
    unfold checkDeclTrieFinal at hchk
    rw [hanc] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases d with
    | defnDecl cv value hint =>
      dsimp only at hplan hchk
      split at hplan; · exact nomatch hplan
      split at hplan; · exact nomatch hplan
      split at hplan; · exact nomatch hplan
      obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
      have hAccLen : acc'.env.consts.length = limit + 1 := by
        rw [henv', hLenEq]; simp
      cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) with
      | true => simp only [hct, ↓reduceIte] at hchk; exact nomatch hchk
      | false =>
        simp only [hct, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk; dsimp only at hchk
          cases hdv : checkDefnValFinal fuel pre ctx limit acc.env cvA value hint with
          | error _ => rw [hdv] at hchk; exact nomatch hchk
          | ok res =>
            obtain ⟨ctx1, l1, env1, val'⟩ := res
            rw [hdv] at hchk; dsimp only at hchk
            obtain ⟨rfl, ci, hs, rfl⟩ := checkDefnValFinal_slot hdv
            obtain ⟨hl1, htk1, hag1⟩ := hCheckStep ci hs rfl
            have hRest : ctx' = refreshFinalEnvCaps ctx l1 ∧ limit' = l1 ∧ envLeaf' = ⟨ci :: acc.env.consts⟩ := by
              split at hchk
              · exact nomatch hchk
              · cases hdm : keyListContainsFO natDivModNames cvA.name with
                | false =>
                  simp only [hdm, Bool.false_eq_true, ↓reduceIte] at hchk
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                  exact ⟨rfl, rfl, rfl⟩
                | true =>
                  simp only [hdm, ↓reduceIte] at hchk
                  cases hce : checkDivModEvidenceFinal fuel pre ev ctx limit l1 cvA.name val' with
                  | error _ => rw [hce] at hchk; exact nomatch hchk
                  | ok _ =>
                    rw [hce] at hchk
                    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                    exact ⟨rfl, rfl, rfl⟩
            obtain ⟨rfl, rfl, rfl⟩ := hRest
            obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx limit'
            exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, ht.symm ▸ hag1⟩
    | thmDecl cv value =>
      dsimp only at hplan hchk
      split at hplan; · exact nomatch hplan
      split at hplan; · exact nomatch hplan
      split at hplan; · exact nomatch hplan
      obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
      have hAccLen : acc'.env.consts.length = limit + 1 := by
        rw [henv', hLenEq]; simp
      cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) with
      | true => simp only [hct, ↓reduceIte] at hchk; exact nomatch hchk
      | false =>
        simp only [hct, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk
          obtain ⟨rfl, ci, hs, rfl⟩ := checkThmValFinal_slot hchk
          obtain ⟨hl1, htk1, hag1⟩ := hCheckStep ci hs rfl
          obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx limit'
          exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, ht.symm ▸ hag1⟩
    | opaqueDecl cv value =>
      dsimp only at hplan hchk
      cases hcto : keyIsCompilerTrustOpaqueFO cv.name with
      | true =>
        rw [hcto] at hplan hchk; simp only [↓reduceIte] at hplan hchk
        obtain rfl := Option.some.inj hplan
        cases h1 : (anchorMismatch?FO cv).isNone with
        | false => simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
        | true =>
          simp only [h1, ↓reduceIte] at hchk
          cases h2 : (indexedFind? ctx.trie limit cv.name).isSome with
          | true => simp only [h2, ↓reduceIte] at hchk; exact nomatch hchk
          | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
            cases h3 : (!looseBVarsBoundedFO 0 value) with
            | true => simp only [h3, ↓reduceIte] at hchk; exact nomatch hchk
            | false =>
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hchk
              cases h4 : hasFvarFO value with
              | true => simp only [h4, ↓reduceIte] at hchk; exact nomatch hchk
              | false =>
                simp only [h4, Bool.false_eq_true, ↓reduceIte] at hchk
                cases h5 : (!exprAllLevelParamsDefinedFO cv.levelParams value) with
                | true => simp only [h5, ↓reduceIte] at hchk; exact nomatch hchk
                | false =>
                  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hchk
                  cases hcv : checkConstantValFinal fuel pre ctx limit cv with
                  | error _ => rw [hcv] at hchk; exact nomatch hchk
                  | ok _ =>
                    rw [hcv] at hchk
                    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                    exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
      | false =>
        rw [hcto] at hplan hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hplan hchk
        split at hplan; · exact nomatch hplan
        split at hplan; · exact nomatch hplan
        obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
        have hAccLen : acc'.env.consts.length = limit + 1 := by
          rw [henv', hLenEq]; simp
        cases hct : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) with
        | true => simp only [hct, ↓reduceIte] at hchk; exact nomatch hchk
        | false =>
          simp only [hct, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hcv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => rw [hcv] at hchk; exact nomatch hchk
          | ok cvA =>
            rw [hcv] at hchk
            obtain ⟨rfl, ci, hs, rfl⟩ := checkOpaqueValFinal_slot hchk
            obtain ⟨hl1, htk1, hag1⟩ := hCheckStep ci hs rfl
            obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx limit'
            exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, ht.symm ▸ hag1⟩
    | axiomDecl cv =>
      dsimp only at hplan hchk
      cases hqs : keyEqFO cv.name quotSoundName with
      | true =>
        rw [hqs] at hplan hchk; simp only [↓reduceIte] at hplan hchk
        obtain rfl := Option.some.inj hplan
        cases hq : quotSoundAxiomCanonEqFO cv with
        | false => simp only [hq, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
        | true =>
          simp only [hq, ↓reduceIte] at hchk
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
      | false =>
        rw [hqs] at hplan hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hplan hchk
        cases hcta : keyIsCompilerTrustAxiomFO cv.name with
        | true =>
          rw [hcta] at hplan hchk; simp only [↓reduceIte] at hplan hchk
          obtain rfl := Option.some.inj hplan
          cases h1 : (anchorMismatch?FO cv).isNone with
          | false => simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
          | true =>
            simp only [h1, ↓reduceIte] at hchk
            cases h2 : (indexedFind? ctx.trie limit cv.name).isSome with
            | true => simp only [h2, ↓reduceIte] at hchk; exact nomatch hchk
            | false =>
              simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
              cases h3 : keyIsTrustCompilerFO cv.name with
              | true =>
                simp only [h3, ↓reduceIte] at hchk
                cases hcv : checkConstantValFinal fuel pre ctx limit cv with
                | error _ => rw [hcv] at hchk; exact nomatch hchk
                | ok _ =>
                  rw [hcv] at hchk
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                  exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
              | false =>
                simp only [h3, Bool.false_eq_true, ↓reduceIte] at hchk
                cases h4 : (!natListNodupFO cv.levelParams) with
                | true => simp only [h4, ↓reduceIte] at hchk; exact nomatch hchk
                | false =>
                  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hchk
                  cases h5 : (!looseBVarsBoundedFO 0 cv.type) with
                  | true => simp only [h5, ↓reduceIte] at hchk; exact nomatch hchk
                  | false =>
                    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hchk
                    cases h6 : hasFvarFO cv.type with
                    | true => simp only [h6, ↓reduceIte] at hchk; exact nomatch hchk
                    | false =>
                      simp only [h6, Bool.false_eq_true, ↓reduceIte] at hchk
                      cases h7 : (!exprAllLevelParamsDefinedFO cv.levelParams cv.type) with
                      | true => simp only [h7, ↓reduceIte] at hchk; exact nomatch hchk
                      | false =>
                        simp only [h7, Bool.false_eq_true, ↓reduceIte] at hchk
                        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                        exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
        | false =>
          rw [hcta] at hplan hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hplan hchk
          cases hctop : keyIsCompilerTrustOpaqueFO cv.name with
          | true => rw [hctop] at hplan; exact nomatch hplan
          | false =>
            rw [hctop] at hplan hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hplan hchk
            cases hanP : planAnnotExpr acc.trie pre cv.type acc.natOps with
            | none => rw [hanP] at hplan; exact nomatch hplan
            | some typeP =>
              rw [hanP] at hplan; dsimp only at hplan
              cases hcv : checkConstantValFinal fuel pre ctx limit cv with
              | error _ => rw [hcv] at hchk; exact nomatch hchk
              | ok cvA =>
                rw [hcv] at hchk; dsimp only at hchk
                have hcvName : cvA.name = cv.name := checkConstantValFinal_name hcv
                cases hsor : keyEqFO cv.name sorryAxName with
                | true =>
                  have hNameEq : cv.name = sorryAxName :=
                    beq_iff_eq.mp ((keyEqFO_eq cv.name sorryAxName).symm.trans hsor)
                  have hStdP : stdAxiomOkIdx acc.trie 0 { cv with type := typeP } = false := by
                    unfold stdAxiomOkIdx; simp [hNameEq]
                  have hStdC : stdAxiomOkIdx ctx.trie limit cvA = false := by
                    unfold stdAxiomOkIdx; simp [hcvName, hNameEq]
                  have hNotPC : (@keyEqFO .anon sorryAxName propextName || @keyEqFO .anon sorryAxName choiceName) = false := by decide
                  have hSorT : @keyEqFO .anon sorryAxName sorryAxName = true := by decide
                  rw [hStdP] at hplan; simp only [hNameEq, hNotPC, hSorT] at hplan
                  obtain rfl := Option.some.inj hplan
                  rw [hStdC] at hchk; simp only [hcvName, hNameEq, hNotPC, hSorT, Bool.false_eq_true, ↓reduceIte] at hchk
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                  exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
                | false =>
                  cases hStdP : stdAxiomOkIdx acc.trie 0 { cv with type := typeP } with
                  | false =>
                    rw [hStdP] at hplan; dsimp only at hplan
                    cases hpc : (keyEqFO cv.name propextName || keyEqFO cv.name choiceName) with
                    | true => rw [hpc] at hplan; exact nomatch hplan
                    | false => rw [hpc] at hplan; rw [hsor] at hplan; exact nomatch hplan
                  | true =>
                    rw [hStdP] at hplan; dsimp only at hplan
                    obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
                    have hAccLen : acc'.env.consts.length = limit + 1 := by
                      rw [henv', hLenEq]; simp
                    cases hStdC : stdAxiomOkIdx ctx.trie limit cvA with
                    | false =>
                      rw [hStdC] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                      cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) with
                      | true => simp only [hpc, ↓reduceIte] at hchk; exact nomatch hchk
                      | false => rw [hpc] at hchk; simp only [hcvName, hsor, Bool.false_eq_true, ↓reduceIte] at hchk; exact nomatch hchk
                    | true =>
                      rw [hStdC] at hchk; simp only [↓reduceIte] at hchk
                      cases hs : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
                      | none => rw [hs] at hchk; exact nomatch hchk
                      | some l1 =>
                        rw [hs] at hchk
                        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                        obtain ⟨hl1, htk1, hag1⟩ := hCheckStep _ hs rfl
                        obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx limit'
                        exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, ht.symm ▸ hag1⟩
    | basisDecl kind =>
      obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
      have hAccLen : acc'.env.consts.length = limit + (kind.declsA (md := .anon)).length := by
        rw [henv', hLenEq]; simp; omega
      obtain ⟨ht, hp, hno, hl1, htk1, hag1⟩ :=
        checkBasisDeclFinal_take_agree htrie hinvT hag hTake hchk
      exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, hag1⟩
    | quotDecl k cv =>
      dsimp only at hplan hchk
      cases hqp : quotPinHitFO k cv with
      | false => rw [hqp] at hplan; exact nomatch hplan
      | true =>
        rw [hqp] at hplan hchk; simp only [↓reduceIte] at hplan hchk
        cases k with
        | type =>
          obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
          have hAccLen : acc'.env.consts.length = limit + (BasisKind.quotK.declsA (md := .anon)).length := by
            rw [henv', hLenEq]; simp; omega
          obtain ⟨ht, hp, hno, hl1, htk1, hag1⟩ :=
            checkBasisDeclFinal_take_agree htrie hinvT hag hTake hchk
          exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, hag1⟩
        | ctor | lift | ind | sound =>
          obtain rfl := Option.some.inj hplan
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact ⟨rfl, rfl, rfl, hLenEq, hTake, hag⟩
    | indDecl block nP =>
      dsimp only at hplan hchk
      cases hsh : indShapeOkIdx acc.trie 0 block with
      | false => rw [hsh] at hplan; exact nomatch hplan
      | true =>
        rw [hsh] at hplan; dsimp only at hplan
        cases hshC : (!indShapeOkIdx ctx.trie limit block) with
        | true => simp only [hshC, ↓reduceIte] at hchk; exact nomatch hchk
        | false =>
          simp only [hshC, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hpin : basisPinHitFO block with
          | some kind =>
            rw [hpin] at hplan hchk; dsimp only at hplan hchk
            obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hplan
            have hAccLen : acc'.env.consts.length = limit + (kind.declsA (md := .anon)).length := by
              rw [henv', hLenEq]; simp; omega
            obtain ⟨ht, hp, hno, hl1, htk1, hag1⟩ :=
              checkBasisDeclFinal_take_agree htrie hinvT hag hTake hchk
            exact ⟨ht, hp, hno, hl1.trans hAccLen.symm, htk1, hag1⟩
          | none =>
            rw [hpin] at hplan hchk; dsimp only at hplan hchk
            cases hpar : indParamsOkFO nP block with
            | false => rw [hpar] at hplan; exact nomatch hplan
            | true =>
              rw [hpar] at hplan hchk; simp only [↓reduceIte] at hplan hchk
              have hAuxEq : ∀ k, indexedFind? ctx.trie limit k = indexedFind? acc.trie 0 k :=
                fun k => (hag k).trans (hinv.agree k).symm
              have hFinish : ∀ (envP : Env .anon),
                  (match indBlockLargeElimOk acc.trie acc.natOps
                      (listReverseConstInfo (listTakeConstInfo (envP.consts.length - acc.env.consts.length) envP.consts)) with
                    | false => none
                    | true => planPushCisStrict acc
                        (listReverseConstInfo (listTakeConstInfo (envP.consts.length - acc.env.consts.length) envP.consts))) =
                    some acc' →
                  (if constantInfoListEqFO (envP.consts.drop (envP.consts.length - acc.env.consts.length)) acc.env.consts then
                     if !addedNoBackAuxIdx ctx.trie limit (envP.consts.take (envP.consts.length - acc.env.consts.length)) ||
                         (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (envP.consts.take (envP.consts.length - acc.env.consts.length))) then
                       SilentM.error ()
                     else
                       match slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - acc.env.consts.length)) with
                       | some l1 =>
                         if addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - acc.env.consts.length)) then
                           SilentM.ok (refreshFinalEnvCaps ctx l1, l1, envP)
                         else SilentM.error ()
                       | none => SilentM.error ()
                   else SilentM.error ()) = (SilentM.ok (ctx', limit', envLeaf') : SilentM .anon _) →
                  ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ ctx'.natOps = ctx.natOps ∧
                  limit' = acc'.env.consts.length ∧ envLeaf'.consts.reverse = planned.take limit' ∧ EnvAgree ctx'.trie limit' envLeaf' := by
                intro envP hpl hc
                cases hlg : indBlockLargeElimOk acc.trie acc.natOps
                    (listReverseConstInfo (listTakeConstInfo (envP.consts.length - acc.env.consts.length) envP.consts)) with
                | false => rw [hlg] at hpl; exact nomatch hpl
                | true =>
                rw [hlg] at hpl; dsimp only at hpl
                obtain ⟨_, henv', _, _⟩ := planPushCisStrict_inv _ acc acc' hinv hpl
                rw [listReverseConstInfo_eq, listTakeConstInfo_eq] at henv'
                cases hdrop : constantInfoListEqFO (envP.consts.drop (envP.consts.length - acc.env.consts.length)) acc.env.consts with
                | false => simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hc; exact nomatch hc
                | true =>
                  simp only [hdrop, ↓reduceIte] at hc
                  cases hbad : (!addedNoBackAuxIdx ctx.trie limit (envP.consts.take (envP.consts.length - acc.env.consts.length)) ||
                      (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (envP.consts.take (envP.consts.length - acc.env.consts.length)))) with
                  | true => simp only [hbad, ↓reduceIte] at hc; exact nomatch hc
                  | false =>
                    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hc
                    cases hslot : slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - acc.env.consts.length)) with
                    | none => rw [hslot] at hc; exact nomatch hc
                    | some l1 =>
                      rw [hslot] at hc
                      cases hrc : addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - acc.env.consts.length)) with
                      | false => simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hc; exact nomatch hc
                      | true =>
                        simp only [hrc, ↓reduceIte] at hc
                        have hag1 := hag.step_slots_rev hinvT hslot
                        have hDropEq : envP.consts.drop (envP.consts.length - acc.env.consts.length) = acc.env.consts :=
                          beq_iff_eq.mp ((constantInfoListEqFO_eq _ _).symm.trans hdrop)
                        have hSplit : envP.consts.take (envP.consts.length - acc.env.consts.length) ++ acc.env.consts =
                            envP.consts := by
                          have h := List.take_append_drop (envP.consts.length - acc.env.consts.length) envP.consts
                          rwa [hDropEq] at h
                        have hEnvPEq : (⟨envP.consts.take (envP.consts.length - acc.env.consts.length) ++ acc.env.consts⟩ : Env .anon) = envP := by
                          cases envP; simp only at hSplit ⊢; exact congrArg Env.mk hSplit
                        rw [hEnvPEq] at hag1
                        rw [htrie] at hslot
                        unfold slotAdvanceRev? at hslot
                        obtain ⟨hl1, htk1⟩ := slotAdvanceList?_take_sync _ hTake hslot
                        have hAccLen : acc'.env.consts.length =
                            limit + (envP.consts.take (envP.consts.length - acc.env.consts.length)).length := by
                          rw [henv', hLenEq, List.length_append, List.length_reverse, List.length_reverse]
                          omega
                        obtain ⟨ht, hp, hno⟩ := refreshFinalEnvCaps_fields ctx l1
                        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hc)
                        refine ⟨ht, hp, hno, by rw [hl1, List.length_reverse, hAccLen], ?_, ht.symm ▸ hag1⟩
                        rw [List.reverse_reverse, hSplit] at htk1
                        exact htk1
              cases hnp : nativeParts?FO nP block with
              | none =>
                rw [hnp] at hplan hchk; dsimp only at hplan hchk
                rw [hNatEq] at hchk
                cases hmg : modeledBlockGuardsOk acc.trie nP block with
                | false => rw [hmg] at hplan; exact nomatch hplan
                | true =>
                  rw [hmg] at hplan; dsimp only at hplan
                  cases hres : checkModeledFO acc.env block acc.natOps with
                  | error _ => rw [hres] at hplan; exact nomatch hplan
                  | ok envP => rw [hres] at hplan hchk; exact hFinish envP hplan hchk
              | some p =>
                rw [hnp] at hplan hchk; dsimp only at hplan hchk
                rw [hAuxEq (auxKey p.cvT.name .model), hNatEq] at hchk
                cases hmod : (indexedFind? acc.trie 0 (auxKey p.cvT.name .model)).isSome with
                | true =>
                  rw [hmod] at hplan hchk; simp only [↓reduceIte] at hplan hchk
                  cases hmg : modeledBlockGuardsOk acc.trie nP block with
                  | false => rw [hmg] at hplan; exact nomatch hplan
                  | true =>
                    rw [hmg] at hplan; dsimp only at hplan
                    cases hres : checkModeledFO acc.env block acc.natOps with
                    | error _ => rw [hres] at hplan; exact nomatch hplan
                    | ok envP => rw [hres] at hplan hchk; exact hFinish envP hplan hchk
                | false =>
                  rw [hmod] at hplan hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hplan hchk
                  cases hres : checkNativeFast acc.env p acc.natOps with
                  | error _ => rw [hres] at hplan; exact nomatch hplan
                  | ok envP => rw [hres] at hplan hchk; exact hFinish envP hplan hchk

private theorem checkDeclsTrieFinalLoop_take_and_len_sync
    {planned : List (ConstantInfo .anon)} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {accFin : PlanAcc} :
    ∀ (ds : List (Declaration .anon)) {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {envLeaf envLeaf' : Env .anon} {acc acc' : PlanAcc},
      planned = accFin.env.consts.reverse →
      ctx.trie = mkFinalTrie planned →
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit envLeaf →
      PlanAccInv acc →
      (∃ suf, accFin.env.consts = suf ++ acc'.env.consts) →
      envLeaf = acc.env →
      limit = acc.env.consts.length →
      ctx.natOps = acc.natOps →
      envLeaf.consts.reverse = planned.take limit →
      planDeclsFinalLoop pre acc ds = some acc' →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      ctx'.natOps = acc'.natOps ∧
      EnvAgree ctx'.trie limit' envLeaf' ∧
      envLeaf' = acc'.env ∧
      limit' = acc'.env.consts.length ∧
      envLeaf'.consts.reverse = planned.take limit'
  | [], ctx, ctx', limit, limit', envLeaf, envLeaf', acc, acc',
      _, _, _, hag, _, _, hEnv, hLen, hNat, hTake, hplan, hchk => by
    unfold planDeclsFinalLoop at hplan
    unfold checkDeclsTrieFinalLoop at hchk
    obtain rfl := Option.some.inj hplan
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
    exact ⟨rfl, rfl, hNat, hag, hEnv, hLen, hTake⟩
  | d :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', acc, acc',
      hPlEq, htrie, hinvT, hag, hinvA, ⟨suf, hsuf⟩, hEnv, hLen, hNat, hTake, hplan, hchk => by
    unfold planDeclsFinalLoop at hplan
    cases hpl1 : planDeclCisFinal pre acc d with
    | none => rw [hpl1] at hplan; exact nomatch hplan
    | some acc1 =>
      rw [hpl1] at hplan
      unfold checkDeclsTrieFinalLoop at hchk
      cases hchk1 : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
      | error _ => rw [hchk1] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk1] at hchk
        obtain ⟨hinv1, hno1, _, _, _⟩ := planDeclCisFinal_inv hinvA hpl1
        obtain ⟨_, _, _, aRest, hRestEq⟩ := planDeclsFinalLoop_inv rest hinv1 hplan
        obtain ⟨ht1, hp1, hnat1', hl1, htk1, hag1⟩ :=
          checkDeclTrieFinal_take_and_len_sync htrie hinvT hag hinvA hEnv hLen hNat hTake hpl1 hchk1
        have hSuf1 : accFin.env.consts = (suf ++ aRest) ++ acc1.env.consts := by
          rw [hsuf, hRestEq, List.append_assoc]
        have hAcc1Take : acc1.env.consts.reverse = planned.take acc1.env.consts.length := by
          rw [hPlEq, hSuf1, List.reverse_append, List.take_left' (List.length_reverse)]
        have hEnv1 : env1 = acc1.env := env_eq_of_take_eq htk1 hAcc1Take hl1
        have hnat1 : ctx1.natOps = acc1.natOps := by
          rw [hnat1', hNat, hno1]
        obtain ⟨ht2, hp2, hnat2, hag2, hEnv2, hLen2, htk2⟩ :=
          checkDeclsTrieFinalLoop_take_and_len_sync rest hPlEq (ht1.trans htrie) (ht1 ▸ hinvT)
            hag1 hinv1 ⟨suf, hsuf⟩ hEnv1 hl1 hnat1 htk1 hplan hchk
        exact ⟨ht2.trans ht1, hp2.trans hp1, hnat2, hag2, hEnv2, hLen2, htk2⟩

private theorem advanceAssumedIdempLoop_take_and_len_sync
    {planned : List (ConstantInfo .anon)} :
    ∀ (cis : List (ConstantInfo .anon)) {limit0 limit limit' : Nat} {env env' : Env .anon},
      FinalTrieInv (mkFinalTrie planned) →
      EnvAgree (mkFinalTrie planned) limit env →
      env.consts.reverse = planned.take limit →
      advanceAssumedIdempLoop (mkFinalTrie planned) limit0 limit env cis = some (limit', env') →
      env' = installIdempSpec env cis ∧
      limit' = limit + (env'.consts.length - env.consts.length) ∧
      env'.consts.reverse = planned.take limit' ∧
      EnvAgree (mkFinalTrie planned) limit' env'
  | [], _, limit, limit', env, env', _, hag, hTake, h => by
    unfold advanceAssumedIdempLoop at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by omega, hTake, hag⟩
  | ci :: rest, limit0, limit, limit', env, env', hinvT, hag, hTake, h => by
    unfold advanceAssumedIdempLoop at h
    unfold installIdempSpec
    have hagCi := hag ci.name
    cases hlk : indexedFind? (mkFinalTrie planned) limit ci.name with
    | some c0 =>
      rw [hlk] at h hagCi
      rw [← hagCi]
      exact advanceAssumedIdempLoop_take_and_len_sync rest hinvT hag hTake h
    | none =>
      rw [hlk] at h hagCi
      rw [← hagCi]
      cases hnb : addedNoBackAuxOneIdx (mkFinalTrie planned) limit0 ci with
      | false => simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
      | true =>
        simp only [hnb, ↓reduceIte] at h
        cases hs : slotAdvance? (mkFinalTrie planned) limit ci with
        | none => rw [hs] at h; exact nomatch h
        | some l1 =>
          rw [hs] at h
          obtain ⟨rfl, hget⟩ := slotAdvance?_mkFinalTrie_getElem hs
          have hTake1 := list_reverse_take_step hTake hget
          obtain ⟨_, hag1⟩ := hag.step_slot hinvT hs
          obtain ⟨henv', hl', htk', hag'⟩ :=
            advanceAssumedIdempLoop_take_and_len_sync rest hinvT hag1 hTake1 h
          obtain ⟨ad, had⟩ := installIdempSpec_suffix rest ⟨ci :: env.consts⟩
          have hLenGe : env.consts.length + 1 ≤ env'.consts.length := by
            rw [henv', had, List.length_append, List.length_cons]; omega
          refine ⟨henv', ?_, htk', hag'⟩
          rw [hl']; simp only [List.length_cons]; omega

/-- One synchronized execution-and-plan record for a step in `execInterleavedFinalLoop`. -/
inductive ExecStepSync (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (ev : Evidences .anon) :
    InterleavedStep →
    (FinalEnv .anon × Nat × Env .anon) → (FinalEnv .anon × Nat × Env .anon) →
    PlanAcc → PlanAcc → Prop where
  | assumed {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
      {acc acc1 : PlanAcc} {cis : List (ConstantInfo .anon)}
      (hrec : StepPlanRecord rt hashWordsFn st (.assumed cis) acc acc1)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx1, limit1, env1))
      (hinv : PlanAccInv acc)
      (hEnvEq : envLeaf = acc.env)
      (hNatEq : ctx.natOps = acc.natOps)
      (hNatAsm : ctx.prim.natAssumed = acc.natAssumed) :
      ExecStepSync rt hashWordsFn st ev (.assumed cis) (ctx, limit, envLeaf) (ctx1, limit1, env1) acc acc1
  | owned {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
      {acc acc1 : PlanAcc} {ds : List (Declaration .anon)} {effPre : Bool}
      (hrec : StepPlanRecord rt hashWordsFn st (.owned ds effPre) acc acc1)
      (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds =
        .ok (ctx1, limit1, env1))
      (hinv : PlanAccInv acc)
      (hinv1 : PlanAccInv acc1)
      (hEnvEq : envLeaf = acc.env)
      (hEnvEq1 : env1 = acc1.env)
      (hNatEq : ctx.natOps = acc.natOps) :
      ExecStepSync rt hashWordsFn st ev (.owned ds effPre) (ctx, limit, envLeaf) (ctx1, limit1, env1) acc acc1

/-- Synchronized chain of `ExecStepSync` across all steps of `execInterleavedFinalLoop`. -/
inductive ExecPlanSync (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (ev : Evidences .anon) :
    List InterleavedStep →
    (FinalEnv .anon × Nat × Env .anon) → (FinalEnv .anon × Nat × Env .anon) →
    PlanAcc → PlanAcc → Prop where
  | nil (s : FinalEnv .anon × Nat × Env .anon) (acc : PlanAcc) :
      ExecPlanSync rt hashWordsFn st ev [] s s acc acc
  | cons {step : InterleavedStep} {rest : List InterleavedStep}
      {s0 s1 s2 : FinalEnv .anon × Nat × Env .anon} {acc0 acc1 acc2 : PlanAcc}
      (hhead : ExecStepSync rt hashWordsFn st ev step s0 s1 acc0 acc1)
      (hrest : ExecPlanSync rt hashWordsFn st ev rest s1 s2 acc1 acc2) :
      ExecPlanSync rt hashWordsFn st ev (step :: rest) s0 s2 acc0 acc2

private theorem execInterleavedFinalLoop_planChain_sync_aux
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {ev : Evidences .anon}
    {planned : List (ConstantInfo .anon)} {accFin : PlanAcc} :
    ∀ {steps : List InterleavedStep}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' : Env .anon}
      {acc : PlanAcc},
      planned = accFin.env.consts.reverse →
      ctx.trie = mkFinalTrie planned →
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit envLeaf →
      PlanAccInv acc →
      StepsPlanChain rt hashWordsFn st acc steps accFin →
      envLeaf = acc.env →
      limit = acc.env.consts.length →
      ctx.natOps = acc.natOps →
      ctx.prim.natAssumed = acc.natAssumed →
      envLeaf.consts.reverse = planned.take limit →
      execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', envLeaf') →
      ExecPlanSync rt hashWordsFn st ev steps (ctx, limit, envLeaf) (ctx', limit', envLeaf') acc accFin
  | [], ctx, ctx', limit, limit', envLeaf, envLeaf', acc,
      _, _, _, _, _, hchain, _, _, _, _, _, hexec => by
    cases hchain
    unfold execInterleavedFinalLoop at hexec
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hexec)
    exact .nil _ _
  | .assumed cis :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', acc,
      hPlEq, htrie, hinvT, hag, hinvA, hchain, hEnv, hLen, hNat, hNatAsm, hTake, hexec => by
    cases hchain with
    | @cons _ acc1 _ _ _ hhead hrest =>
      unfold execInterleavedFinalLoop at hexec; dsimp only at hexec
      cases hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis with
      | none => rw [hadv] at hexec; exact nomatch hexec
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at hexec
        cases hhead with
        | assumed hmem his hstep hacc1 =>
          have hadv' := hadv
          unfold advanceAssumedListFinal at hadv'; dsimp only at hadv'
          rw [htrie] at hadv'
          cases hloop : advanceAssumedIdempLoop (mkFinalTrie planned) limit limit envLeaf cis with
          | none => rw [hloop] at hadv'; exact nomatch hadv'
          | some p1 =>
            obtain ⟨l1, e1⟩ := p1
            rw [hloop] at hadv'; dsimp only at hadv'
            cases hok : (addedRecCtorsOkIdx (mkFinalTrie planned) l1 cis && assumedReservedBasisListOkFO cis) with
            | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at hadv'; exact nomatch hadv'
            | true =>
              simp only [hok, ↓reduceIte] at hadv'
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hadv')
              obtain ⟨henv1, hl1, htk1, hag1⟩ :=
                advanceAssumedIdempLoop_take_and_len_sync cis (htrie ▸ hinvT) (htrie ▸ hag) hTake hloop
              obtain ⟨hi1, he1, hno1, hna1⟩ := planPushCisIdemp_inv cis acc hinvA
              have hinv1 : PlanAccInv acc1 := by
                rw [hacc1]; dsimp only
                cases (!(planPushCisIdemp acc cis).natAssumed && listHasNatOpRoleFO cis)
                · exact hi1
                · exact hi1.with_natOps false
              have hEnv1 : env1 = acc1.env := by
                rw [hacc1]; dsimp only
                cases (!(planPushCisIdemp acc cis).natAssumed && listHasNatOpRoleFO cis) <;>
                  rw [henv1, hEnv, he1]
              have hLen1 : limit1 = acc1.env.consts.length := by
                rw [← hEnv1, hl1, hLen, ← hEnv]
                obtain ⟨ad, had⟩ := installIdempSpec_suffix cis envLeaf
                have : envLeaf.consts.length ≤ env1.consts.length := by
                  rw [henv1, had, List.length_append]; omega
                omega
              obtain ⟨htRef, hpRef, hnoRef⟩ := refreshFinalEnvCaps_fields ctx limit1
              obtain ⟨htDis, hpDis, hnoDis⟩ := disableNatOpsFinalEnv_fields (refreshFinalEnvCaps ctx limit1)
              have hNat1 : (if !ctx.prim.natAssumed && listHasNatOpRoleFO cis then
                  disableNatOpsFinalEnv (refreshFinalEnvCaps ctx limit1) else refreshFinalEnvCaps ctx limit1).natOps =
                  acc1.natOps := by
                rw [hacc1]; dsimp only
                rw [hna1, ← hNatAsm]
                cases (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) with
                | true => simp only [↓reduceIte]; exact hnoDis
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hno1]; exact hnoRef.trans hNat
              have hNatAsm1 : (if !ctx.prim.natAssumed && listHasNatOpRoleFO cis then
                  disableNatOpsFinalEnv (refreshFinalEnvCaps ctx limit1) else refreshFinalEnvCaps ctx limit1).prim.natAssumed =
                  acc1.natAssumed := by
                rw [hacc1]; dsimp only
                rw [hna1, ← hNatAsm]
                cases (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) with
                | true => simp only [↓reduceIte, hpDis, hpRef]
                | false => simp only [Bool.false_eq_true, ↓reduceIte, hpRef, hna1, hNatAsm]
              have ht1 : (if !ctx.prim.natAssumed && listHasNatOpRoleFO cis then
                  disableNatOpsFinalEnv (refreshFinalEnvCaps ctx limit1) else refreshFinalEnvCaps ctx limit1).trie =
                  mkFinalTrie planned := by
                cases (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) with
                | true => simp only [↓reduceIte]; exact htDis.trans (htRef.trans htrie)
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact htRef.trans htrie
              have hRec : ExecStepSync rt hashWordsFn st ev (.assumed cis)
                  (ctx, limit, envLeaf) (_, limit1, env1) acc acc1 :=
                .assumed (.assumed hmem his hstep hacc1) hadv hinvA hEnv hNat hNatAsm
              exact .cons hRec (execInterleavedFinalLoop_planChain_sync_aux
                hPlEq ht1 (ht1.symm ▸ (htrie ▸ hinvT)) (ht1.symm ▸ hag1) hinv1 hrest
                hEnv1 hLen1 hNat1 hNatAsm1 htk1 hexec)
  | .owned ds effPre :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', acc,
      hPlEq, htrie, hinvT, hag, hinvA, hchain, hEnv, hLen, hNat, hNatAsm, hTake, hexec => by
    cases hchain with
    | @cons _ acc1 _ _ _ hhead hrest =>
      unfold execInterleavedFinalLoop at hexec; dsimp only at hexec
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds with
      | error _ => rw [hchk] at hexec; exact nomatch hexec
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at hexec
        cases hhead with
        | owned hmem his hbuild hplan hf42 =>
          obtain ⟨hinv1, _, hna1, _, _⟩ := planDeclsFinalLoop_inv ds hinvA hplan
          obtain ⟨_, _, suf, hsuf⟩ := hrest.suffix hinv1
          obtain ⟨ht1, hp1, hnat1, hag1, hEnv1, hLen1, htk1⟩ :=
            checkDeclsTrieFinalLoop_take_and_len_sync ds hPlEq htrie hinvT hag hinvA
              ⟨suf, hsuf⟩ hEnv hLen hNat hTake hplan hchk
          have hNatAsm1 : ctx1.prim.natAssumed = acc1.natAssumed := by
            rw [hp1, hNatAsm, hna1]
          have hRec : ExecStepSync rt hashWordsFn st ev (.owned ds effPre)
              (ctx, limit, envLeaf) (ctx1, limit1, env1) acc acc1 :=
            .owned (.owned hmem his hbuild hplan hf42) hchk hinvA hinv1 hEnv hEnv1 hNat
          exact .cons hRec (execInterleavedFinalLoop_planChain_sync_aux
            hPlEq (ht1.trans htrie) (ht1 ▸ hinvT) hag1 hinv1 hrest
            hEnv1 hLen1 hnat1 hNatAsm1 htk1 hexec)

private theorem primDisableByKey_natOps (p : PrimEnable) (k : Key .anon) :
    (primDisableByKey p k).natOps = p.natOps := by
  cases k with
  | id _ | aux _ _ => rfl
  | role r =>
    unfold primDisableByKey; dsimp only
    split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

private theorem primDisableByConstList_natOps (p : PrimEnable) :
    ∀ (cis : List (ConstantInfo .anon)), (primDisableByConstList p cis).natOps = p.natOps
  | [] => rfl
  | ci :: rest => by
    unfold primDisableByConstList
    rw [primDisableByConstList_natOps, primDisableByKey_natOps]

private theorem primDisableByDecl_natOps (p : PrimEnable) (d : Declaration .anon) :
    (primDisableByDecl p d).natOps = p.natOps := by
  cases d with
  | axiomDecl _ | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | quotDecl _ _ =>
    exact primDisableByKey_natOps p _
  | basisDecl _ => rfl
  | indDecl block _ => exact primDisableByConstList_natOps p block

private theorem primDisableByDecls_natOps (p : PrimEnable) :
    ∀ (ds : List (Declaration .anon)), (primDisableByDecls p ds).natOps = p.natOps
  | [] => rfl
  | d :: rest => by
    unfold primDisableByDecls
    rw [primDisableByDecls_natOps, primDisableByDecl_natOps]

private theorem primDisableBySteps_natOps (p : PrimEnable) :
    ∀ (steps : List InterleavedStep), (primDisableBySteps p steps).natOps = p.natOps
  | [] => rfl
  | .assumed _ :: rest => primDisableBySteps_natOps p rest
  | .owned ds _ :: rest => by
    unfold primDisableBySteps
    rw [primDisableBySteps_natOps, primDisableByDecls_natOps]

private theorem primEnableForPlan_natOps (final : FinalTrie .anon) (steps : List InterleavedStep) :
    (primEnableForPlan final steps).natOps = true := by
  unfold primEnableForPlan; dsimp only
  split
  · exact primDisableBySteps_natOps _ steps
  · rfl

/-- **Master Plan-Execution Synchronization Theorem (`execInterleavedFinalLoop_planChain_sync`)**:
for EVERY successful `planInterleavedLoop` + `execInterleavedFinalLoop` run, produces a
step-by-step `ExecPlanSync` tying each `.assumed cis` and `.owned ds effPre` execution step to its
exact planner `(acc.trie, acc.env, acc.natOps, acc.natAssumed)` state! -/
theorem execInterleavedFinalLoop_planChain_sync
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {ev : Evidences .anon} {evPreOk allowNativePrims : Bool}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    {ctx' : FinalEnv .anon} {limit' : Nat} {env' : Env .anon}
    (hplan : planInterleavedLoop rt hashWordsFn st evPreOk .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
    (hexec : execInterleavedFinalLoop ev
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0, 0, Env.empty) steps = some (ctx', limit', env')) :
    ∃ accFin,
      PlanAccInv accFin ∧
      ExecPlanSync rt hashWordsFn st ev steps
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0, 0, Env.empty)
        (ctx', limit', env')
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims }
        accFin := by
  cases allowNativePrims with
  | false =>
    dsimp only at hexec ⊢
    obtain ⟨accFin, hinvFin, hchain, hPlEq⟩ := planInterleavedLoop_planChain hplan
    exact ⟨accFin, hinvFin, execInterleavedFinalLoop_planChain_sync_aux
      hPlEq rfl (mkFinalTrie_inv planned) (mkFinalTrie_agree planned)
      (PlanAccInv.empty true false) hchain rfl rfl rfl rfl rfl hexec⟩
  | true =>
    dsimp only at hexec ⊢
    obtain ⟨accFin, hinvFin, hchain, hPlEq⟩ := planInterleavedLoop_planChain hplan
    have hNat0 : (mkFinalEnvWithPrim (primEnableForPlan (mkFinalTrie planned) steps)
        (mkFinalTrie planned) 0).natOps = true :=
      primEnableForPlan_natOps (mkFinalTrie planned) steps
    have hNatAsm0 : (mkFinalEnvWithPrim (primEnableForPlan (mkFinalTrie planned) steps)
        (mkFinalTrie planned) 0).prim.natAssumed = true :=
      primEnableForPlan_natAssumed (mkFinalTrie planned) steps
    exact ⟨accFin, hinvFin, execInterleavedFinalLoop_planChain_sync_aux
      hPlEq rfl (mkFinalTrie_inv planned) (mkFinalTrie_agree planned)
      (PlanAccInv.empty true true) hchain rfl rfl hNat0 hNatAsm0 rfl hexec⟩


/-! ### 7.2 Unconditional `stepAssumedAt_projHeads` -/

theorem basisKind_declsA_no_projInfo (bk : BasisKind) :
    ∀ c ∈ (bk.declsA (md := .anon)), ∀ tbl, c ≠ .projInfo tbl := by
  cases bk <;> intro c hc tbl hEq <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact nomatch hEq

theorem basisKind_declsA_no_projTableName (bk : BasisKind) :
    ∀ c ∈ (bk.declsA (md := .anon)), ∀ T, c.name ≠ projTableName T := by
  cases bk <;> intro c hc T hEq <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact nomatch hEq

theorem installIdempSpec_find?_isSome_of_old :
    ∀ (cis : List (ConstantInfo .anon)) (env : Env .anon) (k : Key .anon),
      (env.find? k).isSome = true →
      ((installIdempSpec env cis).find? k).isSome = true
  | [], _, _, h => h
  | ci :: rest, env, k, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find?_isSome_of_old rest env k h
    | none =>
      apply installIdempSpec_find?_isSome_of_old rest ⟨ci :: env.consts⟩ k
      rw [Env.find?_cons]
      by_cases heq : ci.name = k
      · simp only [heq, ↓reduceIte]; rfl
      · simp only [heq, ↓reduceIte]; exact h

theorem installIdempSpec_find?_isSome_of_mem :
    ∀ (cis : List (ConstantInfo .anon)) (env : Env .anon) {c : ConstantInfo .anon},
      c ∈ cis →
      ((installIdempSpec env cis).find? c.name).isSome = true
  | [], _, _, h => nomatch h
  | ci :: rest, env, c, h => by
    unfold installIdempSpec
    rcases List.mem_cons.mp h with rfl | hrest
    · cases hf : env.find? c.name with
      | some _ =>
        exact installIdempSpec_find?_isSome_of_old rest env c.name (by rw [hf]; rfl)
      | none =>
        apply installIdempSpec_find?_isSome_of_old rest ⟨c :: env.consts⟩ c.name
        rw [Env.find?_cons]; simp only [↓reduceIte]; rfl
    · cases env.find? ci.name with
      | some _ => exact installIdempSpec_find?_isSome_of_mem rest env hrest
      | none => exact installIdempSpec_find?_isSome_of_mem rest ⟨ci :: env.consts⟩ hrest

private theorem listAppendConstInfo_eq (xs ys : List (ConstantInfo .anon)) :
    listAppendConstInfo xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listAppendConstInfo, ih]

private theorem buildAssumedSingletonCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {trie : FinalTrie .anon} {natOps : Bool}
    {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie natOps = some cis) :
    ∀ c ∈ cis, ∀ tbl, c ≠ .projInfo tbl := by
  unfold buildAssumedSingletonCis at hb; dsimp only at hb
  cases hinfo : lc.c.info with
  | quot q =>
    rw [hinfo] at hb; dsimp only at hb
    split at hb
    · obtain rfl := Option.some.inj hb
      exact basisKind_declsA_no_projInfo .quotK
    · exact nomatch hb
  | axio a =>
    rw [hinfo] at hb; dsimp only at hb
    split at hb
    · split at hb
      · obtain rfl := Option.some.inj hb; exact basisKind_declsA_no_projInfo .quotK
      · exact nomatch hb
    · split at hb; · exact nomatch hb
      split at hb
      · obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
      · split at hb; · exact nomatch hb
        obtain rfl := Option.some.inj hb
        intro c hc tbl hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq
  | defn d =>
    rw [hinfo] at hb; dsimp only at hb
    split at hb; · exact nomatch hb
    split at hb
    · obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
    · cases hk : d.kind with
      | thm =>
        rw [hk] at hb; dsimp only at hb
        split at hb; · exact nomatch hb
        obtain rfl := Option.some.inj hb
        intro c hc tbl hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq
      | opaq =>
        rw [hk] at hb; dsimp only at hb
        split at hb; · exact nomatch hb
        obtain rfl := Option.some.inj hb
        intro c hc tbl hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq
      | defn =>
        rw [hk] at hb; dsimp only at hb
        split at hb; · exact nomatch hb
        split at hb
        · split at hb; · exact nomatch hb
          split at hb
          · obtain rfl := Option.some.inj hb
            intro c hc tbl hEq
            rw [listAppendConstInfo_eq, List.mem_append] at hc
            rcases hc with hpu | hd
            · exact basisKind_declsA_no_projInfo .punitK c hpu tbl hEq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              subst hd; exact nomatch hEq
          · obtain rfl := Option.some.inj hb
            intro c hc tbl hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            subst hc; exact nomatch hEq
        · split at hb; · exact nomatch hb
          obtain rfl := Option.some.inj hb
          intro c hc tbl hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hEq
  | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ | muts _ =>
    rw [hinfo] at hb; obtain rfl := Option.some.inj hb
    intro _ hm; exact nomatch hm

private theorem buildAssumedStandaloneRecCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {recC : WConstant} {r : WRec} {trie : FinalTrie .anon} {natOps : Bool}
    {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedStandaloneRecCis rt hashWordsFn st addr recC r trie natOps = some cis) :
    ∀ c ∈ cis, ∀ tbl, c ≠ .projInfo tbl := by
  unfold buildAssumedStandaloneRecCis at hb; dsimp only at hb
  split at hb
  · split at hb
    · obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
    · exact nomatch hb
  · split at hb
    · obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
    · split at hb; · exact nomatch hb
      split at hb; · exact nomatch hb
      split at hb
      · obtain ⟨_, _, _, _, rfl, _⟩ := buildAssumedNativeRecCi_shape hb
        intro c hc tbl hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq
      · split at hb; · exact nomatch hb
        split at hb; · exact nomatch hb
        split at hb; · exact nomatch hb
        obtain rfl := Option.some.inj hb
        intro c hc tbl hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact nomatch hEq

private theorem buildAssumedInlineRecCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {idx : Nat} {blockAddr : DigestWords} {trie : FinalTrie .anon}
    {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedInlineRecCis rt hashWordsFn st addr idx blockAddr trie natOps = some cis) :
    ∀ c ∈ cis, ∀ tbl, c ≠ .projInfo tbl := by
  unfold buildAssumedInlineRecCis at hb; dsimp only at hb
  cases hlk : constTrieLookup st.consts blockAddr with
  | none => rw [hlk] at hb; exact nomatch hb
  | some blkLC =>
    rw [hlk] at hb; dsimp only at hb
    cases hu : wConstIsUnsafe blkLC.c with
    | true => rw [hu] at hb; exact nomatch hb
    | false =>
      rw [hu] at hb; dsimp only at hb
      cases hi : blkLC.c.info with
      | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
        rw [hi] at hb; obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
      | muts ms =>
        rw [hi] at hb; dsimp only at hb
        cases hnd : !wMutConstsNoDefn ms with
        | true => simp only [hnd, ↓reduceIte] at hb; exact nomatch hb
        | false =>
          simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hb
          cases hmi : mutsHasIndc ms with
          | false => rw [hmi] at hb; obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
          | true =>
            rw [hmi] at hb; dsimp only at hb
            cases hf : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
            | some _ => rw [hf] at hb; obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
            | none =>
              rw [hf] at hb; dsimp only at hb
              cases hres : keyListContainsFO reservedBasisNames (keyOfAddrWith rt st.modelKeys addr) with
              | true => simp only [hres, ↓reduceIte] at hb; exact nomatch hb
              | false =>
                simp only [hres, Bool.false_eq_true, ↓reduceIte] at hb
                cases hnth : nthMutConst? idx ms with
                | none => rw [hnth] at hb; exact nomatch hb
                | some m =>
                  rw [hnth] at hb
                  cases m with
                  | indc _ | defn _ => exact nomatch hb
                  | recr r =>
                    dsimp only at hb
                    cases hfi : findFirstIndc 0 ms with
                    | none => rw [hfi] at hb; exact nomatch hb
                    | some fp =>
                      obtain ⟨firstPos, firstInd⟩ := fp
                      rw [hfi] at hb; dsimp only at hb
                      cases h1 : Nat.beq (mutsIndcCount ms) 1 with
                      | false => rw [h1] at hb; exact nomatch hb
                      | true =>
                        rw [h1] at hb; dsimp only at hb
                        cases hmod : blockIsModeled hashWordsFn st blockAddr blkLC.c ms with
                        | none => rw [hmod] at hb; exact nomatch hb
                        | some b =>
                          rw [hmod] at hb
                          cases b with
                          | true => exact nomatch hb
                          | false =>
                            dsimp only at hb
                            obtain ⟨_, _, _, _, rfl, _⟩ := buildAssumedNativeRecCi_shape hb
                            intro c hc tbl hEq
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            subst hc; exact nomatch hEq

private theorem buildAssumedOneMutsDefnCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {idx : Nat} {blockAddr : DigestWords}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blockAddr trie natOps = some cis) :
    ∀ c ∈ cis, ∀ tbl, c ≠ .projInfo tbl := by
  unfold buildAssumedOneMutsDefnCis at hb; dsimp only at hb
  cases hres : ((basisKindOfRoleAddr? rt addr).isSome || keyListContainsFO reservedBasisNames (keyOfAddrWith rt st.modelKeys addr)) with
  | true => simp only [hres, ↓reduceIte] at hb; exact nomatch hb
  | false =>
    simp only [hres, Bool.false_eq_true, ↓reduceIte] at hb
    cases hf : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
    | some _ => rw [hf] at hb; obtain rfl := Option.some.inj hb; intro _ hm; exact nomatch hm
    | none =>
      rw [hf] at hb; dsimp only at hb
      cases hlk : constTrieLookup st.consts blockAddr with
      | none => rw [hlk] at hb; exact nomatch hb
      | some blkLC =>
        rw [hlk] at hb; dsimp only at hb
        cases hu : wConstIsUnsafe blkLC.c with
        | true => rw [hu] at hb; exact nomatch hb
        | false =>
          rw [hu] at hb; dsimp only at hb
          cases hi : blkLC.c.info with
          | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
            rw [hi] at hb; exact nomatch hb
          | muts ms =>
            rw [hi] at hb; dsimp only at hb
            cases hok : (mutsHasIndc ms || !wMutConstsAllDefn ms) with
            | true => simp only [hok, ↓reduceIte] at hb; exact nomatch hb
            | false =>
              simp only [hok, Bool.false_eq_true, ↓reduceIte] at hb
              cases hnth : nthMutConst? idx ms with
              | none => rw [hnth] at hb; exact nomatch hb
              | some m =>
                rw [hnth] at hb
                cases m with
                | indc _ | recr _ => exact nomatch hb
                | defn d =>
                  dsimp only at hb
                  cases hrec : buildRecurKeysForIdxs rt hashWordsFn st.modelKeys blockAddr idx ms
                      (idxKeyInsert .empty idx (keyOfAddrWith rt st.modelKeys addr)) _ with
                  | none => rw [hrec] at hb; exact nomatch hb
                  | some recurKeysTree =>
                    rw [hrec] at hb; dsimp only at hb
                    cases hty : finalizeAssumedExpr trie _ natOps with
                    | none => rw [hty] at hb; exact nomatch hb
                    | some tyA =>
                      rw [hty] at hb; dsimp only at hb
                      cases hk : d.kind with
                      | thm =>
                        rw [hk] at hb; obtain rfl := Option.some.inj hb
                        intro c hc tbl hEq
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        subst hc; exact nomatch hEq
                      | opaq =>
                        rw [hk] at hb; obtain rfl := Option.some.inj hb
                        intro c hc tbl hEq
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        subst hc; exact nomatch hEq
                      | defn =>
                        rw [hk] at hb; dsimp only at hb
                        split at hb
                        · split at hb; · exact nomatch hb
                          split at hb
                          · obtain rfl := Option.some.inj hb
                            rw [listAppendConstInfo_eq]
                            intro c hc tbl hEq
                            rcases List.mem_append.mp hc with h1 | h2
                            · exact basisKind_declsA_no_projInfo .punitK c h1 tbl hEq
                            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                              subst h2; exact nomatch hEq
                          · obtain rfl := Option.some.inj hb
                            intro c hc tbl hEq
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            subst hc; exact nomatch hEq
                        · split at hb; · exact nomatch hb
                          obtain rfl := Option.some.inj hb
                          intro c hc tbl hEq
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                          subst hc; exact nomatch hEq

private theorem buildAssumedMutsDefnCis_go_no_projInfo
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (natAssumed : Bool)
    (conv : ConvCtx) (rctx : RootConvCtx) :
    ∀ (ms : List WMutConst) (idx rootOff : Nat) (tCur : FinalTrie .anon) (curNatOps : Bool)
      (revAcc cis : List (ConstantInfo .anon)),
      (∀ x ∈ revAcc, ∀ tbl, x ≠ .projInfo tbl) →
      buildAssumedMutsDefnCis.go rt hashWordsFn st blockAddr c natAssumed conv rctx
        idx rootOff tCur curNatOps revAcc ms = some cis →
      ∀ x ∈ cis, ∀ tbl, x ≠ .projInfo tbl
  | [], _, _, _, _, revAcc, cis, hacc, h => by
    unfold buildAssumedMutsDefnCis.go at h
    obtain rfl := Option.some.inj h
    intro x hx tbl hEq
    rw [listReverseConstInfo_eq, List.mem_reverse] at hx
    exact hacc x hx tbl hEq
  | .defn d :: rest, idx, rootOff, tCur, curNatOps, revAcc, cis, hacc, h => by
    unfold buildAssumedMutsDefnCis.go at h; dsimp only at h
    split at h; · exact nomatch h
    split at h
    · exact buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed conv rctx
        rest _ _ _ _ revAcc cis hacc h
    · split at h; · exact nomatch h
      cases hk : d.kind with
      | thm =>
        rw [hk] at h; dsimp only at h
        refine buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed conv rctx
          rest _ _ _ _ _ cis ?_ h
        intro x hx tbl hEq
        rcases List.mem_cons.mp hx with rfl | hold
        · exact nomatch hEq
        · exact hacc x hold tbl hEq
      | opaq =>
        rw [hk] at h; dsimp only at h
        refine buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed conv rctx
          rest _ _ _ _ _ cis ?_ h
        intro x hx tbl hEq
        rcases List.mem_cons.mp hx with rfl | hold
        · exact nomatch hEq
        · exact hacc x hold tbl hEq
      | defn =>
        rw [hk] at h; dsimp only at h
        split at h
        · split at h; · exact nomatch h
          refine buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed conv rctx
            rest _ _ _ _ _ cis ?_ h
          intro x hx tbl hEq
          rcases List.mem_cons.mp hx with rfl | h1
          · exact nomatch hEq
          · cases hpu : (indexedFind? tCur 0 punitName).isNone with
            | false => rw [hpu] at h1; exact hacc x h1 tbl hEq
            | true =>
              rw [hpu] at h1; dsimp only at h1
              rw [listReverseConstInfoAux_eq, List.mem_append, List.mem_reverse] at h1
              rcases h1 with hpu' | hold
              · exact basisKind_declsA_no_projInfo .punitK x hpu' tbl hEq
              · exact hacc x hold tbl hEq
        · split at h; · exact nomatch h
          refine buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed conv rctx
            rest _ _ _ _ _ cis ?_ h
          intro x hx tbl hEq
          rcases List.mem_cons.mp hx with rfl | hold
          · exact nomatch hEq
          · exact hacc x hold tbl hEq
  | .indc _ :: _, _, _, _, _, _, _, _, h | .recr _ :: _, _, _, _, _, _, _, _, h => by
    unfold buildAssumedMutsDefnCis.go at h; exact nomatch h

private theorem buildAssumedMutsDefnCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {trie : FinalTrie .anon} {natOps natAssumed : Bool} {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedMutsDefnCis rt hashWordsFn st blockAddr c ms trie natOps natAssumed = some cis) :
    ∀ x ∈ cis, ∀ tbl, x ≠ .projInfo tbl := by
  unfold buildAssumedMutsDefnCis at hb; dsimp only at hb
  exact buildAssumedMutsDefnCis_go_no_projInfo rt hashWordsFn st blockAddr c natAssumed _ _
    ms 0 0 trie natOps [] cis (fun _ hm => nomatch hm) hb

private theorem buildAssumedMutsRecsCis_prepAll_no_projInfo
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool) (indLvls : Nat)
    (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree) :
    ∀ (ms : List WMutConst) (j rootOff : Nat) (trieRule tFin : FinalTrie .anon)
      (preps : List PreparedAssumedRec),
      buildAssumedMutsRecsCis.prepAll rt hashWordsFn st blockAddr recC rms trie natOps
        indLvls refsTree refKeysTree recurKeysTree j rootOff trieRule ms = some (tFin, preps) →
      ∀ p ∈ preps, ∀ ci, p = .native ci → ∀ tbl, ci ≠ .projInfo tbl
  | [], _, _, _, _, preps, h => by
    unfold buildAssumedMutsRecsCis.prepAll at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    intro _ hm; exact nomatch hm
  | .recr r :: rest, j, rootOff, trieRule, tFin, preps, h => by
    unfold buildAssumedMutsRecsCis.prepAll at h; dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h
          · exact buildAssumedMutsRecsCis_prepAll_no_projInfo rt hashWordsFn st blockAddr recC _
              trie natOps indLvls refsTree refKeysTree recurKeysTree rest _ _ _ _ preps h
          · exact nomatch h
        · exact nomatch h
      · exact buildAssumedMutsRecsCis_prepAll_no_projInfo rt hashWordsFn st blockAddr recC rms
          trie natOps indLvls refsTree refKeysTree recurKeysTree rest _ _ _ _ preps h
    · split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h
      · cases hnat : buildAssumedNativeRecCi trie _ _ _ _ _ _ r with
        | none => rw [hnat] at h; exact nomatch h
        | some nativeCis =>
          rw [hnat] at h
          obtain ⟨_, _, _, _, rfl, _⟩ := buildAssumedNativeRecCi_shape hnat
          dsimp only at h
          cases hrest : buildAssumedMutsRecsCis.prepAll rt hashWordsFn st blockAddr recC rms
              trie natOps indLvls refsTree refKeysTree recurKeysTree _ _ _ rest with
          | none => rw [hrest] at h; exact nomatch h
          | some q =>
            rw [hrest] at h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            intro p hp ci hEq tbl hProj
            rcases List.mem_cons.mp hp with rfl | hmem
            · cases hEq; exact nomatch hProj
            · exact buildAssumedMutsRecsCis_prepAll_no_projInfo rt hashWordsFn st blockAddr recC rms
                trie natOps indLvls refsTree refKeysTree recurKeysTree rest _ _ _ _ _ hrest p hmem ci hEq tbl hProj
      · split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hrest : buildAssumedMutsRecsCis.prepAll rt hashWordsFn st blockAddr recC rms
            trie natOps indLvls refsTree refKeysTree recurKeysTree _ _ _ rest with
        | none => rw [hrest] at h; exact nomatch h
        | some q =>
          rw [hrest] at h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          intro p hp ci hEq tbl hProj
          rcases List.mem_cons.mp hp with rfl | hmem
          · cases hEq
          · exact buildAssumedMutsRecsCis_prepAll_no_projInfo rt hashWordsFn st blockAddr recC rms
              trie natOps indLvls refsTree refKeysTree recurKeysTree rest _ _ _ _ _ hrest p hmem ci hEq tbl hProj
  | .indc _ :: _, _, _, _, _, _, h | .defn _ :: _, _, _, _, _, _, h => by
    unfold buildAssumedMutsRecsCis.prepAll at h; exact nomatch h

private theorem buildAssumedMutsRecsCis_finishAll_no_projInfo
    (st : LoadedEnv) (recC : WConstant) (natOps : Bool) (indLvls : Nat)
    (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree)
    (trieRule : FinalTrie .anon) :
    ∀ (preps : List PreparedAssumedRec) (tCur : FinalTrie .anon)
      (revAcc cis : List (ConstantInfo .anon)),
      (∀ p ∈ preps, ∀ ci, p = .native ci → ∀ tbl, ci ≠ .projInfo tbl) →
      (∀ x ∈ revAcc, ∀ tbl, x ≠ .projInfo tbl) →
      buildAssumedMutsRecsCis.finishAll st recC natOps indLvls refsTree refKeysTree recurKeysTree
        trieRule tCur revAcc preps = some cis →
      ∀ x ∈ cis, ∀ tbl, x ≠ .projInfo tbl
  | [], _, revAcc, cis, _, hacc, h => by
    unfold buildAssumedMutsRecsCis.finishAll at h
    obtain rfl := Option.some.inj h
    intro x hx tbl hEq
    rw [listReverseConstInfo_eq, List.mem_reverse] at hx
    exact hacc x hx tbl hEq
  | p :: rest, tCur, revAcc, cis, hpreps, hacc, h => by
    unfold buildAssumedMutsRecsCis.finishAll at h
    have hprepsR : ∀ q ∈ rest, ∀ ci, q = .native ci → ∀ tbl, ci ≠ .projInfo tbl :=
      fun q hq => hpreps q (List.mem_cons_of_mem p hq)
    cases p with
    | native ci =>
      dsimp only at h
      refine buildAssumedMutsRecsCis_finishAll_no_projInfo st recC natOps indLvls
        refsTree refKeysTree recurKeysTree trieRule rest _ _ cis hprepsR ?_ h
      intro x hx tbl hEq
      rcases List.mem_cons.mp hx with rfl | hold
      · exact hpreps (.native x) List.mem_cons_self x rfl tbl hEq
      · exact hacc x hold tbl hEq
    | modeled rKey cvR r majorIdx rulePrefix large rootOff ctorKeys =>
      dsimp only at h
      split at h; · exact nomatch h
      refine buildAssumedMutsRecsCis_finishAll_no_projInfo st recC natOps indLvls
        refsTree refKeysTree recurKeysTree trieRule rest _ _ cis hprepsR ?_ h
      intro x hx tbl hEq
      rcases List.mem_cons.mp hx with rfl | hold
      · exact nomatch hEq
      · exact hacc x hold tbl hEq

private theorem buildAssumedMutsRecsCis_no_projInfo
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {recC : WConstant} {rms : List WMutConst}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedMutsRecsCis rt hashWordsFn st blockAddr recC rms trie natOps = some cis) :
    ∀ x ∈ cis, ∀ tbl, x ≠ .projInfo tbl := by
  unfold buildAssumedMutsRecsCis at hb; dsimp only at hb
  split at hb; · exact nomatch hb
  split at hb; · exact nomatch hb
  rename_i tFin preps hprep
  have hp := buildAssumedMutsRecsCis_prepAll_no_projInfo rt hashWordsFn st blockAddr recC rms trie
    natOps _ _ _ _ rms 0 0 trie tFin preps hprep
  exact buildAssumedMutsRecsCis_finishAll_no_projInfo st recC natOps _ _ _ _ tFin
    preps trie [] cis hp (fun _ hm => nomatch hm) hb

private theorem checkConstantValFast_name {trie : FinalTrie .anon} {cv cvA : ConstantVal .anon}
    {natOps : Bool} (h : checkConstantValFast trie cv natOps = .ok cvA) : cvA.name = cv.name := by
  unfold checkConstantValFast at h
  by_cases h1 : (indexedFind? trie 0 cv.name).isSome = true
  · simp only [h1, ↓reduceIte] at h; exact nomatch h
  simp only [h1] at h
  by_cases h2 : keyListContainsFO reservedBasisNames cv.name = true
  · simp only [h2, ↓reduceIte] at h; exact nomatch h
  simp only [h2] at h
  by_cases h3 : keyIsProjFnShapeFO cv.name = true
  · simp only [h3, ↓reduceIte] at h; exact nomatch h
  simp only [h3] at h
  by_cases h4 : (!natListNodupFO cv.levelParams) = true
  · simp only [h4, ↓reduceIte] at h; exact nomatch h
  simp only [h4] at h
  by_cases h5 : (!looseBVarsBoundedFO 0 cv.type) = true
  · simp only [h5, ↓reduceIte] at h; exact nomatch h
  simp only [h5] at h
  by_cases h6 : hasFvarFO cv.type = true
  · simp only [h6, ↓reduceIte] at h; exact nomatch h
  simp only [h6] at h
  cases han : annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false 0 cv.type with
  | error _ => rw [han] at h; exact nomatch h
  | ok type' =>
    rw [han] at h; dsimp only at h
    by_cases h7 : (!(exprAllLevelParamsDefinedFO cv.levelParams cv.type &&
        exprAllLevelParamsDefinedFO cv.levelParams type')) = true
    · simp only [h7, ↓reduceIte] at h; exact nomatch h
    simp only [h7] at h
    by_cases h8 : (!constsResolveIdx trie 0 type') = true
    · simp only [h8, ↓reduceIte] at h; exact nomatch h
    simp only [h8] at h
    cases hinf : inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 type' with
    | error _ => rw [hinf] at h; exact nomatch h
    | ok stype =>
      rw [hinf] at h; dsimp only at h
      cases hens : ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 stype with
      | error _ => rw [hens] at h; exact nomatch h
      | ok _ =>
        rw [hens] at h
        have hEq := SilentM.ok.inj h
        rw [← hEq]

private theorem checkSumTeleFallbackFast_name {trie : FinalTrie .anon} {cv cvTa0 cvTa : ConstantVal .anon}
    {n : Nat} {s : Level} {natOps : Bool}
    (h : checkSumTeleFallbackFast trie cv n cvTa0 natOps = .ok (cvTa, s)) : cvTa.name = cv.name := by
  unfold checkSumTeleFallbackFast at h
  cases hw : whnfTelescopeFast trie natOps 0 n cvTa0.type with
  | error _ => rw [hw] at h; exact nomatch h
  | ok r =>
    rw [hw] at h; dsimp only at h
    cases hcv : checkConstantValFast trie { cv with type := closeTelescope r.1 0 (.sort r.2) } natOps with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cvA =>
      rw [hcv] at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hnm := checkConstantValFast_name hcv; exact hnm

private theorem checkSumTeleFast_name {trie : FinalTrie .anon} {cv cvTa : ConstantVal .anon}
    {n : Nat} {s : Level} {natOps : Bool}
    (h : checkSumTeleFast trie cv n cv natOps = .ok (cvTa, s)) : cvTa.name = cv.name := by
  unfold checkSumTeleFast at h
  cases hsp : stripPisFO n cv.type with
  | none => rw [hsp] at h; exact checkSumTeleFallbackFast_name h
  | some p =>
    rw [hsp] at h; dsimp only at h
    cases h2 : p.2 with
    | sort u =>
      rw [h2] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [h2] at h; exact checkSumTeleFallbackFast_name h

private theorem normAssumedIndType_name {trie : FinalTrie .anon} {cvT cvTa : ConstantVal .anon}
    {nTele : Nat} {s : Level} {natOps : Bool}
    (h : normAssumedIndType trie cvT nTele natOps = some (cvTa, s)) : cvTa.name = cvT.name := by
  unfold normAssumedIndType at h
  cases hsp : stripPisFO nTele cvT.type with
  | none =>
    rw [hsp] at h; dsimp only at h
    cases ht : checkSumTeleFast trie cvT nTele cvT natOps with
    | error _ => rw [ht] at h; exact nomatch h
    | ok r => rw [ht] at h; obtain rfl := Option.some.inj h; exact checkSumTeleFast_name ht
  | some p =>
    rw [hsp] at h; dsimp only at h
    cases h2 : p.2 with
    | sort u => rw [h2] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); rfl
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [h2] at h; dsimp only at h
      cases ht : checkSumTeleFast trie cvT nTele cvT natOps with
      | error _ => rw [ht] at h; exact nomatch h
      | ok r => rw [ht] at h; obtain rfl := Option.some.inj h; exact checkSumTeleFast_name ht

private theorem buildAssumedMutsIndCis_prepInds_name
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps isNativeSingle : Bool) (rctx : RootConvCtx) :
    ∀ (ms : List WMutConst) (idx rootOff : Nat) (trieTmp tFin : FinalTrie .anon)
      (preps : List PreparedAssumedInd),
      buildAssumedMutsIndCis.prepInds rt hashWordsFn blockAddr trie natOps isNativeSingle
        rctx idx rootOff trieTmp ms = some (tFin, preps) →
      ∀ p ∈ preps, p.cvT.name = p.iKey
  | [], _, _, _, _, preps, h => by
    unfold buildAssumedMutsIndCis.prepInds at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    intro _ hm; exact nomatch hm
  | m :: rest, idx, rootOff, trieTmp, tFin, preps, h => by
    unfold buildAssumedMutsIndCis.prepInds at h; dsimp only at h
    cases m with
    | indc ind =>
      dsimp only at h
      cases hfin : finalizeAssumedExpr trie (convertRootSlotCtx rctx rootOff ind.typ) natOps with
      | none => rw [hfin] at h; exact nomatch h
      | some kty =>
        rw [hfin] at h; dsimp only at h
        cases isNativeSingle with
        | false =>
          dsimp only at h
          cases hrest : buildAssumedMutsIndCis.prepInds rt hashWordsFn blockAddr trie natOps false
              rctx _ _ _ rest with
          | none => rw [hrest] at h; exact nomatch h
          | some q =>
            rw [hrest] at h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · rfl
            · exact buildAssumedMutsIndCis_prepInds_name rt hashWordsFn blockAddr trie natOps
                false rctx rest _ _ _ _ _ hrest p hmem
        | true =>
          dsimp only at h
          cases hnorm : normAssumedIndType trie
              ⟨keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr idx (.indc ind)),
               levelParamsRange ind.lvls, kty⟩ (Nat.add ind.params ind.indices) natOps with
          | none => rw [hnorm] at h; exact nomatch h
          | some pr =>
            obtain ⟨cvTa, resSort⟩ := pr
            rw [hnorm] at h; dsimp only at h
            have hName := normAssumedIndType_name hnorm
            cases hrest : buildAssumedMutsIndCis.prepInds rt hashWordsFn blockAddr trie natOps true
                rctx _ _ _ rest with
            | none => rw [hrest] at h; exact nomatch h
            | some q =>
              rw [hrest] at h
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hName
              · exact buildAssumedMutsIndCis_prepInds_name rt hashWordsFn blockAddr trie natOps
                  true rctx rest _ _ _ _ _ hrest p hmem
    | defn _ | recr _ =>
      exact buildAssumedMutsIndCis_prepInds_name rt hashWordsFn blockAddr trie natOps
        isNativeSingle rctx rest _ _ _ _ preps h

private theorem pushAssumedCtorsLocal_mono :
    ∀ (ctors : List (ConstantVal .anon × Nat × Nat)) (t : FinalTrie .anon)
      (revAcc : List (ConstantInfo .anon)) (ci : ConstantInfo .anon),
      ci ∈ revAcc → ci ∈ (pushAssumedCtorsLocal t revAcc ctors).2
  | [], _, _, _, h => h
  | (_, _, _) :: rest, _, _, ci, h =>
    pushAssumedCtorsLocal_mono rest _ _ ci (List.mem_cons_of_mem _ h)

private theorem pushAssumedCtorsLocal_mem_or_ctor :
    ∀ (ctors : List (ConstantVal .anon × Nat × Nat)) (t : FinalTrie .anon)
      (revAcc : List (ConstantInfo .anon)) (x : ConstantInfo .anon),
      x ∈ (pushAssumedCtorsLocal t revAcc ctors).2 →
      x ∈ revAcc ∨ ∃ cv nP nF, x = .ctorInfo cv nP nF
  | [], _, _, _, h => Or.inl h
  | (cv, nP, nF) :: rest, _, _, x, h => by
    rcases pushAssumedCtorsLocal_mem_or_ctor rest _ _ x h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hold
      · exact Or.inr ⟨cv, nP, nF, rfl⟩
      · exact Or.inl hold
    · exact Or.inr h2

private theorem buildAssumedMutsIndCis_buildInds_projHeads
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (natOps isNativeSingle : Bool)
    (rctx : RootConvCtx) (trieTmp : FinalTrie .anon) :
    ∀ (preps : List PreparedAssumedInd) (tCur tOut : FinalTrie .anon)
      (revAcc revOut : List (ConstantInfo .anon)),
      (∀ p ∈ preps, p.cvT.name = p.iKey) →
      (∀ x ∈ revAcc, ∀ tbl, x = .projInfo tbl →
        (∃ cT ∈ revAcc, cT.name = tbl.structName) ∧
        (∃ cC ∈ revAcc, cC.name = tbl.ctor) ∧
        tbl.off = 1) →
      buildAssumedMutsIndCis.buildInds rt hashWordsFn blockAddr natOps isNativeSingle
        rctx trieTmp tCur revAcc preps = some (tOut, revOut) →
      (∀ x ∈ revAcc, x ∈ revOut) ∧
      (∀ x ∈ revOut, ∀ tbl, x = .projInfo tbl →
        (∃ cT ∈ revOut, cT.name = tbl.structName) ∧
        (∃ cC ∈ revOut, cC.name = tbl.ctor) ∧
        tbl.off = 1)
  | [], _, _, revAcc, revOut, _, hacc, h => by
    unfold buildAssumedMutsIndCis.buildInds at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨fun _ hx => hx, hacc⟩
  | p :: rest, tCur, tOut, revAcc, revOut, hnames, hacc, h => by
    have hpName : p.cvT.name = p.iKey := hnames p List.mem_cons_self
    have hnamesR : ∀ q ∈ rest, q.cvT.name = q.iKey := fun q hq => hnames q (List.mem_cons_of_mem p hq)
    unfold buildAssumedMutsIndCis.buildInds at h; dsimp only at h
    cases hct : convertAssumedCtors rt hashWordsFn blockAddr p.idx trieTmp rctx p.ctorsRootOff p.ind.ctors natOps with
    | none => rw [hct] at h; exact nomatch h
    | some rawCtorList =>
      rw [hct] at h; dsimp only at h
      cases isNativeSingle with
      | false =>
        dsimp only at h
        have hCaps : (match rawCtorList with | [] => ({} : IndCaps .anon) | (_, _, _) :: [] => {} | (_, _, _) :: _ :: _ => {}) = {} := by
          cases rawCtorList with
          | nil => rfl
          | cons a as => cases as <;> rfl
        have hNextOpt : ∀ (t2 : FinalTrie .anon) (r2 : List (ConstantInfo .anon)),
            (match rawCtorList with
             | [] => some (t2, r2)
             | (_, _, _) :: [] => some (t2, r2)
             | (_, _, _) :: _ :: _ => some (t2, r2)) = some (t2, r2) := by
          intro t2 r2
          cases rawCtorList with
          | nil => rfl
          | cons a as => cases as <;> rfl
        cases rawCtorList with
        | nil =>
          dsimp only at h
          have hih := buildAssumedMutsIndCis_buildInds_projHeads rt hashWordsFn blockAddr natOps false rctx trieTmp
            rest _ tOut _ revOut hnamesR (fun x hx tbl hEq => by
              rcases List.mem_cons.mp hx with rfl | hold
              · exact nomatch hEq
              · obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hacc x hold tbl hEq
                exact ⟨⟨cT, List.mem_cons_of_mem _ hcT, hTn⟩, ⟨cC, List.mem_cons_of_mem _ hcC, hCn⟩, hoff⟩) h
          exact ⟨fun x hx => hih.1 x (List.mem_cons_of_mem _ hx), hih.2⟩
        | cons c0 cs0 =>
          cases cs0 with
          | nil =>
            dsimp only at h
            have hPushSub : ∀ x ∈ revAcc, x ∈ (pushAssumedCtorsLocal (tCur.overlay (.indInfo p.cvT {})) (.indInfo p.cvT {} :: revAcc) [c0]).2 :=
              fun x hx => pushAssumedCtorsLocal_mono [c0] _ _ x (List.mem_cons_of_mem _ hx)
            have hPushProj : ∀ x ∈ (pushAssumedCtorsLocal (tCur.overlay (.indInfo p.cvT {})) (.indInfo p.cvT {} :: revAcc) [c0]).2,
                ∀ tbl, x = .projInfo tbl → x ∈ revAcc := by
              intro x hx tbl hEq
              rcases pushAssumedCtorsLocal_mem_or_ctor [c0] _ _ x hx with h1 | ⟨_, _, _, h2⟩
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact nomatch hEq
                · exact h2
              · subst h2; exact nomatch hEq
            have hih := buildAssumedMutsIndCis_buildInds_projHeads rt hashWordsFn blockAddr natOps false rctx trieTmp
              rest _ tOut _ revOut hnamesR (fun x hx tbl hEq => by
                obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hacc x (hPushProj x hx tbl hEq) tbl hEq
                exact ⟨⟨cT, hPushSub cT hcT, hTn⟩, ⟨cC, hPushSub cC hcC, hCn⟩, hoff⟩) h
            exact ⟨fun x hx => hih.1 x (hPushSub x hx), hih.2⟩
          | cons c1 cs1 =>
            dsimp only at h
            have hPushSub : ∀ x ∈ revAcc, x ∈ (pushAssumedCtorsLocal (tCur.overlay (.indInfo p.cvT {})) (.indInfo p.cvT {} :: revAcc) (c0 :: c1 :: cs1)).2 :=
              fun x hx => pushAssumedCtorsLocal_mono (c0 :: c1 :: cs1) _ _ x (List.mem_cons_of_mem _ hx)
            have hPushProj : ∀ x ∈ (pushAssumedCtorsLocal (tCur.overlay (.indInfo p.cvT {})) (.indInfo p.cvT {} :: revAcc) (c0 :: c1 :: cs1)).2,
                ∀ tbl, x = .projInfo tbl → x ∈ revAcc := by
              intro x hx tbl hEq
              rcases pushAssumedCtorsLocal_mem_or_ctor (c0 :: c1 :: cs1) _ _ x hx with h1 | ⟨_, _, _, h2⟩
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact nomatch hEq
                · exact h2
              · subst h2; exact nomatch hEq
            have hih := buildAssumedMutsIndCis_buildInds_projHeads rt hashWordsFn blockAddr natOps false rctx trieTmp
              rest _ tOut _ revOut hnamesR (fun x hx tbl hEq => by
                obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hacc x (hPushProj x hx tbl hEq) tbl hEq
                exact ⟨⟨cT, hPushSub cT hcT, hTn⟩, ⟨cC, hPushSub cC hcC, hCn⟩, hoff⟩) h
            exact ⟨fun x hx => hih.1 x (hPushSub x hx), hih.2⟩
      | true =>
        dsimp only at h
        cases hnorm : normAssumedCtorList trieTmp p.iKey natOps rawCtorList with
        | none => rw [hnorm] at h; exact nomatch h
        | some ctorList =>
          rw [hnorm] at h; dsimp only at h
          let indCi : ConstantInfo .anon := .indInfo p.cvT
            (match ctorList with
             | [] => {}
             | (cvCa, _, nF) :: moreCs =>
               match moreCs with
               | _ :: _ => {}
               | [] =>
                 { eta := p.ind.indices.beq 0 && !levelIsZeroFO p.resSort &&
                     !ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                   etaCtor := some cvCa.name
                   etaParams := p.ind.params
                   etaFields := nF
                   unitlike := p.ind.indices.beq 0 && nF.beq 0
                   unitParams := p.ind.params
                   ruleK := nF.beq 0 && levelIsZeroFO p.resSort
                   sortZ := p.resSort.zeronessOf })
          have hPushSub : ∀ x ∈ revAcc, x ∈ (pushAssumedCtorsLocal (tCur.overlay indCi) (indCi :: revAcc) ctorList).2 :=
            fun x hx => pushAssumedCtorsLocal_mono ctorList _ _ x (List.mem_cons_of_mem _ hx)
          have hPushProj : ∀ x ∈ (pushAssumedCtorsLocal (tCur.overlay indCi) (indCi :: revAcc) ctorList).2,
              ∀ tbl, x = .projInfo tbl → x ∈ revAcc := by
            intro x hx tbl hEq
            rcases pushAssumedCtorsLocal_mem_or_ctor ctorList _ _ x hx with h1 | ⟨_, _, _, h2⟩
            · rcases List.mem_cons.mp h1 with rfl | hOld
              · exact nomatch hEq
              · exact hOld
            · rw [h2] at hEq; exact nomatch hEq
          have hNext : ∀ t3 r3,
              (∀ x ∈ revAcc, x ∈ r3) →
              (∀ x ∈ r3, ∀ tbl, x = .projInfo tbl →
                (∃ cT ∈ r3, cT.name = tbl.structName) ∧
                (∃ cC ∈ r3, cC.name = tbl.ctor) ∧
                tbl.off = 1) →
              buildAssumedMutsIndCis.buildInds rt hashWordsFn blockAddr natOps true
                rctx trieTmp t3 r3 rest = some (tOut, revOut) →
              (∀ x ∈ revAcc, x ∈ revOut) ∧
              (∀ x ∈ revOut, ∀ tbl, x = .projInfo tbl →
                (∃ cT ∈ revOut, cT.name = tbl.structName) ∧
                (∃ cC ∈ revOut, cC.name = tbl.ctor) ∧
                tbl.off = 1) := by
            intro t3 r3 hsub3 hph3 hrest
            obtain ⟨hsubOut, hphOut⟩ :=
              buildAssumedMutsIndCis_buildInds_projHeads rt hashWordsFn blockAddr natOps true
                rctx trieTmp rest t3 tOut r3 revOut hnamesR hph3 hrest
            exact ⟨fun x hx => hsubOut x (hsub3 x hx), hphOut⟩
          have hNoNew : ∀ (hrest : buildAssumedMutsIndCis.buildInds rt hashWordsFn blockAddr natOps
                true rctx trieTmp
                (pushAssumedCtorsLocal (tCur.overlay indCi) (indCi :: revAcc) ctorList).1
                (pushAssumedCtorsLocal (tCur.overlay indCi) (indCi :: revAcc) ctorList).2 rest =
                some (tOut, revOut)),
              (∀ x ∈ revAcc, x ∈ revOut) ∧
              (∀ x ∈ revOut, ∀ tbl, x = .projInfo tbl →
                (∃ cT ∈ revOut, cT.name = tbl.structName) ∧
                (∃ cC ∈ revOut, cC.name = tbl.ctor) ∧
                tbl.off = 1) := by
            intro hrest
            refine hNext _ _ hPushSub (fun x hx tbl hEq => ?_) hrest
            obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hacc x (hPushProj x hx tbl hEq) tbl hEq
            exact ⟨⟨cT, hPushSub cT hcT, hTn⟩, ⟨cC, hPushSub cC hcC, hCn⟩, hoff⟩
          cases ctorList with
          | nil => dsimp only at h; exact hNoNew h
          | cons c0 moreCs =>
            cases moreCs with
            | cons _ _ => dsimp only at h; exact hNoNew h
            | nil =>
              rcases c0 with ⟨cvCa, cnP, nF⟩
              dsimp only at h
              dsimp only [indCi] at hNoNew hPushSub hPushProj
              cases hidx0 : Nat.beq p.ind.indices 0 with
              | false => rw [hidx0] at hNoNew h; dsimp only at hNoNew h; exact hNoNew h
              | true =>
                rw [hidx0] at hNoNew hPushSub hPushProj h; dsimp only at hNoNew hPushSub hPushProj h
                cases hbod : structProjBodiesFO p.iKey p.ind.params nF cvCa.type with
                | none => rw [hbod] at h; dsimp only at h; exact hNoNew h
                | some bodies =>
                  rw [hbod] at h; dsimp only at h
                  have hEmit : ∀ (guards : List Level),
                      buildAssumedMutsIndCis.buildInds rt hashWordsFn blockAddr natOps true rctx trieTmp
                        ((pushAssumedCtorsLocal (tCur.overlay (ConstantInfo.indInfo p.cvT
                          { eta := true && !levelIsZeroFO p.resSort && !ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                            etaCtor := some cvCa.name, etaParams := p.ind.params, etaFields := nF
                            unitlike := true && nF.beq 0, unitParams := p.ind.params
                            ruleK := nF.beq 0 && levelIsZeroFO p.resSort, sortZ := p.resSort.zeronessOf }))
                          (ConstantInfo.indInfo p.cvT
                          { eta := true && !levelIsZeroFO p.resSort && !ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                            etaCtor := some cvCa.name, etaParams := p.ind.params, etaFields := nF
                            unitlike := true && nF.beq 0, unitParams := p.ind.params
                            ruleK := nF.beq 0 && levelIsZeroFO p.resSort, sortZ := p.resSort.zeronessOf } :: revAcc)
                          [(cvCa, cnP, nF)]).1.overlay (.projInfo ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvCa.name, nF, p.resSort, bodies, guards, 1⟩))
                        (.projInfo ⟨p.iKey, p.cvT.levelParams, p.ind.params, cvCa.name, nF, p.resSort, bodies, guards, 1⟩ ::
                         (pushAssumedCtorsLocal (tCur.overlay (ConstantInfo.indInfo p.cvT
                          { eta := true && !levelIsZeroFO p.resSort && !ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                            etaCtor := some cvCa.name, etaParams := p.ind.params, etaFields := nF
                            unitlike := true && nF.beq 0, unitParams := p.ind.params
                            ruleK := nF.beq 0 && levelIsZeroFO p.resSort, sortZ := p.resSort.zeronessOf }))
                          (ConstantInfo.indInfo p.cvT
                          { eta := true && !levelIsZeroFO p.resSort && !ctorFieldMentionsConst p.iKey p.ind.params nF cvCa.type
                            etaCtor := some cvCa.name, etaParams := p.ind.params, etaFields := nF
                            unitlike := true && nF.beq 0, unitParams := p.ind.params
                            ruleK := nF.beq 0 && levelIsZeroFO p.resSort, sortZ := p.resSort.zeronessOf } :: revAcc)
                          [(cvCa, cnP, nF)]).2) rest = some (tOut, revOut) →
                      (∀ x ∈ revAcc, x ∈ revOut) ∧
                      (∀ x ∈ revOut, ∀ tbl, x = .projInfo tbl →
                        (∃ cT ∈ revOut, cT.name = tbl.structName) ∧
                        (∃ cC ∈ revOut, cC.name = tbl.ctor) ∧
                        tbl.off = 1) := by
                    intro guards h'
                    refine hNext _ _ (fun x hx => List.mem_cons_of_mem _ (hPushSub x hx)) (fun x hx tbl hEq => ?_) h'
                    rcases List.mem_cons.mp hx with rfl | hold
                    · obtain rfl := ConstantInfo.projInfo.inj hEq
                      exact ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hpName⟩,
                             ⟨.ctorInfo cvCa cnP nF, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, rfl⟩
                    · obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hacc x (hPushProj x hold tbl hEq) tbl hEq
                      exact ⟨⟨cT, List.mem_cons_of_mem _ (hPushSub cT hcT), hTn⟩,
                        ⟨cC, List.mem_cons_of_mem _ (hPushSub cC hcC), hCn⟩, hoff⟩
                  cases hEv0 : Nat.beq p.resSort.evalOne 0 with
                  | false => rw [hEv0] at h; dsimp only at h; exact hEmit _ h
                  | true =>
                    rw [hEv0] at h; dsimp only at h
                    cases hSorts : inferStructFieldSortsAssumed _ cvCa.type p.ind.params nF natOps with
                    | none => rw [hSorts] at h; exact nomatch h
                    | some sorts => rw [hSorts] at h; dsimp only at h; exact hEmit _ h


private theorem buildAssumedMutsIndCis_projHeads
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {blockAddr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    (hb : buildAssumedMutsIndCis rt hashWordsFn st blockAddr c ms trie natOps = some cis) :
    ∀ x ∈ cis, ∀ tbl, x = .projInfo tbl →
      (∃ cT ∈ cis, cT.name = tbl.structName) ∧
      (∃ cC ∈ cis, cC.name = tbl.ctor) ∧
      tbl.off = 1 := by
  unfold buildAssumedMutsIndCis at hb; dsimp only at hb
  have hndF : (!wMutConstsNoDefn ms) = false := by
    cases hnd : !wMutConstsNoDefn ms with
    | false => rfl
    | true => simp only [hnd, ↓reduceIte] at hb; exact nomatch hb
  simp only [hndF, Bool.false_eq_true, ↓reduceIte] at hb
  cases hfi : findFirstIndc 0 ms with
  | none => rw [hfi] at hb; exact nomatch hb
  | some fp =>
    obtain ⟨firstPos, firstInd⟩ := fp
    rw [hfi] at hb; dsimp only at hb
    cases hbk : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blockAddr firstPos (.indc firstInd))) with
    | some bk =>
      rw [hbk] at hb; dsimp only at hb
      cases hcan : isCanonicalBasisMutsBlock rt hashWordsFn bk blockAddr c ms with
      | false => rw [hcan] at hb; exact nomatch hb
      | true =>
        rw [hcan] at hb
        obtain rfl := Option.some.inj hb
        intro x hx tbl hEq; exact absurd hEq (basisKind_declsA_no_projInfo bk x hx tbl)
    | none =>
      rw [hbk] at hb; dsimp only at hb
      split at hb; · exact nomatch hb
      rename_i isModeledBlock _
      cases hprep : buildAssumedMutsIndCis.prepInds rt hashWordsFn blockAddr trie natOps
          (Nat.beq (mutsIndcCount ms) 1 && !isModeledBlock) _ 0 0 trie ms with
      | none => rw [hprep] at hb; exact nomatch hb
      | some pr =>
        obtain ⟨trieTmp, indPreps⟩ := pr
        rw [hprep] at hb; dsimp only at hb
        have hnames := buildAssumedMutsIndCis_prepInds_name rt hashWordsFn blockAddr trie natOps _ _
          ms 0 0 trie trieTmp indPreps hprep
        cases hbi : buildAssumedMutsIndCis.buildInds rt hashWordsFn blockAddr natOps _ _ trieTmp
            trie [] indPreps with
        | none => rw [hbi] at hb; exact nomatch hb
        | some pOut =>
          obtain ⟨tOut, revOut⟩ := pOut
          rw [hbi] at hb
          obtain rfl := Option.some.inj hb
          obtain ⟨_, hph⟩ := buildAssumedMutsIndCis_buildInds_projHeads rt hashWordsFn blockAddr
            natOps _ _ trieTmp indPreps trie tOut [] revOut hnames (fun _ hm => nomatch hm) hbi
          intro x hx tbl hEq
          rw [listReverseConstInfo_eq, List.mem_reverse] at hx
          obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hph x hx tbl hEq
          exact ⟨⟨cT, by rw [listReverseConstInfo_eq, List.mem_reverse]; exact hcT, hTn⟩,
                 ⟨cC, by rw [listReverseConstInfo_eq, List.mem_reverse]; exact hcC, hCn⟩, hoff⟩

/-- **Unconditional `stepAssumedAt_projHeads` (`Move 1`)**:
every `.projInfo tbl` emitted by `stepAssumedAt` (across ALL 9 constant kinds) has `tbl.structName`
and `tbl.ctor` installed in the same batch `cis` with `tbl.off = 1`, discharging
`AssumedBatchCoherentMove1.projHeads` with ZERO external hypotheses! -/
theorem stepAssumedAt_projHeads
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {emitted emitted' : AddrNatTrie} {addr : DigestWords}
    {trie : FinalTrie .anon} {natOps natAssumed : Bool}
    {cis : List (ConstantInfo .anon)} (envLeaf : Env .anon)
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie natOps natAssumed = some (emitted', cis)) :
    ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
      ((installIdempSpec envLeaf cis).find? tbl.structName).isSome = true ∧
      ((installIdempSpec envLeaf cis).find? tbl.ctor).isSome = true ∧
      (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields →
        ((installIdempSpec envLeaf cis).find? (projChainKey tbl.structName i)).isSome = true) := by
  have hCisSpec : ∀ x ∈ cis, ∀ tbl, x = .projInfo tbl →
      (∃ cT ∈ cis, cT.name = tbl.structName) ∧
      (∃ cC ∈ cis, cC.name = tbl.ctor) ∧
      tbl.off = 1 := by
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
            (match anyCiNeverInstalled p.2 with | true => none | false => some p) =
              some (emitted', cis) → p.2 = cis := by
          intro p hp
          cases hni : anyCiNeverInstalled p.2 with
          | true => rw [hni] at hp; exact nomatch hp
          | false => rw [hni] at hp; exact congrArg Prod.snd (Option.some.inj hp)
        cases hinfo : lc.c.info with
        | defn _ | axio _ | quot _ =>
          rw [hinfo] at hstep; dsimp only at hstep
          cases hb : buildAssumedSingletonCis rt hashWordsFn st addr lc trie natOps with
          | none => rw [hb] at hstep; exact nomatch hstep
          | some cis0 =>
            rw [hb] at hstep; dsimp only at hstep
            have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
            intro x hx tbl hP; exact absurd hP (buildAssumedSingletonCis_no_projInfo hb x hx tbl)
        | recr r =>
          rw [hinfo] at hstep; dsimp only at hstep
          cases hb : buildAssumedStandaloneRecCis rt hashWordsFn st addr lc.c r trie natOps with
          | none => rw [hb] at hstep; exact nomatch hstep
          | some cis0 =>
            rw [hb] at hstep; dsimp only at hstep
            have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
            intro x hx tbl hP; exact absurd hP (buildAssumedStandaloneRecCis_no_projInfo hb x hx tbl)
        | rPrj idx blk =>
          rw [hinfo] at hstep; dsimp only at hstep
          cases hb : buildAssumedInlineRecCis rt hashWordsFn st addr idx blk trie natOps with
          | none => rw [hb] at hstep; exact nomatch hstep
          | some cis0 =>
            rw [hb] at hstep; dsimp only at hstep
            have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
            intro x hx tbl hP; exact absurd hP (buildAssumedInlineRecCis_no_projInfo hb x hx tbl)
        | dPrj idx blk =>
          rw [hinfo] at hstep; dsimp only at hstep
          cases hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blk trie natOps with
          | none => rw [hb] at hstep; exact nomatch hstep
          | some cis0 =>
            rw [hb] at hstep; dsimp only at hstep
            have hEq := hres (emitted, cis0) hstep; dsimp only at hEq; subst hEq
            intro x hx tbl hP; exact absurd hP (buildAssumedOneMutsDefnCis_no_projInfo hb x hx tbl)
        | cPrj _ _ _ | iPrj _ _ =>
          rw [hinfo] at hstep; dsimp only at hstep
          have hEq := hres (emitted, []) hstep; dsimp only at hEq; subst hEq
          intro _ hm; exact nomatch hm
        | muts ms =>
          rw [hinfo] at hstep; dsimp only at hstep
          cases hem : addrSetContains emitted addr with
          | true =>
            rw [hem] at hstep; dsimp only at hstep
            have hEq := hres (emitted, []) hstep; dsimp only at hEq; subst hEq
            intro _ hm; exact nomatch hm
          | false =>
            rw [hem] at hstep; dsimp only at hstep
            cases hind : mutsHasIndc ms with
            | true =>
              rw [hind] at hstep; dsimp only at hstep
              cases hb : buildAssumedMutsIndCis rt hashWordsFn st addr lc.c ms trie natOps with
              | none => rw [hb] at hstep; exact nomatch hstep
              | some cis0 =>
                rw [hb] at hstep; dsimp only at hstep
                have hEq := hres (_, cis0) hstep; dsimp only at hEq; subst hEq
                exact buildAssumedMutsIndCis_projHeads hb
            | false =>
              rw [hind] at hstep; dsimp only at hstep
              cases hrec : mutsAllRecr ms with
              | true =>
                rw [hrec] at hstep; dsimp only at hstep
                cases hb : buildAssumedMutsRecsCis rt hashWordsFn st addr lc.c ms trie natOps with
                | none => rw [hb] at hstep; exact nomatch hstep
                | some cis0 =>
                  rw [hb] at hstep; dsimp only at hstep
                  have hEq := hres (_, cis0) hstep; dsimp only at hEq; subst hEq
                  intro x hx tbl hP; exact absurd hP (buildAssumedMutsRecsCis_no_projInfo hb x hx tbl)
              | false =>
                rw [hrec] at hstep; dsimp only at hstep
                cases hb : buildAssumedMutsDefnCis rt hashWordsFn st addr lc.c ms trie natOps natAssumed with
                | none => rw [hb] at hstep; exact nomatch hstep
                | some cis0 =>
                  rw [hb] at hstep; dsimp only at hstep
                  have hEq := hres (_, cis0) hstep; dsimp only at hEq; subst hEq
                  intro x hx tbl hP; exact absurd hP (buildAssumedMutsDefnCis_no_projInfo hb x hx tbl)
  intro c hc tbl hEq
  obtain ⟨⟨cT, hcT, hTn⟩, ⟨cC, hcC, hCn⟩, hoff⟩ := hCisSpec c hc tbl hEq
  exact ⟨hTn ▸ installIdempSpec_find?_isSome_of_mem cis envLeaf hcT,
         hCn ▸ installIdempSpec_find?_isSome_of_mem cis envLeaf hcC,
         Or.inl (by omega)⟩

/-! ### 7.3 All 6 Basis Families Coherence (`basisKind_declsA_coherent{Assumed,Added}`) -/

private theorem installIdempSpec_find?_none :
    ∀ (cis : List (ConstantInfo .anon)) (env : Env .anon) (k : Key .anon),
      env.find? k = none →
      (∀ c ∈ cis, c.name ≠ k) →
      (installIdempSpec env cis).find? k = none
  | [], _, _, hEnv, _ => hEnv
  | ci :: rest, env, k, hEnv, hNe => by
    unfold installIdempSpec
    cases env.find? ci.name with
    | some _ => exact installIdempSpec_find?_none rest env k hEnv (fun c hc => hNe c (List.mem_cons_of_mem _ hc))
    | none =>
      apply installIdempSpec_find?_none rest ⟨ci :: env.consts⟩ k _ (fun c hc => hNe c (List.mem_cons_of_mem _ hc))
      rw [Env.find?_cons]
      have hne : ci.name ≠ k := hNe ci List.mem_cons_self
      simp only [hne, ↓reduceIte, hEnv]

theorem basisKind_declsA_coherentAssumed {env X : Env .anon} (bk : BasisKind)
    (hx : EnvExtCoherent env X)
    (hStored : ∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = some c)
    (hNoPt : ∀ c ∈ (bk.declsA (md := .anon)), X.find? (projTableName c.name) = none) :
    CoherentAssumed env X bk.declsA where
  coherent := fun ci hci => ⟨ci, hStored ci hci, ConstCoherent.refl ci⟩
  tablesMatch := fun ci hci cv caps hEq => by
    have hNone := hNoPt ci hci
    rw [hEq] at hNone
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hNone
    have hEnvNone : env.find? (projTableName cv.name) = none := hx.find?_eq_none_of hNone
    have hInstNone : (installIdempSpec env bk.declsA).find? (projTableName cv.name) = none :=
      installIdempSpec_find?_none bk.declsA env (projTableName cv.name) hEnvNone
        (fun c hc => basisKind_declsA_no_projTableName bk c hc cv.name)
    rw [hInstNone, hNone]
  noBackTable := fun ci hci T _ _ _ => basisKind_declsA_no_projTableName bk ci hci T

theorem basisKind_declsA_coherentAdded {env X : Env .anon} (bk : BasisKind)
    (hx : EnvExtCoherent env X)
    (hStored : ∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = some c)
    (hNoPt : ∀ c ∈ (bk.declsA (md := .anon)), X.find? (projTableName c.name) = none) :
    CoherentAdded env X bk.declsA.reverse where
  coherent := fun ci hci =>
    ⟨ci, hStored ci (List.mem_reverse.mp hci), ConstCoherent.refl ci⟩
  tablesMatch := fun ci hci cv caps hEq => by
    have hci' := List.mem_reverse.mp hci
    have hNone := hNoPt ci hci'
    rw [hEq] at hNone
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hNone
    have hEnvNone : env.find? (projTableName cv.name) = none := hx.find?_eq_none_of hNone
    have hAppNone : (⟨bk.declsA.reverse ++ env.consts⟩ : Env .anon).find? (projTableName cv.name) = none := by
      simp only [Env.find?, List.find?_append]
      have hL : bk.declsA.reverse.find? (fun c => c.name == projTableName cv.name) = none := by
        rw [List.find?_eq_none]
        intro c hc heq
        exact basisKind_declsA_no_projTableName bk c (List.mem_reverse.mp hc) cv.name (beq_iff_eq.mp heq)
      rw [hL]; exact hEnvNone
    rw [hAppNone, hNone]
  noBackTable := fun ci hci T _ _ _ =>
    basisKind_declsA_no_projTableName bk ci (List.mem_reverse.mp hci) T

theorem basisKind_declsA_all_reserved (bk : BasisKind) :
    ∀ c ∈ (bk.declsA (md := .anon)), keyListContainsFO reservedBasisNames c.name = true := by
  cases bk <;> intro c hc <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### 7.4 Native Recursor Bit-for-Bit Coherence (F44 Gap 4 & P1-1) -/

theorem checkNativeRulesFast_eq_buildNativeRecRhss
    {trieR : FinalTrie .anon} {rlps : List LevelParam} {T : Key .anon}
    {lps : List LevelParam} {elim : LevelParam} {large : Bool} {nP nIdx : Nat}
    {tty : Expr .anon} {ctors : List (Key .anon × Nat × Expr .anon × List Nat)}
    {recC : Key .anon} {rlvls : List Level} :
    ∀ (k j : Nat) {rhss : List (Expr .anon)},
      checkNativeRulesFast trieR rlps T lps elim large nP nIdx tty ctors recC rlvls k j = .ok rhss →
      buildNativeRecRhss T lps elim large nP nIdx tty ctors recC rlvls k j = some rhss
  | 0, _, _, h => by
    unfold checkNativeRulesFast at h
    obtain rfl := SilentM.ok.inj h
    rfl
  | k + 1, j, rhss, h => by
    unfold checkNativeRulesFast at h
    unfold buildNativeRecRhss
    cases hr : structRecRhsRFast T lps elim large nP nIdx tty ctors recC rlvls j with
    | none => rw [hr] at h; exact nomatch h
    | some rhs =>
      rw [hr] at h; dsimp only at h
      have hbadF : (!(exprAllLevelParamsDefinedFO rlps rhs && constsResolveIdx trieR 0 rhs &&
          looseBVarsBoundedFO 0 rhs && !hasFvarFO rhs)) = false := by
        cases hb : (!(exprAllLevelParamsDefinedFO rlps rhs && constsResolveIdx trieR 0 rhs &&
            looseBVarsBoundedFO 0 rhs && !hasFvarFO rhs)) with
        | false => rfl
        | true => simp only [hb, ↓reduceIte] at h; exact nomatch h
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
      cases hrest : checkNativeRulesFast trieR rlps T lps elim large nP nIdx tty ctors recC rlvls k (j + 1) with
      | error _ => rw [hrest] at h; exact nomatch h
      | ok rest =>
        rw [hrest] at h
        obtain rfl := SilentM.ok.inj h
        rw [checkNativeRulesFast_eq_buildNativeRecRhss k (j + 1) hrest]

theorem recRuleKOfIdx_eq_of_envExtCoherent
    {trie₁ trie₂ : FinalTrie .anon} {env₁ env₂ X : Env .anon} {ctor : Key .anon}
    (hag₁ : EnvAgree trie₁ 0 env₁) (hag₂ : EnvAgree trie₂ 0 env₂)
    (hx₁ : EnvExtCoherent env₁ X) (hx₂ : EnvExtCoherent env₂ X)
    (hC1 : (env₁.find? ctor).isSome = true) (hC2 : (env₂.find? ctor).isSome = true)
    (hInd : ∀ cvj cnP cnF T us,
      env₁.find? ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T us →
      (env₁.find? T).isSome = true ∧ (env₂.find? T).isSome = true) :
    recRuleKOfIdx trie₁ ctor = recRuleKOfIdx trie₂ ctor := by
  unfold recRuleKOfIdx
  rw [hag₁ ctor, hag₂ ctor]
  cases hf1 : env₁.find? ctor with
  | none => rw [hf1] at hC1; exact nomatch hC1
  | some ci1 =>
    cases hf2 : env₂.find? ctor with
    | none => rw [hf2] at hC2; exact nomatch hC2
    | some ci2 =>
      obtain ⟨cX, hcX1, hcoh1⟩ := hx₁.find hf1
      obtain ⟨cX', hcX2, hcoh2⟩ := hx₂.find hf2
      rw [hcX1] at hcX2; obtain rfl := Option.some.inj hcX2
      have hSameTag : ci1.canonCoherent = ci2.canonCoherent := hcoh1.trans hcoh2.symm
      cases ci1 with
      | ctorInfo cvj cnP cnF =>
        have hEq2 : ci2 = .ctorInfo cvj cnP cnF :=
          ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameTag.symm rfl
        subst hEq2
        dsimp only
        cases hfn : (cvj.type.piResult).getAppFn with
        | const T us =>
          dsimp only
          rw [hag₁ T, hag₂ T]
          obtain ⟨hT1, hT2⟩ := hInd cvj cnP cnF T us hf1 hfn
          cases hfT1 : env₁.find? T with
          | none => rw [hfT1] at hT1; exact nomatch hT1
          | some ciT1 =>
            cases hfT2 : env₂.find? T with
            | none => rw [hfT2] at hT2; exact nomatch hT2
            | some ciT2 =>
              obtain ⟨cTX, hcTX1, hcohT1⟩ := hx₁.find hfT1
              obtain ⟨cTX', hcTX2, hcohT2⟩ := hx₂.find hfT2
              rw [hcTX1] at hcTX2; obtain rfl := Option.some.inj hcTX2
              have hSameT := hcohT1.trans hcohT2.symm
              cases ciT1 with
              | indInfo cvT caps =>
                have hEqT2 : ciT2 = .indInfo cvT caps :=
                  ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameT.symm rfl
                subst hEqT2; rfl
              | axiomInfo _ | defnInfo _ _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
                have hEqT2 := ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameT.symm rfl
                dsimp only [ConstantInfo.canonCoherent] at hEqT2
                rw [hEqT2]
              | thmInfo _ _ =>
                obtain ⟨_, _, rfl, _⟩ := ConstantInfo.canonCoherent_eq_thmInfo_iff.mp hSameT.symm
                rfl
              | projInfo _ =>
                obtain ⟨_, rfl, _⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hSameT.symm
                rfl
        | _ => rfl
      | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ =>
        have hEq2 := ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameTag.symm rfl
        dsimp only [ConstantInfo.canonCoherent] at hEq2
        rw [hEq2]
      | thmInfo _ _ =>
        obtain ⟨_, _, rfl, _⟩ := ConstantInfo.canonCoherent_eq_thmInfo_iff.mp hSameTag.symm
        rfl
      | projInfo _ =>
        obtain ⟨_, rfl, _⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hSameTag.symm
        rfl

theorem recRuleEtaOfIdx_eq_of_envExtCoherent
    {trie₁ trie₂ : FinalTrie .anon} {env₁ env₂ X : Env .anon} {recName ctor : Key .anon}
    (hag₁ : EnvAgree trie₁ 0 env₁) (hag₂ : EnvAgree trie₂ 0 env₂)
    (hx₁ : EnvExtCoherent env₁ X) (hx₂ : EnvExtCoherent env₂ X)
    (hC1 : (env₁.find? ctor).isSome = true) (hC2 : (env₂.find? ctor).isSome = true)
    (hInd : ∀ cvj cnP cnF T us,
      env₁.find? ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T us →
      (env₁.find? T).isSome = true ∧ (env₂.find? T).isSome = true) :
    recRuleEtaOfIdx trie₁ recName ctor = recRuleEtaOfIdx trie₂ recName ctor := by
  unfold recRuleEtaOfIdx
  rw [hag₁ ctor, hag₂ ctor]
  cases hf1 : env₁.find? ctor with
  | none => rw [hf1] at hC1; exact nomatch hC1
  | some ci1 =>
    cases hf2 : env₂.find? ctor with
    | none => rw [hf2] at hC2; exact nomatch hC2
    | some ci2 =>
      obtain ⟨cX, hcX1, hcoh1⟩ := hx₁.find hf1
      obtain ⟨cX', hcX2, hcoh2⟩ := hx₂.find hf2
      rw [hcX1] at hcX2; obtain rfl := Option.some.inj hcX2
      have hSameTag : ci1.canonCoherent = ci2.canonCoherent := hcoh1.trans hcoh2.symm
      cases ci1 with
      | ctorInfo cvj cnP cnF =>
        have hEq2 : ci2 = .ctorInfo cvj cnP cnF :=
          ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameTag.symm rfl
        subst hEq2
        dsimp only
        cases hfn : (cvj.type.piResult).getAppFn with
        | const T us =>
          dsimp only
          rw [hag₁ T, hag₂ T]
          obtain ⟨hT1, hT2⟩ := hInd cvj cnP cnF T us hf1 hfn
          cases hfT1 : env₁.find? T with
          | none => rw [hfT1] at hT1; exact nomatch hT1
          | some ciT1 =>
            cases hfT2 : env₂.find? T with
            | none => rw [hfT2] at hT2; exact nomatch hT2
            | some ciT2 =>
              obtain ⟨cTX, hcTX1, hcohT1⟩ := hx₁.find hfT1
              obtain ⟨cTX', hcTX2, hcohT2⟩ := hx₂.find hfT2
              rw [hcTX1] at hcTX2; obtain rfl := Option.some.inj hcTX2
              have hSameT := hcohT1.trans hcohT2.symm
              cases ciT1 with
              | indInfo cvT caps =>
                have hEqT2 : ciT2 = .indInfo cvT caps :=
                  ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameT.symm rfl
                subst hEqT2; rfl
              | axiomInfo _ | defnInfo _ _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
                have hEqT2 := ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameT.symm rfl
                dsimp only [ConstantInfo.canonCoherent] at hEqT2
                rw [hEqT2]
              | thmInfo _ _ =>
                obtain ⟨_, _, rfl, _⟩ := ConstantInfo.canonCoherent_eq_thmInfo_iff.mp hSameT.symm
                rfl
              | projInfo _ =>
                obtain ⟨_, rfl, _⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hSameT.symm
                rfl
        | _ => rfl
      | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ =>
        have hEq2 := ConstantInfo.canonCoherent_eq_nonThmProj_mp hSameTag.symm rfl
        dsimp only [ConstantInfo.canonCoherent] at hEq2
        rw [hEq2]
      | thmInfo _ _ =>
        obtain ⟨_, _, rfl, _⟩ := ConstantInfo.canonCoherent_eq_thmInfo_iff.mp hSameTag.symm
        rfl
      | projInfo _ =>
        obtain ⟨_, rfl, _⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hSameTag.symm
        rfl

theorem recRuleBitsIdx_eq_of_envExtCoherent
    {trie₁ trie₂ : FinalTrie .anon} {env₁ env₂ X : Env .anon} {recName : Key .anon}
    {rl : RecRule .anon}
    (hag₁ : EnvAgree trie₁ 0 env₁) (hag₂ : EnvAgree trie₂ 0 env₂)
    (hx₁ : EnvExtCoherent env₁ X) (hx₂ : EnvExtCoherent env₂ X)
    (hC1 : (env₁.find? rl.ctor).isSome = true) (hC2 : (env₂.find? rl.ctor).isSome = true)
    (hInd : ∀ cvj cnP cnF T us,
      env₁.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T us →
      (env₁.find? T).isSome = true ∧ (env₂.find? T).isSome = true) :
    recRuleBitsIdx trie₁ recName rl = recRuleBitsIdx trie₂ recName rl := by
  unfold recRuleBitsIdx
  rw [recRuleKOfIdx_eq_of_envExtCoherent hag₁ hag₂ hx₁ hx₂ hC1 hC2 hInd,
      recRuleEtaOfIdx_eq_of_envExtCoherent hag₁ hag₂ hx₁ hx₂ hC1 hC2 hInd]

theorem sumRulesIdx_eq_of_envExtCoherent
    {trie₁ trie₂ : FinalTrie .anon} {env₁ env₂ X : Env .anon} {recName : Key .anon}
    {nP mI rP : Nat} {recTy : Expr .anon}
    (hag₁ : EnvAgree trie₁ 0 env₁) (hag₂ : EnvAgree trie₂ 0 env₂)
    (hx₁ : EnvExtCoherent env₁ X) (hx₂ : EnvExtCoherent env₂ X) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (rhss : List (Expr .anon)),
      (∀ c ∈ cs, (env₁.find? c.1.name).isSome = true ∧ (env₂.find? c.1.name).isSome = true ∧
        ∀ cvj cnP cnF T us,
          env₁.find? c.1.name = some (.ctorInfo cvj cnP cnF) →
          (cvj.type.piResult).getAppFn = .const T us →
          (env₁.find? T).isSome = true ∧ (env₂.find? T).isSome = true) →
      sumRulesIdx trie₁ recName nP mI rP recTy cs rhss =
        sumRulesIdx trie₂ recName nP mI rP recTy cs rhss
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, rhs :: rhss, hAll => by
    unfold sumRulesIdx
    obtain ⟨hC1, hC2, hInd⟩ := hAll c List.mem_cons_self
    dsimp only
    have hBit := recRuleBitsIdx_eq_of_envExtCoherent hag₁ hag₂ hx₁ hx₂ hC1 hC2 hInd
      (recName := recName)
      (rl := { ctor := c.1.name, nfields := c.2, ctorParams := nP,
               fire := if recRulePlainFO recTy mI rP nP c.1.levelParams then .plain else .inert,
               rhs := rhs, paramsBlind := true })
    rw [hBit, sumRulesIdx_eq_of_envExtCoherent hag₁ hag₂ hx₁ hx₂ cs rhss
      (fun c' hc' => hAll c' (List.mem_cons_of_mem c hc'))]

theorem lookupAssumedCtorsA_eq_of_envExtCoherent
    {trie : FinalTrie .anon} {env X : Env .anon} {nP : Nat}
    (hag : EnvAgree trie 0 env) (hx : EnvExtCoherent env X) :
    ∀ (cKeys : List (Key .anon)) {ctorsA : List (ConstantVal .anon × Nat)},
      lookupAssumedCtorsA trie nP cKeys = some ctorsA →
      (∀ k ∈ cKeys, (env.find? k).isSome = true) ∧
      ctorsA.map (fun p => p.1.name) = cKeys ∧
      ∀ p ∈ ctorsA, env.find? p.1.name = some (.ctorInfo p.1 nP p.2) ∧
                    X.find? p.1.name = some (.ctorInfo p.1 nP p.2)
  | [], ctorsA, h => by
    unfold lookupAssumedCtorsA at h
    obtain rfl := Option.some.inj h
    exact ⟨(fun _ hm => nomatch hm), rfl, (fun _ hm => nomatch hm)⟩
  | k :: rest, ctorsA, h => by
    unfold lookupAssumedCtorsA at h
    rw [hag k] at h
    cases hf : env.find? k with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      rw [hf] at h
      cases ci with
      | ctorInfo cvC cnP cnF =>
        dsimp only at h
        cases hnp : Nat.beq cnP nP with
        | false => rw [hnp] at h; exact nomatch h
        | true =>
          rw [hnp] at h; dsimp only at h
          have hEqNp : cnP = nP := Nat.eq_of_beq_eq_true hnp
          subst hEqNp
          cases hr : lookupAssumedCtorsA trie cnP rest with
          | none => rw [hr] at h; exact nomatch h
          | some restCs =>
            rw [hr] at h
            obtain rfl := Option.some.inj h
            obtain ⟨hSomeR, hMapR, hAllR⟩ := lookupAssumedCtorsA_eq_of_envExtCoherent hag hx rest hr
            have hNameK : cvC.name = k := by
              have h1 := List.find?_some hf
              exact eq_of_beq (by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using h1)
            have hX : X.find? k = some (.ctorInfo cvC cnP cnF) :=
              hx.find_nonThmProj hf rfl
            refine ⟨?_, ?_, ?_⟩
            · intro k' hk'
              rcases List.mem_cons.mp hk' with rfl | hm
              · rw [hf]; rfl
              · exact hSomeR k' hm
            · simp only [List.map_cons, hNameK, hMapR]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hm
              · rw [hNameK]; exact ⟨hf, hX⟩
              · exact hAllR p hm
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

/-- **Native Recursor Bit-for-Bit Coherence (`buildAssumedNativeRecCi_coherent_of_nativeOwner`)**:
connects `buildAssumedNativeRecCi` (used by standalone `.recr`, inline `.rPrj`, AND singleton
`.muts [.recr r]` after P1-1!) directly to an owning `checkNativeFast` result stored in `X`,
proving `CoherentAssumed envLeaf X cis` with ZERO extra axioms or hypotheses! -/
theorem buildAssumedNativeRecCi_coherent_of_nativeOwner
    {trie : FinalTrie .anon} {envLeaf X : Env .anon}
    {tKey rKey : Key .anon} {indLvls nP nIdx : Nat}
    {ctorKeys : List (Key .anon)} {r : WRec} {cis : List (ConstantInfo .anon)}
    (hag : EnvAgree trie 0 envLeaf)
    (hx : EnvExtCoherent envLeaf X)
    (hNotPt : ∀ T, rKey ≠ projTableName T)
    (hb : buildAssumedNativeRecCi trie tKey rKey indLvls nP nIdx ctorKeys r = some cis)
    {cvTa : ConstantVal .anon} {caps : IndCaps .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {kinds : List (List RecFieldKind)}
    {recTy : Expr .anon} {rhss : List (Expr .anon)}
    (hIndX : X.find? tKey = some (.indInfo cvTa caps))
    (hCtorsX : ∀ p ∈ ctorsA, X.find? p.1.name = some (.ctorInfo p.1 nP p.2))
    (hCtorKeys : ctorsA.map (fun p => p.1.name) = ctorKeys)
    (hCtorParent : ∀ p ∈ ctorsA, ∀ T us,
      (p.1.type.piResult).getAppFn = .const T us → (envLeaf.find? T).isSome = true)
    (hKinds : classifyFixKindsFast tKey cvTa.levelParams nP nIdx ctorsA = .ok kinds)
    (hRecTy :
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      let elim : LevelParam := match large with | true => indLvls | false => 0
      structRecTyRFast tKey cvTa.levelParams elim large nP nIdx cvTa.type
        (nativeCtors4FO ctorsA kinds) = some recTy)
    (hRhss :
      let large := Nat.beq r.lvls (Nat.succ indLvls)
      let elim : LevelParam := match large with | true => indLvls | false => 0
      let rlps := recLevelParams indLvls r.lvls
      buildNativeRecRhss tKey cvTa.levelParams elim large nP nIdx cvTa.type
        (nativeCtors4FO ctorsA kinds) rKey (levelParamsToLevels rlps)
        (nativeCtors4FO ctorsA kinds).length 0 = some rhss)
    (hRecX :
      let rlps := recLevelParams indLvls r.lvls
      let rulePrefix := Nat.add (Nat.add nP 1) ctorsA.length
      let majorIdx := Nat.add rulePrefix nIdx
      X.find? rKey = some (.recInfo ⟨rKey, rlps, recTy⟩ majorIdx rulePrefix
        (sumRulesIdx (mkTrieOfEnv X) rKey nP majorIdx rulePrefix recTy ctorsA rhss))) :
    CoherentAssumed envLeaf X cis := by
  unfold buildAssumedNativeRecCi at hb; dsimp only at hb
  split at hb; · exact nomatch hb
  rw [hag tKey] at hb
  cases hfT : envLeaf.find? tKey with
  | none => rw [hfT] at hb; exact nomatch hb
  | some ciT =>
    rw [hfT] at hb
    have hciT : ciT = .indInfo cvTa caps := by
      have := hx.find?_isSome_eq_nonThmProj hIndX rfl (by rw [hfT]; rfl)
      exact Option.some.inj (hfT.symm.trans this)
    subst hciT
    dsimp only at hb
    cases hsp : stripPisFO (Nat.add nP nIdx) cvTa.type with
    | none => rw [hsp] at hb; exact nomatch hb
    | some sp =>
      rw [hsp] at hb; dsimp only at hb
      cases hsp2 : sp.2 with
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hsp2] at hb; exact nomatch hb
      | sort resSort =>
        rw [hsp2] at hb; dsimp only at hb
        cases hlkC : lookupAssumedCtorsA trie nP ctorKeys with
        | none => rw [hlkC] at hb; exact nomatch hb
        | some ctorsA' =>
          rw [hlkC] at hb; dsimp only at hb
          obtain ⟨_, hMap', hAll'⟩ := lookupAssumedCtorsA_eq_of_envExtCoherent hag hx ctorKeys hlkC
          have hCtorsEq : ctorsA' = ctorsA := by
            have hEqList : ∀ (l1 l2 : List (ConstantVal .anon × Nat)),
                l1.map (fun p => p.1.name) = l2.map (fun p => p.1.name) →
                (∀ p ∈ l1, X.find? p.1.name = some (.ctorInfo p.1 nP p.2)) →
                (∀ p ∈ l2, X.find? p.1.name = some (.ctorInfo p.1 nP p.2)) →
                l1 = l2 := by
              intro l1
              induction l1 with
              | nil => intro l2 hm _ _; cases l2 <;> [rfl; exact nomatch hm]
              | cons a as ih =>
                intro l2 hm h1 h2
                cases l2 with
                | nil => exact nomatch hm
                | cons b bs =>
                  simp only [List.map_cons, List.cons.injEq] at hm
                  have ha := h1 a List.mem_cons_self
                  have hb' := h2 b List.mem_cons_self
                  rw [hm.1] at ha
                  rw [hb'] at ha
                  obtain ⟨hcv, _, hnf⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj ha)
                  have hab : a = b := Prod.ext hcv.symm hnf.symm
                  subst hab
                  exact congrArg (a :: ·) (ih bs hm.2
                    (fun p hp => h1 p (List.mem_cons_of_mem a hp))
                    (fun p hp => h2 p (List.mem_cons_of_mem a hp)))
            exact hEqList ctorsA' ctorsA (hMap'.trans hCtorKeys.symm)
              (fun p hp => (hAll' p hp).2) hCtorsX
          subst hCtorsEq
          have hLGF : (Nat.beq r.lvls (Nat.succ indLvls) && !resSort.isNeverZero && Nat.ble 2 ctorsA'.length) = false := by
            cases hLG : (Nat.beq r.lvls (Nat.succ indLvls) && !resSort.isNeverZero && Nat.ble 2 ctorsA'.length) with
            | false => rfl
            | true => rw [hLG] at hb; exact nomatch hb
          rw [hLGF] at hb; dsimp only at hb
          rw [hKinds] at hb; dsimp only at hb
          have hCisEq : cis = [ConstantInfo.recInfo ⟨rKey, recLevelParams indLvls r.lvls, recTy⟩
              (Nat.add (Nat.add (Nat.add nP 1) ctorsA'.length) nIdx)
              (Nat.add (Nat.add nP 1) ctorsA'.length)
              (sumRulesIdx trie rKey nP (Nat.add (Nat.add (Nat.add nP 1) ctorsA'.length) nIdx)
                (Nat.add (Nat.add nP 1) ctorsA'.length) recTy ctorsA' rhss)] := by
            cases hLb : Nat.beq r.lvls (Nat.succ indLvls) with
            | true =>
              rw [hLb] at hRecTy hRhss hb; dsimp only at hRecTy hRhss hb
              rw [hRecTy] at hb; dsimp only at hb
              split at hb; · exact nomatch hb
              rw [hRhss] at hb; dsimp only at hb
              exact (Option.some.inj hb).symm
            | false =>
              rw [hLb] at hRecTy hRhss hb; dsimp only at hRecTy hRhss hb
              rw [hRecTy] at hb; dsimp only at hb
              split at hb; · exact nomatch hb
              rw [hRhss] at hb; dsimp only at hb
              exact (Option.some.inj hb).symm
          subst hCisEq
          have hagX : EnvAgree (mkTrieOfEnv X) 0 X := mkTrieOfEnv_agree X
          have hRulesEq : sumRulesIdx trie rKey nP (Nat.add (Nat.add (Nat.add nP 1) ctorsA'.length) nIdx)
                (Nat.add (Nat.add nP 1) ctorsA'.length) recTy ctorsA' rhss =
              sumRulesIdx (mkTrieOfEnv X) rKey nP (Nat.add (Nat.add (Nat.add nP 1) ctorsA'.length) nIdx)
                (Nat.add (Nat.add nP 1) ctorsA'.length) recTy ctorsA' rhss := by
            refine sumRulesIdx_eq_of_envExtCoherent hag hagX hx (EnvExtCoherent.refl X) ctorsA' rhss ?_
            intro c hc
            obtain ⟨hE, hX⟩ := hAll' c hc
            refine ⟨by rw [hE]; rfl, by rw [hX]; rfl, ?_⟩
            intro cvj cnP cnF T us hfc hfn
            rw [hE] at hfc
            obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfc)
            have hTE := hCtorParent c hc T us hfn
            cases hft : envLeaf.find? T with
            | none => rw [hft] at hTE; exact nomatch hTE
            | some cT =>
              obtain ⟨cTX, hcTX, _⟩ := hx.find hft
              exact ⟨rfl, by rw [hcTX]; rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · intro ci hci
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci
            rw [hRulesEq]
            exact ⟨_, hRecX, ConstCoherent.refl _⟩
          · intro ci hci _ _ hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact nomatch hEq
          · intro ci hci T _ _ _
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact hNotPt T
/-! ### 7.5 Non-`Prop` 1-Ctor Structure Coherence (F44 Gap 1) & Mutual-Defn `.defn` Coherence -/

/-- **Non-`Prop` 1-Inductive 1-Ctor 0-Index Structure Coherence (F44 Gap 1)**:
wires `k2c_projInfo_nonProp_guards_coherent` directly into `CoherentAssumed`, proving that
`[.indInfo cvT caps, .ctorInfo cvCa nP nF, .projInfo tblAssumed]` (with dummy `guards = replicate nF .zero`)
is `CoherentAssumed` against `X` containing `[.indInfo cvT caps, .ctorInfo cvCa nP nF, .projInfo tblOwned]`
with ANY `guardsOwned`! -/
theorem assumed_nonProp_struct_batch_coherent {envLeaf X : Env .anon}
    {cvT : ConstantVal .anon} {caps : IndCaps .anon}
    {cvCa : ConstantVal .anon} {nP nF : Nat} {resSort : Level}
    {bodies : Array (Expr .anon)} {guardsOwned : List Level}
    (hx : EnvExtCoherent envLeaf X)
    (hNonProp : resSort.evalOne ≠ 0)
    (hNotPtT : ∀ T, cvT.name ≠ projTableName T)
    (hNotPtC : ∀ T, cvCa.name ≠ projTableName T)
    (hIndX : X.find? cvT.name = some (.indInfo cvT caps))
    (hCtorX : X.find? cvCa.name = some (.ctorInfo cvCa nP nF))
    (hProjX : X.find? (projTableName cvT.name) =
      some (.projInfo ⟨cvT.name, cvT.levelParams, nP, cvCa.name, nF, resSort, bodies, guardsOwned, 1⟩))
    (hNoBack : envLeaf.find? cvT.name = none) :
    let tblA : ProjTable .anon :=
      ⟨cvT.name, cvT.levelParams, nP, cvCa.name, nF, resSort, bodies, listReplicateLevel nF .zero, 1⟩
    CoherentAssumed envLeaf X [.indInfo cvT caps, .ctorInfo cvCa nP nF, .projInfo tblA] := by
  intro tblA
  let tblO : ProjTable .anon :=
    ⟨cvT.name, cvT.levelParams, nP, cvCa.name, nF, resSort, bodies, guardsOwned, 1⟩
  have hProjCoh : ConstCoherent (.projInfo tblA) (.projInfo tblO) :=
    k2c_projInfo_nonProp_guards_coherent tblO (listReplicateLevel nF .zero) guardsOwned hNonProp
  refine ⟨?_, ?_, ?_⟩
  · intro ci hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl
    · exact ⟨_, hIndX, ConstCoherent.refl _⟩
    · exact ⟨_, hCtorX, ConstCoherent.refl _⟩
    · exact ⟨_, hProjX, hProjCoh⟩
  · intro ci hci cv' caps' hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj hEq
      have hInst :
          ((installIdempSpec envLeaf [.indInfo cvT caps, .ctorInfo cvCa nP nF, .projInfo tblA]).find?
            (projTableName cvT.name)).map ConstantInfo.canonCoherent =
          some (ConstantInfo.projInfo tblO).canonCoherent := by
        have hFind : ∀ (e : Env .anon),
            (e.find? (projTableName cvT.name)).map ConstantInfo.canonCoherent =
              (envLeaf.find? (projTableName cvT.name)).map ConstantInfo.canonCoherent →
            ((installIdempSpec e [.projInfo tblA]).find? (projTableName cvT.name)).map ConstantInfo.canonCoherent =
              some (ConstantInfo.projInfo tblO).canonCoherent := by
          intro e he
          unfold installIdempSpec
          have hPn : (ConstantInfo.projInfo tblA).name = projTableName cvT.name := rfl
          rw [hPn]
          cases hf : e.find? (projTableName cvT.name) with
          | none =>
            unfold installIdempSpec
            rw [Env.find?_cons, hPn]
            simp only [↓reduceIte, Option.map_some]
            exact congrArg some hProjCoh
          | some c =>
            unfold installIdempSpec
            rw [hf] at he
            cases hf0 : envLeaf.find? (projTableName cvT.name) with
            | none => rw [hf0] at he; exact nomatch he
            | some c0 =>
              rw [hf0] at he
              obtain ⟨cX, hcX, hcoh0⟩ := hx.find hf0
              rw [hProjX] at hcX; obtain rfl := Option.some.inj hcX
              dsimp only; rw [hf]
              exact he.trans (congrArg some hcoh0)
        have h1 : ∀ (e : Env .anon),
            (e.find? (projTableName cvT.name)).map ConstantInfo.canonCoherent =
              (envLeaf.find? (projTableName cvT.name)).map ConstantInfo.canonCoherent →
            ((installIdempSpec e [.ctorInfo cvCa nP nF, .projInfo tblA]).find?
                (projTableName cvT.name)).map ConstantInfo.canonCoherent =
              some (ConstantInfo.projInfo tblO).canonCoherent := by
          intro e he
          unfold installIdempSpec
          have hCn : (ConstantInfo.ctorInfo cvCa nP nF).name = cvCa.name := rfl
          rw [hCn]
          cases e.find? cvCa.name with
          | some _ => exact hFind e he
          | none =>
            apply hFind ⟨.ctorInfo cvCa nP nF :: e.consts⟩
            rw [Env.find?_cons, hCn]
            have hne : cvCa.name ≠ projTableName cvT.name := hNotPtC cvT.name
            simp only [hne, ↓reduceIte, he]
        unfold installIdempSpec
        have hTn : (ConstantInfo.indInfo cvT caps).name = cvT.name := rfl
        rw [hTn]
        cases envLeaf.find? cvT.name with
        | some _ => exact h1 envLeaf rfl
        | none =>
          apply h1 ⟨.indInfo cvT caps :: envLeaf.consts⟩
          rw [Env.find?_cons, hTn]
          have hne : cvT.name ≠ projTableName cvT.name := hNotPtT cvT.name
          simp only [hne, ↓reduceIte]
      rw [hInst, hProjX]; rfl
    · exact nomatch hEq
    · exact nomatch hEq
  · intro ci hci T cv' caps' hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl
    · exact hNotPtT T
    · exact hNotPtC T
    · intro hEq
      have hTEq : cvT.name = T := projTableName_inj hEq
      subst hTEq
      rw [hNoBack] at hT; exact nomatch hT

/-- Companion coherence lemma for `.defn`-kind members of `buildAssumedOneMutsDefnCis`
(completing Section 5's `buildAssumedOneMutsDefnCis_{thm,opaq}_coherent`). -/
theorem buildAssumedOneMutsDefnCis_defn_coherent
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {addr : DigestWords} {lc : LoadedConst} {idx : Nat} {blk : DigestWords}
    {blkLC : LoadedConst} {ms : List WMutConst} {d : WDef}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    {env X : Env .anon}
    (hblk : constTrieLookup st.consts blk = some blkLC)
    (hmuts : blkLC.c.info = .muts ms)
    (hnth : nthMutConst? idx ms = some (.defn d))
    (hkind : d.kind = .defn)
    (hNotPt : ∀ T, keyOfAddrWith rt st.modelKeys addr ≠ projTableName T)
    (hb : buildAssumedOneMutsDefnCis rt hashWordsFn st addr lc idx blk trie natOps = some cis)
    (hOwn : ∀ tyA valA,
      cis = [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
              valA (hintOfTag lc.hintTag)] →
      X.find? (keyOfAddrWith rt st.modelKeys addr) =
        some (.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
              valA (hintOfTag lc.hintTag)))
    (hPUnit : ∀ tyA valA,
      cis = listAppendConstInfo BasisKind.punitK.declsA
              [.defnInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange d.lvls, tyA⟩
                valA (hintOfTag lc.hintTag)] →
      CoherentAssumed env X cis) :
    CoherentAssumed env X cis := by
  unfold buildAssumedOneMutsDefnCis at hb; dsimp only at hb
  split at hb; · exact nomatch hb
  split at hb
  · obtain rfl := Option.some.inj hb; exact stepAssumedAt_nil_coherent env X
  · rw [hblk] at hb; dsimp only at hb
    split at hb; · exact nomatch hb
    rw [hmuts] at hb; dsimp only at hb
    split at hb; · exact nomatch hb
    rw [hnth] at hb; dsimp only at hb
    split at hb; · exact nomatch hb
    split at hb; · exact nomatch hb
    rw [hkind] at hb; dsimp only at hb
    split at hb
    · split at hb; · exact nomatch hb
      split at hb
      · obtain rfl := Option.some.inj hb
        exact hPUnit _ _ rfl
      · obtain rfl := Option.some.inj hb
        refine ⟨?_, ?_, ?_⟩
        · intro ci hci
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci; exact ⟨_, hOwn _ _ rfl, ConstCoherent.refl _⟩
        · intro ci hci _ _ hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci; exact nomatch hEq
        · intro ci hci T _ _ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci; exact hNotPt T
    · split at hb; · exact nomatch hb
      obtain rfl := Option.some.inj hb
      refine ⟨?_, ?_, ?_⟩
      · intro ci hci
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact ⟨_, hOwn _ _ rfl, ConstCoherent.refl _⟩
      · intro ci hci _ _ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      · intro ci hci T _ _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact hNotPt T

/-! ### 7.6 Coherent `natOpGuard` Transfer (`natOpGuard_of_envExtCoherent_deps`) -/

private theorem constCoherent_levelParams_eq {c₁ c₂ : ConstantInfo .anon}
    (h : ConstCoherent c₁ c₂) :
    c₁.toConstantVal.levelParams = c₂.toConstantVal.levelParams := by
  cases c₁ with
  | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
    have hEq := ConstantInfo.canonCoherent_eq_nonThmProj_mp h.symm rfl
    dsimp only [ConstantInfo.canonCoherent] at hEq
    rw [hEq]
  | thmInfo cv₁ v₁ =>
    obtain ⟨_, v₂, rfl⟩ := ConstantInfo.canonCoherent_eq_thmInfo_iff.mp h.symm
    rfl
  | projInfo tbl₁ =>
    obtain ⟨tbl₂, rfl, htbl⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp h.symm
    exact (ProjTable.canonNonPropGuards_eq_fields htbl.symm).2.1

theorem natOpStored_of_envExtCoherent {env1 X : Env .anon} {k : Key .anon}
    (hx : EnvExtCoherent env1 X)
    (h1 : natOpStored env1 k = true) :
    natOpStored X k = true := by
  unfold natOpStored at h1 ⊢
  cases hf : env1.find? k with
  | none => rw [hf] at h1; exact nomatch h1
  | some ci =>
    rw [hf] at h1
    cases ci with
    | defnInfo cv val hint =>
      rw [hx.find_nonThmProj hf rfl]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact nomatch h1

theorem natOpGuard_of_envExtCoherent_deps {env1 X : Env .anon} {k : Key .anon}
    (hx : EnvExtCoherent env1 X)
    (hX : natOpGuard X k = true)
    (hNat : (env1.find? natName).isSome = true ∧
            (env1.find? natZeroName).isSome = true ∧
            (env1.find? natSuccName).isSome = true)
    (hDeps : ∀ n ∈ natOpDeps k, (env1.find? n).isSome = true)
    (hBool : (k = natBeqName ∨ k = natBleName ∨ k ∈ natDivModNames) →
             (env1.find? boolTrueName).isSome = true ∧
             (env1.find? boolFalseName).isSome = true) :
    natOpGuard env1 k = true := by
  unfold natOpGuard at hX ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hX ⊢
  obtain ⟨⟨hNatX, hDepsX⟩, hBoolX⟩ := hX
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold natLitSupported at hNatX ⊢
    simp only [Bool.and_eq_true] at hNatX ⊢
    obtain ⟨⟨hN, hZ⟩, hS⟩ := hNatX
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hf : X.find? natName with
      | none => rw [hf] at hN; exact nomatch hN
      | some ci =>
        rw [hf] at hN
        cases ci with
        | indInfo cv caps =>
          rw [hx.find?_isSome_eq_nonThmProj hf rfl hNat.1]; exact hN
        | _ => exact nomatch hN
    · cases hf : X.find? natZeroName with
      | none => rw [hf] at hZ; exact nomatch hZ
      | some ci =>
        rw [hf] at hZ
        cases ci with
        | ctorInfo cv nP nF =>
          rw [hx.find?_isSome_eq_nonThmProj hf rfl hNat.2.1]; exact hZ
        | _ => exact nomatch hZ
    · cases hf : X.find? natSuccName with
      | none => rw [hf] at hS; exact nomatch hS
      | some ci =>
        rw [hf] at hS
        cases ci with
        | ctorInfo cv nP nF =>
          rw [hx.find?_isSome_eq_nonThmProj hf rfl hNat.2.2]; exact hS
        | _ => exact nomatch hS
  · intro n hn
    have hXn := hDepsX n hn
    cases hf : X.find? n with
    | none => rw [hf] at hXn; exact nomatch hXn
    | some ci =>
      rw [hf] at hXn
      cases ci with
      | defnInfo cv val hint =>
        rw [hx.find?_isSome_eq_nonThmProj hf rfl (hDeps n hn)]; exact hXn
      | _ => exact nomatch hXn
  · cases hCond : (decide (k = natBeqName) || decide (k = natBleName) || natDivModNames.contains k) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hCond, ↓reduceIte] at hBoolX ⊢
      have hOr : k = natBeqName ∨ k = natBleName ∨ k ∈ natDivModNames := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at hCond
        rcases hCond with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      simp only [Bool.and_eq_true] at hBoolX ⊢
      obtain ⟨hT1, hF1⟩ := hBool hOr
      refine ⟨?_, ?_⟩
      · cases hf : env1.find? boolTrueName with
        | none => rw [hf] at hT1; exact nomatch hT1
        | some ci =>
          obtain ⟨cX, hcX, hcoh⟩ := hx.find hf
          rw [hcX] at hBoolX
          dsimp only at hBoolX ⊢
          rw [constCoherent_levelParams_eq hcoh]; exact hBoolX.1
      · cases hf : env1.find? boolFalseName with
        | none => rw [hf] at hF1; exact nomatch hF1
        | some ci =>
          obtain ⟨cX, hcX, hcoh⟩ := hx.find hf
          rw [hcX] at hBoolX
          dsimp only at hBoolX ⊢
          rw [constCoherent_levelParams_eq hcoh]; exact hBoolX.2

/-! ### 7.7 Axiom Audit Fences for Section 7 -/

/-- info: 'IxCCAiur.IxVM.ConditionalSound.planInterleavedLoop_planChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planInterleavedLoop_planChain

/-- info: 'IxCCAiur.IxVM.ConditionalSound.execInterleavedFinalLoop_planChain_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms execInterleavedFinalLoop_planChain_sync

/-- info: 'IxCCAiur.IxVM.ConditionalSound.stepAssumedAt_projHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepAssumedAt_projHeads

/-- info: 'IxCCAiur.IxVM.ConditionalSound.basisKind_declsA_coherentAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms basisKind_declsA_coherentAssumed

/-- info: 'IxCCAiur.IxVM.ConditionalSound.buildAssumedNativeRecCi_coherent_of_nativeOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildAssumedNativeRecCi_coherent_of_nativeOwner

/-- info: 'IxCCAiur.IxVM.ConditionalSound.assumed_nonProp_struct_batch_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assumed_nonProp_struct_batch_coherent

/-- info: 'IxCCAiur.IxVM.ConditionalSound.natOpGuard_of_envExtCoherent_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms natOpGuard_of_envExtCoherent_deps

end Move1BuilderBridges

/-! ## Section 8: Shared Step-Driver Gluing (`W1 S8-a`) & Advice-Free Fidelity Spec (`D8 §1.1–§1.2`) -/

section AdviceFreeFidelityPrep

open IxCCAiur.IxVM.Soundness

/-- Model-companion auxiliary key predicate (`D8 §1.1`): `true` exactly on `auxKey n .model`
and `auxKey (auxKey n .model) (.iota j)`. Projection-function keys (`auxKey T (.projFn i)`)
and projection-table keys (`auxKey T .projTable`) return `false`. -/
def isModelAux {md : Mode} : Key md → Bool
  | .aux _ .model => true
  | .aux (.aux _ .model) (.iota _) => true
  | _ => false

/-- Strict role-table keys (`keyOfAddr`) are never auxiliary keys. -/
theorem keyOfAddr_isAux_false (rt : WRoleTable) (a : DigestWords) :
    (keyOfAddr rt a).isAux = false := by
  unfold keyOfAddr
  cases lookupRoleByAddr rt a <;> rfl

/-- Strict role-table keys are never model-companion auxiliary keys. -/
theorem keyOfAddr_isModelAux_false (rt : WRoleTable) (a : DigestWords) :
    isModelAux (keyOfAddr rt a) = false := by
  unfold keyOfAddr
  cases lookupRoleByAddr rt a <;> rfl

/-- `D8 §1.1` per-constant kernel installation relation: `ci` is the kernel's installation
of plain-decoded constant `c₀` — same constructor, name, level parameters, and non-expression
fields, with each expression slot related by `Rules.Annot 0`. The reducibility hint on
`.defnInfo` is intentionally unconstrained (channel-3 advice erased). -/
def Installs : ConstantInfo .anon → ConstantInfo .anon → Prop
  | .defnInfo cv v _, .defnInfo cv' v' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .thmInfo cv v, .thmInfo cv' v' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .axiomInfo cv, .axiomInfo cv' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .indInfo cv _, .indInfo cv' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type
  | .ctorInfo cv nP nF, .ctorInfo cv' nP' nF' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      nP' = nP ∧ nF' = nF ∧ Rules.Annot 0 cv.type cv'.type
  | .recInfo cv a b rules, .recInfo cv' a' b' rules' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      a' = a ∧ b' = b ∧ Rules.Annot 0 cv.type cv'.type ∧
      List.Forall₂ (fun r r' => r'.ctor = r.ctor ∧ Rules.Annot 0 r.rhs r'.rhs) rules rules'
  | _, _ => False

/-- Channel-3 reducibility hints are completely irrelevant to `Installs`. -/
theorem Installs.hint_irrel (cv : ConstantVal .anon) (v : Expr .anon)
    (h₁ h₂ : ReducibilityHint) (ci : ConstantInfo .anon) :
    Installs (.defnInfo cv v h₁) ci ↔ Installs (.defnInfo cv v h₂) ci := by
  cases ci <;> exact Iff.rfl

/-- `Installs` preserves the constant's name. -/
theorem Installs.name_eq {c₀ ci : ConstantInfo .anon} (h : Installs c₀ ci) :
    ci.name = c₀.name := by
  cases c₀ <;> cases ci <;> first | exact False.elim h | exact h.1

/-- What a kernel-kind leaf ran (`D8 §1.1` `LeafRun` specification record). -/
structure LeafRunSpec where
  kind      : ClaimKind
  validator : Nat
  rt        : WRoleTable
  st        : LoadedEnv
  seeds     : List DigestWords
  steps     : List InterleavedStep
  fin       : FinalEnv .anon
  env       : Env .anon

/-- All assumed constants installed unchecked across a leaf's interleaved steps (`D8 §1.1`). -/
def LeafRunSpec.assumedConsts (r : LeafRunSpec) : List (ConstantInfo .anon) :=
  r.steps.flatMap fun
    | .assumed cis => cis
    | .owned _ _ => []

/-- **Advice-free public fidelity predicate (`D8 §1.1` `PublicFidelity`):**
every non-aux constant in the leaf's executed environment is either one of the 19 pinned
basis constants or the kernel's `Installs` installation of a constant decoded purely from
the authenticated `consts` / `blobs` tries of an address in `r.st.order` by `plainConstsOf`
(zero channel-7 `modelKeys`, zero `modelRecBlocks`, zero hints). -/
def PublicFidelitySpec (hashWordsFn : ByteList → DigestWords) (r : LeafRunSpec) : Prop :=
  ∀ k ci, r.env.find? k = some ci → k.isAux = false →
    VerifySemantics.PinnedBasis ci ∨
    ∃ a ∈ r.st.order, ∃ c₀ ∈ plainConstsOf r.rt hashWordsFn r.st.consts r.st.blobs a,
      c₀.name = k ∧ Installs c₀ ci

/-- Base environment contract relative to which a compositional leaf's typing meaning is stated
(`D8 §1.1` `LeafBase`, parameterized by `AssumedNatOpsCertified` pending `D8` E9). -/
structure LeafBaseSpec (V : Type w) [SetTheory V]
    (AssumedNatOpsCertified : Env .anon → List (ConstantInfo .anon) → Prop)
    (r : LeafRunSpec) (X₀ : Env .anon) : Prop where
  model   : EnvModelT V .verified X₀
  assumed : ∀ ci ∈ r.assumedConsts, X₀.find? ci.name = some ci
  agree   : ∀ k ci ci', X₀.find? k = some ci → r.env.find? k = some ci' →
              isModelAux k = false → ci = ci'
  prim    : r.fin.prim.any = true → PrimEnableValidND r.fin.prim X₀
  natCert : (r.validator = 4 ∨ r.validator = 11) →
              AssumedNatOpsCertified X₀ r.assumedConsts

/-- Self-contained leaves (`assumedConsts = []`, `prim.any = false`, validator `3` or `10`)
satisfy `LeafBaseSpec` unconditionally at `X₀ = Env.empty`. -/
theorem LeafBaseSpec.empty_selfContained (V : Type w) [SetTheory V]
    (AssumedNatOpsCertified : Env .anon → List (ConstantInfo .anon) → Prop)
    {r : LeafRunSpec}
    (hNoAsm : r.assumedConsts = [])
    (hPrim : r.fin.prim.any = false)
    (hVal : r.validator ≠ 4 ∧ r.validator ≠ 11) :
    LeafBaseSpec V AssumedNatOpsCertified r (Env.empty (md := .anon)) where
  model := EnvModelT.empty
  assumed := fun ci hci => by rw [hNoAsm] at hci; exact nomatch hci
  agree := fun _ _ _ hE _ _ => by simp [Env.find?, Env.empty] at hE
  prim := fun hp => by rw [hPrim] at hp; exact nomatch hp
  natCert := fun hv => by
    rcases hv with h4 | h11
    · exact absurd h4 hVal.1
    · exact absurd h11 hVal.2

/-- Exact `D8 §1.2` postcondition shape for Capstone 1 (`verify_leaf_fidelity`), ready to
retire `PartitionChannelConsistent` once `K3` inductive checking lands. -/
def VerifyLeafFidelityConclusion (V : Type w) [SetTheory V]
    (AssumedNatOpsCertified : Env .anon → List (ConstantInfo .anon) → Prop)
    (EvalMeaning : LeafRunSpec → Prop)
    (BindingMeaning : LeafRunSpec → Prop)
    (r : LeafRunSpec) : Prop :=
  PublicFidelitySpec blake3PureWords r ∧
  (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
  (∀ a ∈ r.seeds, (r.env.find? (keyOfAddr r.rt a)).isSome = true) ∧
  (∀ X₀, LeafBaseSpec V AssumedNatOpsCertified r X₀ →
    let X := installIdempSpec X₀ r.env.consts
    EnvExt X₀ X ∧ EnvModelT V .verified X ∧ EnvExtCoherent r.env X) ∧
  (r.kind = .eval → EvalMeaning r) ∧
  (r.kind = .binding → BindingMeaning r)

/-! ### 8.1 Unified `runStepsFrom` / `runSteps` Leaf-Schedule Soundness (`W1 S8-a`) -/

/-- Unified leaf-schedule soundness directly on `ClaimVerify.runStepsFrom`. -/
theorem runStepsFrom_leafSchedule_keptIn (V : Type w) [SetTheory V]
    {ctx0 : FinalEnv .anon} {ev : Evidences .anon}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    {X X' : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hinv : FinalTrieInv ctx0.trie)
    (hwfT : ctx0.trie.WF)
    (hag0 : EnvAgree ctx0.trie 0 Env.empty)
    (hbound : ∀ k c ci, ctx0.trie.find? k = some (c, ci) → c ≤ planned.length)
    (hcaps0 : FinalCapsMatch ctx0 Env.empty)
    (hprim0 : PrimEnableValidND ctx0.prim (Env.empty (md := .anon)))
    (hM : EnvModelT V .verified X)
    (hStepsGlue : InterleavedStepsGlue ev ctx0 0 Env.empty X steps X')
    (h : runStepsFrom ctx0 ev planned steps = some res) :
    EnvExt X X' ∧
    EnvModelT V .verified X' ∧
    EnvExtCoherent res.2 X' ∧
    FinalTrieInv res.1.trie ∧
    FinalEnvAgree res.2 res.1 ∧
    (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
    LeafScheduleFrom Env.empty X res.2 X' ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
  unfold runStepsFrom at h
  cases hexec : execInterleavedFinalLoop ev (ctx0, 0, Env.empty) steps with
  | none => rw [hexec] at h; exact nomatch h
  | some fin =>
    obtain ⟨ctx', limit', env'⟩ := fin
    rw [hexec] at h; dsimp only at h
    cases hlim : Nat.beq limit' planned.length with
    | false => rw [hlim] at h; exact nomatch h
    | true =>
      rw [hlim] at h
      cases h
      have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
      have hnlaEnd : NoLateAux ctx0.trie limit' :=
        NoLateAux.of_bound (fun k c ci hf => hlimEq ▸ hbound k c ci hf)
      have hExt0 : EnvExtCoherent Env.empty X := EnvExtCoherent.of_envExt (envExt_empty X)
      obtain ⟨ht', _, _, hag', _, _, hfa', hXX', hM', hx', hsched, hkept⟩ :=
        execInterleavedFinalLoop_leafSchedule hStepsGlue hinv hwfT hag0 hnlaEnd hcaps0
          StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty hprim0 hM hExt0 hexec
      refine ⟨hXX', hM', hx', ht'.symm ▸ hinv, hfa', ?_, hsched, hkept⟩
      intro k
      rw [ht']
      have hagreeFin : EnvAgree ctx0.trie planned.length env' := hlimEq ▸ hag'
      have hfind0 : ∀ k, finalFind? ctx0.trie k = env'.find? k := by
        intro k'
        unfold finalFind?
        rw [← hagreeFin k']
        unfold indexedFind?
        cases hfk : ctx0.trie.find? k' with
        | none => rfl
        | some p =>
          have hle := hbound k' p.1 p.2 hfk
          simp only [hle, ↓reduceIte]
      exact hfind0 k

/-- Unified leaf-schedule soundness directly on `ClaimVerify.runSteps`. -/
theorem runSteps_leafSchedule_keptIn (V : Type w) [SetTheory V]
    {prim : PrimEnable} {ev : Evidences .anon}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    {X X' : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hStepsGlue : InterleavedStepsGlue ev
      (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) 0 Env.empty X steps X')
    (h : runSteps prim ev planned steps = some res) :
    EnvExt X X' ∧
    EnvModelT V .verified X' ∧
    EnvExtCoherent res.2 X' ∧
    FinalTrieInv res.1.trie ∧
    FinalEnvAgree res.2 res.1 ∧
    (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
    LeafScheduleFrom Env.empty X res.2 X' ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) :=
  runStepsFrom_leafSchedule_keptIn V
    (mkFinalTrie_inv planned)
    (mkFinalTrie_wf planned)
    (mkFinalTrie_agree planned)
    (fun _ _ _ hf => mkFinalTrie_bound planned hf)
    (FinalCapsMatch.mkFinalEnvWithPrim (prim := prim) (mkFinalTrie_agree planned))
    (PrimEnableValidND.empty prim)
    hM hStepsGlue h

/-- `W1 S8-a` bridge: self-contained `runCertifiedKernelTrie_leafSchedule_keptIn` factors
directly through `runStepsFrom_leafSchedule_keptIn` on `[.owned ds pre]`. -/
theorem runCertifiedKernelTrie_leafSchedule_via_runStepsFrom (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {X : Env .anon} {res : FinalEnv .anon × Env .anon}
    (hM : EnvModelT V .verified X)
    (hCoh : SelfContainedLeafCoherent pre ev ds X)
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    ∃ planned X',
      planDeclsFinalFrom pre KeyTrie.empty Env.empty ds = some planned ∧
      runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds pre] = some res ∧
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtCoherent res.2 X' ∧
      FinalTrieInv res.1.trie ∧
      FinalEnvAgree res.2 res.1 ∧
      (∀ k, finalFind? res.1.trie k = res.2.find? k) ∧
      LeafScheduleFrom Env.empty X res.2 X' ∧
      (∀ d ∈ ds, DeclKeptIn res.2 d ∧ DeclKeptIn X' d) := by
  rw [runCertifiedKernelTrie_eq_runStepsFrom] at h
  cases hplan : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; exact nomatch h
  | some planned =>
    rw [hplan] at h
    obtain ⟨X', hdsGlue⟩ := hCoh planned hplan
    have hchk : checkDeclsTrieFinalLoop claimKernelFuel pre ev
        (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds = .ok (res.1, planned.length, res.2) := by
      unfold runStepsFrom execInterleavedFinalLoop at h
      dsimp only at h
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => rw [hl] at h; exact nomatch h
      | ok s1 =>
        obtain ⟨c1, l1, e1⟩ := s1
        rw [hl] at h; dsimp only [execInterleavedFinalLoop] at h
        cases hbeq : Nat.beq l1 planned.length with
        | false => rw [hbeq] at h; exact nomatch h
        | true =>
          rw [hbeq] at h
          have hlEq : l1 = planned.length := (natBeq_eq_true l1 planned.length).mp hbeq
          obtain rfl := Option.some.inj h
          subst hlEq; rfl
    have hStepsGlue : InterleavedStepsGlue ev (mkFinalEnv (mkFinalTrie planned) 0) 0
        Env.empty X [.owned ds pre] X' :=
      .owned hchk hdsGlue (.nil _ _ _ _)
    obtain ⟨hXX', hM', hx', hinv', hfa', hfind', hsched, hkept⟩ :=
      runStepsFrom_leafSchedule_keptIn V
        (mkFinalTrie_inv planned)
        (mkFinalTrie_wf planned)
        (mkFinalTrie_agree planned)
        (fun _ _ _ hf => mkFinalTrie_bound planned hf)
        (FinalCapsMatch.mkFinalEnv (mkFinalTrie_agree planned))
        (PrimEnableValidND.none Env.empty)
        hM hStepsGlue h
    exact ⟨planned, X', rfl, h, hXX', hM', hx', hinv', hfa', hfind', hsched,
      fun d hd => hkept ds pre List.mem_cons_self d hd⟩

/-! ### 8.2 Advice-Free Decoder Invariants & Non-Inductive Fidelity Proofs -/

private theorem basisKind_declsA_isAux_false :
    ∀ (kind : BasisKind) (c : ConstantInfo .anon),
      c ∈ kind.declsA → c.name.isAux = false := by
  intro kind
  have hall : (kind.declsA (md := .anon)).all (fun c => !c.name.isAux) = true := by
    cases kind <;> decide
  intro c hc
  have h1 := List.all_eq_true.mp hall c hc
  cases hb : c.name.isAux with
  | false => rfl
  | true => rw [hb] at h1; exact nomatch h1

private theorem listAppendConstInfo_mem_af {xs ys : List (ConstantInfo .anon)}
    {c : ConstantInfo .anon} :
    c ∈ listAppendConstInfo xs ys ↔ c ∈ xs ∨ c ∈ ys := by
  induction xs with
  | nil => simp [listAppendConstInfo]
  | cons hd tl ih => simp only [listAppendConstInfo, List.mem_cons, ih, or_assoc]

private theorem convertWCtors_isAux_false (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (a : DigestWords) (idx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx) :
    ∀ (ctors : List WCtor) (pos : Nat) (out : List (ConstantInfo .anon)),
      convertWCtors rt hashWordsFn a idx shareTree ctx ctors pos = some out →
      ∀ c ∈ out, c.name.isAux = false
  | [], _, _, h, c, hc => by unfold convertWCtors at h; cases h; exact nomatch hc
  | ct :: rest, pos, out, h, c, hc => by
    unfold convertWCtors at h
    dsimp only at h
    split at h; · exact nomatch h
    cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ct.typ with
    | none => rw [hty] at h; exact nomatch h
    | some kty =>
      rw [hty] at h; dsimp only at h
      cases hrest : convertWCtors rt hashWordsFn a idx shareTree ctx rest (Nat.succ pos) with
      | none => rw [hrest] at h; exact nomatch h
      | some tail =>
        rw [hrest] at h; cases h
        rcases List.mem_cons.mp hc with rfl | ht
        · exact keyOfAddr_isAux_false rt _
        · exact convertWCtors_isAux_false rt hashWordsFn a idx shareTree ctx rest (Nat.succ pos) tail hrest c ht

private theorem convertWRec_name_eq (rKey : Key .anon) (indLvls : Nat) (cKeys : List (Key .anon))
    (r : WRec) (sharing : List WExpr) (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree)
    (univs : List WUniv) (blobs : BlobTrie) {ci : ConstantInfo .anon}
    (h : convertWRec rKey indLvls cKeys r sharing refsTree refKeysTree recurKeysTree univs blobs = some ci) :
    ci.name = rKey := by
  unfold convertWRec at h
  dsimp only at h
  cases hty : wExprToKernelExprTreeFuel _ _ wExprDepthFuel r.typ with
  | none => rw [hty] at h; exact nomatch h
  | some kty =>
    rw [hty] at h; dsimp only at h
    cases hrs : convertWRecRules _ _ cKeys r.rules with
    | none => rw [hrs] at h; exact nomatch h
    | some rules =>
      rw [hrs] at h; cases h; rfl

private theorem plainIndMembers_collectInds_isAux_false
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (a : DigestWords) (ctx : ConvCtx) (shareTree : IdxExprTree) :
    ∀ (idx : Nat) (ms : List WMutConst)
      (inds ctors : List (ConstantInfo .anon)) (ckeys : List (Key .anon)) (lvls : Nat),
      plainIndMembers.collectInds rt hashWordsFn a ctx shareTree idx ms =
        some (inds, ctors, ckeys, lvls) →
      (∀ c ∈ inds, c.name.isAux = false) ∧ (∀ c ∈ ctors, c.name.isAux = false)
  | _, [], _, _, _, _, h => by
    unfold plainIndMembers.collectInds at h; cases h
    exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | idx, .indc ind :: rest, inds, ctors, ckeys, lvls, h => by
    unfold plainIndMembers.collectInds at h; dsimp only at h
    cases hty : wExprToKernelExprTreeFuel shareTree ctx wExprDepthFuel ind.typ with
    | none => rw [hty] at h; exact nomatch h
    | some kty =>
      rw [hty] at h; dsimp only at h
      cases hcs : convertWCtors rt hashWordsFn a idx shareTree ctx ind.ctors with
      | none => rw [hcs] at h; exact nomatch h
      | some cInfos =>
        rw [hcs] at h; dsimp only at h
        cases hr : plainIndMembers.collectInds rt hashWordsFn a ctx shareTree (Nat.succ idx) rest with
        | none => rw [hr] at h; exact nomatch h
        | some p =>
          obtain ⟨rInds, rCtors, rKeys, rLvls⟩ := p
          rw [hr] at h; cases h
          obtain ⟨ihI, ihC⟩ :=
            plainIndMembers_collectInds_isAux_false rt hashWordsFn a ctx shareTree
              (Nat.succ idx) rest rInds rCtors rKeys rLvls hr
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · rcases List.mem_cons.mp hc with rfl | ht
            · exact keyOfAddr_isAux_false rt _
            · exact ihI c ht
          · rcases listAppendConstInfo_mem_af.mp hc with h1 | h2
            · exact convertWCtors_isAux_false rt hashWordsFn a idx shareTree ctx ind.ctors 0 cInfos hcs c h1
            · exact ihC c h2
  | idx, .recr _ :: rest, inds, ctors, ckeys, lvls, h => by
    unfold plainIndMembers.collectInds at h
    exact plainIndMembers_collectInds_isAux_false rt hashWordsFn a ctx shareTree
      (Nat.succ idx) rest inds ctors ckeys lvls h
  | _, .defn _ :: _, _, _, _, _, h => by
    unfold plainIndMembers.collectInds at h; exact nomatch h

private theorem plainIndMembers_collectInlineRecs_isAux_false
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blobs : BlobTrie)
    (a : DigestWords) (c : WConstant) (refsTree : IdxDigestTree)
    (refKeysTree recurKeysTree : IdxKeyTree) (ctorKeys : List (Key .anon)) (indLvls : Nat) :
    ∀ (idx : Nat) (ms : List WMutConst) (out : List (ConstantInfo .anon)),
      plainIndMembers.collectInlineRecs rt hashWordsFn blobs a c refsTree refKeysTree recurKeysTree
        ctorKeys indLvls idx ms = some out →
      ∀ ci ∈ out, ci.name.isAux = false
  | _, [], _, h, _, hci => by
    unfold plainIndMembers.collectInlineRecs at h; cases h; exact nomatch hci
  | idx, .recr r :: rest, out, h, ci, hci => by
    unfold plainIndMembers.collectInlineRecs at h; dsimp only at h
    cases hr : convertWRec (keyOfAddr rt (mutMemberProjAddr hashWordsFn a idx (.recr r)))
        indLvls ctorKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs with
    | none => rw [hr] at h; exact nomatch h
    | some rInfo =>
      rw [hr] at h
      cases htail : plainIndMembers.collectInlineRecs rt hashWordsFn blobs a c refsTree refKeysTree
          recurKeysTree ctorKeys indLvls (Nat.succ idx) rest with
      | none => rw [htail] at h; exact nomatch h
      | some restRs =>
        rw [htail] at h; cases h
        rcases List.mem_cons.mp hci with rfl | ht
        · rw [convertWRec_name_eq _ _ _ _ _ _ _ _ _ _ hr]; exact keyOfAddr_isAux_false rt _
        · exact plainIndMembers_collectInlineRecs_isAux_false rt hashWordsFn blobs a c refsTree
            refKeysTree recurKeysTree ctorKeys indLvls (Nat.succ idx) rest restRs htail ci ht
  | idx, .indc _ :: rest, out, h, ci, hci => by
    unfold plainIndMembers.collectInlineRecs at h
    exact plainIndMembers_collectInlineRecs_isAux_false rt hashWordsFn blobs a c refsTree
      refKeysTree recurKeysTree ctorKeys indLvls (Nat.succ idx) rest out h ci hci
  | _, .defn _ :: _, _, h, _, _ => by
    unfold plainIndMembers.collectInlineRecs at h; exact nomatch h

private theorem plainRecFamily_go_isAux_false
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (consts : ConstTrie) (blobs : BlobTrie)
    (a : DigestWords) (c : WConstant) (refsTree : IdxDigestTree)
    (refKeysTree recurKeysTree : IdxKeyTree) :
    ∀ (j : Nat) (ms : List WMutConst) (out : List (ConstantInfo .anon)),
      plainRecFamily.go rt hashWordsFn consts blobs a c refsTree refKeysTree recurKeysTree j ms =
        some out →
      ∀ ci ∈ out, ci.name.isAux = false
  | _, [], _, h, _, hci => by unfold plainRecFamily.go at h; cases h; exact nomatch hci
  | j, .recr r :: rest, out, h, ci, hci => by
    unfold plainRecFamily.go at h; dsimp only at h
    cases hl : plainIndLvlsOfRecMajor consts c r with
    | none => rw [hl] at h; exact nomatch h
    | some indLvls =>
      rw [hl] at h
      cases hc : plainCtorKeysOfRecMajor rt hashWordsFn consts c r with
      | none => rw [hc] at h; exact nomatch h
      | some cKeys =>
        rw [hc] at h; dsimp only at h
        cases hr : convertWRec (keyOfAddr rt (mutMemberProjAddr hashWordsFn a j (.recr r)))
            indLvls cKeys r c.sharing refsTree refKeysTree recurKeysTree c.univs blobs with
        | none => rw [hr] at h; exact nomatch h
        | some rInfo =>
          rw [hr] at h
          cases htail : plainRecFamily.go rt hashWordsFn consts blobs a c refsTree refKeysTree
              recurKeysTree (Nat.succ j) rest with
          | none => rw [htail] at h; exact nomatch h
          | some restRs =>
            rw [htail] at h; cases h
            rcases List.mem_cons.mp hci with rfl | ht
            · rw [convertWRec_name_eq _ _ _ _ _ _ _ _ _ _ hr]; exact keyOfAddr_isAux_false rt _
            · exact plainRecFamily_go_isAux_false rt hashWordsFn consts blobs a c refsTree
                refKeysTree recurKeysTree (Nat.succ j) rest restRs htail ci ht
  | _, .indc _ :: _, _, h, _, _ | _, .defn _ :: _, _, h, _, _ => by
    unfold plainRecFamily.go at h; exact nomatch h

private theorem plainDefnMembers_go_isAux_false
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (a : DigestWords) (rctx : RootConvCtx) :
    ∀ (idx rootOff : Nat) (ms : List WMutConst) (out : List (ConstantInfo .anon)),
      plainDefnMembers.go rt hashWordsFn a rctx idx rootOff ms = some out →
      ∀ ci ∈ out, ci.name.isAux = false
  | _, _, [], _, h, _, hci => by unfold plainDefnMembers.go at h; cases h; exact nomatch hci
  | idx, rootOff, .defn d :: rest, out, h, ci, hci => by
    unfold plainDefnMembers.go at h; dsimp only at h
    cases hty : (convertRootSlotCtx rctx rootOff d.typ).toExpr? with
    | none => rw [hty] at h; exact nomatch h
    | some tyE =>
      rw [hty] at h
      cases hval : (convertRootSlotCtx rctx (Nat.succ rootOff) d.value).toExpr? with
      | none => rw [hval] at h; exact nomatch h
      | some valE =>
        rw [hval] at h; dsimp only at h
        cases htail : plainDefnMembers.go rt hashWordsFn a rctx (Nat.succ idx) (Nat.add rootOff 2) rest with
        | none =>
          rw [htail] at h
          cases hk : d.kind with
          | defn => rw [hk] at h; cases hs : d.safety <;> rw [hs] at h <;> exact nomatch h
          | thm => rw [hk] at h; exact nomatch h
          | opaq => rw [hk] at h; cases hs : d.safety <;> rw [hs] at h <;> exact nomatch h
        | some restCis =>
          rw [htail] at h
          cases hk : d.kind with
          | defn =>
            rw [hk] at h
            cases hs : d.safety with
            | safe =>
              rw [hs] at h; cases h
              rcases List.mem_cons.mp hci with rfl | ht
              · exact keyOfAddr_isAux_false rt _
              · exact plainDefnMembers_go_isAux_false rt hashWordsFn a rctx _ _ rest restCis htail ci ht
            | unsaf | part => rw [hs] at h; exact nomatch h
          | thm =>
            rw [hk] at h; cases h
            rcases List.mem_cons.mp hci with rfl | ht
            · exact keyOfAddr_isAux_false rt _
            · exact plainDefnMembers_go_isAux_false rt hashWordsFn a rctx _ _ rest restCis htail ci ht
          | opaq =>
            rw [hk] at h
            cases hs : d.safety with
            | unsaf => rw [hs] at h; exact nomatch h
            | safe | part =>
              rw [hs] at h; cases h
              rcases List.mem_cons.mp hci with rfl | ht
              · exact keyOfAddr_isAux_false rt _
              · exact plainDefnMembers_go_isAux_false rt hashWordsFn a rctx _ _ rest restCis htail ci ht
  | _, _, .indc _ :: _, _, h, _, _ | _, _, .recr _ :: _, _, h, _, _ => by
    unfold plainDefnMembers.go at h; exact nomatch h

/-- **Every constant decoded by `plainConstsOf` has a public (non-auxiliary) key**
(`D8 §1.1`): no model-companion or auxiliary key can ever enter the advice-free decoder. -/
theorem plainConstsOf_isAux_false (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) :
    ∀ c₀ ∈ plainConstsOf rt hashWordsFn consts blobs a, c₀.name.isAux = false := by
  intro c₀ hc₀
  unfold plainConstsOf at hc₀
  cases hlk : constTrieLookup consts a with
  | none => rw [hlk] at hc₀; exact nomatch hc₀
  | some lc =>
    rw [hlk] at hc₀; dsimp only at hc₀
    cases hinfo : lc.c.info with
    | defn d =>
      rw [hinfo] at hc₀; dsimp only at hc₀
      unfold plainSingleton at hc₀
      cases hw : wSingletonToDeclPreWith rt .empty a lc.c .opaque blobs with
      | none => rw [hw] at hc₀; exact nomatch hc₀
      | some res =>
        rw [hw] at hc₀
        unfold wSingletonToDeclPreWith at hw
        dsimp only at hw
        have hnone : addrModelLookup .empty a = none := rfl
        rw [hnone] at hw
        dsimp only at hw
        rw [hinfo] at hw
        dsimp only at hw
        cases hk : d.kind with
        | defn =>
          rw [hk] at hw
          cases hs : d.safety with
          | safe =>
            rw [hs] at hw; dsimp only at hw
            cases h1 : (convertRootSlotCtx _ 0 d.typ).toExpr? with
            | none => rw [h1] at hw; exact nomatch hw
            | some _ =>
              rw [h1] at hw; dsimp only at hw
              cases h2 : (convertRootSlotCtx _ 1 d.value).toExpr? with
              | none => rw [h2] at hw; exact nomatch hw
              | some _ =>
                rw [h2] at hw; cases hw
                simp only [plainDeclConsts, List.mem_cons, List.not_mem_nil, or_false] at hc₀
                subst hc₀; exact keyOfAddr_isAux_false rt a
          | unsaf | part => rw [hs] at hw; exact nomatch hw
        | thm =>
          rw [hk] at hw; dsimp only at hw
          cases h1 : (convertRootSlotCtx _ 0 d.typ).toExpr? with
          | none => rw [h1] at hw; exact nomatch hw
          | some _ =>
            rw [h1] at hw; dsimp only at hw
            cases h2 : (convertRootSlotCtx _ 1 d.value).toExpr? with
            | none => rw [h2] at hw; exact nomatch hw
            | some _ =>
              rw [h2] at hw; cases hw
              simp only [plainDeclConsts, List.mem_cons, List.not_mem_nil, or_false] at hc₀
              subst hc₀; exact keyOfAddr_isAux_false rt a
        | opaq =>
          rw [hk] at hw; dsimp only at hw
          cases hs : d.safety with
          | unsaf => rw [hs] at hw; exact nomatch hw
          | safe | part =>
            rw [hs] at hw; dsimp only at hw
            cases h1 : (convertRootSlotCtx _ 0 d.typ).toExpr? with
            | none => rw [h1] at hw; exact nomatch hw
            | some _ =>
              rw [h1] at hw; dsimp only at hw
              cases h2 : (convertRootSlotCtx _ 1 d.value).toExpr? with
              | none => rw [h2] at hw; exact nomatch hw
              | some _ =>
                rw [h2] at hw; cases hw
                simp only [plainDeclConsts, List.mem_cons, List.not_mem_nil, or_false] at hc₀
                subst hc₀; exact keyOfAddr_isAux_false rt a
    | axio ax =>
      rw [hinfo] at hc₀; dsimp only at hc₀
      unfold plainSingleton at hc₀
      cases hw : wSingletonToDeclPreWith rt .empty a lc.c .opaque blobs with
      | none => rw [hw] at hc₀; exact nomatch hc₀
      | some res =>
        rw [hw] at hc₀
        unfold wSingletonToDeclPreWith at hw
        dsimp only at hw
        have hnone : addrModelLookup .empty a = none := rfl
        rw [hnone] at hw
        dsimp only at hw
        rw [hinfo] at hw
        dsimp only at hw
        cases hu : ax.isUnsafe with
        | true => rw [hu] at hw; exact nomatch hw
        | false =>
          rw [hu] at hw; dsimp only at hw
          cases h1 : convertRootSlotCtx _ 0 ax.typ with
          | fail => rw [h1] at hw; exact nomatch hw
          | okPre _ | okUnannot _ =>
            rw [h1] at hw; cases hw
            simp only [plainDeclConsts, List.mem_cons, List.not_mem_nil, or_false] at hc₀
            subst hc₀; exact keyOfAddr_isAux_false rt a
    | quot q =>
      rw [hinfo] at hc₀; dsimp only at hc₀
      unfold plainSingleton at hc₀
      cases hw : wSingletonToDeclPreWith rt .empty a lc.c .opaque blobs with
      | none => rw [hw] at hc₀; exact nomatch hc₀
      | some res =>
        rw [hw] at hc₀
        unfold wSingletonToDeclPreWith at hw
        dsimp only at hw
        have hnone : addrModelLookup .empty a = none := rfl
        rw [hnone] at hw
        dsimp only at hw
        rw [hinfo] at hw
        dsimp only at hw
        cases h1 : convertRootSlotCtx _ 0 q.typ with
        | fail => rw [h1] at hw; exact nomatch hw
        | okPre _ | okUnannot _ =>
          rw [h1] at hw; cases hw
          exact basisKind_declsA_isAux_false .quotK c₀ hc₀
    | recr r =>
      rw [hinfo] at hc₀; dsimp only at hc₀
      unfold plainStandaloneRec at hc₀
      rw [hinfo] at hc₀; dsimp only at hc₀
      cases hl : plainIndLvlsOfRecMajor consts lc.c r with
      | none => rw [hl] at hc₀; exact nomatch hc₀
      | some indLvls =>
        rw [hl] at hc₀
        cases hc : plainCtorKeysOfRecMajor rt hashWordsFn consts lc.c r with
        | none => rw [hc] at hc₀; exact nomatch hc₀
        | some cKeys =>
          rw [hc] at hc₀; dsimp only at hc₀
          cases hr : convertWRec (keyOfAddr rt a) indLvls cKeys r lc.c.sharing _ _ _ lc.c.univs blobs with
          | none => rw [hr] at hc₀; exact nomatch hc₀
          | some rInfo =>
            rw [hr] at hc₀
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀
            subst hc₀
            rw [convertWRec_name_eq _ _ _ _ _ _ _ _ _ _ hr]
            exact keyOfAddr_isAux_false rt a
    | muts ms =>
      rw [hinfo] at hc₀; dsimp only at hc₀
      cases hmi : mutsHasIndc ms with
      | true =>
        rw [hmi] at hc₀; dsimp only at hc₀
        unfold plainIndMembers at hc₀
        cases hnd : wMutConstsNoDefn ms with
        | false => rw [hnd] at hc₀; exact nomatch hc₀
        | true =>
          rw [hnd] at hc₀; dsimp only at hc₀
          cases hci : plainIndMembers.collectInds rt hashWordsFn a _ _ 0 ms with
          | none => rw [hci] at hc₀; exact nomatch hc₀
          | some p =>
            obtain ⟨indInfos, ctorInfos, ctorKeys, indLvls⟩ := p
            rw [hci] at hc₀; dsimp only at hc₀
            obtain ⟨hI, hC⟩ := plainIndMembers_collectInds_isAux_false rt hashWordsFn a _ _ 0 ms
              indInfos ctorInfos ctorKeys indLvls hci
            cases hrec : plainIndMembers.collectInlineRecs rt hashWordsFn blobs a lc.c _ _ _
                ctorKeys indLvls 0 ms with
            | none =>
              rw [hrec] at hc₀
              rcases listAppendConstInfo_mem_af.mp hc₀ with h1 | h2
              · exact hI c₀ h1
              · exact hC c₀ h2
            | some inlineRecs =>
              rw [hrec] at hc₀
              rcases listAppendConstInfo_mem_af.mp hc₀ with h1 | h2
              · exact hI c₀ h1
              · rcases listAppendConstInfo_mem_af.mp h2 with h21 | h22
                · exact hC c₀ h21
                · exact plainIndMembers_collectInlineRecs_isAux_false rt hashWordsFn blobs a lc.c
                    _ _ _ ctorKeys indLvls 0 ms inlineRecs hrec c₀ h22
      | false =>
        rw [hmi] at hc₀
        cases hmr : mutsAllRecr ms with
        | true =>
          rw [hmr] at hc₀; dsimp only at hc₀
          unfold plainRecFamily at hc₀; dsimp only at hc₀
          cases hgo : plainRecFamily.go rt hashWordsFn consts blobs a lc.c _ _ _ 0 ms with
          | none => rw [hgo] at hc₀; exact nomatch hc₀
          | some recs =>
            rw [hgo] at hc₀
            exact plainRecFamily_go_isAux_false rt hashWordsFn consts blobs a lc.c _ _ _ 0 ms recs hgo c₀ hc₀
        | false =>
          rw [hmr] at hc₀; dsimp only at hc₀
          unfold plainDefnMembers at hc₀; dsimp only at hc₀
          cases hgo : plainDefnMembers.go rt hashWordsFn a _ 0 0 ms with
          | none => rw [hgo] at hc₀; exact nomatch hc₀
          | some cis =>
            rw [hgo] at hc₀
            exact plainDefnMembers_go_isAux_false rt hashWordsFn a _ 0 0 ms cis hgo c₀ hc₀
    | iPrj _ _ | cPrj _ _ _ | rPrj _ _ | dPrj _ _ =>
      rw [hinfo] at hc₀; exact nomatch hc₀

/-- Every non-inductive declaration checked via `StoredFromDecl` either installs a pinned
basis constant or installs a constant from `plainDeclConsts d` under `Installs`. -/
theorem Installs.of_storedFromDecl_nonInd {d : Declaration .anon} {ci : ConstantInfo .anon}
    (hNonInd : ∀ block nP, d ≠ .indDecl block nP)
    (hSt : VerifySemantics.StoredFromDecl d ci) :
    VerifySemantics.PinnedBasis ci ∨
    ∃ c₀ ∈ plainDeclConsts d, c₀.name = ci.name ∧ Installs c₀ ci := by
  cases d with
  | defnDecl cv val hint =>
    obtain ⟨type', val', rfl, hty, hval⟩ := hSt
    exact Or.inr ⟨.defnInfo cv val hint, List.mem_cons_self, rfl, rfl, rfl, hty, hval⟩
  | thmDecl cv val =>
    obtain ⟨type', val', rfl, hty, hval⟩ := hSt
    exact Or.inr ⟨.thmInfo cv val, List.mem_cons_self, rfl, rfl, rfl, hty, hval⟩
  | opaqueDecl cv val =>
    obtain ⟨type', rfl, hty⟩ := hSt
    exact Or.inr ⟨.axiomInfo cv, List.mem_cons_self, rfl, rfl, rfl, hty⟩
  | axiomDecl cv =>
    obtain ⟨type', rfl, hty, _⟩ := hSt
    exact Or.inr ⟨.axiomInfo cv, List.mem_cons_self, rfl, rfl, rfl, hty⟩
  | basisDecl kind => exact Or.inl ⟨kind, hSt⟩
  | quotDecl _ _ => exact Or.inl ⟨.quotK, hSt⟩
  | indDecl block nP => exact False.elim (hNonInd block nP rfl)

/-- On any singleton record (`defn`, `axio`, `quot`) with no channel-7 model override
(`modelKeys = .empty`), `wSingletonToDeclPreWith` for ANY reducibility hint matches
`plainSingleton` up to `Installs` (or `PinnedBasis` for `.quot`). -/
theorem plainSingleton_of_wSingletonToDeclPre_noModel
    {rt : WRoleTable} {a : DigestWords} {c : WConstant} {hint : ReducibilityHint}
    {blobs : BlobTrie} {d : Declaration .anon} {pre1 : Bool} {ci : ConstantInfo .anon}
    (hw : wSingletonToDeclPreWith rt .empty a c hint blobs = some (d, pre1))
    (hSt : VerifySemantics.StoredFromDecl d ci) :
    VerifySemantics.PinnedBasis ci ∨
    ∃ c₀ ∈ plainSingleton rt blobs a c, c₀.name = ci.name ∧ Installs c₀ ci := by
  rcases c with ⟨info, sharing, refs, univs, binders⟩
  unfold plainSingleton
  unfold wSingletonToDeclPreWith at hw ⊢
  dsimp only at hw ⊢
  have hnone : addrModelLookup .empty a = none := rfl
  rw [hnone] at hw ⊢
  dsimp only at hw ⊢
  cases info with
  | defn wd =>
    dsimp only at hw ⊢
    cases hk : wd.kind with
    | defn =>
      rw [hk] at hw; dsimp only at hw ⊢
      cases hs : wd.safety with
      | safe =>
        rw [hs] at hw; dsimp only at hw ⊢
        cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
        | none => rw [h1] at hw; exact nomatch hw
        | some tyE =>
          rw [h1] at hw; dsimp only at hw ⊢
          cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
          | none => rw [h2] at hw; exact nomatch hw
          | some valE =>
            rw [h2] at hw; cases hw
            obtain ⟨type', val', rfl, hty, hval⟩ := hSt
            exact Or.inr ⟨.defnInfo ⟨keyOfAddr rt a, levelParamsRange wd.lvls, tyE⟩ valE .opaque,
              List.mem_cons_self, rfl, rfl, rfl, hty, hval⟩
      | unsaf | part => rw [hs] at hw; exact nomatch hw
    | thm =>
      rw [hk] at hw; dsimp only at hw ⊢
      cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
      | none => rw [h1] at hw; exact nomatch hw
      | some tyE =>
        rw [h1] at hw; dsimp only at hw ⊢
        cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
        | none => rw [h2] at hw; exact nomatch hw
        | some valE =>
          rw [h2] at hw; cases hw
          obtain ⟨type', val', rfl, hty, hval⟩ := hSt
          exact Or.inr ⟨.thmInfo ⟨keyOfAddr rt a, levelParamsRange wd.lvls, tyE⟩ valE,
            List.mem_cons_self, rfl, rfl, rfl, hty, hval⟩
    | opaq =>
      rw [hk] at hw; dsimp only at hw ⊢
      cases hs : wd.safety with
      | unsaf => rw [hs] at hw; exact nomatch hw
      | safe | part =>
        rw [hs] at hw; dsimp only at hw ⊢
        cases h1 : (convertRootSlotCtx _ 0 wd.typ).toExpr? with
        | none => rw [h1] at hw; exact nomatch hw
        | some tyE =>
          rw [h1] at hw; dsimp only at hw ⊢
          cases h2 : (convertRootSlotCtx _ 1 wd.value).toExpr? with
          | none => rw [h2] at hw; exact nomatch hw
          | some valE =>
            rw [h2] at hw; cases hw
            obtain ⟨type', rfl, hty⟩ := hSt
            exact Or.inr ⟨.axiomInfo ⟨keyOfAddr rt a, levelParamsRange wd.lvls, tyE⟩,
              List.mem_cons_self, rfl, rfl, rfl, hty⟩
  | axio ax =>
    dsimp only at hw ⊢
    cases hu : ax.isUnsafe with
    | true => rw [hu] at hw; exact nomatch hw
    | false =>
      rw [hu] at hw; dsimp only at hw ⊢
      cases h1 : convertRootSlotCtx _ 0 ax.typ with
      | fail => rw [h1] at hw; exact nomatch hw
      | okPre tyE | okUnannot tyE =>
        rw [h1] at hw; cases hw
        obtain ⟨type', rfl, hty, _⟩ := hSt
        exact Or.inr ⟨.axiomInfo ⟨keyOfAddr rt a, levelParamsRange ax.lvls, tyE⟩,
          List.mem_cons_self, rfl, rfl, rfl, hty⟩
  | quot q =>
    dsimp only at hw ⊢
    cases h1 : convertRootSlotCtx _ 0 q.typ with
    | fail => rw [h1] at hw; exact nomatch hw
    | okPre tyE | okUnannot tyE =>
      rw [h1] at hw; cases hw
      exact Or.inl ⟨.quotK, hSt⟩
  | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ | muts _ =>
    exact nomatch hw

private theorem plainDefnMembers_go_of_convertMutsDefnBlock_go
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {a : DigestWords} {rctx : RootConvCtx}
    (hNoMod : st.modelKeys = .empty) :
    ∀ (idx rootOff : Nat) (ms : List WMutConst)
      (ds : List (Declaration .anon)) (pOk : Bool),
      convertMutsDefnBlock.go rt hashWordsFn st a rctx idx rootOff ms = some (ds, pOk) →
      ∃ cis, plainDefnMembers.go rt hashWordsFn a rctx idx rootOff ms = some cis ∧
        ∀ d ∈ ds, ∀ ci, VerifySemantics.StoredFromDecl d ci →
          ∃ c₀ ∈ cis, c₀.name = ci.name ∧ Installs c₀ ci
  | _, _, [], ds, pOk, h => by
    unfold convertMutsDefnBlock.go at h; cases h
    exact ⟨[], rfl, fun _ hd => nomatch hd⟩
  | idx, rootOff, .defn d :: rest, ds, pOk, h => by
    unfold convertMutsDefnBlock.go at h; dsimp only at h
    unfold plainDefnMembers.go; dsimp only
    have hkeyEq : keyOfAddrWith rt st.modelKeys (mutMemberProjAddr hashWordsFn a idx (.defn d)) =
        keyOfAddr rt (mutMemberProjAddr hashWordsFn a idx (.defn d)) := by
      rw [hNoMod]; rfl
    cases hty : (convertRootSlotCtx rctx rootOff d.typ).toExpr? with
    | none => rw [hty] at h; exact nomatch h
    | some tyE =>
      rw [hty] at h; dsimp only at h ⊢
      cases hval : (convertRootSlotCtx rctx (Nat.succ rootOff) d.value).toExpr? with
      | none => rw [hval] at h; exact nomatch h
      | some valE =>
        rw [hval] at h; dsimp only at h ⊢
        cases hk : d.kind with
        | defn =>
          rw [hk] at h; dsimp only at h ⊢
          cases hs : d.safety with
          | safe =>
            rw [hs] at h; dsimp only at h ⊢
            cases htail : convertMutsDefnBlock.go rt hashWordsFn st a rctx
                (Nat.succ idx) (Nat.add rootOff 2) rest with
            | none => rw [htail] at h; exact nomatch h
            | some q =>
              obtain ⟨restDs, pRest⟩ := q
              rw [htail] at h; cases h
              obtain ⟨restCis, hgoTail, ihTail⟩ :=
                plainDefnMembers_go_of_convertMutsDefnBlock_go hNoMod
                  (Nat.succ idx) (Nat.add rootOff 2) rest restDs pRest htail
              rw [hgoTail]
              refine ⟨_, rfl, fun d' hd' ci hSt => ?_⟩
              rcases List.mem_cons.mp hd' with rfl | ht
              · obtain ⟨type', val', rfl, htyA, hvalA⟩ := hSt
                rw [hkeyEq]
                exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, htyA, hvalA⟩
              · obtain ⟨c₀, hc₀, hnm, hins⟩ := ihTail d' ht ci hSt
                exact ⟨c₀, List.mem_cons_of_mem _ hc₀, hnm, hins⟩
          | unsaf | part => rw [hs] at h; exact nomatch h
        | thm =>
          rw [hk] at h; dsimp only at h ⊢
          cases htail : convertMutsDefnBlock.go rt hashWordsFn st a rctx
              (Nat.succ idx) (Nat.add rootOff 2) rest with
          | none => rw [htail] at h; exact nomatch h
          | some q =>
            obtain ⟨restDs, pRest⟩ := q
            rw [htail] at h; cases h
            obtain ⟨restCis, hgoTail, ihTail⟩ :=
              plainDefnMembers_go_of_convertMutsDefnBlock_go hNoMod
                (Nat.succ idx) (Nat.add rootOff 2) rest restDs pRest htail
            rw [hgoTail]
            refine ⟨_, rfl, fun d' hd' ci hSt => ?_⟩
            rcases List.mem_cons.mp hd' with rfl | ht
            · obtain ⟨type', val', rfl, htyA, hvalA⟩ := hSt
              rw [hkeyEq]
              exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, htyA, hvalA⟩
            · obtain ⟨c₀, hc₀, hnm, hins⟩ := ihTail d' ht ci hSt
              exact ⟨c₀, List.mem_cons_of_mem _ hc₀, hnm, hins⟩
        | opaq =>
          rw [hk] at h; dsimp only at h ⊢
          cases hs : d.safety with
          | unsaf => rw [hs] at h; exact nomatch h
          | safe | part =>
            rw [hs] at h; dsimp only at h ⊢
            cases htail : convertMutsDefnBlock.go rt hashWordsFn st a rctx
                (Nat.succ idx) (Nat.add rootOff 2) rest with
            | none => rw [htail] at h; exact nomatch h
            | some q =>
              obtain ⟨restDs, pRest⟩ := q
              rw [htail] at h; cases h
              obtain ⟨restCis, hgoTail, ihTail⟩ :=
                plainDefnMembers_go_of_convertMutsDefnBlock_go hNoMod
                  (Nat.succ idx) (Nat.add rootOff 2) rest restDs pRest htail
              rw [hgoTail]
              refine ⟨_, rfl, fun d' hd' ci hSt => ?_⟩
              rcases List.mem_cons.mp hd' with rfl | ht
              · obtain ⟨type', rfl, htyA⟩ := hSt
                rw [hkeyEq]
                exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, htyA⟩
              · obtain ⟨c₀, hc₀, hnm, hins⟩ := ihTail d' ht ci hSt
                exact ⟨c₀, List.mem_cons_of_mem _ hc₀, hnm, hins⟩
  | _, _, .indc _ :: _, _, _, h | _, _, .recr _ :: _, _, _, h => by
    unfold convertMutsDefnBlock.go at h; exact nomatch h

/-- On any mutual definition block with no channel-7 model override (`st.modelKeys = .empty`),
every declaration produced by `convertMutsDefnBlock` matches `plainDefnMembers` up to `Installs`. -/
theorem plainDefnMembers_of_convertMutsDefnBlock_noModel
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {a : DigestWords} {c : WConstant} {ms : List WMutConst}
    {ds : List (Declaration .anon)} {pOk : Bool}
    (hNoMod : st.modelKeys = .empty)
    (hconv : convertMutsDefnBlock rt hashWordsFn st a c ms = some (ds, pOk)) :
    ∀ d ∈ ds, ∀ ci, VerifySemantics.StoredFromDecl d ci →
      ∃ c₀ ∈ plainDefnMembers rt hashWordsFn st.blobs a c ms,
        c₀.name = ci.name ∧ Installs c₀ ci := by
  unfold convertMutsDefnBlock at hconv
  unfold plainDefnMembers
  dsimp only at hconv ⊢
  have hrfEq : buildRefKeysTreeWith rt st.modelKeys c.refs = buildRefKeysTree rt c.refs := by
    rw [hNoMod]; rfl
  rw [hrfEq] at hconv
  obtain ⟨cis, hgo, hmatch⟩ :=
    plainDefnMembers_go_of_convertMutsDefnBlock_go hNoMod 0 0 ms ds pOk hconv
  rw [hgo]
  exact hmatch

/-- Non-inductive store predicate: no channel-7 inductive-model advice (`modelKeys = .empty`,
`modelRecBlocks = .empty`) and no `.muts` inductive block in `st.order`. -/
def NonIndLoaded (st : LoadedEnv) : Prop :=
  st.modelKeys = .empty ∧
  st.modelRecBlocks = .empty ∧
  ∀ a ∈ st.order, ∀ lc, constTrieLookup st.consts a = some lc →
    ∀ ms, lc.c.info = .muts ms → mutsHasIndc ms = false

private theorem isModeledProjDefn_eq_false_of_empty {st : LoadedEnv}
    (hEmpty : st.modelRecBlocks = .empty) (c : WConstant) (wd : WDef) :
    isModeledProjDefn st c wd = false := by
  unfold isModeledProjDefn
  cases wProjDefnTarget? c wd with
  | none => rfl
  | some pTgt =>
    dsimp only
    cases constTrieLookup st.consts pTgt.1 with
    | none => rfl
    | some tLC =>
      dsimp only
      cases tLC.c.info with
      | iPrj _ blk => rw [hEmpty]; rfl
      | _ => rfl

private theorem mutsHasModeledProjDefn_eq_false_of_empty {st : LoadedEnv}
    (hEmpty : st.modelRecBlocks = .empty) (c : WConstant) :
    ∀ ms : List WMutConst, mutsHasModeledProjDefn st c ms = false
  | [] => rfl
  | .defn wd :: rest => by
    unfold mutsHasModeledProjDefn
    dsimp only
    rw [isModeledProjDefn_eq_false_of_empty hEmpty c wd]
    exact mutsHasModeledProjDefn_eq_false_of_empty hEmpty c rest
  | .indc _ :: rest | .recr _ :: rest => by
    unfold mutsHasModeledProjDefn
    exact mutsHasModeledProjDefn_eq_false_of_empty hEmpty c rest

/-- Per-declaration advice-free fidelity invariant against `plainConstsOf`. -/
def DeclPlainFidelity (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  ∀ ci, VerifySemantics.StoredFromDecl d ci →
    VerifySemantics.PinnedBasis ci ∨
    ∃ a ∈ st.order, ∃ c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs a,
      c₀.name = ci.name ∧ Installs c₀ ci

private theorem mem_listRevPrependDecl_af {xs acc : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons hd tl ih =>
    unfold listRevPrependDecl
    rw [ih]
    simp only [List.mem_cons]
    tauto

private theorem mem_listReverseDecl_af {xs : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [mem_listRevPrependDecl_af]
  simp

private theorem buildDeclsFromLoaded_buildList_nonInd_plainConstsOf
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    (hNI : NonIndLoaded st) :
    ∀ (addrs : List DigestWords) (emitted : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk punitAuto : Bool) (seen : KeyTrie .anon Bool)
      (ds : List (Declaration .anon)) (preOut : Bool),
      (∀ a ∈ addrs, a ∈ st.order) →
      (∀ d ∈ revDs, DeclPlainFidelity rt hashWordsFn st d) →
      buildDeclsFromLoaded.buildList rt hashWordsFn st emitted revDs preOk punitAuto seen addrs =
        some (ds, preOut) →
      ∀ d ∈ ds, DeclPlainFidelity rt hashWordsFn st d
  | [], _, revDs, _, _, _, ds, _, _, hRev, hbl => by
    unfold buildDeclsFromLoaded.buildList at hbl; cases hbl
    intro d hd
    exact hRev d (mem_listReverseDecl_af.mp hd)
  | addr :: rest, emitted, revDs, preOk, punitAuto, seen, ds, preOut, hSub, hRev, hbl => by
    unfold buildDeclsFromLoaded.buildList at hbl
    have hMem : addr ∈ st.order := hSub addr List.mem_cons_self
    have hSub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hSub a (List.mem_cons_of_mem addr ha)
    cases hasm : addrSetContains st.assumedSet addr with
    | true =>
      rw [hasm] at hbl
      exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted revDs preOk punitAuto seen ds preOut hSub' hRev hbl
    | false =>
      rw [hasm] at hbl
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at hbl; exact nomatch hbl
      | some lc =>
        rw [hlk] at hbl; dsimp only at hbl
        cases hinfo : lc.c.info with
        | defn wd =>
          rw [hinfo] at hbl; dsimp only at hbl
          rw [hNI.1] at hbl
          cases hw : wSingletonToDeclPreWith rt .empty addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at hbl; exact nomatch hbl
          | some res =>
            rw [hw] at hbl; dsimp only at hbl
            rw [isModeledProjDefn_eq_false_of_empty hNI.2.1 lc.c wd] at hbl
            dsimp only at hbl
            refine buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted
              (res.1 :: revDs) (preOk && res.2) punitAuto _ ds preOut hSub' ?_ hbl
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hOld
            · intro ci hSt
              rcases plainSingleton_of_wSingletonToDeclPre_noModel hw hSt with hPin | ⟨c₀, hc₀, hnm, hins⟩
              · exact Or.inl hPin
              · refine Or.inr ⟨addr, hMem, c₀, ?_, hnm, hins⟩
                unfold plainConstsOf; rw [hlk]; dsimp only; rw [hinfo]; exact hc₀
            · exact hRev d hOld
        | axio ax =>
          rw [hinfo] at hbl; dsimp only at hbl
          rw [hNI.1] at hbl
          cases hw : wSingletonToDeclPreWith rt .empty addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at hbl; exact nomatch hbl
          | some res =>
            rw [hw] at hbl; dsimp only at hbl
            refine buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted
              (res.1 :: revDs) (preOk && res.2) punitAuto seen ds preOut hSub' ?_ hbl
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hOld
            · intro ci hSt
              rcases plainSingleton_of_wSingletonToDeclPre_noModel hw hSt with hPin | ⟨c₀, hc₀, hnm, hins⟩
              · exact Or.inl hPin
              · refine Or.inr ⟨addr, hMem, c₀, ?_, hnm, hins⟩
                unfold plainConstsOf; rw [hlk]; dsimp only; rw [hinfo]; exact hc₀
            · exact hRev d hOld
        | quot q =>
          rw [hinfo] at hbl; dsimp only at hbl
          rw [hNI.1] at hbl
          cases hw : wSingletonToDeclPreWith rt .empty addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at hbl; exact nomatch hbl
          | some res =>
            rw [hw] at hbl; dsimp only at hbl
            refine buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted
              (res.1 :: revDs) (preOk && res.2) punitAuto seen ds preOut hSub' ?_ hbl
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hOld
            · intro ci hSt
              rcases plainSingleton_of_wSingletonToDeclPre_noModel hw hSt with hPin | ⟨c₀, hc₀, hnm, hins⟩
              · exact Or.inl hPin
              · refine Or.inr ⟨addr, hMem, c₀, ?_, hnm, hins⟩
                unfold plainConstsOf; rw [hlk]; dsimp only; rw [hinfo]; exact hc₀
            · exact hRev d hOld
        | recr r =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hm : majorIndInfo rt hashWordsFn st lc.c r with
          | none => rw [hm] at hbl; exact nomatch hbl
          | some _ =>
            rw [hm] at hbl
            exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted revDs preOk punitAuto seen ds preOut hSub' hRev hbl
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted revDs preOk punitAuto seen ds preOut hSub' hRev hbl
        | muts ms =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hem : addrSetContains emitted addr with
          | true =>
            rw [hem] at hbl
            exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest emitted revDs preOk punitAuto seen ds preOut hSub' hRev hbl
          | false =>
            rw [hem] at hbl; dsimp only at hbl
            have hNoInd : mutsHasIndc ms = false := hNI.2.2 addr hMem lc hlk ms hinfo
            rw [hNoInd] at hbl; dsimp only at hbl
            cases hmr : mutsAllRecr ms with
            | true =>
              rw [hmr] at hbl; dsimp only at hbl
              split at hbl
              · exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest _ revDs preOk punitAuto seen ds preOut hSub' hRev hbl
              · exact nomatch hbl
            | false =>
              rw [hmr] at hbl; dsimp only at hbl
              cases hconv : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
              | none => rw [hconv] at hbl; exact nomatch hbl
              | some res =>
                rw [hconv] at hbl; dsimp only at hbl
                rw [mutsHasModeledProjDefn_eq_false_of_empty hNI.2.1 lc.c ms] at hbl
                dsimp only at hbl
                refine buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI rest _
                  (listRevPrependDecl res.1 revDs) (preOk && res.2) punitAuto seen ds preOut hSub' ?_ hbl
                intro d hd
                rcases mem_listRevPrependDecl_af.mp hd with hNew | hOld
                · intro ci hSt
                  obtain ⟨c₀, hc₀, hnm, hins⟩ :=
                    plainDefnMembers_of_convertMutsDefnBlock_noModel hNI.1 hconv d hNew ci hSt
                  refine Or.inr ⟨addr, hMem, c₀, ?_, hnm, hins⟩
                  unfold plainConstsOf; rw [hlk]; dsimp only; rw [hinfo]; dsimp only; rw [hNoInd, hmr]; exact hc₀
                · exact hRev d hOld

/-- Every declaration built by `buildDeclsFromLoaded` on a non-inductive store satisfies
advice-free `DeclPlainFidelity` against `plainConstsOf`. -/
theorem buildDeclsFromLoaded_nonInd_plainConstsOf
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {effPre : Bool}
    (hNI : NonIndLoaded st)
    (h : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, effPre)) :
    ∀ d ∈ ds, DeclPlainFidelity rt hashWordsFn st d := by
  unfold buildDeclsFromLoaded at h
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true false KeyTrie.empty st.order with
  | none => rw [hbl] at h; exact nomatch h
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at h; dsimp only at h
    have hdsEq : ds0 = ds := by
      split at h
      · cases h; rfl
      · cases hp : planDeclsFinalLoop false
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } ds0 with
        | none => rw [hp] at h; exact nomatch h
        | some acc =>
          rw [hp] at h; dsimp only at h
          cases hv : verifyPreSlotsSelfContained rt hashWordsFn st acc.trie st.order with
          | false => rw [hv] at h; exact nomatch h
          | true => rw [hv] at h; cases h; rfl
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_nonInd_plainConstsOf hNI st.order .empty [] true false
      KeyTrie.empty ds0 pre0 (fun _ ha => ha) (fun _ hd => nomatch hd) hbl

private theorem env_find?_mem_and_name {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : env.find? k = some ci) : ci ∈ env.consts ∧ ci.name = k := by
  cases env with
  | mk cs =>
    induction cs with
    | nil => simp [Env.find?] at hf
    | cons c rest ih =>
      rw [Env.find?_cons] at hf
      by_cases heq : c.name = k
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        exact ⟨List.mem_cons_self, heq⟩
      · simp only [heq, ↓reduceIte] at hf
        obtain ⟨hm, hn⟩ := ih hf
        exact ⟨List.mem_cons_of_mem c hm, hn⟩

/-- **Non-inductive advice-free fidelity for `runCertifiedKernelTrie` & `runSteps PrimEnable.none`
(`D8 §1.1–§1.2`, retiring `PartitionChannelConsistent` on the non-inductive fragment):**
any accepted self-contained non-inductive kernel run produces an environment satisfying
`PublicFidelitySpec` directly against `plainConstsOf`, with zero `PartitionChannelConsistent`,
zero `ModelKeysOnlyAux`, and zero channel-7 hypotheses! -/
theorem runSteps_nonInd_publicFidelity (V : Type w) [SetTheory V]
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    {planned : List (ConstantInfo .anon)} {ctx : FinalEnv .anon} {env : Env .anon}
    (hNI : NonIndLoaded st)
    (hBuild : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, preOk))
    (hPlan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
    (hRun : runSteps PrimEnable.none ev planned [.owned ds preOk] = some (ctx, env)) :
    ∀ k ci, env.find? k = some ci →
      VerifySemantics.PinnedBasis ci ∨
      ∃ a ∈ st.order, ∃ c₀ ∈ plainConstsOf rt hashWordsFn st.consts st.blobs a,
        c₀.name = k ∧ Installs c₀ ci := by
  have ⟨ctx0, hRun0⟩ := (runCertifiedKernelTrie_iff_runSteps preOk ev ds env).mpr ⟨planned, ctx, hPlan, hRun⟩
  have hKept := VerifySemantics.runCertifiedKernelTrie_keptIn V hRun0
  have hDecl := buildDeclsFromLoaded_nonInd_plainConstsOf hNI hBuild
  intro k ci hf
  obtain ⟨hmem, hnm⟩ := env_find?_mem_and_name hf
  obtain ⟨d, hd, hSt⟩ := hKept ci hmem
  rw [← hnm]
  exact hDecl d hd ci hSt

private theorem prepareCheckStore_selfContained_buildDecls
    {s : Store} {validator : Nat} {payload : ByteList}
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : prepareCheckStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk)) :
    buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) := by
  unfold prepareCheckStore at h
  repeat any_goals (first | split at h | (dsimp only at h; split at h))
  all_goals cases h
  assumption

/-- **End-to-end advice-free `PublicFidelitySpec` on `verifyCheckStore`**
for every accepted self-contained non-inductive `Check` claim (zero `PartitionChannelConsistent`
or channel-7 hypotheses!). -/
theorem verifyCheckStore_selfContained_nonInd_publicFidelity (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : ByteList}
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (hPrep : prepareCheckStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk))
    (hNI : NonIndLoaded st)
    (hAcc : verifyCheckStore s validator payload = 1) :
    ∃ (planned : List (ConstantInfo .anon)) (r : LeafRunSpec),
      r.kind = .check ∧
      r.validator = validator ∧
      r.rt = rt ∧
      r.st = st ∧
      r.seeds = seeds ∧
      r.steps = [.owned ds preOk] ∧
      planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned ∧
      runSteps PrimEnable.none ev planned [.owned ds preOk] = some (r.fin, r.env) ∧
      PublicFidelitySpec blake3PureWords r ∧
      EnvModelT V .verified r.env := by
  unfold verifyCheckStore at hAcc
  rw [hPrep] at hAcc; dsimp only at hAcc
  cases hrun : runCertifiedKernelTrie preOk ev ds with
  | none => rw [hrun] at hAcc; exact nomatch hAcc
  | some res =>
    obtain ⟨ctx0, env⟩ := res
    rw [hrun] at hAcc; dsimp only at hAcc
    obtain ⟨planned, ctx, hPlan, hSteps⟩ :=
      (runCertifiedKernelTrie_iff_runSteps preOk ev ds env).mp ⟨ctx0, hrun⟩
    have hBuild := prepareCheckStore_selfContained_buildDecls hPrep
    have hFid := runSteps_nonInd_publicFidelity V hNI hBuild hPlan hSteps
    have hMod := (runSteps_owned_envModelT V hSteps).2.2.2
    refine ⟨planned, { kind := .check, validator, rt, st, seeds, steps := [.owned ds preOk], fin := ctx, env },
      rfl, rfl, rfl, rfl, rfl, rfl, hPlan, hSteps, fun k ci hf _ => hFid k ci hf, hMod⟩

/-! ### 8.3 Axiom Audit Fences for Section 8 -/

/-- info: 'IxCCAiur.IxVM.ConditionalSound.runSteps_leafSchedule_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSteps_leafSchedule_keptIn

/-- info: 'IxCCAiur.IxVM.ConditionalSound.runCertifiedKernelTrie_leafSchedule_via_runStepsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runCertifiedKernelTrie_leafSchedule_via_runStepsFrom

/-- info: 'IxCCAiur.IxVM.ConditionalSound.plainConstsOf_isAux_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms plainConstsOf_isAux_false

/-- info: 'IxCCAiur.IxVM.ConditionalSound.runSteps_nonInd_publicFidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSteps_nonInd_publicFidelity

/-- info: 'IxCCAiur.IxVM.ConditionalSound.verifyCheckStore_selfContained_nonInd_publicFidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCheckStore_selfContained_nonInd_publicFidelity

end AdviceFreeFidelityPrep

/-! ## 9. Verifier Hardening Proofs: `W1 S1` (No Fallback Majors) & `W1 S9` (Strict `CheckEnv` Containment)

Proves both Commit-2 behavior-hardening invariants:
1. **`W1 S1` (`D8 §2.3`)**: `ctorKeysOfRecMajor` equals the advice-free, fallback-free
   `plainCtorKeysOfRecMajor`, succeeds ONLY when the major ref, `.iPrj`, `.muts` block, and
   inductive member are all loaded in `st.consts`, and rejects (`none`) on every missing or
   non-`.iPrj` major case.
2. **`W1 S9` (`D7 §5a`)**: `prepareCheckEnvStore` enforces `strictOwned = true` unconditionally
   on self-contained claims. `collectStoreFuel_mkWorkItems_eq_of_owned` proves `mkWorkItems false`
   and `mkWorkItems true` coincide on roots in `ownedSet`; `prepareCheckEnvStore_selfContained_strictOwned`
   and `prepareCheckEnvStore_selfContained_noAdvice_strictOwned` prove that every owned node
   in `st.order` has all of its `constOwnerDeps` and resolved `usedRefs.constRefs` contained in
   `origOwnedSet ∪ { d | IsModelAdviceAddr s d }` (strictly in `origOwnedSet` when `s` carries
   no channel-7 advice). -/

section HardeningS1S9

open Ix.Kernel IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify

/-! ### 9.1 `W1 S1`: Strict Major Resolution (`ctorKeysOfRecMajor`) -/

/-- `W1 S1`: after deleting `fallbackCtors`, `ctorKeysOfRecMajor` is definitionally equal to
the advice-free, fallback-free `plainCtorKeysOfRecMajor`. -/
theorem ctorKeysOfRecMajor_eq_plainCtorKeysOfRecMajor
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recC : WConstant) (r : WRec) :
    ctorKeysOfRecMajor rt hashWordsFn st recC r =
      plainCtorKeysOfRecMajor rt hashWordsFn st.consts recC r := rfl

/-- `W1 S1` soundness: `ctorKeysOfRecMajor` succeeds ONLY when the recursor's major inductive
ref, its `.iPrj` record, its owner `.muts` block, and its inductive member are all loaded in
`st.consts`, yielding the exact `wCtorKeys` of that major inductive. -/
theorem ctorKeysOfRecMajor_sound
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {recC : WConstant} {r : WRec} {cKeys : List (Key .anon)}
    (h : ctorKeysOfRecMajor rt hashWordsFn st recC r = some cKeys) :
    ∃ majorIPrjAddr iPrjLC mPos mBlock blkLC mMs mInd,
      wRecMajorIndAddr? recC r = some majorIPrjAddr ∧
      constTrieLookup st.consts majorIPrjAddr = some iPrjLC ∧
      iPrjLC.c.info = .iPrj mPos mBlock ∧
      constTrieLookup st.consts mBlock = some blkLC ∧
      blkLC.c.info = .muts mMs ∧
      nthMutIndc? mPos mMs = some mInd ∧
      cKeys = wCtorKeys rt hashWordsFn mBlock mPos mInd.ctors := by
  unfold ctorKeysOfRecMajor at h
  cases hm : wRecMajorIndAddr? recC r with
  | none => rw [hm] at h; exact nomatch h
  | some majorIPrjAddr =>
    rw [hm] at h; dsimp only at h
    cases hlk1 : constTrieLookup st.consts majorIPrjAddr with
    | none => rw [hlk1] at h; exact nomatch h
    | some iPrjLC =>
      rw [hlk1] at h; dsimp only at h
      cases hi1 : iPrjLC.c.info with
      | iPrj mPos mBlock =>
        rw [hi1] at h; dsimp only at h
        cases hlk2 : constTrieLookup st.consts mBlock with
        | none => rw [hlk2] at h; exact nomatch h
        | some blkLC =>
          rw [hlk2] at h; dsimp only at h
          cases hi2 : blkLC.c.info with
          | muts mMs =>
            rw [hi2] at h; dsimp only at h
            cases hnth : nthMutIndc? mPos mMs with
            | none => rw [hnth] at h; exact nomatch h
            | some mInd =>
              rw [hnth] at h; cases h
              exact ⟨majorIPrjAddr, iPrjLC, mPos, mBlock, blkLC, mMs, mInd,
                by simp [*], by simp [*], by simp [*], by simp [*], by simp [*], by simp [*], rfl⟩
          | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
            rw [hi2] at h; exact nomatch h
      | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | dPrj _ _ | muts _ =>
        rw [hi1] at h; exact nomatch h

/-- `W1 S1` negative characterization: missing major ref, missing `.iPrj` record, non-`.iPrj`
record at the major address, or missing owner `.muts` block all force `ctorKeysOfRecMajor = none`. -/
theorem ctorKeysOfRecMajor_none_of_missing_major
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {recC : WConstant} {r : WRec}
    (hMiss :
      wRecMajorIndAddr? recC r = none ∨
      ∃ a, wRecMajorIndAddr? recC r = some a ∧
        (constTrieLookup st.consts a = none ∨
         ∃ lc, constTrieLookup st.consts a = some lc ∧
           ((∀ p b, lc.c.info ≠ .iPrj p b) ∨
            ∃ p b, lc.c.info = .iPrj p b ∧ constTrieLookup st.consts b = none))) :
    ctorKeysOfRecMajor rt hashWordsFn st recC r = none := by
  unfold ctorKeysOfRecMajor
  rcases hMiss with hNone | ⟨a, ha, hRest⟩
  · rw [hNone]
  · rw [ha]; dsimp only
    rcases hRest with hLkNone | ⟨lc, hLk, hInfo⟩
    · rw [hLkNone]
    · rw [hLk]; dsimp only
      rcases hInfo with hNotIPrj | ⟨p, b, hiPrj, hBlkNone⟩
      · cases hi : lc.c.info with
        | iPrj p b => exact False.elim (hNotIPrj p b hi)
        | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | dPrj _ _ | muts _ => rfl
      · rw [hiPrj]; dsimp only; rw [hBlkNone]

/-! ### 9.2 `W1 S9`: Strict `CheckEnv` Containment (`prepareCheckEnvStore`) -/

/-- Two collector worklists that differ only on the `enforceOwned` flag of `.enter` items whose
address already belongs to `ownedSet`. -/
def WorkItemsEqModOwned (ownedSet : AddrNatTrie) : List WorkItem → List WorkItem → Prop
  | [], [] => True
  | .enter a1 e1 f1 :: t1, .enter a2 e2 f2 :: t2 =>
      a1 = a2 ∧ f1 = f2 ∧ (e1 = e2 ∨ addrSetContains ownedSet a1 = true) ∧
      WorkItemsEqModOwned ownedSet t1 t2
  | .exit a1 b1 :: t1, .exit a2 b2 :: t2 =>
      a1 = a2 ∧ b1 = b2 ∧ WorkItemsEqModOwned ownedSet t1 t2
  | .checkModel a1 :: t1, .checkModel a2 :: t2 =>
      a1 = a2 ∧ WorkItemsEqModOwned ownedSet t1 t2
  | _, _ => False

private theorem workItemsEqModOwned_refl (ownedSet : AddrNatTrie) :
    ∀ xs, WorkItemsEqModOwned ownedSet xs xs
  | [] => trivial
  | .enter _ _ _ :: rest => ⟨rfl, rfl, Or.inl rfl, workItemsEqModOwned_refl ownedSet rest⟩
  | .exit _ _ :: rest => ⟨rfl, rfl, workItemsEqModOwned_refl ownedSet rest⟩
  | .checkModel _ :: rest => ⟨rfl, workItemsEqModOwned_refl ownedSet rest⟩

private theorem workItemsEqModOwned_listAppend (ownedSet : AddrNatTrie) :
    ∀ (xs : List WorkItem) {t1 t2 : List WorkItem},
      WorkItemsEqModOwned ownedSet t1 t2 →
      WorkItemsEqModOwned ownedSet (listAppendWorkItem xs t1) (listAppendWorkItem xs t2)
  | [], _, _, h => h
  | .enter _ _ _ :: rest, _, _, h =>
    ⟨rfl, rfl, Or.inl rfl, workItemsEqModOwned_listAppend ownedSet rest h⟩
  | .exit _ _ :: rest, _, _, h =>
    ⟨rfl, rfl, workItemsEqModOwned_listAppend ownedSet rest h⟩
  | .checkModel _ :: rest, _, _, h =>
    ⟨rfl, workItemsEqModOwned_listAppend ownedSet rest h⟩

private theorem workItemsEqModOwned_cons_exit {ownedSet : AddrNatTrie} {a : DigestWords} {b : Bool}
    {t1 t2 : List WorkItem} (h : WorkItemsEqModOwned ownedSet t1 t2) :
    WorkItemsEqModOwned ownedSet (.exit a b :: t1) (.exit a b :: t2) :=
  ⟨rfl, rfl, h⟩

private theorem workItemsEqModOwned_cons_checkModel {ownedSet : AddrNatTrie} {a : DigestWords}
    {t1 t2 : List WorkItem} (h : WorkItemsEqModOwned ownedSet t1 t2) :
    WorkItemsEqModOwned ownedSet (.checkModel a :: t1) (.checkModel a :: t2) :=
  ⟨rfl, h⟩

private theorem mkWorkItems_eqModOwned {ownedSet : AddrNatTrie} :
    ∀ {roots : List DigestWords},
      (∀ a ∈ roots, addrSetContains ownedSet a = true) →
      WorkItemsEqModOwned ownedSet (mkWorkItems false roots) (mkWorkItems true roots)
  | [], _ => trivial
  | a :: _, h =>
    ⟨rfl, rfl, Or.inr (h a List.mem_cons_self),
     mkWorkItems_eqModOwned (fun x hx => h x (List.mem_cons_of_mem a hx))⟩

private theorem collectOwnedNodeStore_nextTodo_eqModOwned
    {s : Store} {rt : WRoleTable} {useAssumed : Bool} {asmSet ownedSet : AddrNatTrie}
    {addr : DigestWords} {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {t1 t2 : List WorkItem} (heq : WorkItemsEqModOwned ownedSet t1 t2) :
    (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t1).ok =
      (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t2).ok ∧
    (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t1).st =
      (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t2).st ∧
    WorkItemsEqModOwned ownedSet
      (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t1).nextTodo
      (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st t2).nextTodo := by
  unfold collectOwnedNodeStore
  dsimp only
  cases wConstIsUnsafe pc.c with
  | true => exact ⟨rfl, rfl, heq⟩
  | false =>
    dsimp only
    cases resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
        (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).constRefs with
    | none => exact ⟨rfl, rfl, heq⟩
    | some cDeps =>
      dsimp only
      cases resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
          (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).blobRefs with
      | none => exact ⟨rfl, rfl, heq⟩
      | some bDeps =>
        dsimp only
        cases loadBlobsStore s bDeps st.blobs with
        | none => exact ⟨rfl, rfl, heq⟩
        | some blobs' =>
          dsimp only
          cases (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) _).ok with
          | false => exact ⟨rfl, rfl, heq⟩
          | true =>
            dsimp only
            refine ⟨rfl, rfl, workItemsEqModOwned_listAppend ownedSet _
              (workItemsEqModOwned_listAppend ownedSet _
                (workItemsEqModOwned_listAppend ownedSet _
                  (workItemsEqModOwned_listAppend ownedSet _ ?_)))⟩
            cases pc.c.info with
            | muts ms =>
              dsimp only
              cases mutsHasIndc ms with
              | true => exact workItemsEqModOwned_cons_checkModel (workItemsEqModOwned_cons_exit heq)
              | false => exact workItemsEqModOwned_cons_exit heq
            | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
              exact workItemsEqModOwned_cons_exit heq

/-- In self-contained mode (`useAssumed = false`), worklists that agree everywhere except
`enforceOwned` on addresses already in `ownedSet` produce the exact same `collectStoreFuel` outcome. -/
theorem collectStoreFuel_eq_of_workItemsEqModOwned
    {s : Store} {rt : WRoleTable} {strictOwned : Bool}
    {asmSet ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {t1 t2 : List WorkItem} {visiting : AddrNatTrie} {st : LoadedEnv},
      WorkItemsEqModOwned ownedSet t1 t2 →
      collectStoreFuel s rt false strictOwned asmSet ownedSet fuel t1 visiting st =
        collectStoreFuel s rt false strictOwned asmSet ownedSet fuel t2 visiting st
  | 0, _, _, _, _, _ => rfl
  | _ + 1, [], [], _, _, _ => rfl
  | _ + 1, [], _ :: _, _, _, h => False.elim h
  | _ + 1, item :: _, [], _, _, h => by cases item <;> exact False.elim h
  | fuel + 1, item1 :: rest1, item2 :: rest2, visiting, st, h => by
    unfold collectStoreFuel
    cases item1 with
    | exit a1 b1 =>
      cases item2 with
      | exit a2 b2 =>
        obtain ⟨rfl, rfl, hRest⟩ := h
        dsimp only
        cases addrSetContains st.orderSet a1 with
        | true => exact collectStoreFuel_eq_of_workItemsEqModOwned fuel hRest
        | false => exact collectStoreFuel_eq_of_workItemsEqModOwned fuel hRest
      | enter _ _ _ | checkModel _ => exact False.elim h
    | checkModel a1 =>
      cases item2 with
      | checkModel a2 =>
        obtain ⟨rfl, hRest⟩ := h
        dsimp only
        cases (loadModelAdviceStore s rt a1 st asmSet).ok with
        | false => rfl
        | true =>
          exact collectStoreFuel_eq_of_workItemsEqModOwned fuel
            (workItemsEqModOwned_listAppend ownedSet _ hRest)
      | enter _ _ _ | exit _ _ => exact False.elim h
    | enter a1 e1 f1 =>
      cases item2 with
      | enter a2 e2 f2 =>
        obtain ⟨rfl, rfl, hEnf, hRest⟩ := h
        dsimp only
        have hBodyEq :
            (match addrSetContains st.orderSet a1 || addrSetContains visiting a1 with
             | true => collectStoreFuel s rt false strictOwned asmSet ownedSet fuel rest1 visiting st
             | false =>
               match (match constTrieLookup st.consts a1 with
                 | some existing =>
                   some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
                 | none =>
                   match s.readConst a1 with
                   | none => none
                   | some cBytes =>
                     match parseWConstantWithRefs cBytes with
                     | none => none
                     | some pc => some (pc, false)) with
               | none => none
               | some (pc, alreadyCached) =>
                 let step := collectOwnedNodeStore s rt false asmSet ownedSet a1 pc alreadyCached
                   (strictOwned && addrSetContains ownedSet a1) st rest1
                 match step.ok with
                 | false => none
                 | true => collectStoreFuel s rt false strictOwned asmSet ownedSet fuel step.nextTodo (addrSetInsert visiting a1) step.st) =
            (match addrSetContains st.orderSet a1 || addrSetContains visiting a1 with
             | true => collectStoreFuel s rt false strictOwned asmSet ownedSet fuel rest2 visiting st
             | false =>
               match (match constTrieLookup st.consts a1 with
                 | some existing =>
                   some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
                 | none =>
                   match s.readConst a1 with
                   | none => none
                   | some cBytes =>
                     match parseWConstantWithRefs cBytes with
                     | none => none
                     | some pc => some (pc, false)) with
               | none => none
               | some (pc, alreadyCached) =>
                 let step := collectOwnedNodeStore s rt false asmSet ownedSet a1 pc alreadyCached
                   (strictOwned && addrSetContains ownedSet a1) st rest2
                 match step.ok with
                 | false => none
                 | true => collectStoreFuel s rt false strictOwned asmSet ownedSet fuel step.nextTodo (addrSetInsert visiting a1) step.st) := by
          cases addrSetContains st.orderSet a1 || addrSetContains visiting a1 with
          | true => exact collectStoreFuel_eq_of_workItemsEqModOwned fuel hRest
          | false =>
            dsimp only
            cases (match constTrieLookup st.consts a1 with
              | some existing =>
                some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
              | none =>
                match s.readConst a1 with
                | none => none
                | some cBytes =>
                  match parseWConstantWithRefs cBytes with
                  | none => none
                  | some pc => some (pc, false)) with
            | none => rfl
            | some pair =>
              obtain ⟨pc, alreadyCached⟩ := pair
              dsimp only
              obtain ⟨hOk, hSt, hNext⟩ :=
                collectOwnedNodeStore_nextTodo_eqModOwned (s := s) (rt := rt)
                  (useAssumed := false) (asmSet := asmSet) (ownedSet := ownedSet)
                  (addr := a1) (pc := pc) (alreadyCached := alreadyCached)
                  (childEnforce := strictOwned && addrSetContains ownedSet a1) (st := st) hRest
              rw [hOk]
              cases (collectOwnedNodeStore s rt false asmSet ownedSet a1 pc alreadyCached
                  (strictOwned && addrSetContains ownedSet a1) st rest2).ok with
              | false => rfl
              | true =>
                rw [hSt]
                exact collectStoreFuel_eq_of_workItemsEqModOwned fuel hNext
        cases e1 <;> cases e2
        · exact hBodyEq
        · rcases hEnf with hF | hO
          · exact nomatch hF
          · dsimp only
            cases addrSetContains asmSet a1
            · dsimp only; simp only [hO, Bool.true_or] at hBodyEq ⊢; exact hBodyEq
            · exact hBodyEq
        · rcases hEnf with hF | hO
          · exact nomatch hF
          · dsimp only
            cases addrSetContains asmSet a1
            · dsimp only; simp only [hO, Bool.true_or] at hBodyEq ⊢; exact hBodyEq
            · exact hBodyEq
        · dsimp only
          cases addrSetContains asmSet a1 with
          | true => exact hBodyEq
          | false =>
            dsimp only
            cases addrSetContains ownedSet a1 || addrSetContains st.adviceSet a1 with
            | false => rfl
            | true => exact hBodyEq
      | exit _ _ | checkModel _ => exact False.elim h

/-- `W1 S9` equivalence: when every root in `roots` belongs to `ownedSet`, starting self-contained
`collectStoreFuel` with `mkWorkItems false roots` is identical to `mkWorkItems true roots`. -/
theorem collectStoreFuel_mkWorkItems_eq_of_owned
    {s : Store} {rt : WRoleTable} {strictOwned : Bool}
    {asmSet ownedSet : AddrNatTrie} {fuel : Nat} {roots : List DigestWords}
    {visiting : AddrNatTrie} {st : LoadedEnv}
    (hAllOwned : ∀ a ∈ roots, addrSetContains ownedSet a = true) :
    collectStoreFuel s rt false strictOwned asmSet ownedSet fuel
      (mkWorkItems false roots) visiting st =
    collectStoreFuel s rt false strictOwned asmSet ownedSet fuel
      (mkWorkItems true roots) visiting st :=
  collectStoreFuel_eq_of_workItemsEqModOwned fuel (mkWorkItems_eqModOwned hAllOwned)

/-- Address `d` appears in the channel-7 advice list of some modeled block in `s`. -/
def IsModelAdviceAddr (s : Store) (d : DigestWords) : Prop :=
  ∃ blk payload, s.readAdvice blk = some payload ∧ d ∈ (parseModelPayloadHead payload).advice

private def AdviceSetSound (s : Store) (adv : AddrNatTrie) : Prop :=
  ∀ d, addrSetContains adv d = true → IsModelAdviceAddr s d

private def ConstsExactFromStore (s : Store) (consts : ConstTrie) : Prop :=
  ∀ a lc, constTrieLookup consts a = some lc →
    ∃ raw pc, s.readConst a = some raw ∧ parseWConstantWithRefs raw = some pc ∧
      lc.c = pc.c ∧ lc.usedRefs = pc.usedRefs ∧ lc.refsExact = true

/-- `W1 S9`: every `constOwnerDeps` and every resolved `usedRefs.constRefs` of `a` lies inside
`ownedSet ∪ { d | IsModelAdviceAddr s d }`. -/
def NodeRefsContained (s : Store) (ownedSet : AddrNatTrie) (a : DigestWords) : Prop :=
  ∃ raw pc cDeps,
    s.readConst a = some raw ∧
    parseWConstantWithRefs raw = some pc ∧
    resolveRefAddrsTree (buildIdxDigestTree pc.c.refs) pc.usedRefs.constRefs = some cDeps ∧
    (∀ d ∈ constOwnerDeps pc.c.info,
      addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d) ∧
    (∀ d ∈ cDeps,
      addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d)

private theorem parseWConstantWithRefs_refsExact {raw : ByteList} {pc : ParsedWConst}
    (h : parseWConstantWithRefs raw = some pc) : pc.refsExact = true := by
  unfold parseWConstantWithRefs at h
  repeat any_goals (first | split at h | (dsimp only at h; split at h))
  all_goals cases h
  rfl

private theorem mem_listAppendWorkItem_s9 {xs ys : List WorkItem} {x : WorkItem} :
    x ∈ listAppendWorkItem xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [listAppendWorkItem]
  | cons hd tl ih => simp only [listAppendWorkItem, List.mem_cons, ih, or_assoc]

private theorem mem_mkWorkItems_enter_s9 {enf : Bool} {xs : List DigestWords} {d : DigestWords}
    (hd : d ∈ xs) :
    WorkItem.enter d enf false ∈ mkWorkItems enf xs := by
  induction xs with
  | nil => exact nomatch hd
  | cons a rest ih =>
    rcases List.mem_cons.mp hd with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

private theorem not_exit_mem_mkWorkItems_s9 (enf : Bool) :
    ∀ (xs : List DigestWords) (a : DigestWords) (b : Bool),
      WorkItem.exit a b ∉ mkWorkItems enf xs
  | [], _, _, h => nomatch h
  | _ :: rest, a, b, h => by
    rcases List.mem_cons.mp h with hEq | ht
    · exact nomatch hEq
    · exact not_exit_mem_mkWorkItems_s9 enf rest a b ht

private theorem mem_listRevAppendDigestWords_s9 (xs acc : List DigestWords) (a : DigestWords) :
    a ∈ listRevAppendDigestWords xs acc ↔ a ∈ xs ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevAppendDigestWords]
  | cons x rest ih =>
    simp only [listRevAppendDigestWords, ih, List.mem_cons]
    tauto

private theorem mem_listReverseDigestWords_s9 {xs : List DigestWords} {a : DigestWords} :
    a ∈ listReverseDigestWords xs ↔ a ∈ xs := by
  unfold listReverseDigestWords
  rw [mem_listRevAppendDigestWords_s9]
  simp

private theorem addrSetContains_insertList_mem_s9 :
    ∀ (t : AddrNatTrie) (xs : List DigestWords) (d : DigestWords),
      addrSetContains (addrSetInsertList t xs) d = true →
      d ∈ xs ∨ addrSetContains t d = true
  | t, [], d, h => Or.inr h
  | t, x :: rest, d, h => by
    rcases addrSetContains_insertList_mem_s9 (addrSetInsert t x) rest d h with hIn | hPrev
    · exact Or.inl (List.mem_cons_of_mem x hIn)
    · rcases VerifySemantics.addrSetContains_insert_mem t d x hPrev with rfl | hOld
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hOld

private theorem constsExactFromStore_recordLoadedConst {s : Store} {st : LoadedEnv}
    {lc : LoadedConst} {raw : ByteList} {pc : ParsedWConst}
    (hEx : ConstsExactFromStore s st.consts)
    (hRead : s.readConst lc.addr = some raw)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hC : lc.c = pc.c) (hRefs : lc.usedRefs = pc.usedRefs) (hExact : lc.refsExact = true) :
    ConstsExactFromStore s (recordLoadedConst lc st).consts := by
  intro a lc' hlk
  unfold recordLoadedConst at hlk
  dsimp only at hlk
  cases hPrev : constTrieLookup st.consts lc.addr with
  | some _ =>
    rw [hPrev] at hlk
    exact hEx a lc' hlk
  | none =>
    rw [hPrev] at hlk; dsimp only at hlk
    rcases VerifySemantics.constTrieLookup_insert_mem st.consts a lc.addr lc hlk with ⟨hA, hLC⟩ | hOld
    · subst hA; subst hLC
      exact ⟨raw, pc, hRead, hParse, hC, hRefs, hExact⟩
    · exact hEx a lc' hOld

private theorem recordLoadedConst_adviceSet (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).adviceSet = st.adviceSet := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

private theorem recordLoadedConst_order (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).order = st.order := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

private theorem loadOneEvConstStore_exact_and_adv {s : Store} {rt : WRoleTable}
    {addr : DigestWords} {st : LoadedEnv}
    (hEx : ConstsExactFromStore s st.consts)
    (hOk : (loadOneEvConstStore s rt addr st).ok = true) :
    ConstsExactFromStore s (loadOneEvConstStore s rt addr st).st.consts ∧
    (loadOneEvConstStore s rt addr st).st.adviceSet = st.adviceSet ∧
    (loadOneEvConstStore s rt addr st).st.order = st.order := by
  have hCont : ∀ (pc : ParsedWConst) (alreadyCached : Bool),
      (alreadyCached = false →
        ∃ raw, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc) →
      (match wConstIsUnsafe pc.c with
       | true => ({ ok := false, st := st, childDeps := [] } : EvProofLoad)
       | false =>
         let refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c
         let refsTree := buildIdxDigestTree pc.c.refs
         match resolveRefAddrsTree refsTree refInfo.constRefs with
         | none => { ok := false, st := st, childDeps := [] }
         | some cDeps =>
           match resolveRefAddrsTree refsTree refInfo.blobRefs with
           | none => { ok := false, st := st, childDeps := [] }
           | some bDeps =>
             match loadBlobsStore s bDeps st.blobs with
             | none => { ok := false, st := st, childDeps := [] }
             | some blobs' =>
               let st1 : LoadedEnv :=
                 match alreadyCached with
                 | true => { st with blobs := blobs' }
                 | false =>
                   let hintTag := constHintTagStore s addr pc.c.info
                   recordLoadedConst
                     { addr, c := pc.c, hintTag, usedRefs := refInfo, refsExact := true }
                     { st with blobs := blobs' }
               let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
               let baseDeps := listAppendDigestWords cDeps litDeps
               match pc.c.info with
               | .dPrj _ blk =>
                 let blkOpt : Option (ParsedWConst × Bool) :=
                   match constTrieLookup st1.consts blk with
                   | some existing =>
                     some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
                   | none =>
                     match s.readConst blk with
                     | none => none
                     | some blkBytes =>
                       match parseWConstantWithRefs blkBytes with
                       | none => none
                       | some bpc => some (bpc, false)
                 match blkOpt with
                 | none => { ok := false, st := st1, childDeps := [] }
                 | some (bpc, blkCached) =>
                   let bc := bpc.c
                   match wConstIsUnsafe bc with
                   | true => { ok := false, st := st1, childDeps := [] }
                   | false =>
                     let bRefInfo := match bpc.refsExact with
                       | true => bpc.usedRefs | false => usedRefIdxsOfWConst bc
                     let bRefsTree := buildIdxDigestTree bc.refs
                     match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                     | none => { ok := false, st := st1, childDeps := [] }
                     | some bcDeps =>
                       match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                       | none => { ok := false, st := st1, childDeps := [] }
                       | some bbDeps =>
                         match loadBlobsStore s bbDeps st1.blobs with
                         | none => { ok := false, st := st1, childDeps := [] }
                         | some blobs2 =>
                           let st2 : LoadedEnv :=
                             match blkCached with
                             | true => { st1 with blobs := blobs2 }
                             | false =>
                               recordLoadedConst
                                 { addr := blk, c := bc, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                                 { st1 with blobs := blobs2 }
                           let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                           { ok := true, st := st2,
                             childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
               | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
                 { ok := true, st := st1, childDeps := baseDeps }).ok = true →
      let res := match wConstIsUnsafe pc.c with
       | true => ({ ok := false, st := st, childDeps := [] } : EvProofLoad)
       | false =>
         let refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c
         let refsTree := buildIdxDigestTree pc.c.refs
         match resolveRefAddrsTree refsTree refInfo.constRefs with
         | none => { ok := false, st := st, childDeps := [] }
         | some cDeps =>
           match resolveRefAddrsTree refsTree refInfo.blobRefs with
           | none => { ok := false, st := st, childDeps := [] }
           | some bDeps =>
             match loadBlobsStore s bDeps st.blobs with
             | none => { ok := false, st := st, childDeps := [] }
             | some blobs' =>
               let st1 : LoadedEnv :=
                 match alreadyCached with
                 | true => { st with blobs := blobs' }
                 | false =>
                   let hintTag := constHintTagStore s addr pc.c.info
                   recordLoadedConst
                     { addr, c := pc.c, hintTag, usedRefs := refInfo, refsExact := true }
                     { st with blobs := blobs' }
               let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
               let baseDeps := listAppendDigestWords cDeps litDeps
               match pc.c.info with
               | .dPrj _ blk =>
                 let blkOpt : Option (ParsedWConst × Bool) :=
                   match constTrieLookup st1.consts blk with
                   | some existing =>
                     some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
                   | none =>
                     match s.readConst blk with
                     | none => none
                     | some blkBytes =>
                       match parseWConstantWithRefs blkBytes with
                       | none => none
                       | some bpc => some (bpc, false)
                 match blkOpt with
                 | none => { ok := false, st := st1, childDeps := [] }
                 | some (bpc, blkCached) =>
                   let bc := bpc.c
                   match wConstIsUnsafe bc with
                   | true => { ok := false, st := st1, childDeps := [] }
                   | false =>
                     let bRefInfo := match bpc.refsExact with
                       | true => bpc.usedRefs | false => usedRefIdxsOfWConst bc
                     let bRefsTree := buildIdxDigestTree bc.refs
                     match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                     | none => { ok := false, st := st1, childDeps := [] }
                     | some bcDeps =>
                       match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                       | none => { ok := false, st := st1, childDeps := [] }
                       | some bbDeps =>
                         match loadBlobsStore s bbDeps st1.blobs with
                         | none => { ok := false, st := st1, childDeps := [] }
                         | some blobs2 =>
                           let st2 : LoadedEnv :=
                             match blkCached with
                             | true => { st1 with blobs := blobs2 }
                             | false =>
                               recordLoadedConst
                                 { addr := blk, c := bc, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                                 { st1 with blobs := blobs2 }
                           let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                           { ok := true, st := st2,
                             childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
               | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
                 { ok := true, st := st1, childDeps := baseDeps }
      ConstsExactFromStore s res.st.consts ∧ res.st.adviceSet = st.adviceSet ∧ res.st.order = st.order := by
    intro pc alreadyCached hPc hK
    dsimp only
    cases hu : wConstIsUnsafe pc.c with
    | true => rw [hu] at hK; exact nomatch hK
    | false =>
      rw [hu] at hK; dsimp only at hK ⊢
      cases hcD : resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
          (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).constRefs with
      | none => rw [hcD] at hK; exact nomatch hK
      | some cDeps =>
        rw [hcD] at hK; dsimp only at hK ⊢
        cases hbD : resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).blobRefs with
        | none => rw [hbD] at hK; exact nomatch hK
        | some bDeps =>
          rw [hbD] at hK; dsimp only at hK ⊢
          cases hBl : loadBlobsStore s bDeps st.blobs with
          | none => rw [hBl] at hK; exact nomatch hK
          | some blobs' =>
            rw [hBl] at hK; dsimp only at hK ⊢
            have hStepSt1 : ∀ (st1 : LoadedEnv),
                ConstsExactFromStore s st1.consts → st1.adviceSet = st.adviceSet → st1.order = st.order →
                (match pc.c.info with
                 | .dPrj _ blk =>
                   match (match constTrieLookup st1.consts blk with
                     | some existing =>
                       some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
                     | none =>
                       match s.readConst blk with
                       | none => none
                       | some blkBytes =>
                         match parseWConstantWithRefs blkBytes with
                         | none => none
                         | some bpc => some (bpc, false)) with
                   | none => ({ ok := false, st := st1, childDeps := [] } : EvProofLoad)
                   | some (bpc, blkCached) =>
                     match wConstIsUnsafe bpc.c with
                     | true => { ok := false, st := st1, childDeps := [] }
                     | false =>
                       let bRefInfo := match bpc.refsExact with
                         | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c
                       let bRefsTree := buildIdxDigestTree bpc.c.refs
                       match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                       | none => { ok := false, st := st1, childDeps := [] }
                       | some bcDeps =>
                         match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                         | none => { ok := false, st := st1, childDeps := [] }
                         | some bbDeps =>
                           match loadBlobsStore s bbDeps st1.blobs with
                           | none => { ok := false, st := st1, childDeps := [] }
                           | some blobs2 =>
                             let st2 : LoadedEnv :=
                               match blkCached with
                               | true => { st1 with blobs := blobs2 }
                               | false =>
                                 recordLoadedConst
                                   { addr := blk, c := bpc.c, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                                   { st1 with blobs := blobs2 }
                             let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                             { ok := true, st := st2,
                               childDeps := listAppendDigestWords
                                 (listAppendDigestWords cDeps (implicitDepsForConst rt addr
                                   (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasNatLit
                                   (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasStrLit))
                                 (listAppendDigestWords bcDeps bLitDeps) }
                 | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
                   { ok := true, st := st1, childDeps := listAppendDigestWords cDeps (implicitDepsForConst rt addr
                       (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasNatLit
                       (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasStrLit) }).ok = true →
                let r1 := match pc.c.info with
                 | .dPrj _ blk =>
                   match (match constTrieLookup st1.consts blk with
                     | some existing =>
                       some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
                     | none =>
                       match s.readConst blk with
                       | none => none
                       | some blkBytes =>
                         match parseWConstantWithRefs blkBytes with
                         | none => none
                         | some bpc => some (bpc, false)) with
                   | none => ({ ok := false, st := st1, childDeps := [] } : EvProofLoad)
                   | some (bpc, blkCached) =>
                     match wConstIsUnsafe bpc.c with
                     | true => { ok := false, st := st1, childDeps := [] }
                     | false =>
                       let bRefInfo := match bpc.refsExact with
                         | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c
                       let bRefsTree := buildIdxDigestTree bpc.c.refs
                       match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                       | none => { ok := false, st := st1, childDeps := [] }
                       | some bcDeps =>
                         match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                         | none => { ok := false, st := st1, childDeps := [] }
                         | some bbDeps =>
                           match loadBlobsStore s bbDeps st1.blobs with
                           | none => { ok := false, st := st1, childDeps := [] }
                           | some blobs2 =>
                             let st2 : LoadedEnv :=
                               match blkCached with
                               | true => { st1 with blobs := blobs2 }
                               | false =>
                                 recordLoadedConst
                                   { addr := blk, c := bpc.c, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                                   { st1 with blobs := blobs2 }
                             let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                             { ok := true, st := st2,
                               childDeps := listAppendDigestWords
                                 (listAppendDigestWords cDeps (implicitDepsForConst rt addr
                                   (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasNatLit
                                   (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasStrLit))
                                 (listAppendDigestWords bcDeps bLitDeps) }
                 | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
                   { ok := true, st := st1, childDeps := listAppendDigestWords cDeps (implicitDepsForConst rt addr
                       (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasNatLit
                       (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).hasStrLit) }
                ConstsExactFromStore s r1.st.consts ∧ r1.st.adviceSet = st.adviceSet ∧ r1.st.order = st.order := by
              intro st1 hEx1 hAdv1 hOrd1 hK1
              dsimp only
              cases hci : pc.c.info with
              | dPrj _ blk =>
                rw [hci] at hK1; dsimp only at hK1 ⊢
                cases hlkB : constTrieLookup st1.consts blk with
                | some existing =>
                  rw [hlkB] at hK1; dsimp only at hK1 ⊢
                  repeat any_goals split at hK1
                  all_goals (dsimp only at hK1 ⊢; first | contradiction | exact ⟨hEx1, hAdv1, hOrd1⟩)
                | none =>
                  rw [hlkB] at hK1; dsimp only at hK1 ⊢
                  cases hrcB : s.readConst blk with
                  | none => rw [hrcB] at hK1; exact nomatch hK1
                  | some blkBytes =>
                    rw [hrcB] at hK1; dsimp only at hK1 ⊢
                    cases hpB : parseWConstantWithRefs blkBytes with
                    | none => rw [hpB] at hK1; exact nomatch hK1
                    | some bpc =>
                      rw [hpB] at hK1; dsimp only at hK1 ⊢
                      have hpeB := parseWConstantWithRefs_refsExact hpB
                      rw [hpeB] at hK1 ⊢; dsimp only at hK1 ⊢
                      repeat any_goals split at hK1
                      all_goals
                        dsimp only at hK1 ⊢
                        first
                        | contradiction
                        | exact ⟨constsExactFromStore_recordLoadedConst hEx1 hrcB hpB rfl rfl rfl,
                            (recordLoadedConst_adviceSet _ _).trans hAdv1,
                            (recordLoadedConst_order _ _).trans hOrd1⟩
              | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | muts _ =>
                exact ⟨hEx1, hAdv1, hOrd1⟩
            cases alreadyCached with
            | true =>
              dsimp only at hK ⊢
              exact hStepSt1 { st with blobs := blobs' } hEx rfl rfl hK
            | false =>
              dsimp only at hK ⊢
              obtain ⟨raw, hrc, hp⟩ := hPc rfl
              have hpe := parseWConstantWithRefs_refsExact hp
              have hEx1 : ConstsExactFromStore s (recordLoadedConst
                  { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                    usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
                    refsExact := true } { st with blobs := blobs' }).consts := by
                rw [hpe]; dsimp only
                exact constsExactFromStore_recordLoadedConst hEx hrc hp rfl rfl rfl
              exact hStepSt1 _ hEx1 (recordLoadedConst_adviceSet _ _) (recordLoadedConst_order _ _) hK
  unfold loadOneEvConstStore at hOk ⊢
  dsimp only at hOk ⊢
  cases hlk : constTrieLookup st.consts addr with
  | some existing =>
    rw [hlk] at hOk; dsimp only at hOk ⊢
    exact hCont { c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } true (fun hF => nomatch hF) hOk
  | none =>
    rw [hlk] at hOk; dsimp only at hOk ⊢
    cases hrc : s.readConst addr with
    | none => rw [hrc] at hOk; exact nomatch hOk
    | some cBytes =>
      rw [hrc] at hOk; dsimp only at hOk ⊢
      cases hp : parseWConstantWithRefs cBytes with
      | none => rw [hp] at hOk; exact nomatch hOk
      | some pc =>
        rw [hp] at hOk; dsimp only at hOk ⊢
        exact hCont pc false (fun _ => ⟨cBytes, hrc, hp⟩) hOk

private theorem loadEvProofsStore_exact_and_adv {s : Store} {rt : WRoleTable} :
    ∀ (addrs : List DigestWords) {st : LoadedEnv},
      ConstsExactFromStore s st.consts →
      (loadEvProofsStore s rt addrs st).ok = true →
      ConstsExactFromStore s (loadEvProofsStore s rt addrs st).st.consts ∧
      (loadEvProofsStore s rt addrs st).st.adviceSet = st.adviceSet ∧
      (loadEvProofsStore s rt addrs st).st.order = st.order
  | [], _, hEx, _ => ⟨hEx, rfl, rfl⟩
  | a :: rest, st, hEx, hOk => by
    unfold loadEvProofsStore at hOk ⊢
    dsimp only at hOk ⊢
    cases h1 : (loadOneEvConstStore s rt a st).ok with
    | false => rw [h1] at hOk; exact nomatch hOk
    | true =>
      rw [h1] at hOk; dsimp only at hOk ⊢
      obtain ⟨hEx1, hAdv1, hOrd1⟩ := loadOneEvConstStore_exact_and_adv hEx h1
      cases h2 : (loadEvProofsStore s rt rest (loadOneEvConstStore s rt a st).st).ok with
      | false => rw [h2] at hOk; exact nomatch hOk
      | true =>
        rw [h2] at hOk; dsimp only at hOk ⊢
        obtain ⟨hEx2, hAdv2, hOrd2⟩ := loadEvProofsStore_exact_and_adv rest hEx1 h2
        exact ⟨hEx2, hAdv2.trans hAdv1, hOrd2.trans hOrd1⟩

private theorem loadModelAdviceStore_exact_and_adv {s : Store} {rt : WRoleTable}
    {blockAddr : DigestWords} {st : LoadedEnv}
    (hEx : ConstsExactFromStore s st.consts)
    (hAdv : AdviceSetSound s st.adviceSet)
    (hOk : (loadModelAdviceStore s rt blockAddr st .empty).ok = true) :
    ConstsExactFromStore s (loadModelAdviceStore s rt blockAddr st .empty).st.consts ∧
    AdviceSetSound s (loadModelAdviceStore s rt blockAddr st .empty).st.adviceSet ∧
    (loadModelAdviceStore s rt blockAddr st .empty).st.order = st.order ∧
    (∀ a b, WorkItem.exit a b ∉ (loadModelAdviceStore s rt blockAddr st .empty).nextWork) := by
  unfold loadModelAdviceStore at hOk ⊢
  cases hlk : constTrieLookup st.consts blockAddr with
  | none => rw [hlk] at hOk; exact nomatch hOk
  | some lc =>
    rw [hlk] at hOk; dsimp only at hOk ⊢
    cases hi : lc.c.info with
    | muts ms =>
      rw [hi] at hOk; dsimp only at hOk ⊢
      cases hbm : blockIsModeled blake3PureWords st blockAddr lc.c ms with
      | none => rw [hbm] at hOk; exact nomatch hOk
      | some bm =>
        rw [hbm] at hOk
        cases bm with
        | false => exact ⟨hEx, hAdv, rfl, fun _ _ hm => nomatch hm⟩
        | true =>
          cases hnd : (wMutConstsNoDefn ms && !mutsHasRecr ms) with
          | false => rw [hnd] at hOk; exact nomatch hOk
          | true =>
            rw [hnd] at hOk; dsimp only at hOk ⊢
            cases hReadAdv : s.readAdvice blockAddr with
            | none => rw [hReadAdv] at hOk; exact nomatch hOk
            | some payloadBytes =>
              rw [hReadAdv] at hOk
              cases payloadBytes with
              | nil => exact nomatch hOk
              | cons b0 brest =>
                dsimp only at hOk ⊢
                set payload : ByteList := .cons b0 brest
                set pHead := parseModelPayloadHead payload
                cases hph : pHead.ok with
                | false => rw [hph] at hOk; exact nomatch hOk
                | true =>
                  rw [hph] at hOk; dsimp only at hOk ⊢
                  have hFinish : ∀ (recC : WConstant) (st1 : LoadedEnv) (recDeps : List DigestWords),
                      ConstsExactFromStore s st1.consts → st1.adviceSet = st.adviceSet → st1.order = st.order →
                      (let blkRefsTree := buildIdxDigestTree lc.c.refs
                       match resolveRefAddrsTree blkRefsTree (constUsedRefsOf lc) with
                       | none => ({ ok := false, st := st, nextWork := [] } : ModelAdviceStep)
                       | some blkDeps =>
                         let allowed0 := addrSetInsertList (addrSetInsert
                           (insertBlockIndCtorProjs blake3PureWords blockAddr 0
                             (addrSetInsertList (addrSetInsert .empty blockAddr) blkDeps) ms)
                           pHead.recBlock) pHead.advice
                         match verifyModelWitnessesStore s rt blockAddr allowed0 st1.consts pHead.witnesses true with
                         | none => { ok := false, st := st, nextWork := [] }
                         | some _ =>
                           match findFirstIndc 0 ms with
                           | none => { ok := false, st := st, nextWork := [] }
                           | some (_, firstInd) =>
                             match collectRecBlockMeta rt blake3PureWords pHead.recBlock firstInd.lvls recC with
                             | none => { ok := false, st := st, nextWork := [] }
                             | some recMetas =>
                               let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                               let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                                 recMetas.length (sumModelRecRules recMetas) pHead.tail
                               match pTail.ok with
                               | false => { ok := false, st := st, nextWork := [] }
                               | true =>
                                 let curAdvSet := addrSetInsertList .empty pHead.advice
                                 match insertSimpleModels curAdvSet .empty blockAddr pHead.recBlock st1.modelKeys typeKeys pTail.typeModels with
                                 | none => { ok := false, st := st, nextWork := [] }
                                 | some mk1 =>
                                   match insertSimpleModels curAdvSet .empty blockAddr pHead.recBlock mk1 ctorKeys pTail.ctorModels with
                                   | none => { ok := false, st := st, nextWork := [] }
                                   | some mk2 =>
                                     match insertRecAndIotaModels curAdvSet .empty blockAddr pHead.recBlock mk2 firstInd.lvls recMetas pTail.recModels pTail.iotas with
                                     | none => { ok := false, st := st, nextWork := [] }
                                     | some mk3 =>
                                       match insertProjModelsIfPresent curAdvSet .empty blockAddr pHead.recBlock lc.c mk3 typeKeys ms pTail.tail with
                                       | none => { ok := false, st := st, nextWork := [] }
                                       | some mk4 =>
                                         let roleSafe := noRoleBoundInModelKeys mk4 rt.bound
                                         let st2 : LoadedEnv :=
                                           { st1 with
                                             adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                             modelKeys := match roleSafe with | true => mk4 | false => st1.modelKeys
                                             modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr pHead.recBlock }
                                         { ok := roleSafe, st := st2,
                                           nextWork := listAppendWorkItem (mkWorkItems false recDeps) (mkWorkItems false pHead.advice) }).ok = true →
                      let r :=
                       let blkRefsTree := buildIdxDigestTree lc.c.refs
                       match resolveRefAddrsTree blkRefsTree (constUsedRefsOf lc) with
                       | none => ({ ok := false, st := st, nextWork := [] } : ModelAdviceStep)
                       | some blkDeps =>
                         let allowed0 := addrSetInsertList (addrSetInsert
                           (insertBlockIndCtorProjs blake3PureWords blockAddr 0
                             (addrSetInsertList (addrSetInsert .empty blockAddr) blkDeps) ms)
                           pHead.recBlock) pHead.advice
                         match verifyModelWitnessesStore s rt blockAddr allowed0 st1.consts pHead.witnesses true with
                         | none => { ok := false, st := st, nextWork := [] }
                         | some _ =>
                           match findFirstIndc 0 ms with
                           | none => { ok := false, st := st, nextWork := [] }
                           | some (_, firstInd) =>
                             match collectRecBlockMeta rt blake3PureWords pHead.recBlock firstInd.lvls recC with
                             | none => { ok := false, st := st, nextWork := [] }
                             | some recMetas =>
                               let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                               let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                                 recMetas.length (sumModelRecRules recMetas) pHead.tail
                               match pTail.ok with
                               | false => { ok := false, st := st, nextWork := [] }
                               | true =>
                                 let curAdvSet := addrSetInsertList .empty pHead.advice
                                 match insertSimpleModels curAdvSet .empty blockAddr pHead.recBlock st1.modelKeys typeKeys pTail.typeModels with
                                 | none => { ok := false, st := st, nextWork := [] }
                                 | some mk1 =>
                                   match insertSimpleModels curAdvSet .empty blockAddr pHead.recBlock mk1 ctorKeys pTail.ctorModels with
                                   | none => { ok := false, st := st, nextWork := [] }
                                   | some mk2 =>
                                     match insertRecAndIotaModels curAdvSet .empty blockAddr pHead.recBlock mk2 firstInd.lvls recMetas pTail.recModels pTail.iotas with
                                     | none => { ok := false, st := st, nextWork := [] }
                                     | some mk3 =>
                                       match insertProjModelsIfPresent curAdvSet .empty blockAddr pHead.recBlock lc.c mk3 typeKeys ms pTail.tail with
                                       | none => { ok := false, st := st, nextWork := [] }
                                       | some mk4 =>
                                         let roleSafe := noRoleBoundInModelKeys mk4 rt.bound
                                         let st2 : LoadedEnv :=
                                           { st1 with
                                             adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                             modelKeys := match roleSafe with | true => mk4 | false => st1.modelKeys
                                             modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr pHead.recBlock }
                                         { ok := roleSafe, st := st2,
                                           nextWork := listAppendWorkItem (mkWorkItems false recDeps) (mkWorkItems false pHead.advice) }
                      ConstsExactFromStore s r.st.consts ∧ AdviceSetSound s r.st.adviceSet ∧ r.st.order = st.order ∧
                      (∀ a b, WorkItem.exit a b ∉ r.nextWork) := by
                    intro recC st1 recDeps hEx1 hAdv1 hOrd1 hK
                    dsimp only at hK ⊢
                    cases h1 : resolveRefAddrsTree (buildIdxDigestTree lc.c.refs) (constUsedRefsOf lc) with
                    | none => rw [h1] at hK; exact nomatch hK
                    | some blkDeps =>
                      rw [h1] at hK; dsimp only at hK ⊢
                      cases h2 : verifyModelWitnessesStore s rt blockAddr _ st1.consts pHead.witnesses true with
                      | none => rw [h2] at hK; exact nomatch hK
                      | some _ =>
                        rw [h2] at hK; dsimp only at hK ⊢
                        cases h3 : findFirstIndc 0 ms with
                        | none => rw [h3] at hK; exact nomatch hK
                        | some pFI =>
                          obtain ⟨_, firstInd⟩ := pFI
                          rw [h3] at hK; dsimp only at hK ⊢
                          cases h4 : collectRecBlockMeta rt blake3PureWords pHead.recBlock firstInd.lvls recC with
                          | none => rw [h4] at hK; exact nomatch hK
                          | some recMetas =>
                            rw [h4] at hK; dsimp only at hK ⊢
                            cases h5 : (parseModelPayloadTail _ _ recMetas.length (sumModelRecRules recMetas) pHead.tail).ok with
                            | false => rw [h5] at hK; exact nomatch hK
                            | true =>
                              rw [h5] at hK; dsimp only at hK ⊢
                              cases h6 : insertSimpleModels _ .empty blockAddr pHead.recBlock st1.modelKeys _ _ with
                              | none => rw [h6] at hK; exact nomatch hK
                              | some mk1 =>
                                rw [h6] at hK; dsimp only at hK ⊢
                                cases h7 : insertSimpleModels _ .empty blockAddr pHead.recBlock mk1 _ _ with
                                | none => rw [h7] at hK; exact nomatch hK
                                | some mk2 =>
                                  rw [h7] at hK; dsimp only at hK ⊢
                                  cases h8 : insertRecAndIotaModels _ .empty blockAddr pHead.recBlock mk2 firstInd.lvls recMetas _ _ with
                                  | none => rw [h8] at hK; exact nomatch hK
                                  | some mk3 =>
                                    rw [h8] at hK; dsimp only at hK ⊢
                                    cases h9 : insertProjModelsIfPresent _ .empty blockAddr pHead.recBlock lc.c mk3 _ ms _ with
                                    | none => rw [h9] at hK; exact nomatch hK
                                    | some mk4 =>
                                      rw [h9] at hK; dsimp only at hK ⊢
                                      refine ⟨hEx1, ?_, hOrd1, ?_⟩
                                      · intro d hd
                                        rcases addrSetContains_insertList_mem_s9 st1.adviceSet pHead.advice d hd with hIn | hOld
                                        · exact ⟨blockAddr, payload, hReadAdv, hIn⟩
                                        · rw [hAdv1] at hOld; exact hAdv d hOld
                                      · intro a b hm
                                        rcases mem_listAppendWorkItem_s9.mp hm with hm1 | hm2
                                        · exact not_exit_mem_mkWorkItems_s9 false _ a b hm1
                                        · exact not_exit_mem_mkWorkItems_s9 false _ a b hm2
                  cases hlkR : constTrieLookup st.consts pHead.recBlock with
                  | some existing =>
                    rw [hlkR] at hOk; dsimp only at hOk ⊢
                    obtain ⟨_, _, _, _, _, _, hExR⟩ := hEx pHead.recBlock existing hlkR
                    rw [hExR] at hOk ⊢; dsimp only at hOk ⊢
                    cases hRc : resolveRefAddrsTree (buildIdxDigestTree existing.c.refs) existing.usedRefs.constRefs with
                    | none => rw [hRc] at hOk; exact nomatch hOk
                    | some rcDeps =>
                      rw [hRc] at hOk; dsimp only at hOk ⊢
                      exact hFinish existing.c st _ hEx rfl rfl hOk
                  | none =>
                    rw [hlkR] at hOk; dsimp only at hOk ⊢
                    cases hrc : s.readConst pHead.recBlock with
                    | none => rw [hrc] at hOk; exact nomatch hOk
                    | some recBytes =>
                      rw [hrc] at hOk; dsimp only at hOk ⊢
                      cases hp : parseWConstantWithRefs recBytes with
                      | none => rw [hp] at hOk; exact nomatch hOk
                      | some recPC =>
                        rw [hp] at hOk; dsimp only at hOk ⊢
                        cases hu : wConstIsUnsafe recPC.c with
                        | true => rw [hu] at hOk; exact nomatch hOk
                        | false =>
                          rw [hu] at hOk; dsimp only at hOk ⊢
                          cases hRc : resolveRefAddrsTree (buildIdxDigestTree recPC.c.refs) recPC.usedRefs.constRefs with
                          | none => rw [hRc] at hOk; exact nomatch hOk
                          | some rcDeps =>
                            rw [hRc] at hOk; dsimp only at hOk ⊢
                            cases hRb : resolveRefAddrsTree (buildIdxDigestTree recPC.c.refs) recPC.usedRefs.blobRefs with
                            | none => rw [hRb] at hOk; exact nomatch hOk
                            | some rbDeps =>
                              rw [hRb] at hOk; dsimp only at hOk ⊢
                              cases hBl : loadBlobsStore s rbDeps st.blobs with
                              | none => rw [hBl] at hOk; exact nomatch hOk
                              | some blobs' =>
                                rw [hBl] at hOk; dsimp only at hOk ⊢
                                exact hFinish recPC.c _ _
                                  (constsExactFromStore_recordLoadedConst hEx hrc hp rfl rfl rfl)
                                  (recordLoadedConst_adviceSet _ _) (recordLoadedConst_order _ _) hOk
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      exact ⟨hEx, hAdv, rfl, fun _ _ hm => nomatch hm⟩

private theorem collectOwnedNodeStore_exact_and_todo
    {s : Store} {rt : WRoleTable} {useAssumed : Bool} {asmSet ownedSet : AddrNatTrie}
    {addr : DigestWords} {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hEx : ConstsExactFromStore s st.consts)
    (hAdv : AdviceSetSound s st.adviceSet)
    (hPc : ∃ raw pc0, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc0 ∧
      pc.c = pc0.c ∧ pc.usedRefs = pc0.usedRefs ∧ pc.refsExact = true)
    (hOk : (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st todo).ok = true) :
    let step := collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st todo
    ConstsExactFromStore s step.st.consts ∧
    AdviceSetSound s step.st.adviceSet ∧
    step.st.order = st.order ∧
    (∃ cDeps, resolveRefAddrsTree (buildIdxDigestTree pc.c.refs) pc.usedRefs.constRefs = some cDeps ∧
      (∀ d ∈ constOwnerDeps pc.c.info, WorkItem.enter d childEnforce false ∈ step.nextTodo) ∧
      (∀ d ∈ cDeps, WorkItem.enter d childEnforce false ∈ step.nextTodo)) ∧
    (∀ w ∈ todo, w ∈ step.nextTodo) ∧
    (∀ x b, WorkItem.exit x b ∈ step.nextTodo → (x = addr ∧ b = false) ∨ WorkItem.exit x b ∈ todo) := by
  obtain ⟨raw0, pc0, hRead0, hParse0, hC0, hUR0, hRE0⟩ := hPc
  dsimp only
  unfold collectOwnedNodeStore at hOk ⊢
  dsimp only at hOk ⊢
  rw [hRE0] at hOk ⊢; dsimp only at hOk ⊢
  cases hu : wConstIsUnsafe pc.c with
  | true => rw [hu] at hOk; exact nomatch hOk
  | false =>
    rw [hu] at hOk; dsimp only at hOk ⊢
    cases hcD : resolveRefAddrsTree (buildIdxDigestTree pc.c.refs) pc.usedRefs.constRefs with
    | none => rw [hcD] at hOk; exact nomatch hOk
    | some cDeps =>
      rw [hcD] at hOk; dsimp only at hOk ⊢
      cases hbD : resolveRefAddrsTree (buildIdxDigestTree pc.c.refs) pc.usedRefs.blobRefs with
      | none => rw [hbD] at hOk; exact nomatch hOk
      | some bDeps =>
        rw [hbD] at hOk; dsimp only at hOk ⊢
        cases hBl : loadBlobsStore s bDeps st.blobs with
        | none => rw [hBl] at hOk; exact nomatch hOk
        | some blobs' =>
          rw [hBl] at hOk; dsimp only at hOk ⊢
          have hFinish : ∀ (st1 : LoadedEnv),
              ConstsExactFromStore s st1.consts → AdviceSetSound s st1.adviceSet → st1.order = st.order →
              (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).ok = true →
              let evLoad := loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1
              let tailTodo : List WorkItem :=
                match (match pc.c.info with | .muts ms => mutsHasIndc ms | _ => false) with
                | true => WorkItem.checkModel addr :: WorkItem.exit addr false :: todo
                | false => WorkItem.exit addr false :: todo
              let nextTodo := listAppendWorkItem (mkWorkItems childEnforce (constOwnerDeps pc.c.info))
                (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                  (listAppendWorkItem (mkWorkItems false (implicitDepsForConst rt addr pc.usedRefs.hasNatLit pc.usedRefs.hasStrLit))
                    (listAppendWorkItem (mkWorkItems false evLoad.childDeps) tailTodo)))
              ConstsExactFromStore s evLoad.st.consts ∧ AdviceSetSound s evLoad.st.adviceSet ∧ evLoad.st.order = st.order ∧
              (∃ cDeps', some cDeps = some cDeps' ∧
                (∀ d ∈ constOwnerDeps pc.c.info, WorkItem.enter d childEnforce false ∈ nextTodo) ∧
                (∀ d ∈ cDeps', WorkItem.enter d childEnforce false ∈ nextTodo)) ∧
              (∀ w ∈ todo, w ∈ nextTodo) ∧
              (∀ x b, WorkItem.exit x b ∈ nextTodo → (x = addr ∧ b = false) ∨ WorkItem.exit x b ∈ todo) := by
            intro st1 hEx1 hAdv1 hOrd1 hev
            obtain ⟨hExEv, hAdvEv, hOrdEv⟩ := loadEvProofsStore_exact_and_adv _ hEx1 hev
            refine ⟨hExEv, fun x hx => hAdv1 x (hAdvEv ▸ hx), hOrdEv.trans hOrd1,
              ⟨cDeps, rfl,
                fun d hd => mem_listAppendWorkItem_s9.mpr (Or.inl (mem_mkWorkItems_enter_s9 hd)),
                fun d hd => mem_listAppendWorkItem_s9.mpr (Or.inr
                  (mem_listAppendWorkItem_s9.mpr (Or.inl (mem_mkWorkItems_enter_s9 hd))))⟩,
              fun w hw => ?_, fun x b hx => ?_⟩
            · refine mem_listAppendWorkItem_s9.mpr (Or.inr
                (mem_listAppendWorkItem_s9.mpr (Or.inr
                  (mem_listAppendWorkItem_s9.mpr (Or.inr
                    (mem_listAppendWorkItem_s9.mpr (Or.inr ?_)))))))
              cases (match pc.c.info with | .muts ms => mutsHasIndc ms | _ => false) with
              | true => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
              | false => exact List.mem_cons_of_mem _ hw
            · rcases mem_listAppendWorkItem_s9.mp hx with h1 | h2345
              · exact False.elim (not_exit_mem_mkWorkItems_s9 _ _ x b h1)
              · rcases mem_listAppendWorkItem_s9.mp h2345 with h2 | h345
                · exact False.elim (not_exit_mem_mkWorkItems_s9 _ _ x b h2)
                · rcases mem_listAppendWorkItem_s9.mp h345 with h3 | h45
                  · exact False.elim (not_exit_mem_mkWorkItems_s9 _ _ x b h3)
                  · rcases mem_listAppendWorkItem_s9.mp h45 with h4 | h5
                    · exact False.elim (not_exit_mem_mkWorkItems_s9 _ _ x b h4)
                    · cases hMI : (match pc.c.info with | .muts ms => mutsHasIndc ms | _ => false) with
                      | true =>
                        rw [hMI] at h5; dsimp only at h5
                        rcases List.mem_cons.mp h5 with hEq1 | h5'
                        · exact nomatch hEq1
                        · rcases List.mem_cons.mp h5' with hEq2 | hOld
                          · cases hEq2; exact Or.inl ⟨rfl, rfl⟩
                          · exact Or.inr hOld
                      | false =>
                        rw [hMI] at h5; dsimp only at h5
                        rcases List.mem_cons.mp h5 with hEq2 | hOld
                        · cases hEq2; exact Or.inl ⟨rfl, rfl⟩
                        · exact Or.inr hOld
          cases alreadyCached with
          | true =>
            dsimp only at hOk ⊢
            cases hev : (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) { st with blobs := blobs' }).ok with
            | false => rw [hev] at hOk; exact nomatch hOk
            | true =>
              rw [hev] at hOk; dsimp only at hOk ⊢
              exact hFinish { st with blobs := blobs' } hEx hAdv rfl hev
          | false =>
            dsimp only at hOk ⊢
            set st1 : LoadedEnv := recordLoadedConst
              { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                usedRefs := pc.usedRefs, refsExact := true } { st with blobs := blobs' }
            cases hev : (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).ok with
            | false => rw [hev] at hOk; exact nomatch hOk
            | true =>
              rw [hev] at hOk; dsimp only at hOk ⊢
              exact hFinish st1
                (constsExactFromStore_recordLoadedConst hEx hRead0 hParse0 hC0 hUR0 rfl)
                (fun x hx => by dsimp only [st1] at hx; rw [recordLoadedConst_adviceSet] at hx; exact hAdv x hx)
                (recordLoadedConst_order _ _) hev

/-- `W1 S9` Lemma 1: in a strict-owned self-contained collector run (`useAssumed = false`,
`strictOwned = true`, `asmSet = .empty`), every enforced work item `.enter d true f ∈ todo`
satisfies `addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d`. -/
private theorem collectStoreFuel_strictOwned_todo_contained
    {s : Store} {rt : WRoleTable} {ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {todo : List WorkItem} {visiting : AddrNatTrie} {st st' : LoadedEnv},
      ConstsExactFromStore s st.consts →
      AdviceSetSound s st.adviceSet →
      collectStoreFuel s rt false true .empty ownedSet fuel todo visiting st = some st' →
      ∀ d f, WorkItem.enter d true f ∈ todo →
        addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d
  | 0, _, _, _, _, _, _, h, _, _, _ => nomatch h
  | _ + 1, [], _, _, _, _, _, _, _, _, hm => nomatch hm
  | fuel + 1, item :: todo, visiting, st, st', hEx, hAdv, h, d, f, hm => by
    unfold collectStoreFuel at h
    cases item with
    | exit addr isAssumed =>
      dsimp only at h
      rcases List.mem_cons.mp hm with hEq | hTail
      · exact nomatch hEq
      · cases hord : addrSetContains st.orderSet addr with
        | true =>
          rw [hord] at h; dsimp only at h
          exact collectStoreFuel_strictOwned_todo_contained fuel hEx hAdv h d f hTail
        | false =>
          rw [hord] at h; dsimp only at h
          cases isAssumed with
          | true =>
            dsimp only at h
            let stNext : LoadedEnv := { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order, assumedSet := addrSetInsert st.assumedSet addr }
            exact collectStoreFuel_strictOwned_todo_contained fuel (st := stNext) hEx hAdv h d f hTail
          | false =>
            dsimp only at h
            let stNext : LoadedEnv := { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order }
            exact collectStoreFuel_strictOwned_todo_contained fuel (st := stNext) hEx hAdv h d f hTail
    | checkModel addr =>
      dsimp only at h
      rcases List.mem_cons.mp hm with hEq | hTail
      · exact nomatch hEq
      · cases hok : (loadModelAdviceStore s rt addr st .empty).ok with
        | false => rw [hok] at h; exact nomatch h
        | true =>
          rw [hok] at h; dsimp only at h
          obtain ⟨hEx', hAdv', _, _⟩ := loadModelAdviceStore_exact_and_adv hEx hAdv hok
          exact collectStoreFuel_strictOwned_todo_contained fuel hEx' hAdv' h d f
            (mem_listAppendWorkItem_s9.mpr (Or.inr hTail))
    | enter addr enforceOwned fromAssumed =>
      dsimp only at h
      have hEmptyAsm : addrSetContains .empty addr = false := rfl
      rw [hEmptyAsm] at h; dsimp only at h
      have hBody :
          (match addrSetContains st.orderSet addr || addrSetContains visiting addr with
           | true => collectStoreFuel s rt false true .empty ownedSet fuel todo visiting st
           | false =>
             match (match constTrieLookup st.consts addr with
               | some existing =>
                 some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
               | none =>
                 match s.readConst addr with
                 | none => none
                 | some cBytes =>
                   match parseWConstantWithRefs cBytes with
                   | none => none
                   | some pc => some (pc, false)) with
             | none => none
             | some (pc, alreadyCached) =>
               let step := collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                 (true && addrSetContains ownedSet addr) st todo
               match step.ok with
               | false => none
               | true => collectStoreFuel s rt false true .empty ownedSet fuel step.nextTodo (addrSetInsert visiting addr) step.st) =
            some st' →
          WorkItem.enter d true f ∈ todo →
          addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d := by
        intro hB hTail
        cases hskip : addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          rw [hskip] at hB
          exact collectStoreFuel_strictOwned_todo_contained fuel hEx hAdv hB d f hTail
        | false =>
          rw [hskip] at hB; dsimp only at hB
          have hRun : ∀ (pc : ParsedWConst) (alreadyCached : Bool),
              (∃ raw pc0, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc0 ∧
                pc.c = pc0.c ∧ pc.usedRefs = pc0.usedRefs ∧ pc.refsExact = true) →
              (let step := collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                 (true && addrSetContains ownedSet addr) st todo
               match step.ok with
               | false => none
               | true => collectStoreFuel s rt false true .empty ownedSet fuel step.nextTodo (addrSetInsert visiting addr) step.st) =
                some st' →
              addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d := by
            intro pc alreadyCached hPc hR
            dsimp only at hR
            cases hstep : (collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                (true && addrSetContains ownedSet addr) st todo).ok with
            | false => rw [hstep] at hR; exact nomatch hR
            | true =>
              rw [hstep] at hR; dsimp only at hR
              obtain ⟨hEx1, hAdv1, _, _, hSub, _⟩ := collectOwnedNodeStore_exact_and_todo hEx hAdv hPc hstep
              exact collectStoreFuel_strictOwned_todo_contained fuel hEx1 hAdv1 hR d f (hSub _ hTail)
          cases hlk : constTrieLookup st.consts addr with
          | some existing =>
            rw [hlk] at hB; dsimp only at hB
            exact hRun _ true (hEx addr existing hlk) hB
          | none =>
            rw [hlk] at hB; dsimp only at hB
            cases hrc : s.readConst addr with
            | none => rw [hrc] at hB; exact nomatch hB
            | some cBytes =>
              rw [hrc] at hB; dsimp only at hB
              cases hp : parseWConstantWithRefs cBytes with
              | none => rw [hp] at hB; exact nomatch hB
              | some pc =>
                rw [hp] at hB; dsimp only at hB
                exact hRun pc false ⟨cBytes, pc, hrc, hp, rfl, rfl, parseWConstantWithRefs_refsExact hp⟩ hB
      have hOkAndTail :
          (enforceOwned = true → addrSetContains ownedSet addr = true ∨ IsModelAdviceAddr s addr) ∧
          (WorkItem.enter d true f ∈ todo → addrSetContains ownedSet d = true ∨ IsModelAdviceAddr s d) := by
        cases enforceOwned with
        | false =>
          dsimp only at h
          exact ⟨(fun hF => nomatch hF), hBody h⟩
        | true =>
          dsimp only at h
          cases hok : addrSetContains ownedSet addr || addrSetContains st.adviceSet addr with
          | false => rw [hok] at h; exact nomatch h
          | true =>
            rw [hok] at h; dsimp only at h
            refine ⟨fun _ => ?_, hBody h⟩
            rcases Bool.or_eq_true_iff.mp hok with hO | hA
            · exact Or.inl hO
            · exact Or.inr (hAdv addr hA)
      rcases List.mem_cons.mp hm with hEq | hTail
      · cases hEq; exact hOkAndTail.1 rfl
      · exact hOkAndTail.2 hTail

/-- `W1 S9` Lemma 2: in a strict-owned self-contained collector run (`useAssumed = false`,
`strictOwned = true`, `asmSet = .empty`), every owned node `a ∈ st'.order` with
`addrSetContains ownedSet a = true` satisfies `NodeRefsContained s ownedSet a`. -/
private theorem collectStoreFuel_strictOwned_order_contained
    {s : Store} {rt : WRoleTable} {ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {todo : List WorkItem} {visiting : AddrNatTrie} {st st' : LoadedEnv},
      ConstsExactFromStore s st.consts →
      AdviceSetSound s st.adviceSet →
      (∀ a, ((∃ b, WorkItem.exit a b ∈ todo) ∨ a ∈ st.order) →
        addrSetContains ownedSet a = true → NodeRefsContained s ownedSet a) →
      collectStoreFuel s rt false true .empty ownedSet fuel todo visiting st = some st' →
      ∀ a ∈ st'.order, addrSetContains ownedSet a = true → NodeRefsContained s ownedSet a
  | 0, _, _, _, _, _, _, _, h, _, _, _ => nomatch h
  | _ + 1, [], _, st, _, _, _, hInv, h, a, ha, hInO => by
    unfold collectStoreFuel at h; cases h
    exact hInv a (Or.inr (mem_listReverseDigestWords_s9.mp ha)) hInO
  | fuel + 1, item :: todo, visiting, st, st', hEx, hAdv, hInv, h, a, ha, hInO => by
    unfold collectStoreFuel at h
    cases item with
    | exit addr isAssumed =>
      dsimp only at h
      cases hord : addrSetContains st.orderSet addr with
      | true =>
        rw [hord] at h; dsimp only at h
        refine collectStoreFuel_strictOwned_order_contained fuel hEx hAdv ?_ h a ha hInO
        intro x hx hxO
        rcases hx with ⟨b, hT⟩ | hO
        · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hT⟩) hxO
        · exact hInv x (Or.inr hO) hxO
      | false =>
        rw [hord] at h; dsimp only at h
        cases isAssumed with
        | true =>
          dsimp only at h
          let stNext : LoadedEnv := { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order, assumedSet := addrSetInsert st.assumedSet addr }
          refine collectStoreFuel_strictOwned_order_contained fuel (st := stNext) hEx hAdv ?_ h a ha hInO
          intro x hx hxO
          rcases hx with ⟨b, hT⟩ | hO
          · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hT⟩) hxO
          · rcases List.mem_cons.mp hO with rfl | hOld
            · exact hInv x (Or.inl ⟨true, List.mem_cons_self⟩) hxO
            · exact hInv x (Or.inr hOld) hxO
        | false =>
          dsimp only at h
          let stNext : LoadedEnv := { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order }
          refine collectStoreFuel_strictOwned_order_contained fuel (st := stNext) hEx hAdv ?_ h a ha hInO
          intro x hx hxO
          rcases hx with ⟨b, hT⟩ | hO
          · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hT⟩) hxO
          · rcases List.mem_cons.mp hO with rfl | hOld
            · exact hInv x (Or.inl ⟨false, List.mem_cons_self⟩) hxO
            · exact hInv x (Or.inr hOld) hxO
    | checkModel addr =>
      dsimp only at h
      cases hok : (loadModelAdviceStore s rt addr st .empty).ok with
      | false => rw [hok] at h; exact nomatch h
      | true =>
        rw [hok] at h; dsimp only at h
        obtain ⟨hEx', hAdv', hOrd', hNoExit⟩ := loadModelAdviceStore_exact_and_adv hEx hAdv hok
        refine collectStoreFuel_strictOwned_order_contained fuel hEx' hAdv' ?_ h a ha hInO
        intro x hx hxO
        rcases hx with ⟨b, hT⟩ | hO
        · rcases mem_listAppendWorkItem_s9.mp hT with hNew | hOld
          · exact False.elim (hNoExit x b hNew)
          · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hOld⟩) hxO
        · rw [hOrd'] at hO
          exact hInv x (Or.inr hO) hxO
    | enter addr enforceOwned fromAssumed =>
      dsimp only at h
      have hEmptyAsm : addrSetContains .empty addr = false := rfl
      rw [hEmptyAsm] at h; dsimp only at h
      have hEnterBody :
          (match addrSetContains st.orderSet addr || addrSetContains visiting addr with
           | true => collectStoreFuel s rt false true .empty ownedSet fuel todo visiting st
           | false =>
             match (match constTrieLookup st.consts addr with
               | some existing =>
                 some (({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } : ParsedWConst), true)
               | none =>
                 match s.readConst addr with
                 | none => none
                 | some cBytes =>
                   match parseWConstantWithRefs cBytes with
                   | none => none
                   | some pc => some (pc, false)) with
             | none => none
             | some (pc, alreadyCached) =>
               let step := collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                 (true && addrSetContains ownedSet addr) st todo
               match step.ok with
               | false => none
               | true => collectStoreFuel s rt false true .empty ownedSet fuel step.nextTodo (addrSetInsert visiting addr) step.st) =
            some st' →
          NodeRefsContained s ownedSet a := by
        intro hB
        cases hskip : addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          rw [hskip] at hB
          refine collectStoreFuel_strictOwned_order_contained fuel hEx hAdv ?_ hB a ha hInO
          intro x hx hxO
          rcases hx with ⟨b, hT⟩ | hO
          · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hT⟩) hxO
          · exact hInv x (Or.inr hO) hxO
        | false =>
          rw [hskip] at hB; dsimp only at hB
          have hRun : ∀ (pc : ParsedWConst) (alreadyCached : Bool),
              (∃ raw pc0, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc0 ∧
                pc.c = pc0.c ∧ pc.usedRefs = pc0.usedRefs ∧ pc.refsExact = true) →
              (let step := collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                 (true && addrSetContains ownedSet addr) st todo
               match step.ok with
               | false => none
               | true => collectStoreFuel s rt false true .empty ownedSet fuel step.nextTodo (addrSetInsert visiting addr) step.st) =
                some st' →
              NodeRefsContained s ownedSet a := by
            intro pc alreadyCached hPc hR
            dsimp only at hR
            cases hstep : (collectOwnedNodeStore s rt false .empty ownedSet addr pc alreadyCached
                (true && addrSetContains ownedSet addr) st todo).ok with
            | false => rw [hstep] at hR; exact nomatch hR
            | true =>
              rw [hstep] at hR; dsimp only at hR
              obtain ⟨hEx1, hAdv1, hOrd1, ⟨cDeps, hcD, hOwnIn, hDepIn⟩, _, hExitSub⟩ :=
                collectOwnedNodeStore_exact_and_todo hEx hAdv hPc hstep
              obtain ⟨raw0, pc0, hRead0, hParse0, hC0, hUR0, _⟩ := hPc
              have hTodoCont := collectStoreFuel_strictOwned_todo_contained fuel hEx1 hAdv1 hR
              have hAddrNode : addrSetContains ownedSet addr = true → NodeRefsContained s ownedSet addr := by
                intro hAddrO
                have hCh : (true && addrSetContains ownedSet addr) = true := by simp [hAddrO]
                refine ⟨raw0, pc0, cDeps, hRead0, hParse0, ?_, ?_, ?_⟩
                · rw [← hC0, ← hUR0]; exact hcD
                · intro d hd
                  rw [← hC0] at hd
                  have hm := hOwnIn d hd
                  rw (occs := .pos [2]) [hCh] at hm
                  exact hTodoCont d false hm
                · intro d hd
                  have hm := hDepIn d hd
                  rw (occs := .pos [2]) [hCh] at hm
                  exact hTodoCont d false hm
              refine collectStoreFuel_strictOwned_order_contained fuel hEx1 hAdv1 ?_ hR a ha hInO
              intro x hx hxO
              rcases hx with ⟨b, hT⟩ | hO
              · rcases hExitSub x b hT with ⟨rfl, _⟩ | hOld
                · exact hAddrNode hxO
                · exact hInv x (Or.inl ⟨b, List.mem_cons_of_mem _ hOld⟩) hxO
              · rw [hOrd1] at hO
                exact hInv x (Or.inr hO) hxO
          cases hlk : constTrieLookup st.consts addr with
          | some existing =>
            rw [hlk] at hB; dsimp only at hB
            exact hRun _ true (hEx addr existing hlk) hB
          | none =>
            rw [hlk] at hB; dsimp only at hB
            cases hrc : s.readConst addr with
            | none => rw [hrc] at hB; exact nomatch hB
            | some cBytes =>
              rw [hrc] at hB; dsimp only at hB
              cases hp : parseWConstantWithRefs cBytes with
              | none => rw [hp] at hB; exact nomatch hB
              | some pc =>
                rw [hp] at hB; dsimp only at hB
                exact hRun pc false ⟨cBytes, pc, hrc, hp, rfl, rfl, parseWConstantWithRefs_refsExact hp⟩ hB
      cases enforceOwned with
      | false => dsimp only at h; exact hEnterBody h
      | true =>
        dsimp only at h
        cases hok : addrSetContains ownedSet addr || addrSetContains st.adviceSet addr with
        | false => rw [hok] at h; exact nomatch h
        | true => rw [hok] at h; dsimp only at h; exact hEnterBody h

/-- **`W1 S9` End-to-End Strict `CheckEnv` Containment Theorem:**
Whenever `prepareCheckEnvStore` accepts a self-contained (`pAsm.hasAddr = false`) `CheckEnv`
claim, every owned node `a ∈ st.order` with `addrSetContains origOwnedSet a = true` (where
`origOwnedSet` is built directly from the claim's owned tree root) has ALL of its
`constOwnerDeps` and ALL of its resolved `usedRefs.constRefs` contained in
`origOwnedSet ∪ { d | IsModelAdviceAddr s d }`. -/
theorem prepareCheckEnvStore_selfContained_strictOwned
    {s : Store} {validator : Nat} {payload : ByteList}
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (hp : prepareCheckEnvStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk)) :
    let pCtx := parseClaimContext payload
    let pRoot := parseAddrWords pCtx.rest
    let rootRes := loadAssumptionTreeStore s pRoot.addr
    let origOwnedSet := addrSetOfDigestWordsList .empty rootRes.leaves
    ∀ a ∈ st.order, addrSetContains origOwnedSet a = true →
      NodeRefsContained s origOwnedSet a := by
  dsimp only
  unfold prepareCheckEnvStore at hp
  cases hv : isCheckValidator validator with
  | false => rw [hv] at hp; exact nomatch hp
  | true =>
    rw [hv] at hp; dsimp only at hp
    cases hcok : (parseClaimContext payload).ok with
    | false => rw [hcok] at hp; exact nomatch hp
    | true =>
      rw [hcok] at hp; dsimp only at hp
      cases hrok : (parseAddrWords (parseClaimContext payload).rest).ok with
      | false => rw [hrok] at hp; exact nomatch hp
      | true =>
        rw [hrok] at hp; dsimp only at hp
        cases haok : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).ok with
        | false => rw [haok] at hp; exact nomatch hp
        | true =>
          rw [haok] at hp; dsimp only at hp
          cases htr : checkTrailingEvalRootStore s validator
              (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at hp; exact nomatch hp
          | true =>
            rw [htr] at hp; dsimp only at hp
            cases hax : axiomsTreeOkStore s (parseClaimContext payload).hasAxioms
                (parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at hp; exact nomatch hp
            | true =>
              rw [hax] at hp; dsimp only at hp
              cases hrt : loadRoleTableStore s (parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at hp; exact nomatch hp
              | some rt' =>
                rw [hrt] at hp; dsimp only at hp
                cases hrootOk : (loadAssumptionTreeStore s (parseAddrWords (parseClaimContext payload).rest).addr).ok with
                | false => rw [hrootOk] at hp; exact nomatch hp
                | true =>
                  rw [hrootOk] at hp; dsimp only at hp
                  cases hleaves : (loadAssumptionTreeStore s (parseAddrWords (parseClaimContext payload).rest).addr).leaves with
                  | nil => rw [hleaves] at hp; exact nomatch hp
                  | cons hd tl =>
                    rw [hleaves] at hp; dsimp only at hp
                    cases hinert : anyAddrIsInertRole rt' (digestWordsListToList (.cons hd tl)) with
                    | true => rw [hinert] at hp; exact nomatch hp
                    | false =>
                      rw [hinert] at hp; dsimp only at hp
                      cases hHas : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).hasAddr with
                      | true =>
                        rw [hHas] at hp; dsimp only at hp
                        repeat any_goals split at hp
                        all_goals cases hp
                      | false =>
                        rw [hHas] at hp; dsimp only at hp
                        have hAsmEmpty : addrSetOfDigestWordsList .empty .nil = .empty := rfl
                        have hstInitEq :
                            { (default : LoadedEnv) with
                              consts := (default : LoadedEnv).consts, blobs := (default : LoadedEnv).blobs,
                              recsByMajor := (default : LoadedEnv).recsByMajor } = (default : LoadedEnv) := rfl
                        rw [hAsmEmpty, hstInitEq] at hp
                        cases hna0 : anyDigestInSet .empty (digestWordsListToList (.cons hd tl)) with
                        | true => rw [hna0] at hp; exact nomatch hp
                        | false =>
                          rw [hna0] at hp; dsimp only at hp
                          cases hcol : collectStoreFuel s rt' false true .empty
                              (addrSetOfDigestWordsList .empty (.cons hd tl)) claimWalkFuel
                              (mkWorkItems false (digestWordsListToList (.cons hd tl))) .empty default with
                          | none => rw [hcol] at hp; exact nomatch hp
                          | some st1 =>
                            rw [hcol] at hp; dsimp only at hp
                            cases hna : anyDigestInSet st1.assumedSet (digestWordsListToList (.cons hd tl)) with
                            | true => rw [hna] at hp; exact nomatch hp
                            | false =>
                              rw [hna] at hp; dsimp only at hp
                              cases hbd : buildDeclsFromLoaded rt' blake3PureWords st1 with
                              | none => rw [hbd] at hp; exact nomatch hp
                              | some bRes =>
                                rw [hbd] at hp; cases hp
                                exact collectStoreFuel_strictOwned_order_contained claimWalkFuel
                                  (fun _ _ h => by cases h)
                                  (fun _ h => by cases h)
                                  (fun a ha _ => by
                                    rcases ha with ⟨b, hT⟩ | hO
                                    · exact False.elim (not_exit_mem_mkWorkItems_s9 false _ a b hT)
                                    · exact nomatch hO)
                                  hcol

/-- **`W1 S9` Advice-Free Corollary:** when `s` carries no channel-7 advice
(`∀ blk, s.readAdvice blk = none`), every owned node `a ∈ st.order` of an accepted
self-contained `CheckEnv` claim has EVERY `constOwnerDeps` and EVERY resolved
`usedRefs.constRefs` strictly inside `origOwnedSet`. -/
theorem prepareCheckEnvStore_selfContained_noAdvice_strictOwned
    {s : Store} {validator : Nat} {payload : ByteList}
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (hp : prepareCheckEnvStore s validator payload =
      some (.selfContained rt st seeds ds ev preOk))
    (hNoAdv : ∀ blk, s.readAdvice blk = none) :
    let origOwnedSet :=
      addrSetOfDigestWordsList .empty
        (loadAssumptionTreeStore s (parseAddrWords (parseClaimContext payload).rest).addr).leaves
    ∀ a ∈ st.order, addrSetContains origOwnedSet a = true →
      ∃ raw pc cDeps,
        s.readConst a = some raw ∧
        parseWConstantWithRefs raw = some pc ∧
        resolveRefAddrsTree (buildIdxDigestTree pc.c.refs) pc.usedRefs.constRefs = some cDeps ∧
        (∀ d ∈ constOwnerDeps pc.c.info, addrSetContains origOwnedSet d = true) ∧
        (∀ d ∈ cDeps, addrSetContains origOwnedSet d = true) := by
  dsimp only
  intro a ha hInO
  obtain ⟨raw, pc, cDeps, hrc, hparse, hcDeps, hOwn, hDep⟩ :=
    prepareCheckEnvStore_selfContained_strictOwned hp a ha hInO
  refine ⟨raw, pc, cDeps, hrc, hparse, hcDeps, fun d hd => ?_, fun d hd => ?_⟩
  · rcases hOwn d hd with hO | ⟨blk, pl, hAdv, _⟩
    · exact hO
    · rw [hNoAdv blk] at hAdv; exact nomatch hAdv
  · rcases hDep d hd with hO | ⟨blk, pl, hAdv, _⟩
    · exact hO
    · rw [hNoAdv blk] at hAdv; exact nomatch hAdv

/-! ### 9.3 Axiom Audit Fences for Section 9 -/

/-- info: 'IxCCAiur.IxVM.ConditionalSound.ctorKeysOfRecMajor_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ctorKeysOfRecMajor_sound

/-- info: 'IxCCAiur.IxVM.ConditionalSound.ctorKeysOfRecMajor_none_of_missing_major' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ctorKeysOfRecMajor_none_of_missing_major

/-- info: 'IxCCAiur.IxVM.ConditionalSound.collectStoreFuel_mkWorkItems_eq_of_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collectStoreFuel_mkWorkItems_eq_of_owned

/-- info: 'IxCCAiur.IxVM.ConditionalSound.prepareCheckEnvStore_selfContained_strictOwned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepareCheckEnvStore_selfContained_strictOwned

/-- info: 'IxCCAiur.IxVM.ConditionalSound.prepareCheckEnvStore_selfContained_noAdvice_strictOwned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepareCheckEnvStore_selfContained_noAdvice_strictOwned

end HardeningS1S9

end IxCCAiur.IxVM.ConditionalSound
