import IxCCAiur.IxVM.VerifySemantics
import IxCK.Kernel.Verify.Cached.FinalRef

/-! # Conditional Per-Leaf Soundness for Sharded Claims (`IxCCAiur.IxVM.ConditionalSound`)

Proves non-vacuous, digest-bound compositional soundness directly for `ClaimVerify.runInterleavedWith`
and `IxCCAiur.IxVM.verify` on sharded claims (`claimStoreFrontier = some (rt, st)`), using an
execution-coupled step contract (`ShardedStepsSound` / `ShardedLeafContract`) tied to the actual
`(ctx, limit, env)` trajectory of `execInterleavedFinalLoop`:

1. **Execution-Coupled Sharded Step Contract (`ShardedStepsSound`, `ShardedLeafContract`):**
   - Constrains only the concrete `(ctx, limit, env)` reached at each `.assumed cis` and `.owned ds`
     step of `execInterleavedFinalLoop`;
   - Provides `ShardedStepsSound.owned_of_primNone` (automatic `PrimEnableValid` when
     `ctx.prim = PrimEnable.none`, i.e. validators `3`/`10`) and
     `ShardedStepsSound.owned_of_bindingExt` (automatic `PrimEnableValid` from a `Binding`-certified
     `PrimEqnEnv envB` across any `EnvExt envB env`, i.e. validators `4`/`11`).
2. **Interleaved Executor Soundness (`execInterleavedFinalLoop_sound`, `runInterleavedWith_sound`):**
   - Delivers `FinalTrieInv`, `FinalEnvAgree`, bi-directional `∀ k, finalFind? ctx.trie k = env.find? k`,
     `RecCtorsResolved`, `EnvModelT V .verified env`, `KernelModelBundle V env`,
     `Nonempty (Ix.Kernel.Model V env)`, and `Ix.Kernel.Consistent env`.
3. **Non-Vacuous Seed Storage (`SeedStoredInEnvOfLoaded`) & Sharded Claim Soundness:**
   - `CheckShardedSemantic`, `CheckEnvShardedSemantic`, `EvalShardedSemantic`, and
     `verify_{check,checkEnv,eval}_sharded_semantic`, each binding `blake3PureWords p.claim = d`,
     authenticating the role table, assumptions tree, optional axioms tree, and validator `10`/`11`
     `eval_root`, and proving `SeedStoredInEnvOfLoaded` (strictly false on `Env.empty`).
4. **Unified Self-Contained + Sharded Headline (`VerifyKernelSemantic`, `verify_kernel_semantic`):**
   - Covers both self-contained (`claimStoreFrontier = none`) and sharded
     (`claimStoreFrontier = some _`) `Check`, `CheckEnv`, `Eval`, and `Binding` claims in one
     theorem, with `verifyKernelSemantic_nonempty_env` certifying `env.consts ≠ []` in every branch. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ConditionalSound

open Ix.Kernel Ix.Kernel.Model
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Soundness (KernelModelBundle kernelModelBundle_of_envModelT)
open IxCCAiur.IxVM.VerifySemantics

universe w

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
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
      some (planned, steps) →
    let final := mkFinalTrie planned
    let prim := match allowNativePrims with
      | true => primEnableForPlan final steps
      | false => PrimEnable.none
    let ctx0 := mkFinalEnvWithPrim prim final 0
    ShardedStepsSound V evRes.1 (ctx0, 0, Env.empty) steps

/-! ## Section 2: `execInterleavedFinalLoop` and `runInterleavedWith` Soundness -/

private theorem indexedFind?_isNone_of_le_cs {final : FinalTrie .anon} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key .anon}
    (h : (indexedFind? final limit' k).isNone = true) :
    (indexedFind? final limit k).isNone = true := by
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, _⟩ := p
    rw [hf] at h; dsimp only at h ⊢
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
              rw [hfi] at hsl; dsimp only at hsl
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
        exact ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn =>
          hnla1 (ht1 ▸ hnla2 (ht1.symm ▸ hn))⟩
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
        exact ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn =>
          hnla1 (ht1 ▸ hnla2 (ht1.symm ▸ hn))⟩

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

/-- When `EnvAgree (mkFinalTrie planned) planned.length env`, `finalFind?` and `env.find?`
agree on every key. -/
theorem finalFind?_eq_env_find?_of_bound {planned : List (ConstantInfo .anon)}
    {env : Env .anon}
    (hag : EnvAgree (mkFinalTrie planned) planned.length env) (k : Key .anon) :
    finalFind? (mkFinalTrie planned) k = env.find? k := by
  have hidx := hag k
  rw [← hidx]
  unfold finalFind? indexedFind?
  cases hf : (mkFinalTrie planned).find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, ci⟩ := p
    have hle : c ≤ planned.length := mkFinalTrie_bound planned hf
    simp [hle]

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
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order with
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
            exact finalFind?_eq_env_find?_of_bound hag' k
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

/-! ## Section 6: Axiom Audit Fences -/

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

end IxCCAiur.IxVM.ConditionalSound
