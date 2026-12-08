module

public import IxCK.Kernel.Checker.FinalCheck
public import IxCK.Kernel.Verify.CoreFinal
public import IxCK.Kernel.Verify.Indexed

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness of the shard-immutable `FinalEnv` declaration checker

Proves:
* `FinalCapsMatch ctx env` and preservation through `mkFinalEnv` and
  `refreshFinalEnvCaps`.
* `advanceAssumedListFinal_spec`: assumed-constant idempotent advancement
  preserves `ctx.trie`, `EnvAgree`, `FinalCapsMatch`, `RecCtorsResolved`,
  backward `NoLateAux`, and exact idempotent-install environment equality.
* `checkDeclTrieFinal_noLateAux` and `checkDeclsTrieFinalLoop_noLateAux`:
  backward `NoLateAux` propagation requiring only `FinalTrieInv ctx.trie`.
* `checkDeclTrieFinal_step`: per-declaration preservation of `ctx.trie`,
  `limit ≤ limit'`, `EnvAgree`, `FinalCapsMatch`, `RecCtorsResolved`, and
  either an inert no-op (`env' = env`) or a `Semantics.DeclRunJ J` step.
* Policy-collapse and compositional list-append theorems.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

/-! ## Capability-flag agreement -/

/-- Agreement of the monotone capability booleans on `ctx` with `env`. -/
@[expose] def FinalCapsMatch (ctx : FinalEnv md) (env : Env md) : Prop :=
  ctx.hasNat = natLitSupported env ∧
  ctx.hasStr = strLitSupported env ∧
  ctx.hasPUnit = punitReady env ∧
  (ctx.prim.int = true → ctx.hasIntCtors = intCtorsSupported env) ∧
  (ctx.prim.bitVec = true → ctx.hasBoolCtors = boolCtorsSupported env) ∧
  (ctx.prim.str = true → ctx.hasStrToBA = strToBASupported env) ∧
  (ctx.prim.str = true → ctx.hasStrDecEq = strDecEqSupported env)

theorem FinalCapsMatch.mkFinalEnv {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    FinalCapsMatch (mkFinalEnv final limit) env :=
  ⟨natLitSupportedIdx_eq hag, strLitSupportedIdx_eq hag, punitReadyIdx_eq hag,
   nofun, nofun, nofun, nofun⟩

theorem FinalCapsMatch.mkFinalEnvWithPrim {prim : PrimEnable} {final : FinalTrie md}
    {limit : Nat} {env : Env md} (hag : EnvAgree final limit env) :
    FinalCapsMatch (mkFinalEnvWithPrim prim final limit) env := by
  unfold Ix.Kernel.mkFinalEnvWithPrim FinalCapsMatch
  refine ⟨natLitSupportedIdx_eq hag, strLitSupportedIdx_eq hag, punitReadyIdx_eq hag,
    fun hi => ?_, fun hb => ?_, fun hs => ?_, fun hs => ?_⟩
  · dsimp only [FinalEnv.prim, FinalEnv.hasIntCtors] at hi ⊢; rw [if_pos hi]; exact intCtorsSupportedIdx_eq hag
  · dsimp only [FinalEnv.prim, FinalEnv.hasBoolCtors] at hb ⊢; rw [if_pos hb]; exact boolCtorsSupportedIdx_eq hag
  · dsimp only [FinalEnv.prim, FinalEnv.hasStrToBA] at hs ⊢; rw [if_pos hs]; exact strToBASupportedIdx_eq hag
  · dsimp only [FinalEnv.prim, FinalEnv.hasStrDecEq] at hs ⊢; rw [if_pos hs]; exact strDecEqSupportedIdx_eq hag

theorem FinalCapsMatch.refresh {ctx : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    (hag : EnvAgree ctx.trie limit env) (hag' : EnvAgree ctx.trie limit' env')
    (hle : limit ≤ limit') (hcaps : FinalCapsMatch ctx env) :
    (refreshFinalEnvCaps ctx limit').trie = ctx.trie ∧
    FinalCapsMatch (refreshFinalEnvCaps ctx limit') env' := by
  have hr := refreshFinalEnvCaps_spec hag hag' hle hcaps.1 hcaps.2.1 hcaps.2.2.1
    hcaps.2.2.2.1 hcaps.2.2.2.2.1 hcaps.2.2.2.2.2.1 hcaps.2.2.2.2.2.2
  exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2⟩

theorem FinalEnvAgree.of_caps {env : Env md} {ctx : FinalEnv md} {limit : Nat}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hnla : NoLateAux ctx.trie limit) (hcaps : FinalCapsMatch ctx env) :
    FinalEnvAgree env ctx :=
  FinalEnvAgree.of_envAgree hinv hag hnla hcaps.1 hcaps.2.1 hcaps.2.2.1
    hcaps.2.2.2.1 hcaps.2.2.2.2.1 hcaps.2.2.2.2.2.1 hcaps.2.2.2.2.2.2

/-- Non-touching predicate: `env'` agrees with `env` on every enabled equation-specified
primitive operation key in `p`. -/
@[expose] def PrimOpsPreserved (p : PrimEnable) (env env' : Env md) : Prop :=
  (p.int = true → ∀ k ∈ intPrimOpNames, env'.find? k = env.find? k) ∧
  (p.bitVec = true → ∀ k ∈ bitVecPrimOpNames, env'.find? k = env.find? k) ∧
  (p.str = true → ∀ k ∈ strPrimOpNames, env'.find? k = env.find? k)

theorem PrimOpsPreserved.refl (p : PrimEnable) (env : Env md) :
    PrimOpsPreserved p env env :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem primEnable_any_of_int {p : PrimEnable} (h : p.int = true) : p.any = true := by
  unfold PrimEnable.any; simp [h]

private theorem primEnable_any_of_bitVec {p : PrimEnable} (h : p.bitVec = true) : p.any = true := by
  unfold PrimEnable.any; simp [h]

private theorem primEnable_any_of_str {p : PrimEnable} (h : p.str = true) : p.any = true := by
  unfold PrimEnable.any; simp [h]

private theorem keyNotEnabled_of_guard {p : PrimEnable} {k : Key md}
    (h : ¬ (p.any && keyIsEnabledPrimOpFO p k) = true) (hany : p.any = true) :
    keyIsEnabledPrimOpFO p k = false := by
  cases hk : keyIsEnabledPrimOpFO p k with
  | false => rfl
  | true => exact absurd (by simp [hany, hk]) h

private theorem listNotTouches_of_guard {p : PrimEnable} {cis : List (ConstantInfo md)}
    (h : ¬ (p.any && constListTouchesPrimOpFO p cis) = true) (hany : p.any = true) :
    constListTouchesPrimOpFO p cis = false := by
  cases hk : constListTouchesPrimOpFO p cis with
  | false => rfl
  | true => exact absurd (by simp [hany, hk]) h

theorem PrimOpsPreserved.cons_of_guard {p : PrimEnable} {env : Env md} {ci : ConstantInfo md}
    (h : ¬ (p.any && keyIsEnabledPrimOpFO p ci.name) = true) :
    PrimOpsPreserved p env ⟨ci :: env.consts⟩ := by
  refine ⟨fun hi k hk => ?_, fun hb k hk => ?_, fun hs k hk => ?_⟩
  · have hno := keyIsEnabledPrimOpFO_not_int (keyNotEnabled_of_guard h (primEnable_any_of_int hi)) hi
    exact EnvExt.find?_cons_ne (fun heq => hno (heq ▸ hk))
  · have hno := keyIsEnabledPrimOpFO_not_bitVec (keyNotEnabled_of_guard h (primEnable_any_of_bitVec hb)) hb
    exact EnvExt.find?_cons_ne (fun heq => hno (heq ▸ hk))
  · have hno := keyIsEnabledPrimOpFO_not_str (keyNotEnabled_of_guard h (primEnable_any_of_str hs)) hs
    exact EnvExt.find?_cons_ne (fun heq => hno (heq ▸ hk))

theorem PrimOpsPreserved.append_of_guard {p : PrimEnable} {env : Env md}
    {added : List (ConstantInfo md)}
    (h : ¬ (p.any && constListTouchesPrimOpFO p added) = true) :
    PrimOpsPreserved p env ⟨added ++ env.consts⟩ := by
  refine ⟨fun hi k hk => ?_, fun hb k hk => ?_, fun hs k hk => ?_⟩
  · have hall := constListTouchesPrimOpFO_false (listNotTouches_of_guard h (primEnable_any_of_int hi))
    exact EnvExt.find?_append_of_fresh (fun c hc heq =>
      keyIsEnabledPrimOpFO_not_int (hall c hc) hi (heq ▸ hk))
  · have hall := constListTouchesPrimOpFO_false (listNotTouches_of_guard h (primEnable_any_of_bitVec hb))
    exact EnvExt.find?_append_of_fresh (fun c hc heq =>
      keyIsEnabledPrimOpFO_not_bitVec (hall c hc) hb (heq ▸ hk))
  · have hall := constListTouchesPrimOpFO_false (listNotTouches_of_guard h (primEnable_any_of_str hs))
    exact EnvExt.find?_append_of_fresh (fun c hc heq =>
      keyIsEnabledPrimOpFO_not_str (hall c hc) hs (heq ▸ hk))

private theorem keyIsEnabledPrimOpFO_role_of_all {p : PrimEnable} {r : Role}
    (h : keyIsEnabledPrimOpFO ⟨true, true, true, true⟩ (.role r : Key md) = false) :
    keyIsEnabledPrimOpFO p (.role r : Key md) = false := by
  rcases p with ⟨bi, bb, bs, _⟩
  unfold keyIsEnabledPrimOpFO at h ⊢
  dsimp only at h ⊢
  simp only [Bool.true_and] at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · rename_i hA hB hC
        simp only [Bool.not_eq_true] at hA hB hC
        simp only [hA, hB, hC, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem constListTouchesPrimOpFO_of_all {p : PrimEnable} {cis : List (ConstantInfo md)}
    (h : constListTouchesPrimOpFO ⟨true, true, true, true⟩ cis = false) :
    constListTouchesPrimOpFO p cis = false := by
  induction cis with
  | nil => rfl
  | cons c cs ih =>
    unfold constListTouchesPrimOpFO at h ⊢
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    rw [ih h2, Bool.or_false]
    cases hn : c.name with
    | role r =>
      rw [hn] at h1
      exact keyIsEnabledPrimOpFO_role_of_all (r := r) h1
    | id _ => rfl
    | aux _ _ => rfl

theorem PrimOpsPreserved.cons_stdAxiom {p : PrimEnable} {env : Env md} {cvA : ConstantVal md}
    (hstd : stdAxiomOk env cvA = true) :
    PrimOpsPreserved p env ⟨.axiomInfo cvA :: env.consts⟩ := by
  have hne : cvA.name = propextName ∨ cvA.name = choiceName := by
    unfold stdAxiomOk at hstd
    split at hstd
    · exact Or.inl ‹_›
    · split at hstd
      · exact Or.inr ‹_›
      · exact nomatch hstd
  have hkf : keyIsEnabledPrimOpFO p cvA.name = false := by
    rcases hne with h1 | h2
    · rw [h1]; exact keyIsEnabledPrimOpFO_role_of_all (r := .propext) rfl
    · rw [h2]; exact keyIsEnabledPrimOpFO_role_of_all (r := .choice) rfl
  exact PrimOpsPreserved.cons_of_guard (by simp [ConstantInfo.name, ConstantInfo.toConstantVal, hkf])

theorem PrimOpsPreserved.basis {p : PrimEnable} {env env' : Env md} {kind : BasisKind}
    (hrev : env'.consts = kind.declsA.reverse ++ env.consts) :
    PrimOpsPreserved p env env' := by
  have hkf : constListTouchesPrimOpFO p (kind.declsA (md := md)).reverse = false :=
    constListTouchesPrimOpFO_of_all (cis := (kind.declsA (md := md)).reverse)
      (by cases kind <;> rfl)
  have hEq : env' = ⟨(kind.declsA (md := md)).reverse ++ env.consts⟩ := by
    cases env'; simp only [Env.mk.injEq]; exact hrev
  rw [hEq]
  exact PrimOpsPreserved.append_of_guard (by simp [hkf])

/-! ## Assumed-constant block advancement soundness -/

/-- Pure specification of idempotent installation of a chronological constant list. -/
@[expose] def installIdempSpec : Env md → List (ConstantInfo md) → Env md
  | env, [] => env
  | env, ci :: rest =>
    match env.find? ci.name with
    | some _ => installIdempSpec env rest
    | none => installIdempSpec ⟨ci :: env.consts⟩ rest

private theorem advanceAssumedIdempLoop_core {final : FinalTrie md} (hinv : FinalTrieInv final)
    (limit0 : Nat) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md},
      EnvAgree final limit env →
      advanceAssumedIdempLoop final limit0 limit env cis = some (limit', env') →
      limit ≤ limit' ∧
      EnvAgree final limit' env' ∧
      env' = installIdempSpec env cis ∧
      (∀ c ∈ env'.consts, c ∈ env.consts ∨ c ∈ cis) ∧
      (∀ k c ci', final.find? k = some (c, ci') → limit < c → c ≤ limit' →
        addedNoBackAuxOneIdx final limit0 ci' = true)
  | [], limit, limit', env, env', hag, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.le_refl _, hag, rfl, fun _ hc => Or.inl hc, fun _ _ _ _ h1 h2 => by omega⟩
  | ci :: rest, limit, limit', env, env', hag, h => by
    unfold advanceAssumedIdempLoop at h
    unfold installIdempSpec
    rw [hag ci.name] at h
    cases hf : env.find? ci.name with
    | some v =>
      rw [hf] at h
      obtain ⟨hle, hag', hspec, hmem, hno⟩ :=
        advanceAssumedIdempLoop_core hinv limit0 hag h
      exact ⟨hle, hag', hspec,
        fun c hc => (hmem c hc).imp id (fun hr => List.mem_cons_of_mem ci hr), hno⟩
    | none =>
      rw [hf] at h
      by_cases hnb : addedNoBackAuxOneIdx final limit0 ci = true
      · rw [if_pos hnb] at h
        cases hsl : slotAdvance? final limit ci with
        | none => rw [hsl] at h; exact nomatch h
        | some limit1 =>
          rw [hsl] at h
          have h1 : limit1 = limit + 1 := slotAdvance?_eq_succ hsl
          subst h1
          obtain ⟨_, hag1⟩ := hag.step_slot hinv hsl
          obtain ⟨hle1, hag', hspec, hmem, hno1⟩ :=
            advanceAssumedIdempLoop_core hinv limit0 hag1 h
          refine ⟨Nat.le_trans (Nat.le_succ limit) hle1, hag', hspec, ?_, ?_⟩
          · intro c hc
            rcases hmem c hc with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | hold
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hold
            · exact Or.inr (List.mem_cons_of_mem ci h2)
          · intro k c ci' hk hgt hle'
            by_cases hceq : c = limit + 1
            · subst hceq
              unfold slotAdvance? at hsl
              cases hfi : final.find? ci.name with
              | none => simp only [hfi] at hsl; exact nomatch hsl
              | some p =>
                simp only [hfi] at hsl
                by_cases hcond : (Nat.beq p.1 (limit + 1) && constantInfoEqFO p.2 ci) = true
                · rw [if_pos hcond] at hsl
                  simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq,
                    beq_iff_eq] at hcond
                  have hkEq := hinv.unique k ci.name (limit + 1) ci' p.2 hk (hcond.1 ▸ hfi)
                  subst hkEq
                  rw [hfi] at hk
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
                  rw [hcond.2]
                  exact hnb
                · rw [if_neg hcond] at hsl; exact nomatch hsl
            · exact hno1 k c ci' hk (by omega) hle'
      · rw [if_neg hnb] at h; exact nomatch h

private theorem indexedFind?_isNone_of_le' {final : FinalTrie md} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key md}
    (h : (indexedFind? final limit' k).isNone = true) :
    (indexedFind? final limit k).isNone = true := by
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rfl
  | some p =>
    simp only [hf] at h
    dsimp only
    by_cases h1 : p.1 ≤ limit
    · rw [if_pos (Nat.le_trans h1 hle)] at h; exact nomatch h
    · rw [if_neg h1]; rfl

theorem advanceAssumedListFinal_spec {ctx ctx' : FinalEnv md} {limit limit' : Nat}
    {env env' : Env md} {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (h : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    env' = installIdempSpec env cis ∧
    (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
  unfold advanceAssumedListFinal at h
  dsimp only at h
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => simp only [hl] at h; exact nomatch h
  | some res =>
    obtain ⟨lim1, env1⟩ := res
    simp only [hl] at h
    by_cases hrcOk : (addedRecCtorsOkIdx ctx.trie lim1 cis && assumedReservedBasisListOkFO cis) = true
    · rw [if_pos hrcOk] at h
      have hrcOk1 : addedRecCtorsOkIdx ctx.trie lim1 cis = true :=
        (Bool.and_eq_true _ _).mp hrcOk |>.1
      have ht := Option.some.inj h
      have hcEq : refreshFinalEnvCaps ctx lim1 = ctx' := congrArg Prod.fst ht
      have hlEq : lim1 = limit' := congrArg (fun p => p.2.1) ht
      have heEq : env1 = env' := congrArg (fun p => p.2.2) ht
      subst hcEq; subst hlEq; subst heEq
      obtain ⟨hle, hag', hspec, hmem, hno⟩ :=
        advanceAssumedIdempLoop_core hinv limit hag hl
      obtain ⟨htrie, hcaps'⟩ := FinalCapsMatch.refresh hag hag' hle hcaps
      have hrc' : RecCtorsResolved env1 := by
        intro c hc cv mI rP rules hrec rl hrl
        rcases hmem c hc with hold | hnew
        · have h1 := hrc c hold cv mI rP rules hrec rl hrl
          cases hf : env.find? rl.ctor with
          | none => rw [hf] at h1; exact nomatch h1
          | some ci => rw [envAgree_mono_find hag hag' hle hf]; rfl
        · have hall : ∀ {l : List (ConstantInfo md)}, addedRecCtorsOkIdx ctx.trie lim1 l = true →
              c ∈ l → (env1.find? rl.ctor).isSome = true := by
            intro l
            induction l with
            | nil => intro _ hm; exact nomatch hm
            | cons x xs ih =>
              intro hx hm
              simp only [addedRecCtorsOkIdx, Bool.and_eq_true] at hx
              rcases List.mem_cons.mp hm with rfl | hxs
              · subst hrec
                have hrule : ∀ {rs : List (RecRule md)},
                    allRecRulesCtorsResolveIdx ctx.trie lim1 rs = true →
                    rl ∈ rs → (env1.find? rl.ctor).isSome = true := by
                  intro rs
                  induction rs with
                  | nil => intro _ hr0; exact nomatch hr0
                  | cons y ys ihy =>
                    intro hy hr0
                    simp only [allRecRulesCtorsResolveIdx, Bool.and_eq_true, hag'] at hy
                    rcases List.mem_cons.mp hr0 with rfl | hys
                    · exact hy.1
                    · exact ihy hy.2 hys
                exact hrule hx.1 hrl
              · exact ih hx.2 hxs
          exact hall hrcOk1 hnew
      have hnla : NoLateAux ctx.trie lim1 → NoLateAux ctx.trie limit := by
        intro hnext k c ci' hk hgt
        by_cases hc : c ≤ lim1
        · exact addedNoBackAuxOneIdx_spec (hno k c ci' hk hgt hc)
        · have hn := hnext k c ci' hk (by omega)
          exact ⟨fun tbl heq => indexedFind?_isNone_of_le' hle (hn.1 tbl heq),
            fun cv mI rP rules T j h1 h2 =>
              indexedFind?_isNone_of_le' hle (hn.2 cv mI rP rules T j h1 h2)⟩
      exact ⟨htrie, hle, hag', hcaps', hrc', hspec, hnla⟩
    · rw [if_neg hrcOk] at h; exact nomatch h

theorem advanceAssumedListFinal_prim {ctx ctx' : FinalEnv md} {limit limit' : Nat}
    {env env' : Env md} {cis : List (ConstantInfo md)}
    (h : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env')) :
    ctx'.prim = ctx.prim := by
  unfold advanceAssumedListFinal at h; dsimp only at h
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => simp only [hl] at h; exact nomatch h
  | some res =>
    obtain ⟨lim1, env1⟩ := res
    simp only [hl] at h
    split at h
    · have hcEq : refreshFinalEnvCaps ctx lim1 = ctx' := congrArg Prod.fst (Option.some.inj h)
      rw [← hcEq]; exact refreshFinalEnvCaps_prim ctx lim1
    · exact nomatch h

/-! ## Pinned basis installation inversions -/

private theorem installBasisListFinal_slots {final : FinalTrie md} :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md},
      installBasisListFinal final (limit, env) cis = .ok (limit', env') →
      slotAdvanceList? final limit cis = some limit' ∧
      limit ≤ limit' ∧
      env'.consts = cis.reverse ++ env.consts
  | [], limit, limit', env, env', h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨rfl, Nat.le_refl _, rfl⟩
  | ci :: rest, limit, limit', env, env', h => by
    simp only [installBasisListFinal] at h
    cases h1 : installBasisDeclFinal final (limit, env) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclFinal at h1
      dsimp only at h1
      by_cases hnone : (indexedFind? final limit ci.name).isNone = true
      · rw [if_pos hnone] at h1
        cases hsl : slotAdvance? final limit ci with
        | none => simp only [hsl] at h1; exact nomatch h1
        | some lim1 =>
          simp only [hsl] at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h1)
          have h1eq := slotAdvance?_eq_succ hsl
          obtain ⟨hslRest, hleRest, hrev⟩ := installBasisListFinal_slots h
          refine ⟨by unfold slotAdvanceList?; rw [hsl]; exact hslRest,
            by omega, ?_⟩
          rw [hrev, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [if_neg hnone] at h1; exact nomatch h1

private theorem installBasisListFinal_sound {final : FinalTrie md} (hinv : FinalTrieInv final) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat} {env env' : Env md},
      EnvAgree final limit env →
      installBasisListFinal final (limit, env) cis = .ok (limit', env') →
      EnvAgree final limit' env' ∧ BasisInstallRun env cis env'
  | [], limit, limit', env, env', hag, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨hag, rfl⟩
  | ci :: rest, limit, limit', env, env', hag, h => by
    simp only [installBasisListFinal] at h
    cases h1 : installBasisDeclFinal final (limit, env) ci with
    | error _ => simp only [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1⟩ := st1
      simp only [h1] at h
      unfold installBasisDeclFinal at h1
      dsimp only at h1
      rw [hag ci.name] at h1
      by_cases hnone : (env.find? ci.name).isNone = true
      · rw [if_pos hnone] at h1
        cases hsl : slotAdvance? final limit ci with
        | none => simp only [hsl] at h1; exact nomatch h1
        | some lim1 =>
          simp only [hsl] at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h1)
          obtain ⟨_, hag1⟩ := hag.step_slot hinv hsl
          obtain ⟨hag', hchain⟩ := installBasisListFinal_sound hinv hag1 h
          exact ⟨hag', hnone, hchain⟩
      · rw [if_neg hnone] at h1; exact nomatch h1

private theorem checkBasisDeclFinal_noLateAux {ctx ctx' : FinalEnv md}
    (hinv : FinalTrieInv ctx.trie) {limit limit' : Nat} {env env' : Env md} {kind : BasisKind}
    (h : checkBasisDeclFinal (ctx, limit, env) kind = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
    (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
  unfold checkBasisDeclFinal at h
  dsimp only at h
  have hok : ∀ {r : SilentM md (Nat × Env md)},
      (∀ {l1 e1}, r = .ok (l1, e1) →
        slotAdvanceList? ctx.trie limit kind.declsA = some l1 ∧ limit ≤ l1) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1) => .ok (refreshFinalEnvCaps ctx l1, l1, e1) : SilentM md _) =
        .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
      (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
    intro r hr hm
    cases hrr : r with
    | error _ => simp only [hrr] at hm; exact nomatch hm
    | ok st1 =>
      obtain ⟨l1, e1⟩ := st1
      simp only [hrr] at hm
      have ht := SilentM.ok.inj hm
      have hcEq : refreshFinalEnvCaps ctx l1 = ctx' := congrArg Prod.fst ht
      have hlEq : l1 = limit' := congrArg (fun p => p.2.1) ht
      subst hcEq; subst hlEq
      obtain ⟨hsl, hle⟩ := hr hrr
      exact ⟨refreshFinalEnvCaps_trie ctx l1, hle, fun hn => NoLateAux.step_basis hinv hsl hn⟩
  refine hok (fun h1 => ?_) h
  by_cases hq : basisKindIsQuotFO kind = true
  · rw [if_pos hq] at h1
    by_cases he : optIsEqAFO (indexedFind? ctx.trie limit eqName) = true
    · rw [if_pos he] at h1
      obtain ⟨hsl, hle, _⟩ := installBasisListFinal_slots h1
      exact ⟨hsl, hle⟩
    · rw [if_neg he] at h1; exact nomatch h1
  · rw [if_neg hq] at h1
    obtain ⟨hsl, hle, _⟩ := installBasisListFinal_slots h1
    exact ⟨hsl, hle⟩

theorem checkBasisDeclFinal_sound {ctx ctx' : FinalEnv md}
    (hinv : FinalTrieInv ctx.trie) {limit limit' : Nat} {env env' : Env md} {kind : BasisKind}
    (hag : EnvAgree ctx.trie limit env) (hcaps : FinalCapsMatch ctx env)
    (hrc : RecCtorsResolved env)
    (h : checkBasisDeclFinal (ctx, limit, env) kind = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧ FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧ PrimOpsPreserved ctx.prim env env' ∧ DeclBasisRun env kind env' := by
  unfold checkBasisDeclFinal at h
  dsimp only at h
  simp only [basisKindIsQuotFO_eq, optIsEqAFO_eq] at h
  have hwrap : ∀ {r : SilentM md (Nat × Env md)},
      (∀ {l1 e1}, r = .ok (l1, e1) →
        limit ≤ l1 ∧ EnvAgree ctx.trie l1 e1 ∧
        e1.consts = kind.declsA.reverse ++ env.consts ∧ DeclBasisRun env kind e1) →
      (match r with
        | .error _ => .error ()
        | .ok (l1, e1) => .ok (refreshFinalEnvCaps ctx l1, l1, e1) : SilentM md _) =
        .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ ctx'.prim = ctx.prim ∧ limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧ FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧ PrimOpsPreserved ctx.prim env env' ∧ DeclBasisRun env kind env' := by
    intro r hr hm
    cases hrr : r with
    | error _ => simp only [hrr] at hm; exact nomatch hm
    | ok st1 =>
      obtain ⟨l1, e1⟩ := st1
      simp only [hrr] at hm
      have ht := SilentM.ok.inj hm
      have hcEq : refreshFinalEnvCaps ctx l1 = ctx' := congrArg Prod.fst ht
      have hlEq : l1 = limit' := congrArg (fun p => p.2.1) ht
      have heEq : e1 = env' := congrArg (fun p => p.2.2) ht
      subst hcEq; subst hlEq; subst heEq
      obtain ⟨hle, hag', hrev, hbr⟩ := hr hrr
      obtain ⟨htrie, hcaps'⟩ := FinalCapsMatch.refresh hag hag' hle hcaps
      have hpres : PrimOpsPreserved ctx.prim env e1 := PrimOpsPreserved.basis hrev
      have hrc' : RecCtorsResolved e1 := by
        cases e1 with
        | mk cs =>
          dsimp only at hrev
          subst hrev
          exact RecCtorsResolved.of_basisList hrc kind
      exact ⟨htrie, refreshFinalEnvCaps_prim ctx l1, hle, hag', hcaps', hrc', hpres, hbr⟩
  refine hwrap (fun h1 => ?_) h
  by_cases hq : (kind == .quotK) = true
  · rw [if_pos hq] at h1
    obtain rfl := eq_of_beq hq
    rw [hag eqName] at h1
    by_cases he : (env.find? eqName == some eqA) = true
    · rw [if_pos he] at h1
      obtain ⟨_, hle, hrev⟩ := installBasisListFinal_slots h1
      obtain ⟨hag', hch⟩ := installBasisListFinal_sound hinv hag h1
      exact ⟨hle, hag', hrev, fun _ => eq_of_beq he, hch⟩
    · rw [if_neg he] at h1; exact nomatch h1
  · rw [if_neg hq] at h1
    obtain ⟨_, hle, hrev⟩ := installBasisListFinal_slots h1
    obtain ⟨hag', hch⟩ := installBasisListFinal_sound hinv hag h1
    have hne : kind ≠ .quotK := fun hk => hq (beq_iff_eq.mpr hk)
    exact ⟨hle, hag', hrev, fun hk => absurd hk hne, hch⟩

/-! ## Backward `NoLateAux` preservation (independent of `EnvAgree` / `EnvModelT`) -/

private theorem defnTail_eq {α : Type} (natOk divOk : SilentM md Unit) (cond : Bool) (x y : α)
    (h : (match natOk with
      | .error _ => .error ()
      | .ok _ =>
        if cond then
          match divOk with
          | .ok _ => .ok x
          | .error _ => .error ()
        else .ok x : SilentM md α) = .ok y) : x = y := by
  cases natOk with
  | error _ => exact nomatch h
  | ok _ =>
    cases cond with
    | false => exact SilentM.ok.inj h
    | true =>
      cases divOk with
      | error _ => exact nomatch h
      | ok _ => exact SilentM.ok.inj h

/-- Backward `NoLateAux` preservation for a single `checkDeclTrieFinal` step
(depends ONLY on `FinalTrieInv ctx.trie`). -/
theorem checkDeclTrieFinal_noLateAux {ctx ctx' : FinalEnv md}
    (hinv : FinalTrieInv ctx.trie) {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
    (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      cases hdef : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨ctx2, limit2, env2, value'⟩ := res
        simp only [hdef] at h
        have hstep : ctx2.trie = ctx.trie ∧ limit ≤ limit2 ∧
            (NoLateAux ctx.trie limit2 → NoLateAux ctx.trie limit) := by
          unfold checkDefnValFinal at hdef
          split at hdef
          · exact nomatch hdef
          split at hdef
          · exact nomatch hdef
          split at hdef
          · exact nomatch hdef
          cases hann : annotateFinal fuel ctx pre 0 value with
          | error _ => simp only [hann] at hdef; exact nomatch hdef
          | ok jv =>
            simp only [hann] at hdef
            split at hdef
            · exact nomatch hdef
            cases hinf : inferFinal fuel ctx 0 jv with
            | error _ => simp only [hinf] at hdef; exact nomatch hdef
            | ok vtype =>
              simp only [hinf] at hdef
              cases hde : isDefEqFinal fuel ctx 0 vtype cv'.type with
              | error _ => simp only [hde] at hdef; exact nomatch hdef
              | ok b =>
                simp only [hde] at hdef
                cases b with
                | false => exact nomatch hdef
                | true =>
                  cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv' jv hint) with
                  | none => simp only [hsl] at hdef; exact nomatch hdef
                  | some lim2 =>
                    simp only [hsl] at hdef
                    have hq := SilentM.ok.inj hdef
                    have hcEq : refreshFinalEnvCaps ctx lim2 = ctx2 := congrArg Prod.fst hq
                    have hlEq : lim2 = limit2 := congrArg (fun p => p.2.1) hq
                    subst hcEq; subst hlEq
                    have hsucc := slotAdvance?_eq_succ hsl
                    subst hsucc
                    exact ⟨refreshFinalEnvCaps_trie ctx (limit + 1), Nat.le_succ limit,
                      NoLateAux.step_nonAux hinv hsl (fun _ h0 => nomatch h0)
                        (fun _ _ _ _ h0 => nomatch h0)⟩
        have ht := defnTail_eq _ _ _ _ _ h
        have hcEq : ctx2 = ctx' := congrArg Prod.fst ht
        have hlEq : limit2 = limit' := congrArg (fun p => p.2.1) ht
        rw [← hcEq, ← hlEq]
        exact hstep
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      unfold checkThmValFinal at h
      cases hst : inferFinal fuel ctx 0 cv'.type with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        cases hso : ensureSortFinal fuel ctx 0 stype with
        | error _ => simp only [hso] at h; exact nomatch h
        | ok u =>
          simp only [hso] at h
          split at h
          · exact nomatch h
          · split at h
            · exact nomatch h
            · split at h
              · exact nomatch h
              split at h
              · exact nomatch h
              cases hann : annotateFinal fuel ctx pre 0 value with
              | error _ => simp only [hann] at h; exact nomatch h
              | ok jv =>
                simp only [hann] at h
                split at h
                · exact nomatch h
                cases hinf : inferFinal fuel ctx 0 jv with
                | error _ => simp only [hinf] at h; exact nomatch h
                | ok vtype =>
                  simp only [hinf] at h
                  cases hde : isDefEqFinal fuel ctx 0 vtype cv'.type with
                  | error _ => simp only [hde] at h; exact nomatch h
                  | ok b =>
                    simp only [hde] at h
                    cases b with
                    | false => exact nomatch h
                    | true =>
                      cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv' jv) with
                      | none => simp only [hsl] at h; exact nomatch h
                      | some lim' =>
                        simp only [hsl] at h
                        have ht := SilentM.ok.inj h
                        have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                        have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                        subst hcEq; subst hlEq
                        have hsucc := slotAdvance?_eq_succ hsl
                        subst hsucc
                        exact ⟨refreshFinalEnvCaps_trie ctx (limit + 1), Nat.le_succ limit,
                          NoLateAux.step_nonAux hinv hsl (fun _ h0 => nomatch h0)
                            (fun _ _ _ _ h0 => nomatch h0)⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [if_pos hct] at h
      split at h
      · split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        cases hccv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          subst hcEq; subst hlEq
          exact ⟨rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    · rw [if_neg hct] at h
      by_cases hcta : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        unfold checkOpaqueValFinal at h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        split at h
        · exact nomatch h
        cases hann : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hann] at h; exact nomatch h
        | ok jv =>
          simp only [hann] at h
          split at h
          · exact nomatch h
          cases hinf : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinf] at h; exact nomatch h
          | ok vtype =>
            simp only [hinf] at h
            cases hde : isDefEqFinal fuel ctx 0 vtype cv'.type with
            | error _ => simp only [hde] at h; exact nomatch h
            | ok b =>
              simp only [hde] at h
              cases b with
              | false => exact nomatch h
              | true =>
                cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv') with
                | none => simp only [hsl] at h; exact nomatch h
                | some lim' =>
                  simp only [hsl] at h
                  have ht := SilentM.ok.inj h
                  have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                  have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                  subst hcEq; subst hlEq
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  exact ⟨refreshFinalEnvCaps_trie ctx (limit + 1), Nat.le_succ limit,
                    NoLateAux.step_nonAux hinv hsl (fun _ h0 => nomatch h0)
                      (fun _ _ _ _ h0 => nomatch h0)⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : keyEqFO cv.name quotSoundName = true
    · rw [if_pos hqs] at h
      split at h
      · have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        subst hcEq; subst hlEq
        exact ⟨rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    rw [if_neg hqs] at h
    by_cases hct : keyIsCompilerTrustAxiomFO cv.name = true
    · rw [if_pos hct] at h
      split at h
      · split at h
        · exact nomatch h
        split at h
        · cases hccv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => simp only [hccv] at h; exact nomatch h
          | ok _ =>
            simp only [hccv] at h
            have ht := SilentM.ok.inj h
            have hcEq : ctx = ctx' := congrArg Prod.fst ht
            have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
            subst hcEq; subst hlEq
            exact ⟨rfl, Nat.le_refl _, id⟩
        · split at h
          · exact nomatch h
          split at h
          · exact nomatch h
          split at h
          · exact nomatch h
          split at h
          · exact nomatch h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          subst hcEq; subst hlEq
          exact ⟨rfl, Nat.le_refl _, id⟩
      · exact nomatch h
    rw [if_neg hct] at h
    by_cases hcto : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      by_cases hstd : stdAxiomOkIdx ctx.trie limit cvA = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
          have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
          subst hcEq; subst hlEq
          have hsucc := slotAdvance?_eq_succ hsl
          subst hsucc
          exact ⟨refreshFinalEnvCaps_trie ctx (limit + 1), Nat.le_succ limit,
            NoLateAux.step_nonAux hinv hsl (fun _ h0 => nomatch h0)
              (fun _ _ _ _ h0 => nomatch h0)⟩
      · rw [if_neg hstd] at h
        split at h
        · exact nomatch h
        split at h
        · have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          subst hcEq; subst hlEq
          exact ⟨rfl, Nat.le_refl _, id⟩
        · exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    exact checkBasisDeclFinal_noLateAux hinv h
  | indDecl block nP =>
    dsimp only at h
    by_cases hsh : indShapeOkIdx ctx.trie limit block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHitFO block with
    | some kind =>
      simp only [hpin] at h
      exact checkBasisDeclFinal_noLateAux hinv h
    | none =>
      simp only [hpin] at h
      split at h
      · have hcont : ∀ (r : SilentM md (Env md)),
            (match r with
            | .error _ => .error ()
            | .ok e2 =>
              let k := e2.consts.length - env.consts.length
              let added := e2.consts.take k
              if constantInfoListEqFO (e2.consts.drop k) env.consts then
                if !addedNoBackAuxIdx ctx.trie limit added ||
                    (ctx.prim.any && constListTouchesPrimOpFO ctx.prim added) then .error ()
                else
                  match slotAdvanceRev? ctx.trie limit added with
                  | some limit' =>
                    if addedRecCtorsOkIdx ctx.trie limit' added then
                      .ok (refreshFinalEnvCaps ctx limit', limit', e2)
                    else .error ()
                  | none => .error ()
              else .error () : SilentM md _) = .ok (ctx', limit', env') →
            ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
            (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit) := by
          intro r hr
          cases r with
          | error _ => exact nomatch hr
          | ok e2 =>
            dsimp only at hr
            generalize e2.consts.length - env.consts.length = k at hr
            split at hr
            · by_cases hnb : addedNoBackAuxIdx ctx.trie limit (e2.consts.take k) = true
              case neg => simp [hnb] at hr
              simp only [hnb, Bool.not_true, Bool.false_or] at hr
              by_cases hpr : (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (e2.consts.take k)) = true
              · rw [if_pos hpr] at hr; exact nomatch hr
              rw [if_neg hpr] at hr
              cases hsl : slotAdvanceRev? ctx.trie limit (e2.consts.take k) with
              | none => simp only [hsl] at hr; exact nomatch hr
              | some lim' =>
                simp only [hsl] at hr
                split at hr
                · have ht := SilentM.ok.inj hr
                  have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                  have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                  subst hcEq; subst hlEq
                  exact ⟨refreshFinalEnvCaps_trie ctx lim', slotAdvanceList?_le hsl,
                    NoLateAux.step_added hinv hsl hnb⟩
                · exact nomatch hr
            · exact nomatch hr
        exact hcont _ h
      · exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact checkBasisDeclFinal_noLateAux hinv h
      | ctor | lift | ind | sound =>
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        subst hcEq; subst hlEq
        exact ⟨rfl, Nat.le_refl _, id⟩
    · exact nomatch h

/-- Backward `NoLateAux` preservation across `checkDeclsTrieFinalLoop`. -/
theorem checkDeclsTrieFinalLoop_noLateAux {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {env env' : Env md},
      FinalTrieInv ctx.trie →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧ limit ≤ limit' ∧
      (NoLateAux ctx.trie limit' → NoLateAux ctx.trie limit)
  | [], ctx, ctx', limit, limit', _, _, _, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    subst hcEq; subst hlEq
    exact ⟨rfl, Nat.le_refl _, id⟩
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, hle1, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨ht2, hle2, hnla2⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      refine ⟨ht2.trans ht1, Nat.le_trans hle1 hle2, fun hn => ?_⟩
      rw [← ht1] at hn
      exact hnla1 (ht1 ▸ hnla2 hn)

/-! ## Helper inversions for `FinalEnv` declaration checks -/

theorem checkConstantValFinal_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel : Nat} {pre : Bool} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧ ConstantValRunJ J env cv type' := by
  unfold checkConstantValFinal at h
  simp only [keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
  rw [hag cv.name] at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  rw [if_neg hdup] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  rw [if_neg hres] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  rw [if_neg hpsh] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  rw [constsResolveIdx_eq hag] at h
  by_cases hcr0 : cv.type.constsResolve env = true
  case neg => simp [hcr0] at h
  simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hann : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok type' =>
    simp only [hann] at h
    by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
        type'.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
    obtain ⟨hAnnR, hcr⟩ := annotateFinal_sound hfa hwf hrc hnop hcr0 hann
    cases hinf : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok stype =>
      simp only [hinf] at h
      obtain ⟨hInfR, hstRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim hcr hinf
      cases hsort : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hsort] at h; exact nomatch h
      | ok u =>
        simp only [hsort] at h
        obtain rfl := SilentM.ok.inj h
        exact ⟨type', rfl, hnone, hresF, hpshF, hnd, hlb, hfvF,
          hJ.annot env 0 cv.type type' hAnnR,
          hlp2, hcr, stype, u,
          hJ.infer env 0 type' stype hInfR,
          hJ.sort env 0 stype u (ensureSortFinal_sound hfa hwf hrc hnop hprim hstRes hsort)⟩

theorem certifyNatEqsFinal_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalEnv md} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env) {fuel : Nat} :
    ∀ {eqs : List (Expr md × Expr md)},
      (∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true) →
      certifyNatEqsFinal fuel ctx eqs = .ok true →
      NatEqsRunJ J env eqs
  | [], _, _ => fun _ h => nomatch h
  | eq :: rest, hres, h => by
    unfold certifyNatEqsFinal at h
    cases hde : isDefEqFinal fuel ctx 2 eq.1 eq.2 with
    | error _ => simp only [hde] at h; exact nomatch h
    | ok b =>
      simp only [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        intro e he
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]
          obtain ⟨h1, h2⟩ := hres eq List.mem_cons_self
          exact hJ.defeq env 2 eq.1 eq.2 (isDefEqFinal_sound hfa hwf hrc hnop hprim h1 h2 hde)
        · exact certifyNatEqsFinal_rulesJ hJ hfa hwf hrc hnop hprim
            (fun x hx => hres x (List.mem_cons_of_mem eq hx)) h e he'

private theorem constsResolve_divModCertApplied {env : Env md} {proofS : Expr md}
    {hyps : List (Expr md)} (hnat : natLitSupported env = true)
    (hp : proofS.constsResolve env = true)
    (hh : hyps.all (·.constsResolve env) = true) :
    (divModCertApplied proofS hyps).constsResolve env = true := by
  have hn : (env.find? natName).isSome = true := (constsResolve_natLit_of_supported hnat).1
  have hbase : (Expr.app (.app proofS (.fvar 0 (.const natName [])))
      (.fvar 1 (.const natName []))).constsResolve env = true := by
    simp only [Expr.constsResolve, hp, hn, Bool.and_self]
  unfold divModCertApplied
  cases hyps with
  | nil => exact hbase
  | cons h1 rest =>
    cases rest with
    | nil =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hh
      simp only [Expr.constsResolve, hp, hn, hh, Bool.and_self]
    | cons h2 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hh
        simp only [Expr.constsResolve, hp, hn, hh.1, hh.2, Bool.and_self]
      | cons _ _ => exact hbase

private theorem checkDivModAppliedFinal_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalEnv md} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel : Nat} {pre : Bool} {applied rhs : Expr md}
    (hAppRes : applied.constsResolve env = true) (hRhsRes : rhs.constsResolve env = true)
    (h : checkDivModAppliedFinal fuel pre ctx applied rhs = .ok true) :
    ∃ appliedA tp, J.annot env 4 applied appliedA ∧ J.infer env 4 appliedA tp ∧
      J.defeq env 4 tp rhs := by
  unfold checkDivModAppliedFinal at h
  cases hann : annotateFinal fuel ctx pre 4 applied with
  | error _ => simp only [hann] at h; exact nomatch h
  | ok appliedA =>
    simp only [hann] at h
    obtain ⟨hAnnR, hAppARes⟩ := annotateFinal_sound hfa hwf hrc hnop hAppRes hann
    cases hinf : inferFinal fuel ctx 4 appliedA with
    | error _ => simp only [hinf] at h; exact nomatch h
    | ok tp =>
      simp only [hinf] at h
      obtain ⟨hInfR, hTpRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim hAppARes hinf
      exact ⟨appliedA, tp, hJ.annot env 4 applied appliedA hAnnR,
        hJ.infer env 4 appliedA tp hInfR,
        hJ.defeq env 4 tp rhs (isDefEqFinal_sound hfa hwf hrc hnop hprim hTpRes hRhsRes h)⟩

theorem checkDivModCertsFinal_rulesJ {J : Judgements md} (hJ : RulesPack J)
    {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hfa : FinalEnvAgree env ctx) (hag : EnvAgree ctx.trie limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {fuel : Nat} {pre : Bool} {c : Key md} {annVal : Expr md}
    (hnat : natLitSupported env = true) :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      checkDivModCertsFinal fuel pre ctx limit c annVal stmts proofs = .ok true →
      (stmts.zip proofs).all (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2) = true ∧
      DivModCertsJ J env c annVal stmts proofs
  | [], [], _ => ⟨rfl, .nil⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (hyps, eqE) :: srest, proof :: prest, h => by
    unfold checkDivModCertsFinal at h
    simp only [exprSubstConstAllFO_eq, exprSubstConst0FO_eq, substConst0List_eq,
      looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
      constsResolveIdx_eq hag, allExprsResolveIdx_eq hag] at h
    have hgd :
        ((Expr.substConstAll c annVal proof).looseBVarsBounded 0 &&
          !(Expr.substConstAll c annVal proof).hasFvar &&
          (Expr.substConstAll c annVal proof).allLevelParamsDefined [] &&
          (Expr.substConstAll c annVal proof).constsResolve env &&
          (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) &&
          (Expr.substConst0 c annVal eqE).constsResolve env) =
        divModCertGuard env c annVal hyps eqE proof := rfl
    rw [hgd] at h
    by_cases hg : divModCertGuard env c annVal hyps eqE proof = true
    case neg => simp [hg] at h
    rw [if_pos hg] at h
    have hspRes : (Expr.substConstAll c annVal proof).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.1.2
    have hhypsRes : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env) = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.1.2
    have hRhsRes : (Expr.substConst0 c annVal eqE).constsResolve env = true := by
      unfold divModCertGuard at hg
      simp only [Bool.and_eq_true] at hg; exact hg.2
    have hAppRes : (divModCertApplied (Expr.substConstAll c annVal proof)
        (hyps.map (Expr.substConst0 c annVal))).constsResolve env = true :=
      constsResolve_divModCertApplied hnat hspRes hhypsRes
    split at h
    · exact nomatch h
    · rename_i ok hst
      cases ok with
      | false => exact nomatch h
      | true =>
        have hstep : ∃ appliedA tp,
            J.annot env 4
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal))) appliedA ∧
            J.infer env 4 appliedA tp ∧
            J.defeq env 4 tp (Expr.substConst0 c annVal eqE) := by
          cases ha1 : checkDivModAppliedFinal fuel pre ctx
              (divModCertApplied (Expr.substConstAll c annVal proof)
                (hyps.map (Expr.substConst0 c annVal)))
              (Expr.substConst0 c annVal eqE) with
          | error _ =>
            simp only [ha1] at hst
            by_cases hp : pre = true
            · rw [if_pos hp] at hst
              exact checkDivModAppliedFinal_rulesJ hJ hfa hwf hrc hnop hprim hAppRes hRhsRes hst
            · rw [if_neg hp] at hst; exact nomatch hst
          | ok ok1 =>
            simp only [ha1] at hst
            cases ok1 with
            | true =>
              exact checkDivModAppliedFinal_rulesJ hJ hfa hwf hrc hnop hprim hAppRes hRhsRes ha1
            | false =>
              try dsimp only at hst
              by_cases hp : pre = true
              · rw [if_pos hp] at hst
                exact checkDivModAppliedFinal_rulesJ hJ hfa hwf hrc hnop hprim hAppRes hRhsRes hst
              · rw [if_neg hp] at hst; exact nomatch hst
        obtain ⟨appliedA, tp, hA, hI, hD⟩ := hstep
        obtain ⟨hrestG, hrestJ⟩ := checkDivModCertsFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hnat h
        exact ⟨by simp only [List.zip_cons_cons, List.all_cons, hg, hrestG, Bool.and_self],
          .cons hg hA hI hD hrestJ⟩

/-! ## Per-declaration step soundness for `checkDeclTrieFinal` -/

/-- **Per-declaration step soundness for `checkDeclTrieFinal`**:
every accepted declaration against shard-immutable `(ctx, limit, env)` (with
`FinalTrieInv ctx.trie`, `EnvAgree ctx.trie limit env`, `NoLateAux ctx.trie limit`,
`FinalCapsMatch ctx env`, `EnvWF env`, `RecCtorsResolved env`, and
`NatOpGuardInv env`) preserves `ctx.trie`, `limit ≤ limit'`, `EnvAgree`,
`FinalCapsMatch`, and `RecCtorsResolved`, and produces either an inert no-op
(`env' = env`) or a `Semantics.DeclRunJ J` step. -/
theorem checkDeclTrieFinal_step {J : Judgements md} (hJ : RulesPack J)
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimOpsPreserved ctx.prim env env' ∧
    (env' = env ∨
     DeclRunJ J
       (fun b nP e₂ =>
         (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
         DeclIndRunJ J env b e₂)
       env d env') := by
  have hfa : FinalEnvAgree env ctx := FinalEnvAgree.of_caps hinv hag hnla hcaps
  have hSC : StoreClosed env := StoreClosed.of_envWF hwf
  unfold checkDeclTrieFinal at h
  dsimp only at h
  simp only [keyListContainsFO_eq, evidenceDefeqOkFO_eq, natOpDepsFO_eq, natOpEquationsFO_eq,
    anchorMismatch?FO_eq, exprAllLevelParamsDefinedFO_eq, keyEqFO_eq, quotSoundAxiomCanonEqFO_eq,
    natListNodupFO_eq, basisPinHitFO_eq, indParamsOkFO_eq, constantInfoListEqFO_eq,
    quotPinHitFO_eq, keyIsCompilerTrustFO_eq, keyIsCompilerTrustAxiomFO_eq,
    keyIsCompilerTrustOpaqueFO_eq, keyIsTrustCompilerFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      cases hdef : checkDefnValFinal fuel pre ctx limit env
          { cv with type := type' } value hint with
      | error _ => simp only [hdef] at h; exact nomatch h
      | ok res =>
        obtain ⟨ctx2, limit2, env2, value'⟩ := res
        simp only [hdef] at h
        unfold checkDefnValFinal at hdef
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at hdef
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at hdef
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at hdef; exact nomatch hdef
        rw [if_neg hfvv] at hdef
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        rw [constsResolveIdx_eq hag] at hdef
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at hdef
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at hdef; exact nomatch hdef
        | ok jv =>
          simp only [hannv] at hdef
          by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
              jv.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at hdef
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdef
          obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at hdef; exact nomatch hdef
          | ok vtype =>
            simp only [hinfv] at hdef
            obtain ⟨hInfV, hvtyRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at hdef; exact nomatch hdef
            | ok bde =>
              simp only [hdev] at hdef
              cases bde with
              | false => exact nomatch hdef
              | true =>
                cases hsl : slotAdvance? ctx.trie limit
                    (.defnInfo { cv with type := type' } jv hint) with
                | none => simp only [hsl] at hdef; exact nomatch hdef
                | some lim2 =>
                  simp only [hsl] at hdef
                  have hq := SilentM.ok.inj hdef
                  have hc2 : refreshFinalEnvCaps ctx lim2 = ctx2 := congrArg Prod.fst hq
                  have hl2 : lim2 = limit2 := congrArg (fun p => p.2.1) hq
                  have he2 : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env2 :=
                    congrArg (fun p => p.2.2.1) hq
                  have hv2 : jv = value' := congrArg (fun p => p.2.2.2) hq
                  subst hc2; subst hl2; subst he2; subst hv2
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag2⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie2, hcaps2⟩ := FinalCapsMatch.refresh hag hag2 (Nat.le_succ limit) hcaps
                  have hrc2 : RecCtorsResolved ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres2 : PrimOpsPreserved ctx.prim env ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .defnInfo { cv with type := type' } jv hint) hnotPrim
                  have hvfJ : ValueFrontRunJ J env cv value type' jv :=
                    ⟨hlbv, hfvvF,
                      hJ.annot env 0 value jv hAnnV,
                      hlpv2, hcrv, vtype,
                      hJ.infer env 0 jv vtype hInfV,
                      hJ.defeq env 0 vtype type'
                        (isDefEqFinal_sound hfa hwf hrc hnop hprim hvtyRes htypeRes hdev)⟩
                  have hnat :
                      (natOpNames.contains cv.name = true →
                        natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name = true ∧
                        (natOpDeps cv.name).all
                          (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩) = true ∧
                        NatEqsRunJ J env
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2))) ∧
                      ((if natDivModNames.contains cv.name then
                        match checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                            cv.name jv with
                        | .ok _ => .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                            ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)
                        | .error _ => .error ()
                      else .ok (refreshFinalEnvCaps ctx (limit + 1), limit + 1,
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) :
                        SilentM md (FinalEnv md × Nat × Env md)) =
                        .ok (ctx', limit', env') := by
                    by_cases hno : natOpNames.contains cv.name = true
                    · rw [if_pos hno] at h
                      by_cases hev : evidenceDefeqOk ev cv.name = true
                      case neg => simp [hev] at h
                      simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      rw [natOpGuardIdx_eq hag2, allNatOpStoredOkIdx_eq hag2, substNatOpEqs_eq] at h
                      by_cases hg : (natOpGuard ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name &&
                          (natOpDeps cv.name).all
                            (natOpStoredOk ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩)) = true
                      case neg => simp [hg] at h
                      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨hg1, hg2⟩ := Bool.and_eq_true _ _ |>.mp hg
                      by_cases heqr : allNatOpEqsResolveIdx ctx.trie limit
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) = true
                      case neg => simp [heqr] at h
                      simp only [heqr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hcert : certifyNatEqsFinal fuel ctx
                          ((natOpEquations 0 cv.name).map fun eq =>
                            (Expr.substConst0 cv.name jv eq.1,
                             Expr.substConst0 cv.name jv eq.2)) with
                      | error _ => simp only [hcert] at h; exact nomatch h
                      | ok okB =>
                        simp only [hcert] at h
                        cases okB with
                        | false => exact nomatch h
                        | true =>
                          exact ⟨fun _ => ⟨hg1, hg2,
                            certifyNatEqsFinal_rulesJ hJ hfa hwf hrc hnop hprim
                              (allNatOpEqsResolveIdx_spec hag heqr) hcert⟩, h⟩
                    · rw [if_neg hno] at h
                      exact ⟨fun hc => absurd hc hno, h⟩
                  obtain ⟨hnatJ, hdiv⟩ := hnat
                  by_cases hdm : natDivModNames.contains cv.name = true
                  · rw [if_pos hdm] at hdiv
                    cases hde2 : checkDivModEvidenceFinal fuel pre ev ctx limit (limit + 1)
                        cv.name jv with
                    | error _ => simp only [hde2] at hdiv; exact nomatch hdiv
                    | ok u =>
                      cases u; simp only [hde2] at hdiv
                      have ht := SilentM.ok.inj hdiv
                      have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                      have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                      have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                        congrArg (fun p => p.2.2) ht
                      subst hcEq; subst hlEq; subst heEq
                      refine ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                        hag2, hcaps2, hrc2, hpres2,
                        Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun _ => ?_⟩⟩
                      unfold checkDivModEvidenceFinal at hde2
                      simp only [evidenceProofsFO_eq, divModCertStmtsFO_eq] at hde2
                      rw [hcaps.1, divModEnvGuardIdx_eq hag2] at hde2
                      by_cases hdg : (natLitSupported env && divModEnvGuard
                          ⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ cv.name) = true
                      case neg => simp [hdg] at hde2
                      rw [if_pos hdg] at hde2
                      obtain ⟨hnatEnv, hdg'⟩ := (Bool.and_eq_true _ _).mp hdg
                      cases hp : evidenceProofs ev cv.name with
                      | none => simp only [hp] at hde2; exact nomatch hde2
                      | some proofs =>
                        simp only [hp] at hde2
                        cases hcs : checkDivModCertsFinal fuel pre ctx limit cv.name jv
                            (divModCertStmts cv.name) proofs with
                        | error _ => simp only [hcs] at hde2; exact nomatch hde2
                        | ok okc =>
                          simp only [hcs] at hde2
                          cases okc with
                          | false => exact nomatch hde2
                          | true =>
                            obtain ⟨hcg, hcj⟩ :=
                              checkDivModCertsFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hnatEnv hcs
                            exact ⟨hdg', proofs, hcg, hcj⟩
                  · rw [if_neg hdm] at hdiv
                    have ht := SilentM.ok.inj hdiv
                    have hcEq : refreshFinalEnvCaps ctx (limit + 1) = ctx' := congrArg Prod.fst ht
                    have hlEq : limit + 1 = limit' := congrArg (fun p => p.2.1) ht
                    have heEq : (⟨.defnInfo { cv with type := type' } jv hint :: env.consts⟩ : Env md) = env' :=
                      congrArg (fun p => p.2.2) ht
                    subst hcEq; subst hlEq; subst heEq
                    exact ⟨htrie2, refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                      hag2, hcaps2, hrc2, hpres2,
                      Or.inr ⟨type', jv, hcvJ, hvfJ, rfl, hnatJ, fun hc => absurd hc hdm⟩⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : (cv.name.isCompilerTrust || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
      fun hp => hct (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cv' =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hccv
      have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
      unfold checkThmValFinal at h
      simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
      cases hst : inferFinal fuel ctx 0 type' with
      | error _ => simp only [hst] at h; exact nomatch h
      | ok stype =>
        simp only [hst] at h
        obtain ⟨hStR, hstRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim htypeRes hst
        cases hsort : ensureSortFinal fuel ctx 0 stype with
        | error _ => simp only [hsort] at h; exact nomatch h
        | ok u =>
          simp only [hsort] at h
          by_cases hz0 : Level.isAlwaysZero u = true
          case neg => simp [hz0] at h
          case pos =>
              simp only [hz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hlbv : value.looseBVarsBounded 0 = true
              case neg => simp [hlbv] at h
              simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hfvv : value.hasFvar = true
              · rw [if_pos hfvv] at h; exact nomatch h
              rw [if_neg hfvv] at h
              have hfvvF : value.hasFvar = false := by
                cases hf : value.hasFvar with
                | false => rfl
                | true => exact absurd hf hfvv
              rw [constsResolveIdx_eq hag] at h
              by_cases hcr0 : value.constsResolve env = true
              case neg => simp [hcr0] at h
              simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hannv : annotateFinal fuel ctx pre 0 value with
              | error _ => simp only [hannv] at h; exact nomatch h
              | ok jv =>
                simp only [hannv] at h
                by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
                    jv.allLevelParamsDefined cv.levelParams) = true
                case neg => simp [hlpv] at h
                simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
                obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound hfa hwf hrc hnop hcr0 hannv
                cases hinfv : inferFinal fuel ctx 0 jv with
                | error _ => simp only [hinfv] at h; exact nomatch h
                | ok vtype =>
                  simp only [hinfv] at h
                  obtain ⟨hInfV, hvtyRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim hcrv hinfv
                  cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
                  | error _ => simp only [hdev] at h; exact nomatch h
                  | ok bde =>
                    simp only [hdev] at h
                    cases bde with
                    | false => exact nomatch h
                    | true =>
                      cases hsl : slotAdvance? ctx.trie limit
                          (.thmInfo { cv with type := type' } jv) with
                      | none => simp only [hsl] at h; exact nomatch h
                      | some lim' =>
                        simp only [hsl] at h
                        have ht := SilentM.ok.inj h
                        have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                        have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                        have heEq : (⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ : Env md) = env' :=
                          congrArg (fun p => p.2.2) ht
                        subst hcEq; subst hlEq; subst heEq
                        have hsucc := slotAdvance?_eq_succ hsl
                        subst hsucc
                        obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                        obtain ⟨htrie', hcaps'⟩ :=
                          FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                        have hrc' : RecCtorsResolved ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                          hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                        have hpres' : PrimOpsPreserved ctx.prim env ⟨.thmInfo { cv with type := type' } jv :: env.consts⟩ :=
                          PrimOpsPreserved.cons_of_guard (ci := .thmInfo { cv with type := type' } jv) hnotPrim
                        refine ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                          hag', hcaps', hrc', hpres',
                          Or.inr ⟨type', jv, hcvJ,
                            ⟨stype, u,
                              hJ.infer env 0 type' stype hStR,
                              hJ.sort env 0 stype u
                                (ensureSortFinal_sound hfa hwf hrc hnop hprim hstRes hsort),
                              hJ.isZero u (Level.isAlwaysZero_sound hz0)⟩,
                            ⟨hlbv, hfvvF,
                              hJ.annot env 0 value jv hAnnV,
                              hlpv2, hcrv, vtype,
                              hJ.infer env 0 jv vtype hInfV,
                              hJ.defeq env 0 vtype type'
                                (isDefEqFinal_sound hfa hwf hrc hnop hprim hvtyRes htypeRes hdev)⟩,
                            by rw [hJ.thmValue value jv]⟩⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases hlb : value.looseBVarsBounded 0 = true
      case neg => simp [hlb] at h
      simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfv : value.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      rw [if_neg hfv] at h
      by_cases hlp : value.allLevelParamsDefined cv.levelParams = true
      case neg => simp [hlp] at h
      simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok _ =>
        simp only [hccv] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
    · rw [if_neg hct] at h
      by_cases hcta : (cv.name.isCompilerTrustAxiom || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      have hnotPrim : ¬ (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name) = true :=
        fun hp => hcta (Bool.or_eq_true _ _ |>.mpr (Or.inr hp))
      cases hccv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => simp only [hccv] at h; exact nomatch h
      | ok cv' =>
        simp only [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ := checkConstantValFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hccv
        have htypeRes : type'.constsResolve env = true := hcvJ.2.2.2.2.2.2.2.2.1
        unfold checkOpaqueValFinal at h
        simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq] at h
        by_cases hlbv : value.looseBVarsBounded 0 = true
        case neg => simp [hlbv] at h
        simp only [hlbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfvv : value.hasFvar = true
        · rw [if_pos hfvv] at h; exact nomatch h
        rw [if_neg hfvv] at h
        have hfvvF : value.hasFvar = false := by
          cases hf : value.hasFvar with
          | false => rfl
          | true => exact absurd hf hfvv
        rw [constsResolveIdx_eq hag] at h
        by_cases hcr0 : value.constsResolve env = true
        case neg => simp [hcr0] at h
        simp only [hcr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hannv : annotateFinal fuel ctx pre 0 value with
        | error _ => simp only [hannv] at h; exact nomatch h
        | ok jv =>
          simp only [hannv] at h
          by_cases hlpv : (value.allLevelParamsDefined cv.levelParams &&
              jv.allLevelParamsDefined cv.levelParams) = true
          case neg => simp [hlpv] at h
          simp only [hlpv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, hlpv2⟩ := Bool.and_eq_true _ _ |>.mp hlpv
          obtain ⟨hAnnV, hcrv⟩ := annotateFinal_sound hfa hwf hrc hnop hcr0 hannv
          cases hinfv : inferFinal fuel ctx 0 jv with
          | error _ => simp only [hinfv] at h; exact nomatch h
          | ok vtype =>
            simp only [hinfv] at h
            obtain ⟨hInfV, hvtyRes⟩ := inferFinal_sound hfa hwf hrc hnop hprim hcrv hinfv
            cases hdev : isDefEqFinal fuel ctx 0 vtype type' with
            | error _ => simp only [hdev] at h; exact nomatch h
            | ok bde =>
              simp only [hdev] at h
              cases bde with
              | false => exact nomatch h
              | true =>
                cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
                | none => simp only [hsl] at h; exact nomatch h
                | some lim' =>
                  simp only [hsl] at h
                  have ht := SilentM.ok.inj h
                  have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
                  have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
                  have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
                    congrArg (fun p => p.2.2) ht
                  subst hcEq; subst hlEq; subst heEq
                  have hsucc := slotAdvance?_eq_succ hsl
                  subst hsucc
                  obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
                  obtain ⟨htrie', hcaps'⟩ :=
                    FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
                  have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
                  have hpres' : PrimOpsPreserved ctx.prim env ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
                    PrimOpsPreserved.cons_of_guard (ci := .axiomInfo { cv with type := type' }) hnotPrim
                  exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
                    hag', hcaps', hrc', hpres',
                    Or.inr ⟨type', jv, hcvJ,
                      ⟨hlbv, hfvvF,
                        hJ.annot env 0 value jv hAnnV,
                        hlpv2, hcrv, vtype,
                        hJ.infer env 0 jv vtype hInfV,
                        hJ.defeq env 0 vtype type'
                          (isDefEqFinal_sound hfa hwf hrc hnop hprim hvtyRes htypeRes hdev)⟩,
                      rfl⟩⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : (cv.name == quotSoundName) = true
    · rw [if_pos hqs] at h
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      · rw [if_pos hpin] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
      · rw [if_neg hpin] at h; exact nomatch h
    rw [if_neg hqs] at h
    by_cases hct : cv.name.isCompilerTrustAxiom = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin, hag cv.name] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases htc : cv.name.isTrustCompiler = true
      · rw [if_pos htc] at h
        cases hccv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => simp only [hccv] at h; exact nomatch h
        | ok _ =>
          simp only [hccv] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
      · rw [if_neg htc] at h
        by_cases hnd : LevelParam.nodup cv.levelParams = true
        case neg => simp [hnd] at h
        simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlb : cv.type.looseBVarsBounded 0 = true
        case neg => simp [hlb] at h
        simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfv : cv.type.hasFvar = true
        · rw [if_pos hfv] at h; exact nomatch h
        rw [if_neg hfv] at h
        by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
        case neg => simp [hlp] at h
        simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have ht := SilentM.ok.inj h
        have hcEq : ctx = ctx' := congrArg Prod.fst ht
        have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
        have heEq : env = env' := congrArg (fun p => p.2.2) ht
        subst hcEq; subst hlEq; subst heEq
        exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
    rw [if_neg hct] at h
    by_cases hcto : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hcto] at h; exact nomatch h
    rw [if_neg hcto] at h
    cases hccv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hccv] at h; exact nomatch h
    | ok cvA =>
      simp only [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValFinal_rulesJ hJ hfa hag hwf hrc hnop hprim hccv
      rw [stdAxiomOkIdx_eq hag] at h
      by_cases hstd : stdAxiomOk env { cv with type := type' } = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo { cv with type := type' }) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
          have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
          have heEq : (⟨.axiomInfo { cv with type := type' } :: env.consts⟩ : Env md) = env' :=
            congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          have hsucc := slotAdvance?_eq_succ hsl
          subst hsucc
          obtain ⟨_, hag'⟩ := hag.step_slot hinv hsl
          obtain ⟨htrie', hcaps'⟩ :=
            FinalCapsMatch.refresh hag hag' (Nat.le_succ limit) hcaps
          have hrc' : RecCtorsResolved ⟨.axiomInfo { cv with type := type' } :: env.consts⟩ :=
            hrc.cons_nonRec (fun _ _ _ _ h0 => nomatch h0)
          exact ⟨htrie', refreshFinalEnvCaps_prim ctx (limit + 1), Nat.le_succ limit,
            hag', hcaps', hrc', PrimOpsPreserved.cons_stdAxiom hstd,
            Or.inr (Or.inr ⟨type', hcvJ, Or.inl ⟨hstd, rfl⟩⟩)⟩
      · rw [if_neg hstd] at h
        by_cases hpc : (cv.name == propextName || cv.name == choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        rw [if_neg hpc] at h
        by_cases htol : (cv.name == sorryAxName) = true
        · rw [if_pos htol] at h
          have ht := SilentM.ok.inj h
          have hcEq : ctx = ctx' := congrArg Prod.fst ht
          have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
          have heEq : env = env' := congrArg (fun p => p.2.2) ht
          subst hcEq; subst hlEq; subst heEq
          exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩
        · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
      checkBasisDeclFinal_sound hinv hag hcaps hrc h
    exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr hbr⟩
  | indDecl block nP =>
    dsimp only at h
    rw [indShapeOkIdx_eq hag] at h
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [hpin] at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      refine ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr ?_⟩
      show (match basisPinHit block with
        | some kind => DeclBasisRun env kind env'
        | none => _)
      rw [hpin]
      exact hbr
    | none =>
      simp only [hpin] at h
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [if_neg hnp] at h; exact nomatch h
      rw [if_pos hnp] at h
      have hfinish : ∀ e2,
          ((∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ e2) ∨
            DeclIndRunJ J env block e2) →
          ((let k := e2.consts.length - env.consts.length
           let added := e2.consts.take k
           if e2.consts.drop k == env.consts then
             if !addedNoBackAuxIdx ctx.trie limit added ||
                 (ctx.prim.any && constListTouchesPrimOpFO ctx.prim added) then .error ()
             else
               match slotAdvanceRev? ctx.trie limit added with
               | some limit' =>
                 if addedRecCtorsOkIdx ctx.trie limit' added then
                   .ok (refreshFinalEnvCaps ctx limit', limit', e2)
                 else .error ()
               | none => .error ()
           else .error ()) : SilentM md (FinalEnv md × Nat × Env md)) = .ok (ctx', limit', env') →
          ctx'.trie = ctx.trie ∧
          ctx'.prim = ctx.prim ∧
          limit ≤ limit' ∧
          EnvAgree ctx.trie limit' env' ∧
          FinalCapsMatch ctx' env' ∧
          RecCtorsResolved env' ∧
          PrimOpsPreserved ctx.prim env env' ∧
          (env' = env ∨
           DeclRunJ J
             (fun b nP e₂ =>
               (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
               DeclIndRunJ J env b e₂)
             env (.indDecl block nP) env') := by
        intro e2 hind hfin
        dsimp only at hfin
        generalize e2.consts.length - env.consts.length = k at hfin
        by_cases hdrop : (e2.consts.drop k == env.consts) = true
        · rw [if_pos hdrop] at hfin
          by_cases hnb : addedNoBackAuxIdx ctx.trie limit (e2.consts.take k) = true
          case neg => simp [hnb] at hfin
          simp only [hnb, Bool.not_true, Bool.false_or] at hfin
          by_cases hpr : (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (e2.consts.take k)) = true
          · rw [if_pos hpr] at hfin; exact nomatch hfin
          rw [if_neg hpr] at hfin
          cases hsl : slotAdvanceRev? ctx.trie limit (e2.consts.take k) with
          | none => simp only [hsl] at hfin; exact nomatch hfin
          | some lim' =>
            simp only [hsl] at hfin
            by_cases hrcOk : addedRecCtorsOkIdx ctx.trie lim' (e2.consts.take k) = true
            · rw [if_pos hrcOk] at hfin
              have ht := SilentM.ok.inj hfin
              have hcEq : refreshFinalEnvCaps ctx lim' = ctx' := congrArg Prod.fst ht
              have hlEq : lim' = limit' := congrArg (fun p => p.2.1) ht
              have heEq : e2 = env' := congrArg (fun p => p.2.2) ht
              subst hcEq; subst hlEq; subst heEq
              have hsplitConsts : e2.consts = e2.consts.take k ++ env.consts := by
                rw [← eq_of_beq hdrop, List.take_append_drop]
              have hsplit : e2 = ⟨e2.consts.take k ++ env.consts⟩ := by
                cases e2; simp only [Env.mk.injEq]; exact hsplitConsts
              have hle' : limit ≤ lim' := slotAdvanceList?_le hsl
              have hag' : EnvAgree ctx.trie lim' e2 := by
                rw [hsplit]
                exact hag.step_slots_rev hinv hsl
              obtain ⟨htrie', hcaps'⟩ := FinalCapsMatch.refresh hag hag' hle' hcaps
              have hpres' : PrimOpsPreserved ctx.prim env e2 := by
                rw [hsplit]; exact PrimOpsPreserved.append_of_guard hpr
              have hkeep : ∀ key, (env.find? key).isSome = true → (e2.find? key).isSome = true := by
                intro key hk
                cases hf : env.find? key with
                | none => rw [hf] at hk; exact nomatch hk
                | some ci => rw [envAgree_mono_find hag hag' hle' hf]; rfl
              have hrc' : RecCtorsResolved e2 :=
                RecCtorsResolved.of_added hag' hrc hsplitConsts hkeep hrcOk
              refine ⟨htrie', refreshFinalEnvCaps_prim ctx lim', hle', hag', hcaps', hrc', hpres', Or.inr ?_⟩
              show (match basisPinHit block with
                | some kind => DeclBasisRun env kind e2
                | none =>
                  (∃ p₀, nativeParts? nP block = some p₀ ∧ DeclNativeRunJ J env p₀ e2) ∨
                  DeclIndRunJ J env block e2)
              rw [hpin]
              exact hind
            · rw [if_neg hrcOk] at hfin; exact nomatch hfin
        · rw [if_neg hdrop] at hfin; exact nomatch hfin
      rw [nativeParts?FO_eq] at h
      cases hnat : nativeParts? nP block with
      | some p =>
        simp only [hnat] at h
        by_cases hmod : (indexedFind? ctx.trie limit (auxKey p.cvT.name .model)).isSome = true
        · rw [if_pos hmod] at h
          cases hres : checkModeledFO env block with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok e2 =>
            simp only [hres] at h
            rw [checkModeledFO_eq] at hres
            exact hfinish e2
              (Or.inr (checkModeledFast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres)) h
        · rw [if_neg hmod] at h
          cases hres : checkNativeFast env p with
          | error _ => simp only [hres] at h; exact nomatch h
          | ok e2 =>
            simp only [hres] at h
            rw [checkNativeFast_eq] at hres
            exact hfinish e2
              (Or.inl ⟨p, hnat, checkNative_fast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres⟩) h
      | none =>
        simp only [hnat] at h
        cases hres : checkModeledFO env block with
        | error _ => simp only [hres] at h; exact nomatch h
        | ok e2 =>
          simp only [hres] at h
          rw [checkModeledFO_eq] at hres
          exact hfinish e2
            (Or.inr (checkModeledFast_rulesJ (fastOpsPack_of_rulesPack hJ fastCheckFuel false) hSC hres)) h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h
    cases k with
    | type =>
      dsimp only at h
      obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hbr⟩ :=
        checkBasisDeclFinal_sound hinv hag hcaps hrc h
      exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', Or.inr hbr⟩
    | ctor | lift | ind | sound =>
      dsimp only at h
      have ht := SilentM.ok.inj h
      have hcEq : ctx = ctx' := congrArg Prod.fst ht
      have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
      have heEq : env = env' := congrArg (fun p => p.2.2) ht
      subst hcEq; subst hlEq; subst heEq
      exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc, PrimOpsPreserved.refl ctx.prim env, Or.inl rfl⟩

/-! ## Policy collapse and compositional append theorems -/

theorem checkDeclTrieFinalUnder_strict (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) (d : Declaration md) :
    checkDeclTrieFinalUnder .strict fuel pre ev st d =
      checkDeclTrieFinal fuel pre ev st d := by
  cases d <;> rfl

theorem checkDeclTrieFinalUnder_of_userAxiom?_none (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) {d : Declaration md} (h : d.userAxiom? = none) :
    checkDeclTrieFinalUnder policy fuel pre ev st d =
      checkDeclTrieFinal fuel pre ev st d := by
  cases d with
  | axiomDecl cv =>
    have he : cv.name.isCustomAxiomEligible = false := by
      cases hk : cv.name.isCustomAxiomEligible with
      | false => rfl
      | true => simp [Declaration.userAxiom?, hk] at h
    have ha : policy.admits cv.name = false :=
      Cached.AxiomPolicy.admits_of_not_eligible policy he
    simp [checkDeclTrieFinalUnder, ha]
  | _ => rfl

theorem checkDeclsTrieFinalUnderLoop_of_nil (policy : Cached.AxiomPolicy)
    (fuel : Nat) (pre : Bool) (ev : Evidences md) :
    ∀ (st : FinalEnv md × Nat × Env md) {ds : List (Declaration md)},
      userAxiomsOfDecls ds = [] →
      checkDeclsTrieFinalUnderLoop policy fuel pre ev st ds =
        checkDeclsTrieFinalLoop fuel pre ev st ds
  | _, [], _ => rfl
  | st, d :: ds, hnil => by
    unfold userAxiomsOfDecls at hnil
    simp only [List.filterMap_cons] at hnil
    cases hd : d.userAxiom? with
    | some _ => simp only [hd] at hnil; exact nomatch hnil
    | none =>
      simp only [hd] at hnil
      simp only [checkDeclsTrieFinalUnderLoop, checkDeclsTrieFinalLoop,
        checkDeclTrieFinalUnder_of_userAxiom?_none policy fuel pre ev st hd]
      cases checkDeclTrieFinal fuel pre ev st d with
      | error _ => rfl
      | ok st' => exact checkDeclsTrieFinalUnderLoop_of_nil policy fuel pre ev st' hnil

theorem checkDeclsTrieFinalLoop_append (fuel : Nat) (pre : Bool) (ev : Evidences md) :
    ∀ (ds₁ ds₂ : List (Declaration md)) (st₀ st₂ : FinalEnv md × Nat × Env md),
      checkDeclsTrieFinalLoop fuel pre ev st₀ (ds₁ ++ ds₂) = .ok st₂ ↔
        ∃ st₁, checkDeclsTrieFinalLoop fuel pre ev st₀ ds₁ = .ok st₁ ∧
          checkDeclsTrieFinalLoop fuel pre ev st₁ ds₂ = .ok st₂
  | [], ds₂, st₀, st₂ => by
    simp only [List.nil_append, checkDeclsTrieFinalLoop, SilentM.ok.injEq]
    exact ⟨fun h => ⟨st₀, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | d :: ds₁, ds₂, st₀, st₂ => by
    simp only [List.cons_append, checkDeclsTrieFinalLoop]
    cases checkDeclTrieFinal fuel pre ev st₀ d with
    | error _ => exact ⟨(fun h => nomatch h), (fun ⟨_, h1, _⟩ => nomatch h1)⟩
    | ok st' => exact checkDeclsTrieFinalLoop_append fuel pre ev ds₁ ds₂ st' st₂

end Ix.Kernel
