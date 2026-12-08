module

public import IxCK.Kernel.Env.FinalEnv
public import IxCK.Kernel.Verify.IndexedEnv
public import IxCK.Kernel.Verify.PrimOps
public import IxCK.Kernel.Verify.InstSpine
public import IxCK.Kernel.Verify.InstList
public import IxCK.Kernel.Verify.AbstractRange
public import IxCK.Kernel.Verify.SubstFast

set_option linter.unusedSimpArgs false

public section

/-!
# Soundness and counter-0 equivalence of `FinalEnv`

Proves:
* `FinalEnvAgree env ctx`: limit-free lookups in `ctx.trie` agree with `env` on
  all keys resolved in `env`, on projection tables and recursor projections of
  structures resolved in `env`, and on the three monotone capability flags
  (`hasNat`, `hasStr`, `hasPUnit`).
* `NoLateAux final limit` and its backward induction lemmas (`of_bound`,
  `step_nonAux`, `step_added`, `step_basis`), establishing `FinalEnvAgree` at
  every prefix step of a shard without passing `limit` into `CoreFinal`.
* `refreshFinalEnvCaps_spec`: capability refresh is monotone, preserves
  `ctx.trie`, and tracks `(natLitSupported, strLitSupported, punitReady)`.
* `constsResolve` closure lemmas under substitution, abstraction, unfolding,
  literal expansion, `Nat` operations, projection tables, and η-projections.
* Exact agreement of every `*Final` helper both with `env` (under
  `FinalEnvAgree ∧ EnvWF ∧ constsResolve`) and with its `*Idx` twin at
  `limit = 0` (under `AllZeroSlots`).
-/

namespace Ix.Kernel

/-! ## `punitReady` agreement and monotonicity -/

theorem punitReadyIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    punitReadyIdx final limit = punitReady env := by
  unfold punitReadyIdx punitReady
  rw [hag punitName, hag punitRecName]
  cases env.find? punitName with
  | none => rfl
  | some ci₁ =>
    cases ci₁ with
    | indInfo _ _ =>
      dsimp only
      cases env.find? punitRecName with
      | none => rfl
      | some ci₂ =>
        cases ci₂ with
        | recInfo _ mI rP rules =>
          cases rules with
          | nil => rfl
          | cons r rest =>
            cases rest with
            | nil => simp only [natBeq_eq_beq]
            | cons _ _ => rfl
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
        | projInfo _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

theorem envAgree_mono_find {final : FinalTrie md} {limit limit' : Nat} {env env' : Env md}
    (hag : EnvAgree final limit env) (hag' : EnvAgree final limit' env') (hle : limit ≤ limit')
    {k : Key md} {ci : ConstantInfo md} (h : env.find? k = some ci) :
    env'.find? k = some ci := by
  rw [← hag k] at h
  rw [← hag' k]
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    obtain ⟨c, ci'⟩ := p
    rw [hf] at h
    dsimp only at h ⊢
    by_cases hc : c ≤ limit
    · rw [if_pos hc] at h
      rw [if_pos (Nat.le_trans hc hle)]
      exact h
    · rw [if_neg hc] at h; exact nomatch h

theorem natLitSupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (h : natLitSupported env = true) : natLitSupported env' = true := by
  unfold natLitSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hf : env.find? natName with
    | none => rw [hf] at h1; exact nomatch h1
    | some ci => rw [hf] at h1; rw [hext _ _ hf]; exact h1
  · cases hf : env.find? natZeroName with
    | none => rw [hf] at h2; exact nomatch h2
    | some ci => rw [hf] at h2; rw [hext _ _ hf]; exact h2
  · cases hf : env.find? natSuccName with
    | none => rw [hf] at h3; exact nomatch h3
    | some ci => rw [hf] at h3; rw [hext _ _ hf]; exact h3

theorem strLitSupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (h : strLitSupported env = true) : strLitSupported env' = true := by
  unfold strLitSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨natLitSupported_mono hext h1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hf : env.find? stringName with
    | none => rw [hf] at h2; exact nomatch h2
    | some ci => rw [hf] at h2; rw [hext _ _ hf]; exact h2
  · cases hf : env.find? stringOfListName with
    | none => rw [hf] at h3; exact nomatch h3
    | some ci => rw [hf] at h3; rw [hext _ _ hf]; exact h3
  · cases hf : env.find? listName with
    | none => rw [hf] at h4; exact nomatch h4
    | some ci => rw [hf] at h4; rw [hext _ _ hf]; exact h4
  · cases hf : env.find? listNilName with
    | none => rw [hf] at h5; exact nomatch h5
    | some ci => rw [hf] at h5; rw [hext _ _ hf]; exact h5
  · cases hf : env.find? listConsName with
    | none => rw [hf] at h6; exact nomatch h6
    | some ci => rw [hf] at h6; rw [hext _ _ hf]; exact h6
  · cases hf : env.find? charName with
    | none => rw [hf] at h7; exact nomatch h7
    | some ci => rw [hf] at h7; rw [hext _ _ hf]; exact h7
  · cases hf : env.find? charOfNatName with
    | none => rw [hf] at h8; exact nomatch h8
    | some ci => rw [hf] at h8; rw [hext _ _ hf]; exact h8

theorem punitReady_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (h : punitReady env = true) : punitReady env' = true := by
  unfold punitReady at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · cases hf : env.find? punitName with
    | none => rw [hf] at h1; exact nomatch h1
    | some ci => rw [hf] at h1; rw [hext _ _ hf]; exact h1
  · cases hf : env.find? punitRecName with
    | none => rw [hf] at h2; exact nomatch h2
    | some ci => rw [hf] at h2; rw [hext _ _ hf]; exact h2

theorem refreshFinalEnvCaps_trie (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).trie = ctx.trie := by
  cases ctx with
  | mk trie hasNat caps =>
    cases caps with
    | basic hStr0 hPUnit0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · split <;> rfl
    | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · by_cases hsame : (boolEqFO (hasNat || natLitSupportedIdx trie limit) hasNat &&
            boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
            boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
            boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
            boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
            boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
            boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
        · rw [if_pos hsame]
        · rw [if_neg hsame]

theorem refreshFinalEnvCaps_prim (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).prim = ctx.prim := by
  cases ctx with
  | mk trie hasNat caps =>
    cases caps with
    | basic hStr0 hPUnit0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · split <;> rfl
    | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · by_cases hsame : (boolEqFO (hasNat || natLitSupportedIdx trie limit) hasNat &&
            boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
            boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
            boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
            boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
            boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
            boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
        · rw [if_pos hsame]
        · rw [if_neg hsame]; rfl

theorem refreshFinalEnvCaps_natOps (ctx : FinalEnv md) (limit : Nat) :
    (refreshFinalEnvCaps ctx limit).natOps = ctx.natOps := by
  cases ctx with
  | mk trie hasNat caps =>
    cases caps with
    | basic hStr0 hPUnit0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · split <;> rfl
    | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
      unfold refreshFinalEnvCaps
      dsimp only
      split
      · rfl
      · by_cases hsame : (boolEqFO (hasNat || natLitSupportedIdx trie limit) hasNat &&
            boolEqFO (hStr0 || strLitSupportedIdx trie limit) hStr0 &&
            boolEqFO (hPUnit0 || punitReadyIdx trie limit) hPUnit0 &&
            boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx trie limit else false) hInt0 &&
            boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx trie limit else false) hBool0 &&
            boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx trie limit else false) hToBA0 &&
            boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx trie limit else false) hDecEq0) = true
        · rw [if_pos hsame]
        · rw [if_neg hsame]; rfl

theorem disableNatOpsFinalEnv_trie (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).trie = ctx.trie := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_prim (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).prim = ctx.prim := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasNat (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasNat = ctx.hasNat := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasStr (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasStr = ctx.hasStr := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasPUnit (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasPUnit = ctx.hasPUnit := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasIntCtors (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasIntCtors = ctx.hasIntCtors := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasBoolCtors (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasBoolCtors = ctx.hasBoolCtors := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasStrToBA (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasStrToBA = ctx.hasStrToBA := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_hasStrDecEq (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).hasStrDecEq = ctx.hasStrDecEq := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem disableNatOpsFinalEnv_natOps (ctx : FinalEnv md) :
    (disableNatOpsFinalEnv ctx).natOps = false := by
  cases ctx with | mk t hn c => cases c with | basic _ _ b | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl

theorem refreshFinalEnvCaps_spec {ctx : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    (hag : EnvAgree ctx.trie limit env) (hag' : EnvAgree ctx.trie limit' env')
    (hle : limit ≤ limit')
    (hNat : ctx.hasNat = natLitSupported env)
    (hStr : ctx.hasStr = strLitSupported env)
    (hPUnit : ctx.hasPUnit = punitReady env)
    (hInt : ctx.prim.int = true → ctx.hasIntCtors = intCtorsSupported env)
    (hBool : ctx.prim.bitVec = true → ctx.hasBoolCtors = boolCtorsSupported env)
    (hToBA : ctx.prim.str = true → ctx.hasStrToBA = strToBASupported env)
    (hDecEq : ctx.prim.str = true → ctx.hasStrDecEq = strDecEqSupported env) :
    let ctx' := refreshFinalEnvCaps ctx limit'
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    ctx'.hasNat = natLitSupported env' ∧
    ctx'.hasStr = strLitSupported env' ∧
    ctx'.hasPUnit = punitReady env' ∧
    (ctx'.prim.int = true → ctx'.hasIntCtors = intCtorsSupported env') ∧
    (ctx'.prim.bitVec = true → ctx'.hasBoolCtors = boolCtorsSupported env') ∧
    (ctx'.prim.str = true → ctx'.hasStrToBA = strToBASupported env') ∧
    (ctx'.prim.str = true → ctx'.hasStrDecEq = strDecEqSupported env') := by
  have hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci :=
    fun _ _ hf => envAgree_mono_find hag hag' hle hf
  have hNatEq : (ctx.hasNat || natLitSupportedIdx ctx.trie limit') = natLitSupported env' := by
    rw [natLitSupportedIdx_eq hag']
    cases hn : ctx.hasNat with
    | false => rfl
    | true => exact (natLitSupported_mono hext (hNat ▸ hn)).symm
  have hStrEq : (ctx.hasStr || strLitSupportedIdx ctx.trie limit') = strLitSupported env' := by
    rw [strLitSupportedIdx_eq hag']
    cases hs : ctx.hasStr with
    | false => rfl
    | true => exact (strLitSupported_mono hext (hStr ▸ hs)).symm
  have hPUnitEq : (ctx.hasPUnit || punitReadyIdx ctx.trie limit') = punitReady env' := by
    rw [punitReadyIdx_eq hag']
    cases hp : ctx.hasPUnit with
    | false => rfl
    | true => exact (punitReady_mono hext (hPUnit ▸ hp)).symm
  have hIntEq : ctx.prim.int = true →
      (ctx.hasIntCtors || intCtorsSupportedIdx ctx.trie limit') = intCtorsSupported env' := by
    intro hi
    rw [intCtorsSupportedIdx_eq hag']
    cases h : ctx.hasIntCtors with
    | false => rfl
    | true =>
      exact (intCtorsSupported_mono hext (natLitSupported_mono hext) (hInt hi ▸ h)).symm
  have hBoolEq : ctx.prim.bitVec = true →
      (ctx.hasBoolCtors || boolCtorsSupportedIdx ctx.trie limit') = boolCtorsSupported env' := by
    intro hb
    rw [boolCtorsSupportedIdx_eq hag']
    cases h : ctx.hasBoolCtors with
    | false => rfl
    | true => exact (boolCtorsSupported_mono hext (hBool hb ▸ h)).symm
  have hToBAEq : ctx.prim.str = true →
      (ctx.hasStrToBA || strToBASupportedIdx ctx.trie limit') = strToBASupported env' := by
    intro hs
    rw [strToBASupportedIdx_eq hag']
    cases h : ctx.hasStrToBA with
    | false => rfl
    | true =>
      exact (strToBASupported_mono hext (strLitSupported_mono hext) (hToBA hs ▸ h)).symm
  have hDecEqEq : ctx.prim.str = true →
      (ctx.hasStrDecEq || strDecEqSupportedIdx ctx.trie limit') = strDecEqSupported env' := by
    intro hs
    rw [strDecEqSupportedIdx_eq hag']
    cases h : ctx.hasStrDecEq with
    | false => rfl
    | true =>
      exact (strDecEqSupported_mono hext (strLitSupported_mono hext) (hDecEq hs ▸ h)).symm
  dsimp only
  unfold refreshFinalEnvCaps
  cases hc : ctx.caps with
  | basic hStr0 hPUnit0 hNatOps =>
    have hStr0Eq : ctx.hasStr = hStr0 := by simp [FinalEnv.hasStr, hc]
    have hPUnit0Eq : ctx.hasPUnit = hPUnit0 := by simp [FinalEnv.hasPUnit, hc]
    have hPrim0Eq : ctx.prim = PrimEnable.none := by simp [FinalEnv.prim, hc]
    rw [hStr0Eq] at hStr hStrEq
    rw [hPUnit0Eq] at hPUnit hPUnitEq
    dsimp only
    by_cases hall : (ctx.hasNat && hStr0 && hPUnit0) = true
    · rw [if_pos hall]
      simp only [Bool.and_eq_true] at hall
      rcases hall with ⟨⟨h1, h2⟩, h3⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_,
        (fun hi => by rw [hPrim0Eq] at hi; exact nomatch hi),
        (fun hb => by rw [hPrim0Eq] at hb; exact nomatch hb),
        (fun hs => by rw [hPrim0Eq] at hs; exact nomatch hs),
        (fun hs => by rw [hPrim0Eq] at hs; exact nomatch hs)⟩
      · rw [h1]; exact (natLitSupported_mono hext (hNat ▸ h1)).symm
      · rw [hStr0Eq, h2]; exact (strLitSupported_mono hext (hStr ▸ h2)).symm
      · rw [hPUnit0Eq, h3]; exact (punitReady_mono hext (hPUnit ▸ h3)).symm
    · rw [if_neg hall]
      by_cases hsame : (boolEqFO (ctx.hasNat || natLitSupportedIdx ctx.trie limit') ctx.hasNat &&
          boolEqFO (hStr0 || strLitSupportedIdx ctx.trie limit') hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx ctx.trie limit') hPUnit0) = true
      · rw [if_pos hsame]
        simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at hsame
        rcases hsame with ⟨⟨e1, e2⟩, e3⟩
        exact ⟨rfl, rfl, e1.symm.trans hNatEq, hStr0Eq.trans (e2.symm.trans hStrEq),
          hPUnit0Eq.trans (e3.symm.trans hPUnitEq),
          (fun hi => by rw [hPrim0Eq] at hi; exact nomatch hi),
          (fun hb => by rw [hPrim0Eq] at hb; exact nomatch hb),
          (fun hs => by rw [hPrim0Eq] at hs; exact nomatch hs),
          (fun hs => by rw [hPrim0Eq] at hs; exact nomatch hs)⟩
      · rw [if_neg hsame]
        refine ⟨rfl, ?_, hNatEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hPrim0Eq.symm
        · exact hStrEq
        · exact hPUnitEq
        · intro hi; exact nomatch hi
        · intro hb; exact nomatch hb
        · intro hs; exact nomatch hs
        · intro hs; exact nomatch hs
  | withPrim hStr0 hPUnit0 prim hInt0 hBool0 hToBA0 hDecEq0 hNatOps =>
    have hStr0Eq : ctx.hasStr = hStr0 := by simp [FinalEnv.hasStr, hc]
    have hPUnit0Eq : ctx.hasPUnit = hPUnit0 := by simp [FinalEnv.hasPUnit, hc]
    have hPrim0Eq : ctx.prim = prim := by simp [FinalEnv.prim, hc]
    have hInt0Eq : ctx.hasIntCtors = hInt0 := by simp [FinalEnv.hasIntCtors, hc]
    have hBool0Eq : ctx.hasBoolCtors = hBool0 := by simp [FinalEnv.hasBoolCtors, hc]
    have hToBA0Eq : ctx.hasStrToBA = hToBA0 := by simp [FinalEnv.hasStrToBA, hc]
    have hDecEq0Eq : ctx.hasStrDecEq = hDecEq0 := by simp [FinalEnv.hasStrDecEq, hc]
    rw [hStr0Eq] at hStr hStrEq
    rw [hPUnit0Eq] at hPUnit hPUnitEq
    rw [hPrim0Eq, hInt0Eq] at hInt hIntEq
    rw [hPrim0Eq, hBool0Eq] at hBool hBoolEq
    rw [hPrim0Eq, hToBA0Eq] at hToBA hToBAEq
    rw [hPrim0Eq, hDecEq0Eq] at hDecEq hDecEqEq
    dsimp only
    by_cases hall : (ctx.hasNat && hStr0 && hPUnit0 &&
        (!prim.int || hInt0) &&
        (!prim.bitVec || hBool0) &&
        (!prim.str || (hToBA0 && hDecEq0))) = true
    · rw [if_pos hall]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
      rcases hall with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact (natLitSupported_mono hext (hNat ▸ h1)).symm
      · rw [hStr0Eq, h2]; exact (strLitSupported_mono hext (hStr ▸ h2)).symm
      · rw [hPUnit0Eq, h3]; exact (punitReady_mono hext (hPUnit ▸ h3)).symm
      · intro hi
        rw [hPrim0Eq] at hi
        rcases h4 with h4f | h4t
        · rw [hi] at h4f; exact nomatch h4f
        · rw [hInt0Eq, h4t]; exact (intCtorsSupported_mono hext (natLitSupported_mono hext) (hInt hi ▸ h4t)).symm
      · intro hb
        rw [hPrim0Eq] at hb
        rcases h5 with h5f | h5t
        · rw [hb] at h5f; exact nomatch h5f
        · rw [hBool0Eq, h5t]; exact (boolCtorsSupported_mono hext (hBool hb ▸ h5t)).symm
      · intro hs
        rw [hPrim0Eq] at hs
        rcases h6 with h6f | ⟨h6a, _⟩
        · rw [hs] at h6f; exact nomatch h6f
        · rw [hToBA0Eq, h6a]; exact (strToBASupported_mono hext (strLitSupported_mono hext) (hToBA hs ▸ h6a)).symm
      · intro hs
        rw [hPrim0Eq] at hs
        rcases h6 with h6f | ⟨_, h6b⟩
        · rw [hs] at h6f; exact nomatch h6f
        · rw [hDecEq0Eq, h6b]; exact (strDecEqSupported_mono hext (strLitSupported_mono hext) (hDecEq hs ▸ h6b)).symm
    · rw [if_neg hall]
      by_cases hsame : (boolEqFO (ctx.hasNat || natLitSupportedIdx ctx.trie limit') ctx.hasNat &&
          boolEqFO (hStr0 || strLitSupportedIdx ctx.trie limit') hStr0 &&
          boolEqFO (hPUnit0 || punitReadyIdx ctx.trie limit') hPUnit0 &&
          boolEqFO (if prim.int then hInt0 || intCtorsSupportedIdx ctx.trie limit' else false) hInt0 &&
          boolEqFO (if prim.bitVec then hBool0 || boolCtorsSupportedIdx ctx.trie limit' else false) hBool0 &&
          boolEqFO (if prim.str then hToBA0 || strToBASupportedIdx ctx.trie limit' else false) hToBA0 &&
          boolEqFO (if prim.str then hDecEq0 || strDecEqSupportedIdx ctx.trie limit' else false) hDecEq0) = true
      · rw [if_pos hsame]
        simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at hsame
        rcases hsame with ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
        refine ⟨rfl, rfl, e1.symm.trans hNatEq, hStr0Eq.trans (e2.symm.trans hStrEq),
          hPUnit0Eq.trans (e3.symm.trans hPUnitEq),
          (fun hi => ?_), (fun hb => ?_), (fun hs => ?_), (fun hs => ?_)⟩
        · rw [hPrim0Eq] at hi; rw [if_pos hi] at e4; exact hInt0Eq.trans (e4.symm.trans (hIntEq hi))
        · rw [hPrim0Eq] at hb; rw [if_pos hb] at e5; exact hBool0Eq.trans (e5.symm.trans (hBoolEq hb))
        · rw [hPrim0Eq] at hs; rw [if_pos hs] at e6; exact hToBA0Eq.trans (e6.symm.trans (hToBAEq hs))
        · rw [hPrim0Eq] at hs; rw [if_pos hs] at e7; exact hDecEq0Eq.trans (e7.symm.trans (hDecEqEq hs))
      · rw [if_neg hsame]
        refine ⟨rfl, hPrim0Eq.symm, hNatEq, hStrEq, hPUnitEq,
          (fun hi => ?_), (fun hb => ?_), (fun hs => ?_), (fun hs => ?_)⟩
        · dsimp only [FinalEnv.prim, FinalEnv.hasIntCtors] at hi ⊢; rw [if_pos hi]; exact hIntEq hi
        · dsimp only [FinalEnv.prim, FinalEnv.hasBoolCtors] at hb ⊢; rw [if_pos hb]; exact hBoolEq hb
        · dsimp only [FinalEnv.prim, FinalEnv.hasStrToBA] at hs ⊢; rw [if_pos hs]; exact hToBAEq hs
        · dsimp only [FinalEnv.prim, FinalEnv.hasStrDecEq] at hs ⊢; rw [if_pos hs]; exact hDecEqEq hs

/-! ## `AllZeroSlots` for counter-`0` tries (`mkTrieOfEnv`, overlays) -/

/-- Every entry stored in `t` carries counter `0`. -/
@[expose] def AllZeroSlots (t : FinalTrie md) : Prop :=
  ∀ k c ci, t.find? k = some (c, ci) → c = 0

theorem AllZeroSlots.empty : AllZeroSlots (KeyTrie.empty : FinalTrie md) := by
  intro k c ci h; rw [KeyTrie.find?_empty] at h; exact nomatch h

theorem AllZeroSlots.overlay {t : FinalTrie md} (hwf : t.WF) (hz : AllZeroSlots t)
    (ci : ConstantInfo md) : AllZeroSlots (t.overlay ci) := by
  intro k c ci' hk
  unfold FinalTrie.overlay at hk
  rw [KeyTrie.find?_insert hwf] at hk
  by_cases heq : k = ci.name
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
    exact hk.1.symm
  · have hne : (k == ci.name) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
    exact hz k c ci' hk

theorem AllZeroSlots.overlayList {t : FinalTrie md} (hwf : t.WF) (hz : AllZeroSlots t) :
    ∀ cis : List (ConstantInfo md), AllZeroSlots (t.overlayList cis)
  | [] => hz
  | ci :: rest =>
    AllZeroSlots.overlay (FinalTrie.WF_overlayList hwf rest)
      (AllZeroSlots.overlayList hwf hz rest) ci

theorem AllZeroSlots.mkTrieOfEnv (env₀ : Env md) : AllZeroSlots (mkTrieOfEnv env₀) :=
  AllZeroSlots.overlayList KeyTrie.WF_empty AllZeroSlots.empty env₀.consts

theorem AllZeroSlots.finalFind?_eq {t : FinalTrie md} (hz : AllZeroSlots t) (k : Key md) :
    finalFind? t k = indexedFind? t 0 k := by
  unfold finalFind? indexedFind?
  cases hf : t.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, ci⟩ := p
    have hc := hz k c ci hf
    subst hc; rfl

theorem AllZeroSlots.finalFindProj?_eq {t : FinalTrie md} (hz : AllZeroSlots t)
    (sn : Key md) (idx : Nat) :
    finalFindProj? t sn idx = indexedFindProj? t 0 sn idx := by
  unfold finalFindProj? indexedFindProj?
  rw [hz.finalFind?_eq]
  cases indexedFind? t 0 (projTableName sn) with
  | none => rfl
  | some ci => cases ci <;> rfl

/-! ## `FinalEnvAgree`, `NoLateAux`, `RecCtorsResolved`, and `NatOpGuardInv` -/

/-- Projection-recursor extraction used by `recSlotsAllFinal` and `structEtaProjCertsFinal`. -/
@[expose] def recInfoOnly : Option (ConstantInfo md) → Option (ConstantInfo md)
  | some (.recInfo cv mI rP rules) => some (.recInfo cv mI rP rules)
  | _ => none

/-- Limit-free lookup agreement between a prefix environment `env` and a shard-wide
`ctx : FinalEnv md`. -/
structure FinalEnvAgree (env : Env md) (ctx : FinalEnv md) : Prop where
  find : ∀ {k : Key md} {c : ConstantInfo md},
    env.find? k = some c → finalFind? ctx.trie k = some c
  findProj : ∀ {sn : Key md} {i : Nat},
    (env.find? sn).isSome = true →
    finalFindProj? ctx.trie sn i = env.findProj? sn i
  projFn : ∀ {T : Key md} {j : Nat},
    (env.find? T).isSome = true →
    recInfoOnly (finalFind? ctx.trie (projFnName T j)) =
      recInfoOnly (env.find? (projFnName T j))
  hasNat : ctx.hasNat = natLitSupported env
  hasStr : ctx.hasStr = strLitSupported env
  hasPUnit : ctx.hasPUnit = punitReady env
  hasIntCtors : ctx.prim.int = true → ctx.hasIntCtors = intCtorsSupported env
  hasBoolCtors : ctx.prim.bitVec = true → ctx.hasBoolCtors = boolCtorsSupported env
  hasStrToBA : ctx.prim.str = true → ctx.hasStrToBA = strToBASupported env
  hasStrDecEq : ctx.prim.str = true → ctx.hasStrDecEq = strDecEqSupported env

theorem FinalEnvAgree.find_of_isSome {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {k : Key md} (hk : (env.find? k).isSome = true) :
    finalFind? ctx.trie k = env.find? k := by
  cases hf : env.find? k with
  | none => rw [hf] at hk; exact nomatch hk
  | some c => exact hfa.find hf

theorem FinalEnvAgree.of_allZero {t : FinalTrie md} {env : Env md}
    (hz : AllZeroSlots t) (hag : EnvAgree t 0 env) :
    FinalEnvAgree env (mkFinalEnvAt0 t) where
  find := fun {k _} h => by dsimp only [mkFinalEnvAt0, mkFinalEnv, mkFinalEnvWith]; rw [hz.finalFind?_eq, hag k, h]
  findProj := fun {sn i} _ => by
    dsimp only [mkFinalEnvAt0, mkFinalEnv, mkFinalEnvWith]
    rw [hz.finalFindProj?_eq, EnvAgree.findProj?_eq hag]
  projFn := fun {T j} _ => by dsimp only [mkFinalEnvAt0, mkFinalEnv, mkFinalEnvWith]; rw [hz.finalFind?_eq, hag]
  hasNat := natLitSupportedIdx_eq hag
  hasStr := strLitSupportedIdx_eq hag
  hasPUnit := punitReadyIdx_eq hag
  hasIntCtors := nofun
  hasBoolCtors := nofun
  hasStrToBA := nofun
  hasStrDecEq := nofun

/-- Backward-looking invariant: no entry in `final` installed strictly after
`limit` can attach a `.projInfo` table or a `projFnName` `.recInfo` to a type
that is already installed at or below `limit`. -/
@[expose] def NoLateAux (final : FinalTrie md) (limit : Nat) : Prop :=
  ∀ (k : Key md) (c : Nat) (ci : ConstantInfo md),
    final.find? k = some (c, ci) → limit < c →
    (∀ tbl, ci = .projInfo tbl → (indexedFind? final limit tbl.structName).isNone = true) ∧
    (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules →
      cv.name = projFnName T j → (indexedFind? final limit T).isNone = true)

theorem NoLateAux.of_bound {final : FinalTrie md} {limit : Nat}
    (hb : ∀ k c ci, final.find? k = some (c, ci) → c ≤ limit) :
    NoLateAux final limit := by
  intro k c ci hf hlt
  have hle := hb k c ci hf
  omega

/-- Construct `FinalEnvAgree env ctx` from `FinalTrieInv`, `EnvAgree`, `NoLateAux`,
and capability flag agreement. -/
theorem FinalEnvAgree.of_envAgree {env : Env md} {ctx : FinalEnv md} {limit : Nat}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hnla : NoLateAux ctx.trie limit)
    (hNat : ctx.hasNat = natLitSupported env)
    (hStr : ctx.hasStr = strLitSupported env)
    (hPUnit : ctx.hasPUnit = punitReady env)
    (hInt : ctx.prim.int = true → ctx.hasIntCtors = intCtorsSupported env)
    (hBool : ctx.prim.bitVec = true → ctx.hasBoolCtors = boolCtorsSupported env)
    (hToBA : ctx.prim.str = true → ctx.hasStrToBA = strToBASupported env)
    (hDecEq : ctx.prim.str = true → ctx.hasStrDecEq = strDecEqSupported env) :
    FinalEnvAgree env ctx where
  find := fun {k c} hf => by
    rw [← hag k] at hf
    unfold indexedFind? at hf
    unfold finalFind?
    cases ht : ctx.trie.find? k with
    | none => rw [ht] at hf; exact nomatch hf
    | some p =>
      obtain ⟨c0, ci0⟩ := p
      rw [ht] at hf
      dsimp only at hf ⊢
      by_cases hle : c0 ≤ limit
      · rw [if_pos hle] at hf; exact hf
      · rw [if_neg hle] at hf; exact nomatch hf
  findProj := fun {sn i} hsn => by
    unfold finalFindProj? Env.findProj?
    rw [← hag (projTableName sn)]
    unfold finalFind? indexedFind?
    cases ht : ctx.trie.find? (projTableName sn) with
    | none => rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      dsimp only
      by_cases hle : c ≤ limit
      · rw [if_pos hle]
        cases ci <;> rfl
      · rw [if_neg hle]
        cases ci with
        | projInfo tbl =>
          have hnm : ConstantInfo.name (.projInfo tbl) = projTableName sn :=
            hinv.nameEq (projTableName sn) c (.projInfo tbl) ht
          have hsnEq : tbl.structName = sn := projTableName_inj hnm
          have hnone := (hnla _ c (.projInfo tbl) ht (by omega)).1 tbl rfl
          rw [hsnEq, hag sn] at hnone
          cases hf : env.find? sn with
          | none => rw [hf] at hsn; exact nomatch hsn
          | some _ => rw [hf] at hnone; exact nomatch hnone
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
        | recInfo _ _ _ _ => rfl
  projFn := fun {T j} hT => by
    rw [← hag (projFnName T j)]
    unfold finalFind? indexedFind? recInfoOnly
    cases ht : ctx.trie.find? (projFnName T j) with
    | none => rfl
    | some p =>
      obtain ⟨c, ci⟩ := p
      dsimp only
      by_cases hle : c ≤ limit
      · rw [if_pos hle]
      · rw [if_neg hle]
        cases ci with
        | recInfo cv mI rP rules =>
          have hnm : cv.name = projFnName T j :=
            hinv.nameEq (projFnName T j) c (.recInfo cv mI rP rules) ht
          have hnone := (hnla _ c (.recInfo cv mI rP rules) ht (by omega)).2 cv mI rP rules T j rfl hnm
          rw [hag T] at hnone
          cases hf : env.find? T with
          | none => rw [hf] at hT; exact nomatch hT
          | some _ => rw [hf] at hnone; exact nomatch hnone
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
        | projInfo _ => rfl
  hasNat := hNat
  hasStr := hStr
  hasPUnit := hPUnit
  hasIntCtors := hInt
  hasBoolCtors := hBool
  hasStrToBA := hToBA
  hasStrDecEq := hDecEq

private theorem indexedFind?_isNone_of_le {final : FinalTrie md} {limit limit' : Nat}
    (hle : limit ≤ limit') {k : Key md}
    (h : (indexedFind? final limit' k).isNone = true) :
    (indexedFind? final limit k).isNone = true := by
  unfold indexedFind? at h ⊢
  cases hf : final.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c0, ci0⟩ := p
    rw [hf] at h
    dsimp only at h ⊢
    by_cases h1 : c0 ≤ limit
    · rw [if_pos (Nat.le_trans h1 hle)] at h; exact nomatch h
    · rw [if_neg h1]; rfl

theorem slotAdvance?_eq_succ {final : FinalTrie md} {limit limit' : Nat} {ci : ConstantInfo md}
    (hsl : slotAdvance? final limit ci = some limit') : limit' = limit + 1 := by
  unfold slotAdvance? at hsl
  cases hf : final.find? ci.name with
  | none => rw [hf] at hsl; exact nomatch hsl
  | some p =>
    obtain ⟨c0, ci0⟩ := p
    rw [hf] at hsl
    dsimp only at hsl
    split at hsl
    · exact (Option.some.inj hsl).symm
    · exact nomatch hsl

theorem NoLateAux.step_slot {final : FinalTrie md} (hinv : FinalTrieInv final)
    {limit : Nat} {ci : ConstantInfo md}
    (hsl : slotAdvance? final limit ci = some (limit + 1))
    (hok : (∀ tbl, ci = .projInfo tbl → (indexedFind? final limit tbl.structName).isNone = true) ∧
           (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules →
             cv.name = projFnName T j → (indexedFind? final limit T).isNone = true))
    (hnext : NoLateAux final (limit + 1)) :
    NoLateAux final limit := by
  intro k c ci' hk hlt
  by_cases hc : c = limit + 1
  · subst hc
    unfold slotAdvance? at hsl
    cases hf : final.find? ci.name with
    | none => rw [hf] at hsl; exact nomatch hsl
    | some p =>
      obtain ⟨c0, ci0⟩ := p
      rw [hf] at hsl
      dsimp only at hsl
      by_cases hcond : (Nat.beq c0 (limit + 1) && constantInfoEqFO ci0 ci) = true
      · rw [if_pos hcond] at hsl
        simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hcond
        obtain ⟨hp1, hp2⟩ := hcond
        have hkEq : k = ci.name := hinv.unique k ci.name (limit + 1) ci' ci0 hk (hp1 ▸ hf)
        subst hkEq
        rw [hf] at hk
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
        rw [hp2]
        exact hok
      · rw [if_neg hcond] at hsl; exact nomatch hsl
  · have hlt' : limit + 1 < c := by omega
    have hn := hnext k c ci' hk hlt'
    exact ⟨fun tbl h => indexedFind?_isNone_of_le (Nat.le_succ limit) (hn.1 tbl h),
      fun cv mI rP rules T j h1 h2 =>
        indexedFind?_isNone_of_le (Nat.le_succ limit) (hn.2 cv mI rP rules T j h1 h2)⟩

theorem NoLateAux.step_nonAux {final : FinalTrie md} (hinv : FinalTrieInv final)
    {limit : Nat} {ci : ConstantInfo md}
    (hsl : slotAdvance? final limit ci = some (limit + 1))
    (hnp : ∀ tbl, ci ≠ .projInfo tbl)
    (hnr : ∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules)
    (hnext : NoLateAux final (limit + 1)) :
    NoLateAux final limit :=
  NoLateAux.step_slot hinv hsl
    ⟨fun tbl h => absurd h (hnp tbl), fun cv mI rP rules _ _ h _ => absurd h (hnr cv mI rP rules)⟩
    hnext

theorem addedNoBackAuxOneIdx_spec {final : FinalTrie md} {limit : Nat}
    {ci : ConstantInfo md} (h : addedNoBackAuxOneIdx final limit ci = true) :
    (∀ tbl, ci = .projInfo tbl → (indexedFind? final limit tbl.structName).isNone = true) ∧
    (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules →
      cv.name = projFnName T j → (indexedFind? final limit T).isNone = true) := by
  refine ⟨fun tbl heq => ?_, fun cv mI rP rules T j heq hnm => ?_⟩
  · subst heq; exact h
  · subst heq
    unfold addedNoBackAuxOneIdx at h
    dsimp only at h
    rw [hnm] at h
    exact h

theorem addedNoBackAuxIdx_mem {final : FinalTrie md} {limit : Nat} :
    ∀ {cis : List (ConstantInfo md)}, addedNoBackAuxIdx final limit cis = true →
      ∀ ci ∈ cis,
        (∀ tbl, ci = .projInfo tbl → (indexedFind? final limit tbl.structName).isNone = true) ∧
        (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules →
          cv.name = projFnName T j → (indexedFind? final limit T).isNone = true)
  | [], _, _, hmem => nomatch hmem
  | ci :: rest, h, ci', hmem => by
    simp only [addedNoBackAuxIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact addedNoBackAuxOneIdx_spec h.1
    · exact addedNoBackAuxIdx_mem h.2 ci' hrest

theorem NoLateAux.step_slots {final : FinalTrie md} (hinv : FinalTrieInv final) :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat},
      slotAdvanceList? final limit cis = some limit' →
      (∀ ci ∈ cis,
        (∀ tbl, ci = .projInfo tbl → (indexedFind? final limit tbl.structName).isNone = true) ∧
        (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules →
          cv.name = projFnName T j → (indexedFind? final limit T).isNone = true)) →
      NoLateAux final limit' →
      NoLateAux final limit
  | [], limit, limit', hsl, _, hnext => by
    obtain rfl := Option.some.inj hsl
    exact hnext
  | ci :: rest, limit, limit', hsl, hall, hnext => by
    unfold slotAdvanceList? at hsl
    cases hs : slotAdvance? final limit ci with
    | none => rw [hs] at hsl; exact nomatch hsl
    | some limit1 =>
      rw [hs] at hsl
      have h1 : limit1 = limit + 1 := slotAdvance?_eq_succ hs
      subst h1
      intro k c ci' hk hlt
      by_cases hc : c ≤ limit'
      · have hmem : ci' ∈ ci :: rest := by
          have hcov : ∀ (l : List (ConstantInfo md)) (lo hi : Nat),
              slotAdvanceList? final lo l = some hi →
              lo < c → c ≤ hi → ci' ∈ l := by
            intro l
            induction l with
            | nil =>
              intro lo hi h0 hlo hhi
              obtain rfl := Option.some.inj h0; omega
            | cons x xs ih =>
              intro lo hi h0 hlo hhi
              unfold slotAdvanceList? at h0
              cases hx : slotAdvance? final lo x with
              | none => rw [hx] at h0; exact nomatch h0
              | some mid =>
                rw [hx] at h0
                have hmid : mid = lo + 1 := slotAdvance?_eq_succ hx
                subst hmid
                by_cases hceq : c = lo + 1
                · subst hceq
                  unfold slotAdvance? at hx
                  cases hfx : final.find? x.name with
                  | none => rw [hfx] at hx; exact nomatch hx
                  | some px =>
                    obtain ⟨cx, cix⟩ := px
                    rw [hfx] at hx
                    dsimp only at hx
                    by_cases hcond : (Nat.beq cx (lo + 1) && constantInfoEqFO cix x) = true
                    · rw [if_pos hcond] at hx
                      simp only [Bool.and_eq_true, natBeq_eq_true, constantInfoEqFO_eq, beq_iff_eq] at hcond
                      have hkEq := hinv.unique k x.name (lo + 1) ci' cix hk (hcond.1 ▸ hfx)
                      subst hkEq
                      rw [hfx] at hk
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
                      rw [hcond.2]; exact List.mem_cons_self
                    · rw [if_neg hcond] at hx; exact nomatch hx
                · exact List.mem_cons_of_mem x (ih (lo + 1) hi h0 (by omega) hhi)
          exact hcov (ci :: rest) limit limit' (by unfold slotAdvanceList?; rw [hs]; exact hsl) hlt hc
        exact hall ci' hmem
      · have hle : limit ≤ limit' := by
          have hlen : ∀ (l : List (ConstantInfo md)) (lo hi : Nat),
              slotAdvanceList? final lo l = some hi → hi = lo + l.length := by
            intro l
            induction l with
            | nil => intro lo hi h0; obtain rfl := Option.some.inj h0; rfl
            | cons x xs ih =>
              intro lo hi h0
              unfold slotAdvanceList? at h0
              cases hx : slotAdvance? final lo x with
              | none => rw [hx] at h0; exact nomatch h0
              | some mid =>
                rw [hx] at h0
                have hmid : mid = lo + 1 := slotAdvance?_eq_succ hx
                subst hmid
                have hxs := ih (lo + 1) hi h0
                simp only [List.length_cons]; omega
          have := hlen (ci :: rest) limit limit' (by unfold slotAdvanceList?; rw [hs]; exact hsl)
          omega
        have hn := hnext k c ci' hk (by omega)
        exact ⟨fun tbl h => indexedFind?_isNone_of_le hle (hn.1 tbl h),
          fun cv mI rP rules T j h1 h2 =>
            indexedFind?_isNone_of_le hle (hn.2 cv mI rP rules T j h1 h2)⟩

theorem NoLateAux.step_added {final : FinalTrie md} (hinv : FinalTrieInv final)
    {added : List (ConstantInfo md)} {limit limit' : Nat}
    (hsl : slotAdvanceRev? final limit added = some limit')
    (hnb : addedNoBackAuxIdx final limit added = true)
    (hnext : NoLateAux final limit') :
    NoLateAux final limit := by
  refine NoLateAux.step_slots hinv hsl ?_ hnext
  intro ci hmem
  exact addedNoBackAuxIdx_mem hnb ci (List.mem_reverse.mp hmem)

theorem basis_no_back_aux (kind : BasisKind) (ci : ConstantInfo md) (hmem : ci ∈ kind.declsA) :
    (∀ tbl, ci ≠ .projInfo tbl) ∧
    (∀ cv mI rP rules T j, ci = .recInfo cv mI rP rules → cv.name ≠ projFnName T j) := by
  have hcheck : ∀ {x : ConstantInfo md},
      (match x with
        | .projInfo _ => false
        | .recInfo cv _ _ _ =>
          match cv.name with
          | .role _ => true
          | _ => false
        | _ => true) = true →
      (∀ tbl, x ≠ .projInfo tbl) ∧
      (∀ cv mI rP rules T j, x = .recInfo cv mI rP rules → cv.name ≠ projFnName T j) := by
    intro x hx
    refine ⟨fun tbl heq => ?_, fun cv mI rP rules T j heq hnm => ?_⟩
    · subst heq; exact nomatch hx
    · subst heq
      dsimp only at hx
      rw [hnm] at hx
      exact nomatch hx
  cases kind with
  | eqK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hcheck rfl
  | natK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> exact hcheck rfl
  | punitK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hcheck rfl
  | emptyK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact hcheck rfl
  | falseK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact hcheck rfl
  | quotK =>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact hcheck rfl

theorem NoLateAux.step_basis {final : FinalTrie md} (hinv : FinalTrieInv final)
    {kind : BasisKind} {limit limit' : Nat}
    (hsl : slotAdvanceList? final limit kind.declsA = some limit')
    (hnext : NoLateAux final limit') :
    NoLateAux final limit := by
  refine NoLateAux.step_slots hinv hsl ?_ hnext
  intro ci hmem
  obtain ⟨hnp, hnr⟩ := basis_no_back_aux kind ci hmem
  exact ⟨fun tbl h => absurd h (hnp tbl), fun cv mI rP rules T j h1 h2 => absurd h2 (hnr cv mI rP rules T j h1)⟩

theorem slotAdvanceList?_le {final : FinalTrie md} :
    ∀ {cis : List (ConstantInfo md)} {limit limit' : Nat},
      slotAdvanceList? final limit cis = some limit' → limit ≤ limit'
  | [], limit, limit', hsl => by obtain rfl := Option.some.inj hsl; exact Nat.le_refl _
  | ci :: rest, limit, limit', hsl => by
    unfold slotAdvanceList? at hsl
    cases hs : slotAdvance? final limit ci with
    | none => rw [hs] at hsl; exact nomatch hsl
    | some mid =>
      rw [hs] at hsl
      have hmid : mid = limit + 1 := slotAdvance?_eq_succ hs
      subst hmid
      exact Nat.le_trans (Nat.le_succ limit) (slotAdvanceList?_le hsl)

/-! ## `RecCtorsResolved` and `NatOpGuardInv` -/

/-- Every recursor stored in `env` has all of its rule constructors present in `env`. -/
@[expose] def RecCtorsResolved (env : Env md) : Prop :=
  ∀ c ∈ env.consts, ∀ cv mI rP rules, c = .recInfo cv mI rP rules →
    ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true

theorem RecCtorsResolved.empty : RecCtorsResolved (Env.empty : Env md) := by
  intro c hc; exact nomatch hc

theorem RecCtorsResolved.of_find {env : Env md} (hr : RecCtorsResolved env)
    {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (hf : env.find? k = some (.recInfo cv mI rP rules)) :
    ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true :=
  hr _ (List.mem_of_find?_eq_some hf) cv mI rP rules rfl

theorem RecCtorsResolved.mono_cons {env : Env md} (hr : RecCtorsResolved env)
    {ci : ConstantInfo md}
    (hnew : ∀ cv mI rP rules, ci = .recInfo cv mI rP rules →
      ∀ rl ∈ rules, (Env.find? ⟨ci :: env.consts⟩ rl.ctor).isSome = true) :
    RecCtorsResolved ⟨ci :: env.consts⟩ := by
  intro c hc cv mI rP rules heq rl hrl
  rcases List.mem_cons.mp hc with rfl | hrest
  · exact hnew cv mI rP rules heq rl hrl
  · have hold := hr c hrest cv mI rP rules heq rl hrl
    rw [Env.find?_cons]
    by_cases h : ci.name = rl.ctor
    · rw [if_pos h]; rfl
    · rw [if_neg h]; exact hold

theorem RecCtorsResolved.cons_nonRec {env : Env md} (hr : RecCtorsResolved env)
    {ci : ConstantInfo md} (hnr : ∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) :
    RecCtorsResolved ⟨ci :: env.consts⟩ :=
  hr.mono_cons (fun cv mI rP rules h => absurd h (hnr cv mI rP rules))

private theorem allRecRulesCtorsResolveIdx_iff {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    ∀ {rules : List (RecRule md)},
      allRecRulesCtorsResolveIdx final limit rules = true ↔
        ∀ rl ∈ rules, (env.find? rl.ctor).isSome = true
  | [] => by simp [allRecRulesCtorsResolveIdx]
  | rl :: rest => by
    simp only [allRecRulesCtorsResolveIdx, Bool.and_eq_true, hag,
      allRecRulesCtorsResolveIdx_iff hag, List.mem_cons, forall_eq_or_imp]

theorem RecCtorsResolved.of_added {final : FinalTrie md} {limit' : Nat} {env env' : Env md}
    (hag' : EnvAgree final limit' env') (hr : RecCtorsResolved env)
    {added : List (ConstantInfo md)} (heq : env'.consts = added ++ env.consts)
    (hkeep : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true)
    (hok : addedRecCtorsOkIdx final limit' added = true) :
    RecCtorsResolved env' := by
  intro c hc cv mI rP rules hrec rl hrl
  rw [heq, List.mem_append] at hc
  rcases hc with hadd | hold
  · have hmem : ∀ {l : List (ConstantInfo md)}, addedRecCtorsOkIdx final limit' l = true →
        c ∈ l → (env'.find? rl.ctor).isSome = true := by
      intro l
      induction l with
      | nil => intro _ hm; exact nomatch hm
      | cons x xs ih =>
        intro hx hm
        simp only [addedRecCtorsOkIdx, Bool.and_eq_true] at hx
        rcases List.mem_cons.mp hm with rfl | hxs
        · subst hrec
          exact (allRecRulesCtorsResolveIdx_iff hag').mp hx.1 rl hrl
        · exact ih hx.2 hxs
    exact hmem hok hadd
  · exact hkeep rl.ctor (hr c hold cv mI rP rules hrec rl hrl)

private theorem find?_name_isSome_of_mem {cis : List (ConstantInfo md)} {ci : ConstantInfo md}
    (hmem : ci ∈ cis) :
    (List.find? (fun x => x.name == ci.name) cis).isSome = true := by
  induction cis with
  | nil => exact nomatch hmem
  | cons y ys ih =>
    simp only [List.find?]
    cases hb : (y.name == ci.name) with
    | true => rfl
    | false =>
      rcases List.mem_cons.mp hmem with rfl | hys
      · simp at hb
      · exact ih hys

theorem RecCtorsResolved.of_basisList {env : Env md} (hr : RecCtorsResolved env)
    (kind : BasisKind) :
    RecCtorsResolved (⟨kind.declsA.reverse ++ env.consts⟩ : Env md) := by
  have hkeep : ∀ k, (env.find? k).isSome = true →
      (Env.find? ⟨kind.declsA.reverse ++ env.consts⟩ k).isSome = true := by
    intro k hk
    unfold Env.find? at hk ⊢
    rw [List.find?_append]
    cases List.find? (fun ci => ci.name == k) kind.declsA.reverse with
    | some _ => rfl
    | none => exact hk
  have hin : ∀ (ci : ConstantInfo md), ci ∈ kind.declsA →
      (Env.find? ⟨kind.declsA.reverse ++ env.consts⟩ ci.name).isSome = true := by
    intro ci hci
    have hmemRev : ci ∈ kind.declsA.reverse := List.mem_reverse.mpr hci
    have hf := find?_name_isSome_of_mem hmemRev
    unfold Env.find?
    rw [List.find?_append]
    cases h0 : List.find? (fun x => x.name == ci.name) kind.declsA.reverse with
    | none => rw [h0] at hf; exact nomatch hf
    | some _ => rfl
  intro c hc cv mI rP rules hrec rl hrl
  rw [List.mem_append] at hc
  rcases hc with hb | hold
  · rw [List.mem_reverse] at hb
    cases kind with
    | eqK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · cases hrec
      · cases hrec
      · cases hrec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl
        exact hin eqReflA (by simp [BasisKind.declsA])
    | natK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · cases hrec
      · cases hrec
      · cases hrec
      · cases hrec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl | rfl
        · exact hin natZeroA (by simp [BasisKind.declsA])
        · exact hin natSuccA (by simp [BasisKind.declsA])
    | punitK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · cases hrec
      · cases hrec
      · cases hrec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl
        exact hin punitUnitA (by simp [BasisKind.declsA])
    | emptyK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · cases hrec
      · cases hrec; exact nomatch hrl
    | falseK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · cases hrec
      · cases hrec; exact nomatch hrl
    | quotK =>
      simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · cases hrec
      · cases hrec
      · cases hrec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl
        exact hin quotMkA (by simp [BasisKind.declsA])
      · cases hrec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
        rcases hrl with rfl
        exact hin quotMkA (by simp [BasisKind.declsA])
      · cases hrec
  · exact hkeep rl.ctor (hr c hold cv mI rP rules hrec rl hrl)

/-- Every stored `Nat` op satisfies `natOpGuard` (matches `EnvModelM.toEnvFacts.nat_op_guard`). -/
@[expose] def NatOpGuardInv (env : Env md) : Prop :=
  ∀ c : Key md, c ∈ natOpNames ∨ c ∈ natDivModNames →
    natOpStored env c = true → natOpGuard env c = true

theorem allNatOpEqsResolveIdx_spec {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    ∀ {eqs : List (Expr md × Expr md)},
      allNatOpEqsResolveIdx final limit eqs = true →
      ∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true
  | [], _, _, hmem => nomatch hmem
  | eq :: rest, h, e, hmem => by
    simp only [allNatOpEqsResolveIdx, Bool.and_eq_true, constsResolveIdx_eq hag] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact h.1
    · exact allNatOpEqsResolveIdx_spec hag h.2 e hrest

/-! ## `constsResolve` closure lemmas -/

theorem constsResolve_getAppFn {env : Env md} {e : Expr md}
    (h : e.constsResolve env = true) : e.getAppFn.constsResolve env = true := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ihf h.1
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact h

theorem constsResolve_getAppArgs {env : Env md} {e : Expr md}
    (h : e.constsResolve env = true) :
    ∀ a ∈ e.getAppArgs, a.constsResolve env = true := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hxf | rfl
    · exact ihf h.1 x hxf
    · exact h.2
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => intro _ hx; exact nomatch hx

theorem constsResolve_mkAppN {env : Env md} :
    ∀ (args : List (Expr md)) (f : Expr md),
      f.constsResolve env = true →
      (∀ a ∈ args, a.constsResolve env = true) →
      (Expr.mkAppN f args).constsResolve env = true
  | [], _, hf, _ => hf
  | a :: rest, f, hf, ha =>
    constsResolve_mkAppN rest (.app f a)
      (by simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨hf, ha a List.mem_cons_self⟩)
      (fun x hx => ha x (List.mem_cons_of_mem a hx))

theorem constsResolve_instantiateList {env : Env md} :
    ∀ (vs : List (Expr md)) (e : Expr md) (d : Nat),
      e.constsResolve env = true →
      (∀ v ∈ vs, v.constsResolve env = true) →
      (e.instantiateList vs d).constsResolve env = true
  | [], e, d, he, _ => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, e, d, he, hvs => by
    rw [Expr.instantiateList_cons]
    exact Expr.constsResolve_instantiate1_gen (hvs v List.mem_cons_self) d
      (constsResolve_instantiateList vs e (d + 1) he (fun x hx => hvs x (List.mem_cons_of_mem v hx)))

theorem constsResolve_abstract1 {env : Env md} (d : Nat) :
    ∀ (e : Expr md) (k : Nat),
      e.constsResolve env = true → (e.abstract1 d k).constsResolve env = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | fvar idx ty _ =>
    intro k h
    unfold Expr.abstract1
    by_cases hEq : idx = d
    · rw [if_pos hEq]; rfl
    · rw [if_neg hEq]; exact h
  | app f a ihf iha =>
    intro k h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam ty body m iht ihb =>
    intro k h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE ty body m iht ihb =>
    intro k h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE ty val body lm iht ihv ihb =>
    intro k h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s i sub ihs =>
    intro k h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, ihs k h.2⟩

theorem constsResolve_abstractRange {env : Env md} (d : Nat) :
    ∀ (k : Nat) (e : Expr md) (c : Nat),
      e.constsResolve env = true → (e.abstractRange d k c).constsResolve env = true
  | 0, e, c, he => by rw [abstractRange_zero]; exact he
  | k + 1, e, c, he => by
    rw [abstractRange_succ]
    exact constsResolve_abstractRange d k _ (c + 1) (constsResolve_abstract1 (d + k) e c he)

theorem constsResolve_piResidual {env : Env md} :
    ∀ (args : List (Expr md)) (T r : Expr md),
      T.constsResolve env = true →
      (∀ a ∈ args, a.constsResolve env = true) →
      piResidual T args = some r →
      r.constsResolve env = true
  | [], _, _, hT, _, hr => by obtain rfl := Option.some.inj hr; exact hT
  | a :: rest, T, r, hT, hargs, hr => by
    cases T with
    | forallE dom body mb =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hT
      exact constsResolve_piResidual rest (body.instantiate1 a 0) r
        (Expr.constsResolve_instantiate1_gen (hargs a List.mem_cons_self) 0 hT.2)
        (fun x hx => hargs x (List.mem_cons_of_mem a hx)) hr
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => exact nomatch hr

theorem constsResolve_piResult {env : Env md} :
    ∀ (e : Expr md), e.constsResolve env = true → e.piResult.constsResolve env = true
  | .forallE _ body _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsResolve_piResult body h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem constsResolve_natLit_of_supported {env : Env md} (h : natLitSupported env = true) :
    (env.find? natName).isSome = true ∧
    (env.find? natZeroName).isSome = true ∧
    (env.find? natSuccName).isSome = true := by
  unfold natLitSupported at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases hf : env.find? natName with
    | none => rw [hf] at h1; exact nomatch h1
    | some _ => rfl
  · cases hf : env.find? natZeroName with
    | none => rw [hf] at h2; exact nomatch h2
    | some _ => rfl
  · cases hf : env.find? natSuccName with
    | none => rw [hf] at h3; exact nomatch h3
    | some _ => rfl

theorem constsResolve_natLitToConstructor {env : Env md} (h : natLitSupported env = true) :
    ∀ n : Nat, (natLitToConstructor (md := md) n).constsResolve env = true
  | 0 => (constsResolve_natLit_of_supported h).2.1
  | _ + 1 => by
    obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported h
    simp only [natLitToConstructor, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hns, ⟨hn, hnz⟩, hns⟩

theorem constsResolve_litToCtorIfNat {env : Env md} {e : Expr md}
    (he : e.constsResolve env = true) :
    (litToCtorIfNat env e).constsResolve env = true := by
  cases e with
  | lit l =>
    cases l with
    | natVal n =>
      unfold litToCtorIfNat
      dsimp only
      by_cases h : natLitSupported env = true
      · rw [if_pos h]; exact constsResolve_natLitToConstructor h n
      · rw [if_neg h]; exact he
    | strVal _ => exact he
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => exact he

theorem constsResolve_strLit_of_supported {env : Env md} (h : strLitSupported env = true) :
    natLitSupported env = true ∧
    (env.find? stringName).isSome = true ∧
    (env.find? stringOfListName).isSome = true ∧
    (env.find? listName).isSome = true ∧
    (env.find? listNilName).isSome = true ∧
    (env.find? listConsName).isSome = true ∧
    (env.find? charName).isSome = true ∧
    (env.find? charOfNatName).isSome = true := by
  unfold strLitSupported at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hf : env.find? stringName with
    | none => rw [hf] at h2; exact nomatch h2 | some _ => rfl
  · cases hf : env.find? stringOfListName with
    | none => rw [hf] at h3; exact nomatch h3 | some _ => rfl
  · cases hf : env.find? listName with
    | none => rw [hf] at h4; exact nomatch h4 | some _ => rfl
  · cases hf : env.find? listNilName with
    | none => rw [hf] at h5; exact nomatch h5 | some _ => rfl
  · cases hf : env.find? listConsName with
    | none => rw [hf] at h6; exact nomatch h6 | some _ => rfl
  · cases hf : env.find? charName with
    | none => rw [hf] at h7; exact nomatch h7 | some _ => rfl
  · cases hf : env.find? charOfNatName with
    | none => rw [hf] at h8; exact nomatch h8 | some _ => rfl

theorem constsResolve_strLitToConstructor {env : Env md} (h : strLitSupported env = true)
    (s : String) : (strLitToConstructor (md := md) s).constsResolve env = true := by
  obtain ⟨hnat, _, hsol, _, hnil, hcons, hchar, hcharOf⟩ := constsResolve_strLit_of_supported h
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  unfold strLitToConstructor
  simp only [Expr.constsResolve, Bool.and_eq_true]
  refine ⟨hsol, ?_⟩
  induction s.toList with
  | nil => simp only [List.foldr, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hnil, hchar⟩
  | cons c cs ih =>
    simp only [List.foldr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨⟨hcons, hchar⟩, ⟨hcharOf, ⟨hn, hnz⟩, hns⟩⟩, ih⟩

theorem constsResolve_natLit_expr {env : Env md} (h : natLitSupported env = true) (n : Nat) :
    (Expr.lit (.natVal n) : Expr md).constsResolve env = true := by
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported h
  simp only [Expr.constsResolve, Bool.and_eq_true]
  exact ⟨⟨hn, hnz⟩, hns⟩

theorem constsResolve_strLit_expr {env : Env md} (h : strLitSupported env = true) (s : String) :
    (Expr.lit (.strVal s) : Expr md).constsResolve env = true := by
  obtain ⟨hnat, hstr, hsol, hlist, hnil, hcons, hchar, hcharOf⟩ :=
    constsResolve_strLit_of_supported h
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  simp only [Expr.constsResolve, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hnz⟩, hns⟩, hstr⟩, hsol⟩, hlist⟩, hnil⟩, hcons⟩, hchar⟩, hcharOf⟩

theorem constsResolve_mkIntExpr {env : Env md} (h : intCtorsSupported env = true)
    (s : SignedNat) : (mkIntExpr (md := md) s).constsResolve env = true := by
  unfold intCtorsSupported at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported h.1.1
  unfold mkIntExpr
  split
  · simp [Expr.constsResolve, hn, hnz, hns, h.1.2]
  · split
    · simp [Expr.constsResolve, hn, hnz, hns, h.2]
    · simp [Expr.constsResolve, hn, hnz, hns, h.1.2]

theorem constsResolve_boolCtor {env : Env md} (h : boolCtorsSupported env = true) (b : Bool) :
    (Expr.const (if b then boolTrueName else boolFalseName) [] : Expr md).constsResolve env = true := by
  unfold boolCtorsSupported at h
  simp only [Bool.and_eq_true] at h
  cases b <;> simp only [Expr.constsResolve, ↓reduceIte, Bool.false_eq_true, h.1, h.2]

theorem constsResolve_charOfNatLit {env : Env md} (h : strLitSupported env = true) (n : Nat) :
    (Expr.app (.const charOfNatName []) (.lit (.natVal n)) : Expr md).constsResolve env = true := by
  obtain ⟨hnat, _, _, _, _, _, _, hcharOf⟩ := constsResolve_strLit_of_supported h
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  simp [Expr.constsResolve, hcharOf, hn, hnz, hns]

theorem constsResolve_byteArrayEmpty {env : Env md} (h : strToBASupported env = true) :
    (Expr.const byteArrayEmptyName [] : Expr md).constsResolve env = true := by
  unfold strToBASupported at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem constsResolve_mkStrDecEqReflExpr {env : Env md} (h : strDecEqSupported env = true)
    (s : String) : (mkStrDecEqReflExpr (md := md) s).constsResolve env = true := by
  unfold strDecEqSupported at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hstr, hdt⟩, heq⟩, hrefl⟩ := h
  obtain ⟨hnat, hStrName, hsol, hlist, hnil, hcons, hchar, hcharOf⟩ :=
    constsResolve_strLit_of_supported hstr
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  unfold mkStrDecEqReflExpr
  simp [Expr.constsResolve, hdt, heq, hrefl, hStrName, hn, hnz, hns,
    hsol, hlist, hnil, hcons, hchar, hcharOf]

theorem constsResolve_natOpResult {env : Env md} {c : Key md} {a b : Nat} {r : Expr md}
    (hguard : natOpGuard env c = true) (hres : natOpResult c a b = some r) :
    r.constsResolve env = true := by
  unfold natOpGuard at hguard
  simp only [Bool.and_eq_true] at hguard
  obtain ⟨⟨hnat, _⟩, hbool⟩ := hguard
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  have hlit : ∀ n : Nat, (Expr.lit (.natVal n) : Expr md).constsResolve env = true := fun _ => by
    simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨⟨hn, hnz⟩, hns⟩
  have hboolConst : (c = natBeqName ∨ c = natBleName) → ∀ cond : Prop, [Decidable cond] →
      (Expr.const (if cond then boolTrueName else boolFalseName) [] : Expr md).constsResolve env = true := by
    intro hor cond _
    have hbc : (decide (c = natBeqName) || decide (c = natBleName) || natDivModNames.contains c) = true := by
      rcases hor with rfl | rfl <;> simp
    rw [if_pos hbc] at hbool
    simp only [Bool.and_eq_true] at hbool
    split
    · cases hf : env.find? boolTrueName with
      | none => rw [hf] at hbool; exact nomatch hbool.1
      | some _ => simp [Expr.constsResolve, hf]
    · cases hf : env.find? boolFalseName with
      | none => rw [hf] at hbool; exact nomatch hbool.2
      | some _ => simp [Expr.constsResolve, hf]
  unfold natOpResult at hres
  by_cases h1 : c = natPredName
  · rw [if_pos h1] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h1] at hres
  by_cases h2 : c = natAddName
  · rw [if_pos h2] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h2] at hres
  by_cases h3 : c = natSubName
  · rw [if_pos h3] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h3] at hres
  by_cases h4 : c = natMulName
  · rw [if_pos h4] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h4] at hres
  by_cases h5 : c = natPowName
  · rw [if_pos h5] at hres
    split at hres
    · exact nomatch hres
    · obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h5] at hres
  by_cases h6 : c = natDivName
  · rw [if_pos h6] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h6] at hres
  by_cases h7 : c = natModName
  · rw [if_pos h7] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h7] at hres
  by_cases h8 : c = natGcdName
  · rw [if_pos h8] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h8] at hres
  by_cases h9 : c = natLandName
  · rw [if_pos h9] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h9] at hres
  by_cases h10 : c = natLorName
  · rw [if_pos h10] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h10] at hres
  by_cases h11 : c = natXorName
  · rw [if_pos h11] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h11] at hres
  by_cases h12 : c = natShiftLeftName
  · rw [if_pos h12] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h12] at hres
  by_cases h13 : c = natShiftRightName
  · rw [if_pos h13] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h13] at hres
  by_cases h14 : c = natBeqName
  · rw [if_pos h14] at hres; obtain rfl := Option.some.inj hres
    exact hboolConst (Or.inl h14) (a = b)
  rw [if_neg h14] at hres
  by_cases h15 : c = natBleName
  · rw [if_pos h15] at hres; obtain rfl := Option.some.inj hres
    exact hboolConst (Or.inr h15) (a ≤ b)
  rw [if_neg h15] at hres
  exact nomatch hres

theorem constsResolve_natOpResult_wf {env : Env md} {c : Key md} {a b : Nat} {r : Expr md}
    (hnat : natLitSupported env = true) (hwf : natOpWfNames.contains c = true)
    (hres : natOpResult c a b = some r) :
    r.constsResolve env = true := by
  obtain ⟨hn, hnz, hns⟩ := constsResolve_natLit_of_supported hnat
  have hlit : ∀ n : Nat, (Expr.lit (.natVal n) : Expr md).constsResolve env = true := fun _ => by
    simp only [Expr.constsResolve, Bool.and_eq_true]; exact ⟨⟨hn, hnz⟩, hns⟩
  have hnotBeq : c ≠ natBeqName := by
    intro heq; subst heq; simp [natOpWfNames, natBeqName, natDivName, natModName, natGcdName,
      natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, roleKey] at hwf
  have hnotBle : c ≠ natBleName := by
    intro heq; subst heq; simp [natOpWfNames, natBleName, natDivName, natModName, natGcdName,
      natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, roleKey] at hwf
  unfold natOpResult at hres
  by_cases h1 : c = natPredName
  · rw [if_pos h1] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h1] at hres
  by_cases h2 : c = natAddName
  · rw [if_pos h2] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h2] at hres
  by_cases h3 : c = natSubName
  · rw [if_pos h3] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h3] at hres
  by_cases h4 : c = natMulName
  · rw [if_pos h4] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h4] at hres
  by_cases h5 : c = natPowName
  · rw [if_pos h5] at hres
    split at hres
    · exact nomatch hres
    · obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h5] at hres
  by_cases h6 : c = natDivName
  · rw [if_pos h6] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h6] at hres
  by_cases h7 : c = natModName
  · rw [if_pos h7] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h7] at hres
  by_cases h8 : c = natGcdName
  · rw [if_pos h8] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h8] at hres
  by_cases h9 : c = natLandName
  · rw [if_pos h9] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h9] at hres
  by_cases h10 : c = natLorName
  · rw [if_pos h10] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h10] at hres
  by_cases h11 : c = natXorName
  · rw [if_pos h11] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h11] at hres
  by_cases h12 : c = natShiftLeftName
  · rw [if_pos h12] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h12] at hres
  by_cases h13 : c = natShiftRightName
  · rw [if_pos h13] at hres; obtain rfl := Option.some.inj hres; exact hlit _
  rw [if_neg h13] at hres
  rw [if_neg hnotBeq, if_neg hnotBle] at hres
  exact nomatch hres

theorem constsResolve_const_type {env : Env md} (hwf : EnvWF env) {k : Key md}
    {ci : ConstantInfo md} (hf : env.find? k = some ci) (us : List Level) :
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us).constsResolve env = true := by
  rw [Expr.constsResolve_instantiateLevelParams]
  exact (hwf _ (List.mem_of_find?_eq_some hf)).2.2.1

theorem constsResolve_unfoldDefinition {env : Env md} (hwf : EnvWF env) {e e' : Expr md}
    (he : e.constsResolve env = true) (hu : unfoldDefinition env e = some e') :
    e'.constsResolve env = true := by
  unfold unfoldDefinition at hu
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at hu
    dsimp only at hu
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some ci =>
      rw [hf] at hu
      cases ci with
      | defnInfo cv value hint =>
        dsimp only at hu
        split at hu
        · obtain rfl := Option.some.inj hu
          have hv := ((hwf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.1 cv value hint rfl).2.2.1
          exact constsResolve_mkAppN e.getAppArgs _
            (by rw [Expr.constsResolve_instantiateLevelParams]; exact hv)
            (constsResolve_getAppArgs he)
        · exact nomatch hu
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => exact nomatch hu
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rw [hfn] at hu; exact nomatch hu

theorem constsResolve_projEntry_typeAt {env : Env md} (hwf : EnvWF env) {sn : Key md}
    {i : Nat} {entry : ProjEntry md} (hent : env.findProj? sn i = some entry)
    (us : List Level) (targs : List (Expr md)) (sub : Expr md)
    (htargs : ∀ a ∈ targs, a.constsResolve env = true) (hsub : sub.constsResolve env = true) :
    (entry.typeAt us targs sub).constsResolve env = true := by
  obtain ⟨tbl, hf, hi, rfl⟩ := Env.findProj?_some hent
  obtain ⟨hsz, hb⟩ := (hwf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.2.2.1 tbl rfl
  have hi' : i < tbl.bodies.size := hsz ▸ hi
  have hget : tbl.bodies[i]? = some tbl.bodies[i] := by simp [hi']
  have hbody : (tbl.entry i).body = tbl.bodies[i] := by simp [ProjTable.entry, hi']
  have hresB : (tbl.entry i).body.constsResolve env = true := by
    rw [hbody]; exact (hb i _ hget).2.2.1
  unfold ProjEntry.typeAt
  refine constsResolve_instantiateList _ _ 0
    (by rw [Expr.constsResolve_instantiateLevelParams]; exact hresB) ?_
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hrev
  · exact hsub
  · exact htargs v (List.mem_reverse.mp hrev)

theorem constsResolve_etaProjs {env : Env md} {T : Key md} (hT : (env.find? T).isSome = true)
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat)
    (htargs : ∀ a ∈ targs, a.constsResolve env = true) (hb : b.constsResolve env = true)
    (hslots : towerSlotsAll env T nF = true ∨ recSlotsAll env T nF = true) :
    ∀ p ∈ etaProjs env T us targs b nF, p.constsResolve env = true := by
  unfold etaProjs
  by_cases ht : towerSlotsAll env T nF = true
  · rw [if_pos ht]
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hT, hb⟩
  · rw [if_neg ht]
    have hrec : recSlotsAll env T nF = true := by
      rcases hslots with h1 | h2
      · exact absurd h1 ht
      · exact h2
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjlt : j < nF := List.mem_range.mp hj
    have hfn : (env.find? (projFnName T j)).isSome = true := by
      unfold recSlotsAll at hrec
      rw [List.all_eq_true] at hrec
      have hrecj := hrec j hj
      cases hf : env.find? (projFnName T j) with
      | none => rw [hf] at hrecj; exact nomatch hrecj
      | some _ => rfl
    refine constsResolve_mkAppN (targs ++ [b]) _ hfn ?_
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact htargs x hx1
    · rw [List.mem_singleton.mp hx2]; exact hb

/-! ## Agreement of `*Final` helpers with `env` (under `FinalEnvAgree`) and `*Idx` (under `AllZeroSlots`) -/

theorem litToCtorIfNatFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (e : Expr md) :
    litToCtorIfNatFinal ctx e = litToCtorIfNat env e := by
  cases e with
  | lit l =>
    cases l with
    | natVal n => simp only [litToCtorIfNatFinal, litToCtorIfNat, hfa.hasNat]
    | strVal _ => rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => rfl

theorem isUnitLikeTyFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (e : Expr md) :
    isUnitLikeTyFinal ctx e = isUnitLikeTy env e := by
  cases e with
  | const c _ =>
    unfold isUnitLikeTyFinal isUnitLikeTy
    dsimp only
    rw [keyEqFO_eq, hfa.hasPUnit]
    unfold punitReady
    rw [← Bool.and_assoc]
    congr 1
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem isCtorAppFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    isCtorAppFinal ctx e = isCtorApp env e := by
  unfold isCtorAppFinal isCtorApp
  have hfn := constsResolve_getAppFn he
  cases hfne : e.getAppFn with
  | const c us =>
    rw [hfne] at hfn
    dsimp only
    rw [hfa.find_of_isSome hfn]
    cases env.find? c with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldDefinitionFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) :
    unfoldDefinitionFinal ctx e = unfoldDefinition env e := by
  unfold unfoldDefinitionFinal unfoldDefinition
  have hfn := constsResolve_getAppFn he
  cases hfne : e.getAppFn with
  | const n us =>
    rw [hfne] at hfn
    dsimp only
    rw [hfa.find_of_isSome hfn]
    cases env.find? n with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo cv value _ =>
        dsimp only
        by_cases hlen : us.length = cv.levelParams.length
        · rw [if_pos (natBeq_eq_true _ _ |>.mpr hlen), if_pos hlen,
            exprInstLevelParamsFO_eq, Expr.getAppArgsFast_eq]
        · rw [if_neg (fun h => hlen (natBeq_eq_true _ _ |>.mp h)), if_neg hlen]
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldInfoFinal_unfold_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true)
    {info : UnfoldInfo md} (h : unfoldInfoFinal ctx e = some info) :
    unfoldDefinition env e = some (applyUnfoldInfo info e) := by
  unfold unfoldInfoFinal at h
  unfold unfoldDefinition applyUnfoldInfo
  have hfnR := constsResolve_getAppFn he
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at h hfnR
    dsimp only at h ⊢
    rw [hfa.find_of_isSome hfnR] at h
    cases hf : env.find? n with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      rw [hf] at h
      cases ci with
      | defnInfo cv value hint =>
        dsimp only at h
        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
        · rw [if_pos hlen] at h
          obtain rfl := Option.some.inj h
          have heq : us.length = cv.levelParams.length := Nat.eq_of_beq_eq_true hlen
          simp only [hf, heq, ↓reduceIte, exprInstLevelParamsFO_eq, Expr.getAppArgsFast_eq]
        · rw [if_neg hlen] at h; exact nomatch h
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
      | projInfo _ => exact nomatch h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rw [hfn] at h; exact nomatch h

theorem natOpStoredFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {c : Key md} (hc : (env.find? c).isSome = true) :
    natOpStoredFinal ctx c = (ctx.natOps && natOpStored env c) := by
  unfold natOpStoredFinal natOpStored
  cases ctx.natOps with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [hfa.find_of_isSome hc]
    cases env.find? c with
    | none => rfl
    | some ci => cases ci <;> rfl

theorem natAddTyOkFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hnat : (env.find? natAddName).isSome = true) :
    natAddTyOkFinal ctx = (ctx.natOps && natAddTyOkFO (env.find? natAddName)) := by
  unfold natAddTyOkFinal
  rw [hfa.find_of_isSome hnat]

theorem towerSlotsAllFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true) :
    ∀ n : Nat, towerSlotsAllFinal ctx T n = towerSlotsAll env T n
  | 0 => rfl
  | n + 1 => by
    simp only [towerSlotsAllFinal, towerSlotsAll, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, towerSlotsAllFinal_eq hfa hT n,
      hfa.findProj hT]

theorem recSlotsAllFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true) :
    ∀ n : Nat, recSlotsAllFinal ctx T n = recSlotsAll env T n
  | 0 => rfl
  | n + 1 => by
    simp only [recSlotsAllFinal, recSlotsAll, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, recSlotsAllFinal_eq hfa hT n]
    congr 1
    have hpf := hfa.projFn (j := n) hT
    unfold recInfoOnly at hpf
    cases hf1 : finalFind? ctx.trie (projFnName T n) with
    | none =>
      rw [hf1] at hpf
      cases hf2 : env.find? (projFnName T n) with
      | none => rfl
      | some ci =>
        rw [hf2] at hpf
        cases ci <;> first | rfl | exact nomatch hpf
    | some ci₁ =>
      rw [hf1] at hpf
      cases ci₁ with
      | recInfo cv mI rP rules =>
        cases hf2 : env.find? (projFnName T n) with
        | none => rw [hf2] at hpf; exact nomatch hpf
        | some ci₂ =>
          rw [hf2] at hpf
          cases ci₂ with
          | recInfo _ _ _ _ => rfl
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
          | projInfo _ => exact nomatch hpf
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
      | projInfo _ =>
        cases hf2 : env.find? (projFnName T n) with
        | none => rfl
        | some ci₂ =>
          rw [hf2] at hpf
          cases ci₂ <;> first | rfl | exact nomatch hpf

private theorem etaProjsTowerAcc_eq (T : Key md) (b : Expr md) :
    ∀ n acc, etaProjsTowerAcc T b n acc = (List.range n).map (fun j => Expr.proj T j b) ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    simp only [etaProjsTowerAcc, etaProjsTowerAcc_eq T b n, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem etaProjsRecAcc_eq (T : Key md) (us : List Level) (targs : List (Expr md))
    (b : Expr md) :
    ∀ n acc, etaProjsRecAcc T us targs b n acc =
      (List.range n).map (fun j => Expr.mkAppN (.const (projFnName T j) us) (targs ++ [b])) ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    simp only [etaProjsRecAcc, etaProjsRecAcc_eq T us targs b n, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

theorem etaProjsFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true)
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjsFinal ctx T us targs b nF = etaProjs env T us targs b nF := by
  unfold etaProjsFinal etaProjs
  rw [towerSlotsAllFinal_eq hfa hT nF, etaProjsTowerAcc_eq, etaProjsRecAcc_eq,
    List.append_nil, List.append_nil]

theorem etaCtorShapeFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {a : Expr md} (ha : a.constsResolve env = true) :
    etaCtorShapeFinal ctx a = etaCtorShape env a := by
  unfold etaCtorShapeFinal etaCtorShape
  have hfn := constsResolve_getAppFn ha
  cases hfne : a.getAppFn with
  | const c us =>
    rw [hfne] at hfn
    dsimp only
    rw [hfa.find_of_isSome hfn]
    cases env.find? c with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo _ cnP cnF =>
        simp only [Expr.getAppArgsFast_eq, natBeq_eq_beq]
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
      | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem etaFabArgsEFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {T : Key md} (hT : (env.find? T).isSome = true)
    (ust : List Level) (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsEFinal ctx T ust targs major nF = etaFabArgsE env T ust targs major nF := by
  unfold etaFabArgsEFinal etaFabArgsE
  rw [etaProjsFinal_eq hfa hT]

theorem headTypePWFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {e : Expr md} (he : e.constsResolve env = true) (n : Nat) :
    headTypePWFinal ctx e n = headTypePW env.find? e n := by
  cases e with
  | const I us =>
    unfold headTypePWFinal headTypePW
    dsimp only
    rw [hfa.find_of_isSome he]
    cases env.find? I with
    | none => rfl
    | some ci =>
      dsimp only
      by_cases ht : ci.isTowerEntry = true
      · rw [if_pos ht, if_pos ht]
      · rw [if_neg ht, if_neg ht]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos (natBeq_eq_true _ _ |>.mpr hlen), if_pos hlen]
          cases ci.toConstantVal.type.peelNeverPis n |> residualPW with
          | none => rfl
          | some pw => simp only [Option.map_some, substPWFO_eq]
        · rw [if_neg (fun h => hlen (natBeq_eq_true _ _ |>.mp h)), if_neg hlen]
  | fvar _ _ | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem typeSortPWFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) {T : Expr md} (hT : T.constsResolve env = true) :
    typeSortPWFinal ctx T = typeSortPW env.find? T := by
  cases T with
  | forallE _ _ _ | sort _ | bvar _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | const I us => exact headTypePWFinal_eq hfa hT 0
  | fvar i ty => rfl
  | app f a =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hT
    exact headTypePWFinal_eq hfa (constsResolve_getAppFn hT.1) (f.numArgs + 1)

theorem headProofPWFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {e : Expr md}
    (he : e.constsResolve env = true) :
    headProofPWFinal ctx e = headProofPW env.find? e := by
  cases e with
  | const c us =>
    unfold headProofPWFinal headProofPW
    dsimp only
    rw [hfa.find_of_isSome he]
    cases hf : env.find? c with
    | none => rfl
    | some ci =>
      dsimp only
      by_cases ht : ci.isTowerEntry = true
      · rw [if_pos ht, if_pos ht]
      · rw [if_neg ht, if_neg ht]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos (natBeq_eq_true _ _ |>.mpr hlen), if_pos hlen]
          have htyRes := (hwf _ (List.mem_of_find?_eq_some hf)).2.2.1
          rw [typeSortPWFinal_eq hfa htyRes]
          cases typeSortPW env.find? ci.toConstantVal.type with
          | none => rfl
          | some pw => simp only [Option.map_some, substPWFO_eq]
        · rw [if_neg (fun h => hlen (natBeq_eq_true _ _ |>.mp h)), if_neg hlen]
  | fvar i ty =>
    exact typeSortPWFinal_eq hfa he
  | sort _ | forallE _ _ _ | lit _ | bvar _ | app _ _ | lam _ _ _ | letE _ _ _ _
  | proj _ _ _ => rfl

theorem proofPWFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {a : Expr md}
    (ha : a.constsResolve env = true) :
    proofPWFinal ctx a = proofPW env.find? a := by
  cases a with
  | lam _ _ _ | sort _ | forallE _ _ _ | lit _ | bvar _ | letE _ _ _ _ | proj _ _ _ => rfl
  | const c us => exact headProofPWFinal_eq hfa hwf ha
  | fvar i ty => exact headProofPWFinal_eq hfa hwf ha
  | app f x =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at ha
    exact headProofPWFinal_eq hfa hwf (constsResolve_getAppFn ha.1)

theorem notProofFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {a : Expr md}
    (ha : a.constsResolve env = true) :
    notProofFinal ctx a = notProofFast env.find? a := by
  unfold notProofFinal notProofFast
  rw [proofPWFinal_eq hfa hwf ha]
  cases proofPW env.find? a with
  | none => rfl
  | some pw => simp only [pwIsPropFO_eq]

theorem isProofFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {a : Expr md}
    (ha : a.constsResolve env = true) :
    isProofFinal ctx a = isProofFast env.find? a := by
  unfold isProofFinal isProofFast
  rw [proofPWFinal_eq hfa hwf ha]
  cases proofPW env.find? a with
  | none => rfl
  | some pw => simp only [pwIsPropFO_eq]

theorem proofFastPairFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {a b : Expr md}
    (ha : a.constsResolve env = true) (hb : b.constsResolve env = true) :
    proofFastPairFinal ctx a b = proofFastPairIdx (mkTrieOfEnv env) 0 a b := by
  have hag := mkTrieOfEnv_agree env
  unfold proofFastPairFinal proofFastPairIdx
  rw [proofPWFinal_eq hfa hwf ha, proofPWIdx_eq hag a,
    proofPWFinal_eq hfa hwf hb, proofPWIdx_eq hag b]
  cases proofPW env.find? a <;> cases proofPW env.find? b <;> rfl

theorem ctorShortcutHeadFinal_eq {env : Env md} {ctx : FinalEnv md}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env) {c : Key md}
    (hc : (env.find? c).isSome = true) :
    ctorShortcutHeadFinal ctx c = ctorShortcutHeadIdx (mkTrieOfEnv env) 0 c := by
  have hag := mkTrieOfEnv_agree env
  unfold ctorShortcutHeadFinal ctorShortcutHeadIdx
  rw [hfa.find_of_isSome hc, hag c]
  cases hfc : env.find? c with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvc nP nF =>
      dsimp only
      have htyRes : cvc.type.constsResolve env = true :=
        (hwf _ (List.mem_of_find?_eq_some hfc)).2.2.1
      have hfnRes : (cvc.type.piResult).getAppFn.constsResolve env = true :=
        constsResolve_getAppFn (constsResolve_piResult _ htyRes)
      cases hfn : (cvc.type.piResult).getAppFn with
      | const T us =>
        dsimp only
        rw [hfn] at hfnRes
        by_cases hnat : keyEqFO T natName = true
        · rw [if_pos hnat, if_pos hnat]
        · rw [if_neg hnat, if_neg hnat, hfa.find_of_isSome hfnRes, hag T]
          cases env.find? T with
          | none => rfl
          | some ciT => cases ciT <;> rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      rfl

/-! ## Counter-`0` exact equality of `*Final` helpers with `*Idx` helpers (`AllZeroSlots`) -/

theorem litToCtorIfNatFinal_at0With (natOps : Bool) (t : FinalTrie md) (e : Expr md) :
    litToCtorIfNatFinal (mkFinalEnvAt0With natOps t) e = litToCtorIfNatIdx t 0 e := by
  cases e with
  | lit l => cases l <;> rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ => rfl

theorem litToCtorIfNatFinal_at0 (t : FinalTrie md) (e : Expr md) :
    litToCtorIfNatFinal (mkFinalEnvAt0 t) e = litToCtorIfNatIdx t 0 e :=
  litToCtorIfNatFinal_at0With true t e

theorem isUnitLikeTyFinal_at0With (natOps : Bool) (t : FinalTrie md) (e : Expr md) :
    isUnitLikeTyFinal (mkFinalEnvAt0With natOps t) e = isUnitLikeTyIdx t 0 e := by
  cases e with
  | const c _ =>
    unfold isUnitLikeTyFinal isUnitLikeTyIdx mkFinalEnvAt0With mkFinalEnvWith FinalEnv.hasPUnit punitReadyIdx
    dsimp only
    rw [← Bool.and_assoc]
    congr 1
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem isUnitLikeTyFinal_at0 (t : FinalTrie md) (e : Expr md) :
    isUnitLikeTyFinal (mkFinalEnvAt0 t) e = isUnitLikeTyIdx t 0 e :=
  isUnitLikeTyFinal_at0With true t e

theorem isCtorAppFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    isCtorAppFinal (mkFinalEnvAt0With natOps t) e = isCtorAppIdx t 0 e := by
  unfold isCtorAppFinal isCtorAppIdx
  cases e.getAppFn with
  | const c _ =>
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 c with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem isCtorAppFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    isCtorAppFinal (mkFinalEnvAt0 t) e = isCtorAppIdx t 0 e :=
  isCtorAppFinal_at0With true hz e

theorem unfoldDefinitionFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldDefinitionFinal (mkFinalEnvAt0With natOps t) e = unfoldDefinitionIdx t 0 e := by
  unfold unfoldDefinitionFinal unfoldDefinitionIdx
  cases e.getAppFn with
  | const n _ =>
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldDefinitionFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldDefinitionFinal (mkFinalEnvAt0 t) e = unfoldDefinitionIdx t 0 e :=
  unfoldDefinitionFinal_at0With true hz e

theorem unfoldInfoFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldInfoFinal (mkFinalEnvAt0With natOps t) e = unfoldInfoIdx t 0 e := by
  unfold unfoldInfoFinal unfoldInfoIdx
  cases e.getAppFn with
  | const n _ =>
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem unfoldInfoFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    unfoldInfoFinal (mkFinalEnvAt0 t) e = unfoldInfoIdx t 0 e :=
  unfoldInfoFinal_at0With true hz e

theorem natOpStoredFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (c : Key md) :
    natOpStoredFinal (mkFinalEnvAt0With natOps t) c = (natOps && natOpStoredIdx t 0 c) := by
  unfold natOpStoredFinal natOpStoredIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, FinalEnv.natOps, hz.finalFind?_eq]
  cases natOps with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases indexedFind? t 0 c with
    | none => rfl
    | some ci => cases ci <;> rfl

theorem natOpStoredFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (c : Key md) :
    natOpStoredFinal (mkFinalEnvAt0 t) c = natOpStoredIdx t 0 c := by
  simpa [mkFinalEnvAt0, mkFinalEnvAt0With, mkFinalEnv] using natOpStoredFinal_at0With true hz c

theorem natAddTyOkFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) :
    natAddTyOkFinal (mkFinalEnvAt0With natOps t) = (natOps && natAddTyOkIdx t 0) := by
  unfold natAddTyOkFinal natAddTyOkIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, FinalEnv.natOps, hz.finalFind?_eq]

theorem natAddTyOkFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) :
    natAddTyOkFinal (mkFinalEnvAt0 t) = natAddTyOkIdx t 0 := by
  simpa [mkFinalEnvAt0, mkFinalEnvAt0With, mkFinalEnv] using natAddTyOkFinal_at0With true hz

theorem towerSlotsAllFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md) :
    ∀ n : Nat, towerSlotsAllFinal (mkFinalEnvAt0With natOps t) T n = towerSlotsAllIdx t 0 T n
  | 0 => rfl
  | n + 1 => by
    unfold towerSlotsAllFinal towerSlotsAllIdx
    rw [towerSlotsAllFinal_at0With natOps hz T n]
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFindProj?_eq]

theorem towerSlotsAllFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md) :
    ∀ n : Nat, towerSlotsAllFinal (mkFinalEnvAt0 t) T n = towerSlotsAllIdx t 0 T n :=
  towerSlotsAllFinal_at0With true hz T

theorem recSlotsAllFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md) :
    ∀ n : Nat, recSlotsAllFinal (mkFinalEnvAt0With natOps t) T n = recSlotsAllIdx t 0 T n
  | 0 => rfl
  | n + 1 => by
    unfold recSlotsAllFinal recSlotsAllIdx
    rw [recSlotsAllFinal_at0With natOps hz T n]
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    congr 1

theorem recSlotsAllFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md) :
    ∀ n : Nat, recSlotsAllFinal (mkFinalEnvAt0 t) T n = recSlotsAllIdx t 0 T n :=
  recSlotsAllFinal_at0With true hz T

theorem etaProjsFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md)
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjsFinal (mkFinalEnvAt0With natOps t) T us targs b nF = etaProjsIdx t 0 T us targs b nF := by
  unfold etaProjsFinal etaProjsIdx
  rw [towerSlotsAllFinal_at0With natOps hz T nF]

theorem etaProjsFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md)
    (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjsFinal (mkFinalEnvAt0 t) T us targs b nF = etaProjsIdx t 0 T us targs b nF :=
  etaProjsFinal_at0With true hz T us targs b nF

theorem etaCtorShapeFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    etaCtorShapeFinal (mkFinalEnvAt0With natOps t) a = etaCtorShapeIdx t 0 a := by
  unfold etaCtorShapeFinal etaCtorShapeIdx
  cases a.getAppFn with
  | const c _ =>
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 c with
    | none => rfl
    | some ci => cases ci <;> rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem etaCtorShapeFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    etaCtorShapeFinal (mkFinalEnvAt0 t) a = etaCtorShapeIdx t 0 a :=
  etaCtorShapeFinal_at0With true hz a

theorem etaFabArgsEFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md)
    (ust : List Level) (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsEFinal (mkFinalEnvAt0With natOps t) T ust targs major nF =
      etaFabArgsEIdx t 0 T ust targs major nF := by
  unfold etaFabArgsEFinal etaFabArgsEIdx
  rw [etaProjsFinal_at0With natOps hz]

theorem etaFabArgsEFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (T : Key md)
    (ust : List Level) (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsEFinal (mkFinalEnvAt0 t) T ust targs major nF =
      etaFabArgsEIdx t 0 T ust targs major nF :=
  etaFabArgsEFinal_at0With true hz T ust targs major nF

theorem headTypePWFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) (n : Nat) :
    headTypePWFinal (mkFinalEnvAt0With natOps t) e n = headTypePWIdx t 0 e n := by
  cases e with
  | const I us =>
    unfold headTypePWFinal headTypePWIdx
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 I with
    | none => rfl
    | some ci =>
      dsimp only
      split
      · rfl
      · split
        · cases residualPW (ci.toConstantVal.type.peelNeverPis n) <;> rfl
        · rfl
  | fvar _ _ | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

theorem headTypePWFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) (n : Nat) :
    headTypePWFinal (mkFinalEnvAt0 t) e n = headTypePWIdx t 0 e n :=
  headTypePWFinal_at0With true hz e n

theorem typeSortPWFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (T : Expr md) :
    typeSortPWFinal (mkFinalEnvAt0With natOps t) T = typeSortPWIdx t 0 T := by
  cases T with
  | forallE _ _ _ | sort _ | bvar _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | const I us => exact headTypePWFinal_at0With natOps hz (.const I us) 0
  | fvar i ty => rfl
  | app f _ => exact headTypePWFinal_at0With natOps hz f.getAppFn (f.numArgs + 1)

theorem typeSortPWFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (T : Expr md) :
    typeSortPWFinal (mkFinalEnvAt0 t) T = typeSortPWIdx t 0 T :=
  typeSortPWFinal_at0With true hz T

theorem headProofPWFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    headProofPWFinal (mkFinalEnvAt0With natOps t) e = headProofPWIdx t 0 e := by
  cases e with
  | const c us =>
    unfold headProofPWFinal headProofPWIdx
    simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
    cases indexedFind? t 0 c with
    | none => rfl
    | some ci =>
      dsimp only
      by_cases ht : ci.isTowerEntry = true
      · rw [if_pos ht, if_pos ht]
      · rw [if_neg ht, if_neg ht]
        by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
        · rw [if_pos hlen, if_pos hlen]
          have hts := typeSortPWFinal_at0With natOps hz ci.toConstantVal.type
          simp only [mkFinalEnvAt0With, mkFinalEnvWith] at hts
          rw [hts]
          cases typeSortPWIdx t 0 ci.toConstantVal.type <;> rfl
        · rw [if_neg hlen, if_neg hlen]
  | fvar i ty => exact typeSortPWFinal_at0With natOps hz ty
  | sort _ | forallE _ _ _ | lit _ | bvar _ | app _ _ | lam _ _ _ | letE _ _ _ _
  | proj _ _ _ => rfl

theorem headProofPWFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (e : Expr md) :
    headProofPWFinal (mkFinalEnvAt0 t) e = headProofPWIdx t 0 e :=
  headProofPWFinal_at0With true hz e

theorem proofPWFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    proofPWFinal (mkFinalEnvAt0With natOps t) a = proofPWIdx t 0 a := by
  cases a with
  | lam _ _ _ | sort _ | forallE _ _ _ | lit _ | bvar _ | letE _ _ _ _ | proj _ _ _ => rfl
  | const c us => exact headProofPWFinal_at0With natOps hz (.const c us)
  | fvar i ty => exact headProofPWFinal_at0With natOps hz (.fvar i ty)
  | app f _ => exact headProofPWFinal_at0With natOps hz f.getAppFn

theorem proofPWFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    proofPWFinal (mkFinalEnvAt0 t) a = proofPWIdx t 0 a :=
  proofPWFinal_at0With true hz a

theorem notProofFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    notProofFinal (mkFinalEnvAt0With natOps t) a = notProofIdx t 0 a := by
  unfold notProofFinal notProofIdx
  rw [proofPWFinal_at0With natOps hz a]
  cases proofPWIdx t 0 a <;> rfl

theorem notProofFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    notProofFinal (mkFinalEnvAt0 t) a = notProofIdx t 0 a :=
  notProofFinal_at0With true hz a

theorem isProofFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    isProofFinal (mkFinalEnvAt0With natOps t) a = isProofIdx t 0 a := by
  unfold isProofFinal isProofIdx
  rw [proofPWFinal_at0With natOps hz a]
  cases proofPWIdx t 0 a <;> rfl

theorem isProofFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (a : Expr md) :
    isProofFinal (mkFinalEnvAt0 t) a = isProofIdx t 0 a :=
  isProofFinal_at0With true hz a

theorem proofFastPairFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (a b : Expr md) :
    proofFastPairFinal (mkFinalEnvAt0With natOps t) a b = proofFastPairIdx t 0 a b := by
  unfold proofFastPairFinal proofFastPairIdx
  rw [proofPWFinal_at0With natOps hz a, proofPWFinal_at0With natOps hz b]
  cases proofPWIdx t 0 a <;> cases proofPWIdx t 0 b <;> rfl

theorem proofFastPairFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (a b : Expr md) :
    proofFastPairFinal (mkFinalEnvAt0 t) a b = proofFastPairIdx t 0 a b :=
  proofFastPairFinal_at0With true hz a b

theorem ctorShortcutHeadFinal_at0With (natOps : Bool) {t : FinalTrie md} (hz : AllZeroSlots t) (c : Key md) :
    ctorShortcutHeadFinal (mkFinalEnvAt0With natOps t) c = ctorShortcutHeadIdx t 0 c := by
  unfold ctorShortcutHeadFinal ctorShortcutHeadIdx
  simp only [mkFinalEnvAt0With, mkFinalEnvWith, hz.finalFind?_eq]
  cases indexedFind? t 0 c with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvc nP nF =>
      dsimp only
      cases cvc.type.piResult.getAppFn with
      | const T _ =>
        dsimp only
        split
        · rfl
        · cases indexedFind? t 0 T with
          | none => rfl
          | some ciT => cases ciT <;> rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      rfl

theorem ctorShortcutHeadFinal_at0 {t : FinalTrie md} (hz : AllZeroSlots t) (c : Key md) :
    ctorShortcutHeadFinal (mkFinalEnvAt0 t) c = ctorShortcutHeadIdx t 0 c :=
  ctorShortcutHeadFinal_at0With true hz c

theorem allNatOpEqsResolveIdx_iff {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    ∀ {eqs : List (Expr md × Expr md)},
      allNatOpEqsResolveIdx final limit eqs = true ↔
        ∀ eq ∈ eqs, eq.1.constsResolve env = true ∧ eq.2.constsResolve env = true
  | [] => by simp [allNatOpEqsResolveIdx]
  | eq :: rest => by
    simp only [allNatOpEqsResolveIdx, Bool.and_eq_true, constsResolveIdx_eq hag,
      allNatOpEqsResolveIdx_iff hag, List.mem_cons, forall_eq_or_imp, and_assoc]

end Ix.Kernel
