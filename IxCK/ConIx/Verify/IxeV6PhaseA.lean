module

public import IxCK.ConIx.Verify.IxeV6Decode
public import IxCK.ConIx.ABI
public import IxCK.Kernel.Model.Capstone
public import IxCK.Kernel.Model.FoldU
import all IxCK.Kernel.Verify.Cached.NativeABIRefCore
import all IxCK.ConIx.Verify.IxeV6Helpers
import all IxCK.ConIx.Verify.EnvBuildExt

public section

/-!
# End-to-End ZFC+ω Soundness of `.ixe` v6 Ingress + Phase-B Verification (`IxCK.ConIx.Verify.IxeV6Sound`)

Machine-checked zero-assumption soundness proof for `.ixe` v6 (`[0xE9, 0x00, 0x00, 0x06]`)
through the live 7-root `ConIxABI`:
1. **Phase A (`loadIxeV6Bytes bs true false`):**
   - Tracks every installed declaration (`thm`, `opaq`, `defn`) and skipped `sorryAx` event in
     `IxePhaseAEvent`, establishing `EnvSoAInv`, `ConIxEnvKeysClean`, `ConIxEnvEmptyMetaZero`,
     `ConIxEnvKeyInj`, `FinalHEnvShapeInv`, `NoIndCtorRec`, exact `TaskPermSoA` correspondence,
     and `FinalHEnvPrefix` from every intermediate `ctxBefore` to `stFin.nativeCtx`.
2. **Phase-A → `FastEnvSim` Bridge (`envAtOfSteps`):**
   - Constructs a fixed monotone family `envAtOfSteps ceFin steps : UInt32 → Env .anon` immediately
     after Phase A and proves `FastEnvSim stFin.env (envAtOfSteps stFin.env steps)`.
3. **Phase B (`checkConIxBatchLoop` + `scheduleEnvTasks_surjective`):**
   - Threads `WorkerInv envAt` and structural cache provenance `IxeCacheProv` across `checkConIxBatchLoop`,
     so EVERY original task `t < steps.length` is accepted via either `ConIx-KHM` (`checkValTaskFast`)
     or verified `IxCK.Kernel.Checker.Native` (`checkHDeclPairCachedExpected`).
4. **Forward Replay & ZFC+ω Capstones:**
   - Replays `evts` forward maintaining `EnvModelTU V .verified envMod`, `EnvThmSub envCtx envMod`,
     `FinalHEnvInv`, `HEnvAgree`, `FinalHCapsMatch`, `c.Ok envCtx`, `lc.Sound`, `uc.Sound`, and
     `∀ j ≤ k, envAtOfSteps stFin.env steps j = envCtx_j`, exporting:
     * `finalizeStreamedIxe_checkBatch_cached_has_model`
     * `conIxABI_ixeV6_cached_has_model`
     * `conIxABI_ixeV6_has_model`
     * `conIxABI_ixeV6_no_proof_of_False`
     * `conIxABI_ixeV6_no_proof_of_Empty`

Strictly fenced to `[propext, Classical.choice, Quot.sound]` (`0` `sorry`/`admit`/`axiom`/
`native_decide`/`bv_decide`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (CheckMode Env Expr HExpr Key Level LevelParam Literal BinderMeta
  ConstantInfo ConstantVal HConstantVal HConstInfo Declaration ReducibilityHint
  FinalHEnv FinalHEnvInv FinalHEnvAgree FinalHEnvShapeInv FinalHEnvPrefix HEnvAgree
  FinalHCapsMatch HNoLateAux CheckCache LiftCache UnliftCache KeyTrie
  EnvWF EnvExt EnvThmEquiv EnvThmSub RecCtorsResolved NatOpGuardInv
  StoreClosed SetTheory
  falseName emptyName natName natZeroName natSuccName stringName stringOfListName
  listName listNilName listConsName charName charOfNatName punitName punitRecName
  eqName iffName iffIntroName iffRecName nonemptyName nonemptyIntroName nonemptyRecName
  propextName choiceName quotSoundName sorryAxName
  reservedBasisNames natOpNames natDivModNames
  PropWhen typeSortPW headTypePW residualPW isProofFast proofPW headProofPW
  checkConstantValCached CheckValRes checkHDeclPairCachedExpected hConstsResolveAtC
  annotateCached hAllLevelParamsDefined hUnliftIfChanged hStdAxiomOk hOptIsEqA
  declAnchorOkFO keyEqArr keyListContainsFO keyIsProjFnShapeFO
  checkConstantValCached_rulesJ checkHDeclPairCachedExpected_sound_prefix
  finalHEnvAgree_of_prefix
  hConstsResolveAtC_sound annotateCached_sound hUnliftIfChanged_spec
  hAllLevelParamsDefined_eq keyListContainsFO_eq keyIsProjFnShapeFO_eq keyEqArr_eq
  infer_of_thmSub red_of_thmSub defEq_of_thmSub)
open Ix.Kernel.Semantics (ConstantValRunJ ValueFrontRunJ DeclRunJ DeclUniformRunJ)
open Ix.Kernel.Rules (Annot Infer Red DefEq)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModelT EnvModelTU declStep_preservesTU no_constant_of_False no_constant_of_Empty)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

universe w

/-! ## Section 1: Pure Combinatorial, `exprMapKeys`, & `NoIndCtorRec` Helpers -/

private theorem u32_ofNat_toNat_is {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u32_eq_of_toNat_eq_is {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem ite_eq_left_is {α : Sort _} {p : Prop} [Decidable p] {t e : α} (h : p) :
    (if p then t else e) = t := by
  by_cases hp : p
  · simp [hp]
  · exact absurd h hp

private theorem ite_eq_right_is {α : Sort _} {p : Prop} [Decidable p] {t e : α} (h : ¬ p) :
    (if p then t else e) = e := by
  by_cases hp : p
  · exact absurd hp h
  · simp [hp]

private theorem no_surj_lt_succ : ∀ (n : Nat) (f : Nat → Nat),
    ¬ (∀ y, y < n + 1 → ∃ i, i < n ∧ f i = y)
  | 0, _, h => by obtain ⟨i, hi, _⟩ := h 0 (Nat.zero_lt_succ 0); omega
  | n + 1, f, h => by
    by_cases hfn : f n = n + 1
    · apply no_surj_lt_succ n f
      intro y hy
      obtain ⟨i, hi, hfi⟩ := h y (by omega)
      refine ⟨i, ?_, hfi⟩
      by_cases hin : i = n
      · subst hin; omega
      · omega
    · apply no_surj_lt_succ n (fun i => if f i = n + 1 then f n else f i)
      intro y hy
      by_cases hyv : y = f n
      · obtain ⟨i, hi, hfi⟩ := h (n + 1) (Nat.lt_succ_self _)
        have hin : i ≠ n := fun heq => hfn (heq ▸ hfi)
        exact ⟨i, by omega, by simp [hfi, hyv]⟩
      · obtain ⟨i, hi, hfi⟩ := h y (by omega)
        have hin : i ≠ n := fun heq => hyv (heq ▸ hfi).symm
        exact ⟨i, by omega, by simp [hfi, show ¬ (y = n + 1) by omega]⟩

private theorem fin_surj_inj {n : Nat} {f : Nat → Nat}
    (hsurj : ∀ y, y < n → ∃ i, i < n ∧ f i = y) :
    ∀ a b, a < n → b < n → f a = f b → a = b := by
  intro a b ha hb hab
  exact Classical.byContradiction fun hne => by
    cases n with
    | zero => omega
    | succ m =>
      let g : Nat → Nat := fun i => f (if i < a then i else i + 1)
      apply no_surj_lt_succ m g
      intro y hy
      obtain ⟨i, hi, hfi⟩ := hsurj y hy
      by_cases hia : i = a
      · subst i
        by_cases hba : b < a
        · exact ⟨b, by omega, by dsimp [g]; rw [ite_eq_left_is hba]; exact hab.symm.trans hfi⟩
        · exact ⟨b - 1, by omega, by
            dsimp [g]; rw [ite_eq_right_is (show ¬ (b - 1 < a) by omega)]
            have : b - 1 + 1 = b := by omega
            rw [this]; exact hab.symm.trans hfi⟩
      · by_cases hlt : i < a
        · exact ⟨i, by omega, by dsimp [g]; rw [ite_eq_left_is hlt]; exact hfi⟩
        · exact ⟨i - 1, by omega, by
            dsimp [g]; rw [ite_eq_right_is (show ¬ (i - 1 < a) by omega)]
            have : i - 1 + 1 = i := by omega
            rw [this]; exact hfi⟩

private theorem array_getD_push_lt_is {α : Type _} [Inhabited α] (arr : Array α) (v d : α)
    {i : Nat} (hi : i < arr.size) : (arr.push v).getD i d = arr.getD i d := by
  unfold Array.getD
  have h1 : i < (arr.push v).size := by rw [Array.size_push]; omega
  rw [dite_eq_left h1, dite_eq_left hi]; exact Array.getElem_push_lt hi

private theorem array_getD_push_eq_is {α : Type _} [Inhabited α] (arr : Array α) (v d : α) :
    (arr.push v).getD arr.size d = v := by
  unfold Array.getD
  have h1 : arr.size < (arr.push v).size := by rw [Array.size_push]; omega
  rw [dite_eq_left h1]; exact Array.getElem_push_eq

private theorem array_getD_of_ge_is {α : Type _} [Inhabited α] (arr : Array α) (d : α)
    {i : Nat} (hi : arr.size ≤ i) : arr.getD i d = d := by
  unfold Array.getD; rw [dite_eq_right (Nat.not_lt.mpr hi)]

/-! ### `exprMapKeys` Structural Preservation -/

private theorem exprMapKeys_noLetE (f : Key .anon → Key .anon) :
    ∀ {e : Expr .anon}, NoLetE e → NoLetE (exprMapKeys f e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ ty, h => exprMapKeys_noLetE f (e := ty) h
  | .app a b, ⟨h1, h2⟩ => ⟨exprMapKeys_noLetE f (e := a) h1, exprMapKeys_noLetE f (e := b) h2⟩
  | .lam t b _, ⟨h1, h2⟩ => ⟨exprMapKeys_noLetE f (e := t) h1, exprMapKeys_noLetE f (e := b) h2⟩
  | .forallE t b _, ⟨h1, h2⟩ => ⟨exprMapKeys_noLetE f (e := t) h1, exprMapKeys_noLetE f (e := b) h2⟩
  | .letE _ _ _ _, h => h.elim
  | .proj _ _ s, h => exprMapKeys_noLetE f (e := s) h

private theorem exprMapKeys_looseBVarsBounded (f : Key .anon → Key .anon) :
    ∀ (e : Expr .anon) (k : Nat), (exprMapKeys f e).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .app a b, k => by
    simp only [exprMapKeys, Expr.looseBVarsBounded,
      exprMapKeys_looseBVarsBounded f a k, exprMapKeys_looseBVarsBounded f b k]
  | .lam t b _, k | .forallE t b _, k => by
    simp only [exprMapKeys, Expr.looseBVarsBounded,
      exprMapKeys_looseBVarsBounded f t k, exprMapKeys_looseBVarsBounded f b (k + 1)]
  | .letE t v b _, k => by
    simp only [exprMapKeys, Expr.looseBVarsBounded,
      exprMapKeys_looseBVarsBounded f t k, exprMapKeys_looseBVarsBounded f v k,
      exprMapKeys_looseBVarsBounded f b (k + 1)]
  | .proj _ _ s, k => exprMapKeys_looseBVarsBounded f s k

private theorem exprMapKeys_allLevelParamsDefined (f : Key .anon → Key .anon) (ps : List LevelParam) :
    ∀ (e : Expr .anon), (exprMapKeys f e).allLevelParamsDefined ps = e.allLevelParamsDefined ps
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => exprMapKeys_allLevelParamsDefined f ps ty
  | .app a b => by
    simp only [exprMapKeys, Expr.allLevelParamsDefined,
      exprMapKeys_allLevelParamsDefined f ps a, exprMapKeys_allLevelParamsDefined f ps b]
  | .lam t b _ | .forallE t b _ => by
    simp only [exprMapKeys, Expr.allLevelParamsDefined,
      exprMapKeys_allLevelParamsDefined f ps t, exprMapKeys_allLevelParamsDefined f ps b]
  | .letE t v b _ => by
    simp only [exprMapKeys, Expr.allLevelParamsDefined,
      exprMapKeys_allLevelParamsDefined f ps t, exprMapKeys_allLevelParamsDefined f ps v,
      exprMapKeys_allLevelParamsDefined f ps b]
  | .proj _ _ s => exprMapKeys_allLevelParamsDefined f ps s

private theorem exprMapKeys_peelNeverPis (f : Key .anon → Key .anon) :
    ∀ (k : Nat) (e : Expr .anon),
      (exprMapKeys f e).peelNeverPis k = (e.peelNeverPis k).map (exprMapKeys f)
  | 0, _ => rfl
  | k + 1, .forallE t b m => by
    simp only [exprMapKeys, Expr.peelNeverPis]
    cases m.pw.isNever <;> simp [exprMapKeys_peelNeverPis f k b]
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .lit _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _ | _ + 1, .proj _ _ _ => rfl

private theorem exprMapKeys_instantiateLevelParams (f : Key .anon → Key .anon)
    (ps : List LevelParam) (us : List Level) :
    ∀ (e : Expr .anon),
      (exprMapKeys f e).instantiateLevelParams ps us =
        exprMapKeys f (e.instantiateLevelParams ps us)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i ty => by
    simp only [exprMapKeys, Expr.instantiateLevelParams, exprMapKeys_instantiateLevelParams f ps us ty]
  | .app a b => by
    simp only [exprMapKeys, Expr.instantiateLevelParams,
      exprMapKeys_instantiateLevelParams f ps us a, exprMapKeys_instantiateLevelParams f ps us b]
  | .lam t b m | .forallE t b m => by
    simp only [exprMapKeys, Expr.instantiateLevelParams,
      exprMapKeys_instantiateLevelParams f ps us t, exprMapKeys_instantiateLevelParams f ps us b]
  | .letE t v b m => by
    simp only [exprMapKeys, Expr.instantiateLevelParams,
      exprMapKeys_instantiateLevelParams f ps us t, exprMapKeys_instantiateLevelParams f ps us v,
      exprMapKeys_instantiateLevelParams f ps us b]
  | .proj sn i s => by
    simp only [exprMapKeys, Expr.instantiateLevelParams, exprMapKeys_instantiateLevelParams f ps us s]

private theorem exprNoEmptyKeys_of_constsResolve_noProj {env : Env .anon}
    (hEnv : ∀ ci ∈ env.consts, ¬ isConIxEmptyKey ci.name) :
    ∀ {e : Expr .anon},
      e.constsResolve env = true → e.hasFvar = false → Ix.Kernel.exprHasBLP e = false → ExprNoEmptyKeys e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .lit _, _, _, _ => trivial
  | .fvar _ _, _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .const k _, hr, _, _ => by
    simp only [Expr.constsResolve, Option.isSome_iff_exists] at hr
    obtain ⟨ci, hci⟩ := hr
    unfold Env.find? at hci
    have hmem : ci ∈ env.consts := List.mem_of_find?_eq_some hci
    have hnameB : (ci.name == k) = true := @List.find?_some _ (fun x : ConstantInfo .anon => x.name == k) _ _ hci
    have hname : ci.name = k := eq_of_beq hnameB
    rw [← hname]; exact hEnv ci hmem
  | .app f a, hr, hfv, hb => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Ix.Kernel.exprHasBLP, Bool.or_eq_false_iff] at hb
    exact ⟨exprNoEmptyKeys_of_constsResolve_noProj hEnv (e := f) hr.1 hfv.1 hb.1,
           exprNoEmptyKeys_of_constsResolve_noProj hEnv (e := a) hr.2 hfv.2 hb.2⟩
  | .lam _ _ _, _, _, hb | .forallE _ _ _, _, _, hb | .letE _ _ _ _, _, _, hb | .proj _ _ _, _, _, hb => by
    simp [Ix.Kernel.exprHasBLP] at hb

private theorem cidToRole?_lt_50 {c : ConstId} {r : Ix.Kernel.Role}
    (h : cidToRole? c = some r) : c.toNat < 50 := by
  unfold cidToRole? at h; dsimp only at h
  cases hb : Nat.blt c.toNat 50 with
  | false => simp [hb] at h
  | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)

private theorem cidToRole?_lt_64 {c : ConstId} {r : Ix.Kernel.Role}
    (h : cidToRole? c = some r) : c.toNat < 64 := Nat.lt_trans (cidToRole?_lt_50 h) (by decide)

private theorem roleToCid?_of_cidToRoleTable :
    ∀ (i : Fin 50), roleToCid? (cidToRoleTable.getD i.val .nat) = some (UInt32.ofNat i.val) := by
  decide

private theorem cidToRole?_inj {c₁ c₂ : ConstId} {r : Ix.Kernel.Role}
    (h1 : cidToRole? c₁ = some r) (h2 : cidToRole? c₂ = some r) : c₁ = c₂ := by
  have hlt1 := cidToRole?_lt_50 h1
  have hlt2 := cidToRole?_lt_50 h2
  have h1' : cidToRoleTable.getD c₁.toNat .nat = r := by
    unfold cidToRole? at h1; dsimp only at h1
    rw [show Nat.blt c₁.toNat 50 = true from Nat.ble_eq_true_of_le hlt1] at h1
    exact Option.some.inj h1
  have h2' : cidToRoleTable.getD c₂.toNat .nat = r := by
    unfold cidToRole? at h2; dsimp only at h2
    rw [show Nat.blt c₂.toNat 50 = true from Nat.ble_eq_true_of_le hlt2] at h2
    exact Option.some.inj h2
  have hr1 := roleToCid?_of_cidToRoleTable ⟨c₁.toNat, hlt1⟩
  have hr2 := roleToCid?_of_cidToRoleTable ⟨c₂.toNat, hlt2⟩
  dsimp only at hr1 hr2
  rw [h1'] at hr1; rw [h2'] at hr2
  have heq : UInt32.ofNat c₁.toNat = UInt32.ofNat c₂.toNat := Option.some.inj (hr1.symm.trans hr2)
  simpa [UInt32.ofNat_toNat] using heq

private theorem ceMapKey_comp {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean₁ : ConIxEnvKeysClean ce₁) :
    ∀ k : Key .anon, ceMapKey ce₂ (ceMapKey ce₁ k) = ceMapKey ce₂ k := by
  intro k
  cases k with
  | aux k1 d2 =>
    cases k1 with
    | aux k0 d1 =>
      cases k0 with
      | id a =>
        cases d1 with
        | projTable =>
          cases d2 with
          | projFn idx =>
            change ceMapKey ce₂ (if a = conIxZeroAddr then ce₁.keyOfCid (UInt32.ofNat idx)
              else .aux (.aux (.id a) .projTable) (.projFn idx)) =
              if a = conIxZeroAddr then ce₂.keyOfCid (UInt32.ofNat idx)
              else .aux (.aux (.id a) .projTable) (.projFn idx)
            by_cases ha : a = conIxZeroAddr
            · rw [ite_eq_left_is ha, ite_eq_left_is ha]
              by_cases hem : isConIxEmptyKey (ce₁.keyOfCid (UInt32.ofNat idx))
              · have h1 := hclean₁.emptyIdx (UInt32.ofNat idx) hem
                rw [h1]; unfold conIxEmptyKey ceMapKey
                simp only [↓reduceIte, UInt32.ofNat_toNat]
              · rw [ceMapKey_eq_self hem]
                exact (hext.keysAgree (UInt32.ofNat idx) hem).symm
            · rw [ite_eq_right_is ha, ite_eq_right_is ha]
              unfold ceMapKey; simp [ha]
          | _ => rfl
        | _ => rfl
      | role _ | aux _ _ => rfl
    | role _ | id _ => rfl
  | role _ | id _ => rfl

private theorem exprMapKeys_ceMapKey_comp {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean₁ : ConIxEnvKeysClean ce₁) (E : Expr .anon) :
    exprMapKeys (ceMapKey ce₂) (exprMapKeys (ceMapKey ce₁) E) = exprMapKeys (ceMapKey ce₂) E := by
  induction E with
  | bvar _ | sort _ | lit _ => rfl
  | fvar _ _ ih => simp only [exprMapKeys, ih]
  | const k us => simp only [exprMapKeys, ceMapKey_comp hext hclean₁ k]
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => simp only [exprMapKeys, ih1, ih2]
  | letE _ _ _ _ ih1 ih2 ih3 => simp only [exprMapKeys, ih1, ih2, ih3]
  | proj sn _ _ ih => simp only [exprMapKeys, ceMapKey_comp hext hclean₁ sn, ih]

/-! ### `NoIndCtorRec` Invariant -/

/-- Every entry in `ctx` is `.thmInfo`, `.axiomInfo`, or `.defnInfo`. -/
def NoIndCtorRec (ctx : FinalHEnv .anon) : Prop :=
  ∀ k p, ctx.findSlot? k = some p →
    (∃ cv v, p.2 = .thmInfo cv v) ∨ (∃ cv, p.2 = .axiomInfo cv) ∨ (∃ cv v h, p.2 = .defnInfo cv v h)

private theorem noIndCtorRec_indexedFind? {ctx : FinalHEnv .anon} (h : NoIndCtorRec ctx)
    (lim : Nat) (k : Key .anon) (hci : HConstInfo .anon)
    (hf : ctx.indexedFind? lim k = some hci) :
    (∃ cv v, hci = .thmInfo cv v) ∨ (∃ cv, hci = .axiomInfo cv) ∨ (∃ cv v ht, hci = .defnInfo cv v ht) := by
  unfold FinalHEnv.indexedFind? at hf
  cases hfs : ctx.findSlot? k with
  | none => rw [hfs] at hf; exact nomatch hf
  | some p =>
    rw [hfs] at hf; dsimp only at hf; split at hf
    · obtain rfl := Option.some.inj hf; exact h k p hfs
    · exact nomatch hf

private theorem refreshCaps_eq_of_noIndCtorRec {ctx : FinalHEnv .anon}
    (h : NoIndCtorRec ctx) (hN : ctx.hasNat = false) (hS : ctx.hasStr = false) (hP : ctx.hasPUnit = false)
    (lim : Nat) : ctx.refreshCaps lim = ctx := by
  have hNat : FinalHEnv.natLitSupportedAt ctx lim = false := by
    unfold FinalHEnv.natLitSupportedAt FinalHEnv.hNatIndOk
    cases hf : ctx.indexedFind? lim natName with
    | none => rfl
    | some hci =>
      rcases noIndCtorRec_indexedFind? h lim natName hci hf with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hStr : FinalHEnv.strLitSupportedAt ctx lim = false := by
    unfold FinalHEnv.strLitSupportedAt; rw [hNat]; rfl
  have hPU : FinalHEnv.punitReadyAt ctx lim = false := by
    unfold FinalHEnv.punitReadyAt
    cases hf : ctx.indexedFind? lim punitName with
    | none => rfl
    | some hci =>
      rcases noIndCtorRec_indexedFind? h lim punitName hci hf with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  unfold FinalHEnv.refreshCaps
  simp [hN, hS, hP, hNat, hStr, hPU, Ix.Kernel.boolEqFO]

private theorem hStdAxiomOk_false_of_noIndCtorRec {ctx : FinalHEnv .anon}
    (h : NoIndCtorRec ctx) (lim : Nat) (cvA : ConstantVal .anon) :
    hStdAxiomOk ctx lim cvA = false := by
  unfold hStdAxiomOk
  by_cases hp : keyEqArr cvA.name propextName = true
  · rw [ite_eq_left_is hp]
    cases hf : ctx.indexedFind? lim iffName with
    | none => simp
    | some hci =>
      rcases noIndCtorRec_indexedFind? h lim iffName hci hf with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  · rw [ite_eq_right_is hp]
    by_cases hc : keyEqArr cvA.name choiceName = true
    · rw [ite_eq_left_is hc]
      cases hf : ctx.indexedFind? lim nonemptyName with
      | none => simp
      | some hci =>
        rcases noIndCtorRec_indexedFind? h lim nonemptyName hci hf with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
    · rw [ite_eq_right_is hc]

private theorem hOptIsEqA_false_of_noIndCtorRec {ctx : FinalHEnv .anon}
    (h : NoIndCtorRec ctx) (lim : Nat) :
    hOptIsEqA (ctx.indexedFind? lim eqName) = false := by
  unfold hOptIsEqA
  cases hf : ctx.indexedFind? lim eqName with
  | none => rfl
  | some hci =>
    rcases noIndCtorRec_indexedFind? h lim eqName hci hf with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      rfl

/-! ## Section 2: Phase-A Step Records, Annotation Soundness, & `IxePhaseAInv` -/

/-- Kind of declaration installed by `.ixe` v6 Phase A (`allowAxioms = false`). -/
inductive IxeDeclKind where
  | thm | opaq | defn
  deriving DecidableEq

/-- Phase-A annotation witness for one expression in `loadOneIxeLazy` / `loadOneIxeDefn`. -/
inductive IxeAnnotStep (ctx : FinalHEnv .anon) (limit : Nat) (lps : List LevelParam) (bump : Bool)
    (eH : HExpr .anon) (c : CheckCache .anon) (uc : UnliftCache .anon) :
    HExpr .anon → Expr .anon → CheckCache .anon → UnliftCache .anon → Prop where
  | noBLP {c' : CheckCache .anon} {rawA : Expr .anon} {uc' : UnliftCache .anon}
      (hblp : HExpr.hasBLP eH = false)
      (hcr : hConstsResolveAtC ctx limit eH (if bump then c.bumpIntern else c) = ⟨true, c'⟩)
      (hu : hUnliftIfChanged eH.toExpr eH eH uc = (rawA, uc')) :
      IxeAnnotStep ctx limit lps bump eH c uc eH rawA c' uc'
  | full {c0a c' : CheckCache .anon} {eA : HExpr .anon} {rawA : Expr .anon} {uc' : UnliftCache .anon}
      (hcr : hConstsResolveAtC ctx limit eH (if bump then c.bumpIntern else c) = ⟨true, c0a⟩)
      (hann : annotateCached 1000000 ctx false 0 eH c0a = .ok eA c')
      (hlpA : hAllLevelParamsDefined lps eA = true)
      (hu : hUnliftIfChanged eH.toExpr eH eA uc = (rawA, uc')) :
      IxeAnnotStep ctx limit lps bump eH c uc eA rawA c' uc'

theorem IxeAnnotStep.sound {env : Env .anon} {ctx : FinalHEnv .anon} {limit : Nat}
    {lps : List LevelParam} {bump : Bool}
    {eH eA : HExpr .anon} {rawA : Expr .anon}
    {c c' : CheckCache .anon} {uc uc' : UnliftCache .anon}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hcaps : FinalHCapsMatch ctx env) (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    (heW : eH.Wf) (heF : eH.toExpr.hasFvar = false)
    (heL : eH.toExpr.allLevelParamsDefined lps = true)
    (hc : c.Ok env) (huc : uc.Sound)
    (hs : IxeAnnotStep ctx limit lps bump eH c uc eA rawA c' uc') :
    eA.Wf ∧ eA.toExpr = rawA ∧
    Annot 0 eH.toExpr eA.toExpr ∧
    eA.toExpr.allLevelParamsDefined lps = true ∧
    eA.toExpr.constsResolve env = true ∧
    c'.Ok env ∧ uc'.Sound := by
  have hcIn : (if bump then c.bumpIntern else c).Ok env := by
    cases bump with | true => exact hc.bumpIntern | false => exact hc
  cases hs with
  | noBLP hblp hcr hu =>
    obtain ⟨himp, hc'⟩ := hConstsResolveAtC_sound hag hcaps heW hcIn
    rw [hcr] at himp hc'
    have hres := himp rfl
    obtain ⟨_, hAnn⟩ := hNoBLP_props heW hblp heF
    obtain ⟨hrawE, huc'⟩ := hUnliftIfChanged_spec heW rfl heW huc
    rw [hu] at hrawE huc'
    exact ⟨heW, hrawE.symm, hAnn, heL, hres, hc', huc'⟩
  | full hcr hann hlpA hu =>
    obtain ⟨himp, hc0a⟩ := hConstsResolveAtC_sound hag hcaps heW hcIn
    rw [hcr] at himp hc0a
    have hres0 := himp rfl
    obtain ⟨heAW, heARes, hAnn, hc'⟩ := annotateCached_sound hfa hwf hrc hnop heW hres0 hc0a hann
    obtain ⟨hrawE, huc'⟩ := hUnliftIfChanged_spec heW rfl heAW huc
    rw [hu] at hrawE huc'
    exact ⟨heAW, hrawE.symm, hAnn, by rw [← hAllLevelParamsDefined_eq lps heAW]; exact hlpA,
           heARes, hc', huc'⟩

/-- Record of one declaration installed in `.ixe` v6 Phase A (`loadOneIxeLazy` or `loadOneIxeDefn`). -/
structure IxeDeclRec where
  idx          : Nat
  kind         : IxeDeclKind
  cid          : ConstId
  key          : Key .anon
  numLvls      : Nat
  cOff         : Nat
  cLen         : Nat
  tyIdA        : ExprId
  valIdA       : ExprId
  okFast       : Bool
  hasBT        : Bool
  hasBV        : Bool
  tyH          : HExpr .anon
  tyA          : HExpr .anon
  tyRawA       : Expr .anon
  valH         : HExpr .anon
  valA         : HExpr .anon
  valRawA      : Expr .anon
  meta0        : UInt32
  ctxBefore    : FinalHEnv .anon
  cBefore      : CheckCache .anon
  cMid         : CheckCache .anon
  cAfter       : CheckCache .anon
  ucBefore     : UnliftCache .anon
  ucMid        : UnliftCache .anon
  ucAfter      : UnliftCache .anon
  numLvlsLt    : numLvls < 64
  cOffLt       : cOff < 2 ^ 32
  cLenLt       : cLen < 2 ^ 32
  keyNonEmpty  : ¬ isConIxEmptyKey key
  keyNotRes    : reservedBasisNames.contains key = false
  keyNotProj   : key.isProjFnShape = false
  keyNotNatOp  : natOpNames.contains key = false
  keyNotDivMod : natDivModNames.contains key = false
  freshBefore  : (ctxBefore.indexedFind? idx key).isNone = true
  ctxBeforeBound : ∀ k p, ctxBefore.findSlot? k = some p → p.1.toNat ≤ idx
  tyHWf        : tyH.Wf
  tyBnd        : tyH.toExpr.looseBVarsBounded 0 = true
  tyNoFV       : tyH.toExpr.hasFvar = false
  tyLP         : tyH.toExpr.allLevelParamsDefined (List.range numLvls) = true
  annotTy      : IxeAnnotStep ctxBefore idx (List.range numLvls) true tyH cBefore ucBefore tyA tyRawA cMid ucMid
  valProps     : kind = .defn →
    valH.Wf ∧ valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
    valH.toExpr.allLevelParamsDefined (List.range numLvls) = true ∧
    IxeAnnotStep ctxBefore idx (List.range numLvls) false valH cMid ucMid valA valRawA cAfter ucAfter
  nonDefnEq    : kind ≠ .defn → cAfter = cMid ∧ ucAfter = ucMid
  fastTy       : okFast = true →
    tyIdA ≠ nullHandle ∧ isScratchHandle tyIdA = false ∧
    NoLetE tyA.toExpr ∧ tyA.toExpr.looseBVarsBounded 0 = true ∧ tyA.toExpr.hasFvar = false ∧
    tyA.toExpr.allLevelParamsDefined (List.range numLvls) = true ∧
    (hasBT = true → ExprNoEmptyKeys tyA.toExpr) ∧
    (hasBT = false → HExpr.hasBLP tyH = false ∧ tyA = tyH)
  fastVal      : okFast = true → kind = .defn →
    valIdA ≠ nullHandle ∧ isScratchHandle valIdA = false ∧
    NoLetE valA.toExpr ∧ valA.toExpr.looseBVarsBounded 0 = true ∧ valA.toExpr.hasFvar = false ∧
    valA.toExpr.allLevelParamsDefined (List.range numLvls) = true ∧
    (hasBV = true → ExprNoEmptyKeys valA.toExpr) ∧
    (hasBV = false → HExpr.hasBLP valH = false ∧ valA = valH)
  slowIds      : okFast = false → tyIdA = nullHandle ∧ valIdA = nullHandle ∧
    cmetaPropFlags meta0 = 0 ∧ cmetaTypeArity meta0 = 0xFFFF
  pfTypeZero   : okFast = true →
    (cmetaPropFlags meta0 &&& pflagTypeAlwaysZero) ≠ 0 →
    cmetaTypeArity meta0 ≠ 0xFFFF →
    ∃ L : Level, tyA.toExpr.peelNeverPis (cmetaTypeArity meta0).toNat = some (.sort L) ∧
      ∀ φ, Level.eval φ L = 0

def IxeDeclRec.isThm (d : IxeDeclRec) : Bool := d.kind == .thm
def IxeDeclRec.isDefn (d : IxeDeclRec) : Bool := d.kind == .defn

def IxeDeclRec.hci (d : IxeDeclRec) : HConstInfo .anon :=
  match d.kind with
  | .thm  => .thmInfo ⟨d.key, List.range d.numLvls, d.tyA⟩ (HExpr.mkBVar 0)
  | .opaq => .axiomInfo ⟨d.key, List.range d.numLvls, d.tyA⟩
  | .defn => .defnInfo ⟨d.key, List.range d.numLvls, d.tyA⟩ d.valA (.regular 1)

def IxeDeclRec.ci (d : IxeDeclRec) : ConstantInfo .anon :=
  match d.kind with
  | .thm  => .thmInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩ (.bvar 0)
  | .opaq => .axiomInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩
  | .defn => .defnInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩ d.valA.toExpr (.regular 1)

def IxeDeclRec.ckind (d : IxeDeclRec) : UInt32 :=
  match d.kind with
  | .thm  => ckindThm
  | .opaq => ckindOpaque
  | .defn => ckindDefn

def IxeDeclRec.taskFlags (d : IxeDeclRec) : UInt32 :=
  let base := match d.kind with
    | .thm  => taskFlagIsThm
    | .opaq => taskFlagIsOpaque
    | .defn => taskFlagIsDefn
  base ||| taskFlagSrcIxeV6 ||| (if d.okFast then 0 else taskFlagNeedsFallback)

/-- Phase-A event trace: either an installed declaration or a skipped `sorryAx`. -/
inductive IxePhaseAEvent where
  | decl (d : IxeDeclRec)
  | sorrySkip (ctx : FinalHEnv .anon) (limit : Nat) (cvRaw : ConstantVal .anon)
      (c0 c1 : CheckCache .anon) (lc0 lc1 : LiftCache .anon) (uc0 uc1 : UnliftCache .anon)
      (res : CheckValRes .anon)
      (hrun : checkConstantValCached 1000000 false ctx limit cvRaw c0 lc0 uc0 = .ok res)
      (hc1 : c1 = res.cache) (hlc1 : lc1 = res.lc) (huc1 : uc1 = res.uc)

def declStepsOf : List IxePhaseAEvent → List IxeDeclRec
  | [] => []
  | .decl d :: rest => d :: declStepsOf rest
  | .sorrySkip .. :: rest => declStepsOf rest

private theorem declStepsOf_append (xs ys : List IxePhaseAEvent) :
    declStepsOf (xs ++ ys) = declStepsOf xs ++ declStepsOf ys := by
  induction xs with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [declStepsOf, ih]

/-- Chain-linking invariant on `evts`: each event's input caches/ctx match the previous event's output. -/
inductive IxeEventChain :
    FinalHEnv .anon → Nat → CheckCache .anon → LiftCache .anon → UnliftCache .anon →
    List IxePhaseAEvent →
    FinalHEnv .anon → Nat → CheckCache .anon → LiftCache .anon → UnliftCache .anon → Prop where
  | nil (ctx lim c lc uc) :
      IxeEventChain ctx lim c lc uc [] ctx lim c lc uc
  | snocDecl {ctx0 ctx1 ctxF : FinalHEnv .anon} {lim0 lim1 limF : Nat}
      {c0 c1 cF : CheckCache .anon} {lc0 lc1 lcF : LiftCache .anon} {uc0 uc1 ucF : UnliftCache .anon}
      {evts : List IxePhaseAEvent} {d : IxeDeclRec}
      (hchain : IxeEventChain ctx0 lim0 c0 lc0 uc0 evts ctx1 lim1 c1 lc1 uc1)
      (hctx : d.ctxBefore = ctx1) (hidx : d.idx = lim1)
      (hc : d.cBefore = c1) (huc : d.ucBefore = uc1)
      (hctxF : ctxF = (ctx1.insertSlot (UInt32.ofNat (lim1 + 1)) d.hci).refreshCaps (lim1 + 1))
      (hlimF : limF = lim1 + 1) (hcF : cF = d.cAfter) (hlcF : lcF = lc1) (hucF : ucF = d.ucAfter) :
      IxeEventChain ctx0 lim0 c0 lc0 uc0 (evts ++ [.decl d]) ctxF limF cF lcF ucF
  | snocSorry {ctx0 ctx1 : FinalHEnv .anon} {lim0 lim1 : Nat}
      {c0 c1 c2 : CheckCache .anon} {lc0 lc1 lc2 : LiftCache .anon} {uc0 uc1 uc2 : UnliftCache .anon}
      {evts : List IxePhaseAEvent} {cvRaw : ConstantVal .anon} {res : CheckValRes .anon}
      (hchain : IxeEventChain ctx0 lim0 c0 lc0 uc0 evts ctx1 lim1 c1 lc1 uc1)
      (hrun : checkConstantValCached 1000000 false ctx1 lim1 cvRaw c1 lc1 uc1 = .ok res)
      (hc2 : c2 = res.cache) (hlc2 : lc2 = res.lc) (huc2 : uc2 = res.uc) :
      IxeEventChain ctx0 lim0 c0 lc0 uc0
        (evts ++ [.sorrySkip ctx1 lim1 cvRaw c1 c2 lc1 lc2 uc1 uc2 res hrun hc2 hlc2 huc2])
        ctx1 lim1 c2 lc2 uc2

/-- Key-injectivity across ALL `ConstId` slots `< ce.consts.size` (installed and empty). -/
def ConIxEnvKeyInj (ce : ConIxEnv) : Prop :=
  ∀ {c₁ c₂ : ConstId}, c₁.toNat < ce.consts.size → c₂.toNat < ce.consts.size →
    ce.keyOfCid c₁ = ce.keyOfCid c₂ → c₁ = c₂

/-- Full Phase-A invariant for `loadAllIxeConstsLoop` with `allowAxioms = false`. -/
structure IxePhaseAInv (cInit : CheckCache .anon) (lcInit : LiftCache .anon) (ucInit : UnliftCache .anon)
    (ctxInit : FinalHEnv .anon) (st : IxeV6PhaseAState) (evts : List IxePhaseAEvent) : Prop where
  envInv       : EnvSoAInv st.env
  keysClean    : ConIxEnvKeysClean st.env
  emptyMeta0   : ConIxEnvEmptyMetaZero st.env
  keyInj       : ConIxEnvKeyInj st.env
  constsGe64   : 64 ≤ st.env.consts.size
  emptySlotKey : ∀ c : ConstId, cmetaKind (st.env.consts.meta0At c) = ckindEmpty →
    cidToRole? c = none → isConIxEmptyKey (st.env.keyOfCid c)
  noRecs       : ∀ c : ConstId, cmetaKind (st.env.consts.meta0At c) ≠ ckindRec
  noProjTbls   : st.env.projTbls.structCid.size = 1
  taskColsSize :
    st.env.tasks.taskDeclLimit.size = st.env.tasks.size ∧
    st.env.tasks.taskCapsSnap.size = st.env.tasks.size ∧
    st.env.tasks.taskFlags.size = st.env.tasks.size ∧
    st.env.tasks.proofByteOff.size = st.env.tasks.size ∧
    st.env.tasks.proofByteLen.size = st.env.tasks.size
  capsZero     : st.capsSnap = 0
  ctxShape     : FinalHEnvShapeInv st.nativeCtx
  ctxNoNat     : st.nativeCtx.hasNat = false
  ctxNoStr     : st.nativeCtx.hasStr = false
  ctxNoPUnit   : st.nativeCtx.hasPUnit = false
  ctxNoNatOps  : st.nativeCtx.natOps = false
  ctxNoInd     : NoIndCtorRec st.nativeCtx
  ctxBound     : ∀ k p, st.nativeCtx.findSlot? k = some p → p.1.toNat ≤ st.nativeLimit
  ctxLenLe     : st.nativeCtx.table.len.toNat ≤ st.nativeLimit
  limitLt      : st.nativeLimit ≤ 1073741823
  ktcWF        : st.keyToCid.WF
  ktcSound     : ∀ k c, st.keyToCid.find? k = some c →
    st.env.keyOfCid c = k ∧ ¬ isConIxEmptyKey k ∧
    c.toNat < st.env.consts.size ∧ cmetaKind (st.env.consts.meta0At c) ≠ ckindEmpty
  chain        : IxeEventChain ctxInit 0 cInit lcInit ucInit evts
    st.nativeCtx st.nativeLimit st.nativeCache st.nativeLC st.nativeUC
  stepsLen     : (declStepsOf evts).length = st.nativeLimit
  tasksLen     : st.env.tasks.size = st.nativeLimit
  stepsSpec    : ∀ (t : Nat) (ht : t < (declStepsOf evts).length),
    let d := (declStepsOf evts)[t]
    d.idx = t ∧
    d.cid.toNat < st.env.consts.size ∧
    st.env.keyOfCid d.cid = d.key ∧
    st.env.consts.meta0At d.cid = d.meta0 ∧
    cmetaKind d.meta0 = d.ckind ∧
    cmetaCanUnfold d.meta0 = (d.kind == .defn && d.okFast) ∧
    cmetaNumLvls d.meta0 = UInt32.ofNat d.numLvls ∧
    st.env.consts.typeIdAt d.cid = d.tyIdA ∧
    st.env.consts.valAt d.cid = (if d.kind == .defn && d.okFast then d.valIdA else nullHandle) ∧
    st.env.consts.declLimitAt d.cid = UInt32.ofNat t ∧
    st.env.consts.capsSnapAt d.cid = 0 ∧
    st.env.tasks.taskCid.getD t 0 = d.cid ∧
    st.env.tasks.taskDeclLimit.getD t 0 = UInt32.ofNat t ∧
    st.env.tasks.taskCapsSnap.getD t 0 = 0 ∧
    st.env.tasks.taskFlags.getD t 0 = d.taskFlags ∧
    st.env.tasks.proofByteOff.getD t 0 = UInt32.ofNat d.cOff ∧
    st.env.tasks.proofByteLen.getD t 0 = UInt32.ofNat d.cLen ∧
    st.nativeCtx.findSlot? d.key = some (UInt32.ofNat (t + 1), d.hci) ∧
    FinalHEnvPrefix d.ctxBefore t st.nativeCtx ∧
    (d.okFast = true →
      ExprDenotes (ConIxArena.ofEnv st.env 64 64) d.tyIdA (exprMapKeys (ceMapKey st.env) d.tyA.toExpr) ∧
      (d.kind = .defn →
        ExprDenotes (ConIxArena.ofEnv st.env 64 64) d.valIdA (exprMapKeys (ceMapKey st.env) d.valA.toExpr)))
  instFromSteps : ∀ (c : ConstId), cmetaKind (st.env.consts.meta0At c) ≠ ckindEmpty →
    ∃ (t : Nat) (ht : t < (declStepsOf evts).length), (declStepsOf evts)[t].cid = c
  pfDepSteps   : ∀ (t : Nat) (ht : t < (declStepsOf evts).length),
    let d := (declStepsOf evts)[t]
    d.okFast = true →
    (cmetaPropFlags d.meta0 &&& pflagAlwaysProp) ≠ 0 →
    (∃ dom bd m, d.tyA.toExpr = .forallE dom bd m ∧ m.pw = .ifAllZero []) ∨
    (∃ (t' : Nat) (ht' : t' < (declStepsOf evts).length) (us : List Level),
      let d' := (declStepsOf evts)[t']
      t' < t ∧
      d.tyA.toExpr.getAppFn = .const d'.key us ∧
      (cmetaPropFlags d'.meta0 &&& pflagTypeAlwaysZero) ≠ 0 ∧
      cmetaTypeArity d'.meta0 ≠ 0xFFFF ∧
      d.tyA.toExpr.numArgs = (cmetaTypeArity d'.meta0).toNat ∧
      us.length = d'.numLvls)

/-! ### Phase-A Base Case (`IxeV6PhaseAState.mkInit`) -/

private theorem conIxEnv_empty_keyOfCid (constCap exprCap : Nat) (cid : ConstId) :
    (ConIxEnv.empty constCap exprCap).keyOfCid cid =
      match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat := by
  let c := if Nat.blt constCap cidFirstUser.toNat then cidFirstUser.toNat else constCap
  have hmk := mkDefaultKeysLoop_spec c (Array.emptyWithCapacity (c + 16)) (fun i hi => by simp at hi)
  unfold ConIxEnv.keyOfCid ConIxEnv.empty; dsimp only
  change (if Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size = true then
      (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).getD cid.toNat (conIxEmptyKey cid.toNat)
      else match cidToRole? cid with | some r => .role r | none => conIxEmptyKey cid.toNat) = _
  cases hb : Nat.blt cid.toNat (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    have hlt : cid.toNat < (ConIxEnv.mkDefaultKeysLoop c (Array.emptyWithCapacity (c + 16))).size :=
      Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
    rw [hmk.1] at hlt
    rw [hmk.2 cid.toNat hlt, UInt32.ofNat_toNat]
    rfl

private theorem conIxEmptyKey_inj {a b : Nat} (h : conIxEmptyKey a = conIxEmptyKey b) : a = b := by
  unfold conIxEmptyKey at h
  injection h with _ h1
  injection h1

private theorem conIxEnv_empty_keyInj (constCap exprCap : Nat) :
    ConIxEnvKeyInj (ConIxEnv.empty constCap exprCap) := by
  intro c₁ c₂ _ _ heq
  rw [conIxEnv_empty_keyOfCid, conIxEnv_empty_keyOfCid] at heq
  cases hr1 : cidToRole? c₁ with
  | some r1 =>
    rw [hr1] at heq
    cases hr2 : cidToRole? c₂ with
    | some r2 => rw [hr2] at heq; cases heq; exact cidToRole?_inj hr1 hr2
    | none => rw [hr2] at heq; exact nomatch heq
  | none =>
    rw [hr1] at heq
    cases hr2 : cidToRole? c₂ with
    | some r2 => rw [hr2] at heq; exact nomatch heq
    | none =>
      rw [hr2] at heq
      exact u32_eq_of_toNat_eq_is (conIxEmptyKey_inj heq)

private theorem conIxEnv_empty_meta0_zero (constCap exprCap : Nat) (c : ConstId) :
    (ConIxEnv.empty constCap exprCap).consts.meta0At c = 0 :=
  ConstSoA.empty_meta0At _ c

private theorem conIxEnv_empty_consts_ge64 (constCap exprCap : Nat) :
    64 ≤ (ConIxEnv.empty constCap exprCap).consts.size := by
  unfold ConIxEnv.empty ConstSoA.size ConstSoA.empty; dsimp only
  rw [mkEnvFill32_size]
  cases hb : Nat.blt constCap cidFirstUser.toNat with
  | true => simp [cidFirstUser]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hge : cidFirstUser.toNat ≤ constCap := Classical.byContradiction fun hlt => by
      have : Nat.blt constCap cidFirstUser.toNat = true := Nat.ble_eq_true_of_le (Nat.lt_of_not_ge hlt)
      rw [this] at hb; exact Bool.noConfusion hb
    have : cidFirstUser.toNat = 64 := by decide
    omega

private theorem conIxEnv_empty_tasks_cols (constCap exprCap : Nat) :
    let t := (ConIxEnv.empty constCap exprCap).tasks
    t.size = 0 ∧ t.taskDeclLimit.size = 0 ∧ t.taskCapsSnap.size = 0 ∧
    t.taskFlags.size = 0 ∧ t.proofByteOff.size = 0 ∧ t.proofByteLen.size = 0 := by
  unfold ConIxEnv.empty TaskPermSoA.size TaskPermSoA.empty
  simp [envEmptyU32]

private theorem isValidHandle32_ne_null_s {e : ExprId} (h : isValidHandle32 e = true) :
    e ≠ nullHandle := by
  intro heq; subst heq; simp [isValidHandle32, nullHandle] at h

private theorem ixePhaseAInv_with_trie {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState}
    {evts : List IxePhaseAEvent} (tr : Ix.Kernel.FinalTrie .anon)
    (h : IxePhaseAInv c0 lc0 uc0 ctx0 st evts) :
    IxePhaseAInv c0 lc0 uc0 ctx0 { st with nativeTrie := tr } evts :=
  { envInv := h.envInv, keysClean := h.keysClean, emptyMeta0 := h.emptyMeta0,
    keyInj := h.keyInj, constsGe64 := h.constsGe64, emptySlotKey := h.emptySlotKey,
    noRecs := h.noRecs, noProjTbls := h.noProjTbls, taskColsSize := h.taskColsSize,
    capsZero := h.capsZero, ctxShape := h.ctxShape, ctxNoNat := h.ctxNoNat,
    ctxNoStr := h.ctxNoStr, ctxNoPUnit := h.ctxNoPUnit, ctxNoNatOps := h.ctxNoNatOps,
    ctxNoInd := h.ctxNoInd, ctxBound := h.ctxBound, ctxLenLe := h.ctxLenLe,
    limitLt := h.limitLt, ktcWF := h.ktcWF, ktcSound := h.ktcSound,
    chain := h.chain, stepsLen := h.stepsLen, tasksLen := h.tasksLen,
    stepsSpec := h.stepsSpec, instFromSteps := h.instFromSteps, pfDepSteps := h.pfDepSteps }

private theorem mkInit_inv (nc : Nat) (hnc : nc ≤ 1073741816) :
    let st0 := IxeV6PhaseAState.mkInit nc
    IxePhaseAInv st0.nativeCache st0.nativeLC st0.nativeUC st0.nativeCtx st0 [] ∧
    FinalHEnvInv st0.nativeCtx ∧
    (∀ k, st0.nativeCtx.findSlot? k = none) ∧
    st0.nativeCache.Ok Env.empty ∧ st0.nativeLC.Sound ∧ st0.nativeUC.Sound := by
  unfold IxeV6PhaseAState.mkInit; dsimp only
  have hctxInv : FinalHEnvInv (FinalHEnv.empty (md := .anon)
      (if Nat.ble nc 8 = true then 16 else FinalHEnv.nextPow2Loop 26 (nc * 2 + 16) 256) false) ∧
      (FinalHEnv.empty (md := .anon)
        (if Nat.ble nc 8 = true then 16 else FinalHEnv.nextPow2Loop 26 (nc * 2 + 16) 256) false).table.len.toNat = 0 ∧
      ∀ k, (FinalHEnv.empty (md := .anon)
        (if Nat.ble nc 8 = true then 16 else FinalHEnv.nextPow2Loop 26 (nc * 2 + 16) 256) false).findSlot? k = none := by
    cases Nat.ble nc 8 with
    | true =>
      simp only [↓reduceIte]; exact FinalHEnv.empty_inv (m := 4) (by decide) (by omega) false
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hpow, _, hm⟩ := Ix.Kernel.nextPow2Loop_le_31 (target := nc * 2 + 16) (by omega)
      exact FinalHEnv.empty_inv hpow hm false
  let ce0 := if Nat.ble nc 8 = true then ConIxEnv.empty 16 32 else ConIxEnv.empty (natMax 128 (nc + 64)) (natMax 256 (nc * 8))
  have hE : EnvSoAInv ce0 ∧ ConIxEnvKeysClean ce0 ∧ ConIxEnvEmptyMetaZero ce0 ∧ ConIxEnvKeyInj ce0 ∧
      64 ≤ ce0.consts.size ∧
      (∀ c, cidToRole? c = none → isConIxEmptyKey (ce0.keyOfCid c)) ∧
      (∀ c, cmetaKind (ce0.consts.meta0At c) ≠ ckindRec) ∧
      ce0.projTbls.structCid.size = 1 ∧
      (ce0.tasks.size = 0 ∧ ce0.tasks.taskDeclLimit.size = 0 ∧ ce0.tasks.taskCapsSnap.size = 0 ∧
        ce0.tasks.taskFlags.size = 0 ∧ ce0.tasks.proofByteOff.size = 0 ∧ ce0.tasks.proofByteLen.size = 0) ∧
      (∀ c, cmetaKind (ce0.consts.meta0At c) = ckindEmpty) := by
    have h1 : ∀ a b, EnvSoAInv (ConIxEnv.empty a b) ∧ ConIxEnvKeysClean (ConIxEnv.empty a b) ∧
        ConIxEnvEmptyMetaZero (ConIxEnv.empty a b) ∧ ConIxEnvKeyInj (ConIxEnv.empty a b) ∧
        64 ≤ (ConIxEnv.empty a b).consts.size ∧
        (∀ c, cidToRole? c = none → isConIxEmptyKey ((ConIxEnv.empty a b).keyOfCid c)) ∧
        (∀ c, cmetaKind ((ConIxEnv.empty a b).consts.meta0At c) ≠ ckindRec) ∧
        (ConIxEnv.empty a b).projTbls.structCid.size = 1 ∧
        ((ConIxEnv.empty a b).tasks.size = 0 ∧ (ConIxEnv.empty a b).tasks.taskDeclLimit.size = 0 ∧
          (ConIxEnv.empty a b).tasks.taskCapsSnap.size = 0 ∧ (ConIxEnv.empty a b).tasks.taskFlags.size = 0 ∧
          (ConIxEnv.empty a b).tasks.proofByteOff.size = 0 ∧ (ConIxEnv.empty a b).tasks.proofByteLen.size = 0) ∧
        (∀ c, cmetaKind ((ConIxEnv.empty a b).consts.meta0At c) = ckindEmpty) := fun a b =>
      ⟨ConIxEnv.empty_inv a b, ConIxEnv.empty_keysClean a b, ConIxEnv.empty_emptyMetaZero a b,
       conIxEnv_empty_keyInj a b, conIxEnv_empty_consts_ge64 a b,
       fun c hcr => by rw [conIxEnv_empty_keyOfCid, hcr]; exact isConIxEmptyKey_conIxEmptyKey _,
       fun c => by rw [conIxEnv_empty_meta0_zero]; decide,
       by unfold ConIxEnv.empty ProjTableSoA.empty; simp [envEmptyU32],
       conIxEnv_empty_tasks_cols a b,
       fun c => by rw [conIxEnv_empty_meta0_zero]; rfl⟩
    dsimp only [ce0]; cases Nat.ble nc 8 <;> simpa using h1 _ _
  refine ⟨{
    envInv       := hE.1
    keysClean    := hE.2.1
    emptyMeta0   := hE.2.2.1
    keyInj       := hE.2.2.2.1
    constsGe64   := hE.2.2.2.2.1
    emptySlotKey := fun c _ hcr => hE.2.2.2.2.2.1 c hcr
    noRecs       := hE.2.2.2.2.2.2.1
    noProjTbls   := hE.2.2.2.2.2.2.2.1
    taskColsSize := by
      have ⟨hs, h1, h2, h3, h4, h5⟩ := hE.2.2.2.2.2.2.2.2.1
      exact ⟨h1.trans hs.symm, h2.trans hs.symm, h3.trans hs.symm, h4.trans hs.symm, h5.trans hs.symm⟩
    capsZero     := rfl
    ctxShape     := hctxInv.1.toShape
    ctxNoNat     := rfl
    ctxNoStr     := rfl
    ctxNoPUnit   := rfl
    ctxNoNatOps  := rfl
    ctxNoInd     := fun k p hp => by rw [hctxInv.2.2 k] at hp; exact nomatch hp
    ctxBound     := fun k p hp => by rw [hctxInv.2.2 k] at hp; exact nomatch hp
    ctxLenLe     := by rw [hctxInv.2.1]; exact Nat.le_refl 0
    limitLt      := Nat.zero_le _
    ktcWF        := KeyTrie.WF_empty
    ktcSound     := fun k c hf => by rw [KeyTrie.find?_empty] at hf; exact nomatch hf
    chain        := .nil ..
    stepsLen     := rfl
    tasksLen     := hE.2.2.2.2.2.2.2.2.1.1
    stepsSpec    := fun _ ht => absurd ht (Nat.not_lt_zero _)
    instFromSteps := fun c hne => absurd (hE.2.2.2.2.2.2.2.2.2 c) hne
    pfDepSteps   := fun _ ht => absurd ht (Nat.not_lt_zero _)
  }, hctxInv.1, hctxInv.2.2, CheckCache.Ok.empty Env.empty,
     LiftCache.empty_sound _, UnliftCache.empty_sound _⟩

/-! ### Phase-A Preservation Helpers -/

private theorem keyInj_of_same_consts_keys {ce₁ ce₂ : ConIxEnv}
    (h : ConIxEnvKeyInj ce₁) (hcs : ce₂.consts = ce₁.consts) (hks : ce₂.constKeys = ce₁.constKeys) :
    ConIxEnvKeyInj ce₂ := by
  intro c₁ c₂ h1 h2 heq
  have hk : ∀ c, ce₂.keyOfCid c = ce₁.keyOfCid c := fun c => by unfold ConIxEnv.keyOfCid; rw [hks]
  rw [hk, hk] at heq; rw [hcs] at h1 h2; exact h h1 h2 heq

private theorem envPhaseAInv_lift_lvlsExprs {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    {ce' : ConIxEnv} (hext : EnvLvlsExprsExt st.env ce') (hce' : EnvSoAInv ce') :
    IxePhaseAInv c0 lc0 uc0 ctx0 { st with env := ce' } evts := by
  have hkeyEq : ∀ c, ce'.keyOfCid c = st.env.keyOfCid c := fun c => hext.keyOfCid_eq c
  have hextFull := hext.ext
  refine {
    envInv       := hce'
    keysClean    := hext.keysClean hinv.keysClean
    emptyMeta0   := hext.emptyMetaZero hinv.emptyMeta0
    keyInj       := keyInj_of_same_consts_keys hinv.keyInj hext.consts hext.keys
    constsGe64   := by rw [hext.consts]; exact hinv.constsGe64
    emptySlotKey := fun c hm hcr => by
      rw [hkeyEq]; exact hinv.emptySlotKey c (by rw [hext.consts] at hm; exact hm) hcr
    noRecs       := by rw [hext.consts]; exact hinv.noRecs
    noProjTbls   := by rw [hext.projTbls]; exact hinv.noProjTbls
    taskColsSize := by rw [hext.tasks]; exact hinv.taskColsSize
    capsZero     := hinv.capsZero
    ctxShape     := hinv.ctxShape
    ctxNoNat     := hinv.ctxNoNat
    ctxNoStr     := hinv.ctxNoStr
    ctxNoPUnit   := hinv.ctxNoPUnit
    ctxNoNatOps  := hinv.ctxNoNatOps
    ctxNoInd     := hinv.ctxNoInd
    ctxBound     := hinv.ctxBound
    ctxLenLe     := hinv.ctxLenLe
    limitLt      := hinv.limitLt
    ktcWF        := hinv.ktcWF
    ktcSound     := fun k c hf => by
      have ⟨h1, h2, h3, h4⟩ := hinv.ktcSound k c hf
      exact ⟨(hkeyEq c).trans h1, h2, by rw [hext.consts]; exact h3, by rw [hext.consts]; exact h4⟩
    chain        := hinv.chain
    stepsLen     := hinv.stepsLen
    tasksLen     := by rw [hext.tasks]; exact hinv.tasksLen
    stepsSpec    := fun t ht => by
      have hs := hinv.stepsSpec t ht
      refine ⟨hs.1, by rw [hext.consts]; exact hs.2.1, (hkeyEq _).trans hs.2.2.1,
        by rw [hext.consts]; exact hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        by rw [hext.consts]; exact hs.2.2.2.2.2.2.2.1,
        by rw [hext.consts]; exact hs.2.2.2.2.2.2.2.2.1,
        by rw [hext.consts]; exact hs.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.consts]; exact hs.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hext.tasks]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hok => ?_⟩
      obtain ⟨hDT, hDV⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hok
      have hfk : ceMapKey ce' = ceMapKey st.env := by
        funext k; unfold ceMapKey; split
        · rw [hkeyEq]
        · rfl
      have hextAr : ConIxEnvExt (ConIxArena.ofEnv st.env 64 64).env (ConIxArena.ofEnv ce' 64 64).env := by
        rw [env_ofEnv, env_ofEnv]; exact hextFull
      have hkeysAr : (ConIxArena.ofEnv ce' 64 64).env.constKeys = (ConIxArena.ofEnv st.env 64 64).env.constKeys := by
        rw [env_ofEnv, env_ofEnv]; exact hext.keys
      refine ⟨?_, ?_⟩
      · rw [hfk]
        exact exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv st.env 64 64)
          (a₂ := ConIxArena.ofEnv ce' 64 64) hextAr hkeysAr rfl rfl hDT
      · intro hdef
        rw [hfk]
        exact exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv st.env 64 64)
          (a₂ := ConIxArena.ofEnv ce' 64 64) hextAr hkeysAr rfl rfl (hDV hdef)
    instFromSteps := fun c hne => hinv.instFromSteps c (by rw [hext.consts] at hne; exact hne)
    pfDepSteps   := hinv.pfDepSteps
  }

private theorem taskPermSoA_pushTask_spec (ts : TaskPermSoA) (cid lim caps flags pOff pLen : UInt32)
    (hsz1 : ts.taskDeclLimit.size = ts.size) (hsz2 : ts.taskCapsSnap.size = ts.size)
    (hsz3 : ts.taskFlags.size = ts.size) (hsz4 : ts.proofByteOff.size = ts.size)
    (hsz5 : ts.proofByteLen.size = ts.size) :
    let ts' := ts.pushTask cid lim caps flags pOff pLen
    ts'.size = ts.size + 1 ∧
    (ts'.taskDeclLimit.size = ts'.size ∧ ts'.taskCapsSnap.size = ts'.size ∧
     ts'.taskFlags.size = ts'.size ∧ ts'.proofByteOff.size = ts'.size ∧ ts'.proofByteLen.size = ts'.size) ∧
    (∀ i, i < ts.size →
      ts'.taskCid.getD i 0 = ts.taskCid.getD i 0 ∧
      ts'.taskDeclLimit.getD i 0 = ts.taskDeclLimit.getD i 0 ∧
      ts'.taskCapsSnap.getD i 0 = ts.taskCapsSnap.getD i 0 ∧
      ts'.taskFlags.getD i 0 = ts.taskFlags.getD i 0 ∧
      ts'.proofByteOff.getD i 0 = ts.proofByteOff.getD i 0 ∧
      ts'.proofByteLen.getD i 0 = ts.proofByteLen.getD i 0) ∧
    ts'.taskCid.getD ts.size 0 = cid ∧
    ts'.taskDeclLimit.getD ts.size 0 = lim ∧
    ts'.taskCapsSnap.getD ts.size 0 = caps ∧
    ts'.taskFlags.getD ts.size 0 = flags ∧
    ts'.proofByteOff.getD ts.size 0 = pOff ∧
    ts'.proofByteLen.getD ts.size 0 = pLen := by
  rcases ts with ⟨tc, tl, tcp, tf, po, pl⟩
  unfold TaskPermSoA.pushTask TaskPermSoA.size at *
  dsimp only at hsz1 hsz2 hsz3 hsz4 hsz5 ⊢
  simp only [u32_or_zero]
  refine ⟨by rw [Array.size_push],
    ⟨by rw [Array.size_push, Array.size_push, hsz1],
     by rw [Array.size_push, Array.size_push, hsz2],
     by rw [Array.size_push, Array.size_push, hsz3],
     by rw [Array.size_push, Array.size_push, hsz4],
     by rw [Array.size_push, Array.size_push, hsz5]⟩,
    fun i hi =>
      ⟨array_getD_push_lt_is _ _ 0 hi,
       array_getD_push_lt_is _ _ 0 (by omega),
       array_getD_push_lt_is _ _ 0 (by omega),
       array_getD_push_lt_is _ _ 0 (by omega),
       array_getD_push_lt_is _ _ 0 (by omega),
       array_getD_push_lt_is _ _ 0 (by omega)⟩,
    array_getD_push_eq_is _ _ 0,
    by rw [← hsz1]; exact array_getD_push_eq_is _ _ 0,
    by rw [← hsz2]; exact array_getD_push_eq_is _ _ 0,
    by rw [← hsz3]; exact array_getD_push_eq_is _ _ 0,
    by rw [← hsz4]; exact array_getD_push_eq_is _ _ 0,
    by rw [← hsz5]; exact array_getD_push_eq_is _ _ 0⟩

private theorem installConst_keyInj {ce ce' : ConIxEnv} {cid : ConstId} {key : Key .anon}
    (hinj : ConIxEnvKeyInj ce) (hclean : ConIxEnvKeysClean ce)
    (hKeyCid : ce'.keyOfCid cid = key)
    (hKeyOth : ∀ c, c ≠ cid → ce'.keyOfCid c = ce.keyOfCid c)
    (hkNonEmpty : ¬ isConIxEmptyKey key)
    (hKeyFresh : ∀ c, c.toNat < ce.consts.size → ce.keyOfCid c = key → c = cid)
    (hKeyGeEmpty : ∀ c, ce.consts.size ≤ c.toNat → isConIxEmptyKey (ce.keyOfCid c)) :
    ConIxEnvKeyInj ce' := by
  intro c₁ c₂ _ _ heq
  by_cases hc1 : c₁ = cid
  · subst c₁
    by_cases hc2 : c₂ = cid
    · exact hc2.symm
    · rw [hKeyCid, hKeyOth c₂ hc2] at heq
      by_cases hlt2 : c₂.toNat < ce.consts.size
      · exact (hKeyFresh c₂ hlt2 heq.symm).symm
      · exfalso; exact hkNonEmpty (heq ▸ hKeyGeEmpty c₂ (Nat.le_of_not_lt hlt2))
  · by_cases hc2 : c₂ = cid
    · subst c₂
      rw [hKeyCid, hKeyOth c₁ hc1] at heq
      by_cases hlt1 : c₁.toNat < ce.consts.size
      · exact hKeyFresh c₁ hlt1 heq
      · exfalso; exact hkNonEmpty (heq.symm ▸ hKeyGeEmpty c₁ (Nat.le_of_not_lt hlt1))
    · rw [hKeyOth c₁ hc1, hKeyOth c₂ hc2] at heq
      by_cases hlt1 : c₁.toNat < ce.consts.size
      · by_cases hlt2 : c₂.toNat < ce.consts.size
        · exact hinj hlt1 hlt2 heq
        · exfalso
          have hem2 := hKeyGeEmpty c₂ (Nat.le_of_not_lt hlt2)
          have h2eq := hclean.emptyIdx c₂ hem2
          have h1eq := hclean.emptyIdx c₁ (heq ▸ hem2)
          rw [h1eq, h2eq] at heq
          have := conIxEmptyKey_inj heq; omega
      · by_cases hlt2 : c₂.toNat < ce.consts.size
        · exfalso
          have hem1 := hKeyGeEmpty c₁ (Nat.le_of_not_lt hlt1)
          have h1eq := hclean.emptyIdx c₁ hem1
          have h2eq := hclean.emptyIdx c₂ (heq.symm ▸ hem1)
          rw [h1eq, h2eq] at heq
          have := conIxEmptyKey_inj heq; omega
        · have h1eq := hclean.emptyIdx c₁ (hKeyGeEmpty c₁ (Nat.le_of_not_lt hlt1))
          have h2eq := hclean.emptyIdx c₂ (hKeyGeEmpty c₂ (Nat.le_of_not_lt hlt2))
          rw [h1eq, h2eq] at heq
          exact u32_eq_of_toNat_eq_is (conIxEmptyKey_inj heq)

private theorem ixe_slot_key_props {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    {cid : ConstId} {addr : Address}
    (hSlotEmpty : cmetaKind (st.env.consts.meta0At cid) = ckindEmpty)
    (hFresh : (st.nativeCtx.indexedFind? st.nativeLimit
      (match cidToRole? cid with | some r => .role r | none => .id addr)).isNone = true) :
    let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
    ¬ isConIxEmptyKey key ∧
    (isConIxEmptyKey (st.env.keyOfCid cid) ∨ st.env.keyOfCid cid = key) ∧
    (∀ r, cidToRole? cid = some r → key = .role r) ∧
    (∀ c, c.toNat < st.env.consts.size → st.env.keyOfCid c = key → c = cid) ∧
    (∀ c, st.env.consts.size ≤ c.toNat → isConIxEmptyKey (st.env.keyOfCid c)) := by
  let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
  have hkNE : ¬ isConIxEmptyKey key := by
    dsimp only [key]; cases cidToRole? cid with
    | some r => exact not_isConIxEmptyKey_role r
    | none => exact not_isConIxEmptyKey_id addr
  have hRoleOk : ∀ r, cidToRole? cid = some r → key = .role r := fun r hr => by
    dsimp only [key]; rw [hr]
  have hSlotOk : isConIxEmptyKey (st.env.keyOfCid cid) ∨ st.env.keyOfCid cid = key := by
    cases hr : cidToRole? cid with
    | some r => exact Or.inr ((hinv.keysClean.roles cid r hr).trans (hRoleOk r hr).symm)
    | none => exact Or.inl (hinv.emptySlotKey cid hSlotEmpty hr)
  have hGeEmpty : ∀ c, st.env.consts.size ≤ c.toNat → isConIxEmptyKey (st.env.keyOfCid c) := by
    intro c hge
    have hcr : cidToRole? c = none := by
      cases h : cidToRole? c with
      | none => rfl
      | some r => have := cidToRole?_lt_64 h; have := hinv.constsGe64; omega
    have hm : cmetaKind (st.env.consts.meta0At c) = ckindEmpty := by
      unfold ConstSoA.meta0At; rw [array_getD_of_ge_is _ 0 hge]; rfl
    exact hinv.emptySlotKey c hm hcr
  have hFreshKey : ∀ c, c.toNat < st.env.consts.size → st.env.keyOfCid c = key → c = cid := by
    intro c _ hkEq
    by_cases hinst : cmetaKind (st.env.consts.meta0At c) = ckindEmpty
    · cases hrc : cidToRole? c with
      | none => exact absurd (hkEq ▸ hinv.emptySlotKey c hinst hrc) hkNE
      | some r =>
        have hkc : st.env.keyOfCid c = .role r := hinv.keysClean.roles c r hrc
        rw [hkc] at hkEq
        cases hrcid : cidToRole? cid with
        | none => dsimp only [key] at hkEq; rw [hrcid] at hkEq; exact nomatch hkEq
        | some r2 =>
          dsimp only [key] at hkEq; rw [hrcid] at hkEq; cases hkEq
          exact cidToRole?_inj hrc hrcid
    · exfalso
      obtain ⟨t, ht, hcidT⟩ := hinv.instFromSteps c hinst
      have hs := hinv.stepsSpec t ht
      dsimp only at hs
      rw [hcidT] at hs
      have hkeyT : (declStepsOf evts)[t].key = key := hs.2.2.1.symm.trans hkEq
      have hfs := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hkeyT] at hfs
      have hidx : st.nativeCtx.indexedFind? st.nativeLimit key = some (declStepsOf evts)[t].hci := by
        unfold FinalHEnv.indexedFind?; rw [hfs]; dsimp only
        have hle : (UInt32.ofNat (t + 1)).toNat ≤ st.nativeLimit := by
          rw [u32_ofNat_toNat_is (by have := hinv.limitLt; have := hinv.stepsLen; omega)]
          rw [← hinv.stepsLen]; omega
        rw [Nat.ble_eq_true_of_le hle]; rfl
      rw [hidx] at hFresh; exact nomatch hFresh
  exact ⟨hkNE, hSlotOk, hRoleOk, hFreshKey, hGeEmpty⟩

private theorem maskClosed_of_maskZero {ce : ConIxEnv} (hce : EnvSoAInv ce) {e : ExprId} {E : Expr .anon}
    (hE : ExprDenotes (ConIxArena.ofEnv ce 64 64) e E)
    (hlo : ce.exprs.maskLoAt e = 0) (hhi : ce.exprs.maskHiAt e = 0) :
    E.looseBVarsBounded 0 = true := by
  have hiA := ConIxArena.ofEnv_arenaInv hce (ec := 64) (lc := 64) (by decide) (by decide)
  have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hE.real
  have hcl : exprMaskClosed (ConIxArena.ofEnv ce 64 64) e = true := by
    unfold exprMaskClosed ConIxArena.exprMaskLo ConIxArena.exprMaskHi
    simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero, hlo, hhi]
    decide
  exact maskIsClosed_looseBVarsBounded (hiA.metaOk hE).mask hcl

/-- Common step-builder after `installConstWithMasks` + `pushTask` + `insertSlot.refreshCaps` + `keyToCid.insert`. -/
private theorem advanceIxePhaseAInv_decl {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    {cePre : ConIxEnv} (hextPre : EnvLvlsExprsExt st.env cePre) (hcePre : EnvSoAInv cePre)
    {d : IxeDeclRec}
    (hidx : d.idx = st.nativeLimit)
    (hlimLt : st.nativeLimit < 1073741823)
    (hctxB : d.ctxBefore = st.nativeCtx)
    (hcB : d.cBefore = st.nativeCache) (hucB : d.ucBefore = st.nativeUC)
    {addr : Address}
    (hkeyEq : d.key = match cidToRole? d.cid with | some r => .role r | none => .id addr)
    (hSlotEmpty : cmetaKind (cePre.consts.meta0At d.cid) = ckindEmpty)
    {hintKind : UInt32} {aux0 : UInt32} {canUnfold : Bool}
    (hUnfEq : (d.ckind == ckindDefn && canUnfold) = (d.kind == .defn && d.okFast))
    {myKey : UInt32} {nsGroup : UInt32}
    (hTyDenPre : d.okFast = true → ExprDenotes (ConIxArena.ofEnv cePre 64 64) d.tyIdA d.tyA.toExpr)
    (hValDenPre : d.okFast = true → d.kind = .defn → ExprDenotes (ConIxArena.ofEnv cePre 64 64) d.valIdA d.valA.toExpr)
    (hPfMatch : d.okFast = true →
      let (pf, tar) := computePropFlagsForConst cePre d.ckind d.tyIdA 0
      cmetaPropFlags d.meta0 = pf ∧ cmetaTypeArity d.meta0 = tar)
    (hMeta0Eq :
      let ce3 := installConstWithMasks cePre d.cid d.key d.ckind hintKind canUnfold
        (UInt32.ofNat d.numLvls) d.tyIdA (if d.kind == .defn then d.valIdA else nullHandle)
        aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
      ce3.consts.meta0At d.cid = d.meta0) :
    let ce3 := installConstWithMasks cePre d.cid d.key d.ckind hintKind canUnfold
      (UInt32.ofNat d.numLvls) d.tyIdA (if d.kind == .defn then d.valIdA else nullHandle)
      aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
    let tasks' := ce3.tasks.pushTask d.cid (UInt32.ofNat st.nativeLimit) st.capsSnap d.taskFlags
      (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen)
    let limit' := st.nativeLimit + 1
    let ctx' := (st.nativeCtx.insertSlot (UInt32.ofNat limit') d.hci).refreshCaps limit'
    let st' : IxeV6PhaseAState :=
      { st with
        env := { ce3 with tasks := tasks' }
        taskNs := st.taskNs.push nsGroup
        nativeCtx := ctx'
        nativeLimit := limit'
        nativeTrie := st.nativeTrie.overlay d.ci
        nativeCache := d.cAfter
        nativeUC := d.ucAfter
        keyToCid := st.keyToCid.insert d.key d.cid }
    IxePhaseAInv c0 lc0 uc0 ctx0 st' (evts ++ [.decl d]) := by
  have hinvPre := envPhaseAInv_lift_lvlsExprs hinv hextPre hcePre
  have hFresh' : (st.nativeCtx.indexedFind? st.nativeLimit d.key).isNone = true := by
    rw [← hctxB, ← hidx]; exact d.freshBefore
  have ⟨hkNE, hSlotOk, hRoleOk, hFreshKey, hGeEmpty⟩ :=
    ixe_slot_key_props hinvPre (cid := d.cid) (addr := addr) hSlotEmpty (hkeyEq ▸ hFresh')
  rw [← hkeyEq] at hkNE hSlotOk hRoleOk hFreshKey
  have hKindLt : d.ckind.toNat < 8 := by unfold IxeDeclRec.ckind; cases d.kind <;> decide
  have hKindNe0 : d.ckind ≠ ckindEmpty := by unfold IxeDeclRec.ckind; cases d.kind <;> decide
  have hNotInd : d.ckind ≠ ckindInd := by unfold IxeDeclRec.ckind; cases d.kind <;> decide
  have hNlLt : (UInt32.ofNat d.numLvls).toNat < 64 := by
    rw [u32_ofNat_toNat_is (by have := d.numLvlsLt; omega)]; exact d.numLvlsLt
  let rawValId := if d.kind == .defn then d.valIdA else nullHandle
  let ce3 := installConstWithMasks cePre d.cid d.key d.ckind hintKind canUnfold
    (UInt32.ofNat d.numLvls) d.tyIdA rawValId aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
  have hInst :
      ce3.levels = cePre.levels ∧ ce3.exprs = cePre.exprs ∧ ce3.recRules = cePre.recRules ∧
      ce3.projTbls = cePre.projTbls ∧ ce3.tasks = cePre.tasks ∧ ce3.failed = cePre.failed ∧
      cePre.consts.size ≤ ce3.consts.size ∧ d.cid.toNat < ce3.consts.size ∧
      ce3.keyOfCid d.cid = d.key ∧
      (∀ c, c ≠ d.cid → ce3.keyOfCid c = cePre.keyOfCid c) ∧
      cmetaKind (ce3.consts.meta0At d.cid) = d.ckind ∧
      cmetaCanUnfold (ce3.consts.meta0At d.cid) = (d.ckind == ckindDefn && canUnfold) ∧
      cmetaNumLvls (ce3.consts.meta0At d.cid) = UInt32.ofNat d.numLvls ∧
      ce3.consts.typeIdAt d.cid = d.tyIdA ∧
      ce3.consts.valAt d.cid = (if d.ckind == ckindDefn && canUnfold then rawValId else nullHandle) ∧
      ce3.consts.aux1At d.cid = 0 ∧
      ce3.consts.declLimitAt d.cid = UInt32.ofNat st.nativeLimit ∧
      ce3.consts.capsSnapAt d.cid = st.capsSnap ∧
      (∀ c, c ≠ d.cid → c.toNat < cePre.consts.size →
        ce3.consts.meta0At c = cePre.consts.meta0At c ∧ ce3.consts.typeIdAt c = cePre.consts.typeIdAt c ∧
        ce3.consts.valAt c = cePre.consts.valAt c ∧ ce3.consts.aux0At c = cePre.consts.aux0At c ∧
        ce3.consts.aux1At c = cePre.consts.aux1At c ∧ ce3.consts.declLimitAt c = cePre.consts.declLimitAt c ∧
        ce3.consts.capsSnapAt c = cePre.consts.capsSnapAt c) ∧
      (∀ c, c ≠ d.cid → cePre.consts.size ≤ c.toNat → ce3.consts.meta0At c = 0) ∧
      ConIxEnvExt cePre ce3 ∧ ConIxEnvKeysClean ce3 ∧ ConIxEnvEmptyMetaZero ce3 ∧ EnvSoAInv ce3 := by
    cases hok : d.okFast with
    | true =>
      have hsp := installConstWithMasks_spec cePre d.cid d.key d.ckind hintKind canUnfold
        (UInt32.ofNat d.numLvls) d.tyIdA rawValId aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
        hcePre hinvPre.keysClean hinvPre.emptyMeta0 hkNE hSlotOk hRoleOk hSlotEmpty
        hKindLt hKindNe0 hNlLt (hTyDenPre hok)
      dsimp only at hsp
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | false =>
      have ⟨htyN, _, _, _⟩ := d.slowIds hok
      have hsp := installConstWithMasks_nullType_spec cePre d.cid d.key d.ckind hintKind canUnfold
        (UInt32.ofNat d.numLvls) rawValId aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
        hcePre hinvPre.keysClean hinvPre.emptyMeta0 hkNE hSlotOk hRoleOk hSlotEmpty
        hKindLt hKindNe0 hNotInd hNlLt
      dsimp only at hsp
      have hce3Eq : ce3 = installConstWithMasks cePre d.cid d.key d.ckind hintKind canUnfold
          (UInt32.ofNat d.numLvls) nullHandle rawValId aux0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap := by
        simp only [ce3, htyN]
      rw [hce3Eq]
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htyN ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨hlv3, hex3, hrr3, hpt3, htk3, hfl3, hcsLe, hcidLt, hKeyCid, hKeyOth,
          hKindCid, hUnfCid, hNlCid, hTyCid, hValCid, hAx1Cid, hDlCid, hCsCid,
          hOthC, hGeC, hext3, hclean3, hem03, hce3⟩ := hInst
  let tasks' := ce3.tasks.pushTask d.cid (UInt32.ofNat st.nativeLimit) st.capsSnap d.taskFlags
    (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen)
  let ce4 : ConIxEnv := { ce3 with tasks := tasks' }
  have htsSpec := taskPermSoA_pushTask_spec ce3.tasks d.cid (UInt32.ofNat st.nativeLimit) st.capsSnap d.taskFlags
    (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen)
    (htk3 ▸ hinvPre.taskColsSize.1) (htk3 ▸ hinvPre.taskColsSize.2.1)
    (htk3 ▸ hinvPre.taskColsSize.2.2.1) (htk3 ▸ hinvPre.taskColsSize.2.2.2.1)
    (htk3 ▸ hinvPre.taskColsSize.2.2.2.2)
  have hExt34 : ConIxEnvExt ce3 ce4 := by
    change ConIxEnvExt ce3 { ce3 with tasks := tasks' }
    rcases ce3 with ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩
    exact {
      lvlsLe := Nat.le_refl _, lvlsAgree := fun _ _ => ⟨rfl, rfl, rfl⟩,
      exprsLe := Nat.le_refl _, exprsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      lvlSlicesLe := Nat.le_refl _, lvlSlicesAgree := fun _ _ => rfl,
      extraLe := Nat.le_refl _, extra1Le := Nat.le_refl _, extraAgree := fun _ _ => ⟨rfl, rfl⟩,
      natLe := Nat.le_refl _, natAgree := fun _ _ => rfl,
      strOffLe := Nat.le_refl _, strOffAgree := fun _ _ => rfl,
      strBytesLe := Nat.le_refl _, strBytesAgree := fun _ _ => rfl,
      constsLe := Nat.le_refl _, constsAgree := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      recRulesLe := Nat.le_refl _, recRulesAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      projTblsLe := Nat.le_refl _, projBodiesLe := Nat.le_refl _, projGuardsLe := Nat.le_refl _,
      projTblsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      projBodiesAgree := fun _ _ => rfl, projGuardsAgree := fun _ _ => rfl,
      keysAgree := fun _ _ => rfl
    }
  have hce4 : EnvSoAInv ce4 := envSoAInv_of_same_lvls_exprs hce3 hExt34 hclean3 hem03 rfl rfl hce3.wf.2.2.2.2.2.2.2
  have hclean4 : ConIxEnvKeysClean ce4 :=
    ⟨hclean3.emptyIdx, hclean3.roles, hclean3.rolesInBounds, hclean3.instNonEmpty⟩
  have hem04 : ConIxEnvEmptyMetaZero ce4 := hem03
  have hKeyInj4 : ConIxEnvKeyInj ce4 :=
    installConst_keyInj hinvPre.keyInj hinvPre.keysClean hKeyCid hKeyOth hkNE hFreshKey hGeEmpty
  -- Native `FinalHEnv` step via `insertSlot_refresh_prefix`
  have hHciName : d.hci.name = d.key := by unfold IxeDeclRec.hci; cases d.kind <;> rfl
  have hProjF : keyIsProjFnShapeFO d.hci.name = false := by
    rw [hHciName, keyIsProjFnShapeFO_eq]; exact d.keyNotProj
  obtain ⟨hShape', hBd', hLen', hPrefStep⟩ :=
    Ix.Kernel.insertSlot_refresh_prefix hinv.ctxShape hinv.ctxBound hinv.ctxLenLe hlimLt
      (hHciName.symm ▸ hFresh') hProjF
  have hNotIndNew : (∃ cv v, d.hci = .thmInfo cv v) ∨ (∃ cv, d.hci = .axiomInfo cv) ∨ (∃ cv v h, d.hci = .defnInfo cv v h) := by
    unfold IxeDeclRec.hci; cases d.kind with
    | thm => exact Or.inl ⟨_, _, rfl⟩
    | opaq => exact Or.inr (Or.inl ⟨_, rfl⟩)
    | defn => exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
  have hHsFresh : ∀ k p, st.nativeCtx.findSlot? k = some p → p.1.toNat ≠ st.nativeLimit + 1 :=
    fun k p hp => by have := hinv.ctxBound k p hp; omega
  obtain ⟨_, hNatOps1, _, hFindSelf1, hFindOth1⟩ :=
    Ix.Kernel.FinalHEnv.insertSlot_shape_spec hinv.ctxShape (by have := hinv.ctxLenLe; omega)
      (slot := st.nativeLimit + 1) (by omega) (by omega) hHsFresh d.hci
  let ctx1 := st.nativeCtx.insertSlot (UInt32.ofNat (st.nativeLimit + 1)) d.hci
  have hNoInd1 : NoIndCtorRec ctx1 := by
    intro k p hp
    by_cases hk : k = d.hci.name
    · subst hk; rw [hFindSelf1] at hp; obtain rfl := Option.some.inj hp; exact hNotIndNew
    · rw [hFindOth1 k hk] at hp; exact hinv.ctxNoInd k p hp
  have hNoNat1 : ctx1.hasNat = false := by
    have : ∀ (c : FinalHEnv .anon) s h, (c.insertSlot s h).hasNat = c.hasNat := fun c s h => by
      unfold FinalHEnv.insertSlot; cases h.name <;> rfl
    rw [this]; exact hinv.ctxNoNat
  have hNoStr1 : ctx1.hasStr = false := by
    have : ∀ (c : FinalHEnv .anon) s h, (c.insertSlot s h).hasStr = c.hasStr := fun c s h => by
      unfold FinalHEnv.insertSlot; cases h.name <;> rfl
    rw [this]; exact hinv.ctxNoStr
  have hNoPU1 : ctx1.hasPUnit = false := by
    have : ∀ (c : FinalHEnv .anon) s h, (c.insertSlot s h).hasPUnit = c.hasPUnit := fun c s h => by
      unfold FinalHEnv.insertSlot; cases h.name <;> rfl
    rw [this]; exact hinv.ctxNoPUnit
  have hRefEq : ctx1.refreshCaps (st.nativeLimit + 1) = ctx1 :=
    refreshCaps_eq_of_noIndCtorRec hNoInd1 hNoNat1 hNoStr1 hNoPU1 (st.nativeLimit + 1)
  have hNoInd' : NoIndCtorRec (ctx1.refreshCaps (st.nativeLimit + 1)) := by rw [hRefEq]; exact hNoInd1
  have hFindSelf' : (ctx1.refreshCaps (st.nativeLimit + 1)).findSlot? d.key =
      some (UInt32.ofNat (st.nativeLimit + 1), d.hci) := by
    rw [FinalHEnv.refreshCaps_findSlot?, ← hHciName]; exact hFindSelf1
  have hFindOth' : ∀ k', k' ≠ d.key →
      (ctx1.refreshCaps (st.nativeLimit + 1)).findSlot? k' = st.nativeCtx.findSlot? k' := fun k' hne => by
    rw [FinalHEnv.refreshCaps_findSlot?]; exact hFindOth1 k' (hHciName.symm ▸ hne)
  have hStepsApp : declStepsOf (evts ++ [.decl d]) = declStepsOf evts ++ [d] := by
    rw [declStepsOf_append]; rfl
  have hStepsLen' : (declStepsOf (evts ++ [.decl d])).length = st.nativeLimit + 1 := by
    rw [hStepsApp, List.length_append, List.length_singleton, hinv.stepsLen]
  have hEmptySlot4 : ∀ c : ConstId, cmetaKind (ce4.consts.meta0At c) = ckindEmpty →
      cidToRole? c = none → isConIxEmptyKey (ce4.keyOfCid c) := by
    intro c hm hcr
    by_cases hcc : c = d.cid
    · subst c; change cmetaKind (ce3.consts.meta0At d.cid) = ckindEmpty at hm
      rw [hKindCid] at hm; exact absurd hm hKindNe0
    · change isConIxEmptyKey (ce3.keyOfCid c); rw [hKeyOth c hcc]
      by_cases hlt : c.toNat < cePre.consts.size
      · change cmetaKind (ce3.consts.meta0At c) = ckindEmpty at hm
        rw [(hOthC c hcc hlt).1] at hm
        exact hinvPre.emptySlotKey c hm hcr
      · exact hGeEmpty c (Nat.le_of_not_lt hlt)
  have hNoRecs4 : ∀ c : ConstId, cmetaKind (ce4.consts.meta0At c) ≠ ckindRec := by
    intro c
    by_cases hcc : c = d.cid
    · subst c; change cmetaKind (ce3.consts.meta0At d.cid) ≠ ckindRec
      rw [hKindCid]; unfold IxeDeclRec.ckind; cases d.kind <;> decide
    · by_cases hlt : c.toNat < cePre.consts.size
      · change cmetaKind (ce3.consts.meta0At c) ≠ ckindRec
        rw [(hOthC c hcc hlt).1]; exact hinvPre.noRecs c
      · change cmetaKind (ce3.consts.meta0At c) ≠ ckindRec
        rw [hGeC c hcc (Nat.le_of_not_lt hlt)]; decide
  have hInstFrom4 : ∀ c : ConstId, cmetaKind (ce4.consts.meta0At c) ≠ ckindEmpty →
      ∃ (t : Nat) (ht : t < (declStepsOf (evts ++ [.decl d])).length),
        (declStepsOf (evts ++ [.decl d]))[t].cid = c := by
    intro c hne
    by_cases hcc : c = d.cid
    · subst c
      refine ⟨st.nativeLimit, by rw [hStepsLen']; omega, ?_⟩
      simp only [hStepsApp]
      have hge : (declStepsOf evts).length ≤ st.nativeLimit := by rw [hinv.stepsLen]; exact Nat.le_refl _
      rw [List.getElem_append_right hge]
      simp [hinv.stepsLen]
    · by_cases hlt : c.toNat < cePre.consts.size
      · change cmetaKind (ce3.consts.meta0At c) ≠ ckindEmpty at hne
        rw [(hOthC c hcc hlt).1] at hne
        obtain ⟨t, ht, hcidT⟩ := hinvPre.instFromSteps c hne
        refine ⟨t, by rw [hStepsApp, List.length_append]; omega, ?_⟩
        simp only [hStepsApp]; rw [List.getElem_append_left ht]; exact hcidT
      · change cmetaKind (ce3.consts.meta0At c) ≠ ckindEmpty at hne
        rw [hGeC c hcc (Nat.le_of_not_lt hlt)] at hne; exact absurd rfl hne
  have hKtcSound' : ∀ k c, (st.keyToCid.insert d.key d.cid).find? k = some c →
      ce4.keyOfCid c = k ∧ ¬ isConIxEmptyKey k ∧
      c.toNat < ce4.consts.size ∧ cmetaKind (ce4.consts.meta0At c) ≠ ckindEmpty := by
    intro k c hf
    rw [KeyTrie.find?_insert hinv.ktcWF d.key k d.cid] at hf
    cases hkB : (k == d.key) with
    | true =>
      simp only [hkB, ↓reduceIte, Option.some.injEq] at hf
      have hkEq : k = d.key := eq_of_beq hkB
      subst hkEq; subst hf
      exact ⟨hKeyCid, hkNE, hcidLt, by change cmetaKind (ce3.consts.meta0At d.cid) ≠ ckindEmpty; rw [hKindCid]; exact hKindNe0⟩
    | false =>
      simp only [hkB, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨h1, h2, h3, h4⟩ := hinvPre.ktcSound k c hf
      have hcc : c ≠ d.cid := fun heq => by
        subst heq; exact absurd hSlotEmpty h4
      exact ⟨(hKeyOth c hcc).trans h1, h2, Nat.lt_of_lt_of_le h3 hcsLe,
        by change cmetaKind (ce3.consts.meta0At c) ≠ ckindEmpty; rw [(hOthC c hcc h3).1]; exact h4⟩
  refine {
    envInv       := hce4
    keysClean    := hclean4
    emptyMeta0   := hem04
    keyInj       := hKeyInj4
    constsGe64   := Nat.le_trans hinvPre.constsGe64 hcsLe
    emptySlotKey := hEmptySlot4
    noRecs       := hNoRecs4
    noProjTbls   := by change ce3.projTbls.structCid.size = 1; rw [hpt3]; exact hinvPre.noProjTbls
    taskColsSize := htsSpec.2.1
    capsZero     := hinv.capsZero
    ctxShape     := hShape'
    ctxNoNat     := by rw [hRefEq]; exact hNoNat1
    ctxNoStr     := by rw [hRefEq]; exact hNoStr1
    ctxNoPUnit   := by rw [hRefEq]; exact hNoPU1
    ctxNoNatOps  := by rw [FinalHEnv.refreshCaps_natOps, hNatOps1]; exact hinv.ctxNoNatOps
    ctxNoInd     := hNoInd'
    ctxBound     := hBd'
    ctxLenLe     := hLen'
    limitLt      := hlimLt
    ktcWF        := KeyTrie.WF_insert hinv.ktcWF d.key d.cid
    ktcSound     := hKtcSound'
    chain        := .snocDecl hinv.chain hctxB hidx hcB hucB rfl rfl rfl rfl rfl
    stepsLen     := hStepsLen'
    tasksLen     := by change tasks'.size = st.nativeLimit + 1; rw [htsSpec.1, htk3, hinvPre.tasksLen]
    stepsSpec    := fun t ht => ?_
    instFromSteps := hInstFrom4
    pfDepSteps   := fun t ht hok hpf => ?_
  }
  · -- `stepsSpec`
    by_cases hlt : t < (declStepsOf evts).length
    · have hGet : (declStepsOf (evts ++ [.decl d]))[t] = (declStepsOf evts)[t] := by
        simp only [hStepsApp]; exact List.getElem_append_left hlt
      simp only [hGet]
      have hs := hinvPre.stepsSpec t hlt
      let prev := (declStepsOf evts)[t]
      have hcc : prev.cid ≠ d.cid := fun heq => by
        have hkm : cmetaKind (cePre.consts.meta0At prev.cid) = prev.ckind := by rw [hs.2.2.2.1]; exact hs.2.2.2.2.1
        rw [heq, hSlotEmpty] at hkm
        revert hkm; unfold IxeDeclRec.ckind; cases prev.kind <;> intro hkm <;> exact absurd hkm (by decide)
      have hkeyNe : prev.key ≠ d.key := fun heq => by
        have h1 : cePre.keyOfCid prev.cid = d.key := hs.2.2.1.trans heq
        exact hcc (hFreshKey prev.cid hs.2.1 h1)
      have hO := hOthC prev.cid hcc hs.2.1
      have hT := htsSpec.2.2.1 t (by rw [htk3, hinvPre.tasksLen, ← hinv.stepsLen]; exact hlt)
      have hPrefT : FinalHEnvPrefix prev.ctxBefore t (ctx1.refreshCaps (st.nativeLimit + 1)) :=
        FinalHEnvPrefix.trans (hs.1 ▸ prev.ctxBeforeBound) (by rw [← hinv.stepsLen]; omega)
          hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPrefStep
      refine ⟨hs.1, Nat.lt_of_lt_of_le hs.2.1 hcsLe, (hKeyOth prev.cid hcc).trans hs.2.2.1,
        hO.1.trans hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hO.2.1.trans hs.2.2.2.2.2.2.2.1, hO.2.2.1.trans hs.2.2.2.2.2.2.2.2.1,
        hO.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.2.2.2.2.1,
        hT.1.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.1.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.2.1.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.2.2.1.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.2.2.2.1.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hT.2.2.2.2.2.trans (htk3 ▸ hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        (hFindOth' prev.key hkeyNe).trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPrefT,
        fun hokP => ?_⟩
      obtain ⟨hDT, hDV⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hokP
      have hext34All : ConIxEnvExt cePre ce4 := hext3.trans hExt34
      have hext34Ar : ConIxEnvExt (ConIxArena.ofEnv cePre 64 64).env (ConIxArena.ofEnv ce4 64 64).env := by
        rw [env_ofEnv, env_ofEnv]; exact hext34All
      have hcleanPreAr : ConIxEnvKeysClean (ConIxArena.ofEnv cePre 64 64).env := by
        rw [env_ofEnv]; exact hinvPre.keysClean
      dsimp only at hDT
      refine ⟨?_, fun hdef => ?_⟩
      · have h1 := exprDenotes_of_envExt (a₁ := ConIxArena.ofEnv cePre 64 64)
          (a₂ := ConIxArena.ofEnv ce4 64 64) hext34Ar hcleanPreAr rfl rfl hDT
        rw [env_ofEnv] at h1
        rwa [exprMapKeys_ceMapKey_comp hext34All hinvPre.keysClean] at h1
      · have hDVd := hDV hdef
        dsimp only at hDVd
        have h1 := exprDenotes_of_envExt (a₁ := ConIxArena.ofEnv cePre 64 64)
          (a₂ := ConIxArena.ofEnv ce4 64 64) hext34Ar hcleanPreAr rfl rfl hDVd
        rw [env_ofEnv] at h1
        rwa [exprMapKeys_ceMapKey_comp hext34All hinvPre.keysClean] at h1
    · have htEq : t = st.nativeLimit := by rw [hStepsLen'] at ht; rw [hinv.stepsLen] at hlt; omega
      subst htEq
      have hGet : (declStepsOf (evts ++ [.decl d]))[st.nativeLimit] = d := by
        simp only [hStepsApp]
        have hge : (declStepsOf evts).length ≤ st.nativeLimit := by rw [hinv.stepsLen]; exact Nat.le_refl _
        rw [List.getElem_append_right hge]
        simp [hinv.stepsLen]
      simp only [hGet]
      have hTsAt : ce3.tasks.size = st.nativeLimit := htk3 ▸ hinvPre.tasksLen
      have hValAt4 : ce4.consts.valAt d.cid = (if d.kind == .defn && d.okFast then d.valIdA else nullHandle) := by
        change ce3.consts.valAt d.cid = _
        rw [hValCid, hUnfEq]
        cases hd : (d.kind == .defn) with
        | false => simp
        | true => cases d.okFast <;> simp [rawValId, hd]
      have hPrefNew : FinalHEnvPrefix d.ctxBefore st.nativeLimit (ctx1.refreshCaps (st.nativeLimit + 1)) := by
        rw [hctxB]; exact hPrefStep
      refine ⟨hidx, hcidLt, hKeyCid, hMeta0Eq, hMeta0Eq ▸ hKindCid, hMeta0Eq ▸ (hUnfCid.trans hUnfEq),
        hMeta0Eq ▸ hNlCid, hTyCid, hValAt4, hDlCid, hCsCid.trans hinv.capsZero,
        hTsAt ▸ htsSpec.2.2.2.1, hTsAt ▸ htsSpec.2.2.2.2.1,
        (hTsAt ▸ htsSpec.2.2.2.2.2.1).trans hinv.capsZero,
        hTsAt ▸ htsSpec.2.2.2.2.2.2.1, hTsAt ▸ htsSpec.2.2.2.2.2.2.2.1,
        hTsAt ▸ htsSpec.2.2.2.2.2.2.2.2, hFindSelf', hPrefNew, fun hok => ?_⟩
      have hext34All : ConIxEnvExt cePre ce4 := hext3.trans hExt34
      have hext34Ar : ConIxEnvExt (ConIxArena.ofEnv cePre 64 64).env (ConIxArena.ofEnv ce4 64 64).env := by
        rw [env_ofEnv, env_ofEnv]; exact hext34All
      have hcleanPreAr : ConIxEnvKeysClean (ConIxArena.ofEnv cePre 64 64).env := by
        rw [env_ofEnv]; exact hinvPre.keysClean
      refine ⟨?_, fun hdef => ?_⟩
      · have h1 := exprDenotes_of_envExt (a₁ := ConIxArena.ofEnv cePre 64 64)
          (a₂ := ConIxArena.ofEnv ce4 64 64) hext34Ar hcleanPreAr rfl rfl (hTyDenPre hok)
        rwa [env_ofEnv] at h1
      · have h1 := exprDenotes_of_envExt (a₁ := ConIxArena.ofEnv cePre 64 64)
          (a₂ := ConIxArena.ofEnv ce4 64 64) hext34Ar hcleanPreAr rfl rfl (hValDenPre hok hdef)
        rwa [env_ofEnv] at h1
  · -- `pfDepSteps`
    by_cases hlt : t < (declStepsOf evts).length
    · have hGet : (declStepsOf (evts ++ [.decl d]))[t]'ht = (declStepsOf evts)[t]'hlt := by
        simp only [hStepsApp]; exact List.getElem_append_left hlt
      simp only [hGet] at hok hpf ⊢
      rcases hinvPre.pfDepSteps t hlt hok hpf with hFor | ⟨t', ht', us, htlt, hfn, hpz, har, hna, hus⟩
      · exact Or.inl hFor
      · right
        have ht'2 : t' < (declStepsOf (evts ++ [.decl d])).length := by
          rw [hStepsApp, List.length_append]; omega
        have hGet' : (declStepsOf (evts ++ [.decl d]))[t']'ht'2 = (declStepsOf evts)[t']'ht' := by
          simp only [hStepsApp]; exact List.getElem_append_left ht'
        exact ⟨t', ht'2, us, htlt,
          by simp only [hGet']; exact hfn,
          by simp only [hGet']; exact hpz,
          by simp only [hGet']; exact har,
          by simp only [hGet']; exact hna,
          by simp only [hGet']; exact hus⟩
    · have htEq : t = st.nativeLimit := by rw [hStepsLen'] at ht; rw [hinv.stepsLen] at hlt; omega
      subst htEq
      have hGet : (declStepsOf (evts ++ [.decl d]))[st.nativeLimit]'ht = d := by
        simp only [hStepsApp]
        have hge : (declStepsOf evts).length ≤ st.nativeLimit := by rw [hinv.stepsLen]; exact Nat.le_refl _
        rw [List.getElem_append_right hge]; simp [hinv.stepsLen]
      simp only [hGet] at hok hpf ⊢
      have hsp := computePropFlagsForConst_spec hcePre d.ckind 0 (hTyDenPre hok)
      have hpm := hPfMatch hok
      rcases hcf : computePropFlagsForConst cePre d.ckind d.tyIdA 0 with ⟨pf, tar⟩
      rw [hcf] at hsp hpm; dsimp only at hsp hpm
      rw [hpm.1] at hpf
      have hisProp := hsp.2.2.1 hpf
      rcases isTypeSortPropEnv_spec (hTyDenPre hok) hisProp with hFor | ⟨hcid, us, hfn, hltC, hpz, har, hna, hus⟩
      · exact Or.inl hFor
      · right
        have hInstH : cmetaKind (cePre.consts.meta0At hcid) ≠ ckindEmpty := by
          intro hem
          have hz := hinvPre.emptyMeta0 hcid hem
          rw [hz] at hpz; exact hpz rfl
        obtain ⟨t', ht', hcidT'⟩ := hinvPre.instFromSteps hcid hInstH
        have hs' := hinvPre.stepsSpec t' ht'
        dsimp only at hs'
        rw [hcidT'] at hs'
        have ht'2 : t' < (declStepsOf (evts ++ [.decl d])).length := by
          rw [hStepsApp, List.length_append]; omega
        have hGet' : (declStepsOf (evts ++ [.decl d]))[t']'ht'2 = (declStepsOf evts)[t']'ht' := by
          simp only [hStepsApp]; exact List.getElem_append_left ht'
        refine ⟨t', ht'2, us,
          by rw [← hinv.stepsLen]; exact ht', ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hGet']; rw [← hs'.2.2.1]; exact hfn
        · simp only [hGet']; rw [← hs'.2.2.2.1]; exact hpz
        · simp only [hGet']; rw [← hs'.2.2.2.1]; exact har
        · simp only [hGet']; rw [← hs'.2.2.2.1]; exact hna
        · simp only [hGet']
          rw [hs'.2.2.2.1] at hus
          rw [hs'.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by have := ((declStepsOf evts)[t']'ht').numLvlsLt; omega)] at hus
          exact hus

private theorem parseDefnHdr_numLvls_lt (bs : Array UInt8) (endPos pos : Nat) :
    let h := parseDefnHdr bs endPos pos
    h.ok = true → h.numLvls.toNat < 64 := by
  unfold parseDefnHdr; dsimp only
  split; · intro h; exact Bool.noConfusion h
  split; · intro h; exact Bool.noConfusion h
  rcases hExt : (if (((bsReadU8 bs endPos pos).snd >>> (4 : UInt8)) &&& (8 : UInt8)) == (8 : UInt8) then
    let (okE, ext) := bsReadU8 bs endPos (pos + 1)
    (okE && ext != (0 : UInt8) && Nat.blt ext.toNat 4, pos + 2)
    else (true, pos + 1)) with ⟨okExt, p1⟩
  dsimp only
  split; · intro h; exact Bool.noConfusion h
  split; · intro h; exact Bool.noConfusion h
  generalize hRL : bsReadTagN0 bs endPos p1 = rL
  split
  · intro h; exact Bool.noConfusion h
  · rename_i hlt; intro _
    have h1 := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlt)).2
    have hlt64 : rL.val < 64 := by
      cases hb : Nat.blt rL.val 64 with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      | false => rw [hb] at h1; exact Bool.noConfusion h1
    dsimp only; rw [u32_ofNat_toNat_is (by omega)]; exact hlt64

private theorem parseVariantHdrV6_numLvls_lt (bs : Array UInt8) (endPos pos : Nat) :
    let h := parseVariantHdrV6 bs endPos pos
    h.ok = true → h.isProj = false → h.vkind ≠ 3 → h.vkind ≠ 6 → h.numLvls.toNat < 64 := by
  unfold parseVariantHdrV6; dsimp only
  split; · intro h; exact Bool.noConfusion h
  split
  · unfold parseVariantHdrD; dsimp only
    split
    · intro hok _ _ _; exact parseDefnHdr_numLvls_lt bs endPos _ hok
    · split
      · unfold parseRecrHdr; dsimp only
        split; · intro h; exact Bool.noConfusion h
        split; · intro h; exact Bool.noConfusion h
        intro _ _ hv3 _; exact absurd rfl hv3
      · split
        · split; · intro h; exact Bool.noConfusion h
          generalize hRL : bsReadTagN0 bs endPos ((bsReadTagN4 bs endPos pos).pos + 1) = rL
          split; · intro h; exact Bool.noConfusion h
          rename_i hlt; intro _ _ _ _
          have h1 := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlt)).2
          have hlt64 : rL.val < 64 := by
            cases hb : Nat.blt rL.val 64 with
            | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
            | false => rw [hb] at h1; exact Bool.noConfusion h1
          dsimp only; rw [u32_ofNat_toNat_is (by omega)]; exact hlt64
        · split
          · split; · intro h; exact Bool.noConfusion h
            generalize hRL : bsReadTagN0 bs endPos ((bsReadTagN4 bs endPos pos).pos + 1) = rL
            split; · intro h; exact Bool.noConfusion h
            rename_i hlt; intro _ _ _ _
            have h1 := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlt)).2
            have hlt64 : rL.val < 64 := by
              cases hb : Nat.blt rL.val 64 with
              | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
              | false => rw [hb] at h1; exact Bool.noConfusion h1
            dsimp only; rw [u32_ofNat_toNat_is (by omega)]; exact hlt64
          · split
            · split; · intro h; exact Bool.noConfusion h
              intro _ hp _ _; exact Bool.noConfusion hp
            · split
              · split; · intro h; exact Bool.noConfusion h
                intro _ hp _ _; exact Bool.noConfusion hp
              · intro h; exact Bool.noConfusion h
  · split
    · split; · intro h; exact Bool.noConfusion h
      split; · intro h; exact Bool.noConfusion h
      intro _ _ _ hv6; exact absurd rfl hv6
    · intro h; exact Bool.noConfusion h

private theorem loadOneIxeLazy_preserves {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    (isThm : Bool) (hdr : V6HdrInfo) (cid : ConstId) (addr : Address)
    (tyId myKey nsGroup : UInt32) (tyH : HExpr .anon) (cOff cLen : Nat)
    (env2 : ConIxEnv)
    (hext2 : EnvLvlsExprsExt st.env env2) (hce2 : EnvSoAInv env2)
    (hNlLt : hdr.numLvls.toNat < 64)
    (hLimLt : st.nativeLimit < 1073741823)
    (hSlotEmpty : cmetaKind (env2.consts.meta0At cid) = ckindEmpty)
    (hFresh : (st.nativeCtx.indexedFind? st.nativeLimit
      (match cidToRole? cid with | some r => .role r | none => .id addr)).isNone = true)
    (hNotRes : ixeReservedNonDefKey (match cidToRole? cid with | some r => .role r | none => .id addr) = false)
    (hTyHWf : tyH.Wf)
    (hTyDen : ExprDenotes (ConIxArena.ofEnv env2 64 64) tyId tyH.toExpr)
    (_hTyNoScr : isScratchHandle tyId = false) :
    let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
    let st' := loadOneIxeLazy isThm hdr cid key (mkIxeLpListLoop hdr.numLvls.toNat 0 []) tyId
      (UInt32.ofNat st.nativeLimit) myKey nsGroup tyH cOff cLen env2 st
    st'.status = 0 → ∃ evts', IxePhaseAInv c0 lc0 uc0 ctx0 st' evts' := by
  let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
  have hlpEq : mkIxeLpListLoop hdr.numLvls.toNat 0 [] = List.range hdr.numLvls.toNat := mkIxeLpList_eq_range _
  have hResParts : natOpNames.contains key = false ∧ natDivModNames.contains key = false ∧
      reservedBasisNames.contains key = false ∧ key.isProjFnShape = false := by
    unfold ixeReservedNonDefKey at hNotRes
    obtain ⟨h1, hproj⟩ := Bool.or_eq_false_iff.mp hNotRes
    obtain ⟨h2, hres⟩ := Bool.or_eq_false_iff.mp h1
    obtain ⟨h3, _⟩ := Bool.or_eq_false_iff.mp h2
    obtain ⟨h4, _⟩ := Bool.or_eq_false_iff.mp h3
    obtain ⟨hno, hdm⟩ := Bool.or_eq_false_iff.mp h4
    rw [keyListContainsFO_eq] at hno hdm hres
    rw [keyIsProjFnShapeFO_eq] at hproj
    exact ⟨hno, hdm, hres, hproj⟩
  unfold loadOneIxeLazy; dsimp only
  rw [hlpEq]
  split
  · intro h; simp [rejectIxeStEnv] at h
  rename_i hgNF
  have hgF := Bool.eq_false_iff.mpr hgNF
  obtain ⟨hg5, _⟩ := Bool.or_eq_false_iff.mp hgF
  obtain ⟨hg4, hcLenB⟩ := Bool.or_eq_false_iff.mp hg5
  obtain ⟨hg3, hcOffB⟩ := Bool.or_eq_false_iff.mp hg4
  obtain ⟨hg2, hlpB⟩ := Bool.or_eq_false_iff.mp hg3
  obtain ⟨hlbB, hfvB⟩ := Bool.or_eq_false_iff.mp hg2
  have hTyBnd : tyH.toExpr.looseBVarsBounded 0 = true := by
    rw [← hTyHWf.looseBVarsBounded_eq 0]; cases hb : HExpr.looseBVarsBounded 0 tyH <;> simp_all
  have hTyNoFV : tyH.toExpr.hasFvar = false := by
    rw [← hTyHWf.hasFvar_eq]; exact hfvB
  have hTyLP : tyH.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true := by
    rw [← hAllLevelParamsDefined_eq _ hTyHWf]; cases hb : hAllLevelParamsDefined _ tyH <;> simp_all
  have hcOffLt : cOff < 2 ^ 32 := Classical.byContradiction fun hge => by
    rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)] at hcOffB; exact Bool.noConfusion hcOffB
  have hcLenLt : cLen < 2 ^ 32 := Classical.byContradiction fun hge => by
    rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)] at hcLenB; exact Bool.noConfusion hcLenB
  rcases hCR : hConstsResolveAtC st.nativeCtx st.nativeLimit tyH st.nativeCache.bumpIntern with ⟨tyResOk, c0a⟩
  dsimp only
  cases tyResOk with
  | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hAnnEq : (if (!HExpr.hasBLP tyH) = true then Ix.Kernel.CacheRes.ok tyH c0a
        else annotateCached 1000000 st.nativeCtx false 0 tyH c0a) with
    | err => dsimp only [rejectIxeStEnv]; intro h; exact absurd h (by decide)
    | ok tyA c1 =>
      dsimp only
      cases hlpA : hAllLevelParamsDefined (List.range hdr.numLvls.toNat) tyA with
      | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hU : hUnliftIfChanged tyH.toExpr tyH tyA st.nativeUC with ⟨tyRawA, uc1⟩
        dsimp only
        cases hAnc : declAnchorOkFO
            (if isThm = true then .thmDecl ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ (.bvar 0)
             else .opaqueDecl ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ (.bvar 0)) with
        | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
        | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hAnnotTy : IxeAnnotStep st.nativeCtx st.nativeLimit (List.range hdr.numLvls.toNat) true
            tyH st.nativeCache st.nativeUC tyA tyRawA c1 uc1 := by
          cases hbt : HExpr.hasBLP tyH with
          | false =>
            rw [hbt] at hAnnEq; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnEq
            obtain ⟨rfl, rfl⟩ := hAnnEq
            exact .noBLP hbt hCR hU
          | true =>
            rw [hbt] at hAnnEq; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAnnEq
            exact .full hCR hAnnEq hlpA hU
        have hKtc2 : ∀ k c, st.keyToCid.find? k = some c → env2.keyOfCid c = k ∧ ¬ isConIxEmptyKey k := by
          intro k c hf; have h1 := hinv.ktcSound k c hf
          exact ⟨(hext2.keyOfCid_eq c).trans h1.1, h1.2.1⟩
        have hIntSpec :
            let (okTeRaw, env2a, tyIdA) :=
              if HExpr.hasBLP tyH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
              else (true, env2, tyId)
            EnvLvlsExprsExt env2 env2a ∧ EnvSoAInv env2a ∧
            (okTeRaw = true →
              isSentinel32 tyIdA = false ∧
              ExprDenotes (ConIxArena.ofEnv env2a 64 64) tyIdA tyA.toExpr ∧
              NoLetE tyA.toExpr ∧
              tyA.toExpr.hasFvar = false ∧
              tyA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
              (HExpr.hasBLP tyH = true → ExprNoEmptyKeys tyA.toExpr) ∧
              (HExpr.hasBLP tyH = false → tyA = tyH)) := by
          cases hbt : HExpr.hasBLP tyH with
          | false =>
            rw [hbt] at hAnnEq; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnEq
            obtain ⟨rfl, rfl⟩ := hAnnEq
            simp only [Bool.false_eq_true, ↓reduceIte]
            have ⟨hnl, _⟩ := hNoBLP_props hTyHWf hbt hTyNoFV
            have hns : isSentinel32 tyId = false := by
              have hhi2 := ConIxArena.ofEnv_arenaInv hce2 (ec := 64) (lc := 64) (by decide) (by decide)
              have ⟨_, _, hlt⟩ := (ofEnv_realExpr_iff 64 64 tyId).mp hTyDen.real
              have hmax := hhi2.envMax
              rw [env_ofEnv] at hmax
              unfold isSentinel32
              cases hb : u32Le falseSentinel32 tyId with
              | false => rfl
              | true =>
                have hge := (u32Le_eq_true _ _).mp hb
                have : falseSentinel32.toNat = 0xFFFFFFFC := by decide
                have : maxPhaseAHandles = 2 ^ 29 := by decide
                omega
            exact ⟨EnvLvlsExprsExt.refl env2, hce2, fun _ =>
              ⟨hns, hTyDen, hnl, hTyNoFV, hTyLP, fun hc => False.elim hc, fun _ => trivial⟩⟩
          | true =>
            simp only [↓reduceIte]
            unfold internIxeHExprToEnv
            have hsp := internIxeHExprToEnvGo_spec st.keyToCid hdr.numLvls.toNat 16384 tyA 32768 hce2 hKtc2
            rcases hG : internIxeHExprToEnvGo st.keyToCid hdr.numLvls.toNat 16384 tyA env2 32768 with ⟨ok1, e1, id1, b1⟩
            rw [hG] at hsp; dsimp only at hsp ⊢
            exact ⟨hsp.1, hsp.2.1, fun hok =>
              let ⟨hs1, hd1, hnl1, hfv1, hlp1, hne1⟩ := hsp.2.2 hok
              ⟨hs1, hd1, hnl1, hfv1, hlp1, fun _ => hne1, fun hc => Bool.noConfusion hc⟩⟩
        rcases hInt : (if HExpr.hasBLP tyH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
            else (true, env2, tyId)) with ⟨okTeRaw, env2a, tyIdA⟩
        rw [hInt] at hIntSpec; dsimp only at hIntSpec ⊢
        obtain ⟨hext2a, hce2a, hIntOk⟩ := hIntSpec
        let okTe := okTeRaw && isValidHandle32 tyIdA &&
          (env2a.exprs.maskLoAt tyIdA == (0 : UInt32)) && (env2a.exprs.maskHiAt tyIdA == (0 : UInt32))
        let safeTyId := if okTe = true then tyIdA else nullHandle
        let ckind := if isThm = true then ckindThm else ckindOpaque
        let ce3 := installConstWithMasks env2a cid key ckind hintOpaque false
          hdr.numLvls safeTyId nullHandle 0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
        let dKind : IxeDeclKind := if isThm then .thm else .opaq
        have hNlEq : UInt32.ofNat hdr.numLvls.toNat = hdr.numLvls := UInt32.ofNat_toNat
        have hOkTeProps : okTe = true →
            safeTyId = tyIdA ∧ tyIdA ≠ nullHandle ∧ isScratchHandle tyIdA = false ∧
            ExprDenotes (ConIxArena.ofEnv env2a 64 64) tyIdA tyA.toExpr ∧
            NoLetE tyA.toExpr ∧ tyA.toExpr.looseBVarsBounded 0 = true ∧ tyA.toExpr.hasFvar = false ∧
            tyA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
            (HExpr.hasBLP tyH = true → ExprNoEmptyKeys tyA.toExpr) ∧
            (HExpr.hasBLP tyH = false → tyA = tyH) := by
          intro hok
          have ⟨h123, hhiB⟩ := Bool.and_eq_true_iff.mp hok
          have ⟨h12, hloB⟩ := Bool.and_eq_true_iff.mp h123
          have ⟨hokRaw, hvalH⟩ := Bool.and_eq_true_iff.mp h12
          have ⟨_, hDenA, hnlA, hfvA, hlpA, hneA, hnbA⟩ := hIntOk hokRaw
          have hlo : env2a.exprs.maskLoAt tyIdA = 0 := (beqU32_eq_true _ _).mp hloB
          have hhi : env2a.exprs.maskHiAt tyIdA = 0 := (beqU32_eq_true _ _).mp hhiB
          have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 tyIdA).mp hDenA.real
          exact ⟨by simp [safeTyId, hok], isValidHandle32_ne_null_s hvalH, hns, hDenA, hnlA,
            maskClosed_of_maskZero hce2a hDenA hlo hhi, hfvA, hlpA, hneA, hnbA⟩
        have hinv2a := envPhaseAInv_lift_lvlsExprs hinv (hext2.trans hext2a) hce2a
        have hSlot2a : cmetaKind (env2a.consts.meta0At cid) = ckindEmpty := by
          rw [hext2a.consts]; exact hSlotEmpty
        have ⟨hkNE, hSlotOk, hRoleOk, _, _⟩ :=
          ixe_slot_key_props hinv2a (cid := cid) (addr := addr) hSlot2a hFresh
        have hMetaPf :
            (okTe = true →
              let (pf, tar) := computePropFlagsForConst env2a ckind safeTyId 0
              cmetaPropFlags (ce3.consts.meta0At cid) = pf ∧ cmetaTypeArity (ce3.consts.meta0At cid) = tar) ∧
            (okTe = false →
              cmetaPropFlags (ce3.consts.meta0At cid) = 0 ∧ cmetaTypeArity (ce3.consts.meta0At cid) = 0xFFFF) := by
          constructor
          · intro hok
            have hDen := (hOkTeProps hok).2.2.2.1
            have hsp := installConstWithMasks_spec env2a cid key ckind hintOpaque false hdr.numLvls
              safeTyId nullHandle 0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
              hce2a hinv2a.keysClean hinv2a.emptyMeta0 hkNE hSlotOk hRoleOk hSlot2a
              (by cases isThm <;> decide) (by cases isThm <;> decide) hNlLt
              (by rw [(hOkTeProps hok).1]; exact hDen)
            dsimp only at hsp
            exact ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          · intro hno
            have hsn : safeTyId = nullHandle := by simp [safeTyId, hno]
            have hsp := installConstWithMasks_nullType_spec env2a cid key ckind hintOpaque false hdr.numLvls
              nullHandle 0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
              hce2a hinv2a.keysClean hinv2a.emptyMeta0 hkNE hSlotOk hRoleOk hSlot2a
              (by cases isThm <;> decide) (by cases isThm <;> decide) (by cases isThm <;> decide) hNlLt
            dsimp only at hsp
            have hce3N : ce3 = installConstWithMasks env2a cid key ckind hintOpaque false hdr.numLvls
                nullHandle nullHandle 0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap := by
              simp only [ce3, hsn]
            rw [hce3N]
            exact ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        let d : IxeDeclRec := {
          idx := st.nativeLimit, kind := dKind, cid := cid, key := key,
          numLvls := hdr.numLvls.toNat, cOff := cOff, cLen := cLen,
          tyIdA := safeTyId, valIdA := nullHandle, okFast := okTe,
          hasBT := HExpr.hasBLP tyH, hasBV := false,
          tyH := tyH, tyA := tyA, tyRawA := tyRawA,
          valH := HExpr.mkBVar 0, valA := HExpr.mkBVar 0, valRawA := .bvar 0,
          meta0 := ce3.consts.meta0At cid,
          ctxBefore := st.nativeCtx, cBefore := st.nativeCache, cMid := c1, cAfter := c1,
          ucBefore := st.nativeUC, ucMid := uc1, ucAfter := uc1,
          numLvlsLt := hNlLt, cOffLt := hcOffLt, cLenLt := hcLenLt,
          keyNonEmpty := hkNE, keyNotRes := hResParts.2.2.1, keyNotProj := hResParts.2.2.2,
          keyNotNatOp := hResParts.1, keyNotDivMod := hResParts.2.1,
          freshBefore := hFresh, ctxBeforeBound := hinv.ctxBound,
          tyHWf := hTyHWf, tyBnd := hTyBnd, tyNoFV := hTyNoFV, tyLP := hTyLP,
          annotTy := hAnnotTy,
          valProps := fun h => (by cases isThm <;> exact nomatch h),
          nonDefnEq := fun _ => ⟨rfl, rfl⟩,
          fastTy := fun hok => (by
            obtain ⟨hseq, hne, hns, _, hnl, hlb, hfv, hlp, hneK, hnb⟩ := hOkTeProps hok
            exact ⟨hseq ▸ hne, hseq ▸ hns, hnl, hlb, hfv, hlp, hneK, fun h => ⟨h, hnb h⟩⟩),
          fastVal := fun _ h => (by cases isThm <;> exact nomatch h),
          slowIds := fun hno => ⟨by simp [safeTyId, hno], rfl, (hMetaPf.2 hno).1, (hMetaPf.2 hno).2⟩,
          pfTypeZero := fun hok hpf har => (by
            have hDen := (hOkTeProps hok).2.2.2.1
            have hDen' : ExprDenotes (ConIxArena.ofEnv env2a 64 64) safeTyId tyA.toExpr := by
              rw [(hOkTeProps hok).1]; exact hDen
            have hsp := computePropFlagsForConst_spec hce2a ckind 0 hDen'
            have hpm := hMetaPf.1 hok
            rcases hcf : computePropFlagsForConst env2a ckind safeTyId 0 with ⟨pf, tar⟩
            rw [hcf] at hsp hpm; dsimp only at hsp hpm
            rw [hpm.1] at hpf; rw [hpm.2] at har ⊢
            exact hsp.2.2.2 hpf har)
        }
        intro _
        refine ⟨evts ++ [.decl d], ?_⟩
        have hCkindEq : d.ckind = ckind := by unfold IxeDeclRec.ckind; dsimp only [d, dKind]; cases isThm <;> rfl
        have hadv := advanceIxePhaseAInv_decl hinv (hext2.trans hext2a) hce2a (d := d)
          rfl hLimLt rfl rfl rfl rfl hSlot2a (hintKind := hintOpaque) (aux0 := 0) (canUnfold := false)
          (by dsimp only [d, dKind, IxeDeclRec.ckind]; cases isThm <;> simp [ckindThm, ckindOpaque, ckindDefn])
          (myKey := myKey) (nsGroup := nsGroup)
          (fun hok => by dsimp only [d]; rw [(hOkTeProps hok).1]; exact (hOkTeProps hok).2.2.2.1)
          (fun _ h => by cases isThm <;> exact nomatch h)
          (fun hok => by rw [hCkindEq]; exact hMetaPf.1 hok)
          (by
            rw [hCkindEq, show UInt32.ofNat d.numLvls = hdr.numLvls from hNlEq]
            have hnd : (d.kind == .defn) = false := by dsimp only [d, dKind]; cases isThm <;> rfl
            simp only [hnd, Bool.false_eq_true, ↓reduceIte]; rfl)
        let ce3d := installConstWithMasks env2a d.cid d.key d.ckind hintOpaque false
          (UInt32.ofNat d.numLvls) d.tyIdA (if d.kind == .defn then d.valIdA else nullHandle)
          0 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
        have hCe3Eq : ce3 = ce3d := by
          have hnd : (d.kind == .defn) = false := by dsimp only [d, dKind]; cases isThm <;> rfl
          simp only [ce3, ce3d, hCkindEq, hnd, Bool.false_eq_true, ↓reduceIte, d, hNlEq]
        have htf : d.taskFlags = (if isThm = true then taskFlagIsThm else taskFlagIsOpaque) |||
            taskFlagSrcIxeV6 ||| (if okTe = true then 0 else taskFlagNeedsFallback) := by
          unfold IxeDeclRec.taskFlags; dsimp only [d, dKind]; cases isThm <;> rfl
        have hhci : d.hci = if isThm = true then .thmInfo ⟨key, List.range hdr.numLvls.toNat, tyA⟩ (HExpr.mkBVar 0)
            else .axiomInfo ⟨key, List.range hdr.numLvls.toNat, tyA⟩ := by
          unfold IxeDeclRec.hci; dsimp only [d, dKind]; cases isThm <;> rfl
        have hStEq :
            { st with
              env := { ce3 with
                tasks := ce3.tasks.pushTask cid (UInt32.ofNat st.nativeLimit) st.capsSnap
                  ((if isThm = true then taskFlagIsThm else taskFlagIsOpaque) ||| taskFlagSrcIxeV6 |||
                    (if okTe = true then 0 else taskFlagNeedsFallback))
                  (UInt32.ofNat cOff) (UInt32.ofNat cLen) }
              taskNs := st.taskNs.push nsGroup
              nativeCtx := (st.nativeCtx.insertSlot (UInt32.ofNat (st.nativeLimit + 1))
                (if isThm = true then .thmInfo ⟨key, List.range hdr.numLvls.toNat, tyA⟩ (HExpr.mkBVar 0)
                 else .axiomInfo ⟨key, List.range hdr.numLvls.toNat, tyA⟩)).refreshCaps (st.nativeLimit + 1)
              nativeLimit := st.nativeLimit + 1
              nativeTrie := st.nativeTrie.overlay
                (if isThm = true then .thmInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ (.bvar 0)
                 else .axiomInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩)
              nativeCache := c1
              nativeUC := uc1
              keyToCid := st.keyToCid.insert key cid } =
            { { st with
                env := { ce3d with
                  tasks := ce3d.tasks.pushTask d.cid
                    (UInt32.ofNat st.nativeLimit) st.capsSnap d.taskFlags
                    (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen) }
                taskNs := st.taskNs.push nsGroup
                nativeCtx := (st.nativeCtx.insertSlot (UInt32.ofNat (st.nativeLimit + 1)) d.hci).refreshCaps (st.nativeLimit + 1)
                nativeLimit := st.nativeLimit + 1
                nativeTrie := st.nativeTrie.overlay d.ci
                nativeCache := d.cAfter
                nativeUC := d.ucAfter
                keyToCid := st.keyToCid.insert d.key d.cid } with
              nativeTrie := st.nativeTrie.overlay
                (if isThm = true then .thmInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ (.bvar 0)
                 else .axiomInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩) } := by
          rw [hCe3Eq, ← htf, ← hhci]
        rw [hStEq]
        exact ixePhaseAInv_with_trie _ hadv

private theorem loadOneIxeDefn_preserves {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    (hdr : V6HdrInfo) (cid : ConstId) (addr : Address)
    (tyId valId myKey nsGroup : UInt32) (tyH valH : HExpr .anon) (cOff cLen : Nat)
    (env2 : ConIxEnv)
    (hext2 : EnvLvlsExprsExt st.env env2) (hce2 : EnvSoAInv env2)
    (hNlLt : hdr.numLvls.toNat < 64)
    (hLimLt : st.nativeLimit < 1073741823)
    (hSlotEmpty : cmetaKind (env2.consts.meta0At cid) = ckindEmpty)
    (hFresh : (st.nativeCtx.indexedFind? st.nativeLimit
      (match cidToRole? cid with | some r => .role r | none => .id addr)).isNone = true)
    (hNotRes : ixeReservedNonDefKey (match cidToRole? cid with | some r => .role r | none => .id addr) = false)
    (hTyHWf : tyH.Wf) (hValHWf : valH.Wf)
    (hTyDen : ExprDenotes (ConIxArena.ofEnv env2 64 64) tyId tyH.toExpr)
    (hValDen : ExprDenotes (ConIxArena.ofEnv env2 64 64) valId valH.toExpr) :
    let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
    let st' := loadOneIxeDefn hdr cid key (mkIxeLpListLoop hdr.numLvls.toNat 0 []) tyId valId
      (UInt32.ofNat st.nativeLimit) myKey nsGroup tyH valH cOff cLen env2 st
    st'.status = 0 → ∃ evts', IxePhaseAInv c0 lc0 uc0 ctx0 st' evts' := by
  let key : Key .anon := match cidToRole? cid with | some r => .role r | none => .id addr
  have hlpEq : mkIxeLpListLoop hdr.numLvls.toNat 0 [] = List.range hdr.numLvls.toNat := mkIxeLpList_eq_range _
  have hResParts : natOpNames.contains key = false ∧ natDivModNames.contains key = false ∧
      reservedBasisNames.contains key = false ∧ key.isProjFnShape = false := by
    unfold ixeReservedNonDefKey at hNotRes
    obtain ⟨h1, hproj⟩ := Bool.or_eq_false_iff.mp hNotRes
    obtain ⟨h2, hres⟩ := Bool.or_eq_false_iff.mp h1
    obtain ⟨h3, _⟩ := Bool.or_eq_false_iff.mp h2
    obtain ⟨h4, _⟩ := Bool.or_eq_false_iff.mp h3
    obtain ⟨hno, hdm⟩ := Bool.or_eq_false_iff.mp h4
    rw [keyListContainsFO_eq] at hno hdm hres
    rw [keyIsProjFnShapeFO_eq] at hproj
    exact ⟨hno, hdm, hres, hproj⟩
  unfold loadOneIxeDefn; dsimp only
  rw [hlpEq]
  cases hgF : (!HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH || !hAllLevelParamsDefined (List.range hdr.numLvls.toNat) tyH ||
     !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH || !hAllLevelParamsDefined (List.range hdr.numLvls.toNat) valH ||
     Nat.ble 0x100000000 cOff || Nat.ble 0x100000000 cLen || Nat.ble 0x100000000 (cOff + cLen)) with
  | true => simp only [↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hg8, _⟩ := Bool.or_eq_false_iff.mp hgF
  obtain ⟨hg7, hcLenB⟩ := Bool.or_eq_false_iff.mp hg8
  obtain ⟨hg6, hcOffB⟩ := Bool.or_eq_false_iff.mp hg7
  obtain ⟨hg5, hvlpB⟩ := Bool.or_eq_false_iff.mp hg6
  obtain ⟨hg4, hvfvB⟩ := Bool.or_eq_false_iff.mp hg5
  obtain ⟨hg3, hvlbB⟩ := Bool.or_eq_false_iff.mp hg4
  obtain ⟨hg2, htlpB⟩ := Bool.or_eq_false_iff.mp hg3
  obtain ⟨htlbB, htfvB⟩ := Bool.or_eq_false_iff.mp hg2
  have hTyBnd : tyH.toExpr.looseBVarsBounded 0 = true := by
    rw [← hTyHWf.looseBVarsBounded_eq 0]; cases hb : HExpr.looseBVarsBounded 0 tyH <;> simp_all
  have hTyNoFV : tyH.toExpr.hasFvar = false := by rw [← hTyHWf.hasFvar_eq]; exact htfvB
  have hTyLP : tyH.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true := by
    rw [← hAllLevelParamsDefined_eq _ hTyHWf]; cases hb : hAllLevelParamsDefined _ tyH <;> simp_all
  have hValBnd : valH.toExpr.looseBVarsBounded 0 = true := by
    rw [← hValHWf.looseBVarsBounded_eq 0]; cases hb : HExpr.looseBVarsBounded 0 valH <;> simp_all
  have hValNoFV : valH.toExpr.hasFvar = false := by rw [← hValHWf.hasFvar_eq]; exact hvfvB
  have hValLP : valH.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true := by
    rw [← hAllLevelParamsDefined_eq _ hValHWf]; cases hb : hAllLevelParamsDefined _ valH <;> simp_all
  have hcOffLt : cOff < 2 ^ 32 := Classical.byContradiction fun hge => by
    rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)] at hcOffB; exact Bool.noConfusion hcOffB
  have hcLenLt : cLen < 2 ^ 32 := Classical.byContradiction fun hge => by
    rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)] at hcLenB; exact Bool.noConfusion hcLenB
  rcases hCRT : hConstsResolveAtC st.nativeCtx st.nativeLimit tyH st.nativeCache.bumpIntern with ⟨tyResOk, c0a⟩
  dsimp only
  cases tyResOk with
  | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hAnnT : (if (!HExpr.hasBLP tyH) = true then Ix.Kernel.CacheRes.ok tyH c0a
        else annotateCached 1000000 st.nativeCtx false 0 tyH c0a) with
    | err => dsimp only [rejectIxeStEnv]; intro h; exact absurd h (by decide)
    | ok tyA c1 =>
      dsimp only
      cases hlpTA : hAllLevelParamsDefined (List.range hdr.numLvls.toNat) tyA with
      | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hCRV : hConstsResolveAtC st.nativeCtx st.nativeLimit valH c1 with ⟨valResOk, c1a⟩
        dsimp only
        cases valResOk with
        | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hAnnV : (if (!HExpr.hasBLP valH) = true then Ix.Kernel.CacheRes.ok valH c1a
              else annotateCached 1000000 st.nativeCtx false 0 valH c1a) with
          | err => dsimp only [rejectIxeStEnv]; intro h; exact absurd h (by decide)
          | ok valA c2 =>
            dsimp only
            cases hlpVA : hAllLevelParamsDefined (List.range hdr.numLvls.toNat) valA with
            | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rcases hUT : hUnliftIfChanged tyH.toExpr tyH tyA st.nativeUC with ⟨tyRawA, uc1⟩
              dsimp only
              rcases hUV : hUnliftIfChanged valH.toExpr valH valA uc1 with ⟨valRawA, uc2⟩
              dsimp only
              cases hAnc : declAnchorOkFO (.defnDecl ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ valRawA (.regular 1)) with
              | false => simp only [Bool.not_false, ↓reduceIte, rejectIxeStEnv]; intro h; exact absurd h (by decide)
              | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hAnnotTy : IxeAnnotStep st.nativeCtx st.nativeLimit (List.range hdr.numLvls.toNat) true
                  tyH st.nativeCache st.nativeUC tyA tyRawA c1 uc1 := by
                cases hbt : HExpr.hasBLP tyH with
                | false =>
                  rw [hbt] at hAnnT; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnT
                  obtain ⟨rfl, rfl⟩ := hAnnT; exact .noBLP hbt hCRT hUT
                | true =>
                  rw [hbt] at hAnnT; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAnnT
                  exact .full hCRT hAnnT hlpTA hUT
              have hAnnotVal : IxeAnnotStep st.nativeCtx st.nativeLimit (List.range hdr.numLvls.toNat) false
                  valH c1 uc1 valA valRawA c2 uc2 := by
                cases hbv : HExpr.hasBLP valH with
                | false =>
                  rw [hbv] at hAnnV; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnV
                  obtain ⟨rfl, rfl⟩ := hAnnV; exact .noBLP hbv hCRV hUV
                | true =>
                  rw [hbv] at hAnnV; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAnnV
                  exact .full hCRV hAnnV hlpVA hUV
              have hKtc2 : ∀ k c, st.keyToCid.find? k = some c → env2.keyOfCid c = k ∧ ¬ isConIxEmptyKey k := by
                intro k c hf; have h1 := hinv.ktcSound k c hf
                exact ⟨(hext2.keyOfCid_eq c).trans h1.1, h1.2.1⟩
              have hIntT :
                  let (okTeRaw, env2a, tyIdA) :=
                    if HExpr.hasBLP tyH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
                    else (true, env2, tyId)
                  EnvLvlsExprsExt env2 env2a ∧ EnvSoAInv env2a ∧
                  (okTeRaw = true →
                    ExprDenotes (ConIxArena.ofEnv env2a 64 64) tyIdA tyA.toExpr ∧
                    NoLetE tyA.toExpr ∧ tyA.toExpr.hasFvar = false ∧
                    tyA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
                    (HExpr.hasBLP tyH = true → ExprNoEmptyKeys tyA.toExpr) ∧
                    (HExpr.hasBLP tyH = false → tyA = tyH)) := by
                cases hbt : HExpr.hasBLP tyH with
                | false =>
                  rw [hbt] at hAnnT; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnT
                  obtain ⟨rfl, rfl⟩ := hAnnT
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨EnvLvlsExprsExt.refl env2, hce2, fun _ =>
                    ⟨hTyDen, (hNoBLP_props hTyHWf hbt hTyNoFV).1, hTyNoFV, hTyLP,
                     fun hc => False.elim hc, fun _ => trivial⟩⟩
                | true =>
                  simp only [↓reduceIte]; unfold internIxeHExprToEnv
                  have hsp := internIxeHExprToEnvGo_spec st.keyToCid hdr.numLvls.toNat 16384 tyA 32768 hce2 hKtc2
                  rcases hG : internIxeHExprToEnvGo st.keyToCid hdr.numLvls.toNat 16384 tyA env2 32768 with ⟨ok1, e1, id1, b1⟩
                  rw [hG] at hsp; dsimp only at hsp ⊢
                  exact ⟨hsp.1, hsp.2.1, fun hok =>
                    let ⟨_, hd1, hnl1, hfv1, hlp1, hne1⟩ := hsp.2.2 hok
                    ⟨hd1, hnl1, hfv1, hlp1, fun _ => hne1, fun hc => Bool.noConfusion hc⟩⟩
              rcases hIT : (if HExpr.hasBLP tyH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 tyA env2
                  else (true, env2, tyId)) with ⟨okTeRaw, env2a, tyIdA⟩
              rw [hIT] at hIntT; dsimp only at hIntT ⊢
              obtain ⟨hext2a, hce2a, hIntTOk⟩ := hIntT
              let okTe := okTeRaw && isValidHandle32 tyIdA &&
                (env2a.exprs.maskLoAt tyIdA == (0 : UInt32)) && (env2a.exprs.maskHiAt tyIdA == (0 : UInt32))
              have hKtc2a : ∀ k c, st.keyToCid.find? k = some c → env2a.keyOfCid c = k ∧ ¬ isConIxEmptyKey k := by
                intro k c hf; have h1 := hKtc2 k c hf
                exact ⟨(hext2a.keyOfCid_eq c).trans h1.1, h1.2⟩
              have hIntV :
                  let (okVeRaw, env2b, valIdA) :=
                    if okTe = true then
                      if HExpr.hasBLP valH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 valA env2a
                      else (true, env2a, valId)
                    else (false, env2a, nullHandle)
                  EnvLvlsExprsExt env2a env2b ∧ EnvSoAInv env2b ∧
                  (okVeRaw = true →
                    ExprDenotes (ConIxArena.ofEnv env2b 64 64) valIdA valA.toExpr ∧
                    NoLetE valA.toExpr ∧ valA.toExpr.hasFvar = false ∧
                    valA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
                    (HExpr.hasBLP valH = true → ExprNoEmptyKeys valA.toExpr) ∧
                    (HExpr.hasBLP valH = false → valA = valH)) := by
                cases okTe with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨EnvLvlsExprsExt.refl env2a, hce2a, fun h => False.elim h⟩
                | true =>
                  simp only [↓reduceIte]
                  cases hbv : HExpr.hasBLP valH with
                  | false =>
                    rw [hbv] at hAnnV; simp only [Bool.not_false, ↓reduceIte, Ix.Kernel.CacheRes.ok.injEq] at hAnnV
                    obtain ⟨rfl, rfl⟩ := hAnnV
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hValDen2a := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv env2 64 64)
                      (a₂ := ConIxArena.ofEnv env2a 64 64)
                      (by rw [env_ofEnv, env_ofEnv]; exact hext2a.ext)
                      (by rw [env_ofEnv, env_ofEnv]; exact hext2a.keys) rfl rfl hValDen
                    exact ⟨EnvLvlsExprsExt.refl env2a, hce2a, fun _ =>
                      ⟨hValDen2a, (hNoBLP_props hValHWf hbv hValNoFV).1, hValNoFV, hValLP,
                       fun hc => False.elim hc, fun _ => trivial⟩⟩
                  | true =>
                    simp only [↓reduceIte]; unfold internIxeHExprToEnv
                    have hsp := internIxeHExprToEnvGo_spec st.keyToCid hdr.numLvls.toNat 16384 valA 32768 hce2a hKtc2a
                    rcases hG : internIxeHExprToEnvGo st.keyToCid hdr.numLvls.toNat 16384 valA env2a 32768 with ⟨ok1, e1, id1, b1⟩
                    rw [hG] at hsp; dsimp only at hsp ⊢
                    exact ⟨hsp.1, hsp.2.1, fun hok =>
                      let ⟨_, hd1, hnl1, hfv1, hlp1, hne1⟩ := hsp.2.2 hok
                      ⟨hd1, hnl1, hfv1, hlp1, fun _ => hne1, fun hc => Bool.noConfusion hc⟩⟩
              rcases hIV : (if okTe = true then
                  if HExpr.hasBLP valH = true then internIxeHExprToEnv st.keyToCid hdr.numLvls.toNat 16384 valA env2a
                  else (true, env2a, valId)
                  else (false, env2a, nullHandle)) with ⟨okVeRaw, env2b, valIdA⟩
              rw [hIV] at hIntV; dsimp only at hIntV ⊢
              obtain ⟨hext2b, hce2b, hIntVOk⟩ := hIntV
              let okVe := okVeRaw && isValidHandle32 valIdA &&
                (env2b.exprs.maskLoAt valIdA == (0 : UInt32)) && (env2b.exprs.maskHiAt valIdA == (0 : UInt32))
              let okBoth := okTe && okVe
              let safeTyId := if okBoth = true then tyIdA else nullHandle
              let safeValId := if okBoth = true then valIdA else nullHandle
              let ce3 := installConstWithMasks env2b cid key ckindDefn hintRegular okBoth
                hdr.numLvls safeTyId safeValId 1 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
              have hNlEq : UInt32.ofNat hdr.numLvls.toNat = hdr.numLvls := UInt32.ofNat_toNat
              have hOkBothProps : okBoth = true →
                  safeTyId = tyIdA ∧ safeValId = valIdA ∧
                  tyIdA ≠ nullHandle ∧ isScratchHandle tyIdA = false ∧
                  valIdA ≠ nullHandle ∧ isScratchHandle valIdA = false ∧
                  ExprDenotes (ConIxArena.ofEnv env2b 64 64) tyIdA tyA.toExpr ∧
                  ExprDenotes (ConIxArena.ofEnv env2b 64 64) valIdA valA.toExpr ∧
                  NoLetE tyA.toExpr ∧ tyA.toExpr.looseBVarsBounded 0 = true ∧ tyA.toExpr.hasFvar = false ∧
                  tyA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
                  (HExpr.hasBLP tyH = true → ExprNoEmptyKeys tyA.toExpr) ∧
                  (HExpr.hasBLP tyH = false → tyA = tyH) ∧
                  NoLetE valA.toExpr ∧ valA.toExpr.looseBVarsBounded 0 = true ∧ valA.toExpr.hasFvar = false ∧
                  valA.toExpr.allLevelParamsDefined (List.range hdr.numLvls.toNat) = true ∧
                  (HExpr.hasBLP valH = true → ExprNoEmptyKeys valA.toExpr) ∧
                  (HExpr.hasBLP valH = false → valA = valH) := by
                intro hok
                obtain ⟨hokT, hokV⟩ := Bool.and_eq_true_iff.mp hok
                have ⟨ht123, hthiB⟩ := Bool.and_eq_true_iff.mp hokT
                have ⟨ht12, htloB⟩ := Bool.and_eq_true_iff.mp ht123
                have ⟨hokTRaw, htValH⟩ := Bool.and_eq_true_iff.mp ht12
                have ⟨hv123, hvhiB⟩ := Bool.and_eq_true_iff.mp hokV
                have ⟨hv12, hvloB⟩ := Bool.and_eq_true_iff.mp hv123
                have ⟨hokVRaw, hvValH⟩ := Bool.and_eq_true_iff.mp hv12
                have ⟨hDenTA, hnlT, hfvT, hlpT, hneT, hnbT⟩ := hIntTOk hokTRaw
                have ⟨hDenVB, hnlV, hfvV, hlpV, hneV, hnbV⟩ := hIntVOk hokVRaw
                have hDenTB := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv env2a 64 64)
                  (a₂ := ConIxArena.ofEnv env2b 64 64)
                  (by rw [env_ofEnv, env_ofEnv]; exact hext2b.ext)
                  (by rw [env_ofEnv, env_ofEnv]; exact hext2b.keys) rfl rfl hDenTA
                have ⟨hnsT, _, _⟩ := (ofEnv_realExpr_iff 64 64 tyIdA).mp hDenTB.real
                have ⟨hnsV, _, _⟩ := (ofEnv_realExpr_iff 64 64 valIdA).mp hDenVB.real
                have hlbT := maskClosed_of_maskZero hce2a hDenTA ((beqU32_eq_true _ _).mp htloB) ((beqU32_eq_true _ _).mp hthiB)
                have hlbV := maskClosed_of_maskZero hce2b hDenVB ((beqU32_eq_true _ _).mp hvloB) ((beqU32_eq_true _ _).mp hvhiB)
                exact ⟨by simp [safeTyId, hok], by simp [safeValId, hok],
                  isValidHandle32_ne_null_s htValH, hnsT, isValidHandle32_ne_null_s hvValH, hnsV,
                  hDenTB, hDenVB, hnlT, hlbT, hfvT, hlpT, hneT, hnbT, hnlV, hlbV, hfvV, hlpV, hneV, hnbV⟩
              have hextAll := (hext2.trans hext2a).trans hext2b
              have hinv2b := envPhaseAInv_lift_lvlsExprs hinv hextAll hce2b
              have hSlot2b : cmetaKind (env2b.consts.meta0At cid) = ckindEmpty := by
                rw [hext2b.consts, hext2a.consts]; exact hSlotEmpty
              have ⟨hkNE, hSlotOk, hRoleOk, _, _⟩ :=
                ixe_slot_key_props hinv2b (cid := cid) (addr := addr) hSlot2b hFresh
              have hMetaPf :
                  (okBoth = true →
                    let (pf, tar) := computePropFlagsForConst env2b ckindDefn safeTyId 0
                    cmetaPropFlags (ce3.consts.meta0At cid) = pf ∧ cmetaTypeArity (ce3.consts.meta0At cid) = tar) ∧
                  (okBoth = false →
                    cmetaPropFlags (ce3.consts.meta0At cid) = 0 ∧ cmetaTypeArity (ce3.consts.meta0At cid) = 0xFFFF) := by
                constructor
                · intro hok
                  have hDen := (hOkBothProps hok).2.2.2.2.2.2.1
                  have hsp := installConstWithMasks_spec env2b cid key ckindDefn hintRegular okBoth hdr.numLvls
                    safeTyId safeValId 1 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
                    hce2b hinv2b.keysClean hinv2b.emptyMeta0 hkNE hSlotOk hRoleOk hSlot2b
                    (by decide) (by decide) hNlLt (by rw [(hOkBothProps hok).1]; exact hDen)
                  dsimp only at hsp
                  exact ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                · intro hno
                  have hsn : safeTyId = nullHandle := by simp [safeTyId, hno]
                  have hsp := installConstWithMasks_nullType_spec env2b cid key ckindDefn hintRegular okBoth hdr.numLvls
                    safeValId 1 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap 0
                    hce2b hinv2b.keysClean hinv2b.emptyMeta0 hkNE hSlotOk hRoleOk hSlot2b
                    (by decide) (by decide) (by decide) hNlLt
                  dsimp only at hsp
                  have hce3N : ce3 = installConstWithMasks env2b cid key ckindDefn hintRegular okBoth hdr.numLvls
                      nullHandle safeValId 1 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap := by
                    simp only [ce3, hsn]
                  rw [hce3N]
                  exact ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
              let d : IxeDeclRec := {
                idx := st.nativeLimit, kind := .defn, cid := cid, key := key,
                numLvls := hdr.numLvls.toNat, cOff := cOff, cLen := cLen,
                tyIdA := safeTyId, valIdA := safeValId, okFast := okBoth,
                hasBT := HExpr.hasBLP tyH, hasBV := HExpr.hasBLP valH,
                tyH := tyH, tyA := tyA, tyRawA := tyRawA,
                valH := valH, valA := valA, valRawA := valRawA,
                meta0 := ce3.consts.meta0At cid,
                ctxBefore := st.nativeCtx, cBefore := st.nativeCache, cMid := c1, cAfter := c2,
                ucBefore := st.nativeUC, ucMid := uc1, ucAfter := uc2,
                numLvlsLt := hNlLt, cOffLt := hcOffLt, cLenLt := hcLenLt,
                keyNonEmpty := hkNE, keyNotRes := hResParts.2.2.1, keyNotProj := hResParts.2.2.2,
                keyNotNatOp := hResParts.1, keyNotDivMod := hResParts.2.1,
                freshBefore := hFresh, ctxBeforeBound := hinv.ctxBound,
                tyHWf := hTyHWf, tyBnd := hTyBnd, tyNoFV := hTyNoFV, tyLP := hTyLP,
                annotTy := hAnnotTy,
                valProps := fun _ => ⟨hValHWf, hValBnd, hValNoFV, hValLP, hAnnotVal⟩,
                nonDefnEq := fun h => absurd rfl h,
                fastTy := fun hok => by
                  obtain ⟨hseq, _, hne, hns, _, _, _, _, hnl, hlb, hfv, hlp, hneK, hnb, _⟩ := hOkBothProps hok
                  exact ⟨hseq ▸ hne, hseq ▸ hns, hnl, hlb, hfv, hlp, hneK, fun h => ⟨h, hnb h⟩⟩,
                fastVal := fun hok _ => by
                  obtain ⟨_, hveq, _, _, hne, hns, _, _, _, _, _, _, _, _, hnl, hlb, hfv, hlp, hneK, hnb⟩ := hOkBothProps hok
                  exact ⟨hveq ▸ hne, hveq ▸ hns, hnl, hlb, hfv, hlp, hneK, fun h => ⟨h, hnb h⟩⟩,
                slowIds := fun hno => ⟨by simp [safeTyId, hno], by simp [safeValId, hno],
                  (hMetaPf.2 hno).1, (hMetaPf.2 hno).2⟩,
                pfTypeZero := fun hok hpf har => by
                  have hDen' : ExprDenotes (ConIxArena.ofEnv env2b 64 64) safeTyId tyA.toExpr := by
                    rw [(hOkBothProps hok).1]; exact (hOkBothProps hok).2.2.2.2.2.2.1
                  have hsp := computePropFlagsForConst_spec hce2b ckindDefn 0 hDen'
                  have hpm := hMetaPf.1 hok
                  rcases hcf : computePropFlagsForConst env2b ckindDefn safeTyId 0 with ⟨pf, tar⟩
                  rw [hcf] at hsp hpm; dsimp only at hsp hpm
                  rw [hpm.1] at hpf; rw [hpm.2] at har ⊢
                  exact hsp.2.2.2 hpf har
              }
              intro _
              refine ⟨evts ++ [.decl d], ?_⟩
              have hadv := advanceIxePhaseAInv_decl hinv hextAll hce2b (d := d)
                rfl hLimLt rfl rfl rfl rfl hSlot2b (hintKind := hintRegular) (aux0 := 1) (canUnfold := okBoth)
                (by dsimp only [d, IxeDeclRec.ckind]; cases okBoth <;> simp [ckindDefn])
                (myKey := myKey) (nsGroup := nsGroup)
                (fun hok => by dsimp only [d]; rw [(hOkBothProps hok).1]; exact (hOkBothProps hok).2.2.2.2.2.2.1)
                (fun hok _ => by dsimp only [d]; rw [(hOkBothProps hok).2.1]; exact (hOkBothProps hok).2.2.2.2.2.2.2.1)
                (fun hok => hMetaPf.1 hok)
                (by dsimp only [d]; rw [hNlEq]; rfl)
              let ce3d := installConstWithMasks env2b d.cid d.key d.ckind hintRegular okBoth
                (UInt32.ofNat d.numLvls) d.tyIdA (if d.kind == .defn then d.valIdA else nullHandle)
                1 0 (UInt32.ofNat st.nativeLimit) myKey st.capsSnap
              have hCe3Eq : ce3 = ce3d := by
                simp only [ce3, ce3d, d, IxeDeclRec.ckind, hNlEq]; rfl
              have hStEq :
                  { st with
                    env := { ce3 with
                      tasks := ce3.tasks.pushTask cid (UInt32.ofNat st.nativeLimit) st.capsSnap
                        (taskFlagIsDefn ||| taskFlagSrcIxeV6 ||| (if okBoth = true then 0 else taskFlagNeedsFallback))
                        (UInt32.ofNat cOff) (UInt32.ofNat cLen) }
                    taskNs := st.taskNs.push nsGroup
                    nativeCtx := (st.nativeCtx.insertSlot (UInt32.ofNat (st.nativeLimit + 1))
                      (.defnInfo ⟨key, List.range hdr.numLvls.toNat, tyA⟩ valA (.regular 1))).refreshCaps (st.nativeLimit + 1)
                    nativeLimit := st.nativeLimit + 1
                    nativeTrie := st.nativeTrie.overlay (.defnInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ valRawA (.regular 1))
                    nativeCache := c2
                    nativeUC := uc2
                    keyToCid := st.keyToCid.insert key cid } =
                  { { st with
                      env := { ce3d with
                        tasks := ce3d.tasks.pushTask d.cid
                          (UInt32.ofNat st.nativeLimit) st.capsSnap d.taskFlags
                          (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen) }
                      taskNs := st.taskNs.push nsGroup
                      nativeCtx := (st.nativeCtx.insertSlot (UInt32.ofNat (st.nativeLimit + 1)) d.hci).refreshCaps (st.nativeLimit + 1)
                      nativeLimit := st.nativeLimit + 1
                      nativeTrie := st.nativeTrie.overlay d.ci
                      nativeCache := d.cAfter
                      nativeUC := d.ucAfter
                      keyToCid := st.keyToCid.insert d.key d.cid } with
                    nativeTrie := st.nativeTrie.overlay (.defnInfo ⟨key, List.range hdr.numLvls.toNat, tyRawA⟩ valRawA (.regular 1)) } := by
                rw [hCe3Eq]; rfl
              rw [hStEq]; exact ixePhaseAInv_with_trie _ hadv

private theorem loadOneIxeAxio_preserves {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    (hdr : V6HdrInfo) (cid : ConstId) (key : Key .anon) (lpList : List Nat)
    (tyId declLim myKey : UInt32) (tyE : Expr .anon) (env1 env2 : ConIxEnv)
    (hext1 : EnvLvlsExprsExt st.env env1) (hce1 : EnvSoAInv env1) :
    let st' := loadOneIxeAxio hdr false cid key lpList tyId declLim myKey tyE env1 env2 st
    st'.status = 0 → ∃ evts', IxePhaseAInv c0 lc0 uc0 ctx0 st' evts' := by
  unfold loadOneIxeAxio; dsimp only
  cases keyEqArr key quotSoundName with
  | true =>
    simp only [↓reduceIte, hinv.capsZero, show capsHasQuot (0 : UInt32) = false by decide,
      Bool.and_false, Bool.false_eq_true, rejectIxeStEnv]
    intro h; exact absurd h (by decide)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hccv : checkConstantValCached 1000000 false st.nativeCtx st.nativeLimit
        ⟨key, lpList, tyE⟩ st.nativeCache st.nativeLC st.nativeUC with
    | error _ => dsimp only [rejectIxeStEnv]; intro h; exact absurd h (by decide)
    | ok res =>
      rcases res with ⟨cvA, tyH', c1, lc1, uc1⟩
      dsimp only
      rw [hStdAxiomOk_false_of_noIndCtorRec hinv.ctxNoInd st.nativeLimit cvA]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · intro h; simp [rejectIxeStEnv] at h
      split
      · intro _
        have hinv1 := envPhaseAInv_lift_lvlsExprs hinv hext1 hce1
        let ev : IxePhaseAEvent := .sorrySkip st.nativeCtx st.nativeLimit ⟨key, lpList, tyE⟩
          st.nativeCache c1 st.nativeLC lc1 st.nativeUC uc1 ⟨cvA, tyH', c1, lc1, uc1⟩ hccv rfl rfl rfl
        refine ⟨evts ++ [ev], ?_⟩
        have hstepsEq : declStepsOf (evts ++ [ev]) = declStepsOf evts := by
          rw [declStepsOf_append]; simp [declStepsOf, ev]
        exact {
          envInv := hinv1.envInv, keysClean := hinv1.keysClean, emptyMeta0 := hinv1.emptyMeta0,
          keyInj := hinv1.keyInj, constsGe64 := hinv1.constsGe64, emptySlotKey := hinv1.emptySlotKey,
          noRecs := hinv1.noRecs, noProjTbls := hinv1.noProjTbls, taskColsSize := hinv1.taskColsSize,
          capsZero := hinv1.capsZero, ctxShape := hinv1.ctxShape,
          ctxNoNat := hinv1.ctxNoNat, ctxNoStr := hinv1.ctxNoStr,
          ctxNoPUnit := hinv1.ctxNoPUnit, ctxNoNatOps := hinv1.ctxNoNatOps,
          ctxNoInd := hinv1.ctxNoInd, ctxBound := hinv1.ctxBound, ctxLenLe := hinv1.ctxLenLe,
          limitLt := hinv1.limitLt, ktcWF := hinv1.ktcWF, ktcSound := hinv1.ktcSound,
          chain := .snocSorry hinv1.chain hccv rfl rfl rfl,
          stepsLen := by rw [hstepsEq]; exact hinv1.stepsLen,
          tasksLen := hinv1.tasksLen,
          stepsSpec := by simp only [hstepsEq]; exact hinv1.stepsSpec,
          instFromSteps := by simp only [hstepsEq]; exact hinv1.instFromSteps,
          pfDepSteps := by simp only [hstepsEq]; exact hinv1.pfDepSteps
        }
      · intro h; dsimp only at h; exact absurd h (by decide)

private theorem loadOneIxeQuot_preserves {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    (hdr : V6HdrInfo) (cid : ConstId) (key : Key .anon) (lpList : List Nat)
    (tyId declLim myKey : UInt32) (tyE : Expr .anon) (env2 : ConIxEnv) :
    (loadOneIxeQuot hdr cid key lpList tyId declLim myKey tyE env2 st).status ≠ 0 := by
  unfold loadOneIxeQuot
  cases ixeQuotKindOfU32 hdr.quotKind with
  | none => simp [rejectIxeStEnv]
  | some qk =>
    dsimp only
    split
    · simp [rejectIxeStEnv]
    · cases qk with
      | type =>
        rw [hOptIsEqA_false_of_noIndCtorRec hinv.ctxNoInd st.nativeLimit]
        simp
      | ctor | lift | ind | sound =>
        rw [hinv.capsZero, show capsHasQuot (0 : UInt32) = false by decide]
        simp [rejectIxeStEnv]

private theorem lt_size_of_getD_ne_s {α : Type _} (a : Array α) (d : α) {i : Nat}
    (hne : a.getD i d ≠ d) : i < a.size := by
  by_cases h : i < a.size
  · exact h
  · exfalso; apply hne; simp [Array.getD, h]

private theorem loadOneIxeConstPhaseA_preserves (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid : Array ConstId) (rank : Nat) (nsGroup : UInt32)
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {st st' : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    (hEq : loadOneIxeConstPhaseA bs ix rankToCid false rank nsGroup st = st')
    (hok : st'.status = 0) :
    ∃ evts', IxePhaseAInv c0 lc0 uc0 ctx0 st' evts' := by
  unfold loadOneIxeConstPhaseA at hEq
  rcases hSp : ixeConstSpanAt bs ix rank with ⟨okSp, cOff, cLen, _⟩
  rw [hSp] at hEq; dsimp -zeta only at hEq
  cases okSp with
  | false =>
    simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeSt] at hEq
    subst hEq; dsimp only at hok; exact absurd hok (by decide)
  | true =>
    simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
    extract_lets -lift endPos hdr rNR rNN rNS rNU rND _src env1 dag0 dag cid key
      tyNode valNode preBad marks depMax declLim myKey lpList tyId ar2 valId at hEq
    cases hbad : (!hdr.ok || hdr.isProj || (hdr.vkind == (3 : UInt32)) ||
        (hdr.vkind == (6 : UInt32)) || Nat.blt 5 hdr.vkind.toNat) with
    | true =>
      rw [hbad] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeSt] at hEq
      subst hEq; dsimp only at hok; exact absurd hok (by decide)
    | false =>
      rw [hbad] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
      have hNlLt : hdr.numLvls.toNat < 64 := by
        obtain ⟨h1, _⟩ := Bool.or_eq_false_iff.mp hbad
        obtain ⟨h2, hv6⟩ := Bool.or_eq_false_iff.mp h1
        obtain ⟨h3, hv3⟩ := Bool.or_eq_false_iff.mp h2
        obtain ⟨hok0, hpr⟩ := Bool.or_eq_false_iff.mp h3
        have hokH : hdr.ok = true := by
          cases hb : hdr.ok with | true => rfl | false => rw [hb] at hok0; exact Bool.noConfusion hok0
        have hnv3 : hdr.vkind ≠ 3 := fun h => by rw [h] at hv3; exact absurd hv3 (by decide)
        have hnv6 : hdr.vkind ≠ 6 := fun h => by rw [h] at hv6; exact absurd hv6 (by decide)
        exact parseVariantHdrV6_numLvls_lt bs endPos cOff hokH hpr hnv3 hnv6
      cases hsf : (hdr.safety != (1 : UInt32)) with
      | true =>
        rw [hsf] at hEq; simp -zeta only [eq_self, ↓reduceIte, declineIxeSt] at hEq
        subst hEq; dsimp only at hok; exact absurd hok (by decide)
      | false =>
        rw [hsf] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
        cases htags : (!rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok || Nat.beq rND.val 0) with
        | true =>
          rw [htags] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeSt] at hEq
          subst hEq; dsimp only at hok; exact absurd hok (by decide)
        | false =>
          rw [htags] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
          rcases hRefs : resolveRefAddrsToCidsLoop bs ix rankToCid endPos rNR.val rND.pos (emptyU32 rNR.val) with ⟨okRefs, p1, refCids⟩
          rw [hRefs] at hEq; dsimp -zeta only at hEq
          cases okRefs with
          | false =>
            simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeSt] at hEq
            subst hEq; dsimp only at hok; exact absurd hok (by decide)
          | true =>
            simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
            rcases hNats : resolveBlobAddrsLoop bs ix endPos rNN.val p1 (emptyU32 rNN.val) with ⟨okNats, p2, natRanks⟩
            rw [hNats] at hEq; dsimp -zeta only at hEq
            cases okNats with
            | false =>
              simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeSt] at hEq
              subst hEq; dsimp only at hok; exact absurd hok (by decide)
            | true =>
              simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
              rcases hStrs : resolveBlobAddrsLoop bs ix endPos rNS.val p2 (emptyU32 rNS.val) with ⟨okStrs, p3, strRanks⟩
              rw [hStrs] at hEq; dsimp -zeta only at hEq
              cases okStrs with
              | false =>
                simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeSt] at hEq
                subst hEq; dsimp only at hok; exact absurd hok (by decide)
              | true =>
                simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                have hRU := readUnivsEnvLoop_spec bs endPos hdr.numLvls.toNat rNU.val p3 (emptyU32 rNU.val)
                  hinv.envInv (fun _ hk => by simp [emptyU32] at hk)
                rcases hU : readUnivsEnvLoop bs endPos hdr.numLvls.toNat rNU.val p3 st.env.levels (emptyU32 rNU.val) with ⟨okUs, p4, lvls1, univIds⟩
                rw [hU] at hRU hEq; dsimp -zeta only at hRU hEq
                cases okUs with
                | false =>
                  simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeSt] at hEq
                  subst hEq; dsimp only at hok; exact absurd hok (by decide)
                | true =>
                  simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                  obtain ⟨hext1, hce1, huniv0⟩ := hRU
                  have huniv := huniv0 rfl
                  have hEnv1Eq : env1 = { st.env with levels := lvls1 } := by
                    simp only [env1, _src, hRefs, hNats, hStrs, hU]
                  cases hdg : dag0.ok with
                  | false =>
                    rw [hdg] at hEq; simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                    subst hEq; dsimp only at hok; exact absurd hok (by decide)
                  | true =>
                    rw [hdg] at hEq; simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                    rcases hRts : parseRootsLoop bs endPos rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots) with ⟨okRts, p5, rootIds⟩
                    rw [hRts] at hEq; dsimp -zeta only at hEq
                    cases hrtBad : (!okRts || !Nat.beq p5 endPos) with
                    | true =>
                      rw [hrtBad] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                      subst hEq; dsimp only at hok; exact absurd hok (by decide)
                    | false =>
                      rw [hrtBad] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                      rcases hAd : bsReadAddr64 bs bs.size (ix.constsIdx.off + rank * 64) with ⟨okAddr, addr⟩
                      rw [hAd] at hEq; dsimp -zeta only at hEq
                      have hKeyEq : key = (match cidToRole? cid with | some r => .role r | none => .id addr) := by
                        simp only [key, hAd]; rfl
                      cases hcidBad : (cid == notFound32 || !okAddr || cmetaKind (env1.consts.meta0At cid) != ckindEmpty) with
                      | true =>
                        rw [hcidBad] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                        subst hEq; dsimp only at hok; exact absurd hok (by decide)
                      | false =>
                        rw [hcidBad] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                        have hSlotEmpty1 : cmetaKind (({ st.env with levels := lvls1 }).consts.meta0At cid) = ckindEmpty := by
                          rw [← hEnv1Eq]
                          have h3 := (Bool.or_eq_false_iff.mp hcidBad).2
                          cases hb : (cmetaKind (env1.consts.meta0At cid) == ckindEmpty) with
                          | true => exact (beqU32_eq_true _ _).mp hb
                          | false =>
                            have : (cmetaKind (env1.consts.meta0At cid) != ckindEmpty) = true := by simp [bne, hb]
                            rw [this] at h3; exact Bool.noConfusion h3
                        cases hlimBad : (!Nat.blt st.nativeLimit 1073741823 ||
                            (st.nativeCtx.indexedFind? st.nativeLimit key).isSome) with
                        | true =>
                          rw [hlimBad] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                          subst hEq; dsimp only at hok; exact absurd hok (by decide)
                        | false =>
                          rw [hlimBad] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                          obtain ⟨hlimB, hsomeF⟩ := Bool.or_eq_false_iff.mp hlimBad
                          have hLimLt : st.nativeLimit < 1073741823 := by
                            cases hb : Nat.blt st.nativeLimit 1073741823 with
                            | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
                            | false => rw [hb] at hlimB; exact Bool.noConfusion hlimB
                          have hFresh : (st.nativeCtx.indexedFind? st.nativeLimit key).isNone = true := by
                            cases h : st.nativeCtx.indexedFind? st.nativeLimit key with
                            | none => rfl | some _ => rw [h] at hsomeF; exact Bool.noConfusion hsomeF
                          cases hPre : preBad with
                          | true =>
                            rw [hPre] at hEq; simp -zeta only [eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                            subst hEq; dsimp only at hok; exact absurd hok (by decide)
                          | false =>
                            rw [hPre] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                            cases hDepth : checkDagExprDepthOk dag marks 2048 with
                            | false =>
                              rw [hDepth] at hEq; simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                              subst hEq; dsimp only at hok; exact absurd hok (by decide)
                            | true =>
                              rw [hDepth] at hEq; simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                              have hMat := materializeDagToEnvLoop_spec bs ix dag refCids natRanks strRanks univIds marks
                                dag.nodeOp.size 0 (emptyU32 dag.nodeOp.size) hce1
                                (fun i hi => let ⟨L, hL, _⟩ := huniv i hi; ⟨L, hL⟩)
                                (fun _ hk _ => by simp [emptyU32] at hk)
                              rcases hM : materializeDagToEnvLoop bs ix dag refCids natRanks strRanks univIds marks
                                  dag.nodeOp.size 0 { st.env with levels := lvls1 } (emptyU32 dag.nodeOp.size) with ⟨okM, env2, nodeIds⟩
                              rw [hEnv1Eq] at hEq
                              rw [hM] at hMat hEq; dsimp -zeta only at hMat hEq
                              have hTyIdEq : tyId = nodeIds.getD tyNode.toNat nullHandle := by
                                simp only [tyId, hRefs, hNats, hStrs, hU, hEnv1Eq, hM]
                              have hAr2Eq : ar2 = ConIxArena.ofEnv env2 64 64 := by
                                simp only [ar2, hRefs, hNats, hStrs, hU, hEnv1Eq, hM]
                              have hValIdEq : valId = nodeIds.getD valNode.toNat nullHandle := by
                                simp only [valId, hRefs, hNats, hStrs, hU, hEnv1Eq, hM]
                              cases okM with
                              | false =>
                                simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                                subst hEq; dsimp only at hok; exact absurd hok (by decide)
                              | true =>
                                simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                                obtain ⟨hext2, hce2, hNodesOk⟩ := hMat
                                have hext12 : EnvLvlsExprsExt st.env env2 := hext1.trans hext2
                                have hSlot2 : cmetaKind (env2.consts.meta0At cid) = ckindEmpty := by
                                  rw [hext2.consts]; exact hSlotEmpty1
                                cases hTyV : isValidHandle32 tyId with
                                | false =>
                                  rw [hTyV] at hEq; simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                                  subst hEq; dsimp only at hok; exact absurd hok (by decide)
                                | true =>
                                  rw [hTyV] at hEq; simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                                  have hTyNe : nodeIds.getD tyNode.toNat nullHandle ≠ nullHandle :=
                                    hTyIdEq ▸ isValidHandle32_ne_null_s hTyV
                                  obtain ⟨Ty0, hTy0⟩ := hNodesOk rfl _ (lt_size_of_getD_ne_s nodeIds nullHandle hTyNe) hTyNe
                                  rw [← hTyIdEq] at hTy0
                                  have hhi2 := ConIxArena.ofEnv_arenaInv hce2 (ec := 64) (lc := 64) (by decide) (by decide)
                                  cases hToT : ar2.toHExpr? 256 4096 tyId with
                                  | none =>
                                    rw [hToT] at hEq; dsimp -zeta only [rejectIxeStEnv] at hEq
                                    subst hEq; dsimp only at hok; exact absurd hok (by decide)
                                  | some tyH =>
                                    rw [hToT] at hEq; dsimp -zeta only at hEq
                                    rw [hAr2Eq] at hToT
                                    obtain ⟨hTyHWf, hTyDen⟩ := toHExpr?_spec hhi2 256 hTy0.real hToT
                                    have hTyNoScr : isScratchHandle tyId = false := ((ofEnv_realExpr_iff 64 64 tyId).mp hTyDen.real).1
                                    cases hv2 : (hdr.vkind == (2 : UInt32)) with
                                    | true =>
                                      rw [hv2] at hEq; simp -zeta only [eq_self, ↓reduceIte] at hEq
                                      have hNotRes : ixeReservedNonDefKey (match cidToRole? cid with | some r => .role r | none => .id addr) = false := by
                                        rw [← hKeyEq]; dsimp only [preBad] at hPre
                                        rw [hv2] at hPre; simp only [eq_self, ↓reduceIte] at hPre
                                        exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hPre).1).1
                                      rw [hKeyEq] at hFresh hEq
                                      subst hEq
                                      exact loadOneIxeLazy_preserves hinv true hdr cid addr tyId myKey nsGroup tyH cOff cLen
                                        env2 hext12 hce2 hNlLt hLimLt hSlot2 hFresh hNotRes hTyHWf hTyDen hTyNoScr hok
                                    | false =>
                                      rw [hv2] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                                      cases hv1 : (hdr.vkind == (1 : UInt32)) with
                                      | true =>
                                        rw [hv1] at hEq; simp -zeta only [eq_self, ↓reduceIte] at hEq
                                        have hNotRes : ixeReservedNonDefKey (match cidToRole? cid with | some r => .role r | none => .id addr) = false := by
                                          rw [← hKeyEq]; dsimp only [preBad] at hPre
                                          rw [hv2, hv1] at hPre; simp only [Bool.false_eq_true, Bool.true_or, eq_self, ↓reduceIte] at hPre
                                          exact hPre
                                        rw [hKeyEq] at hFresh hEq
                                        subst hEq
                                        exact loadOneIxeLazy_preserves hinv false hdr cid addr tyId myKey nsGroup tyH cOff cLen
                                          env2 hext12 hce2 hNlLt hLimLt hSlot2 hFresh hNotRes hTyHWf hTyDen hTyNoScr hok
                                      | false =>
                                        rw [hv1] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                                        cases hv0 : (hdr.vkind == (0 : UInt32)) with
                                        | true =>
                                          rw [hv0] at hEq; simp -zeta only [eq_self, ↓reduceIte] at hEq
                                          have hNotRes : ixeReservedNonDefKey (match cidToRole? cid with | some r => .role r | none => .id addr) = false := by
                                            rw [← hKeyEq]; dsimp only [preBad] at hPre
                                            rw [hv2, hv1, hv0] at hPre
                                            simp only [Bool.false_eq_true, Bool.or_true, eq_self, ↓reduceIte] at hPre; exact hPre
                                          rw [hKeyEq] at hFresh hEq
                                          cases hValV : isValidHandle32 valId with
                                          | false =>
                                            rw [hValV] at hEq; simp -zeta only [Bool.not_false, eq_self, ↓reduceIte, rejectIxeStEnv] at hEq
                                            subst hEq; dsimp only at hok; exact absurd hok (by decide)
                                          | true =>
                                            rw [hValV] at hEq; simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
                                            have hValNe : nodeIds.getD valNode.toNat nullHandle ≠ nullHandle :=
                                              hValIdEq ▸ isValidHandle32_ne_null_s hValV
                                            obtain ⟨Val0, hVal0⟩ := hNodesOk rfl _ (lt_size_of_getD_ne_s nodeIds nullHandle hValNe) hValNe
                                            rw [← hValIdEq] at hVal0
                                            cases hToV : ar2.toHExpr? 256 4096 valId with
                                            | none =>
                                              rw [hToV] at hEq; dsimp -zeta only [rejectIxeStEnv] at hEq
                                              subst hEq; dsimp only at hok; exact absurd hok (by decide)
                                            | some valH =>
                                              rw [hToV] at hEq; dsimp -zeta only at hEq
                                              rw [hAr2Eq] at hToV
                                              obtain ⟨hValHWf, hValDen⟩ := toHExpr?_spec hhi2 256 hVal0.real hToV
                                              subst hEq
                                              exact loadOneIxeDefn_preserves hinv hdr cid addr tyId valId myKey nsGroup tyH valH cOff cLen
                                                env2 hext12 hce2 hNlLt hLimLt hSlot2 hFresh hNotRes hTyHWf hValHWf hTyDen hValDen hok
                                        | false =>
                                          rw [hv0] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                                          cases hv4 : (hdr.vkind == (4 : UInt32)) with
                                          | true =>
                                            rw [hv4] at hEq; simp -zeta only [eq_self, ↓reduceIte] at hEq
                                            subst hEq
                                            exact loadOneIxeAxio_preserves hinv hdr cid key lpList tyId declLim myKey tyH.toExpr _ env2 hext1 hce1 hok
                                          | false =>
                                            rw [hv4] at hEq; simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hEq
                                            subst hEq
                                            exact absurd hok (loadOneIxeQuot_preserves hinv hdr cid key lpList tyId declLim myKey tyH.toExpr env2)

private theorem loadAllIxeConstsLoop_preserves (bs : Array UInt8) (ix : IxeV6Index)
    (rankToCid nsGroups : Array UInt32) (nc : Nat)
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} :
    ∀ (rem r : Nat) {st : IxeV6PhaseAState} {evts : List IxePhaseAEvent},
      IxePhaseAInv c0 lc0 uc0 ctx0 st evts →
      let stFin := loadAllIxeConstsLoop bs ix rankToCid nsGroups false nc rem r st
      stFin.status = 0 → ∃ evts', IxePhaseAInv c0 lc0 uc0 ctx0 stFin evts'
  | 0, _, _, evts, hinv, _ => ⟨evts, hinv⟩
  | rem + 1, r, st, evts, hinv, hok => by
    unfold loadAllIxeConstsLoop at hok ⊢
    cases hdone : (st.status != (0 : UInt32) || Nat.ble nc r) with
    | true => rw [hdone] at hok; simp only [eq_self, ↓reduceIte] at hok ⊢; exact ⟨evts, hinv⟩
    | false =>
      rw [hdone] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      generalize hst1Eq : loadOneIxeConstPhaseA bs ix rankToCid false r (nsGroups.getD r (1 : UInt32)) st = st1 at hok ⊢
      cases hst1 : (st1.status != (0 : UInt32)) with
      | true =>
        rw [hst1] at hok; simp only [eq_self, ↓reduceIte] at hok ⊢
        have hne : st1.status ≠ 0 := fun hz => by
          rw [hz] at hst1; exact absurd hst1 (by decide)
        exact absurd hok hne
      | false =>
        rw [hst1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hst1Z : st1.status = 0 := by
          cases hb : (st1.status == (0 : UInt32)) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : (st1.status != (0 : UInt32)) = true := by simp [bne, hb]
            rw [this] at hst1; exact Bool.noConfusion hst1
        obtain ⟨evts1, hinv1⟩ := loadOneIxeConstPhaseA_preserves bs ix rankToCid r (nsGroups.getD r 1) hinv hst1Eq hst1Z
        exact loadAllIxeConstsLoop_preserves bs ix rankToCid nsGroups nc rem (r + 1) hinv1 hok

/-- Master Phase-A theorem for `loadIxeV6Bytes bs requireTier0 false`:
whenever `res.ok = true`, there exist `stFin` and `evts` satisfying `IxePhaseAInv` with `res.env`
obtained from `stFin.env` by bijective `scheduleEnvTasks`! -/
theorem loadIxeV6Bytes_inv {bs : Array UInt8} {requireTier0 : Bool} {res : IxeV6LoadResult}
    (hload : loadIxeV6Bytes bs requireTier0 false = res) (hok : res.ok = true) :
    ∃ (cInit : CheckCache .anon) (lcInit : LiftCache .anon) (ucInit : UnliftCache .anon)
      (ctxInit : FinalHEnv .anon) (stFin : IxeV6PhaseAState) (evts : List IxePhaseAEvent),
      IxePhaseAInv cInit lcInit ucInit ctxInit stFin evts ∧
      FinalHEnvInv ctxInit ∧ (∀ k, ctxInit.findSlot? k = none) ∧
      ctxInit.hasNat = false ∧ ctxInit.hasStr = false ∧
      ctxInit.hasPUnit = false ∧ ctxInit.natOps = false ∧ ctxInit.table.len.toNat = 0 ∧
      cInit.Ok Env.empty ∧ lcInit.Sound ∧ ucInit.Sound ∧
      res.env.levels = stFin.env.levels ∧ res.env.exprs = stFin.env.exprs ∧
      res.env.consts = stFin.env.consts ∧ res.env.recRules = stFin.env.recRules ∧
      res.env.projTbls = stFin.env.projTbls ∧ res.env.constKeys = stFin.env.constKeys ∧
      res.env.failed = stFin.env.failed ∧
      res.env.tasks.size = stFin.env.tasks.size ∧
      res.nativeCtx = stFin.nativeCtx ∧ res.nativeLimit = stFin.nativeLimit ∧
      (∀ origIdx, origIdx < stFin.env.tasks.size →
        ∃ j, j < res.env.tasks.size ∧ (res.perm.getD j 0).toNat = origIdx ∧
          res.env.tasks.taskCid.getD j 0 = stFin.env.tasks.taskCid.getD origIdx 0 ∧
          res.env.tasks.taskDeclLimit.getD j 0 = stFin.env.tasks.taskDeclLimit.getD origIdx 0 ∧
          res.env.tasks.taskCapsSnap.getD j 0 = stFin.env.tasks.taskCapsSnap.getD origIdx 0 ∧
          res.env.tasks.taskFlags.getD j 0 = stFin.env.tasks.taskFlags.getD origIdx 0 ∧
          res.env.tasks.proofByteOff.getD j 0 = stFin.env.tasks.proofByteOff.getD origIdx 0 ∧
          res.env.tasks.proofByteLen.getD j 0 = stFin.env.tasks.proofByteLen.getD origIdx 0) ∧
      (∀ j, j < res.env.tasks.size →
        ∃ origIdx, origIdx < stFin.env.tasks.size ∧
          res.env.tasks.taskCid.getD j 0 = stFin.env.tasks.taskCid.getD origIdx 0 ∧
          res.env.tasks.taskDeclLimit.getD j 0 = stFin.env.tasks.taskDeclLimit.getD origIdx 0 ∧
          res.env.tasks.taskCapsSnap.getD j 0 = stFin.env.tasks.taskCapsSnap.getD origIdx 0 ∧
          res.env.tasks.taskFlags.getD j 0 = stFin.env.tasks.taskFlags.getD origIdx 0 ∧
          res.env.tasks.proofByteOff.getD j 0 = stFin.env.tasks.proofByteOff.getD origIdx 0 ∧
          res.env.tasks.proofByteLen.getD j 0 = stFin.env.tasks.proofByteLen.getD origIdx 0) := by
  unfold loadIxeV6Bytes loadIxeV6BytesGo loadIxeV6BytesBody at hload
  dsimp only at hload
  cases hszB : Nat.ble 0x100000000 bs.size with
  | true =>
    rw [hszB] at hload; simp only [eq_self, ↓reduceIte, mkIxeFailRes] at hload
    subst hload; exact Bool.noConfusion hok
  | false =>
    rw [hszB] at hload; simp only [Bool.false_eq_true, ↓reduceIte] at hload
    generalize hIx : parseIxeV6Index bs = ix at hload
    cases hixOk : ix.ok with
    | false =>
      rw [hixOk] at hload; simp only [Bool.not_false, eq_self, ↓reduceIte, mkIxeFailRes] at hload
      subst hload; exact Bool.noConfusion hok
    | true =>
      rw [hixOk] at hload; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
      generalize hRt : (if ix.roleBinding.present = true then
          parseRoleTableV6 bs ix.roleBinding.off ix.roleBinding.len requireTier0
        else if (ix.flags &&& ixeFlagRoleBound != (0 : UInt32)) = true then {} else { ok := true }) = rt at hload
      cases hrtOk : rt.ok with
      | false =>
        rw [hrtOk] at hload; simp only [Bool.not_false, eq_self, ↓reduceIte, mkIxeFailRes] at hload
        subst hload; exact Bool.noConfusion hok
      | true =>
        rw [hrtOk] at hload; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
        cases hncB : Nat.blt 1073741816 ix.constsIdx.count with
        | true =>
          rw [hncB] at hload; simp only [eq_self, ↓reduceIte, mkIxeFailRes] at hload
          subst hload; exact Bool.noConfusion hok
        | false =>
          rw [hncB] at hload; simp only [Bool.false_eq_true, ↓reduceIte] at hload
          have hncLe : ix.constsIdx.count ≤ 1073741816 := Classical.byContradiction fun hgt => by
            have : Nat.blt 1073741816 ix.constsIdx.count = true := Nat.ble_eq_true_of_le (by omega)
            rw [this] at hncB; exact Bool.noConfusion hncB
          generalize hR2C : assignRankCidsLoop bs ix rt ix.constsIdx.count ix.constsIdx.count 0 cidFirstUser
              (emptyU32 ix.constsIdx.count) = rankToCid at hload
          generalize hNsG : (if ix.namesSec.present = true then
              computeIxeNameGroupsLoop bs ix.namesSec.off ix.constsIdx.count ix.constsIdx.count 0 (emptyU32 ix.constsIdx.count)
            else mkFill32 ix.constsIdx.count (1 : UInt32)) = nsGroups at hload
          generalize hSt0 : IxeV6PhaseAState.mkInit ix.constsIdx.count = st0 at hload
          generalize hStFin : loadAllIxeConstsLoop bs ix rankToCid nsGroups false ix.constsIdx.count
              ix.constsIdx.count 0 st0 = stFin at hload
          cases hstZ0 : Nat.beq stFin.status.toNat 0 with
          | false =>
            rw [hstZ0] at hload; simp only [Bool.not_false, eq_self, ↓reduceIte, mkIxeFailRes] at hload
            subst hload; exact Bool.noConfusion hok
          | true =>
            rw [hstZ0] at hload; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
            have hstZ : stFin.status = 0 := u32_eq_of_toNat_eq_is (Nat.eq_of_beq_eq_true hstZ0)
            rcases hSch : scheduleEnvTasks stFin.env stFin.taskNs orderChunkSize with ⟨env2, perm⟩
            rw [hSch] at hload; dsimp only at hload
            cases hbij : isPermBijection perm stFin.env.tasks.size with
            | false =>
              rw [hbij] at hload; simp only [Bool.not_false, eq_self, ↓reduceIte, mkIxeFailRes] at hload
              subst hload; exact Bool.noConfusion hok
            | true =>
              rw [hbij] at hload; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
              subst hload
              obtain ⟨hinv0, hctxInv0, hnone0, hc0, hlc0, huc0⟩ := mkInit_inv ix.constsIdx.count hncLe
              rw [hSt0] at hinv0 hctxInv0 hnone0 hc0 hlc0 huc0
              have hfinEx := loadAllIxeConstsLoop_preserves bs ix rankToCid nsGroups ix.constsIdx.count
                ix.constsIdx.count 0 hinv0
              rw [hStFin] at hfinEx
              obtain ⟨evts, hinvFin⟩ := hfinEx hstZ
              obtain ⟨hlv, hex, hcs, hrr, hpt, hks, hfl, htsz, hsurj⟩ := scheduleEnvTasks_surjective hSch hbij
              have hbijP := isPermBijection_surjective hbij
              have hInj : ∀ a b, a < stFin.env.tasks.size → b < stFin.env.tasks.size →
                  (perm.getD a 0).toNat = (perm.getD b 0).toNat → a = b :=
                fin_surj_inj hbijP.2.2
              refine ⟨st0.nativeCache, st0.nativeLC, st0.nativeUC, st0.nativeCtx, stFin, evts,
                hinvFin, hctxInv0, hnone0,
                hinv0.ctxNoNat, hinv0.ctxNoStr, hinv0.ctxNoPUnit, hinv0.ctxNoNatOps,
                (by have h1 := hinv0.ctxLenLe; have h2 := hinv0.stepsLen; dsimp [declStepsOf] at h2; omega),
                hc0, hlc0, huc0,
                hlv, hex, hcs, hrr, hpt, hks, hfl, htsz, rfl, rfl, hsurj, fun j hj => ?_⟩
              have hjN : j < stFin.env.tasks.size := htsz ▸ hj
              let origIdx := (perm.getD j 0).toNat
              have hoLt : origIdx < stFin.env.tasks.size := hbijP.2.1 j hjN
              obtain ⟨j', hj', hperm', hc1, hc2, hc3, hc4, hc5, hc6⟩ := hsurj origIdx hoLt
              have hjEq : j' = j := hInj j' j (htsz ▸ hj') hjN hperm'
              subst hjEq
              exact ⟨origIdx, hoLt, hc1, hc2, hc3, hc4, hc5, hc6⟩

end Ix.ConIx.Verify
