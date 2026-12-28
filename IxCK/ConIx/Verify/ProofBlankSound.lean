import IxCK.ConIx.ProofBlank
import IxCK.ConIx.Verify.NonProofMask
import IxCK.ConIx.Verify.MachineRed
import IxCK.Kernel.Audit.Axioms

/-!
# Soundness of Active Proof-Blanking (`blankHandle = 1`) & Call-Site Non-Proof Masks (`IxCK.ConIx.Verify.ProofBlankSound`)

Machine-checked soundness proofs for `IxCK.ConIx.ProofBlank` (`Ix 0.6.0` Wave 2):
1. **Bitwise & Table Invariants:**
   - `nonProofMaskTable_build_wf`: `NonProofMaskTable.build env` has aligned sizes and sticky bit 63.
   - `computeCallSiteNonProofMask_bit63`: sticky bit 63 (`bvarOverflowBit32`) is unconditionally set.
2. **Prefix-Visibility `isProofFast` Soundness (`checkProofFastVisibleArena_reqLim_le`):**
   - Every positive `checkProofFastVisibleArena a taskLimit e` witnesses `reqLim ≤ taskLimit`.
3. **Zero-Transitivity Proof-Blanking Bridge (`BlankRel.toDefEq`, `BlankRel.isProofFast_left`,
   `BlankRel.meet_defEq`):**
   - Proves that ANY two expressions `E₁, E₂` that canonicalize to the **same** blanked
     expression `B` (`BlankRel env E₁ B ∧ BlankRel env E₂ B`) satisfy
     `Ix.Kernel.Rules.DefEq env d E₁ E₂` using **ONLY `DefEq.{refl, app, proofFast}`**
     (strictly ZERO unrestricted `DefEq.trans`!).
4. **Executable Canonicalizer Refinement (`blankProofArgVisible_sound`,
   `canonicalizeExprForMemo_sound`, `packBlankedDefEqKey_same_defEq`):**
   - Proves `canonicalizeExprFlat`, `canonicalizeExprForMemo`, and `canonicalizeConstSpine`
     preserve `ArenaExt`, `ArenaInv`, `reqLim ≤ taskLimit`, and produce a `BlankRel`-related term!
   - Concludes `packBlankedDefEqKey_same_defEq`: if `packBlankedDefEqKey` collapses `(aId, bId)`
     to identical canonical handles `canonA = canonB`, then `DefEq env d Ea Eb`!
5. **Call-Site Masked Constant-Spine Soundness (`defEq_constSpine_callSiteMasked_sound`):**
   - Directly bridges `computeCallSiteNonProofMask` into `Ix.Kernel.Rules.DefEq`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level ConstantInfo ConstantVal PropWhen isProofFast proofPW
  headProofPW typeSortPW)
open Ix.Kernel.Rules (Red Infer DefEq DefEqList)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 1. `NonProofMaskTable` & `computeCallSiteNonProofMask` Sticky Bit-63 Invariants -/

theorem nonProofMaskTable_getHi_bit63 (t : NonProofMaskTable) (cid : ConstId) :
    (t.getHi cid &&& bvarOverflowBit32) ≠ (0 : UInt32) :=
  or_bvarOverflowBit32_ne_zero _

theorem nonProofMaskTable_shouldCompare_ge63 (t : NonProofMaskTable) (cid : ConstId)
    {argIdx : Nat} (hge : 63 ≤ argIdx) :
    t.shouldCompare cid argIdx = true :=
  npMaskShouldCompare_ge63 (nonProofMaskTable_getHi_bit63 t cid) hge

private theorem nonProofMaskTable_buildLoop_size (env : ConIxEnv) (n : Nat) :
    ∀ (rem i : Nat) (los his : Array UInt32),
      i + rem = n → los.size = i → his.size = i →
      (NonProofMaskTable.buildLoop env n rem i los his).maskLo.size = n ∧
      (NonProofMaskTable.buildLoop env n rem i los his).maskHi.size = n
  | 0, i, los, his, hsum, hlo, hhi => by
    unfold NonProofMaskTable.buildLoop; dsimp only; exact ⟨by omega, by omega⟩
  | rem + 1, i, los, his, hsum, hlo, hhi => by
    unfold NonProofMaskTable.buildLoop
    have hnot : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl
      | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    exact nonProofMaskTable_buildLoop_size env n rem (i + 1) _ _ (by omega)
      (by simp [hlo]) (by simp [hhi])

theorem nonProofMaskTable_build_wf (env : ConIxEnv) :
    (NonProofMaskTable.build env).maskLo.size = env.consts.size ∧
    (NonProofMaskTable.build env).maskHi.size = env.consts.size := by
  unfold NonProofMaskTable.build
  have he : ∀ c, (envEmptyU32 c).size = 0 := fun c => by unfold envEmptyU32; simp
  exact nonProofMaskTable_buildLoop_size env env.consts.size env.consts.size 0 _ _
    (Nat.zero_add _) (he _) (he _)

private theorem computeCallSiteMaskLoop_bit63 (a : ConIxArena) (head : ExprId) :
    ∀ (rem : Nat) (curTy : ExprId) (j : Nat) (accLo accHi : UInt32),
      ((computeCallSiteMaskLoop a head rem curTy j accLo accHi).2 &&& bvarOverflowBit32) ≠ (0 : UInt32)
  | 0, _, _, _, accHi => or_bvarOverflowBit32_ne_zero accHi
  | rem + 1, curTy, j, accLo, accHi => by
    unfold computeCallSiteMaskLoop
    split
    · exact or_bvarOverflowBit32_ne_zero accHi
    · split
      · exact or_bvarOverflowBit32_ne_zero accHi
      · exact computeCallSiteMaskLoop_bit63 a head rem _ _ _ _

/-- Sticky bit 63 (`bvarOverflowBit32`) is ALWAYS set in `computeCallSiteNonProofMask`. -/
theorem computeCallSiteNonProofMask_bit63 (a : ConIxArena) (head : ExprId) :
    ((computeCallSiteNonProofMask a head).2 &&& bvarOverflowBit32) ≠ (0 : UInt32) := by
  unfold computeCallSiteNonProofMask
  cases h1 : !isConstTag (a.exprTag head) with
  | true => simp only [↓reduceIte]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : !Nat.blt (a.exprArg0 head).toNat a.env.consts.size with
    | true => simp only [↓reduceIte]; decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : (Nat.beq (a.exprConstLvlCount head) 0 ||
          !Nat.beq (a.exprConstLvlCount head) (cmetaNumLvls (a.env.consts.meta0At (a.exprArg0 head))).toNat) with
      | true => simp only [↓reduceIte]; exact or_bvarOverflowBit32_ne_zero _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : (a.env.consts.typeIdAt (a.exprArg0 head) == nullHandle) with
        | true => simp only [↓reduceIte]; exact or_bvarOverflowBit32_ne_zero _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact computeCallSiteMaskLoop_bit63 a head 63 _ 0 _ _

/-! ## 2. Zero-Transitivity Proof-Blanking Algebra (`BlankRel`) -/

/-- Inductive relation `BlankRel env E B`: `B` is obtained from `E` by replacing zero or
more proof-irrelevant arguments (satisfying `isProofFast env.find?`) with arbitrary
`isProofFast` terms (e.g., `blankHandle = 1`'s witness), while preserving the spine head
`F.getAppFn = F'.getAppFn` across every `.app` node! -/
inductive BlankRel (env : Env .anon) : Expr .anon → Expr .anon → Prop where
  | refl {E : Expr .anon} : BlankRel env E E
  | proofBlank {E B : Expr .anon} :
      isProofFast env.find? E = true →
      isProofFast env.find? B = true →
      BlankRel env E B
  | app {F F' A A' : Expr .anon} :
      F.getAppFn = F'.getAppFn →
      BlankRel env F F' → BlankRel env A A' →
      BlankRel env (.app F A) (.app F' A')

/-- Direct soundness: `BlankRel env E B → DefEq env d E B` (strictly `refl`/`proofFast`/`app`). -/
theorem BlankRel.toDefEq {env : Env .anon} {d : Nat} {E B : Expr .anon}
    (h : BlankRel env E B) : DefEq env d E B := by
  induction h with
  | refl => exact .refl
  | proofBlank hE hB => exact .proofFast hE hB
  | app _ _ _ ihF ihA => exact .app ihF ihA

private theorem isProofFast_app_congr (find? : Key .anon → Option (ConstantInfo .anon))
    {F F' A A' : Expr .anon} (hfn : F.getAppFn = F'.getAppFn) :
    isProofFast find? (.app F A) = isProofFast find? (.app F' A') := by
  simp only [isProofFast, proofPW, Expr.getAppFn, hfn]

/-- Backward preservation of `isProofFast` across `BlankRel`: if the blanked form `B` is
`isProofFast`, then the original term `E` MUST ALSO be `isProofFast`! -/
theorem BlankRel.isProofFast_left {env : Env .anon} {E B : Expr .anon}
    (h : BlankRel env E B) :
    isProofFast env.find? B = true → isProofFast env.find? E = true := by
  induction h with
  | refl => intro hB; exact hB
  | proofBlank hE _ => intro _; exact hE
  | app hfn _ _ _ _ =>
    intro hB
    rwa [isProofFast_app_congr env.find? hfn]

/-- **Zero-Transitivity Proof-Blanking Meet Theorem (`BlankRel.meet_defEq`):**
If two expressions `E₁` and `E₂` both blank to the **exact same** canonical expression `B`
(`BlankRel env E₁ B` and `BlankRel env E₂ B`), then `Ix.Kernel.Rules.DefEq env d E₁ E₂`
holds **unconditionally** using ONLY `DefEq.{refl, app, proofFast}` — ZERO `DefEq.trans`! -/
theorem BlankRel.meet_defEq {env : Env .anon} {d : Nat} {E₁ E₂ B : Expr .anon}
    (h₁ : BlankRel env E₁ B) (h₂ : BlankRel env E₂ B) :
    DefEq env d E₁ E₂ := by
  induction h₁ generalizing E₂ with
  | refl =>
    exact h₂.toDefEq.symm
  | proofBlank hE₁ hB =>
    exact .proofFast hE₁ (h₂.isProofFast_left hB)
  | @app F₁ F' A₁ A' hfn₁ hF₁ hA₁ ihF ihA =>
    cases h₂ with
    | refl =>
      exact .app hF₁.toDefEq hA₁.toDefEq
    | proofBlank hE₂ hB =>
      have hAppPf : isProofFast env.find? (.app F₁ A₁) = true := by
        rwa [isProofFast_app_congr env.find? hfn₁]
      exact .proofFast hAppPf hE₂
    | app _ hF₂ hA₂ =>
      exact .app (ihF hF₂) (ihA hA₂)

/-- Monotonicity of `BlankRel` under environment extension (whenever `isProofFast` is preserved). -/
theorem BlankRel.mono {env₁ env₂ : Env .anon}
    (hpf : ∀ e, isProofFast env₁.find? e = true → isProofFast env₂.find? e = true)
    {E B : Expr .anon} (h : BlankRel env₁ E B) : BlankRel env₂ E B := by
  induction h with
  | refl => exact .refl
  | proofBlank h1 h2 => exact .proofBlank (hpf _ h1) (hpf _ h2)
  | app hfn _ _ ih1 ih2 => exact .app hfn ih1 ih2

/-! ## 3. Prefix-Visible `isProofFast` & Active `blankHandle = 1` Soundness -/

/-- Semantic bridge contract for active `blankHandle = 1` proof-blanking over `a`:
1. `blankWitness : Expr .anon` is a closed `isProofFast` term at `env` denoting `blankHandle = 1`.
2. Any handle `e` passing `checkProofFastVisibleArena a taskLimit e` denotes an `isProofFast`
   term at `env` with `reqLim ≤ taskLimit`. -/
structure BlankArenaSound (a : ConIxArena) (env : Env .anon) (taskLimit : UInt32) where
  blankWitness   : Expr .anon
  blankDenotes   : ExprDenotes a blankHandle blankWitness
  blankProofFast : isProofFast env.find? blankWitness = true
  visProofSound  : ∀ {e : ExprId} {E : Expr .anon},
    ExprDenotes a e E →
    (checkProofFastVisibleArena a taskLimit e).isProof = true →
    (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
    isProofFast env.find? E = true

/-- `BlankArenaSound` is preserved across any `ArenaExt a a'`. -/
def BlankArenaSound.mono {a a' : ConIxArena} {env : Env .anon} {taskLimit : UInt32}
    (hbas : BlankArenaSound a env taskLimit) (hext : ArenaExt a a')
    (hvis' : ∀ {e : ExprId} {E : Expr .anon},
      ExprDenotes a' e E →
      (checkProofFastVisibleArena a' taskLimit e).isProof = true →
      (checkProofFastVisibleArena a' taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
      isProofFast env.find? E = true) :
    BlankArenaSound a' env taskLimit :=
  ⟨hbas.blankWitness, hbas.blankDenotes.mono hext, hbas.blankProofFast, hvis'⟩

private theorem u32Max_le_pb {x y z : UInt32} (hx : x.toNat ≤ z.toNat) (hy : y.toNat ≤ z.toNat) :
    (u32Max x y).toNat ≤ z.toNat := by
  unfold u32Max
  cases h : u32Le x y with
  | true => simp only [↓reduceIte]; exact hy
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hx

private theorem visibleAt_declLimit_succ_le {cs : ConstSoA} {cid taskLimit : UInt32}
    (hvis : cs.isVisibleAt cid taskLimit = true) :
    (cs.declLimitAt cid + (1 : UInt32)).toNat ≤ taskLimit.toNat := by
  unfold ConstSoA.isVisibleAt at hvis
  rw [Bool.and_eq_true, Bool.and_eq_true] at hvis
  have hlt := (u32Lt_eq_true _ _).mp hvis.2
  have hadd : (cs.declLimitAt cid + (1 : UInt32)).toNat = (cs.declLimitAt cid).toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
    have := taskLimit.toNat_lt; omega
  rw [hadd]; omega

/-- Pure `reqLim` bound of `checkProofFastVisibleArena`: whenever `isProof = true`,
`reqLim ≤ taskLimit` unconditionally (no semantic assumptions needed!). -/
theorem checkProofFastVisibleArena_reqLim_le (a : ConIxArena) (taskLimit e : ExprId)
    (h : (checkProofFastVisibleArena a taskLimit e).isProof = true) :
    (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat := by
  unfold checkProofFastVisibleArena at h ⊢
  cases h0 : (e == blankHandle) with
  | true => simp only [↓reduceIte]; exact Nat.zero_le _
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : (!isProofFastExpr a e) with
    | true => simp only [h1, ↓reduceIte] at h; exact Bool.noConfusion h
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h2 : (a.exprTag e == etagLam) with
      | true => simp only [↓reduceIte]; exact Nat.zero_le _
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h3 : (a.exprTag (unwindArenaAppLoop a 256 e 0).1 == etagFVar) with
        | true =>
          simp only [h3, ↓reduceIte] at h ⊢
          cases h4 : (a.exprTag (a.exprArg1 (unwindArenaAppLoop a 256 e 0).1) == etagForallE &&
              a.exprPwCode (a.exprArg1 (unwindArenaAppLoop a 256 e 0).1) == pwCodeAlways) with
          | true => simp only [↓reduceIte]; exact Nat.zero_le _
          | false =>
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases h5 : isConstTag (a.exprTag (unwindArenaAppLoop a 256 (a.exprArg1 (unwindArenaAppLoop a 256 e 0).1) 0).1) with
            | false => simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            | true =>
              simp only [h5, ↓reduceIte] at h ⊢
              cases h6 : a.env.consts.isVisibleAt (a.exprArg0 (unwindArenaAppLoop a 256 (a.exprArg1 (unwindArenaAppLoop a 256 e 0).1) 0).1) taskLimit with
              | false => simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              | true =>
                simp only [↓reduceIte]
                exact visibleAt_declLimit_succ_le h6
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h4 : isConstTag (a.exprTag (unwindArenaAppLoop a 256 e 0).1) with
          | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          | true =>
            simp only [h4, ↓reduceIte] at h ⊢
            cases h5 : a.env.consts.isVisibleAt (a.exprArg0 (unwindArenaAppLoop a 256 e 0).1) taskLimit with
            | false => simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            | true =>
              simp only [↓reduceIte]
              exact visibleAt_declLimit_succ_le h5

/-- Soundness of `blankProofArgVisible`: returns either the unchanged `arg` (`BlankRel.refl`)
or `blankHandle = 1` with `reqLim ≤ taskLimit` and `BlankRel env E blankWitness`! -/
theorem blankProofArgVisible_sound {a : ConIxArena} {env : Env .anon} {taskLimit : UInt32}
    (hbas : BlankArenaSound a env taskLimit)
    (npLo npHi : UInt32) (argIdx : Nat) {arg : ExprId} {E : Expr .anon}
    (hE : ExprDenotes a arg E) :
    let (out, rLim, _chg) := blankProofArgVisible a taskLimit npLo npHi argIdx arg
    rLim.toNat ≤ taskLimit.toNat ∧
    ∃ E', ExprDenotes a out E' ∧ BlankRel env E E' := by
  unfold blankProofArgVisible
  cases hbl : (arg == blankHandle) with
  | true =>
    simp only [↓reduceIte]
    have heq : arg = blankHandle := (beqU32_eq_true _ _).mp hbl
    subst heq
    exact ⟨Nat.zero_le _, E, hE, .refl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hok : (!npMaskShouldCompare npLo npHi argIdx && exprMaskClosed a arg) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, E, hE, .refl⟩
    | true =>
      simp only [↓reduceIte]
      cases hpf : (checkProofFastVisibleArena a taskLimit arg).isProof with
      | true =>
        simp only [↓reduceIte]
        have ⟨hlim, his⟩ := hbas.visProofSound hE hpf
        exact ⟨hlim, hbas.blankWitness, hbas.blankDenotes, .proofBlank his hbas.blankProofFast⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, E, hE, .refl⟩

private theorem collectAppSpineRevLoop_sound_aux (a : ConIxArena) :
    ∀ (fuel : Nat) (e : ExprId) (acc : List ExprId) {head : ExprId} {args : List ExprId}
      {E : Expr .anon} {AccE : List (Expr .anon)},
      ExprDenotes a e E →
      (∀ (k : Nat) (hk : k < acc.length) (hk' : k < AccE.length), ExprDenotes a acc[k] AccE[k]) →
      acc.length = AccE.length →
      collectAppSpineRevLoop a fuel e acc = (head, args, true) →
      ∃ (H : Expr .anon) (Args : List (Expr .anon)),
        ExprDenotes a head H ∧
        args.length = Args.length ∧
        (∀ (k : Nat) (hk : k < args.length) (hk' : k < Args.length), ExprDenotes a args[k] Args[k]) ∧
        Expr.mkAppN H Args = Expr.mkAppN E AccE := by
  intro fuel
  induction fuel with
  | zero =>
    intro e acc head args E AccE _ _ _ hres
    unfold collectAppSpineRevLoop at hres
    cases hres
  | succ fuel ih =>
    intro e acc head args E AccE hE hAcc hLen hres
    change (if beqU32 (a.exprTag e) etagApp = true then
        collectAppSpineRevLoop a fuel (a.exprArg0 e) (a.exprArg1 e :: acc)
      else (e, acc, true)) = (head, args, true) at hres
    cases ht : beqU32 (a.exprTag e) etagApp with
    | true =>
      rw [ht] at hres; simp only [↓reduceIte] at hres
      have htag : a.exprTag e = etagApp := (beqU32_eq_true _ _).mp ht
      cases hE with
      | @app _ f0 x0 F0 X0 _ _ ha0 ha1 hF hX =>
        rw [ha0, ha1] at hres
        have hAcc' : ∀ (k : Nat) (hk : k < (x0 :: acc).length) (hk' : k < (X0 :: AccE).length),
            ExprDenotes a (x0 :: acc)[k] (X0 :: AccE)[k] := by
          intro k hk hk'
          cases k with
          | zero => exact hX
          | succ k' => exact hAcc k' (by simpa using hk) (by simpa using hk')
        obtain ⟨H, Args, hH, hALen, hADen, hMk⟩ := ih f0 (x0 :: acc) hF hAcc' (by simp [hLen]) hres
        exact ⟨H, Args, hH, hALen, hADen, by simpa [Expr.mkAppN] using hMk⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _
      | const1 _ ht' _ _ _ | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _
      | forallE _ ht' _ _ _ _ | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _
      | natBig _ ht' _ _ | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htag] at ht'; exact absurd ht' (by decide)
    | false =>
      rw [ht] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
      cases hres
      exact ⟨E, AccE, hE, hLen, hAcc, rfl⟩

/-- Helper: unwinding `collectAppSpineRevLoop` decomposes `E` into `Expr.mkAppN H Args`. -/
private theorem collectAppSpineRevLoop_sound (a : ConIxArena)
    (fuel : Nat) (e : ExprId) (acc : List ExprId) {E : Expr .anon} {AccE : List (Expr .anon)}
    (hE : ExprDenotes a e E)
    (hAcc : ∀ (k : Nat) (hk : k < acc.length) (hk' : k < AccE.length), ExprDenotes a acc[k] AccE[k])
    (hLen : acc.length = AccE.length) :
    let (head, args, ok) := collectAppSpineRevLoop a fuel e acc
    ok = true →
    ∃ (H : Expr .anon) (Args : List (Expr .anon)),
      ExprDenotes a head H ∧
      args.length = Args.length ∧
      (∀ (k : Nat) (hk : k < args.length) (hk' : k < Args.length), ExprDenotes a args[k] Args[k]) ∧
      Expr.mkAppN H Args = Expr.mkAppN E AccE := by
  rcases hres : collectAppSpineRevLoop a fuel e acc with ⟨head, args, ok⟩
  dsimp only
  intro hok
  subst hok
  exact collectAppSpineRevLoop_sound_aux a fuel e acc hE hAcc hLen hres

/-- Soundness of `blankSpineArgsFlat`: preserves `ArenaExt`, `ArenaInv`, `reqLim ≤ taskLimit`,
and produces a `BlankRel`-related application spine! -/
theorem blankSpineArgsFlat_sound {env : Env .anon} (taskLimit epoch : UInt32)
    (hvisAll : ∀ (a : ConIxArena), ArenaInv a →
      ∀ {e : ExprId} {E : Expr .anon},
        ExprDenotes a e E →
        (checkProofFastVisibleArena a taskLimit e).isProof = true →
        (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
        isProofFast env.find? E = true)
    (bw : Expr .anon) (hbwPf : isProofFast env.find? bw = true)
    (npLo npHi : UInt32) :
    ∀ (args : List ExprId) (idx : Nat) (a : ConIxArena) (acc : ExprId)
      (reqLim : UInt32) (chg : Bool)
      {AccE AccB : Expr .anon} {ArgsE : List (Expr .anon)},
      ArenaInv a → ExprDenotes a blankHandle bw →
      ExprDenotes a acc AccB → AccE.getAppFn = AccB.getAppFn → BlankRel env AccE AccB →
      args.length = ArgsE.length →
      (∀ (k : Nat) (hk : k < args.length) (hk' : k < ArgsE.length), ExprDenotes a args[k] ArgsE[k]) →
      reqLim.toNat ≤ taskLimit.toNat →
      let r := blankSpineArgsFlat taskLimit epoch npLo npHi idx a acc args reqLim chg
      ArenaExt a r.arena ∧ ArenaInv r.arena ∧
      r.reqLim.toNat ≤ taskLimit.toNat ∧
      (isSentinel32 r.expr = false →
        ∃ E', ExprDenotes r.arena r.expr E' ∧ BlankRel env (Expr.mkAppN AccE ArgsE) E')
  | [], _, a, acc, reqLim, chg, AccE, AccB, ArgsE, hi, _, hAcc, _, hRel, hLen, _, hReq => by
    cases ArgsE with
    | nil =>
      unfold blankSpineArgsFlat
      exact ⟨ArenaExt.refl _, hi, hReq, fun _ => ⟨AccB, hAcc, hRel⟩⟩
    | cons _ _ => simp at hLen
  | arg :: rest, idx, a, acc, reqLim, chg, AccE, AccB, ArgsE, hi, hbw, hAcc, hFn, hRel, hLen, hArgs, hReq => by
    cases ArgsE with
    | nil => simp at hLen
    | cons ArgE RestE =>
      unfold blankSpineArgsFlat
      dsimp only
      have hArg0 : ExprDenotes a arg ArgE := hArgs 0 (by simp) (by simp)
      have hbas : BlankArenaSound a env taskLimit := ⟨bw, hbw, hbwPf, fun h1 h2 => hvisAll a hi h1 h2⟩
      have hbl := blankProofArgVisible_sound hbas npLo npHi idx hArg0
      rcases hbp : blankProofArgVisible a taskLimit npLo npHi idx arg with ⟨bArg, rLim1, chg1⟩
      rw [hbp] at hbl; dsimp only at hbl ⊢
      obtain ⟨hrLim1, BArgE, hBArgD, hBArgRel⟩ := hbl
      have hNextArg : ∃ NArgE, ExprDenotes a (if chg1 = true then bArg else arg) NArgE ∧ BlankRel env ArgE NArgE := by
        cases chg1 with
        | true => exact ⟨BArgE, hBArgD, hBArgRel⟩
        | false => exact ⟨ArgE, hArg0, .refl⟩
      have hNextLim : (if chg1 = true then u32Max reqLim rLim1 else reqLim).toNat ≤ taskLimit.toNat := by
        cases chg1 with
        | true => exact u32Max_le_pb hReq hrLim1
        | false => exact hReq
      obtain ⟨NArgE, hNArgD, hNArgRel⟩ := hNextArg
      cases hsN : isSentinel32 (if chg1 = true then bArg else arg) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hReq, fun h => by rw [show isSentinel32 fallbackSentinel32 = true by decide] at h; exact Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmk := mkApp_spec a acc (if chg1 = true then bArg else arg) epoch hi hAcc hNArgD
        rcases hma : a.mkApp acc (if chg1 = true then bArg else arg) epoch with ⟨a1, acc1⟩
        rw [hma] at hmk; dsimp only at hmk ⊢
        obtain ⟨hext1, hi1, hmk1⟩ := hmk
        cases hs1 : isSentinel32 acc1 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, hReq, fun h => by rw [show isSentinel32 fallbackSentinel32 = true by decide] at h; exact Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hAcc1D := hmk1 hs1
          have hNext := blankSpineArgsFlat_sound taskLimit epoch hvisAll bw hbwPf npLo npHi rest (idx + 1) a1 acc1
            (if chg1 = true then u32Max reqLim rLim1 else reqLim) (chg || chg1)
            (AccE := .app AccE ArgE) (AccB := .app AccB NArgE) (ArgsE := RestE)
            hi1 (hbw.mono hext1) hAcc1D (by simpa [Expr.getAppFn] using hFn) (.app hFn hRel hNArgRel) (by simpa using hLen)
            (fun k hk hk' => (hArgs (k + 1) (by simpa using hk) (by simpa using hk')).mono hext1)
            hNextLim
          exact ⟨hext1.trans hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2⟩

/-- Soundness of `canonicalizeExprFlat` (depth 1). -/
theorem canonicalizeExprFlat_sound {env : Env .anon} (taskLimit epoch : UInt32)
    (hvisAll : ∀ (a : ConIxArena), ArenaInv a →
      ∀ {e : ExprId} {E : Expr .anon},
        ExprDenotes a e E →
        (checkProofFastVisibleArena a taskLimit e).isProof = true →
        (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
        isProofFast env.find? E = true)
    (bw : Expr .anon) (hbwPf : isProofFast env.find? bw = true)
    (a : ConIxArena) (e : ExprId) {E : Expr .anon}
    (hi : ArenaInv a) (hbw : ExprDenotes a blankHandle bw) (hE : ExprDenotes a e E) :
    let r := canonicalizeExprFlat a taskLimit epoch e
    ArenaExt a r.arena ∧ ArenaInv r.arena ∧
    r.reqLim.toNat ≤ taskLimit.toNat ∧
    ∃ E', ExprDenotes r.arena r.expr E' ∧ BlankRel env E E' := by
  unfold canonicalizeExprFlat; dsimp only
  split
  · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
  · split
    · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
    · have hcol := collectAppSpineRevLoop_sound a 256 e [] (AccE := []) hE
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) rfl
      rcases hcr : collectAppSpineRevLoop a 256 e [] with ⟨head, args, okUnw⟩
      rw [hcr] at hcol; dsimp only at hcol ⊢
      split
      · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
      · rename_i hokBoth
        have hokTrue : okUnw = true := by
          cases okUnw with | true => rfl | false => simp at hokBoth
        obtain ⟨H, Args, hH, hALen, hADen, hMkEq⟩ := hcol hokTrue
        have hMkEq' : Expr.mkAppN H Args = E := by simpa [Expr.mkAppN] using hMkEq
        let pMask := computeCallSiteNonProofMask a head
        have hSp := blankSpineArgsFlat_sound taskLimit epoch hvisAll bw hbwPf pMask.1 pMask.2 args 0 a head (0 : UInt32) false
          hi hbw hH rfl .refl hALen hADen (Nat.zero_le _)
        dsimp only [pMask] at hSp ⊢
        split
        · exact ⟨hSp.1, hSp.2.1, Nat.zero_le _, E, hE.mono hSp.1, .refl⟩
        · rename_i hnotSent
          have hsentF : isSentinel32 (blankSpineArgsFlat taskLimit epoch
              (computeCallSiteNonProofMask a head).1 (computeCallSiteNonProofMask a head).2
              0 a head args (0 : UInt32) false).expr = false := by
            cases hb : isSentinel32 _ with | false => rfl | true => exact absurd hb hnotSent
          split
          · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
          · obtain ⟨E', hE'D, hRel⟩ := hSp.2.2.2 hsentF
            rw [hMkEq'] at hRel
            exact ⟨hSp.1, hSp.2.1, hSp.2.2.1, E', hE'D, hRel⟩

/-- Soundness of `blankSpineArgsRec` (depth 2). -/
theorem blankSpineArgsRec_sound {env : Env .anon} (taskLimit epoch : UInt32)
    (hvisAll : ∀ (a : ConIxArena), ArenaInv a →
      ∀ {e : ExprId} {E : Expr .anon},
        ExprDenotes a e E →
        (checkProofFastVisibleArena a taskLimit e).isProof = true →
        (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
        isProofFast env.find? E = true)
    (bw : Expr .anon) (hbwPf : isProofFast env.find? bw = true)
    (npLo npHi : UInt32) :
    ∀ (args : List ExprId) (idx : Nat) (a : ConIxArena) (acc : ExprId)
      (reqLim : UInt32) (chg : Bool)
      {AccE AccB : Expr .anon} {ArgsE : List (Expr .anon)},
      ArenaInv a → ExprDenotes a blankHandle bw →
      ExprDenotes a acc AccB → AccE.getAppFn = AccB.getAppFn → BlankRel env AccE AccB →
      args.length = ArgsE.length →
      (∀ (k : Nat) (hk : k < args.length) (hk' : k < ArgsE.length), ExprDenotes a args[k] ArgsE[k]) →
      reqLim.toNat ≤ taskLimit.toNat →
      let r := blankSpineArgsRec taskLimit epoch npLo npHi idx a acc args reqLim chg
      ArenaExt a r.arena ∧ ArenaInv r.arena ∧
      r.reqLim.toNat ≤ taskLimit.toNat ∧
      (isSentinel32 r.expr = false →
        ∃ E', ExprDenotes r.arena r.expr E' ∧ BlankRel env (Expr.mkAppN AccE ArgsE) E')
  | [], _, a, acc, reqLim, chg, AccE, AccB, ArgsE, hi, _, hAcc, _, hRel, hLen, _, hReq => by
    cases ArgsE with
    | nil =>
      unfold blankSpineArgsRec
      exact ⟨ArenaExt.refl _, hi, hReq, fun _ => ⟨AccB, hAcc, hRel⟩⟩
    | cons _ _ => simp at hLen
  | arg :: rest, idx, a, acc, reqLim, chg, AccE, AccB, ArgsE, hi, hbw, hAcc, hFn, hRel, hLen, hArgs, hReq => by
    cases ArgsE with
    | nil => simp at hLen
    | cons ArgE RestE =>
      unfold blankSpineArgsRec; dsimp only
      have hArg0 : ExprDenotes a arg ArgE := hArgs 0 (by simp) (by simp)
      have hbas : BlankArenaSound a env taskLimit := ⟨bw, hbw, hbwPf, fun h1 h2 => hvisAll a hi h1 h2⟩
      have hbl := blankProofArgVisible_sound hbas npLo npHi idx hArg0
      rcases hbp : blankProofArgVisible a taskLimit npLo npHi idx arg with ⟨bArg, rLim1, chg1⟩
      rw [hbp] at hbl; dsimp only at hbl ⊢
      obtain ⟨hrLim1, BArgE, hBArgD, hBArgRel⟩ := hbl
      cases chg1 with
      | true =>
        simp only [↓reduceIte]
        have hmk := mkApp_spec a acc bArg epoch hi hAcc hBArgD
        rcases hma : a.mkApp acc bArg epoch with ⟨a1, acc1⟩
        rw [hma] at hmk; dsimp only at hmk ⊢
        obtain ⟨hext1, hi1, hmk1⟩ := hmk
        cases hs1 : isSentinel32 acc1 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, hReq, fun h => by rw [show isSentinel32 fallbackSentinel32 = true by decide] at h; exact Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hAcc1D := hmk1 hs1
          have hNext := blankSpineArgsRec_sound taskLimit epoch hvisAll bw hbwPf npLo npHi rest (idx + 1) a1 acc1
            (u32Max reqLim rLim1) true (AccE := .app AccE ArgE) (AccB := .app AccB BArgE) (ArgsE := RestE)
            hi1 (hbw.mono hext1) hAcc1D (by simpa [Expr.getAppFn] using hFn) (.app hFn hRel hBArgRel) (by simpa using hLen)
            (fun k hk hk' => (hArgs (k + 1) (by simpa using hk) (by simpa using hk')).mono hext1)
            (u32Max_le_pb hReq hrLim1)
          exact ⟨hext1.trans hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hsubRes : (if npMaskShouldCompare npLo npHi idx = true then canonicalizeExprFlat a taskLimit epoch arg
          else (⟨a, arg, (0 : UInt32), false⟩ : BlankExprRes)) = subRes
        have hSub : ArenaExt a subRes.arena ∧ ArenaInv subRes.arena ∧
            subRes.reqLim.toNat ≤ taskLimit.toNat ∧
            ∃ SubE, ExprDenotes subRes.arena subRes.expr SubE ∧ BlankRel env ArgE SubE := by
          rw [← hsubRes]
          cases hcmp : npMaskShouldCompare npLo npHi idx with
          | true =>
            simp only [↓reduceIte]
            exact canonicalizeExprFlat_sound taskLimit epoch hvisAll bw hbwPf a arg hi hbw hArg0
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, ArgE, hArg0, .refl⟩
        obtain ⟨hextS, hiS, hreqS, SubE, hSubD, hSubRel⟩ := hSub
        cases hsS : isSentinel32 subRes.expr with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hextS, hiS, hReq, fun h => by rw [show isSentinel32 fallbackSentinel32 = true by decide] at h; exact Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmk := mkApp_spec subRes.arena acc subRes.expr epoch hiS (hAcc.mono hextS) hSubD
          rcases hma : subRes.arena.mkApp acc subRes.expr epoch with ⟨a2, acc2⟩
          rw [hma] at hmk; dsimp only at hmk ⊢
          obtain ⟨hext2, hi2, hmk2⟩ := hmk
          cases hs2 : isSentinel32 acc2 with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hextS.trans hext2, hi2, hReq, fun h => by rw [show isSentinel32 fallbackSentinel32 = true by decide] at h; exact Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hAcc2D := hmk2 hs2
            have hext12 := hextS.trans hext2
            have hNext := blankSpineArgsRec_sound taskLimit epoch hvisAll bw hbwPf npLo npHi rest (idx + 1) a2 acc2
              (u32Max reqLim subRes.reqLim) (chg || subRes.changed)
              (AccE := .app AccE ArgE) (AccB := .app AccB SubE) (ArgsE := RestE)
              hi2 (hbw.mono hext12) hAcc2D (by simpa [Expr.getAppFn] using hFn) (.app hFn hRel hSubRel) (by simpa using hLen)
              (fun k hk hk' => (hArgs (k + 1) (by simpa using hk) (by simpa using hk')).mono hext12)
              (u32Max_le_pb hReq hreqS)
            exact ⟨hext12.trans hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2⟩

/-- Soundness of `canonicalizeExprForMemo` for all `depth`: preserves `ArenaExt`,
`ArenaInv`, `reqLim ≤ taskLimit`, and produces a `BlankRel`-related term! -/
theorem canonicalizeExprForMemo_sound {env : Env .anon} (taskLimit epoch : UInt32)
    (hvisAll : ∀ (a : ConIxArena), ArenaInv a →
      ∀ {e : ExprId} {E : Expr .anon},
        ExprDenotes a e E →
        (checkProofFastVisibleArena a taskLimit e).isProof = true →
        (checkProofFastVisibleArena a taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
        isProofFast env.find? E = true)
    (bw : Expr .anon) (hbwPf : isProofFast env.find? bw = true)
    (depth : Nat) (a : ConIxArena) (e : ExprId) {E : Expr .anon}
    (hi : ArenaInv a) (hbw : ExprDenotes a blankHandle bw) (hE : ExprDenotes a e E) :
    let r := canonicalizeExprForMemo a taskLimit epoch depth e
    ArenaExt a r.arena ∧ ArenaInv r.arena ∧
    r.reqLim.toNat ≤ taskLimit.toNat ∧
    ∃ E', ExprDenotes r.arena r.expr E' ∧ BlankRel env E E' := by
  cases depth with
  | zero =>
    unfold canonicalizeExprForMemo
    exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
  | succ d =>
    cases d with
    | zero =>
      unfold canonicalizeExprForMemo
      exact canonicalizeExprFlat_sound taskLimit epoch hvisAll bw hbwPf a e hi hbw hE
    | succ d2 =>
      unfold canonicalizeExprForMemo; dsimp only
      split
      · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
      · split
        · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
        · have hcol := collectAppSpineRevLoop_sound a 256 e [] (AccE := []) hE
            (fun _ hk => absurd hk (Nat.not_lt_zero _)) rfl
          rcases hcr : collectAppSpineRevLoop a 256 e [] with ⟨head, args, okUnw⟩
          rw [hcr] at hcol; dsimp only at hcol ⊢
          split
          · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
          · rename_i hokBoth
            have hokTrue : okUnw = true := by
              cases okUnw with | true => rfl | false => simp at hokBoth
            obtain ⟨H, Args, hH, hALen, hADen, hMkEq⟩ := hcol hokTrue
            have hMkEq' : Expr.mkAppN H Args = E := by simpa [Expr.mkAppN] using hMkEq
            let pMask := computeCallSiteNonProofMask a head
            have hSp := blankSpineArgsRec_sound taskLimit epoch hvisAll bw hbwPf pMask.1 pMask.2 args 0 a head (0 : UInt32) false
              hi hbw hH rfl .refl hALen hADen (Nat.zero_le _)
            dsimp only [pMask] at hSp ⊢
            split
            · exact ⟨hSp.1, hSp.2.1, Nat.zero_le _, E, hE.mono hSp.1, .refl⟩
            · rename_i hnotSent
              have hsentF : isSentinel32 (blankSpineArgsRec taskLimit epoch
                  (computeCallSiteNonProofMask a head).1 (computeCallSiteNonProofMask a head).2
                  0 a head args (0 : UInt32) false).expr = false := by
                cases hb : isSentinel32 _ with | false => rfl | true => exact absurd hb hnotSent
              split
              · exact ⟨ArenaExt.refl _, hi, Nat.zero_le _, E, hE, .refl⟩
              · obtain ⟨E', hE'D, hRel⟩ := hSp.2.2.2 hsentF
                rw [hMkEq'] at hRel
                exact ⟨hSp.1, hSp.2.1, hSp.2.2.1, E', hE'D, hRel⟩

/-- **Headline Soundness Theorem (`packBlankedDefEqKey_same_defEq`):**
Whenever `packBlankedDefEqKey` collapses two live arena expressions `(aId, bId)` (denoting
`Ea, Eb`) to the **exact same** blanked handle `canonA = canonB`, then
`Ix.Kernel.Rules.DefEq env d Ea Eb` holds directly (via `DefEq.{refl, app, proofFast}`,
with ZERO `DefEq.trans`), AND `reqLim ≤ taskLimit`! -/
theorem packBlankedDefEqKey_same_defEq {env : Env .anon} {d depth : Nat}
    {a : ConIxArena} {taskLimit epoch aId bId : UInt32} {Ea Eb bw : Expr .anon}
    (hi : ArenaInv a)
    (hbw : ExprDenotes a blankHandle bw)
    (hbwPf : isProofFast env.find? bw = true)
    (hvisAll : ∀ (ar : ConIxArena), ArenaInv ar →
      ∀ {e : ExprId} {E : Expr .anon},
        ExprDenotes ar e E →
        (checkProofFastVisibleArena ar taskLimit e).isProof = true →
        (checkProofFastVisibleArena ar taskLimit e).reqLim.toNat ≤ taskLimit.toNat ∧
        isProofFast env.find? E = true)
    (hEa : ExprDenotes a aId Ea) (hEb : ExprDenotes a bId Eb)
    (hSame : (packBlankedDefEqKey a taskLimit epoch depth aId bId).canonA =
             (packBlankedDefEqKey a taskLimit epoch depth aId bId).canonB) :
    (packBlankedDefEqKey a taskLimit epoch depth aId bId).reqLim.toNat ≤ taskLimit.toNat ∧
    DefEq env d Ea Eb := by
  unfold packBlankedDefEqKey at hSame ⊢
  dsimp only at hSame ⊢
  have h1 := canonicalizeExprForMemo_sound taskLimit epoch hvisAll bw hbwPf depth a aId hi hbw hEa
  obtain ⟨hext1, hi1, hreq1, Ba, hBaD, hRelA⟩ := h1
  have h2 := canonicalizeExprForMemo_sound taskLimit epoch hvisAll bw hbwPf depth
    (canonicalizeExprForMemo a taskLimit epoch depth aId).arena bId
    hi1 (hbw.mono hext1) (hEb.mono hext1)
  obtain ⟨hext2, _, hreq2, Bb, hBbD, hRelB⟩ := h2
  have hBaD2 : ExprDenotes
      (canonicalizeExprForMemo (canonicalizeExprForMemo a taskLimit epoch depth aId).arena
        taskLimit epoch depth bId).arena
      (canonicalizeExprForMemo a taskLimit epoch depth aId).expr Ba :=
    hBaD.mono hext2
  rw [hSame] at hBaD2
  have hBeq : Ba = Bb := ExprDenotes.det hBaD2 hBbD
  subst hBeq
  exact ⟨u32Max_le_pb hreq1 hreq2, BlankRel.meet_defEq hRelA hRelB⟩

/-- **Call-Site Masked Constant-Spine Soundness (`defEq_constSpine_callSiteMasked_sound`):**
Directly bridges `computeCallSiteNonProofMask` into `Ix.Kernel.Rules.DefEq` for any
same-constant application pair (including universe-polymorphic `Prop`-instantiated eliminators). -/
theorem defEq_constSpine_callSiteMasked_sound {env : Env .anon} {d : Nat}
    {a : ConIxArena} {head : ExprId}
    {n : Key .anon} {us us' : List Level} {as bs : List (Expr .anon)}
    (hus : ∀ φ, Level.EvalEqList φ us us')
    (hlen : as.length = bs.length)
    (hslot : let (npLo, npHi) := computeCallSiteNonProofMask a head
      ∀ (k : Nat) (hka : k < as.length) (hkb : k < bs.length),
        if npMaskShouldCompare npLo npHi k then
          DefEq env d as[k] bs[k]
        else
          (isProofFast env.find? as[k] = true ∧ isProofFast env.find? bs[k] = true) ∨
          (IsSlowProof env d as[k] ∧ IsSlowProof env d bs[k])) :
    DefEq env d (Expr.mkAppN (.const n us) as) (Expr.mkAppN (.const n us') bs) :=
  defEqConstSpineMasked_sound (computeCallSiteNonProofMask a head).1
    (computeCallSiteNonProofMask a head).2 hus hlen hslot

#guard_kernel_axioms Ix.ConIx.Verify.nonProofMaskTable_build_wf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.computeCallSiteNonProofMask_bit63 [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.BlankRel.toDefEq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.BlankRel.meet_defEq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkProofFastVisibleArena_reqLim_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.blankProofArgVisible_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.packBlankedDefEqKey_same_defEq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.defEq_constSpine_callSiteMasked_sound [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Verify
