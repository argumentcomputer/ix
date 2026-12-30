module

public import IxCK.ConIx.Verify.FastSoundBase
import all IxCK.Kernel.PropWhen
import all IxCK.Kernel.Verify.Level

public section

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable (OccFVarExpr renFVarExpr)
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor strLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy typeSortPW
  natName natZeroName natSuccName natAddName stringName stringOfListName
  listNilName listConsName charName charOfNatName punitName)
open Ix.Kernel.Rules (Grade FireSem Annot Infer Red DefEq Certs DefEqList
  natAddTyOk natOffsetOf natOffsetAdd natOffsetStep)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 5. 17-Way Mutual Soundness of `ConIx.Fast` (`whnfKhm`, `inferKhm`, `defEqKhm`, …) -/

/-! ### 5.1 `Nat.brecOn` Equation Splitting, `invCanonShift`, Postconditions, & `FastMutualIH` -/

private theorem pprod_fst_mk_fs {α β : Sort _} (a : α) (b : β) : (PProd.mk a b).1 = a := rfl
private theorem pprod_snd_mk_fs {α β : Sort _} (a : α) (b : β) : (PProd.mk a b).2 = b := rfl
private theorem nat_casesOn_zero_fs {motive : Nat → Sort _} (z : motive 0) (s : ∀ n, motive (n + 1)) :
    Nat.casesOn (motive := motive) 0 z s = z := rfl

private theorem brec_zero_gen_fs {motive : Nat → Sort _}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) :
    @Nat.brecOn motive 0 F = F 0 PUnit.unit := rfl

private theorem brec_succ_gen_fs {motive : Nat → Sort _}
    (F : (n : Nat) → Nat.below (motive := motive) n → motive n) (n : Nat) :
    ∃ rest,
      @Nat.brecOn motive (n + 1) F =
        F (n + 1) ⟨@Nat.brecOn motive n F, rest⟩ :=
  ⟨_, rfl⟩

private theorem pprod4_inj_fs {T1 T2 T3 T4 R : Sort _}
    {a1 b1 : T1} {a2 b2 : T2} {a3 b3 : T3} {a4 b4 : T4} {r1 r2 : R}
    (h : (⟨a1, ⟨a2, ⟨a3, ⟨a4, r1⟩⟩⟩⟩ : PProd T1 (PProd T2 (PProd T3 (PProd T4 R)))) =
         ⟨b1, ⟨b2, ⟨b3, ⟨b4, r2⟩⟩⟩⟩) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ r1 = r2 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem pprod4_eta_fs {T1 T2 T3 T4 R : Sort _}
    (p : PProd T1 (PProd T2 (PProd T3 (PProd T4 R))))
    {r' : R} (hr : p.2.2.2.2 = r') :
    p = ⟨p.1, ⟨p.2.1, ⟨p.2.2.1, ⟨p.2.2.2.1, r'⟩⟩⟩⟩ := by
  rcases p with ⟨a1, a2, a3, a4, r⟩
  cases hr
  rfl

abbrev FastBrecM : Nat → Type := fun _ =>
  PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → ConIxWorker × ExprId)
  (PProd (Bool → ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId)
  (PProd (ConIxWorker → ExprId → ConIxWorker × LevelId)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → ExprId → UInt32 → UInt32 → UInt32 → ExprId → Bool → ConIxWorker × ExprId)
  (PProd (ConIxWorker → ExprId → ConIxWorker × Bool)
  (PProd (ConIxWorker → ExprId → ExprId → ConIxWorker × UInt32)
  (PProd (ConIxWorker → UInt32 → UInt32 → UInt32 → UInt32 → Nat → Nat → ConIxWorker × UInt32)
   (ConIxWorker → ExprId → ExprId → ConIxWorker × ExprId × ExprId × Bool))))))))))))))))

private noncomputable abbrev fastBrecF :
    (n : Nat) → Nat.below (motive := FastBrecM) n → FastBrecM n := fun n x =>
  ⟨whnfKhm._f n x, ⟨whnfResumeLoop._f n x, ⟨checkArgSlicesDefEq._f n x,
    ⟨defEqKhm._f n x, ⟨defEqCoreKhm._f n x, ⟨defEqStuckKhm._f n x,
    ⟨tryFunEtaKhm._f n x, ⟨inferKhm._f n x, ⟨inferCoreKhm._f n x,
    ⟨inferSpineWalkKhm._f n x, ⟨ensureSortKhm._f n x, ⟨tryProofIrrelOrUnitKhm._f n x,
    ⟨checkTelescopeCertsKhm._f n x, ⟨isProofSlowKhm._f n x, ⟨trySameConstSpineKhm._f n x,
    ⟨defEqConstSpineMaskedLoop._f n x, defEqLazyDeltaKhm._f n x⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem fastBrecTuple_eq (fuel : Nat) :
    @Nat.brecOn FastBrecM fuel fastBrecF =
      ⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
        ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
        ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
        ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
        ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
        ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
        ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := by
  have h := pprod4_eta_fs (@Nat.brecOn FastBrecM fuel fastBrecF)
    (pprod4_eta_fs _ (pprod4_eta_fs _ (pprod4_eta_fs _ rfl)))
  delta whnfKhm whnfResumeLoop checkArgSlicesDefEq defEqKhm defEqCoreKhm defEqStuckKhm
        tryFunEtaKhm inferKhm inferCoreKhm inferSpineWalkKhm ensureSortKhm
        tryProofIrrelOrUnitKhm checkTelescopeCertsKhm isProofSlowKhm trySameConstSpineKhm
        defEqConstSpineMaskedLoop defEqLazyDeltaKhm
  exact h

theorem unfold_brec_step_fs {M : Nat → Type} {R : Type} {P : R → Prop}
    (f : (m : Nat) → Nat.below (motive := M) m → R)
    {fuel : Nat} {b : Nat.below (motive := M) (fuel + 1)}
    (h : ∀ (m : Nat) (bm : Nat.below (motive := M) m),
      m = fuel + 1 → HEq bm b → P (f m bm)) :
    P (f (fuel + 1) b) :=
  h (fuel + 1) b rfl HEq.rfl

theorem whnfKhm_match3_elim_fs {M : Nat → Type} {R : Type} {P : R → Prop}
    (m : Nat) {b : Nat.below (motive := M) m}
    {z : Unit → Nat.below (motive := M) 0 → R}
    {s : ∀ k, Nat.below (motive := M) k.succ → R}
    (h : ∀ n (b' : Nat.below (motive := M) (n + 1)), m = n + 1 → HEq b' b → P (s n b'))
    (hz : m ≠ 0) :
    P (ConIxWorker.runWmRunLoopGo.match_1 (fun k => Nat.below (motive := M) k → R) m z s b) := by
  cases m with
  | zero => exact absurd rfl hz
  | succ n => exact h n b rfl HEq.rfl

private theorem fastBrec_all_zero :
    (whnfKhm 0 = whnfKhm._f 0 PUnit.unit) ∧
    (whnfResumeLoop 0 = whnfResumeLoop._f 0 PUnit.unit) ∧
    (checkArgSlicesDefEq 0 = checkArgSlicesDefEq._f 0 PUnit.unit) ∧
    (defEqKhm 0 = defEqKhm._f 0 PUnit.unit) ∧
    (defEqCoreKhm 0 = defEqCoreKhm._f 0 PUnit.unit) ∧
    (defEqStuckKhm 0 = defEqStuckKhm._f 0 PUnit.unit) ∧
    (tryFunEtaKhm 0 = tryFunEtaKhm._f 0 PUnit.unit) ∧
    (inferKhm 0 = inferKhm._f 0 PUnit.unit) ∧
    (inferCoreKhm 0 = inferCoreKhm._f 0 PUnit.unit) ∧
    (inferSpineWalkKhm 0 = inferSpineWalkKhm._f 0 PUnit.unit) ∧
    (ensureSortKhm 0 = ensureSortKhm._f 0 PUnit.unit) ∧
    (tryProofIrrelOrUnitKhm 0 = tryProofIrrelOrUnitKhm._f 0 PUnit.unit) ∧
    (isProofSlowKhm 0 = isProofSlowKhm._f 0 PUnit.unit) ∧
    (trySameConstSpineKhm 0 = trySameConstSpineKhm._f 0 PUnit.unit) ∧
    (defEqConstSpineMaskedLoop 0 = defEqConstSpineMaskedLoop._f 0 PUnit.unit) ∧
    (defEqLazyDeltaKhm 0 = defEqLazyDeltaKhm._f 0 PUnit.unit) ∧
    ((fun w ty ab ac k lo lic => checkTelescopeCertsKhm 0 w ty ab ac k lo lic) =
      checkTelescopeCertsKhm._f 0 PUnit.unit) := by
  have h1 := brec_zero_gen_fs (motive := FastBrecM) fastBrecF
  rw [fastBrecTuple_eq 0] at h1
  have h1' := pprod4_inj_fs h1
  have h2' := pprod4_inj_fs h1'.2.2.2.2
  have h3' := pprod4_inj_fs h2'.2.2.2.2
  have h4' := pprod4_inj_fs h3'.2.2.2.2
  exact ⟨h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1,
         h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1,
         h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2.1,
         h4'.2.1, h4'.2.2.1, h4'.2.2.2.1, h4'.2.2.2.2, h4'.1⟩

theorem fastBrec_all_eqs (fuel : Nat) :
    ∃ rest : Nat.below (motive := FastBrecM) fuel,
      let prev : Nat.below (motive := FastBrecM) (fuel + 1) :=
        ⟨⟨whnfKhm fuel, ⟨whnfResumeLoop fuel, ⟨checkArgSlicesDefEq fuel,
          ⟨defEqKhm fuel, ⟨defEqCoreKhm fuel, ⟨defEqStuckKhm fuel,
          ⟨tryFunEtaKhm fuel, ⟨inferKhm fuel, ⟨inferCoreKhm fuel,
          ⟨inferSpineWalkKhm fuel, ⟨ensureSortKhm fuel, ⟨tryProofIrrelOrUnitKhm fuel,
          ⟨fun w ty ab ac k lo lic => checkTelescopeCertsKhm fuel w ty ab ac k lo lic,
          ⟨isProofSlowKhm fuel, ⟨trySameConstSpineKhm fuel,
          ⟨defEqConstSpineMaskedLoop fuel, defEqLazyDeltaKhm fuel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, rest⟩
      (whnfKhm (fuel + 1) = whnfKhm._f (fuel + 1) prev) ∧
      (whnfResumeLoop (fuel + 1) = whnfResumeLoop._f (fuel + 1) prev) ∧
      (checkArgSlicesDefEq (fuel + 1) = checkArgSlicesDefEq._f (fuel + 1) prev) ∧
      (defEqKhm (fuel + 1) = defEqKhm._f (fuel + 1) prev) ∧
      (defEqCoreKhm (fuel + 1) = defEqCoreKhm._f (fuel + 1) prev) ∧
      (defEqStuckKhm (fuel + 1) = defEqStuckKhm._f (fuel + 1) prev) ∧
      (tryFunEtaKhm (fuel + 1) = tryFunEtaKhm._f (fuel + 1) prev) ∧
      (inferKhm (fuel + 1) = inferKhm._f (fuel + 1) prev) ∧
      (inferCoreKhm (fuel + 1) = inferCoreKhm._f (fuel + 1) prev) ∧
      (inferSpineWalkKhm (fuel + 1) = inferSpineWalkKhm._f (fuel + 1) prev) ∧
      (ensureSortKhm (fuel + 1) = ensureSortKhm._f (fuel + 1) prev) ∧
      (tryProofIrrelOrUnitKhm (fuel + 1) = tryProofIrrelOrUnitKhm._f (fuel + 1) prev) ∧
      (isProofSlowKhm (fuel + 1) = isProofSlowKhm._f (fuel + 1) prev) ∧
      (trySameConstSpineKhm (fuel + 1) = trySameConstSpineKhm._f (fuel + 1) prev) ∧
      (defEqConstSpineMaskedLoop (fuel + 1) = defEqConstSpineMaskedLoop._f (fuel + 1) prev) ∧
      (defEqLazyDeltaKhm (fuel + 1) = defEqLazyDeltaKhm._f (fuel + 1) prev) ∧
      ((fun w ty ab ac k lo lic => checkTelescopeCertsKhm (fuel + 1) w ty ab ac k lo lic) =
        checkTelescopeCertsKhm._f (fuel + 1) prev) := by
  obtain ⟨rest, h1⟩ := brec_succ_gen_fs (motive := FastBrecM) fastBrecF fuel
  rw [fastBrecTuple_eq (fuel + 1), fastBrecTuple_eq fuel] at h1
  have h1' := pprod4_inj_fs h1
  have h2' := pprod4_inj_fs h1'.2.2.2.2
  have h3' := pprod4_inj_fs h2'.2.2.2.2
  have h4' := pprod4_inj_fs h3'.2.2.2.2
  exact ⟨rest, h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1,
               h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2.1,
               h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2.1,
               h4'.2.1, h4'.2.2.1, h4'.2.2.2.1, h4'.2.2.2.2, h4'.1⟩

/-- Inverse canonical shift mapping canonical depths `[0, activeDepth)` back to raw `fvarId`s `< nextFVarId`. -/
private def invCanonShift (t : ScopedFVarTable) (k : Nat) : Nat :=
  if k < t.activeDepth.toNat then (t.activeStack[k]!).toNat
  else (k - t.activeDepth.toNat) + t.nextFVarId.toNat

private theorem invCanonShift_partialShift {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) :
    PartialShift (· < t.activeDepth.toNat) (invCanonShift t) t.activeDepth.toNat t.nextFVarId.toNat where
  domLt := fun _ hk => hk
  below := fun k hk => by
    unfold invCanonShift; simp only [hk, ↓reduceIte]
    exact (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2
  above := fun k hk => by
    unfold invCanonShift; simp only [show ¬ (k < t.activeDepth.toNat) by omega, ↓reduceIte]

private theorem renFV_comp_fs (ρ₁ ρ₂ : Nat → Nat) :
    ∀ e : Expr .anon, (e.renFV ρ₂).renFV ρ₁ = e.renFV (fun i => ρ₁ (ρ₂ i))
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty]
  | .app f a => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ f, renFV_comp_fs ρ₁ ρ₂ a]
  | .lam ty b _ => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ b]
  | .forallE ty b _ => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ b]
  | .letE ty v b _ => by
    simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ ty, renFV_comp_fs ρ₁ ρ₂ v, renFV_comp_fs ρ₁ ρ₂ b]
  | .proj _ _ s => by simp only [Expr.renFV, renFV_comp_fs ρ₁ ρ₂ s]

private theorem renFV_invCanonShift_renCanon {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) {E : Expr .anon} (hE : ActiveExpr t E) :
    (renCanon t E).renFV (invCanonShift t) = zeta E := by
  unfold renCanon; rw [renFVarExpr_eq_renFV, renFV_comp_fs]
  conv => rhs; rw [← Expr.renFV_of_id (ρ := id) (fun _ => rfl) (zeta E)]
  refine renFV_congr_occ (fun v hv => ?_)
  rcases fVarsOrdered_to_fVarsIn (fVarsOrdered_zeta hE) v hv with ⟨m, hm, rfl⟩
  dsimp only [id, invCanonShift]
  rw [canonDepth_active hsv hac m hm]
  simp only [hm, ↓reduceIte]

private theorem khmInfer_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {g : Grade} {E T : Expr .anon} (hE : ActiveExpr t E)
    (hInf : KhmInfer env g t.activeDepth.toNat (renCanon t E) T) :
    KhmInfer env g t.nextFVarId.toNat (zeta E) (T.renFV (invCanonShift t)) := by
  have h1 := khmInfer_renFV_shift (EnvExt.refl _) hsc hInf (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hE)
  rwa [renFV_invCanonShift_renCanon hsv hac hE] at h1

private theorem khmDefEq_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {A B : Expr .anon} (hA : ActiveExpr t A) (hB : ActiveExpr t B)
    (hDE : KhmDefEq env t.activeDepth.toNat (renCanon t A) (renCanon t B)) :
    KhmDefEq env t.nextFVarId.toNat (zeta A) (zeta B) := by
  have h1 := khmDefEq_renFV_shift (EnvExt.refl _) hsc hDE (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hA) (activeExpr_renCanon_ordered hsv hac hB)
  rwa [renFV_invCanonShift_renCanon hsv hac hA, renFV_invCanonShift_renCanon hsv hac hB] at h1

private theorem khmDefEq_from_canon_left {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {T B : Expr .anon} (hT : FVarsOrdered (· < t.activeDepth.toNat) T) (hB : ActiveExpr t B)
    (hDE : KhmDefEq env t.activeDepth.toNat T (renCanon t B)) :
    KhmDefEq env t.nextFVarId.toNat (T.renFV (invCanonShift t)) (zeta B) := by
  have h1 := khmDefEq_renFV_shift (EnvExt.refl _) hsc hDE (invCanonShift_partialShift hsv)
    hT (activeExpr_renCanon_ordered hsv hac hB)
  rwa [renFV_invCanonShift_renCanon hsv hac hB] at h1

private theorem khmCerts_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {lic : Bool} {Ty : Expr .anon} {args : List (Expr .anon)}
    (hTy : ActiveExpr t Ty) (hArgs : ∀ a ∈ args, ActiveExpr t a)
    (hC : KhmCerts env t.activeDepth.toNat lic (renCanon t Ty) (args.map (renCanon t))) :
    KhmCerts env t.nextFVarId.toNat lic (zeta Ty) (args.map zeta) := by
  have h1 := khmCerts_renFV_shift (EnvExt.refl _) hsc hC (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hTy)
    (fun a ha => by rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (hArgs x hx))
  rw [renFV_invCanonShift_renCanon hsv hac hTy, List.map_map] at h1
  have hmap : args.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = args.map zeta :=
    List.map_congr_left (fun a ha => renFV_invCanonShift_renCanon hsv hac (hArgs a ha))
  rwa [hmap] at h1

private theorem khmDefEqList_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {as bs : List (Expr .anon)}
    (has : ∀ a ∈ as, ActiveExpr t a) (hbs : ∀ b ∈ bs, ActiveExpr t b)
    (hL : KhmDefEqList env t.activeDepth.toNat (as.map (renCanon t)) (bs.map (renCanon t))) :
    KhmDefEqList env t.nextFVarId.toNat (as.map zeta) (bs.map zeta) := by
  have h1 := khmDefEqList_renFV_shift (EnvExt.refl _) hsc hL (invCanonShift_partialShift hsv)
    (fun a ha => by rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (has x hx))
    (fun b hb => by rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩; exact activeExpr_renCanon_ordered hsv hac (hbs x hx))
  rw [List.map_map, List.map_map] at h1
  have hma : as.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = as.map zeta :=
    List.map_congr_left (fun a ha => renFV_invCanonShift_renCanon hsv hac (has a ha))
  have hmb : bs.map (Expr.renFV (invCanonShift t) ∘ renCanon t) = bs.map zeta :=
    List.map_congr_left (fun b hb => renFV_invCanonShift_renCanon hsv hac (hbs b hb))
  rwa [hma, hmb] at h1

private theorem khmRedLE_from_canon {env : Env .anon} (hsc : StoreClosed env)
    {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t)
    {A B : Expr .anon} (hA : ActiveExpr t A) (hB : ActiveExpr t B)
    {d : Nat} (hd : t.nextFVarId.toNat ≤ d)
    (hred : KhmRedLE_C env t.activeDepth.toNat (renCanon t A) (renCanon t B)) :
    KhmRedLE env d A B := by
  obtain ⟨K, hK, hKle⟩ := hred
  have h1 := khmRed_renFV_shift (EnvExt.refl _) hsc hK (invCanonShift_partialShift hsv)
    (activeExpr_renCanon_ordered hsv hac hA)
  rw [renFV_invCanonShift_renCanon hsv hac hA] at h1
  have h2 := (khmRed_lower_lift (EnvExt.refl _) hsc (Nat.le_refl _) hd
    (fVarsOrdered_mono (fun _ hv => (activeSet_lt_nextFVarId hsv hv).2) (fVarsOrdered_zeta hA)) h1).2
  have hle : LevelEquivExpr (K.renFV (invCanonShift t)) (zeta B) := by
    have h := LevelEquivExpr.renFV (invCanonShift t) hKle
    rwa [renFV_invCanonShift_renCanon hsv hac hB] at h
  exact ⟨K.renFV (invCanonShift t), h2, hle⟩

private theorem WorkerPostBase.activeExpr_iff {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (h : WorkerPostBase envAt w w') (E : Expr .anon) :
    ActiveExpr w'.fvars E ↔ ActiveExpr w.fvars E :=
  h.fvarSame.activeExpr_iff E

private theorem WorkerPostBase.renCanon_eq {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (hw : WorkerInv envAt w) (h : WorkerPostBase envAt w w') {E : Expr .anon}
    (hE : ActiveExpr w.fvars E) :
    renCanon w'.fvars E = renCanon w.fvars E :=
  renCanon_sameActive hw.fvarValid (h.epEq ▸ h.inv'.fvarValid) h.fvarSame hE

private theorem WorkerPostBase.activeDepth_eq {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    (h : WorkerPostBase envAt w w') : w'.fvars.activeDepth = w.fvars.activeDepth :=
  h.fvarSame.activeDepth_eq

private theorem WorkerInv.ofWmLvlState_post {envAt : UInt32 → Env .anon} {w : ConIxWorker} {st : WmState}
    (hw : WorkerInv envAt w) (hext : ArenaExt w.arena st.arena)
    (hexpr : st.arena.scratchExprs = w.arena.scratchExprs)
    (hwm : st.wm = w.wm)
    (hcaches : st.rawWhnfC = w.rawWhnfC ∧ st.deltaC = w.deltaC ∧ st.instC = w.instC)
    (hep : st.curEpoch = w.curEpoch)
    (htl : st.taskLimit = w.taskLimit) (htc : st.taskCaps = w.taskCaps)
    (hmr : st.maxReadLim = w.maxReadLim) (hlvl : WmLvlStateInv st) :
    WorkerPostBase envAt w (w.ofWmState st) := by
  have hi' := arenaInv_of_same_exprCount hw.arenaInv hext hlvl.1
    (by rw [hexpr]; exact hw.arenaInv.sizesOk) (by rw [hexpr])
  have hst' : WmFullStateInv envAt st :=
    ⟨hi', hwm ▸ hw.wmWF,
     hcaches.1 ▸ hep ▸ rawWhnfCacheInv_mono hext hw.rawWhnfInv,
     hcaches.2.1 ▸ hep ▸ deltaCacheInv_mono hext hw.deltaInv,
     hcaches.2.2 ▸ hep ▸ instCacheInv_mono hext hw.instInv,
     hlvl.2, hext.env_eq_get ▸ hw.envSim.toEnvSim,
     htl ▸ htc ▸ hext.env_eq_get ▸ hw.capsSound, hmr ▸ htl ▸ hw.readLimLe⟩
  refine ⟨hext, hw.ofWmState_inv hext hst' hep htl htc, FVarSameActive.refl _, rfl, rfl, rfl,
          by dsimp only [ConIxWorker.ofWmState]; rw [hmr]; exact Nat.le_refl _,
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          fun _ _ => by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm],
          fun _ _ => by dsimp only [ConIxWorker.ofWmState]; rw [hwm]; exact ⟨rfl, rfl, rfl⟩,
          by dsimp only [ConIxWorker.ofWmState]; rw [hwm]; exact WmEnvKept.refl _⟩

private theorem WorkerInv.toWmLvlState_inv {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    (hw : WorkerInv envAt w) : WmLvlStateInv w.toWmState :=
  ⟨hw.arenaInv.lvlInv, hw.lvlCacheInv⟩

/-- Postcondition of `whnfKhm`. -/
@[expose] def WhnfKhmPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', out) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 out = false →
    ∃ Out : Expr .anon,
      ExprDenotes w'.arena out Out ∧
      FVarsSub Out E ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars E) (renCanon w'.fvars Out))

/-- Postcondition of `whnfResumeLoop`. -/
@[expose] def WhnfResumePost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (rootArgBase projBase : UInt32) (Target : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', out) := res
  ArenaExt w.arena w'.arena ∧
  WorkerInv envAt w' ∧
  FVarSameActive w.fvars w'.fvars ∧
  w'.curEpoch = w.curEpoch ∧ w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
  w.maxReadLim.toNat ≤ w'.maxReadLim.toNat ∧
  w'.wm.argCap = w.wm.argCap ∧
  w'.wm.projCap = w.wm.projCap ∧
  (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → w'.wm.argAt idx = w.wm.argAt idx) ∧
  (∀ idx : Nat, idx < projBase.toNat →
    w'.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
    w'.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
    w'.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
  WmEnvKept w.wm w'.wm ∧
  (isSentinel32 out = false →
    w'.wm.argSp = rootArgBase ∧ w'.wm.projSp = projBase ∧
    ∃ Out : Expr .anon,
      ExprDenotes w'.arena out Out ∧
      FVarsSub Out Target ∧ FVarsSelfOrdered Out ∧ ActiveExpr w'.fvars Out ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars Target) (renCanon w'.fvars Out))

/-- Postcondition of `checkArgSlicesDefEq` and `defEqConstSpineMaskedLoop`. -/
@[expose] def DefEqSlicePost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (xs ys : List (Expr .anon)) (i : Nat) (res : ConIxWorker × UInt32) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = acceptVerdict32 →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmDefEqList (envAt lim) w'.fvars.activeDepth.toNat
        ((xs.drop i).map (renCanon w'.fvars))
        ((ys.drop i).map (renCanon w'.fvars)))

/-- Shared postcondition of `defEqKhm`, `defEqCoreKhm`, `defEqStuckKhm`, `tryFunEtaKhm`,
`tryProofIrrelOrUnitKhm`, and `trySameConstSpineKhm`. -/
@[expose] def DefEqKhmPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (A B : Expr .anon)
    (res : ConIxWorker × UInt32) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = acceptVerdict32 →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars B))

/-- Shared postcondition of `inferKhm` and `inferCoreKhm`. -/
@[expose] def InferKhmPost (envAt : UInt32 → Env .anon) (isIO : Bool) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', tyOut) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 tyOut = false →
    ∃ T : Expr .anon,
      ExprDenotes w'.arena tyOut T ∧
      FVarsSub T E ∧ FVarsSelfOrdered T ∧ ActiveExpr w'.fvars T ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars E) (renCanon w'.fvars T))

/-- Postcondition of `inferSpineWalkKhm` (restores `envSp := envBase` and `argSp := argBase`). -/
@[expose] def InferSpinePost (envAt : UInt32 → Env .anon) (isIO : Bool) (w : ConIxWorker)
    (argBase envBase : UInt32) (Target : Expr .anon)
    (res : ConIxWorker × ExprId) : Prop :=
  let (w', tyOut) := res
  ArenaExt w.arena w'.arena ∧
  WorkerInv envAt w' ∧
  FVarSameActive w.fvars w'.fvars ∧
  w'.curEpoch = w.curEpoch ∧ w'.taskLimit = w.taskLimit ∧ w'.taskCaps = w.taskCaps ∧
  w.maxReadLim.toNat ≤ w'.maxReadLim.toNat ∧
  w'.wm.argSp = argBase ∧ w'.wm.argCap = w.wm.argCap ∧
  (∀ idx : UInt32, idx.toNat < argBase.toNat → w'.wm.argAt idx = w.wm.argAt idx) ∧
  w'.wm.projSp = w.wm.projSp ∧ w'.wm.projCap = w.wm.projCap ∧
  (∀ idx : Nat, idx < w.wm.projSp.toNat →
    w'.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
    w'.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
    w'.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) ∧
  w'.wm.envSp = envBase ∧ w'.wm.envCap = w.wm.envCap ∧
  (∀ idx : UInt32, idx.toNat < envBase.toNat → w'.wm.envAt idx = w.wm.envAt idx) ∧
  (isSentinel32 tyOut = false →
    ∃ T : Expr .anon,
      ExprDenotes w'.arena tyOut T ∧
      FVarsSub T Target ∧ FVarsSelfOrdered T ∧ ActiveExpr w'.fvars T ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmInferLE_C (envAt lim) (if isIO then .io else .full) w'.fvars.activeDepth.toNat
          (renCanon w'.fvars Target) (renCanon w'.fvars T))

/-- Postcondition of `ensureSortKhm`. -/
@[expose] def EnsureSortPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (Ty : Expr .anon)
    (res : ConIxWorker × LevelId) : Prop :=
  let (w', uLvl) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 uLvl = false →
    ∃ U : Level,
      LvlDenotes w'.arena uLvl U ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars Ty) (.sort U))

/-- Postcondition of `isProofSlowKhm`. -/
@[expose] def IsProofSlowPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (E : Expr .anon)
    (res : ConIxWorker × Bool) : Prop :=
  let (w', ok) := res
  WorkerPostBase envAt w w' ∧
  (ok = true →
    ∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      ∃ Ta Tta : Expr .anon, ∃ U : Level,
        KhmInfer (envAt lim) .io w'.fvars.activeDepth.toNat (renCanon w'.fvars E) Ta ∧
        KhmInfer (envAt lim) .io w'.fvars.activeDepth.toNat Ta Tta ∧
        KhmRed (envAt lim) w'.fvars.activeDepth.toNat Tta (.sort U) ∧
        (∀ φ, Level.eval φ U = 0))

/-- Postcondition of `defEqLazyDeltaKhm`. -/
@[expose] def DefEqLazyDeltaPost (envAt : UInt32 → Env .anon) (w : ConIxWorker) (A B : Expr .anon)
    (res : ConIxWorker × ExprId × ExprId × Bool) : Prop :=
  let (w', a', b', matched) := res
  WorkerPostBase envAt w w' ∧
  ∃ A' B' : Expr .anon,
    ExprDenotes w'.arena a' A' ∧ ExprDenotes w'.arena b' B' ∧
    FVarsSub A' A ∧ FVarsSelfOrdered A' ∧ ActiveExpr w'.fvars A' ∧
    FVarsSub B' B ∧ FVarsSelfOrdered B' ∧ ActiveExpr w'.fvars B' ∧
    (∀ (lim caps : UInt32),
      w'.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars A') ∧
      KhmRedLE_C (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars B) (renCanon w'.fvars B')) ∧
    (matched = true →
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmDefEq (envAt lim) w'.fvars.activeDepth.toNat (renCanon w'.fvars A) (renCanon w'.fvars B))

/-- Postcondition of `checkTelescopeCertsKhm` (returns `piResidual` handle on success, or `fallbackSentinel32`). -/
@[expose] def CheckTelescopeCertsPost (envAt : UInt32 → Env .anon) (w : ConIxWorker)
    (lic : Bool) (Ty : Expr .anon) (args : List (Expr .anon)) (k : UInt32) (res : ConIxWorker × ExprId) : Prop :=
  let (w', r) := res
  WorkerPostBase envAt w w' ∧
  (isSentinel32 r = false →
    ∃ Res : Expr .anon,
      ExprDenotes w'.arena r Res ∧
      ActiveExpr w'.fvars Res ∧
      piResidual (zeta Ty) ((args.drop k.toNat).map zeta) = some (zeta Res) ∧
      ∀ (lim caps : UInt32),
        w'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true →
        CapsSound w.arena.env envAt lim caps →
        KhmCerts (envAt lim) w'.fvars.activeDepth.toNat lic
          (renCanon w'.fvars Ty) ((args.drop k.toNat).map (renCanon w'.fvars)))

/-- Slot denotation invariant for `checkTelescopeCertsKhm` over indices `j ∈ [k, argCount)`. -/
structure CertSlotsDenote (a : ConIxArena) (wm : WmArea) (fvs : ScopedFVarTable)
    (argBase argCount k lastOverride : UInt32) (args : List (Expr .anon)) : Prop where
  lenEq : args.length = argCount.toNat
  kLe   : k.toNat ≤ argCount.toNat
  slots : ∀ (j : Nat) (hj : j < argCount.toNat), k.toNat ≤ j →
    ActiveExpr fvs (args[j]'(lenEq.symm ▸ hj)) ∧
    ((lastOverride != nullHandle && UInt32.ofNat j + (1 : UInt32) == argCount) = true →
      ExprDenotes a lastOverride (args[j]'(lenEq.symm ▸ hj))) ∧
    ((lastOverride != nullHandle && UInt32.ofNat j + (1 : UInt32) == argCount) = false →
      (argBase + argCount - (1 : UInt32) - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
      ExprDenotes a (wm.argAt (argBase + argCount - (1 : UInt32) - UInt32.ofNat j)) (args[j]'(lenEq.symm ▸ hj)))

/-- Slot denotation invariant for `checkArgSlicesDefEq` and `defEqConstSpineMaskedLoop`. -/
structure PairSlotsDenote (a : ConIxArena) (wm : WmArea) (fvs : ScopedFVarTable)
    (top1 top2 : UInt32) (count i : Nat) (xs ys : List (Expr .anon)) : Prop where
  lenX  : xs.length = count
  lenY  : ys.length = count
  iLe   : i ≤ count
  slots : ∀ (j : Nat) (hj : j < count), i ≤ j →
    (top1 - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
    (top2 - UInt32.ofNat j).toNat < wm.argSp.toNat ∧
    ExprDenotes a (wm.argAt (top1 - UInt32.ofNat j)) (xs[j]'(lenX.symm ▸ hj)) ∧
    ActiveExpr fvs (xs[j]'(lenX.symm ▸ hj)) ∧
    ExprDenotes a (wm.argAt (top2 - UInt32.ofNat j)) (ys[j]'(lenY.symm ▸ hj)) ∧
    ActiveExpr fvs (ys[j]'(lenY.symm ▸ hj))

/-- 17-way mutual soundness inductive hypothesis at recursion fuel `fuel`. -/
structure FastMutualIH (envAt : UInt32 → Env .anon) (fuel : Nat) : Prop where
  hWhnf : ∀ (doDelta : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    WhnfKhmPost envAt w E (whnfKhm fuel doDelta w e)
  hWhnfRes : ∀ (doDelta : Bool) (w : ConIxWorker) (cur : ExprId)
      (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena cur Cur →
    ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
    ProjStackDenotes w.arena w.wm projBase rootArgBase w.wm.projSp argBase ctx →
    ActiveExpr w.fvars (ctx (Expr.mkAppN Cur args)) →
    WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (whnfResumeLoop fuel doDelta w cur argBase projBase)
  hSlices : ∀ (w : ConIxWorker) (top1 top2 : UInt32) (count i : Nat)
      (xs ys : List (Expr .anon)),
    WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys →
    DefEqSlicePost envAt w xs ys i (checkArgSlicesDefEq fuel w top1 top2 count i)
  hDefEq : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqKhm fuel w a b)
  hDefEqCore : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqCoreKhm fuel w a b)
  hDefEqStuck : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (defEqStuckKhm fuel w a b)
  hFunEta : ∀ (w : ConIxWorker) (lamId other : ExprId)
      (Ty1 Body1 B : Expr .anon) (mb1 : BinderMeta),
    WorkerInv envAt w →
    ExprDenotes w.arena lamId (.lam Ty1 Body1 mb1) →
    ExprDenotes w.arena other B →
    ActiveExpr w.fvars (.lam Ty1 Body1 mb1) → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w (.lam Ty1 Body1 mb1) B (tryFunEtaKhm fuel w lamId other)
  hInfer : ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    InferKhmPost envAt isIO w E (inferKhm fuel isIO w e)
  hInferCore : ∀ (isIO : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    InferKhmPost envAt isIO w E (inferCoreKhm fuel isIO w e)
  hInferSpine : ∀ (isIO : Bool) (w : ConIxWorker) (curTy : ExprId)
      (argBase argCount k envBase envLen : UInt32)
      (CurTy CurHead : Expr .anon) (args envVals : List (Expr .anon)),
    WorkerInv envAt w →
    ExprDenotes w.arena curTy CurTy →
    WmEnvSliceDenotes w.arena w.wm envBase envLen envVals →
    w.wm.envSp.toNat = envBase.toNat + envLen.toNat →
    ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
    w.wm.argSp.toNat = argBase.toNat + argCount.toNat →
    k.toNat ≤ argCount.toNat →
    ActiveExpr w.fvars CurHead →
    ActiveExpr w.fvars CurTy →
    (∀ v ∈ envVals, ActiveExpr w.fvars v) →
    (∀ a ∈ args.drop k.toNat, ActiveExpr w.fvars a) →
    FVarsSub CurTy CurHead →
    (∀ v ∈ envVals, FVarsSub v CurHead) →
    (∀ (lim caps : UInt32),
      w.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmInferLE_C (envAt lim) (if isIO then .io else .full) w.fvars.activeDepth.toNat
        (renCanon w.fvars CurHead) (renCanon w.fvars (CurTy.instantiateList envVals 0))) →
    InferSpinePost envAt isIO w argBase envBase (Expr.mkAppN CurHead (args.drop k.toNat))
      (inferSpineWalkKhm fuel isIO w curTy argBase argCount k envBase envLen)
  hEnsureSort : ∀ (w : ConIxWorker) (ty : ExprId) (Ty : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
    EnsureSortPost envAt w Ty (ensureSortKhm fuel w ty)
  hProofOrUnit : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (tryProofIrrelOrUnitKhm fuel w a b)
  hIsProofSlow : ∀ (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
    IsProofSlowPost envAt w E (isProofSlowKhm fuel w e)
  hSameConst : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqKhmPost envAt w A B (trySameConstSpineKhm fuel w a b)
  hMaskedLoop : ∀ (w : ConIxWorker) (top1 top2 npLo npHi : UInt32) (arity j : Nat)
      (xs ys : List (Expr .anon)),
    WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 arity 0 xs ys →
    j ≤ arity →
    DefEqSlicePost envAt w xs.reverse ys.reverse j (defEqConstSpineMaskedLoop fuel w top1 top2 npLo npHi arity j)
  hLazyDelta : ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
    WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
    ActiveExpr w.fvars A → ActiveExpr w.fvars B →
    DefEqLazyDeltaPost envAt w A B (defEqLazyDeltaKhm fuel w a b)
  hCerts : ∀ (w : ConIxWorker) (ty : ExprId) (argBase argCount k lastOverride : UInt32)
      (lic : Bool) (Ty : Expr .anon) (args : List (Expr .anon)),
    WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
    CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args →
    CheckTelescopeCertsPost envAt w lic Ty args k
      (checkTelescopeCertsKhm fuel w ty argBase argCount k lastOverride lic)

theorem acceptVerdict_ne_fallback_fs : fallbackVerdict32 ≠ acceptVerdict32 := by decide

theorem fastMutual_zero (envAt : UInt32 → Env .anon) : FastMutualIH envAt 0 := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17⟩ := fastBrec_all_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dd w e E hw _ _; rw [z1]; delta whnfKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro dd w cur ab pb rAB Cur args ctx hw _ hargs hproj _
    rw [z2]; delta whnfResumeLoop._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    have hpb := hproj.bounds
    have hwmR : ((w.wm.setArgSp ab).setProjSp pb).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hw.wmWF (Nat.le_trans hpb.2.2.2 hw.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; exact Nat.le_trans (Nat.le_trans hpb.1 hpb.2.1) hw.wmWF.2.2.2.2.1)
    exact ⟨ArenaExt.refl _, hw.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w t1 t2 cnt i xs ys hw _; rw [z3]; delta checkArgSlicesDefEq._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z4]; delta defEqKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z5]; delta defEqCoreKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw _ _ _ _; rw [z6]; delta defEqStuckKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w l o T1 B1 B mb1 hw _ _ _ _; rw [z7]; delta tryFunEtaKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro io w e E hw _ _; rw [z8]; delta inferKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro io w e E hw _ _; rw [z9]; delta inferCoreKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro io w curTy ab ac k eb el CurTy CurHead args envVals hw _ hEnv hEnvSp hArgs hArgSp _ _ _ _ _ _ _ _
    rw [z10]; delta inferSpineWalkKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    have hwmR : ((w.wm.setEnvSp eb).setArgSp ab).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setEnvSp_wf hw.wmWF (by have := hw.wmWF.2.2.1; omega))
        (by dsimp only [WmArea.setEnvSp]; have := hw.wmWF.1; omega)
    exact ⟨ArenaExt.refl _, hw.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w ty Ty hw _ _; rw [z11]; delta ensureSortKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro w a b A B hw _ _ _ _; rw [z12]; delta tryProofIrrelOrUnitKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w e E hw _ _; rw [z13]; delta isProofSlowKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => Bool.noConfusion h⟩
  · intro w a b A B hw _ _ _ _; rw [z14]; delta trySameConstSpineKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w t1 t2 nL nH ar j xs ys hw _ _; rw [z15]; delta defEqConstSpineMaskedLoop._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  · intro w a b A B hw hA hB hActA hActB; rw [z16]; delta defEqLazyDeltaKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, A, B, hA, hB, fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, hActB,
           fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
           fun h => Bool.noConfusion h⟩
  · intro w ty ab ac k lo lic Ty args hw _ _ _
    have h17 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun z17 w) ty) ab) ac) k) lo) lic
    rw [h17]; delta checkTelescopeCertsKhm._f ConIxWorker.runWmRunLoopGo.match_1; rw [nat_casesOn_zero_fs]
    exact ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩

/-! ### 5.2 Batch B1 Step Proofs (`ensureSortKhm`, `isProofSlowKhm`, `checkArgSlicesDefEq`,
`defEqConstSpineMaskedLoop`, `trySameConstSpineKhm`, `tryProofIrrelOrUnitKhm`, `checkTelescopeCertsKhm`) -/

private theorem PairSlotsDenote.mono {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    {top1 top2 : UInt32} {count i : Nat} {xs ys : List (Expr .anon)}
    (hpb : WorkerPostBase envAt w w')
    (hs : PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys) :
    PairSlotsDenote w'.arena w'.wm w'.fvars top1 top2 count i xs ys := by
  refine ⟨hs.lenX, hs.lenY, hs.iLe, fun j hj hij => ?_⟩
  obtain ⟨h1, h2, hd1, ha1, hd2, ha2⟩ := hs.slots j hj hij
  exact ⟨by rw [hpb.argSpEq]; exact h1, by rw [hpb.argSpEq]; exact h2,
         by rw [hpb.argKept _ h1]; exact hd1.mono hpb.arenaExt, (hpb.activeExpr_iff _).mpr ha1,
         by rw [hpb.argKept _ h2]; exact hd2.mono hpb.arenaExt, (hpb.activeExpr_iff _).mpr ha2⟩

private theorem CertSlotsDenote.mono {envAt : UInt32 → Env .anon} {w w' : ConIxWorker}
    {argBase argCount k lastOverride : UInt32} {args : List (Expr .anon)}
    (hpb : WorkerPostBase envAt w w')
    (hs : CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args) :
    CertSlotsDenote w'.arena w'.wm w'.fvars argBase argCount k lastOverride args := by
  refine ⟨hs.lenEq, hs.kLe, fun j hj hkj => ?_⟩
  obtain ⟨hact, hovr, hstk⟩ := hs.slots j hj hkj
  refine ⟨(hpb.activeExpr_iff _).mpr hact, fun ht => (hovr ht).mono hpb.arenaExt, fun hf => ?_⟩
  obtain ⟨hlt, hd⟩ := hstk hf
  exact ⟨by rw [hpb.argSpEq]; exact hlt, by rw [hpb.argKept _ hlt]; exact hd.mono hpb.arenaExt⟩

theorem ensureSortKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (ty : ExprId) (Ty : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
      EnsureSortPost envAt w Ty (ensureSortKhm (fuel + 1) w ty) := by
  intro w ty Ty hw hTy hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  have hApp := congrFun (congrFun hEq w) ty
  rw [hApp]
  delta ensureSortKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := EnsureSortPost envAt w Ty) (fun hSort => ?_) (fun _ => ?_)
  · have htEq : w.arena.exprTag ty = etagSort := (beqU32_eq_true _ _).mp hSort
    cases hTy with
    | sort _ _ harg0 hL =>
      rw [harg0]
      refine ⟨WorkerPostBase.refl hw, fun _ => ⟨_, hL, fun _ _ _ _ _ => ?_⟩⟩
      exact khmRedLE_C_refl (renCanon_noLetE _ _)
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  · have hW := ih.hWhnf true w ty Ty hw hTy hAct
    rcases hrW : whnfKhm fuel true w ty with ⟨w1, wTy⟩
    rw [hrW] at hW
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hWOk⟩ := hW
    refine ite_elim_fs (P := EnsureSortPost envAt w Ty)
      (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
      (fun hns => ?_)
    obtain ⟨Out, hOutD, _, _, hActOut, hRed⟩ := hWOk hns
    refine ite_elim_fs (P := EnsureSortPost envAt w Ty) (fun hSort => ?_)
      (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩)
    have htEq : w1.arena.exprTag wTy = etagSort := (beqU32_eq_true _ _).mp hSort
    cases hOutD with
    | sort _ _ harg0 hL =>
      rw [harg0]
      exact ⟨hpb1, fun _ => ⟨_, hL, fun lim caps hlim hcomp hcs => hRed lim caps hlim hcomp hcs⟩⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)

theorem isProofSlowKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      IsProofSlowPost envAt w E (isProofSlowKhm (fuel + 1) w e) := by
  intro w e E hw hE hAct
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun hEq w) e]
  delta isProofSlowKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hI1 := ih.hInfer true w e E hw hE hAct
  rcases hr1 : inferKhm fuel true w e with ⟨w1, te⟩
  rw [hr1] at hI1
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hI1Ok⟩ := hI1
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb1, fun h => Bool.noConfusion h⟩) (fun hns1 => ?_)
  obtain ⟨Te, hTeD, _, _, hActTe, hInf1⟩ := hI1Ok hns1
  have hI2 := ih.hInfer true w1 te Te hpb1.inv' hTeD hActTe
  rcases hr2 : inferKhm fuel true w1 te with ⟨w2, tte⟩
  rw [hr2] at hI2
  rw [prod_casesOn_mk_fs]
  obtain ⟨hpb2, hI2Ok⟩ := hI2
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb1.trans hpb2, fun h => Bool.noConfusion h⟩) (fun hns2 => ?_)
  obtain ⟨Tte, hTteD, _, _, hActTte, hInf2⟩ := hI2Ok hns2
  have hS := ih.hEnsureSort w2 tte Tte hpb2.inv' hTteD hActTte
  rcases hr3 : ensureSortKhm fuel w2 tte with ⟨w3, uLvl⟩
  rw [hr3] at hS
  delta inferCoreKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb3, hSOk⟩ := hS
  have hpb12 := hpb1.trans hpb2
  have hpb13 := hpb12.trans hpb3
  refine ite_elim_fs (P := IsProofSlowPost envAt w E)
    (fun _ => ⟨hpb13, fun h => Bool.noConfusion h⟩) (fun hns3 => ?_)
  obtain ⟨U, hUD, hRedS⟩ := hSOk hns3
  refine ⟨hpb13, fun haz lim caps hlim hcomp hcs => ?_⟩
  have hU0 : ∀ φ, Level.eval φ U = 0 := (hpb3.inv'.arenaInv.lvlInv.flagsSound hUD).1 haz
  have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
  have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
  obtain ⟨Ta, hInfA, hTaLE⟩ := hInf1 lim caps hlim1 hcomp hcs
  obtain ⟨Tta0, hInfT0, hTtaLE⟩ := hInf2 lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
  obtain ⟨S0, hRedS0, hSLE⟩ := hRedS lim caps hlim (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
  have hdEq31 : w3.fvars.activeDepth = w1.fvars.activeDepth := (hpb2.trans hpb3).activeDepth_eq
  have hdEq32 : w3.fvars.activeDepth = w2.fvars.activeDepth := hpb3.activeDepth_eq
  have hrcE : renCanon w3.fvars E = renCanon w1.fvars E :=
    (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff E).mpr hAct)
  have hrcTe : renCanon w2.fvars Te = renCanon w1.fvars Te := hpb2.renCanon_eq hpb1.inv' hActTe
  have hrcTte : renCanon w3.fvars Tte = renCanon w2.fvars Tte := hpb3.renCanon_eq hpb2.inv' hActTte
  rw [hrcTe] at hInfT0
  rw [hrcTte] at hRedS0
  obtain ⟨Tta, hTtaLE2, hInfT⟩ := khmInfer_levelEquiv (hw.envSim.storeNoLetE lim) hInfT0 hTaLE.symm
  obtain ⟨S1, hSLE2, hRedS1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedS0 (hTtaLE.symm.trans hTtaLE2)
  have hSLE3 : LevelEquivExpr S1 (.sort U) := hSLE2.symm.trans hSLE
  cases hSLE3 with
  | sort hU' =>
    rw [hdEq31, hrcE]
    refine ⟨Ta, Tta, _, hInfA, ?_, ?_, fun φ => by rw [hU' φ, hU0 φ]⟩
    · rw [hpb2.activeDepth_eq] at hInfT; exact hInfT
    · rw [hdEq31] at hRedS1; exact hRedS1

theorem checkArgSlicesDefEq_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (top1 top2 : UInt32) (count i : Nat)
      (xs ys : List (Expr .anon)),
      WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 count i xs ys →
      DefEqSlicePost envAt w xs ys i (checkArgSlicesDefEq (fuel + 1) w top1 top2 count i) := by
  intro w top1 top2 count i xs ys hw hSlots
  have hlenX := hSlots.lenX
  have hlenY := hSlots.lenY
  obtain ⟨rest, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun hEq w) top1) top2) count) i]
  delta checkArgSlicesDefEq._f
  conv => arg 6; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys i) (fun hle => ?_) (fun hlt => ?_)
  · have hci : count ≤ i := Nat.le_of_ble_eq_true hle
    refine ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => ?_⟩
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact .nil
  · have hilt : i < count := by
      cases Nat.lt_or_ge i count with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hlt; exact Bool.noConfusion hlt
    extract_lets a1 a2
    obtain ⟨hlt1, hlt2, hd1, ha1, hd2, ha2⟩ := hSlots.slots i hilt (Nat.le_refl _)
    have hDE := ih.hDefEq w a1 a2 (xs[i]'(by omega)) (ys[i]'(by omega)) hw hd1 hd2 ha1 ha2
    rcases hr1 : defEqKhm fuel w a1 a2 with ⟨w1, ok⟩
    rw [hr1] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hDEOk⟩ := hDE
    refine ite_elim_fs (P := DefEqSlicePost envAt w xs ys i)
      (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hok => ?_)
    have hokEq : ok = acceptVerdict32 := by
      cases hb : (ok == acceptVerdict32) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (ok != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hok; exact Bool.noConfusion hok
    have hSlots1 : PairSlotsDenote w1.arena w1.wm w1.fvars top1 top2 count (i + 1) xs ys := by
      have hm := hSlots.mono hpb1
      exact ⟨hm.lenX, hm.lenY, by omega, fun j hj hij => hm.slots j hj (by omega)⟩
    have hRec := ih.hSlices w1 top1 top2 count (i + 1) xs ys hpb1.inv' hSlots1
    rcases hr2 : checkArgSlicesDefEq fuel w1 top1 top2 count (i + 1) with ⟨w2, ok2⟩
    rw [hr2] at hRec
    obtain ⟨hpb2, hRecOk⟩ := hRec
    refine ⟨hpb1.trans hpb2, fun hacc2 lim caps hlim hcomp hcs => ?_⟩
    have hdropX : xs.drop i = (xs[i]'(by omega)) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have hdropY : ys.drop i = (ys[i]'(by omega)) :: ys.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hdropX, hdropY, List.map_cons, List.map_cons]
    have h1 := hDEOk hokEq lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
    have h2 := hRecOk hacc2 lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    rw [hpb2.activeDepth_eq,
        hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha1),
        hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha2)]
    exact .cons h1 (by rwa [← hpb2.activeDepth_eq])

private theorem khmDefEqList_append {env : Env .anon} {d : Nat} :
    ∀ {xs₁ ys₁ xs₂ ys₂ : List (Expr .anon)},
      KhmDefEqList env d xs₁ ys₁ → KhmDefEqList env d xs₂ ys₂ →
      KhmDefEqList env d (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons ha hr, h2 => .cons ha (khmDefEqList_append hr h2)

private theorem khmDefEqList_reverse {env : Env .anon} {d : Nat} :
    ∀ {xs ys : List (Expr .anon)},
      KhmDefEqList env d xs ys → KhmDefEqList env d xs.reverse ys.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha hr => by
    simp only [List.reverse_cons]
    exact khmDefEqList_append (khmDefEqList_reverse hr) (.cons ha .nil)

theorem defEqConstSpineMaskedLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (top1 top2 npLo npHi : UInt32) (arity j : Nat)
      (xs ys : List (Expr .anon)),
      WorkerInv envAt w → PairSlotsDenote w.arena w.wm w.fvars top1 top2 arity 0 xs ys →
      j ≤ arity →
      DefEqSlicePost envAt w xs.reverse ys.reverse j
        (defEqConstSpineMaskedLoop (fuel + 1) w top1 top2 npLo npHi arity j) := by
  intro w top1 top2 npLo npHi arity j xs ys hw hSlots hjLe
  have hlenX := hSlots.lenX
  have hlenY := hSlots.lenY
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq w) top1) top2) npLo) npHi) arity) j]
  delta defEqConstSpineMaskedLoop._f
  conv => arg 6; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j) (fun hle => ?_) (fun hlt => ?_)
  · have haj : arity ≤ j := Nat.le_of_ble_eq_true hle
    refine ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => ?_⟩
    rw [List.drop_of_length_le (by rw [List.length_reverse]; omega),
        List.drop_of_length_le (by rw [List.length_reverse]; omega)]
    exact .nil
  · have hjlt : j < arity := by
      cases Nat.lt_or_ge j arity with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hlt; exact Bool.noConfusion hlt
    extract_lets idx aj bj
    have hidxLt : idx < arity := by dsimp only [idx]; omega
    obtain ⟨hlt1, hlt2, hd1, ha1, hd2, ha2⟩ := hSlots.slots idx hidxLt (Nat.zero_le _)
    have hrevX : xs.reverse[j]'(by rw [List.length_reverse]; omega) = xs[idx]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; dsimp only [idx]; omega
    have hrevY : ys.reverse[j]'(by rw [List.length_reverse]; omega) = ys[idx]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; dsimp only [idx]; omega
    have hdropX : xs.reverse.drop j = (xs[idx]'(by omega)) :: xs.reverse.drop (j + 1) := by
      rw [← hrevX]; exact List.drop_eq_getElem_cons (by rw [List.length_reverse]; omega)
    have hdropY : ys.reverse.drop j = (ys[idx]'(by omega)) :: ys.reverse.drop (j + 1) := by
      rw [← hrevY]; exact List.drop_eq_getElem_cons (by rw [List.length_reverse]; omega)
    refine ite_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j) (fun _ => ?_) (fun _ => ?_)
    · -- Compare slot (`1`-bit)
      have hDE := ih.hDefEq w aj bj (xs[idx]'(by omega)) (ys[idx]'(by omega)) hw hd1 hd2 ha1 ha2
      rcases hr1 : defEqKhm fuel w aj bj with ⟨w1, ok⟩
      rw [hr1] at hDE
      delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb1, hDEOk⟩ := hDE
      refine ite_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hok => ?_)
      have hokEq : ok = acceptVerdict32 := by
        cases hb : (ok == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (ok != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hok; exact Bool.noConfusion hok
      have hRec := ih.hMaskedLoop w1 top1 top2 npLo npHi arity (j + 1) xs ys hpb1.inv' (hSlots.mono hpb1) (by omega)
      rcases hr2 : defEqConstSpineMaskedLoop fuel w1 top1 top2 npLo npHi arity (j + 1) with ⟨w2, ok2⟩
      rw [hr2] at hRec
      obtain ⟨hpb2, hRecOk⟩ := hRec
      refine ⟨hpb1.trans hpb2, fun hacc2 lim caps hlim hcomp hcs => ?_⟩
      rw [hdropX, hdropY, List.map_cons, List.map_cons]
      have h1 := hDEOk hokEq lim caps (Nat.le_trans hpb2.mrLe hlim) hcomp hcs
      have h2 := hRecOk hacc2 lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
      rw [hpb2.activeDepth_eq,
          hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha1),
          hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr ha2)]
      exact .cons h1 (by rwa [← hpb2.activeDepth_eq])
    · -- Proof slot (`0`-bit): `proofFast` or `isProofSlowKhm`
      have hPF1 := checkProofFastVisible_sound hw hd1
      rcases hrPF1 : checkProofFastVisible w aj with ⟨wF1, pf1⟩
      rw [hrPF1] at hPF1
      delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
      obtain ⟨hpbF1, haF1, hwmF1, hfvF1, hpf1Ok⟩ := hPF1
      have hPairF2 : ∃ wF2 pf2,
          (if pf1 = true then checkProofFastVisible wF1 bj else (wF1, false)) = (wF2, pf2) ∧
          WorkerPostBase envAt wF1 wF2 ∧ wF2.arena = wF1.arena ∧ wF2.wm = wF1.wm ∧ wF2.fvars = wF1.fvars ∧
          (pf2 = true → pf1 = true ∧ ∀ lim : UInt32, wF2.maxReadLim.toNat ≤ lim.toNat →
            isProofFast (envAt lim).find? (renCanon wF1.fvars (ys[idx]'(by omega))) = true) := by
        cases pf1 with
        | false =>
          refine ⟨wF1, false, rfl, WorkerPostBase.refl hpbF1.inv', rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
        | true =>
          have hPF2 := checkProofFastVisible_sound hpbF1.inv' (hd2.mono hpbF1.arenaExt)
          rcases hrPF2 : checkProofFastVisible wF1 bj with ⟨wF2, pf2⟩
          rw [hrPF2] at hPF2
          obtain ⟨hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPF2
          exact ⟨wF2, pf2, rfl, hpbF2, haF2, hwmF2, hfvF2, fun ht => ⟨rfl, hpf2Ok ht⟩⟩
      obtain ⟨wF2, pf2, hrPF2, hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPairF2
      rw [hrPF2, prod_casesOn_mk_fs]
      have hpbF12 := hpbF1.trans hpbF2
      refine ite_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j) (fun hpf2T => ?_) (fun _ => ?_)
      · obtain ⟨hpf1T, hpfB⟩ := hpf2Ok hpf2T
        have hRec := ih.hMaskedLoop wF2 top1 top2 npLo npHi arity (j + 1) xs ys hpbF12.inv' (hSlots.mono hpbF12) (by omega)
        rcases hrR : defEqConstSpineMaskedLoop fuel wF2 top1 top2 npLo npHi arity (j + 1) with ⟨w3, ok3⟩
        rw [hrR] at hRec
        obtain ⟨hpb3, hRecOk⟩ := hRec
        refine ⟨hpbF12.trans hpb3, fun hacc3 lim caps hlim hcomp hcs => ?_⟩
        rw [hdropX, hdropY, List.map_cons, List.map_cons]
        have hPA := hpf1Ok hpf1T lim (Nat.le_trans hpbF2.mrLe (Nat.le_trans hpb3.mrLe hlim))
        have hPB := hpfB lim (Nat.le_trans hpb3.mrLe hlim)
        have h2 := hRecOk hacc3 lim caps hlim (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        rw [(hpbF12.trans hpb3).renCanon_eq hw ha1,
            (hpbF12.trans hpb3).renCanon_eq hw ha2]
        rw [hfvF1] at hPB
        exact .cons (.proofFast hPA hPB) h2
      · have hPS1 := ih.hIsProofSlow wF2 aj (xs[idx]'(by omega)) hpbF12.inv'
          (by rw [haF2, haF1]; exact hd1) ((hpbF12.activeExpr_iff _).mpr ha1)
        rcases hrPS1 : isProofSlowKhm fuel wF2 aj with ⟨w1, p1⟩
        rw [hrPS1] at hPS1
        rw [prod_fst_mk_fs, prod_snd_mk_fs]
        obtain ⟨hpb1, hPS1Ok⟩ := hPS1
        refine ite_not_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j)
          (fun _ => ⟨hpbF12.trans hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hp1T => ?_)
        have hpbF1 := hpbF12.trans hpb1
        have hPS2 := ih.hIsProofSlow w1 bj (ys[idx]'(by omega)) hpb1.inv'
          (hd2.mono hpbF1.arenaExt) ((hpbF1.activeExpr_iff _).mpr ha2)
        rcases hrPS2 : isProofSlowKhm fuel w1 bj with ⟨w2, p2⟩
        rw [hrPS2] at hPS2
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hPS2Ok⟩ := hPS2
        have hpbF2' := hpbF1.trans hpb2
        refine ite_not_elim_fs (P := DefEqSlicePost envAt w xs.reverse ys.reverse j)
          (fun _ => ⟨hpbF2', fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hp2T => ?_)
        have hRec := ih.hMaskedLoop w2 top1 top2 npLo npHi arity (j + 1) xs ys hpbF2'.inv' (hSlots.mono hpbF2') (by omega)
        rcases hrR : defEqConstSpineMaskedLoop fuel w2 top1 top2 npLo npHi arity (j + 1) with ⟨w3, ok3⟩
        rw [hrR] at hRec
        obtain ⟨hpb3, hRecOk⟩ := hRec
        refine ⟨hpbF2'.trans hpb3, fun hacc3 lim caps hlim hcomp hcs => ?_⟩
        rw [hdropX, hdropY, List.map_cons, List.map_cons]
        obtain ⟨Ta, Tta, U, hIa, hITa, hRa, hU0⟩ :=
          hPS1Ok hp1T lim caps (Nat.le_trans hpb2.mrLe (Nat.le_trans hpb3.mrLe hlim))
            (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        obtain ⟨Tb, Ttb, V, hIb, hITb, hRb, hV0⟩ :=
          hPS2Ok hp2T lim caps (Nat.le_trans hpb3.mrLe hlim)
            (hpbF1.tcEq ▸ hcomp) (hpbF1.arenaExt.env_eq_get ▸ hcs)
        have h2 := hRecOk hacc3 lim caps hlim (hpbF2'.tcEq ▸ hcomp) (hpbF2'.arenaExt.env_eq_get ▸ hcs)
        have hd32 : w3.fvars.activeDepth = w2.fvars.activeDepth := hpb3.activeDepth_eq
        have hd31 : w3.fvars.activeDepth = w1.fvars.activeDepth := (hpb2.trans hpb3).activeDepth_eq
        rw [hd31,
            (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpbF1.activeExpr_iff _).mpr ha1),
            hpb3.renCanon_eq hpb2.inv' ((hpbF2'.activeExpr_iff _).mpr ha2)]
        rw [hpb2.activeDepth_eq] at hIb hITb hRb
        exact .cons (.proofIrrel hIa hITa hRa hU0 hIb hITb hRb hV0) (by rwa [← hd31])

theorem trySameConstSpineKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (trySameConstSpineKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta trySameConstSpineKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  extract_lets base1
  dsimp only [ConIxWorker.withUnwindApp]
  have hu1 := unwindAppToStackLoop_spec w.arena 1024 w.wm a hw.wmWF hA
  rcases hru1 : unwindAppToStackLoop w.arena 1024 w.wm a with ⟨wm1, h1, ok1⟩
  rw [hru1] at hu1
  dsimp only [Prod.fst, Prod.snd]
  obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu1
  have hwmR1 : (wm1.setArgSp base1).WellFormed :=
    WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hw.wmWF.1)
  have hFail1 : DefEqKhmPost envAt w A B ({ w with wm := wm1.setArgSp base1 }, fallbackVerdict32) :=
    ⟨⟨ArenaExt.refl _, hw.withWm hwmR1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
      rfl, haC1, fun idx hidx => haK1 idx hidx, hpSp1, hpC1,
      fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
      ⟨heS1, heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE1]⟩⟩,
     fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail1) (fun hchk1 => ?_)
  have ⟨hok1F, hct1F⟩ := Bool.or_eq_false_iff.mp hchk1
  have hok1T : ok1 = true := by cases ok1 with | true => rfl | false => exact Bool.noConfusion hok1F
  have hct1T : isConstTag (w.arena.exprTag h1) = true := by
    cases hb : isConstTag (w.arena.exprTag h1) with | true => rfl | false => rw [hb] at hct1F; exact Bool.noConfusion hct1F
  obtain ⟨hh1D, hArgs1D⟩ := hok1 hok1T
  let ar1 := wm1.argSp - base1
  let base2 := wm1.argSp
  let cid1 := w.arena.exprArg0 h1
  let top1 := base1 + ar1 - (1 : UInt32)
  have hu2 := unwindAppToStackLoop_spec w.arena 1024 wm1 b hwm1 hB
  rcases hru2 : unwindAppToStackLoop w.arena 1024 wm1 b with ⟨wm2, h2, ok2⟩
  rw [hru2] at hu2
  dsimp only [Prod.fst, Prod.snd]
  obtain ⟨hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, haLe2, haK2, hok2⟩ := hu2
  have hwmR2 : (wm2.setArgSp base1).WellFormed :=
    WmArea.setArgSp_wf hwm2 (by rw [haC2, haC1]; exact hw.wmWF.1)
  have hFail2 : DefEqKhmPost envAt w A B ({ w with wm := wm2.setArgSp base1 }, fallbackVerdict32) :=
    ⟨⟨ArenaExt.refl _, hw.withWm hwmR2, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
      rfl, haC2.trans haC1,
      fun idx hidx => (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
      hpSp2.trans hpSp1, hpC2.trans hpC1,
      fun _ _ => by dsimp only [WmArea.setArgSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
      ⟨heS2.trans heS1, heC2.trans heC1, fun _ _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heE2, heE1]⟩⟩,
     fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail2) (fun hchk2 => ?_)
  have ⟨hok2F, hct2F⟩ := Bool.or_eq_false_iff.mp hchk2
  have hok2T : ok2 = true := by cases ok2 with | true => rfl | false => exact Bool.noConfusion hok2F
  have hct2T : isConstTag (w.arena.exprTag h2) = true := by
    cases hb : isConstTag (w.arena.exprTag h2) with | true => rfl | false => rw [hb] at hct2F; exact Bool.noConfusion hct2F
  obtain ⟨hh2D, hArgs2D⟩ := hok2 hok2T
  let ar2 := wm2.argSp - base2
  let cid2 := w.arena.exprArg0 h2
  let top2 := base2 + ar2 - (1 : UInt32)
  have hFail2_2 : DefEqKhmPost envAt w A B ({ w with wm := wm2.setArgSp base1 }, (2 : UInt32)) :=
    ⟨hFail2.1, fun h => absurd h (by decide)⟩
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => hFail2_2) (fun hchk3 => ?_)
  have ⟨hcidF, harF⟩ := Bool.or_eq_false_iff.mp hchk3
  have hcidEq : cid1 = cid2 := by
    cases hb : (cid1 == cid2) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (cid1 != cid2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hcidF; exact Bool.noConfusion hcidF
  have harEq : ar1 = ar2 := by
    cases hb : (ar1 == ar2) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (ar1 != ar2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at harF; exact Bool.noConfusion harF
  obtain ⟨us1, hFn1Eq, _, _⟩ := hh1D.const_inv hct1T
  obtain ⟨us2, hFn2Eq, _, _⟩ := hh2D.const_inv hct2T
  let wWm2 := { w with wm := wm2 }
  let st0 := wWm2.toWmState
  have hwWm2 : WorkerInv envAt wWm2 := hw.withWm hwm2
  have hcl := constLvlsIsEquiv_sound st0 h1 h2 hwWm2.toWmLvlState_inv
    (hFn1Eq ▸ hh1D) (hFn2Eq ▸ hh2D) hct1T hct2T
  have hdcCL := constLvlsIsEquiv_caches st0 h1 h2
  rcases hrCL : constLvlsIsEquiv st0 h1 h2 with ⟨st1, lvlsOk⟩
  rw [hrCL] at hcl hdcCL
  have hrCL' : constLvlsIsEquiv
      { arena := w.arena, wm := wm2, rawWhnfC := w.rawWhnfC, deltaC := w.deltaC,
        instC := w.instC, lvlLeqC := w.lvlLeqC, curEpoch := w.curEpoch,
        taskLimit := w.taskLimit, taskCaps := w.taskCaps, maxReadLim := w.maxReadLim } h1 h2 =
      (st1, lvlsOk) := hrCL
  rw [hrCL']
  dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only [Prod.fst, Prod.snd]
  obtain ⟨hext1, hexpr1, hwmS1, hep1, htl1, htc1, hmr1, hlvl1, hlvlsOk⟩ := hcl
  let w1 := w.ofWmState st1
  let cs := w1.arena.env.consts
  let w2 := if cs.isVisibleAt cid1 w1.taskLimit = true then
      w1.noteReadLim (cs.declLimitAt cid1 + (1 : UInt32))
    else w1
  have hpbW1 : WorkerPostBase envAt wWm2 w1 := by
    have h := hwWm2.ofWmLvlState_post hext1 hexpr1 hwmS1
      ⟨congrArg Prod.fst hdcCL, congrArg (fun p => p.2.1) hdcCL, congrArg (fun p => p.2.2) hdcCL⟩
      hep1 htl1 htc1 hmr1 hlvl1
    simpa only [w1, wWm2, ConIxWorker.ofWmState] using h
  have hPostBaseW : ∀ (wX : ConIxWorker), WorkerPostBase envAt w1 wX →
      WorkerPostBase envAt w { wX with wm := wX.wm.setArgSp base1 } := by
    intro wX hpbX
    have hpbAll := hpbW1.trans hpbX
    have hwmXR : (wX.wm.setArgSp base1).WellFormed :=
      WmArea.setArgSp_wf hpbX.inv'.wmWF (by rw [hpbAll.argCapEq]; change base1.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hw.wmWF.1)
    exact ⟨hpbAll.arenaExt, hpbX.inv'.withWm hwmXR, hpbAll.fvarSame, hpbAll.epEq, hpbAll.tlEq, hpbAll.tcEq,
           hpbAll.mrLe, rfl, hpbAll.argCapEq.trans (haC2.trans haC1),
           fun idx hidx => by
             change wX.wm.argAt idx = w.wm.argAt idx
             rw [hpbAll.argKept idx (by change idx.toNat < wm2.argSp.toNat; omega)]
             exact (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
           hpbAll.projSpEq.trans (hpSp2.trans hpSp1), hpbAll.projCapEq.trans (hpC2.trans hpC1),
           fun idx hidx => by
             have ⟨p1, p2, p3⟩ := hpbAll.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
             dsimp only [WmArea.setArgSp]; rw [p1, p2, p3]; change _ ∧ _ ∧ _
             rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
           ⟨hpbAll.envKept.1.trans (heS2.trans heS1), hpbAll.envKept.2.1.trans (heC2.trans heC1),
            fun idx hidx => by
              have h1 := hpbAll.envKept.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heS2, heS1]; exact hidx)
              exact h1.trans (by unfold WmArea.envAt; rw [heE2, heE1])⟩⟩
  refine ite_not_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨hPostBaseW w1 (WorkerPostBase.refl hpbW1.inv'), fun h => absurd h (by decide)⟩)
    (fun hlvlsT => ?_)
  have hLvlsEq : LevelEquivList us1 us2 := hlvlsOk hlvlsT
  rcases hnpm : computeCallSiteNonProofMask w1.arena h1 with ⟨npLo, npHi⟩
  have hnpm' : computeCallSiteNonProofMask st1.arena h1 = (npLo, npHi) := hnpm
  rw [hnpm']
  dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only [Prod.fst, Prod.snd]
  have hpbW12 : WorkerPostBase envAt w1 w2 := by
    dsimp only [w2]
    cases hvis : cs.isVisibleAt cid1 w1.taskLimit with
    | false => rw [ite_false_fs]; exact WorkerPostBase.refl hpbW1.inv'
    | true =>
      rw [ite_true_fs]
      exact (noteReadLim_workerInv hpbW1.inv' (declLimit_succ_le_of_visible hvis).2).1
  have hArgs1W2 : ArgStackDenotes w2.arena w2.wm base1 base2 A.getAppArgs := by
    have h1 := (hArgs1D.mono (hpbW1.arenaExt.trans hpbW12.arenaExt)).agree
      (by rw [hpbW12.argSpEq, hpbW1.argSpEq]; exact haLe2)
      (fun idx hidx => by
        rw [hpbW12.argKept idx (by rw [hpbW1.argSpEq]; exact Nat.lt_of_lt_of_le hidx haLe2),
            hpbW1.argKept idx (Nat.lt_of_lt_of_le hidx haLe2)]
        exact haK2 idx hidx)
    exact h1
  have hArgs2W2 : ArgStackDenotes w2.arena w2.wm base2 w2.wm.argSp B.getAppArgs := by
    have hspEq : w2.wm.argSp = wm2.argSp := hpbW12.argSpEq.trans hpbW1.argSpEq
    rw [hspEq]
    exact (hArgs2D.mono (hpbW1.arenaExt.trans hpbW12.arenaExt)).agree
      (by rw [hspEq]; exact Nat.le_refl _)
      (fun idx hidx => by
        rw [hpbW12.argKept idx (by rw [hpbW1.argSpEq]; exact hidx),
            hpbW1.argKept idx hidx])
  have har1Nat : ar1.toNat = A.getAppArgs.length := by
    have h1 := hArgs1D.2.2.1; dsimp only [ar1]; rw [u32_sub_toNat_fs haLe1]; omega
  have har2Nat : ar2.toNat = B.getAppArgs.length := by
    have h1 := hArgs2D.2.2.1; dsimp only [ar2]; rw [u32_sub_toNat_fs haLe2]; omega
  have hTop1Eq : top1 = base2 - (1 : UInt32) := by
    have hlt32 := wm1.argSp.toNat_lt
    have hba : base1 + ar1 = base2 := u32_eq_of_toNat_eq_fs (by
      dsimp only [base1, ar1, base2]
      rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe1]; omega), u32_sub_toNat_fs haLe1]; omega)
    dsimp only [top1]; rw [hba]
  have hTop2Eq : top2 = w2.wm.argSp - (1 : UInt32) := by
    have hspEq : w2.wm.argSp = wm2.argSp := hpbW12.argSpEq.trans hpbW1.argSpEq
    have h1 : base2 + ar2 = wm2.argSp := u32_eq_of_toNat_eq_fs (by
      have hlt32 := wm2.argSp.toNat_lt
      dsimp only [ar2, base2]
      rw [u32_add_toNat_fs (by rw [u32_sub_toNat_fs haLe2]; omega), u32_sub_toNat_fs haLe2]; omega)
    dsimp only [top2]; rw [h1, hspEq]
  have hAeq : A = Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us1) A.getAppArgs := by
    rw [← hFn1Eq]; exact (mkAppN_getAppFn_getAppArgs A).symm
  have hBeq : B = Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us2) B.getAppArgs := by
    rw [hcidEq, ← hFn2Eq]; exact (mkAppN_getAppFn_getAppArgs B).symm
  have hActAArgs : ∀ x ∈ A.getAppArgs, ActiveExpr w.fvars x :=
    fun x hx => fVarsOrdered_getAppArgs hActA x hx
  have hActBArgs : ∀ x ∈ B.getAppArgs, ActiveExpr w.fvars x :=
    fun x hx => fVarsOrdered_getAppArgs hActB x hx
  have hLenAB : A.getAppArgs.length = B.getAppArgs.length := by rw [← har1Nat, harEq, har2Nat]
  have hSlots : PairSlotsDenote w2.arena w2.wm w2.fvars top1 top2 ar1.toNat 0 A.getAppArgs B.getAppArgs := by
    refine ⟨har1Nat.symm, by rw [← har2Nat, harEq], Nat.zero_le _, fun j hj _ => ?_⟩
    have h1 := hArgs1W2.2.2.2 j (by omega)
    have h2 := hArgs2W2.2.2.2 j (by omega)
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt1 : (top1 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
      rw [hTop1Eq]
      have hb2Le : base2.toNat ≤ w2.wm.argSp.toNat := by rw [hpbW12.argSpEq, hpbW1.argSpEq]; exact haLe2
      have h1' := hArgs1W2.1; have hlen1 := hArgs1W2.2.2.1
      have hlt32 := base2.toNat_lt
      have hs1 : (base2 - (1 : UInt32)).toNat = base2.toNat - 1 := u32_sub_toNat_fs (by omega)
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    have hlt2 : (top2 - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
      rw [hTop2Eq]
      have h1' := hArgs2W2.1; have hlen2 := hArgs2W2.2.2.1
      have hlt32 := w2.wm.argSp.toNat_lt
      have hs1 : (w2.wm.argSp - (1 : UInt32)).toNat = w2.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    exact ⟨hlt1, hlt2, by rw [hTop1Eq]; exact h1,
           ((hpbW1.trans hpbW12).activeExpr_iff _).mpr (hActAArgs _ (List.getElem_mem (by omega))),
           by rw [hTop2Eq]; exact h2,
           ((hpbW1.trans hpbW12).activeExpr_iff _).mpr (hActBArgs _ (List.getElem_mem (by omega)))⟩
  have hML := ih.hMaskedLoop w2 top1 top2 npLo npHi ar1.toNat 0 A.getAppArgs B.getAppArgs hpbW12.inv' hSlots (Nat.zero_le _)
  rcases hrML : defEqConstSpineMaskedLoop fuel w2 top1 top2 npLo npHi ar1.toNat 0 with ⟨w3, okSpine⟩
  rw [hrML] at hML
  refine (show DefEqKhmPost envAt w A B
      ({ w3 with wm := w3.wm.setArgSp base1 },
       if (okSpine == acceptVerdict32) = true then acceptVerdict32 else (2 : UInt32)) → _ from by
    intro hGoal
    have hEq : (let p := defEqConstSpineMaskedLoop fuel w2 top1 top2 npLo npHi ar1.toNat 0
        ({ p.1 with wm := p.1.wm.setArgSp base1 },
         if (p.2 == acceptVerdict32) = true then acceptVerdict32 else (2 : UInt32))) =
        ({ w3 with wm := w3.wm.setArgSp base1 },
         if (okSpine == acceptVerdict32) = true then acceptVerdict32 else (2 : UInt32)) := by
      rw [hrML]
    exact hEq.symm ▸ hGoal) ?_
  obtain ⟨hpb3, hMLOk⟩ := hML
  refine ⟨hPostBaseW w3 (hpbW12.trans hpb3), fun hacc lim caps hlim hcomp hcs => ?_⟩
  have hokSpine : okSpine = acceptVerdict32 := by
    by_cases hsp : (okSpine == acceptVerdict32) = true
    · exact (beqU32_eq_true _ _).mp hsp
    · rw [ite_eq_right hsp] at hacc; exact absurd hacc (by decide)
  have hListRev := hMLOk hokSpine lim caps hlim ((hpbW1.trans hpbW12).tcEq ▸ hcomp)
    ((hpbW1.trans hpbW12).arenaExt.env_eq_get ▸ hcs)
  rw [List.drop_zero, List.drop_zero, List.map_reverse, List.map_reverse] at hListRev
  have hList : KhmDefEqList (envAt lim) w3.fvars.activeDepth.toNat
      (A.getAppArgs.map (renCanon w3.fvars)) (B.getAppArgs.map (renCanon w3.fvars)) := by
    simpa only [List.reverse_reverse] using khmDefEqList_reverse hListRev
  have hrcA : renCanon w3.fvars A =
      Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us1) (A.getAppArgs.map (renCanon w3.fvars)) := by
    conv => lhs; rw [hAeq]
    unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
  have hrcB : renCanon w3.fvars B =
      Expr.mkAppN (.const (w.arena.env.keyOfCid cid1) us2) (B.getAppArgs.map (renCanon w3.fvars)) := by
    conv => lhs; rw [hBeq]
    unfold renCanon; rw [zeta_mkAppN, renFVarExpr_eq_renFV, Expr.renFV_mkAppN, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; exact (renFVarExpr_eq_renFV _ (zeta x)).symm
  change KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars A) (renCanon w3.fvars B)
  rw [hrcA, hrcB]
  exact khmDefEq_mkAppN (.const hLvlsEq) hList

private theorem setWorkerArgSp_eq_fs (w : ConIxWorker) (wm : WmArea) (ab : UInt32) :
    setWorkerArgSp w wm ab = { w with wm := wm.setArgSp ab } := by
  cases w; rfl

private theorem withUnwindApp_eq_fs (w : ConIxWorker) (fuel : Nat) (e : ExprId) :
    w.withUnwindApp fuel e =
      match unwindAppToStackLoop w.arena fuel w.wm e with
      | (wm1, hd, ok) => ({ w with wm := wm1 }, hd, ok) := by
  cases w; rfl

private theorem withPushEtaProjs_eq_fs (w : ConIxWorker) (structCid y : ExprId) (n : Nat) :
    w.withPushEtaProjs structCid y n =
      match pushEtaProjsLoop structCid y w.curEpoch n w.arena w.wm with
      | (arP, wmP, ok) => ({ w with arena := arP, wm := wmP }, ok) := by
  cases w; rfl

private theorem runConstLvlsIsEquivSelf_eq_fs (w : ConIxWorker) (h1 h2 : ExprId) :
    w.runConstLvlsIsEquivSelf h1 h2 = w.runConstLvlsIsEquiv w.wm h1 h2 := by
  cases w; rfl

private theorem withOpenBinderEta_eq_fs (w : ConIxWorker) (fuel : Nat) (dom body1 other : ExprId) :
    w.withOpenBinderEta fuel dom body1 other =
      match w.fvars.openBinder w.arena dom w.curEpoch false with
      | (fv1, openRes) =>
        if isSentinel32 openRes.fvarExpr = true then
          ({ w with arena := openRes.arena, fvars := fv1 }, fallbackSentinel32, fallbackSentinel32)
        else
          match wmInst1 fuel openRes.arena w.wm body1 openRes.fvarExpr w.curEpoch with
          | (ar1, wm1, b1Open) =>
            match (if isSentinel32 b1Open = true then (ar1, fallbackSentinel32)
                   else ar1.mkApp other openRes.fvarExpr w.curEpoch) with
            | (ar2, appOther) =>
              if isSentinel32 appOther = true then
                ({ w with arena := ar2, wm := wm1, fvars := fv1.closeBinder }, b1Open, fallbackSentinel32)
              else
                ({ w with arena := ar2, wm := wm1, fvars := fv1 }, b1Open, appOther) := by
  cases w; rfl

private theorem tryProofIrrelOrUnitKhm_structEta_tail_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    (w1 wE2 wE6 : ConIxWorker) (wm1 wm2 : WmArea)
    (y : ExprId) (X Y Tb Wtb InstTy IndTyRaw : Expr .anon)
    (usX usT : List Level) (ctorCid structCid tblIdx cnP cnF : UInt32) (nLvls : Nat)
    (hpb12 : WorkerPostBase envAt w1 wE2)
    (hY : ExprDenotes w1.arena y Y) (hActX : ActiveExpr w1.fvars X) (hActY : ActiveExpr w1.fvars Y)
    (hActTb : ActiveExpr wE2.fvars Tb) (hActWtb : ActiveExpr wE2.fvars Wtb)
    (hActInst : ActiveExpr wE6.fvars InstTy)
    (haC1 : wm1.argCap = wE2.wm.argCap) (heE1 : wm1.envExprs = wE2.wm.envExprs)
    (heS1 : wm1.envSp = wE2.wm.envSp) (heC1 : wm1.envCap = wE2.wm.envCap)
    (hpSt1 : wm1.projStruct = wE2.wm.projStruct) (hpFd1 : wm1.projField = wE2.wm.projField)
    (hpMk1 : wm1.projArgMark = wE2.wm.projArgMark) (hpSp1 : wm1.projSp = wE2.wm.projSp)
    (hpC1 : wm1.projCap = wE2.wm.projCap) (haLe1 : wE2.wm.argSp.toNat ≤ wm1.argSp.toNat)
    (haK1 : ∀ idx : UInt32, idx.toNat < wE2.wm.argSp.toNat → wm1.argAt idx = wE2.wm.argAt idx)
    (haC2 : wm2.argCap = wm1.argCap) (heE2 : wm2.envExprs = wm1.envExprs)
    (heS2 : wm2.envSp = wm1.envSp) (heC2 : wm2.envCap = wm1.envCap)
    (hpSt2 : wm2.projStruct = wm1.projStruct) (hpFd2 : wm2.projField = wm1.projField)
    (hpMk2 : wm2.projArgMark = wm1.projArgMark) (hpSp2 : wm2.projSp = wm1.projSp)
    (hpC2 : wm2.projCap = wm1.projCap) (haLe2 : wm1.argSp.toNat ≤ wm2.argSp.toNat)
    (haK2 : ∀ idx : UInt32, idx.toNat < wm1.argSp.toNat → wm2.argAt idx = wm1.argAt idx)
    (hReset : ∀ wZ : ConIxWorker, WorkerPostBase envAt { wE2 with wm := wm2 } wZ →
      WorkerPostBase envAt w1 { wZ with wm := wZ.wm.setArgSp wE2.wm.argSp })
    (hpb36 : WorkerPostBase envAt { wE2 with wm := wm2 } wE6)
    (hArgsXD : ArgStackDenotes wE2.arena wm1 wE2.wm.argSp wm1.argSp X.getAppArgs)
    (hArgsTD : ArgStackDenotes wE2.arena wm2 wm1.argSp wm2.argSp Wtb.getAppArgs)
    (hvisS : wE2.arena.env.consts.isVisibleAt structCid wE2.taskLimit = true)
    (hvisC : wE2.arena.env.consts.isVisibleAt ctorCid wE2.taskLimit = true)
    (hkS : cmetaKind (wE2.arena.env.consts.meta0At structCid) = ckindInd)
    (hkC : cmetaKind (wE2.arena.env.consts.meta0At ctorCid) = ckindCtor)
    (hEtaBit : (wE2.arena.env.consts.aux0At structCid &&& indCapEta) ≠ (0 : UInt32))
    (htblEq : wE2.arena.env.consts.aux1At structCid = tblIdx)
    (htbl0 : tblIdx ≠ (0 : UInt32))
    (htblLt : tblIdx.toNat < wE2.arena.env.projTbls.structCid.size)
    (hptCtor : ((wE2.arena.env.projTbls.ctorCid.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = ctorCid)
    (hcnPEq : ((wE2.arena.env.projTbls.numParams.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = cnP)
    (hcnFEq : ((wE2.arena.env.projTbls.numFields.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = cnF)
    (hhiC : hi16 (wE2.arena.env.consts.aux0At ctorCid) = cnP)
    (hloC : lo16 (wE2.arena.env.consts.aux0At ctorCid) = cnF)
    (hFpos : 0 < cnF.toNat)
    (harT : wm2.argSp - wm1.argSp = cnP)
    (hArXSum : (wm1.argSp - wE2.wm.argSp).toNat = cnP.toNat + cnF.toNat)
    (hLenX : X.getAppArgs.length = cnP.toNat + cnF.toNat)
    (hLenW : Wtb.getAppArgs.length = cnP.toNat)
    (hFnXEq : X.getAppFn = .const (wE2.arena.env.keyOfCid ctorCid) usX)
    (hFnTEq : Wtb.getAppFn = .const (wE2.arena.env.keyOfCid structCid) usT)
    (hUsTLen : usT.length = (cmetaNumLvls (wE2.arena.env.consts.meta0At structCid)).toNat)
    (hnLvlsEq : nLvls = (cmetaNumLvls (wE2.arena.env.consts.meta0At structCid)).toNat)
    (hLvlsEq : ∀ φ, Level.EvalEqList φ usX usT)
    (hInfY : ∀ lim caps, wE2.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmInferLE_C (envAt lim) .io wE2.fvars.activeDepth.toNat (renCanon wE2.fvars Y) (renCanon wE2.fvars Tb))
    (hRedTb : ∀ lim caps, wE2.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wE2.fvars.activeDepth.toNat (renCanon wE2.fvars Tb) (renCanon wE2.fvars Wtb))
    (hIndInstS : ∀ {lim : UInt32} (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
      wE2.arena.env.consts.isVisibleAt structCid lim = true →
      (envAt lim).find? (wE2.arena.env.keyOfCid structCid) = some (.indInfo cvT caps) →
      IndTyRaw.instantiateLevelParams (List.range usT.length) usT =
        cvT.type.instantiateLevelParams cvT.levelParams usT)
    (hInstNL : NoLetE InstTy)
    (hInstLE : LevelEquivExpr (IndTyRaw.instantiateLevelParams (List.range nLvls) usT) InstTy)
    (hCertRes : ∀ lim caps, wE6.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmCerts (envAt lim) wE6.fvars.activeDepth.toNat false (renCanon wE6.fvars InstTy)
        (Wtb.getAppArgs.map (renCanon wE6.fvars))) :
    DefEqKhmPost envAt w1 X Y
      (let aBase := wE2.wm.argSp
       let arX := wm1.argSp - aBase
       let tBase := wm1.argSp
       let cs := wE2.arena.env.consts
       whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
         (checkArgSlicesDefEq fuel wE6
           (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0)
         fun wE7 okParams =>
         if (okParams != acceptVerdict32) = true then
           (setWorkerArgSp wE7 wE7.wm aBase, fallbackVerdict32)
         else
           let pBase := wE7.wm.argSp
           inferSpineWalkKhm.match_3 (fun _ => ConIxWorker × UInt32)
             (wE7.withPushEtaProjs structCid y cnF.toNat)
             fun wE7p okPush =>
             if (!okPush) = true then
               (setWorkerArgSp wE7p wE7p.wm aBase, fallbackVerdict32)
             else
               whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                 (checkArgSlicesDefEq fuel wE7p
                   (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0)
                 fun wE8 okFields =>
                 let wE8R := setWorkerArgSp wE8 wE8.wm aBase
                 if (okFields != acceptVerdict32) = true then (wE8R, fallbackVerdict32)
                 else
                   let wE9 := (wE8R.noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))).noteReadLim
                     (cs.declLimitAt structCid + (1 : UInt32))
                   (wE9, acceptVerdict32)) := by
  extract_lets aBase arX tBase cs
  have hArXNat : arX.toNat = wm1.argSp.toNat - wE2.wm.argSp.toNat := u32_sub_toNat_fs haLe1
  have hArTNat : cnP.toNat = wm2.argSp.toNat - wm1.argSp.toNat := by
    rw [← harT]; exact u32_sub_toNat_fs haLe2
  have hWm1Diff : wm1.argSp.toNat - wE2.wm.argSp.toNat = cnP.toNat + cnF.toNat := by
    rw [← hArXNat]; exact hArXSum
  have h1Eq : aBase + arX = wm1.argSp := u32_eq_of_toNat_eq_fs (by
    change (wE2.wm.argSp + arX).toNat = wm1.argSp.toNat
    rw [u32_add_toNat_fs (by have := wm1.argSp.toNat_lt; omega), hArXNat]; omega)
  have h2Eq : tBase + cnP = wm2.argSp := u32_eq_of_toNat_eq_fs (by
    change (wm1.argSp + cnP).toNat = wm2.argSp.toNat
    rw [u32_add_toNat_fs (by have := wm2.argSp.toNat_lt; omega), hArTNat]; omega)
  have h1Nat : (1 : UInt32).toNat = 1 := rfl
  have hSlotsP : PairSlotsDenote wE6.arena wE6.wm wE6.fvars (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32))
      cnP.toNat 0 (X.getAppArgs.take cnP.toNat) Wtb.getAppArgs := by
    refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega)], hLenW, Nat.zero_le _, fun j hj _ => ?_⟩
    have hLt1 : (wm1.argSp - (1 : UInt32) - UInt32.ofNat j).toNat < wm1.argSp.toNat := by
      have hs1 : (wm1.argSp - (1 : UInt32)).toNat = wm1.argSp.toNat - 1 := by
        rw [u32_sub_toNat_fs (by omega), h1Nat]
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega
    have hLt2 : (wm2.argSp - (1 : UInt32) - UInt32.ofNat j).toNat < wm2.argSp.toNat := by
      have hs2 : (wm2.argSp - (1 : UInt32)).toNat = wm2.argSp.toNat - 1 := by
        rw [u32_sub_toNat_fs (by omega), h1Nat]
      rw [u32_sub_toNat_fs (by rw [hs2, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega),
          hs2, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega
    rw [h1Eq, h2Eq]
    refine ⟨by rw [hpb36.argSpEq]; change _ < wm2.argSp.toNat; omega,
            by rw [hpb36.argSpEq]; exact hLt2, ?_, ?_, ?_, ?_⟩
    · rw [hpb36.argKept _ (by change _ < wm2.argSp.toNat; omega), haK2 _ hLt1, List.getElem_take]
      exact (hArgsXD.2.2.2 j (by omega)).mono hpb36.arenaExt
    · rw [List.getElem_take]
      exact fVarsOrdered_getAppArgs (((hpb12.fvarSame.trans hpb36.fvarSame).activeExpr_iff X).mpr hActX) _ (List.getElem_mem _)
    · rw [hpb36.argKept _ hLt2]
      exact (hArgsTD.2.2.2 j (hLenW.symm ▸ hj)).mono hpb36.arenaExt
    · exact fVarsOrdered_getAppArgs ((hpb36.fvarSame.activeExpr_iff Wtb).mpr hActWtb) _ (List.getElem_mem _)
  have hPar := ih.hSlices wE6 (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0
    (X.getAppArgs.take cnP.toNat) Wtb.getAppArgs hpb36.inv' hSlotsP
  rcases hrPar : checkArgSlicesDefEq fuel wE6 (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0 with ⟨wE7, okParams⟩
  rw [hrPar] at hPar; delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb67, hParOk⟩ := hPar
  have hpb37 := hpb36.trans hpb67
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset wE7 hpb37, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hParF => ?_)
  have hParAcc : okParams = acceptVerdict32 := by
    cases hb : (okParams == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okParams != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hParF; exact Bool.noConfusion hParF
  extract_lets pBase
  rw [withPushEtaProjs_eq_fs]
  have hPush := pushEtaProjsLoop_sound structCid y wE7.curEpoch cnF.toNat wE7.arena wE7.wm cnF.toNat_lt
    hpb37.inv'.arenaInv hpb37.inv'.wmWF (hY.mono (hpb12.arenaExt.trans hpb37.arenaExt))
  rcases hrPush : pushEtaProjsLoop structCid y wE7.curEpoch cnF.toNat wE7.arena wE7.wm with ⟨arP, wmP, okPush⟩
  rw [hrPush] at hPush; delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
  obtain ⟨hextP, hiP, hwmP, haCP, heEP, heSP, heCP, hpStP, hpFdP, hpMkP, hpSpP, hpCP, _, _, _, haLeP, haKP, hPushOk⟩ := hPush
  have hResetP : ∀ wZ : ConIxWorker, WorkerPostBase envAt { wE7 with arena := arP, wm := wmP } wZ →
      WorkerPostBase envAt w1 { wZ with wm := wZ.wm.setArgSp aBase } := by
    intro wZ hpbZ
    have hpb7Z : WorkerPostBase envAt wE7 { wZ with wm := wZ.wm.setArgSp pBase } :=
      ⟨hextP.trans hpbZ.arenaExt,
       hpbZ.inv'.withWm (WmArea.setArgSp_wf hpbZ.inv'.wmWF (by rw [hpbZ.argCapEq]; change pBase.toNat ≤ wmP.argCap.toNat; rw [haCP]; exact hpb37.inv'.wmWF.1)),
       hpbZ.fvarSame, hpbZ.epEq, hpbZ.tlEq, hpbZ.tcEq, hpbZ.mrLe,
       rfl, hpbZ.argCapEq.trans haCP,
       fun idx hidx => by
         change wZ.wm.argAt idx = wE7.wm.argAt idx
         rw [hpbZ.argKept idx (by change idx.toNat < wmP.argSp.toNat; omega)]
         exact haKP idx hidx,
       hpbZ.projSpEq.trans hpSpP, hpbZ.projCapEq.trans hpCP,
       fun idx hidx => by
         have ⟨p1, p2, p3⟩ := hpbZ.projKept idx (by change idx < wmP.projSp.toNat; rw [hpSpP]; exact hidx)
         dsimp only [WmArea.setArgSp]; rw [p1, p2, p3, hpStP, hpFdP, hpMkP]; exact ⟨rfl, rfl, rfl⟩,
       ⟨hpbZ.envKept.1.trans heSP, hpbZ.envKept.2.1.trans heCP,
        fun idx hidx => (hpbZ.envKept.2.2 idx (by change idx.toNat < wmP.envSp.toNat; rw [heSP]; exact hidx)).trans
          (by unfold WmArea.envAt; rw [heEP])⟩⟩
    have hpb3Z := hpb37.trans hpb7Z
    have hwmZR : (wZ.wm.setArgSp aBase).WellFormed :=
      WmArea.setArgSp_wf hpbZ.inv'.wmWF (by rw [hpbZ.argCapEq]; change aBase.toNat ≤ wmP.argCap.toNat; rw [haCP, hpb37.argCapEq]; change aBase.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hpb12.inv'.wmWF.1)
    have hpb2Z : WorkerPostBase envAt wE2 { wZ with wm := wZ.wm.setArgSp aBase } :=
      ⟨hpb3Z.arenaExt, hpbZ.inv'.withWm hwmZR, hpb3Z.fvarSame, hpb3Z.epEq, hpb3Z.tlEq, hpb3Z.tcEq, hpb3Z.mrLe,
       rfl, hpb3Z.argCapEq.trans (haC2.trans haC1),
       fun idx hidx => by
         change wZ.wm.argAt idx = wE2.wm.argAt idx
         have h1 := hpb3Z.argKept idx (by change idx.toNat < wm2.argSp.toNat; omega)
         dsimp only [WmArea.setArgSp] at h1
         exact h1.trans ((haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx)),
       hpb3Z.projSpEq.trans (hpSp2.trans hpSp1), hpb3Z.projCapEq.trans (hpC2.trans hpC1),
       fun idx hidx => by
         have ⟨p1, p2, p3⟩ := hpb3Z.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
         dsimp only [WmArea.setArgSp] at p1 p2 p3 ⊢
         rw [p1, p2, p3, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
       ⟨hpb3Z.envKept.1.trans (heS2.trans heS1), hpb3Z.envKept.2.1.trans (heC2.trans heC1),
        fun idx hidx => (hpb3Z.envKept.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heS2, heS1]; exact hidx)).trans
          (by unfold WmArea.envAt; rw [heE2, heE1])⟩⟩
    exact hpb12.trans hpb2Z
  have hwP : WorkerInv envAt { wE7 with arena := arP, wm := wmP } := hpb37.inv'.withArenaWm hextP hiP hwmP
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hResetP { wE7 with arena := arP, wm := wmP } (WorkerPostBase.refl hwP), fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    (fun hokPF => ?_)
  have hokPT : okPush = true := by cases okPush <;> simp at hokPF ⊢
  obtain ⟨hspP, hProjAt⟩ := hPushOk hokPT
  let projList : List (Expr .anon) := (List.range cnF.toNat).map fun j => .proj (wE2.arena.env.keyOfCid structCid) j Y
  have hSlotsF : PairSlotsDenote arP wmP wE7.fvars (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32))
      cnF.toNat 0 (X.getAppArgs.drop cnP.toNat) projList := by
    refine ⟨by rw [List.length_drop]; omega, by simp [projList], Nat.zero_le _, fun j hj _ => ?_⟩
    have hidxA : aBase + cnF - (1 : UInt32) - UInt32.ofNat j = wm1.argSp - (1 : UInt32) - UInt32.ofNat (cnP.toNat + j) :=
      u32_eq_of_toNat_eq_fs (by
        have haB : aBase.toNat = wE2.wm.argSp.toNat := rfl
        have haLt32 : aBase.toNat + cnF.toNat < 2 ^ 32 := by have := wm1.argSp.toNat_lt; omega
        have h1 : (aBase + cnF).toNat = aBase.toNat + cnF.toNat := u32_add_toNat_fs haLt32
        have h2 : (aBase + cnF - (1 : UInt32)).toNat = aBase.toNat + cnF.toNat - 1 := by
          rw [u32_sub_toNat_fs (a := aBase + cnF) (b := (1 : UInt32)) (by rw [h1, h1Nat]; omega), h1, h1Nat]
        have h3 : (wm1.argSp - (1 : UInt32)).toNat = wm1.argSp.toNat - 1 := by
          rw [u32_sub_toNat_fs (a := wm1.argSp) (b := (1 : UInt32)) (by omega), h1Nat]
        rw [u32_sub_toNat_fs (a := aBase + cnF - (1 : UInt32)) (b := UInt32.ofNat j)
              (by rw [h2, u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega)]; omega),
            u32_sub_toNat_fs (a := wm1.argSp - (1 : UInt32)) (b := UInt32.ofNat (cnP.toNat + j))
              (by rw [h3, u32_ofNat_toNat_fs (by have := wm1.argSp.toNat_lt; omega)]; omega),
            h2, h3, u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega),
            u32_ofNat_toNat_fs (by have := wm1.argSp.toNat_lt; omega)]
        omega)
    have hLtA1 : (wm1.argSp - (1 : UInt32) - UInt32.ofNat (cnP.toNat + j)).toNat < wm1.argSp.toNat := by
      have hs1 : (wm1.argSp - (1 : UInt32)).toNat = wm1.argSp.toNat - 1 := by
        rw [u32_sub_toNat_fs (a := wm1.argSp) (b := (1 : UInt32)) (by omega), h1Nat]
      rw [u32_sub_toNat_fs (a := wm1.argSp - (1 : UInt32)) (b := UInt32.ofNat (cnP.toNat + j))
            (by rw [hs1, u32_ofNat_toNat_fs (by have := wm1.argSp.toNat_lt; omega)]; omega),
          hs1, u32_ofNat_toNat_fs (by have := wm1.argSp.toNat_lt; omega)]; omega
    have hidxP : pBase + cnF - (1 : UInt32) - UInt32.ofNat j = pBase + UInt32.ofNat (cnF.toNat - 1 - j) :=
      u32_eq_of_toNat_eq_fs (by
        have hpB : pBase.toNat = wE7.wm.argSp.toNat := rfl
        have hpLt32 : pBase.toNat + cnF.toNat < 2 ^ 32 := by have := wmP.argSp.toNat_lt; omega
        have h1 : (pBase + cnF).toNat = pBase.toNat + cnF.toNat := u32_add_toNat_fs hpLt32
        have h2 : (pBase + cnF - (1 : UInt32)).toNat = pBase.toNat + cnF.toNat - 1 := by
          rw [u32_sub_toNat_fs (a := pBase + cnF) (b := (1 : UInt32)) (by rw [h1, h1Nat]; omega), h1, h1Nat]
        rw [u32_sub_toNat_fs (a := pBase + cnF - (1 : UInt32)) (b := UInt32.ofNat j)
              (by rw [h2, u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega)]; omega),
            u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega)]; omega),
            h2, u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega),
            u32_ofNat_toNat_fs (by have := cnF.toNat_lt; omega)]; omega)
    obtain ⟨hLtP, hPjD⟩ := hProjAt j hj
    rw [hpb37.arenaExt.env_eq_get] at hPjD
    have hsp7 : wE7.wm.argSp = wm2.argSp := hpb37.argSpEq
    refine ⟨by rw [hidxA]; change _ < wmP.argSp.toNat; rw [hsp7] at haLeP; omega,
            by rw [hidxP]; exact hLtP, ?_, ?_, ?_, ?_⟩
    · rw [hidxA, haKP _ (by change _ < wE7.wm.argSp.toNat; rw [hpb37.argSpEq]; change _ < wm2.argSp.toNat; omega),
          hpb37.argKept _ (by change _ < wm2.argSp.toNat; omega), haK2 _ hLtA1, List.getElem_drop]
      exact (hArgsXD.2.2.2 (cnP.toNat + j) (by omega)).mono (hpb37.arenaExt.trans hextP)
    · rw [List.getElem_drop]
      exact fVarsOrdered_getAppArgs (((hpb12.fvarSame.trans hpb37.fvarSame).activeExpr_iff X).mpr hActX) _ (List.getElem_mem _)
    · rw [hidxP]; simp only [projList, List.getElem_map, List.getElem_range]; exact hPjD
    · simp only [projList, List.getElem_map, List.getElem_range]
      exact ((hpb12.fvarSame.trans hpb37.fvarSame).activeExpr_iff Y).mpr hActY
  have hFld := ih.hSlices { wE7 with arena := arP, wm := wmP }
    (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0
    (X.getAppArgs.drop cnP.toNat) projList hwP hSlotsF
  rcases hrFld : checkArgSlicesDefEq fuel { wE7 with arena := arP, wm := wmP }
      (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0 with ⟨wE8, okFields⟩
  rw [hrFld] at hFld; rw [prod_casesOn_mk_fs]
  rw [setWorkerArgSp_eq_fs]
  obtain ⟨hpb78, hFldOk⟩ := hFld
  let wE8R := { wE8 with wm := wE8.wm.setArgSp aBase }
  have hpb18R := hResetP wE8 hpb78
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => ⟨hpb18R, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hFldF => ?_)
  have hFldAcc : okFields = acceptVerdict32 := by
    cases hb : (okFields == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okFields != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hFldF; exact Bool.noConfusion hFldF
  have hvisC8 : wE8R.arena.env.consts.isVisibleAt ctorCid wE8R.taskLimit = true := by
    rw [hpb18R.tlEq, ← hpb12.tlEq, hpb18R.arenaExt.env_eq_get, ← hpb12.arenaExt.env_eq_get]; exact hvisC
  have hvisS8 : wE8R.arena.env.consts.isVisibleAt structCid wE8R.taskLimit = true := by
    rw [hpb18R.tlEq, ← hpb12.tlEq, hpb18R.arenaExt.env_eq_get, ← hpb12.arenaExt.env_eq_get]; exact hvisS
  have hdlC : wE8R.arena.env.consts.declLimitAt ctorCid = cs.declLimitAt ctorCid := by
    rw [hpb18R.arenaExt.env_eq_get, ← hpb12.arenaExt.env_eq_get]
  have hdlS : wE8R.arena.env.consts.declLimitAt structCid = cs.declLimitAt structCid := by
    rw [hpb18R.arenaExt.env_eq_get, ← hpb12.arenaExt.env_eq_get]
  obtain ⟨hpbN1, _, _, _, hmrN1⟩ := noteReadLim_workerInv (lim := cs.declLimitAt ctorCid + (1 : UInt32))
    hpb18R.inv' (by rw [← hdlC]; exact (declLimit_succ_le_of_visible hvisC8).2)
  let wE8a := wE8R.noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))
  obtain ⟨hpbN2, _, _, _, hmrN2⟩ := noteReadLim_workerInv (lim := cs.declLimitAt structCid + (1 : UInt32))
    hpbN1.inv' (by
      change (cs.declLimitAt structCid + (1 : UInt32)).toNat ≤ wE8a.taskLimit.toNat
      rw [hpbN1.tlEq, ← hdlS]; exact (declLimit_succ_le_of_visible hvisS8).2)
  let wE9 := wE8a.noteReadLim (cs.declLimitAt structCid + (1 : UInt32))
  have hpb19 := (hpb18R.trans hpbN1).trans hpbN2
  refine ⟨hpb19, fun _ lim caps hlim hcomp hcs => ?_⟩
  have hlimC : (cs.declLimitAt ctorCid + (1 : UInt32)).toNat ≤ lim.toNat :=
    Nat.le_trans hmrN1 (Nat.le_trans hpbN2.mrLe hlim)
  have hlimS : (cs.declLimitAt structCid + (1 : UInt32)).toNat ≤ lim.toNat := Nat.le_trans hmrN2 hlim
  have hvisCLim : cs.isVisibleAt ctorCid lim = true := isVisibleAt_of_declLimit_succ_le hvisC hlimC
  have hvisSLim : cs.isVisibleAt structCid lim = true := isVisibleAt_of_declLimit_succ_le hvisS hlimS
  have hlim8 : wE8.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans (hpbN1.trans hpbN2).mrLe hlim
  have hlim7 : wE7.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb78.mrLe hlim8
  have hlim6 : wE6.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb67.mrLe hlim7
  have hlim2 : wE2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb36.mrLe hlim6
  have hInfY' := hInfY lim caps hlim2 hcomp hcs
  have hRedTb' := hRedTb lim caps hlim2 hcomp hcs
  have hCert' := hCertRes lim caps hlim6 hcomp hcs
  have hPar' := hParOk hParAcc lim caps hlim7
    ((hpb36.tcEq.trans hpb12.tcEq) ▸ hcomp) ((hpb36.arenaExt.env_eq_get.trans hpb12.arenaExt.env_eq_get) ▸ hcs)
  have hFld' := hFldOk hFldAcc lim caps hlim8
    ((hpb37.tcEq.trans hpb12.tcEq) ▸ hcomp) (by
      rw [hextP.env_eq_get, hpb37.arenaExt.env_eq_get, hpb12.arenaExt.env_eq_get]; exact hcs)
  simp only [List.drop_zero] at hPar' hFld'
  have hfs89 : FVarSameActive wE8.fvars wE9.fvars := hpbN1.fvarSame.trans hpbN2.fvarSame
  have hfs79 : FVarSameActive wE7.fvars wE9.fvars := hpb78.fvarSame.trans hfs89
  have hfs69 : FVarSameActive wE6.fvars wE9.fvars := hpb67.fvarSame.trans hfs79
  have hfs29 : FVarSameActive wE2.fvars wE9.fvars := hpb36.fvarSame.trans hfs69
  have hep89 : wE9.curEpoch = wE8.curEpoch := hpbN2.epEq.trans hpbN1.epEq
  have hep79 : wE9.curEpoch = wE7.curEpoch := hep89.trans hpb78.epEq
  have hep69 : wE9.curEpoch = wE6.curEpoch := hep79.trans hpb67.epEq
  have hep29 : wE9.curEpoch = wE2.curEpoch := hep69.trans hpb36.epEq
  have hRcEq : ∀ {wA : ConIxWorker} (hwA : WorkerInv envAt wA) (hsa : FVarSameActive wA.fvars wE9.fvars)
      (hep : wE9.curEpoch = wA.curEpoch) {E : Expr .anon},
      ActiveExpr wA.fvars E → renCanon wA.fvars E = renCanon wE9.fvars E := fun {_} hwA hsa hep {_} hActE =>
    (renCanon_sameActive hwA.fvarValid (hep ▸ hpb19.inv'.fvarValid) hsa hActE).symm
  have hMapEq : ∀ {wA : ConIxWorker} (hwA : WorkerInv envAt wA) (hsa : FVarSameActive wA.fvars wE9.fvars)
      (hep : wE9.curEpoch = wA.curEpoch) (xs : List (Expr .anon)), (∀ z ∈ xs, ActiveExpr wA.fvars z) →
      xs.map (renCanon wA.fvars) = xs.map (renCanon wE9.fvars) := fun hwA hsa hep xs hxs =>
    List.map_congr_left fun z hz => hRcEq hwA hsa hep (hxs z hz)
  rw [← hfs29.activeDepth_eq, hRcEq hpb12.inv' hfs29 hep29 ((hpb12.activeExpr_iff Y).mpr hActY),
      hRcEq hpb12.inv' hfs29 hep29 hActTb] at hInfY'
  rw [← hfs29.activeDepth_eq, hRcEq hpb12.inv' hfs29 hep29 hActTb,
      hRcEq hpb12.inv' hfs29 hep29 hActWtb] at hRedTb'
  rw [← hfs69.activeDepth_eq, hRcEq hpb36.inv' hfs69 hep69 hActInst,
      hMapEq hpb36.inv' hfs69 hep69 Wtb.getAppArgs (fun z hz => fVarsOrdered_getAppArgs ((hpb36.fvarSame.activeExpr_iff Wtb).mpr hActWtb) z hz)] at hCert'
  rw [← hfs79.activeDepth_eq,
      hMapEq hpb37.inv' hfs79 hep79 (X.getAppArgs.take cnP.toNat) (fun z hz => fVarsOrdered_getAppArgs (((hpb12.fvarSame.trans hpb37.fvarSame).activeExpr_iff X).mpr hActX) z (List.mem_of_mem_take hz)),
      hMapEq hpb37.inv' hfs79 hep79 Wtb.getAppArgs (fun z hz => fVarsOrdered_getAppArgs ((hpb37.fvarSame.activeExpr_iff Wtb).mpr hActWtb) z hz)] at hPar'
  rw [← hfs89.activeDepth_eq,
      hMapEq hpb78.inv' hfs89 hep89 (X.getAppArgs.drop cnP.toNat) (fun z hz => fVarsOrdered_getAppArgs (((hpb12.fvarSame.trans (hpb37.fvarSame.trans hpb78.fvarSame)).activeExpr_iff X).mpr hActX) z (List.mem_of_mem_drop hz)),
      hMapEq hpb78.inv' hfs89 hep89 projList (fun z hz => by
        rw [List.mem_map] at hz; obtain ⟨_, _, rfl⟩ := hz
        exact ((hpb12.fvarSame.trans (hpb37.fvarSame.trans hpb78.fvarSame)).activeExpr_iff Y).mpr hActY)] at hFld'
  exact structEta_conclude_fs hpb12.inv'.envSim.toEnvSim hvisSLim hvisCLim hkS hkC hEtaBit
    (htblEq ▸ htbl0) (htblEq ▸ htblLt)
    (htblEq ▸ hptCtor) (htblEq ▸ hcnPEq) (htblEq ▸ hcnFEq)
    (congrArg UInt32.toNat hhiC) (congrArg UInt32.toNat hloC) hFpos hFnXEq hLenX hFnTEq hLenW
    hUsTLen hLvlsEq hInfY' hRedTb'
    (fun cvT caps hF => hIndInstS cvT caps hvisSLim hF)
    hInstNL (by rw [hUsTLen, ← hnLvlsEq]; exact hInstLE) hCert' hPar' hFld'

private theorem tryProofIrrelOrUnitKhm_structEta_mid_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    (w1 wE2 : ConIxWorker) (wm1 wm2 : WmArea)
    (y hX0 hT : ExprId) (X Y Tb Wtb : Expr .anon)
    (usX usT : List Level) (ctorCid structCid tblIdx cnP cnF rawIndTy : UInt32) (nLvls : Nat)
    (hpb12 : WorkerPostBase envAt w1 wE2) (hwE3 : WorkerInv envAt { wE2 with wm := wm2 })
    (hY : ExprDenotes w1.arena y Y) (hActX : ActiveExpr w1.fvars X) (hActY : ActiveExpr w1.fvars Y)
    (hActTb : ActiveExpr wE2.fvars Tb) (hActWtb : ActiveExpr wE2.fvars Wtb)
    (haC1 : wm1.argCap = wE2.wm.argCap) (heE1 : wm1.envExprs = wE2.wm.envExprs)
    (heS1 : wm1.envSp = wE2.wm.envSp) (heC1 : wm1.envCap = wE2.wm.envCap)
    (hpSt1 : wm1.projStruct = wE2.wm.projStruct) (hpFd1 : wm1.projField = wE2.wm.projField)
    (hpMk1 : wm1.projArgMark = wE2.wm.projArgMark) (hpSp1 : wm1.projSp = wE2.wm.projSp)
    (hpC1 : wm1.projCap = wE2.wm.projCap) (haLe1 : wE2.wm.argSp.toNat ≤ wm1.argSp.toNat)
    (haK1 : ∀ idx : UInt32, idx.toNat < wE2.wm.argSp.toNat → wm1.argAt idx = wE2.wm.argAt idx)
    (haC2 : wm2.argCap = wm1.argCap) (heE2 : wm2.envExprs = wm1.envExprs)
    (heS2 : wm2.envSp = wm1.envSp) (heC2 : wm2.envCap = wm1.envCap)
    (hpSt2 : wm2.projStruct = wm1.projStruct) (hpFd2 : wm2.projField = wm1.projField)
    (hpMk2 : wm2.projArgMark = wm1.projArgMark) (hpSp2 : wm2.projSp = wm1.projSp)
    (hpC2 : wm2.projCap = wm1.projCap) (haLe2 : wm1.argSp.toNat ≤ wm2.argSp.toNat)
    (haK2 : ∀ idx : UInt32, idx.toNat < wm1.argSp.toNat → wm2.argAt idx = wm1.argAt idx)
    (hReset : ∀ wZ : ConIxWorker, WorkerPostBase envAt { wE2 with wm := wm2 } wZ →
      WorkerPostBase envAt w1 { wZ with wm := wZ.wm.setArgSp wE2.wm.argSp })
    (hhXD : ExprDenotes wE2.arena hX0 X.getAppFn) (hhTD : ExprDenotes wE2.arena hT Wtb.getAppFn)
    (hctXT : isConstTag (wE2.arena.exprTag hX0) = true) (hctTT : isConstTag (wE2.arena.exprTag hT) = true)
    (hArgsXD : ArgStackDenotes wE2.arena wm1 wE2.wm.argSp wm1.argSp X.getAppArgs)
    (hArgsTD : ArgStackDenotes wE2.arena wm2 wm1.argSp wm2.argSp Wtb.getAppArgs)
    (hvisS : wE2.arena.env.consts.isVisibleAt structCid wE2.taskLimit = true)
    (hvisC : wE2.arena.env.consts.isVisibleAt ctorCid wE2.taskLimit = true)
    (hkS : cmetaKind (wE2.arena.env.consts.meta0At structCid) = ckindInd)
    (hkC : cmetaKind (wE2.arena.env.consts.meta0At ctorCid) = ckindCtor)
    (hEtaBit : (wE2.arena.env.consts.aux0At structCid &&& indCapEta) ≠ (0 : UInt32))
    (htblEq : wE2.arena.env.consts.aux1At structCid = tblIdx)
    (htbl0 : tblIdx ≠ (0 : UInt32))
    (htblLt : tblIdx.toNat < wE2.arena.env.projTbls.structCid.size)
    (hptCtor : ((wE2.arena.env.projTbls.ctorCid.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = ctorCid)
    (hcnPEq : ((wE2.arena.env.projTbls.numParams.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = cnP)
    (hcnFEq : ((wE2.arena.env.projTbls.numFields.getD tblIdx.toNat (0 : UInt32)) ||| (0 : UInt32)) = cnF)
    (hhiC : hi16 (wE2.arena.env.consts.aux0At ctorCid) = cnP)
    (hloC : lo16 (wE2.arena.env.consts.aux0At ctorCid) = cnF)
    (hFpos : 0 < cnF.toNat)
    (harT : wm2.argSp - wm1.argSp = cnP)
    (hArXSum : (wm1.argSp - wE2.wm.argSp).toNat = cnP.toNat + cnF.toNat)
    (hLenX : X.getAppArgs.length = cnP.toNat + cnF.toNat)
    (hLenW : Wtb.getAppArgs.length = cnP.toNat)
    (hFnXEq : X.getAppFn = .const (wE2.arena.env.keyOfCid ctorCid) usX)
    (hFnTEq : Wtb.getAppFn = .const (wE2.arena.env.keyOfCid structCid) usT)
    (hUsTLen : usT.length = wE2.arena.exprConstLvlCount hT)
    (hlvT : wE2.arena.exprConstLvlCount hT = nLvls)
    (hnLvlsEq : nLvls = (cmetaNumLvls (wE2.arena.env.consts.meta0At structCid)).toNat)
    (hrawEq : wE2.arena.env.consts.typeIdAt structCid = rawIndTy)
    (hrawNe : rawIndTy ≠ nullHandle)
    (hInfY : ∀ lim caps, wE2.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmInferLE_C (envAt lim) .io wE2.fvars.activeDepth.toNat (renCanon wE2.fvars Y) (renCanon wE2.fvars Tb))
    (hRedTb : ∀ lim caps, wE2.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wE2.fvars.activeDepth.toNat (renCanon wE2.fvars Tb) (renCanon wE2.fvars Wtb)) :
    DefEqKhmPost envAt w1 X Y
      (let aBase := wE2.wm.argSp
       let arX := wm1.argSp - aBase
       let tBase := wm1.argSp
       let cs := wE2.arena.env.consts
       let wE3 := { wE2 with wm := wm2 }
       trySameConstSpineKhm.match_3 (fun _ => ConIxWorker × UInt32)
         (wE3.runConstLvlsIsEquivSelf hX0 hT)
         fun wE4 lvlsOk =>
         if (!lvlsOk) = true then
           (setWorkerArgSp wE4 wE4.wm aBase, fallbackVerdict32)
         else
           whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
             (if (Nat.beq nLvls 0 || !wE4.arena.exprHasLP rawIndTy) = true then (wE4, rawIndTy)
              else inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
                (wE4.runWmInstLevelsCached hT rawIndTy nLvls 1024) fun wI tyI => (wI, tyI))
             fun wE5 indTy =>
             if isSentinel32 indTy = true then
               (setWorkerArgSp wE5 wE5.wm aBase, fallbackVerdict32)
             else
               whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
                 (checkTelescopeCertsKhm fuel wE5 indTy tBase cnP (0 : UInt32) nullHandle false)
                 fun wE6 resCert =>
                 if isSentinel32 resCert = true then
                   (setWorkerArgSp wE6 wE6.wm aBase, fallbackVerdict32)
                 else
                   whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                     (checkArgSlicesDefEq fuel wE6
                       (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0)
                     fun wE7 okParams =>
                     if (okParams != acceptVerdict32) = true then
                       (setWorkerArgSp wE7 wE7.wm aBase, fallbackVerdict32)
                     else
                       let pBase := wE7.wm.argSp
                       inferSpineWalkKhm.match_3 (fun _ => ConIxWorker × UInt32)
                         (wE7.withPushEtaProjs structCid y cnF.toNat)
                         fun wE7p okPush =>
                         if (!okPush) = true then
                           (setWorkerArgSp wE7p wE7p.wm aBase, fallbackVerdict32)
                         else
                           whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                             (checkArgSlicesDefEq fuel wE7p
                               (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0)
                             fun wE8 okFields =>
                             let wE8R := setWorkerArgSp wE8 wE8.wm aBase
                             if (okFields != acceptVerdict32) = true then (wE8R, fallbackVerdict32)
                             else
                               let wE9 := (wE8R.noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))).noteReadLim
                                 (cs.declLimitAt structCid + (1 : UInt32))
                               (wE9, acceptVerdict32)) := by
  extract_lets aBase _ tBase cs wE3
  have hFailReset : ∀ (wZ : ConIxWorker), WorkerPostBase envAt wE3 wZ →
      DefEqKhmPost envAt w1 X Y (setWorkerArgSp wZ wZ.wm aBase, fallbackVerdict32) :=
    fun wZ hpbZ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset wZ hpbZ, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  have hArTNat : cnP.toNat = wm2.argSp.toNat - wm1.argSp.toNat := by
    rw [← harT]; exact u32_sub_toNat_fs haLe2
  rw [runConstLvlsIsEquivSelf_eq_fs]
  have hCL := constLvlsIsEquiv_sound wE3.toWmState hX0 hT hwE3.toWmLvlState_inv
    (hFnXEq ▸ hhXD) (hFnTEq ▸ hhTD) hctXT hctTT
  have hdcCL := constLvlsIsEquiv_caches wE3.toWmState hX0 hT
  rcases hrCLW : wE3.runConstLvlsIsEquiv wE3.wm hX0 hT with ⟨wE4', lvlsOk⟩
  obtain ⟨st4, hrCL, rfl⟩ := runConstLvlsIsEquiv_inv hrCLW
  rw [hrCL] at hCL hdcCL
  obtain ⟨hext4, hexpr4, hwmS4, hep4, htl4, htc4, hmr4, hlvl4, hCLOk⟩ := hCL
  dsimp only [WmCachesEq, ConIxWorker.toWmState] at hdcCL
  dsimp (config := { zeta := false, zetaDelta := false, proj := false, etaStruct := .none }) only [trySameConstSpineKhm.match_3]
  have hpb34 : WorkerPostBase envAt wE3 (wE3.ofWmState st4) :=
    hwE3.ofWmLvlState_post hext4 hexpr4 hwmS4
      ⟨congrArg Prod.fst hdcCL, congrArg (fun p => p.2.1) hdcCL, congrArg (fun p => p.2.2) hdcCL⟩
      hep4 htl4 htc4 hmr4 hlvl4
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => hFailReset (wE3.ofWmState st4) hpb34) (fun hlvF => ?_)
  have hlvT' : lvlsOk = true := by cases lvlsOk <;> simp at hlvF ⊢
  have hLvlsEq : ∀ φ, Level.EvalEqList φ usX usT := hCLOk hlvT'
  have hptCtor' : ((wE2.arena.env.projTbls.ctorCid.getD (wE2.arena.env.consts.aux1At structCid).toNat 0) ||| 0) = ctorCid :=
    htblEq ▸ hptCtor
  have hhiC' : (hi16 (wE2.arena.env.consts.aux0At ctorCid)).toNat =
      ((wE2.arena.env.projTbls.numParams.getD (wE2.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
    rw [htblEq, hcnPEq]; exact congrArg UInt32.toNat hhiC
  have hloC' : (lo16 (wE2.arena.env.consts.aux0At ctorCid)).toNat =
      ((wE2.arena.env.projTbls.numFields.getD (wE2.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
    rw [htblEq, hcnFEq]; exact congrArg UInt32.toNat hloC
  obtain ⟨cvT0, caps0, cvc0, IndTyRaw, hIndF0, hLpsS0, _, _, _, _, _, _, _, _, hIndNL, hIndDen, hIndInst0⟩ :=
    hpb12.inv'.envSim.indEta hvisS hkS hEtaBit (htblEq ▸ htbl0) (htblEq ▸ htblLt)
      (by rw [hptCtor']; exact hvisC) (by rw [hptCtor']; exact hkC)
      (by rw [hptCtor']; exact hhiC') (by rw [hptCtor']; exact hloC') (by rw [htblEq, hcnFEq]; exact hFpos)
  have hIndInstS : ∀ {lim : UInt32} (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
      wE2.arena.env.consts.isVisibleAt structCid lim = true →
      (envAt lim).find? (wE2.arena.env.keyOfCid structCid) = some (.indInfo cvT caps) →
      IndTyRaw.instantiateLevelParams (List.range usT.length) usT =
        cvT.type.instantiateLevelParams cvT.levelParams usT := by
    intro lim cvT caps hvisL hfindL
    obtain ⟨ciL, TyRawL, hfindCI, _, hLpsCI, _, hDenCI, hInstCI⟩ :=
      hpb12.inv'.envSim.constInfo hvisL (hrawEq ▸ hrawNe)
    rw [hfindL] at hfindCI; cases hfindCI
    have hEqRaw : IndTyRaw = TyRawL :=
      (hIndDen wE2.arena rfl hpb12.inv'.arenaInv).det (hDenCI wE2.arena rfl hpb12.inv'.arenaInv)
    rw [hEqRaw]
    exact hInstCI usT (by rw [hUsTLen, hlvT, hnLvlsEq]; exact hLpsCI.symm)
  have hInstSpec := instIndType_sound_fs (envAt := envAt) hpb34.inv'
    (by rw [← hFnTEq]; exact hhTD.mono hpb34.arenaExt)
    (hUsTLen.trans hlvT)
    (hrawEq ▸ hIndDen (wE3.ofWmState st4).arena hpb34.arenaExt.env_eq_get hpb34.inv'.arenaInv) hIndNL
  rcases hrInd : (if (Nat.beq nLvls 0 || !(wE3.ofWmState st4).arena.exprHasLP rawIndTy) = true then (wE3.ofWmState st4, rawIndTy)
      else inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
        ((wE3.ofWmState st4).runWmInstLevelsCached hT rawIndTy nLvls 1024) fun wI tyI => (wI, tyI)) with ⟨wE5, indTy⟩
  rw [hrInd] at hInstSpec; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  dsimp only at hInstSpec
  obtain ⟨hpb45, hIndOk⟩ := hInstSpec
  have hpb35 := hpb34.trans hpb45
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => hFailReset wE5 hpb35) (fun hnsInd => ?_)
  obtain ⟨InstTy, hInstD, hInstNL, hInstLE⟩ := hIndOk hnsInd
  have hInstNoFV : InstTy.hasFvar = false := by
    have hE0 := hIndInst0 usT (by rw [hUsTLen, hlvT, hnLvlsEq]; exact hLpsS0.symm)
    rw [hUsTLen, hlvT] at hE0
    rw [← levelEquivExpr_hasFvar_eq hInstLE, hE0]
    exact hasFvar_instantiateLevelParams _ _ ((hpb12.inv'.envSim.storeClosed wE2.taskLimit).type hIndF0)
  have hActInst : ActiveExpr wE5.fvars InstTy := fVarsOrdered_of_not_hasFvar _ hInstNoFV
  have hSlotsT : CertSlotsDenote wE5.arena wE5.wm wE5.fvars tBase cnP (0 : UInt32) nullHandle Wtb.getAppArgs := by
    refine ⟨hLenW, Nat.zero_le _, fun j hj _ => ?_⟩
    have hActJ : ActiveExpr wE5.fvars (Wtb.getAppArgs[j]'(hLenW.symm ▸ hj)) :=
      fVarsOrdered_getAppArgs ((hpb35.fvarSame.activeExpr_iff Wtb).mpr hActWtb) _ (List.getElem_mem _)
    refine ⟨hActJ, fun hc => by simp at hc, fun _ => ?_⟩
    have hIdxEq : tBase + cnP - (1 : UInt32) - UInt32.ofNat j = wm2.argSp - (1 : UInt32) - UInt32.ofNat j := by
      have htB : tBase.toNat = wm1.argSp.toNat := rfl
      have : tBase + cnP = wm2.argSp := u32_eq_of_toNat_eq_fs (by
        rw [u32_add_toNat_fs (by have := wm2.argSp.toNat_lt; omega), hArTNat]; omega)
      rw [this]
    have h1Nat : (1 : UInt32).toNat = 1 := rfl
    have hLt2 : (wm2.argSp - (1 : UInt32) - UInt32.ofNat j).toNat < wm2.argSp.toNat := by
      have h1 : (wm2.argSp - (1 : UInt32)).toNat = wm2.argSp.toNat - 1 := by
        rw [u32_sub_toNat_fs (by omega), h1Nat]
      rw [u32_sub_toNat_fs (by rw [h1, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega),
          h1, u32_ofNat_toNat_fs (by have := cnP.toNat_lt; omega)]; omega
    refine ⟨by rw [hIdxEq, hpb35.argSpEq]; exact hLt2, ?_⟩
    rw [hIdxEq, hpb35.argKept _ hLt2]
    exact (hArgsTD.2.2.2 j (hLenW.symm ▸ hj)).mono hpb35.arenaExt
  have hCert := ih.hCerts wE5 indTy tBase cnP (0 : UInt32) nullHandle false InstTy Wtb.getAppArgs
    hpb35.inv' hInstD hActInst hSlotsT
  rcases hrCert : checkTelescopeCertsKhm fuel wE5 indTy tBase cnP (0 : UInt32) nullHandle false with ⟨wE6, resCert⟩
  rw [hrCert] at hCert; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb56, hCertOk⟩ := hCert
  have hpb36 := hpb35.trans hpb56
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => hFailReset wE6 hpb36) (fun hnsCert => ?_)
  obtain ⟨_, _, _, _, hCertRes⟩ := hCertOk hnsCert
  exact tryProofIrrelOrUnitKhm_structEta_tail_fs ih w1 wE2 wE6 wm1 wm2 y X Y Tb Wtb InstTy IndTyRaw
    usX usT ctorCid structCid tblIdx cnP cnF nLvls hpb12 hY hActX hActY
    hActTb hActWtb ((hpb56.activeExpr_iff InstTy).mpr hActInst)
    haC1 heE1 heS1 heC1 hpSt1 hpFd1 hpMk1 hpSp1 hpC1 haLe1 haK1
    haC2 heE2 heS2 heC2 hpSt2 hpFd2 hpMk2 hpSp2 hpC2 haLe2 haK2
    hReset hpb36 hArgsXD hArgsTD hvisS hvisC hkS hkC hEtaBit htblEq htbl0 htblLt
    hptCtor hcnPEq hcnFEq hhiC hloC hFpos harT hArXSum hLenX hLenW hFnXEq hFnTEq
    ((hUsTLen.trans hlvT).trans hnLvlsEq) hnLvlsEq hLvlsEq hInfY hRedTb
    hIndInstS hInstNL hInstLE
    (fun lim caps hlim hcomp hcs => by
      have h1 := hCertRes lim caps hlim ((hpb35.tcEq.trans hpb12.tcEq) ▸ hcomp)
        ((hpb35.arenaExt.env_eq_get.trans hpb12.arenaExt.env_eq_get) ▸ hcs)
      rwa [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at h1)

private theorem tryProofIrrelOrUnitKhm_structEta_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) (w1 : ConIxWorker) (x y : ExprId) (X Y : Expr .anon)
    (hw1 : WorkerInv envAt w1) (hX : ExprDenotes w1.arena x X) (hY : ExprDenotes w1.arena y Y)
    (hActX : ActiveExpr w1.fvars X) (hActY : ActiveExpr w1.fvars Y) :
    DefEqKhmPost envAt w1 X Y
      (whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (inferKhm fuel true w1 y) fun wE1 tb =>
         if isSentinel32 tb = true then (wE1, fallbackVerdict32)
         else
           whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (whnfKhm fuel true wE1 tb) fun wE2 wtb =>
             if isSentinel32 wtb = true then (wE2, fallbackVerdict32)
             else
               let aBase := wE2.wm.argSp
               whnfResumeLoop.match_8 (fun _ => ConIxWorker × UInt32) (wE2.withUnwindApp 1024 x)
                 fun wE2a hX0 okX =>
                 let arX := wE2a.wm.argSp - aBase
                 let tBase := wE2a.wm.argSp
                 whnfResumeLoop.match_8 (fun _ => ConIxWorker × UInt32)
                   (if okX = true then wE2a.withUnwindApp 1024 wtb else (wE2a, wtb, false))
                   fun wE3 hT okT =>
                   let arT := wE3.wm.argSp - tBase
                   if (!okX || !okT || !isConstTag (wE3.arena.exprTag hX0) || !isConstTag (wE3.arena.exprTag hT)) = true then
                     (setWorkerArgSp wE3 wE3.wm aBase, fallbackVerdict32)
                   else
                     let ctorCid := wE3.arena.exprArg0 hX0
                     let structCid := wE3.arena.exprArg0 hT
                     if (!structEtaMetaOk wE3.arena wE3.taskLimit ctorCid structCid hX0 hT arX arT) = true then
                       (setWorkerArgSp wE3 wE3.wm aBase, fallbackVerdict32)
                     else
                       let cs := wE3.arena.env.consts
                       let pt := wE3.arena.env.projTbls
                       let ti := (cs.aux1At structCid).toNat
                       let cnP := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
                       let cnF := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
                       let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
                       let rawIndTy := cs.typeIdAt structCid
                       trySameConstSpineKhm.match_3 (fun _ => ConIxWorker × UInt32)
                         (wE3.runConstLvlsIsEquivSelf hX0 hT)
                         fun wE4 lvlsOk =>
                         if (!lvlsOk) = true then
                           (setWorkerArgSp wE4 wE4.wm aBase, fallbackVerdict32)
                         else
                           whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
                             (if (Nat.beq nLvls 0 || !wE4.arena.exprHasLP rawIndTy) = true then (wE4, rawIndTy)
                              else inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
                                (wE4.runWmInstLevelsCached hT rawIndTy nLvls 1024) fun wI tyI => (wI, tyI))
                             fun wE5 indTy =>
                             if isSentinel32 indTy = true then
                               (setWorkerArgSp wE5 wE5.wm aBase, fallbackVerdict32)
                             else
                               whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
                                 (checkTelescopeCertsKhm fuel wE5 indTy tBase cnP (0 : UInt32) nullHandle false)
                                 fun wE6 resCert =>
                                 if isSentinel32 resCert = true then
                                   (setWorkerArgSp wE6 wE6.wm aBase, fallbackVerdict32)
                                 else
                                   whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                                     (checkArgSlicesDefEq fuel wE6
                                       (aBase + arX - (1 : UInt32)) (tBase + cnP - (1 : UInt32)) cnP.toNat 0)
                                     fun wE7 okParams =>
                                     if (okParams != acceptVerdict32) = true then
                                       (setWorkerArgSp wE7 wE7.wm aBase, fallbackVerdict32)
                                     else
                                       let pBase := wE7.wm.argSp
                                       inferSpineWalkKhm.match_3 (fun _ => ConIxWorker × UInt32)
                                         (wE7.withPushEtaProjs structCid y cnF.toNat)
                                         fun wE7p okPush =>
                                         if (!okPush) = true then
                                           (setWorkerArgSp wE7p wE7p.wm aBase, fallbackVerdict32)
                                         else
                                           whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32)
                                             (checkArgSlicesDefEq fuel wE7p
                                               (aBase + cnF - (1 : UInt32)) (pBase + cnF - (1 : UInt32)) cnF.toNat 0)
                                             fun wE8 okFields =>
                                             let wE8R := setWorkerArgSp wE8 wE8.wm aBase
                                             if (okFields != acceptVerdict32) = true then (wE8R, fallbackVerdict32)
                                             else
                                               let wE9 := (wE8R.noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32))).noteReadLim
                                                 (cs.declLimitAt structCid + (1 : UInt32))
                                               (wE9, acceptVerdict32)) := by
  have hIY := ih.hInfer true w1 y Y hw1 hY hActY
  rcases hrIY : inferKhm fuel true w1 y with ⟨wE1, tb⟩
  rw [hrIY] at hIY; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpbE1, hIYOk⟩ := hIY
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => ⟨hpbE1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsTb => ?_)
  obtain ⟨Tb, hTbD, _, _, hActTb, hInfY⟩ := hIYOk hnsTb
  have hWY := ih.hWhnf true wE1 tb Tb hpbE1.inv' hTbD hActTb
  rcases hrWY : whnfKhm fuel true wE1 tb with ⟨wE2, wtb⟩
  rw [hrWY] at hWY; rw [prod_casesOn_mk_fs]
  obtain ⟨hpbE2, hWYOk⟩ := hWY
  have hpb12 := hpbE1.trans hpbE2
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsWtb => ?_)
  obtain ⟨Wtb, hWtbD, _, _, hActWtb, hRedTb⟩ := hWYOk hnsWtb
  let aBase := wE2.wm.argSp
  rw [withUnwindApp_eq_fs]
  have hu1 := unwindAppToStackLoop_spec wE2.arena 1024 wE2.wm x hpbE2.inv'.wmWF (hX.mono hpb12.arenaExt)
  rcases hru1 : unwindAppToStackLoop wE2.arena 1024 wE2.wm x with ⟨wm1, hX0, okX⟩
  rw [hru1] at hu1; delta whnfResumeLoop.match_8; rw [prod_casesOn_mk_fs]
  obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu1
  let arX := wm1.argSp - aBase
  let tBase := wm1.argSp
  have hu2 : ∃ wm2 hT okT,
      (if okX = true then ({ wE2 with wm := wm1 }).withUnwindApp 1024 wtb else ({ wE2 with wm := wm1 }, wtb, false)) = ({ wE2 with wm := wm2 }, hT, okT) ∧
      wm2.WellFormed ∧ wm2.argCap = wm1.argCap ∧
      wm2.envExprs = wm1.envExprs ∧ wm2.envSp = wm1.envSp ∧ wm2.envCap = wm1.envCap ∧
      wm2.projStruct = wm1.projStruct ∧ wm2.projField = wm1.projField ∧ wm2.projArgMark = wm1.projArgMark ∧
      wm2.projSp = wm1.projSp ∧ wm2.projCap = wm1.projCap ∧
      wm1.argSp.toNat ≤ wm2.argSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm1.argSp.toNat → wm2.argAt idx = wm1.argAt idx) ∧
      (okT = true → okX = true ∧ ExprDenotes wE2.arena hT Wtb.getAppFn ∧
        ArgStackDenotes wE2.arena wm2 tBase wm2.argSp Wtb.getAppArgs) := by
    cases okX with
    | false =>
      exact ⟨wm1, wtb, false, rfl, hwm1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_true_fs, withUnwindApp_eq_fs]
      have hu2' := unwindAppToStackLoop_spec wE2.arena 1024 wm1 wtb hwm1 hWtbD
      rcases hru2 : unwindAppToStackLoop wE2.arena 1024 wm1 wtb with ⟨wm2, hT, okT⟩
      rw [hru2] at hu2'
      obtain ⟨hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, _, _, _, haLe2, haK2, hok2⟩ := hu2'
      exact ⟨wm2, hT, okT, rfl, hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2,
             haLe2, haK2, fun h => ⟨rfl, hok2 h⟩⟩
  obtain ⟨wm2, hT, okT, hru2, hwm2, haC2, heE2, heS2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, haLe2, haK2, hok2⟩ := hu2
  rw [hru2]
  simp (config := { zeta := false, zetaDelta := false, iota := false, proj := false, decide := false }) only [prod_fst_mk_fs, prod_snd_mk_fs]
  let arT := wm2.argSp - tBase
  have hReset : ∀ (wZ : ConIxWorker), WorkerPostBase envAt { wE2 with wm := wm2 } wZ →
      WorkerPostBase envAt w1 { wZ with wm := wZ.wm.setArgSp aBase } := by
    intro wZ hpbZ
    have hwmZR : (wZ.wm.setArgSp aBase).WellFormed :=
      WmArea.setArgSp_wf hpbZ.inv'.wmWF (by rw [hpbZ.argCapEq]; change aBase.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hpbE2.inv'.wmWF.1)
    have hpb2Z : WorkerPostBase envAt wE2 { wZ with wm := wZ.wm.setArgSp aBase } :=
      ⟨hpbZ.arenaExt, hpbZ.inv'.withWm hwmZR, hpbZ.fvarSame, hpbZ.epEq, hpbZ.tlEq, hpbZ.tcEq, hpbZ.mrLe,
       rfl, hpbZ.argCapEq.trans (haC2.trans haC1),
       fun idx hidx => by
         change wZ.wm.argAt idx = wE2.wm.argAt idx
         rw [hpbZ.argKept idx (by change idx.toNat < wm2.argSp.toNat; omega)]
         exact (haK2 idx (Nat.lt_of_lt_of_le hidx haLe1)).trans (haK1 idx hidx),
       hpbZ.projSpEq.trans (hpSp2.trans hpSp1), hpbZ.projCapEq.trans (hpC2.trans hpC1),
       fun idx hidx => by
         have ⟨p1, p2, p3⟩ := hpbZ.projKept idx (by change idx < wm2.projSp.toNat; rw [hpSp2, hpSp1]; exact hidx)
         dsimp only [WmArea.setArgSp]; rw [p1, p2, p3, hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
       ⟨hpbZ.envKept.1.trans (heS2.trans heS1), hpbZ.envKept.2.1.trans (heC2.trans heC1),
        fun idx hidx => (hpbZ.envKept.2.2 idx (by change idx.toNat < wm2.envSp.toNat; rw [heS2, heS1]; exact hidx)).trans
          (by unfold WmArea.envAt; rw [heE2, heE1])⟩⟩
    exact hpb12.trans hpb2Z
  have hFailReset : ∀ (wZ : ConIxWorker), WorkerPostBase envAt { wE2 with wm := wm2 } wZ →
      DefEqKhmPost envAt w1 X Y (setWorkerArgSp wZ wZ.wm aBase, fallbackVerdict32) :=
    fun wZ hpbZ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset wZ hpbZ, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
  have hwE3 : WorkerInv envAt { wE2 with wm := wm2 } := hpbE2.inv'.withWm hwm2
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => hFailReset { wE2 with wm := wm2 } (WorkerPostBase.refl hwE3)) (fun hG1 => ?_)
  have ⟨hG1a, hctTF⟩ := Bool.or_eq_false_iff.mp hG1
  have ⟨hG1b, hctXF⟩ := Bool.or_eq_false_iff.mp hG1a
  have ⟨hokXF, hokTF⟩ := Bool.or_eq_false_iff.mp hG1b
  have hokXT : okX = true := by cases okX <;> simp at hokXF ⊢
  have hokTT : okT = true := by cases okT <;> simp at hokTF ⊢
  have hctXT : isConstTag (wE2.arena.exprTag hX0) = true := by
    cases h : isConstTag (wE2.arena.exprTag hX0) <;> simp [h] at hctXF ⊢
  have hctTT : isConstTag (wE2.arena.exprTag hT) = true := by
    cases h : isConstTag (wE2.arena.exprTag hT) <;> simp [h] at hctTF ⊢
  obtain ⟨hhXD, hArgsXD⟩ := hok1 hokXT
  obtain ⟨_, hhTD, hArgsTD⟩ := hok2 hokTT
  obtain ⟨usX, hFnXEq, hUsXLen, _⟩ := hhXD.const_inv hctXT
  obtain ⟨usT, hFnTEq, hUsTLen, _⟩ := hhTD.const_inv hctTT
  let ctorCid := wE2.arena.exprArg0 hX0
  let structCid := wE2.arena.exprArg0 hT
  let cs := wE2.arena.env.consts
  let pt := wE2.arena.env.projTbls
  let tblIdx := cs.aux1At structCid
  let ti := tblIdx.toNat
  let ptCtor := (pt.ctorCid.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let cnP := (pt.numParams.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let cnF := (pt.numFields.getD ti (0 : UInt32)) ||| (0 : UInt32)
  let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
  let rawIndTy := cs.typeIdAt structCid
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 X Y)
    (fun _ => hFailReset { wE2 with wm := wm2 } (WorkerPostBase.refl hwE3)) (fun hG2 => ?_)
  have hMetaT : structEtaMetaOk wE2.arena wE2.taskLimit ctorCid structCid hX0 hT arX arT = true := by
    simpa only [Bool.not_eq_false'] using hG2
  unfold structEtaMetaOk at hMetaT
  have ⟨hM15, hrawB⟩ := (Bool.and_eq_true _ _).mp hMetaT
  have ⟨hM14, _⟩ := (Bool.and_eq_true _ _).mp hM15
  have ⟨hM13, hlvTB⟩ := (Bool.and_eq_true _ _).mp hM14
  have ⟨hM12, harSubB⟩ := (Bool.and_eq_true _ _).mp hM13
  have ⟨hM11, hlePB⟩ := (Bool.and_eq_true _ _).mp hM12
  have ⟨hM10, harTB⟩ := (Bool.and_eq_true _ _).mp hM11
  have ⟨hM9, hFposB⟩ := (Bool.and_eq_true _ _).mp hM10
  have ⟨hM8, hloB⟩ := (Bool.and_eq_true _ _).mp hM9
  have ⟨hM7, hhiB⟩ := (Bool.and_eq_true _ _).mp hM8
  have ⟨hM6, hptCtorB⟩ := (Bool.and_eq_true _ _).mp hM7
  have ⟨hM5, htblLtB⟩ := (Bool.and_eq_true _ _).mp hM6
  have ⟨hM4, htbl0B⟩ := (Bool.and_eq_true _ _).mp hM5
  have ⟨hM3, hEtaB⟩ := (Bool.and_eq_true _ _).mp hM4
  have ⟨hM2, hkSB⟩ := (Bool.and_eq_true _ _).mp hM3
  have ⟨hM1, hkCB⟩ := (Bool.and_eq_true _ _).mp hM2
  have ⟨hvisC, hvisS⟩ := (Bool.and_eq_true _ _).mp hM1
  have hkC : cmetaKind (cs.meta0At ctorCid) = ckindCtor := (beqU32_eq_true _ _).mp hkCB
  have hkS : cmetaKind (cs.meta0At structCid) = ckindInd := (beqU32_eq_true _ _).mp hkSB
  have hEtaBit : (cs.aux0At structCid &&& indCapEta) ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp hEtaB
  have htbl0 : tblIdx ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp htbl0B
  have htblLt : ti < pt.structCid.size := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true htblLtB)
  have hptCtor : ptCtor = ctorCid := (beqU32_eq_true _ _).mp hptCtorB
  have hhiC : hi16 (cs.aux0At ctorCid) = cnP := (beqU32_eq_true _ _).mp hhiB
  have hloC : lo16 (cs.aux0At ctorCid) = cnF := (beqU32_eq_true _ _).mp hloB
  have hFpos : 0 < cnF.toNat := (u32Lt_eq_true _ _).mp hFposB
  have harT : arT = cnP := (beqU32_eq_true _ _).mp harTB
  have hleP : cnP.toNat ≤ arX.toNat := (u32Le_eq_true _ _).mp hlePB
  have harSub : arX - cnP = cnF := (beqU32_eq_true _ _).mp harSubB
  have hlvT : wE2.arena.exprConstLvlCount hT = nLvls := Nat.eq_of_beq_eq_true hlvTB
  have hrawNe : rawIndTy ≠ nullHandle := (bneU32_eq_true _ _).mp hrawB
  have hArXNat : arX.toNat = wm1.argSp.toNat - wE2.wm.argSp.toNat := u32_sub_toNat_fs haLe1
  have hArTNat : arT.toNat = wm2.argSp.toNat - wm1.argSp.toNat := u32_sub_toNat_fs haLe2
  have hArXSum : arX.toNat = cnP.toNat + cnF.toNat := by
    have hsub := u32_sub_toNat_fs hleP; rw [harSub] at hsub; omega
  have hLenX : X.getAppArgs.length = cnP.toNat + cnF.toNat := by
    have := hArgsXD.2.2.1; omega
  have hLenW : Wtb.getAppArgs.length = cnP.toNat := by
    have := hArgsTD.2.2.1; change Wtb.getAppArgs.length = wm2.argSp.toNat - wm1.argSp.toNat at this; rw [← harT]; omega
  exact tryProofIrrelOrUnitKhm_structEta_mid_fs ih w1 wE2 wm1 wm2 y hX0 hT X Y Tb Wtb
    usX usT ctorCid structCid tblIdx cnP cnF rawIndTy nLvls hpb12 hwE3 hY hActX hActY
    ((hpbE2.activeExpr_iff Tb).mpr hActTb) hActWtb
    haC1 heE1 heS1 heC1 hpSt1 hpFd1 hpMk1 hpSp1 hpC1 haLe1 haK1
    haC2 heE2 heS2 heC2 hpSt2 hpFd2 hpMk2 hpSp2 hpC2 haLe2 haK2
    hReset hhXD hhTD hctXT hctTT hArgsXD hArgsTD hvisS hvisC hkS hkC hEtaBit rfl htbl0 htblLt
    hptCtor rfl rfl hhiC hloC hFpos harT hArXSum hLenX hLenW hFnXEq hFnTEq
    hUsTLen hlvT rfl rfl hrawNe
    (fun lim caps hlim hcomp hcs => by
      have h1 := hInfY lim caps (Nat.le_trans hpbE2.mrLe hlim) hcomp hcs
      rw [hpbE2.activeDepth_eq, hpbE2.renCanon_eq hpbE1.inv' ((hpbE1.activeExpr_iff Y).mpr hActY),
          hpbE2.renCanon_eq hpbE1.inv' hActTb]
      exact h1)
    (fun lim caps hlim hcomp hcs =>
      hRedTb lim caps hlim (hpbE1.tcEq ▸ hcomp) (hpbE1.arenaExt.env_eq_get ▸ hcs))

private theorem tryProofIrrelOrUnitKhm_structUnit_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) (w1 w3 : ConIxWorker) (b wta : ExprId) (A B Ta Wta : Expr .anon)
    (hpb13 : WorkerPostBase envAt w1 w3) (hB : ExprDenotes w1.arena b B)
    (hActA : ActiveExpr w1.fvars A) (hActB : ActiveExpr w1.fvars B)
    (hActTa : ActiveExpr w3.fvars Ta) (hActWta : ActiveExpr w3.fvars Wta)
    (hWtaD : ExprDenotes w3.arena wta Wta)
    (hInfA : ∀ lim caps, w3.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmInferLE_C (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars A) (renCanon w3.fvars Ta))
    (hRedTa : ∀ lim caps, w3.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w1.taskCaps caps = true → CapsSound w1.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) w3.fvars.activeDepth.toNat (renCanon w3.fvars Ta) (renCanon w3.fvars Wta)) :
    DefEqKhmPost envAt w1 A B
      (let tBase := w3.wm.argSp
       whnfResumeLoop.match_8 (fun _ => ConIxWorker × UInt32) (w3.withUnwindApp 1024 wta) fun w3a hT okT =>
       let arT := w3a.wm.argSp - tBase
       if (!okT || !isConstTag (w3a.arena.exprTag hT)) = true then
         (setWorkerArgSp w3a w3a.wm tBase, fallbackVerdict32)
       else
         let structCid := w3a.arena.exprArg0 hT
         if (!structUnitMetaOk w3a.arena w3a.taskLimit structCid hT) = true then
           (setWorkerArgSp w3a w3a.wm tBase, fallbackVerdict32)
         else
           let cs := w3a.arena.env.consts
           let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
           let rawIndTy := cs.typeIdAt structCid
           whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
             (if (Nat.beq nLvls 0 || !w3a.arena.exprHasLP rawIndTy) = true then (w3a, rawIndTy)
              else inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
                (w3a.runWmInstLevelsCached hT rawIndTy nLvls 1024) fun wI tyI => (wI, tyI))
             fun w4 indTy =>
           if isSentinel32 indTy = true then
             (setWorkerArgSp w4 w4.wm tBase, fallbackVerdict32)
           else
             whnfKhm.match_1 (fun _ => ConIxWorker × UInt32)
               (checkTelescopeCertsKhm fuel w4 indTy tBase arT (0 : UInt32) nullHandle false)
               fun w5 resCert =>
             let w5R := setWorkerArgSp w5 w5.wm tBase
             if (isSentinel32 resCert || w5R.arena.exprTag resCert != etagSort) = true then
               (w5R, fallbackVerdict32)
             else
               whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (inferKhm fuel true w5R b) fun w6 tb =>
               if isSentinel32 tb = true then (w6, fallbackVerdict32)
               else
                 whnfKhm.match_1 (fun _ => ConIxWorker × UInt32) (whnfKhm fuel true w6 tb) fun w7 wtb =>
                 if isSentinel32 wtb = true then (w7, fallbackVerdict32)
                 else
                   whnfResumeLoop.match_6 (fun _ => ConIxWorker × UInt32) (defEqKhm fuel w7 wta wtb) fun w8 okEq =>
                   if (okEq != acceptVerdict32) = true then (w8, fallbackVerdict32)
                   else
                     let w9 := w8.noteReadLim (cs.declLimitAt structCid + (1 : UInt32))
                     (w9, acceptVerdict32)) := by
  let tBase := w3.wm.argSp
  rw [withUnwindApp_eq_fs]
  have hu1 := unwindAppToStackLoop_spec w3.arena 1024 w3.wm wta hpb13.inv'.wmWF hWtaD
  rcases hru1 : unwindAppToStackLoop w3.arena 1024 w3.wm wta with ⟨wm1, hT, okT⟩
  rw [hru1] at hu1; delta whnfResumeLoop.match_8; rw [prod_casesOn_mk_fs]
  obtain ⟨hwm1, haC1, heE1, heS1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haK1, hok1⟩ := hu1
  let arT := wm1.argSp - tBase
  have hReset : ∀ (wZ : ConIxWorker), WorkerPostBase envAt { w3 with wm := wm1 } wZ →
      WorkerPostBase envAt w1 { wZ with wm := wZ.wm.setArgSp tBase } := by
    intro wZ hpbZ
    have hwmZR : (wZ.wm.setArgSp tBase).WellFormed :=
      WmArea.setArgSp_wf hpbZ.inv'.wmWF (by rw [hpbZ.argCapEq]; change tBase.toNat ≤ wm1.argCap.toNat; rw [haC1]; exact hpb13.inv'.wmWF.1)
    have hpb3Z : WorkerPostBase envAt w3 { wZ with wm := wZ.wm.setArgSp tBase } :=
      ⟨hpbZ.arenaExt, hpbZ.inv'.withWm hwmZR, hpbZ.fvarSame, hpbZ.epEq, hpbZ.tlEq, hpbZ.tcEq, hpbZ.mrLe,
       rfl, hpbZ.argCapEq.trans haC1,
       fun idx hidx => by
         change wZ.wm.argAt idx = w3.wm.argAt idx
         rw [hpbZ.argKept idx (by change idx.toNat < wm1.argSp.toNat; omega)]
         exact haK1 idx hidx,
       hpbZ.projSpEq.trans hpSp1, hpbZ.projCapEq.trans hpC1,
       fun idx hidx => by
         have ⟨p1, p2, p3⟩ := hpbZ.projKept idx (by change idx < wm1.projSp.toNat; rw [hpSp1]; exact hidx)
         dsimp only [WmArea.setArgSp]; rw [p1, p2, p3, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
       ⟨hpbZ.envKept.1.trans heS1, hpbZ.envKept.2.1.trans heC1,
        fun idx hidx => (hpbZ.envKept.2.2 idx (by change idx.toNat < wm1.envSp.toNat; rw [heS1]; exact hidx)).trans
          (by unfold WmArea.envAt; rw [heE1])⟩⟩
    exact hpb13.trans hpb3Z
  have hw3a : WorkerInv envAt { w3 with wm := wm1 } := hpb13.inv'.withWm hwm1
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset { w3 with wm := wm1 } (WorkerPostBase.refl hw3a), fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    (fun hG1 => ?_)
  have ⟨hokTF, hctTF⟩ := Bool.or_eq_false_iff.mp hG1
  have hokTT : okT = true := by cases okT <;> simp at hokTF ⊢
  have hctTT : isConstTag (w3.arena.exprTag hT) = true := by
    cases h : isConstTag (w3.arena.exprTag hT) <;> simp [h] at hctTF ⊢
  obtain ⟨hhTD, hArgsTD⟩ := hok1 hokTT
  obtain ⟨usT, hFnTEq, hUsTLen, _⟩ := hhTD.const_inv hctTT
  let w3a := { w3 with wm := wm1 }
  let structCid := w3a.arena.exprArg0 hT
  let cs := w3a.arena.env.consts
  let nLvls := (cmetaNumLvls (cs.meta0At structCid)).toNat
  let rawIndTy := cs.typeIdAt structCid
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset { w3 with wm := wm1 } (WorkerPostBase.refl hw3a), fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    (fun hG2 => ?_)
  dsimp (config := { iota := false, proj := false, beta := false, etaStruct := .none }) only
  have hMetaT : structUnitMetaOk w3.arena w3.taskLimit structCid hT = true := by
    simpa only [Bool.not_eq_false'] using hG2
  unfold structUnitMetaOk at hMetaT
  have ⟨hM4, hrawB⟩ := (Bool.and_eq_true _ _).mp hMetaT
  have ⟨hM3, hlvTB⟩ := (Bool.and_eq_true _ _).mp hM4
  have ⟨hM2, hUnB⟩ := (Bool.and_eq_true _ _).mp hM3
  have ⟨hM1, hkSB⟩ := (Bool.and_eq_true _ _).mp hM2
  have ⟨hnePB, hvisS⟩ := (Bool.and_eq_true _ _).mp hM1
  have hneP : structCid ≠ cidPUnit := (bneU32_eq_true _ _).mp hnePB
  have hkS : cmetaKind (cs.meta0At structCid) = ckindInd := (beqU32_eq_true _ _).mp hkSB
  have hUnBit : (cs.aux0At structCid &&& indCapUnitLike) ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp hUnB
  have hlvT : w3.arena.exprConstLvlCount hT = nLvls := Nat.eq_of_beq_eq_true hlvTB
  have hrawNe : rawIndTy ≠ nullHandle := (bneU32_eq_true _ _).mp hrawB
  have hArTNat : arT.toNat = wm1.argSp.toNat - w3.wm.argSp.toNat := u32_sub_toNat_fs haLe1
  have hLenW : Wta.getAppArgs.length = arT.toNat := by
    have := hArgsTD.2.2.1; omega
  obtain ⟨cvT0, caps0, IndTyRaw, hIndF0, hLpsS0, _, _, _, hIndNL, hIndDen, hIndInst0⟩ :=
    hpb13.inv'.envSim.indUnitLike hvisS hneP hkS hUnBit
  have hIndInstS : ∀ {lim : UInt32} (cvT : ConstantVal .anon) (caps : Ix.Kernel.IndCaps .anon),
      cs.isVisibleAt structCid lim = true →
      (envAt lim).find? (w3.arena.env.keyOfCid structCid) = some (.indInfo cvT caps) →
      IndTyRaw.instantiateLevelParams (List.range usT.length) usT =
        cvT.type.instantiateLevelParams cvT.levelParams usT := by
    intro lim cvT caps hvisL hfindL
    obtain ⟨ciL, TyRawL, hfindCI, _, hLpsCI, _, hDenCI, hInstCI⟩ :=
      hpb13.inv'.envSim.constInfo hvisL hrawNe
    rw [hfindL] at hfindCI; cases hfindCI
    have hEqRaw : IndTyRaw = TyRawL :=
      (hIndDen w3.arena rfl hpb13.inv'.arenaInv).det (hDenCI w3.arena rfl hpb13.inv'.arenaInv)
    rw [hEqRaw]
    exact hInstCI usT (by rw [hUsTLen, hlvT]; exact hLpsCI.symm)
  have hInstSpec := instIndType_sound_fs (envAt := envAt) hw3a (hFnTEq ▸ hhTD)
    (hUsTLen.trans hlvT) (hIndDen w3a.arena rfl hw3a.arenaInv) hIndNL
  rcases hrInd : (if (Nat.beq nLvls 0 || !w3a.arena.exprHasLP rawIndTy) = true then (w3a, rawIndTy)
      else inferSpineWalkKhm.match_1 (fun _ => ConIxWorker × ExprId)
        (w3a.runWmInstLevelsCached hT rawIndTy nLvls 1024) fun wI tyI => (wI, tyI)) with ⟨w4, indTy⟩
  rw [hrInd] at hInstSpec; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  dsimp only at hInstSpec
  obtain ⟨hpb34, hIndOk⟩ := hInstSpec
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => by rw [setWorkerArgSp_eq_fs]; exact ⟨hReset w4 hpb34, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsInd => ?_)
  obtain ⟨InstTy, hInstD, hInstNL, hInstLE⟩ := hIndOk hnsInd
  have hInstNoFV : InstTy.hasFvar = false := by
    have hE0 := hIndInst0 usT (by rw [hUsTLen, hlvT]; exact hLpsS0.symm)
    rw [hUsTLen, hlvT] at hE0
    rw [← levelEquivExpr_hasFvar_eq hInstLE, hE0]
    exact hasFvar_instantiateLevelParams _ _ ((hpb13.inv'.envSim.storeClosed w3.taskLimit).type hIndF0)
  have hActInst : ActiveExpr w4.fvars InstTy := fVarsOrdered_of_not_hasFvar _ hInstNoFV
  have hSlotsT : CertSlotsDenote w4.arena w4.wm w4.fvars tBase arT (0 : UInt32) nullHandle Wta.getAppArgs := by
    refine ⟨hLenW, Nat.zero_le _, fun j hj _ => ?_⟩
    have hActJ : ActiveExpr w4.fvars (Wta.getAppArgs[j]'(hLenW.symm ▸ hj)) :=
      fVarsOrdered_getAppArgs ((hpb34.fvarSame.activeExpr_iff Wta).mpr hActWta) _ (List.getElem_mem _)
    refine ⟨hActJ, fun hc => by simp at hc, fun _ => ?_⟩
    have hIdxEq : tBase + arT - (1 : UInt32) - UInt32.ofNat j = wm1.argSp - (1 : UInt32) - UInt32.ofNat j := by
      have : tBase + arT = wm1.argSp := u32_eq_of_toNat_eq_fs (by
        change (w3.wm.argSp + arT).toNat = wm1.argSp.toNat
        rw [u32_add_toNat_fs (by have := wm1.argSp.toNat_lt; omega), hArTNat]; omega)
      rw [this]
    have h1Nat : (1 : UInt32).toNat = 1 := rfl
    have hLt1 : (wm1.argSp - (1 : UInt32) - UInt32.ofNat j).toNat < wm1.argSp.toNat := by
      have h1 : (wm1.argSp - (1 : UInt32)).toNat = wm1.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
      rw [u32_sub_toNat_fs (by rw [h1, u32_ofNat_toNat_fs (by have := arT.toNat_lt; omega)]; omega),
          h1, u32_ofNat_toNat_fs (by have := arT.toNat_lt; omega)]; omega
    refine ⟨by rw [hIdxEq, hpb34.argSpEq]; exact hLt1, ?_⟩
    rw [hIdxEq, hpb34.argKept _ hLt1]
    exact (hArgsTD.2.2.2 j (hLenW.symm ▸ hj)).mono hpb34.arenaExt
  have hCert := ih.hCerts w4 indTy tBase arT (0 : UInt32) nullHandle false InstTy Wta.getAppArgs
    hpb34.inv' hInstD hActInst hSlotsT
  rcases hrCert : checkTelescopeCertsKhm fuel w4 indTy tBase arT (0 : UInt32) nullHandle false with ⟨w5, resCert⟩
  rw [hrCert] at hCert; rw [prod_casesOn_mk_fs]
  rw [setWorkerArgSp_eq_fs]
  obtain ⟨hpb45, hCertOk⟩ := hCert
  have hpb35 := hpb34.trans hpb45
  let w5R := { w5 with wm := w5.wm.setArgSp tBase }
  have hpb15R := hReset w5 hpb35
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => ⟨hpb15R, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hResF => ?_)
  have ⟨hnsCert, hSortF⟩ := Bool.or_eq_false_iff.mp hResF
  have hSortT : w5R.arena.exprTag resCert = etagSort := by
    cases hb : (w5R.arena.exprTag resCert == etagSort) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (w5R.arena.exprTag resCert != etagSort) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hSortF; exact Bool.noConfusion hSortF
  obtain ⟨ResSort, hResD, _, hPiRes, hCertRes⟩ := hCertOk hnsCert
  have hResSort : ∃ uRes : Level, zeta ResSort = .sort uRes := by
    cases hResD with
    | @sort _ _ uRes _ _ _ _ => exact ⟨uRes, rfl⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      change w5.arena.exprTag resCert = etagSort at hSortT
      rw [hSortT] at ht; exact absurd ht (by decide)
  obtain ⟨uRes, hZetaSort⟩ := hResSort
  have hIB := ih.hInfer true w5R b B hpb15R.inv' (hB.mono hpb15R.arenaExt) ((hpb15R.activeExpr_iff B).mpr hActB)
  rcases hrIB : inferKhm fuel true w5R b with ⟨w6, tb⟩
  rw [hrIB] at hIB; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb56, hIBOk⟩ := hIB
  have hpb16 := hpb15R.trans hpb56
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => ⟨hpb16, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsTb => ?_)
  obtain ⟨Tb, hTbD, _, _, hActTb, hInfB⟩ := hIBOk hnsTb
  have hWB := ih.hWhnf true w6 tb Tb hpb56.inv' hTbD hActTb
  rcases hrWB : whnfKhm fuel true w6 tb with ⟨w7, wtb⟩
  rw [hrWB] at hWB; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb67, hWBOk⟩ := hWB
  have hpb17 := hpb16.trans hpb67
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => ⟨hpb17, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hnsWtb => ?_)
  obtain ⟨Wtb, hWtbD, _, _, hActWtb, hRedTb⟩ := hWBOk hnsWtb
  have hfs37 : FVarSameActive w3.fvars w7.fvars :=
    hpb35.fvarSame.trans (hpb56.fvarSame.trans hpb67.fvarSame)
  have hDE := ih.hDefEq w7 wta wtb Wta Wtb hpb67.inv'
    (hWtaD.mono (hpb35.arenaExt.trans (hpb56.arenaExt.trans hpb67.arenaExt))) hWtbD
    ((hfs37.activeExpr_iff Wta).mpr hActWta) hActWtb
  rcases hrDE : defEqKhm fuel w7 wta wtb with ⟨w8, okEq⟩
  rw [hrDE] at hDE; delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb78, hDEOk⟩ := hDE
  have hpb18 := hpb17.trans hpb78
  refine ite_elim_fs (P := DefEqKhmPost envAt w1 A B)
    (fun _ => ⟨hpb18, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hEqF => ?_)
  have hEqAcc : okEq = acceptVerdict32 := by
    cases hb : (okEq == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okEq != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hEqF; exact Bool.noConfusion hEqF
  have hvisS8 : w8.arena.env.consts.isVisibleAt structCid w8.taskLimit = true := by
    rw [hpb18.tlEq, ← hpb13.tlEq, hpb18.arenaExt.env_eq_get, ← hpb13.arenaExt.env_eq_get]; exact hvisS
  have hdlS : w8.arena.env.consts.declLimitAt structCid = cs.declLimitAt structCid := by
    rw [hpb18.arenaExt.env_eq_get, ← hpb13.arenaExt.env_eq_get]
  obtain ⟨hpb89, _, _, _, hmr89⟩ := noteReadLim_workerInv (lim := cs.declLimitAt structCid + (1 : UInt32))
    hpb78.inv' (by rw [← hdlS]; exact (declLimit_succ_le_of_visible hvisS8).2)
  let w9 := w8.noteReadLim (cs.declLimitAt structCid + (1 : UInt32))
  have hpb19 := hpb18.trans hpb89
  refine ⟨hpb19, fun _ lim caps hlim hcomp hcs => ?_⟩
  have hlimS : (cs.declLimitAt structCid + (1 : UInt32)).toNat ≤ lim.toNat := Nat.le_trans hmr89 hlim
  have hvisSLim : cs.isVisibleAt structCid lim = true := isVisibleAt_of_declLimit_succ_le hvisS hlimS
  have hlim8 : w8.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb89.mrLe hlim
  have hlim7 : w7.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb78.mrLe hlim8
  have hlim6 : w6.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb67.mrLe hlim7
  have hlim5 : w5.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb56.mrLe hlim6
  have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb35.mrLe hlim5
  have hInfA' := hInfA lim caps hlim3 hcomp hcs
  have hRedTa' := hRedTa lim caps hlim3 hcomp hcs
  have hCert' := hCertRes lim caps hlim5
    ((hpb34.tcEq.trans hpb13.tcEq) ▸ hcomp) ((hpb34.arenaExt.env_eq_get.trans hpb13.arenaExt.env_eq_get) ▸ hcs)
  have hInfB' := hInfB lim caps hlim6 (hpb15R.tcEq ▸ hcomp) (hpb15R.arenaExt.env_eq_get ▸ hcs)
  have hRedTb' := hRedTb lim caps hlim7 (hpb16.tcEq ▸ hcomp) (hpb16.arenaExt.env_eq_get ▸ hcs)
  have hDE' := hDEOk hEqAcc lim caps hlim8 (hpb17.tcEq ▸ hcomp) (hpb17.arenaExt.env_eq_get ▸ hcs)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hPiRes hCert'
  rw [hZetaSort] at hPiRes
  have hfs89 : FVarSameActive w8.fvars w9.fvars := hpb89.fvarSame
  have hfs79 : FVarSameActive w7.fvars w9.fvars := hpb78.fvarSame.trans hfs89
  have hfs69 : FVarSameActive w6.fvars w9.fvars := hpb67.fvarSame.trans hfs79
  have hfs59 : FVarSameActive w5.fvars w9.fvars := hpb56.fvarSame.trans hfs69
  have hfs39 : FVarSameActive w3.fvars w9.fvars := hpb35.fvarSame.trans hfs59
  have hep89 : w9.curEpoch = w8.curEpoch := hpb89.epEq
  have hep79 : w9.curEpoch = w7.curEpoch := hep89.trans hpb78.epEq
  have hep69 : w9.curEpoch = w6.curEpoch := hep79.trans hpb67.epEq
  have hep59 : w9.curEpoch = w5.curEpoch := hep69.trans hpb56.epEq
  have hep39 : w9.curEpoch = w3.curEpoch := hep59.trans hpb35.epEq
  have hRcEq : ∀ {wA : ConIxWorker} (hwA : WorkerInv envAt wA) (hsa : FVarSameActive wA.fvars w9.fvars)
      (hep : w9.curEpoch = wA.curEpoch) {E : Expr .anon},
      ActiveExpr wA.fvars E → renCanon wA.fvars E = renCanon w9.fvars E := fun {_} hwA hsa hep {_} hActE =>
    (renCanon_sameActive hwA.fvarValid (hep ▸ hpb19.inv'.fvarValid) hsa hActE).symm
  have hMapEq : ∀ {wA : ConIxWorker} (hwA : WorkerInv envAt wA) (hsa : FVarSameActive wA.fvars w9.fvars)
      (hep : w9.curEpoch = wA.curEpoch) (xs : List (Expr .anon)), (∀ z ∈ xs, ActiveExpr wA.fvars z) →
      xs.map (renCanon wA.fvars) = xs.map (renCanon w9.fvars) := fun hwA hsa hep xs hxs =>
    List.map_congr_left fun z hz => hRcEq hwA hsa hep (hxs z hz)
  rw [← hfs39.activeDepth_eq, hRcEq hpb13.inv' hfs39 hep39 ((hpb13.activeExpr_iff A).mpr hActA),
      hRcEq hpb13.inv' hfs39 hep39 hActTa] at hInfA'
  rw [← hfs39.activeDepth_eq, hRcEq hpb13.inv' hfs39 hep39 hActTa, hRcEq hpb13.inv' hfs39 hep39 hActWta] at hRedTa'
  rw [← hfs59.activeDepth_eq, hRcEq hpb35.inv' hfs59 hep59 ((hpb45.activeExpr_iff InstTy).mpr hActInst),
      hMapEq hpb35.inv' hfs59 hep59 Wta.getAppArgs (fun z hz => fVarsOrdered_getAppArgs ((hpb35.fvarSame.activeExpr_iff Wta).mpr hActWta) z hz)] at hCert'
  rw [← hfs69.activeDepth_eq, hRcEq hpb16.inv' hfs69 hep69 ((hpb16.activeExpr_iff B).mpr hActB),
      hRcEq hpb16.inv' hfs69 hep69 hActTb] at hInfB'
  rw [← hfs79.activeDepth_eq, hRcEq hpb17.inv' hfs79 hep79 ((hpb67.activeExpr_iff Tb).mpr hActTb),
      hRcEq hpb17.inv' hfs79 hep79 hActWtb] at hRedTb'
  rw [← hfs89.activeDepth_eq,
      hRcEq hpb18.inv' hfs89 hep89 (((hfs37.trans hpb78.fvarSame).activeExpr_iff Wta).mpr hActWta),
      hRcEq hpb18.inv' hfs89 hep89 ((hpb78.activeExpr_iff Wtb).mpr hActWtb)] at hDE'
  exact structUnit_conclude_fs hpb13.inv'.envSim.toEnvSim hvisSLim hneP hkS hUnBit hFnTEq
    (hUsTLen.trans hlvT) hInfA' hRedTa' hInfB' hRedTb' hDE'
    (fun cvT caps hF => hIndInstS cvT caps hvisSLim hF)
    hInstNL (by rw [hUsTLen, hlvT]; exact hInstLE) hPiRes hCert'

theorem tryProofIrrelOrUnitKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (tryProofIrrelOrUnitKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, hEq, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta tryProofIrrelOrUnitKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only [setWorkerArgSp_eq]
  extract_lets hpA hpB
  -- 1. Full-delta projection retry block (`wP, aP, bP, projOk`)
  have hProjSpec : ∃ wP aP bP projOk,
      (if (hpA || hpB) = true then
         whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
           (if hpA = true then whnfKhm fuel true w a else (w, a))
           fun wA a1 =>
             if isSentinel32 a1 = true then (wA, a, b, false)
             else
               whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                 (if hpB = true then whnfKhm fuel true wA b else (wA, b))
                 fun wB b1 =>
                   if isSentinel32 b1 = true then (wB, a1, b, false)
                   else
                     let progA := hpA && !projHeadUnchanged wB.arena a a1
                     let progB := hpB && !projHeadUnchanged wB.arena b b1
                     (wB, if progA = true then a1 else a, if progB = true then b1 else b, progA || progB)
       else (w, a, b, false)) = (wP, aP, bP, projOk) ∧
      WorkerPostBase envAt w wP ∧
      (projOk = true → ∃ A' B',
        ExprDenotes wP.arena aP A' ∧ ExprDenotes wP.arena bP B' ∧
        ActiveExpr wP.fvars A' ∧ ActiveExpr wP.fvars B' ∧
        ∀ lim caps, wP.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) wP.fvars.activeDepth.toNat (renCanon wP.fvars A) (renCanon wP.fvars A') ∧
          KhmRedLE_C (envAt lim) wP.fvars.activeDepth.toNat (renCanon wP.fvars B) (renCanon wP.fvars B')) := by
    cases hOr : (hpA || hpB) with
    | false =>
      exact ⟨w, a, b, false, rfl, WorkerPostBase.refl hw, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_true_fs]
      have hStepA : ∃ wA a1, (if hpA = true then whnfKhm fuel true w a else (w, a)) = (wA, a1) ∧
          WorkerPostBase envAt w wA ∧
          (isSentinel32 a1 = false → ∃ A1, ExprDenotes wA.arena a1 A1 ∧ ActiveExpr wA.fvars A1 ∧
            ∀ lim caps, wA.maxReadLim.toNat ≤ lim.toNat →
              capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
              KhmRedLE_C (envAt lim) wA.fvars.activeDepth.toNat (renCanon wA.fvars A) (renCanon wA.fvars A1)) := by
        cases hpA with
        | false =>
          exact ⟨w, a, rfl, WorkerPostBase.refl hw, fun _ => ⟨A, hA, hActA, fun _ _ _ _ _ => khmRedLE_C_refl (renCanon_noLetE _ _)⟩⟩
        | true =>
          rw [ite_true_fs]
          have hW := ih.hWhnf true w a A hw hA hActA
          rcases hrW : whnfKhm fuel true w a with ⟨wA, a1⟩
          rw [hrW] at hW
          obtain ⟨hpbA, hAOk⟩ := hW
          exact ⟨wA, a1, rfl, hpbA, fun hns => let ⟨A1, h1, _, _, h2, h3⟩ := hAOk hns; ⟨A1, h1, h2, h3⟩⟩
      obtain ⟨wA, a1, hrA, hpbA, hAOk⟩ := hStepA
      rw [hrA]; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
      cases hnsA : isSentinel32 a1 with
      | true =>
        rw [ite_true_fs]
        exact ⟨wA, a, b, false, rfl, hpbA, fun h => Bool.noConfusion h⟩
      | false =>
        rw [ite_false_fs]
        obtain ⟨A1, hA1D, hActA1, hRedA1⟩ := hAOk hnsA
        have hStepB : ∃ wB b1, (if hpB = true then whnfKhm fuel true wA b else (wA, b)) = (wB, b1) ∧
            WorkerPostBase envAt wA wB ∧
            (isSentinel32 b1 = false → ∃ B1, ExprDenotes wB.arena b1 B1 ∧ ActiveExpr wB.fvars B1 ∧
              ∀ lim caps, wB.maxReadLim.toNat ≤ lim.toNat →
                capsCompatible wA.taskCaps caps = true → CapsSound wA.arena.env envAt lim caps →
                KhmRedLE_C (envAt lim) wB.fvars.activeDepth.toNat (renCanon wB.fvars B) (renCanon wB.fvars B1)) := by
          cases hpB with
          | false =>
            exact ⟨wA, b, rfl, WorkerPostBase.refl hpbA.inv', fun _ =>
              ⟨B, hB.mono hpbA.arenaExt, (hpbA.activeExpr_iff B).mpr hActB, fun _ _ _ _ _ => khmRedLE_C_refl (renCanon_noLetE _ _)⟩⟩
          | true =>
            rw [ite_true_fs]
            have hW := ih.hWhnf true wA b B hpbA.inv' (hB.mono hpbA.arenaExt) ((hpbA.activeExpr_iff B).mpr hActB)
            rcases hrW : whnfKhm fuel true wA b with ⟨wB, b1⟩
            rw [hrW] at hW
            obtain ⟨hpbB, hBOk⟩ := hW
            exact ⟨wB, b1, rfl, hpbB, fun hns => let ⟨B1, h1, _, _, h2, h3⟩ := hBOk hns; ⟨B1, h1, h2, h3⟩⟩
        obtain ⟨wB, b1, hrB, hpbB, hBOk⟩ := hStepB
        rw [hrB, prod_casesOn_mk_fs]
        have hpbAB := hpbA.trans hpbB
        cases hnsB : isSentinel32 b1 with
        | true =>
          rw [ite_true_fs]
          exact ⟨wB, a1, b, false, rfl, hpbAB, fun h => Bool.noConfusion h⟩
        | false =>
          rw [ite_false_fs]
          obtain ⟨B1, hB1D, hActB1, hRedB1⟩ := hBOk hnsB
          let progA := hpA && !projHeadUnchanged wB.arena a a1
          let progB := hpB && !projHeadUnchanged wB.arena b b1
          refine ⟨wB, if progA = true then a1 else a, if progB = true then b1 else b, progA || progB,
                  rfl, hpbAB, fun _ => ?_⟩
          refine ⟨if progA = true then A1 else A, if progB = true then B1 else B,
                  ?_, ?_, ?_, ?_, fun lim caps hlim hcomp hcs => ⟨?_, ?_⟩⟩
          · cases progA <;> simp [hA1D.mono hpbB.arenaExt, hA.mono hpbAB.arenaExt]
          · cases progB <;> simp [hB1D, hB.mono hpbAB.arenaExt]
          · cases progA <;> simp [(hpbB.activeExpr_iff A1).mpr hActA1, (hpbAB.activeExpr_iff A).mpr hActA]
          · cases progB <;> simp [hActB1, (hpbAB.activeExpr_iff B).mpr hActB]
          · cases progA
            · exact khmRedLE_C_refl (renCanon_noLetE _ _)
            · simp only [↓reduceIte]
              rw [hpbB.activeDepth_eq, hpbB.renCanon_eq hpbA.inv' ((hpbA.activeExpr_iff A).mpr hActA),
                  hpbB.renCanon_eq hpbA.inv' hActA1]
              exact hRedA1 lim caps (Nat.le_trans hpbB.mrLe hlim) hcomp hcs
          · cases progB
            · exact khmRedLE_C_refl (renCanon_noLetE _ _)
            · simp only [↓reduceIte]
              exact hRedB1 lim caps hlim (hpbA.tcEq ▸ hcomp) (hpbA.arenaExt.env_eq_get ▸ hcs)
  obtain ⟨wP, aP, bP, projOk, hrP, hpbP, hProjOk⟩ := hProjSpec
  rw [hrP]; delta defEqCoreKhm.match_1; rw [prod_casesOn_mk_fs]
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hPOk => ?_) (fun _ => ?_)
  · obtain ⟨A', B', hA'D, hB'D, hActA', hActB', hRedsP⟩ := hProjOk hPOk
    have hDE := ih.hDefEq wP aP bP A' B' hpbP.inv' hA'D hB'D hActA' hActB'
    rcases hrDE : defEqKhm fuel wP aP bP with ⟨wQ, okQ⟩
    rw [hrDE] at hDE
    obtain ⟨hpbQ, hDEOk⟩ := hDE
    refine ⟨hpbP.trans hpbQ, fun hacc lim caps hlim hcomp hcs => ?_⟩
    have hDE1 := hDEOk hacc lim caps hlim (hpbP.tcEq ▸ hcomp) (hpbP.arenaExt.env_eq_get ▸ hcs)
    have ⟨hRA, hRB⟩ := hRedsP lim caps (Nat.le_trans hpbQ.mrLe hlim) hcomp hcs
    rw [hpbQ.activeDepth_eq, hpbQ.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff A).mpr hActA),
        hpbQ.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff B).mpr hActB)]
    rw [hpbQ.activeDepth_eq, hpbQ.renCanon_eq hpbP.inv' hActA', hpbQ.renCanon_eq hpbP.inv' hActB'] at hDE1
    exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) hRA
      (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) hRB hDE1 (renCanon_noLetE _ _))
      (renCanon_noLetE _ _)
  -- 2. Slow `DefEq.proofIrrel` (gated on `!isNeverProofFast`) & `DefEq.unitLike`
  have hPASpec : ∃ w1 pA,
      (if (isNeverProofFast wP.arena a || isNeverProofFast wP.arena b) = true then (wP, false)
       else isProofSlowKhm fuel wP a) = (w1, pA) ∧
      WorkerPostBase envAt wP w1 ∧
      (pA = true → ∀ lim caps, w1.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible wP.taskCaps caps = true → CapsSound wP.arena.env envAt lim caps →
        ∃ Ta Tta U,
          KhmInfer (envAt lim) .io w1.fvars.activeDepth.toNat (renCanon w1.fvars A) Ta ∧
          KhmInfer (envAt lim) .io w1.fvars.activeDepth.toNat Ta Tta ∧
          KhmRed (envAt lim) w1.fvars.activeDepth.toNat Tta (.sort U) ∧
          (∀ φ, Level.eval φ U = 0)) := by
    cases hnp : (isNeverProofFast wP.arena a || isNeverProofFast wP.arena b) with
    | true => exact ⟨wP, false, rfl, WorkerPostBase.refl hpbP.inv', fun h => Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]
      have hPA := ih.hIsProofSlow wP a A hpbP.inv' (hA.mono hpbP.arenaExt) ((hpbP.activeExpr_iff A).mpr hActA)
      rcases hrPA : isProofSlowKhm fuel wP a with ⟨w1, pA⟩
      rw [hrPA] at hPA
      exact ⟨w1, pA, rfl, hPA.1, hPA.2⟩
  obtain ⟨w1, pA, hrPA, hpbP1, hPAOk⟩ := hPASpec
  rw [hrPA]; delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
  have hpb1 := hpbP.trans hpbP1
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpAT => ?_) (fun _ => ?_)
  · have hPB := ih.hIsProofSlow w1 b B hpb1.inv' (hB.mono hpb1.arenaExt) ((hpb1.activeExpr_iff B).mpr hActB)
    rcases hrPB : isProofSlowKhm fuel w1 b with ⟨w2, pB⟩
    rw [hrPB] at hPB
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hPBOk⟩ := hPB
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpBT => ?_)
      (fun _ => ⟨hpb1.trans hpb2, fun h => absurd h acceptVerdict_ne_fallback_fs⟩)
    refine ⟨hpb1.trans hpb2, fun _ lim caps hlim hcomp hcs => ?_⟩
    obtain ⟨Ta, Tta, U, hIa, hITa, hRa, hU0⟩ := hPAOk hpAT lim caps (Nat.le_trans hpb2.mrLe hlim) (hpbP.tcEq ▸ hcomp) (hpbP.arenaExt.env_eq_get ▸ hcs)
    obtain ⟨Tb, Ttb, V, hIb, hITb, hRb, hV0⟩ := hPBOk hpBT lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
    rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff A).mpr hActA)]
    rw [hpb2.activeDepth_eq] at hIb hITb hRb
    exact .proofIrrel hIa hITa hRa hU0 hIb hITb hRb hV0
  · extract_lets etaDir x y
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun _ => ?_) (fun _ => ?_)
    · cases hdir : (etaDir == (1 : UInt32)) with
      | true =>
        have hx : x = a := by dsimp only [x]; rw [hdir]; rfl
        have hy : y = b := by dsimp only [y]; rw [hdir]; rfl
        rw [hx, hy]
        have hSE := tryProofIrrelOrUnitKhm_structEta_fs ih w1 a b A B hpb1.inv'
          (hA.mono hpb1.arenaExt) (hB.mono hpb1.arenaExt)
          ((hpb1.activeExpr_iff A).mpr hActA) ((hpb1.activeExpr_iff B).mpr hActB)
        exact ⟨hpb1.trans hSE.1, fun hacc lim caps hlim hcomp hcs =>
          hSE.2 hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩
      | false =>
        have hx : x = b := by dsimp only [x]; rw [hdir]; rfl
        have hy : y = a := by dsimp only [y]; rw [hdir]; rfl
        rw [hx, hy]
        have hSE := tryProofIrrelOrUnitKhm_structEta_fs ih w1 b a B A hpb1.inv'
          (hB.mono hpb1.arenaExt) (hA.mono hpb1.arenaExt)
          ((hpb1.activeExpr_iff B).mpr hActB) ((hpb1.activeExpr_iff A).mpr hActA)
        exact ⟨hpb1.trans hSE.1, fun hacc lim caps hlim hcomp hcs =>
          .symm (hSE.2 hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs))⟩
    · refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
        (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun _ => ?_)
      have hIA := ih.hInfer true w1 a A hpb1.inv' (hA.mono hpb1.arenaExt) ((hpb1.activeExpr_iff A).mpr hActA)
      rcases hrIA : inferKhm fuel true w1 a with ⟨w2, ta⟩
      rw [hrIA] at hIA
      delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb2, hIAOk⟩ := hIA
      have hpb12 := hpb1.trans hpb2
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
        (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns2 => ?_)
      obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIAOk hns2
      have hWA := ih.hWhnf true w2 ta Ta hpb2.inv' hTaD hActTa
      rcases hrWA : whnfKhm fuel true w2 ta with ⟨w3, wta⟩
      rw [hrWA] at hWA
      rw [prod_casesOn_mk_fs]
      obtain ⟨hpb3, hWAOk⟩ := hWA
      have hpb13 := hpb12.trans hpb3
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
        (fun _ => ⟨hpb13, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns3 => ?_)
      obtain ⟨Wta, hWtaD, _, _, hActWta, hRedA⟩ := hWAOk hns3
      refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpu3 => ?_) (fun _ => ?_)
      · have ⟨hc31, hcid3B⟩ := (Bool.and_eq_true _ _).mp hpu3
        have ⟨hc30, hct3T⟩ := (Bool.and_eq_true _ _).mp hc31
        have ⟨hcapPU, hvisPU⟩ := (Bool.and_eq_true _ _).mp hc30
        have hcid3 : w3.arena.exprArg0 wta = cidPUnit := (beqU32_eq_true _ _).mp hcid3B
        obtain ⟨usA, hWtaEq, _, _⟩ := hWtaD.const_inv hct3T
        have hIB := ih.hInfer true w3 b B hpb3.inv' (hB.mono hpb13.arenaExt) ((hpb13.activeExpr_iff B).mpr hActB)
        rcases hrIB : inferKhm fuel true w3 b with ⟨w4, tb⟩
        rw [hrIB] at hIB
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb4, hIBOk⟩ := hIB
        have hpb14 := hpb13.trans hpb4
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
          (fun _ => ⟨hpb14, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns4 => ?_)
        obtain ⟨Tb, hTbD, _, _, hActTb, hInfB⟩ := hIBOk hns4
        have hWB := ih.hWhnf true w4 tb Tb hpb4.inv' hTbD hActTb
        rcases hrWB : whnfKhm fuel true w4 tb with ⟨w5, wtb⟩
        rw [hrWB] at hWB
        rw [prod_casesOn_mk_fs]
        obtain ⟨hpb5, hWBOk⟩ := hWB
        have hpb15 := hpb14.trans hpb5
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
          (fun _ => ⟨hpb15, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hchk5 => ?_)
        have ⟨hc51, hc53⟩ := Bool.or_eq_false_iff.mp hchk5
        have ⟨hns5, hct5F⟩ := Bool.or_eq_false_iff.mp hc51
        have hct5T : isConstTag (w5.arena.exprTag wtb) = true := by
          cases hb : isConstTag (w5.arena.exprTag wtb) with | true => rfl | false => rw [hb] at hct5F; exact Bool.noConfusion hct5F
        have hcid5 : w5.arena.exprArg0 wtb = cidPUnit := by
          cases hb : (w5.arena.exprArg0 wtb == cidPUnit) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : (w5.arena.exprArg0 wtb != cidPUnit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
            rw [this] at hc53; exact Bool.noConfusion hc53
        obtain ⟨Wtb, hWtbD, _, _, _, hRedB⟩ := hWBOk hns5
        obtain ⟨usB, hWtbEq, _, _⟩ := hWtbD.const_inv hct5T
        extract_lets w6
        have hvis5 : w5.arena.env.consts.isVisibleAt cidPUnit w5.taskLimit = true := by
          rw [hpb15.tlEq, ← hpb13.tlEq, hpb15.arenaExt.env_eq_get, ← hpb13.arenaExt.env_eq_get]; exact hvisPU
        obtain ⟨hpb6, _, _, _, _⟩ := noteReadLim_workerInv hpb5.inv' (declLimit_succ_le_of_visible hvis5).2
        have hpb16 := hpb15.trans hpb6
        refine ⟨hpb16, fun _ lim caps hlim hcomp hcs => ?_⟩
        have hlim5 : w5.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb6.mrLe hlim
        have hlim4 : w4.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb5.mrLe hlim5
        have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim4
        have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
        obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
        obtain ⟨Wa0, hRedWa0, hWaLE⟩ := hRedA lim caps hlim3 (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
        obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfB lim caps hlim4 (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)
        obtain ⟨Wb0, hRedWb0, hWbLE⟩ := hRedB lim caps hlim5 (hpb14.tcEq ▸ hcomp) (hpb14.arenaExt.env_eq_get ▸ hcs)
        rw [hpb3.renCanon_eq hpb2.inv' hActTa] at hRedWa0
        rw [hpb5.renCanon_eq hpb4.inv' hActTb] at hRedWb0
        obtain ⟨Wa, hWaLE2, hRedWa⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedWa0 hKaLE.symm
        obtain ⟨Wb, hWbLE2, hRedWb⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedWb0 hKbLE.symm
        have hWtaRC : renCanon w3.fvars Wta = .const punitName usA := by
          rw [hWtaEq, hcid3, hpb13.arenaExt.env_eq_get,
              hw.envSim.pinnedRoles cidPUnit .punit (by decide)]; rfl
        have hWtbRC : renCanon w5.fvars Wtb = .const punitName usB := by
          rw [hWtbEq, hcid5, hpb15.arenaExt.env_eq_get,
              hw.envSim.pinnedRoles cidPUnit .punit (by decide)]; rfl
        rw [hWtaRC] at hWaLE
        rw [hWtbRC] at hWbLE
        have hWaC := hWaLE2.symm.trans hWaLE
        have hWbC := hWbLE2.symm.trans hWbLE
        cases hWaC with
        | @const _ usA' _ _ =>
          cases hWbC with
          | @const _ usB' _ _ =>
            have hcapPU' : capsHasPUnit caps = true :=
              capsCompatible_hasPUnit (hpb13.tcEq ▸ hcomp) hcapPU
            have huA : isUnitLikeTy (envAt lim) (.const punitName usA') = true := hcs.punit hcapPU' usA'
            have huB : isUnitLikeTy (envAt lim) (.const punitName usB') = true := hcs.punit hcapPU' usB'
            have hpb26 := (hpb3.trans hpb4).trans (hpb5.trans hpb6)
            have hpb46 := hpb5.trans hpb6
            rw [hpb26.activeDepth_eq,
                hpb26.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff A).mpr hActA),
                hpb46.renCanon_eq hpb4.inv' ((hpb14.activeExpr_iff B).mpr hActB)]
            rw [hpb3.activeDepth_eq] at hRedWa
            rw [(hpb3.trans hpb4).activeDepth_eq] at hInfKb
            rw [((hpb3.trans hpb4).trans hpb5).activeDepth_eq] at hRedWb
            exact .unitLike hInfKa hRedWa huA hInfKb hRedWb huB
      · have hSU := tryProofIrrelOrUnitKhm_structUnit_fs ih w1 w3 b wta A B Ta Wta (hpb2.trans hpb3)
          (hB.mono hpb1.arenaExt) ((hpb1.activeExpr_iff A).mpr hActA) ((hpb1.activeExpr_iff B).mpr hActB)
          ((hpb3.activeExpr_iff Ta).mpr hActTa) hActWta hWtaD
          (fun lim caps hlim hcomp hcs => by
            have h1 := hInfA lim caps (Nat.le_trans hpb3.mrLe hlim) hcomp hcs
            rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff A).mpr hActA),
                hpb3.renCanon_eq hpb2.inv' hActTa]
            exact h1)
          (fun lim caps hlim hcomp hcs =>
            hRedA lim caps hlim (hpb2.tcEq ▸ hcomp) (hpb2.arenaExt.env_eq_get ▸ hcs))
        exact ⟨hpb1.trans hSU.1, fun hacc lim caps hlim hcomp hcs =>
          hSU.2 hacc lim caps hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)⟩

theorem checkTelescopeCertsKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (ty : ExprId) (argBase argCount k lastOverride : UInt32)
      (lic : Bool) (Ty : Expr .anon) (args : List (Expr .anon)),
      WorkerInv envAt w → ExprDenotes w.arena ty Ty → ActiveExpr w.fvars Ty →
      CertSlotsDenote w.arena w.wm w.fvars argBase argCount k lastOverride args →
      CheckTelescopeCertsPost envAt w lic Ty args k
        (checkTelescopeCertsKhm (fuel + 1) w ty argBase argCount k lastOverride lic) := by
  intro w ty argBase argCount k lastOverride lic Ty args hw hTy hActTy hSlots
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hEq w) ty) argBase) argCount) k) lastOverride) lic]
  delta checkTelescopeCertsKhm._f
  conv => arg 7; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic Ty args k) (fun hle => ?_) (fun hlt => ?_)
  · have hack : argCount.toNat ≤ k.toNat := (u32Le_eq_true _ _).mp hle
    refine ⟨WorkerPostBase.refl hw, fun _ => ⟨Ty, hTy, hActTy, ?_, fun _ _ _ _ _ => ?_⟩⟩
    · rw [List.drop_of_length_le (by have := hSlots.lenEq; omega), List.map_nil]; rfl
    · rw [List.drop_of_length_le (by have := hSlots.lenEq; omega)]
      exact .nil
  · have hklt : k.toNat < argCount.toNat := by
      cases Nat.lt_or_ge k.toNat argCount.toNat with
      | inl h => exact h
      | inr h => rw [(u32Le_eq_true _ _).mpr h] at hlt; exact Bool.noConfusion hlt
    refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic Ty args k)
      (fun _ => ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun htag => ?_)
    have htEq : w.arena.exprTag ty = etagForallE := by
      cases hb : (w.arena.exprTag ty == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w.arena.exprTag ty != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at htag; exact Bool.noConfusion htag
    cases hTy with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ Dom Body _ _ ha0 ha1 hDomD hBodyD =>
      let mb : BinderMeta := { pw := decodePwCode8 (w.arena.exprPwCode ty) }
      extract_lets dom body arg pw
      obtain ⟨hActArg, hOvrD, hStkD⟩ := hSlots.slots k.toNat hklt (Nat.le_refl _)
      have hDomD' : ExprDenotes w.arena dom Dom := by dsimp only [dom]; rw [ha0]; exact hDomD
      have hBodyD' : ExprDenotes w.arena body Body := by dsimp only [body]; rw [ha1]; exact hBodyD
      have hArgD : ExprDenotes w.arena arg (args[k.toNat]'(by have := hSlots.lenEq; omega)) := by
        dsimp only [arg]
        have hkEq : UInt32.ofNat k.toNat = k := u32_eq_of_toNat_eq_fs (u32_ofNat_toNat_fs k.toNat_lt)
        cases hb : (lastOverride != nullHandle && k + (1 : UInt32) == argCount) with
        | true => rw [ite_true_fs]; exact hOvrD (by rwa [hkEq])
        | false =>
          rw [ite_false_fs]
          have ⟨_, hd⟩ := hStkD (by rwa [hkEq])
          rwa [hkEq] at hd
      have hActDom : ActiveExpr w.fvars Dom := hActTy.1
      have hActBody : ActiveExpr w.fvars Body := hActTy.2
      have hdropA : args.drop k.toNat = (args[k.toNat]'(by have := hSlots.lenEq; omega)) :: args.drop (k.toNat + 1) :=
        List.drop_eq_getElem_cons (by have := hSlots.lenEq; omega)
      have hkAdd : (k + (1 : UInt32)).toNat = k.toNat + 1 :=
        u32_add_toNat_fs (by have := argCount.toNat_lt; show k.toNat + 1 < 2 ^ 32; omega)
      have hRCForall : ∀ (t : ScopedFVarTable),
          renCanon t (.forallE Dom Body mb) = .forallE (renCanon t Dom) (renCanon t Body) mb := fun _ => rfl
      refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic (.forallE Dom Body mb) args k)
        (fun hLicNev => ?_) (fun _ => ?_)
      · -- `.never` slot with `lic = true`: `KhmCerts.skip`
        have ⟨hlicT, hpwNev⟩ := (Bool.and_eq_true _ _).mp hLicNev
        have hpwNevEq : pw = pwCodeNever := (beqU32_eq_true _ _).mp hpwNev
        have hmbNev : mb.pw.isNever = true := by
          dsimp only [mb]; dsimp only [pw] at hpwNevEq; rw [hpwNevEq]; decide
        dsimp only [ConIxWorker.withWmInst1, ConIxWorker.withWmInst1Go]
        have hi1 := wmInst1_sound 1024 w.arena w.wm body arg w.curEpoch hw.arenaInv hw.wmWF hBodyD' hArgD (by decide)
        rcases hri1 : wmInst1 1024 w.arena w.wm body arg w.curEpoch with ⟨a1, wm1, nextTy⟩
        rw [hri1] at hi1
        dsimp only [Prod.fst, Prod.snd]
        obtain ⟨hext1, hi1A, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hNextOk⟩ := hi1
        have hpb1 : WorkerPostBase envAt w { w with arena := a1, wm := wm1 } :=
          ⟨hext1, hw.withArenaWm hext1 hi1A hwm1, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
           fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
        have hNextD := hNextOk hns1
        have hZeta1 : zeta (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) =
            (zeta Body).instantiate1 (zeta (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 :=
          wmInst1_zeta_eq hw.arenaInv hBodyD' hArgD (by rw [hri1]; exact hns1)
        have hActNext : ActiveExpr w.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) :=
          fVarsOrdered_instantiate1 hActArg 0 hActBody
        have hSlots1 : CertSlotsDenote a1 wm1 w.fvars argBase argCount (k + (1 : UInt32)) lastOverride args := by
          have hm := hSlots.mono hpb1
          exact ⟨hm.lenEq, by rw [hkAdd]; omega, fun j hj hkj => hm.slots j hj (by rw [hkAdd] at hkj; omega)⟩
        have hRec := ih.hCerts { w with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride lic
          (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) args hpb1.inv' hNextD hActNext hSlots1
        rcases hrR : checkTelescopeCertsKhm fuel { w with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride lic with ⟨w2, res2⟩
        rw [hrR] at hRec
        obtain ⟨hpb2, hRecOk⟩ := hRec
        refine ⟨hpb1.trans hpb2, fun hnsR => ?_⟩
        obtain ⟨Res, hResD, hActRes, hPiRes, hCertRec⟩ := hRecOk hnsR
        refine ⟨Res, hResD, hActRes, ?_, fun lim caps hlim hcomp hcs => ?_⟩
        · rw [hdropA, List.map_cons]; dsimp only [zeta, piResidual]
          rw [← hZeta1, ← hkAdd]; exact hPiRes
        · have hC := hCertRec lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
          rw [hdropA, List.map_cons, hRCForall]
          refine .skip hlicT hmbNev ?_
          have hInstRC : (renCanon w2.fvars Body).instantiate1 (renCanon w2.fvars (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 =
              renCanon w2.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) := by
            unfold renCanon; rw [hZeta1, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
              Expr.renFV_instantiate1]
          rw [hInstRC, ← hkAdd]
          exact hC
      · -- Certified slot: `inferKhm true arg`, `defEqKhm ta dom`, `wmInst1`, recurse!
        have hI := ih.hInfer true w arg (args[k.toNat]'(by have := hSlots.lenEq; omega)) hw hArgD hActArg
        rcases hrI : inferKhm fuel true w arg with ⟨w1, ta⟩
        rw [hrI] at hI
        delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hIOk⟩ := hI
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns1 => ?_)
        obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIOk hns1
        have hDE := ih.hDefEq w1 ta dom Ta Dom hpb1.inv' hTaD (hDomD'.mono hpb1.arenaExt) hActTa
          ((hpb1.activeExpr_iff Dom).mpr hActDom)
        rcases hrDE : defEqKhm fuel w1 ta dom with ⟨w2, okEq⟩
        rw [hrDE] at hDE
        delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb2, hDEOk⟩ := hDE
        have hpb12 := hpb1.trans hpb2
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb12, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hokEq => ?_)
        have hokEqT : okEq = acceptVerdict32 := by
          cases hb : (okEq == acceptVerdict32) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : (okEq != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
            rw [this] at hokEq; exact Bool.noConfusion hokEq
        dsimp only [ConIxWorker.withWmInst1, ConIxWorker.withWmInst1Go]
        have hi2 := wmInst1_sound 1024 w2.arena w2.wm body arg w2.curEpoch hpb2.inv'.arenaInv hpb2.inv'.wmWF
          (hBodyD'.mono hpb12.arenaExt) (hArgD.mono hpb12.arenaExt) (by decide)
        rcases hri2 : wmInst1 1024 w2.arena w2.wm body arg w2.curEpoch with ⟨a1, wm1, nextTy⟩
        rw [hri2] at hi2
        dsimp only [Prod.fst, Prod.snd]
        obtain ⟨hext3, hi3A, hwm3, haS3, haSp3, haC3, heSp3, heC3, heK3, hpSt3, hpFd3, hpMk3, hpSp3, hpC3, _, _, _, hNextOk⟩ := hi2
        have hpb3 : WorkerPostBase envAt w2 { w2 with arena := a1, wm := wm1 } :=
          ⟨hext3, hpb2.inv'.withArenaWm hext3 hi3A hwm3, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           haSp3, haC3, fun _ _ => by unfold WmArea.argAt; rw [haS3], hpSp3, hpC3,
           fun _ _ => by rw [hpSt3, hpFd3, hpMk3]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp3, heC3, heK3⟩⟩
        have hpb13 := hpb12.trans hpb3
        refine ite_elim_fs (P := CheckTelescopeCertsPost envAt w lic (.forallE Dom Body mb) args k)
          (fun _ => ⟨hpb13, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩) (fun hns2 => ?_)
        have hNextD := hNextOk hns2
        have hZeta2 : zeta (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) =
            (zeta Body).instantiate1 (zeta (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 :=
          wmInst1_zeta_eq hpb2.inv'.arenaInv (hBodyD'.mono hpb12.arenaExt) (hArgD.mono hpb12.arenaExt)
            (by rw [hri2]; exact hns2)
        have hActNext : ActiveExpr w2.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) :=
          fVarsOrdered_instantiate1 ((hpb12.activeExpr_iff _).mpr hActArg) 0 ((hpb12.activeExpr_iff _).mpr hActBody)
        have hSlots3 : CertSlotsDenote a1 wm1 w2.fvars argBase argCount (k + (1 : UInt32)) lastOverride args := by
          have hm := hSlots.mono hpb13
          exact ⟨hm.lenEq, by rw [hkAdd]; omega, fun j hj hkj => hm.slots j hj (by rw [hkAdd] at hkj; omega)⟩
        have hRec := ih.hCerts { w2 with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride lic
          (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) args hpb3.inv' hNextD hActNext hSlots3
        rcases hrR : checkTelescopeCertsKhm fuel { w2 with arena := a1, wm := wm1 } nextTy argBase argCount (k + (1 : UInt32)) lastOverride lic with ⟨w3, res3⟩
        rw [hrR] at hRec
        obtain ⟨hpb4, hRecOk⟩ := hRec
        have hpb14 := hpb13.trans hpb4
        refine ⟨hpb14, fun hnsR => ?_⟩
        obtain ⟨Res, hResD, hActRes, hPiRes, hCertRec⟩ := hRecOk hnsR
        refine ⟨Res, hResD, hActRes, ?_, fun lim caps hlim hcomp hcs => ?_⟩
        · rw [hdropA, List.map_cons]; dsimp only [zeta, piResidual]
          rw [← hZeta2, ← hkAdd]; exact hPiRes
        · have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
          have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
          obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim1 hcomp hcs
          have hDE2 := hDEOk hokEqT lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
          have hC := hCertRec lim caps hlim (hpb13.tcEq ▸ hcomp) (hpb13.arenaExt.env_eq_get ▸ hcs)
          have hpb34 := hpb3.trans hpb4
          have hpb24 := hpb2.trans hpb34
          rw [hdropA, List.map_cons, hRCForall,
              hpb24.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr hActArg),
              hpb34.renCanon_eq hpb2.inv' ((hpb12.activeExpr_iff Dom).mpr hActDom)]
          rw [hpb2.renCanon_eq hpb1.inv' hActTa] at hDE2
          have hDEKa : KhmDefEq (envAt lim) w2.fvars.activeDepth.toNat Ka (renCanon w2.fvars Dom) :=
            khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE2 hKaLE.symm
              (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
          rw [hpb34.activeDepth_eq]
          rw [← hpb2.activeDepth_eq] at hInfKa
          have hInstRC : (renCanon w3.fvars Body).instantiate1
                (renCanon w1.fvars (args[k.toNat]'(by have := hSlots.lenEq; omega))) 0 =
              renCanon w3.fvars (Body.instantiate1 (args[k.toNat]'(by have := hSlots.lenEq; omega)) 0) := by
            rw [← hpb24.renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff _).mpr hActArg)]
            unfold renCanon; rw [hZeta2, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV, renFVarExpr_eq_renFV,
              Expr.renFV_instantiate1]
          refine .cert hInfKa hDEKa ?_
          rw [hInstRC, ← hkAdd, ← hpb34.activeDepth_eq]
          exact hC

/-! ### 5.3 Batch B2 Step Proofs (`whnfKhm`, `whnfResumeLoop`, `defEqKhm`, `tryFunEtaKhm`, `defEqLazyDeltaKhm`) -/

private theorem whnfResumeLoop_match1_elim_fs {P : ResolveIotaRes → Prop}
    {fMaj : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ResolveIotaRes}
    {fOther : WmStepRes → ResolveIotaRes}
    (s : WmStepRes)
    (hD : ∀ out, s = .done out → P (fOther (.done out)))
    (hF : s = .fallback → P (fOther .fallback))
    (hB : ∀ ty body arg ab pb, s = .needBeta ty body arg ab pb → P (fOther (.needBeta ty body arg ab pb)))
    (hP : ∀ ctorTy cBase cCount fVal oAB oPB, s = .needProjCert ctorTy cBase cCount fVal oAB oPB → P (fOther (.needProjCert ctorTy cBase cCount fVal oAB oPB)))
    (hI : ∀ recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB,
      s = .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB →
      P (fOther (.needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB)))
    (hM : ∀ recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB,
      s = .needIotaMajorWhnf recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB →
      P (fMaj recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB)) :
    P (whnfResumeLoop.match_1 (fun _ => ResolveIotaRes) s fMaj fOther) := by
  cases s with
  | done out => exact hD out rfl
  | fallback => exact hF rfl
  | needBeta ty body arg ab pb => exact hB ty body arg ab pb rfl
  | needProjCert ctorTy cBase cCount fVal oAB oPB => exact hP ctorTy cBase cCount fVal oAB oPB rfl
  | needIotaCert a b c d e f g h i j k l m n => exact hI a b c d e f g h i j k l m n rfl
  | needIotaMajorWhnf a b c d e f g h i j => exact hM a b c d e f g h i j rfl

theorem whnfKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (doDelta : Bool) (w : ConIxWorker) (e : ExprId) (E : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena e E → ActiveExpr w.fvars E →
      WhnfKhmPost envAt w E (whnfKhm (fuel + 1) doDelta w e) := by
  intro doDelta w e E hw hE hAct
  obtain ⟨rest, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq doDelta) w) e]
  delta whnfKhm._f
  conv => arg 4; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hSelfPost : WhnfKhmPost envAt w E (w, e) :=
    ⟨WorkerPostBase.refl hw, fun _ =>
      ⟨E, hE, fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hAct).2, hAct,
       fun _ _ _ _ _ => khmRedLE_C_refl (renCanon_noLetE _ _)⟩⟩
  have hFallPost : WhnfKhmPost envAt w E (w, fallbackSentinel32) :=
    ⟨WorkerPostBase.refl hw, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hFallPost) (fun _ => ?_)
  extract_lets t hit savedLim aBase pBase w0
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hFallPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun _ => hSelfPost) (fun _ => ?_)
  refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun hHitT => ?_) (fun _ => ?_)
  · -- Cache hit on `whnfC` or `whnfCoreC`
    have hHitSpec : hit.reqLim.toNat ≤ w.taskLimit.toNat ∧
        ∃ cp, capsCompatible cp w.taskCaps = true ∧
          WhnfCacheEntry envAt w.arena w.fvars e hit.val hit.reqLim cp := by
      dsimp only [hit] at hHitT ⊢
      cases doDelta with
      | true => rw [ite_true_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.whnfInv e w.taskLimit w.taskCaps hHitT
      | false => rw [ite_false_fs] at hHitT ⊢; exact EpochMap32.getHit_sound hw.whnfCoreInv e w.taskLimit w.taskCaps hHitT
    obtain ⟨hReqLe, cp, hcpComp, hnsV, E0, Out, hE0, hOutD, _, hSub, hSelf, hRedE⟩ := hHitSpec
    obtain rfl := hE0.det hE
    obtain ⟨hpbN, haN, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hw hReqLe
    refine ⟨hpbN, fun _ => ?_⟩
    rw [haN, hfvN]
    refine ⟨Out, hOutD, hSub, hSelf, fVarsOrdered_of_sub hAct hSub hSelf, fun lim caps hlim hcomp hcs => ?_⟩
    exact hRedE lim caps w.fvars.activeDepth.toNat (Nat.le_trans hReqRec hlim)
      (capsCompatible_trans hcpComp hcomp) hcs (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hAct)
  · -- Cache miss: run `whnfResumeLoop` on `w0` with `maxReadLim := 0`
    have hw0 : WorkerInv envAt w0 := hw.withMaxReadLim (Nat.zero_le _)
    have hRes := ih.hWhnfRes doDelta w0 e aBase pBase aBase E [] id hw0 hE
      (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _)) hAct
    rcases hrRes : whnfResumeLoop fuel doDelta w0 e aBase pBase with ⟨w1, out⟩
    rw [hrRes] at hRes
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hext1, hw1, hfv1, hep1, htl1, htc1, _, haC1, hpC1, haK1, hpK1, hEnv1, hOk1⟩ := hRes
    have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
      u32Max_le_fs (htl1.symm ▸ hw.readLimLe) hw1.readLimLe
    refine ite_elim_fs (P := WhnfKhmPost envAt w E) (fun hSens => ?_) (fun hNs => ?_)
    · have hwmR : ((w1.wm.setArgSp aBase).setProjSp pBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hw1.wmWF (by rw [haC1]; exact hw.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; rw [hpC1]; exact hw.wmWF.2.2.2.2.1)
      have hwF : WorkerInv envAt { w1 with wm := (w1.wm.setArgSp aBase).setProjSp pBase, maxReadLim := u32Max savedLim w1.maxReadLim } :=
        (hw1.withWm hwmR).withMaxReadLim hMaxLe
      exact ⟨⟨hext1, hwF, hfv1, hep1, htl1, htc1, (u32Max_spec_fs savedLim w1.maxReadLim).1,
              rfl, haC1, haK1, rfl, hpC1, hpK1, hEnv1⟩,
             fun h => by rw [hSens] at h; exact Bool.noConfusion h⟩
    · obtain ⟨haSp1, hpSp1, Out, hOutD, hSub, hSelf, hActOut, hRed1⟩ := hOk1 hNs
      extract_lets subReq w2
      have hCacheEntry : WhnfCacheEntry envAt w1.arena w1.fvars e out subReq w1.taskCaps := by
        refine ⟨hNs, E, Out, hE.mono hext1, hOutD, activeExpr_in_session hw1.fvarValid ((hfv1.activeExpr_iff E).mpr hAct),
                hSub, hSelf, fun lim c d hlim hcomp hcs hOrdD => ?_⟩
        have hRed0 := hRed1 lim c hlim (htc1 ▸ hcomp) (hext1.env_eq_get ▸ hcs)
        have hOrdA : FVarsOrdered (· < w1.fvars.activeDepth.toNat) (renCanon w1.fvars E) :=
          activeExpr_renCanon_ordered hw1.fvarValid hw1.fvarChain ((hfv1.activeExpr_iff E).mpr hAct)
        exact khmRedLE_C_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
          (Nat.min_le_right d _) (Nat.min_le_left d _) (fVarsOrdered_min hOrdD hOrdA) hRed0
      have hw2Inv : WorkerInv envAt w2 := by
        dsimp only [w2]
        cases doDelta with
        | true =>
          rw [ite_true_fs]
          exact ⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
                 hw1.whnfCoreInv, EpochMap32.insert_inv hw1.whnfInv hCacheEntry,
                 hw1.rawWhnfInv, hw1.deltaInv, hw1.instInv,
                 hw1.inferInv, hw1.inferIOInv, hw1.defeqInv, hw1.lvlCacheInv,
                 hw1.envSim, hw1.capsSound, hMaxLe⟩
        | false =>
          rw [ite_false_fs]
          exact ⟨hw1.epNe0, hw1.arenaInv, hw1.wmWF, hw1.fvarValid, hw1.fvarChain, hw1.fvarEntries,
                 EpochMap32.insert_inv hw1.whnfCoreInv hCacheEntry, hw1.whnfInv,
                 hw1.rawWhnfInv, hw1.deltaInv, hw1.instInv,
                 hw1.inferInv, hw1.inferIOInv, hw1.defeqInv, hw1.lvlCacheInv,
                 hw1.envSim, hw1.capsSound, hMaxLe⟩
      have hw2Fields : w2.arena = w1.arena ∧ w2.wm = w1.wm ∧ w2.fvars = w1.fvars ∧
          w2.curEpoch = w1.curEpoch ∧ w2.taskLimit = w1.taskLimit ∧ w2.taskCaps = w1.taskCaps ∧
          w2.maxReadLim = u32Max savedLim subReq := by
        dsimp only [w2]
        cases doDelta with
        | true => rw [ite_true_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false => rw [ite_false_fs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha2, hwm2, hfv2, hep2, htl2, htc2, hmr2⟩ := hw2Fields
      refine ⟨⟨ha2 ▸ hext1, hw2Inv, hfv2 ▸ hfv1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
               by rw [hmr2]; exact (u32Max_spec_fs savedLim subReq).1,
               by rw [hwm2]; exact haSp1, by rw [hwm2]; exact haC1,
               fun idx hidx => by rw [hwm2]; exact haK1 idx hidx,
               by rw [hwm2]; exact hpSp1, by rw [hwm2]; exact hpC1,
               fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx,
               by rw [hwm2]; exact hEnv1⟩,
              fun _ => ?_⟩
      rw [ha2, hfv2]
      refine ⟨Out, hOutD, hSub, hSelf, hActOut, fun lim caps hlim hcomp hcs => ?_⟩
      rw [hmr2] at hlim
      exact hRed1 lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim) hcomp hcs

private theorem WhnfResumePost.prepend_step' {envAt : UInt32 → Env .anon}
    {w wMid : ConIxWorker} {rootArgBase projBase : UInt32} {Target Mid : Expr .anon}
    {res : ConIxWorker × ExprId}
    (hw : WorkerInv envAt w) (hwMid : WorkerInv envAt wMid) (hActT : ActiveExpr w.fvars Target)
    (hext : ArenaExt w.arena wMid.arena) (hfv : FVarSameActive w.fvars wMid.fvars)
    (hep : wMid.curEpoch = w.curEpoch) (htl : wMid.taskLimit = w.taskLimit) (htc : wMid.taskCaps = w.taskCaps)
    (hmr : w.maxReadLim.toNat ≤ wMid.maxReadLim.toNat)
    (haC : wMid.wm.argCap = w.wm.argCap) (hpC : wMid.wm.projCap = w.wm.projCap)
    (haK : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wMid.wm.argAt idx = w.wm.argAt idx)
    (hpK : ∀ idx : Nat, idx < projBase.toNat →
      wMid.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
      wMid.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
      wMid.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0)
    (hEnv : WmEnvKept w.wm wMid.wm)
    (hSubMid : FVarsSub Mid Target)
    (hActMid : ActiveExpr wMid.fvars Mid)
    (hStep : ∀ (lim caps : UInt32),
      wMid.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true →
      CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wMid.fvars.activeDepth.toNat (renCanon wMid.fvars Target) (renCanon wMid.fvars Mid))
    (hPost : WhnfResumePost envAt wMid rootArgBase projBase Mid res) :
    WhnfResumePost envAt w rootArgBase projBase Target res := by
  rcases res with ⟨w', out⟩
  obtain ⟨hext', hw', hfv', hep', htl', htc', hmr', haC', hpC', haK', hpK', hEnv', hOk'⟩ := hPost
  refine ⟨hext.trans hext', hw', hfv.trans hfv', hep'.trans hep, htl'.trans htl, htc'.trans htc,
          Nat.le_trans hmr hmr', haC'.trans haC, hpC'.trans hpC,
          fun idx hidx => (haK' idx hidx).trans (haK idx hidx),
          fun idx hidx =>
            ⟨(hpK' idx hidx).1.trans (hpK idx hidx).1,
             (hpK' idx hidx).2.1.trans (hpK idx hidx).2.1,
             (hpK' idx hidx).2.2.trans (hpK idx hidx).2.2⟩,
          hEnv.trans hEnv', fun hns => ?_⟩
  obtain ⟨haSp', hpSp', Out, hOutD, hSub', hSelf', hAct', hRed'⟩ := hOk' hns
  refine ⟨haSp', hpSp', Out, hOutD, fVarsSub_trans hSub' hSubMid, hSelf', hAct', fun lim caps hlim hcomp hcs => ?_⟩
  have h1 := hStep lim caps (Nat.le_trans hmr' hlim) hcomp hcs
  have h2 := hRed' lim caps hlim (htc ▸ hcomp) (hext.env_eq_get ▸ hcs)
  have hrcT : renCanon w'.fvars Target = renCanon wMid.fvars Target :=
    renCanon_sameActive hwMid.fvarValid (hep' ▸ hw'.fvarValid) hfv' ((hfv.activeExpr_iff Target).mpr hActT)
  have hrcM : renCanon w'.fvars Mid = renCanon wMid.fvars Mid :=
    renCanon_sameActive hwMid.fvarValid (hep' ▸ hw'.fvarValid) hfv' hActMid
  rw [hfv'.activeDepth_eq, hrcT]
  rw [hfv'.activeDepth_eq, hrcM] at h2
  exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2

private theorem whnfResumeLoop_needIotaCert {envAt : UInt32 → Env .anon} {fuel : Nat}
    {dOk : Nat → Prop}
    (ih : FastMutualIH envAt fuel)
    {doDelta : Bool} {w : ConIxWorker} {projBase rootArgBase : UInt32}
    {Target : Expr .anon} {st1 : WmState}
    {recTy ctorTy : ExprId} {recArgBase majorIdx : UInt32} (rulePrefix : UInt32)
    {majArgBase ctorParams nfields : UInt32}
    {majPrep rhsApp : ExprId} {needParamsEq needIdxEq : Bool} {oAB oPB : UInt32}
    (hw : WorkerInv envAt w) (hActT : ActiveExpr w.fvars Target)
    (hext1 : ArenaExt w.arena st1.arena) (hst1 : WmFullStateInv envAt st1)
    (hep1 : st1.curEpoch = w.curEpoch) (htl1 : st1.taskLimit = w.taskLimit) (htc1 : st1.taskCaps = w.taskCaps)
    (hmr1 : w.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haC1 : st1.wm.argCap = w.wm.argCap) (hpC1 : st1.wm.projCap = w.wm.projCap)
    (haK1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st1.wm.argAt idx = w.wm.argAt idx)
    (hpK1 : ∀ idx : Nat, idx < projBase.toNat →
      st1.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
      st1.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
      st1.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0)
    (hEnvRun : WmEnvKept w.wm st1.wm)
    (hdOk : ∀ d : Nat, w.fvars.nextFVarId.toNat ≤ d → dOk d)
    (hsr1 :
      oPB = projBase ∧ rootArgBase.toNat ≤ oAB.toNat ∧ oAB.toNat ≤ recArgBase.toNat ∧
      recArgBase + (majorIdx + 1) = majArgBase ∧
      recArgBase.toNat + (majorIdx.toNat + 1) = majArgBase.toNat ∧
      ctorParams.toNat ≤ rulePrefix.toNat ∧ rulePrefix.toNat ≤ majorIdx.toNat ∧
      ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
      st1.wm.argSp.toNat = majArgBase.toNat + (ctorParams.toNat + nfields.toNat) ∧
      projBase.toNat ≤ st1.wm.projSp.toNat ∧
      ∃ (RecTy CtorTy MajPrep RhsApp : Expr .anon)
        (remRecArgs headRecArgs majArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
        ExprDenotes st1.arena recTy RecTy ∧
        ExprDenotes st1.arena ctorTy CtorTy ∧
        ExprDenotes st1.arena majPrep MajPrep ∧
        ExprDenotes st1.arena rhsApp RhsApp ∧
        headRecArgs.length = majorIdx.toNat + 1 ∧
        ArgStackDenotes st1.arena st1.wm oAB recArgBase remRecArgs ∧
        ArgStackDenotes st1.arena st1.wm recArgBase majArgBase headRecArgs ∧
        ArgStackDenotes st1.arena st1.wm majArgBase st1.wm.argSp majArgs ∧
        ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp oAB curCtx ∧
        (∀ S : Nat → Prop, FVarsOrdered S Target →
          FVarsOrdered S RecTy ∧ FVarsOrdered S CtorTy ∧ FVarsOrdered S MajPrep ∧
          (∀ a ∈ headRecArgs, FVarsOrdered S a) ∧ (∀ a ∈ majArgs, FVarsOrdered S a) ∧
          FVarsOrdered S (curCtx (Expr.mkAppN RhsApp remRecArgs))) ∧
        ∀ (lim caps : UInt32) (d : Nat),
          dOk d →
          st1.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true →
          CapsSound w.arena.env envAt lim caps →
          KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
          (needParamsEq = true →
            KhmDefEqList (envAt lim) d
              ((headRecArgs.take ctorParams.toNat).map zeta)
              ((majArgs.take ctorParams.toNat).map zeta)) →
          (needIdxEq = true →
            ∃ Residual,
              piResidual (zeta CtorTy) (majArgs.map zeta) = some Residual ∧
              KhmDefEqList (envAt lim) d
                (Residual.getAppArgs.drop ctorParams.toNat)
                (((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map zeta)) →
          KhmCerts (envAt lim) d true (zeta RecTy)
            ((headRecArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
          KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN RhsApp remRecArgs))) :
    let w1 := w.ofWmState st1
    WhnfResumePost envAt w rootArgBase projBase Target
      (let recArgCount := majorIdx + 1
       let majArgCount := ctorParams + nfields
       let (w2, residual) :=
         checkTelescopeCertsKhm fuel w1 ctorTy majArgBase majArgCount 0 nullHandle
       if isSentinel32 residual = true then
         (restoreWmStacks w2 oAB oPB, fallbackSentinel32)
       else
         let (w3, okP) :=
           if (!needParamsEq) = true then (w2, acceptVerdict32)
           else checkArgSlicesDefEq fuel w2 (majArgBase - 1) (majArgBase + majArgCount - 1) ctorParams.toNat 0
         if (okP != acceptVerdict32) = true then
           (restoreWmStacks w3 oAB oPB, fallbackSentinel32)
         else
           let (w3i, okIdx) :=
             if (!needIdxEq) = true then (w3, acceptVerdict32)
             else
               let resBase := w3.wm.argSp
               let (wmR, resHead, okU) := unwindAppToStackLoop w3.arena 1024 w3.wm residual
               let resArity := wmR.argSp - resBase
               let idxCount := majorIdx - rulePrefix
               if (!okU || !isConstTag (w3.arena.exprTag resHead) || !u32Le ctorParams resArity || resArity - ctorParams != idxCount) = true then
                 (setWorkerArgSp w3 wmR resBase, fallbackVerdict32)
               else
                 let (wI, okI) :=
                   checkArgSlicesDefEq fuel { w3 with wm := wmR }
                     (wmR.argSp - 1 - ctorParams)
                     (majArgBase - 1 - rulePrefix)
                     idxCount.toNat 0
                 (setWorkerArgSp wI wI.wm resBase, okI)
           if (okIdx != acceptVerdict32) = true then
             (restoreWmStacks w3i oAB oPB, fallbackSentinel32)
           else
             let (w4, recRes) :=
               checkTelescopeCertsKhm fuel w3i recTy recArgBase recArgCount 0 majPrep
             if isSentinel32 recRes = true then
               (restoreWmStacks w4 oAB oPB, fallbackSentinel32)
             else
               whnfResumeLoop fuel doDelta (setWorkerArgSp w4 w4.wm recArgBase) rhsApp oAB oPB) := by
  intro w1
  have hw1 : WorkerInv envAt w1 := hw.ofWmState_inv hext1 hst1 hep1 htl1 htc1
  have hActT_occ : FVarsOrdered (OccFVarExpr Target) Target :=
    fVarsOrdered_iff_in_and_self.mpr ⟨fun _ h => h, (fVarsOrdered_iff_in_and_self.mp hActT).2⟩
  obtain ⟨hoPBEq, hoLo, hoLeRec, hrecAdd, hrecAddNat, hcpLeRP, hrpLeMI, hcpnf32, hspI, hpbLe,
          RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
          hRecD, hCtorD, hMajD, hAppD, hHeadLen, hRemD, hHeadD, hMajArgsD, hProj1, hfvI, hIotaRed⟩ := hsr1
  subst oPB
  have hFailIota : ∀ (wX : ConIxWorker), WorkerPostBase envAt w1 wX →
      WhnfResumePost envAt w rootArgBase projBase Target
        (restoreWmStacks wX oAB projBase, fallbackSentinel32) := by
    intro wX hpbX
    rw [restoreWmStacks_eq]
    have hwmR : ((wX.wm.setArgSp oAB).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hpbX.inv'.wmWF (by rw [hpbX.argCapEq]; exact Nat.le_trans (by omega : oAB.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; rw [hpbX.projCapEq]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
    exact ⟨hext1.trans hpbX.arenaExt, hpbX.inv'.withWm hwmR, hpbX.fvarSame,
           hpbX.epEq, hpbX.tlEq, hpbX.tcEq, Nat.le_trans hmr1 hpbX.mrLe,
           hpbX.argCapEq.trans haC1, hpbX.projCapEq.trans hpC1,
           fun idx hidx => (hpbX.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx),
           fun idx hidx => by
             have ⟨q1, q2, q3⟩ := hpbX.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
             exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩,
           hEnvRun.trans hpbX.envKept,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  have ⟨hActRec, hActCtor, hActMaj, hActHead, hActMajArgs, hActMid⟩ :=
    hfvI (ActiveSet w.fvars) hActT
  have ⟨_, _, _, _, _, hOccMid⟩ :=
    hfvI (OccFVarExpr Target) hActT_occ
  have hSubMid : FVarsSub (curCtx (Expr.mkAppN RhsApp remRecArgs)) Target :=
    (fVarsSub_of_fVarsOrdered_in hOccMid).1
  extract_lets recArgCount majArgCount
  have hracNat : recArgCount.toNat = majorIdx.toNat + 1 :=
    u32_add_toNat_fs (by have := st1.wm.argSp.toNat_lt; show majorIdx.toNat + 1 < 2 ^ 32; omega)
  have hmacNat : majArgCount.toNat = ctorParams.toNat + nfields.toNat := u32_add_toNat_fs hcpnf32
  have hMajLen : majArgs.length = majArgCount.toNat := by have := hMajArgsD.2.2.1; omega
  have hSlotsC : CertSlotsDenote w1.arena w1.wm w1.fvars majArgBase majArgCount (0 : UInt32) nullHandle majArgs := by
    refine ⟨hMajLen, Nat.zero_le _, fun j hj _ => ?_⟩
    refine ⟨hActMajArgs _ (List.getElem_mem (hMajLen.symm ▸ hj)),
            fun h => by simp [nullHandle] at h, fun _ => ?_⟩
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt32 := st1.wm.argSp.toNat_lt
    have hadd : majArgBase + majArgCount = st1.wm.argSp :=
      u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hmacNat, hspI])
    have hidxLt : (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w1.wm.argSp.toNat := by
      rw [hadd]
      have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
      change _ < st1.wm.argSp.toNat
      rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
      omega
    exact ⟨hidxLt, by rw [hadd]; exact hMajArgsD.2.2.2 j (hMajLen.symm ▸ hj)⟩
  have hCertC := ih.hCerts w1 ctorTy majArgBase majArgCount (0 : UInt32) nullHandle true CtorTy majArgs
    hw1 hCtorD hActCtor hSlotsC
  rcases hrCC : checkTelescopeCertsKhm fuel w1 ctorTy majArgBase majArgCount (0 : UInt32) nullHandle true with ⟨w2, residual⟩
  rw [hrCC] at hCertC
  dsimp only
  obtain ⟨hpb2, hCertCOk⟩ := hCertC
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w2 hpb2) (fun hnsRes => ?_)
  obtain ⟨Res, hResD, hActRes, hPiRes, hCertCOk'⟩ := hCertCOk hnsRes
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hPiRes
  have hPairP : ∃ w3 okP,
      (if (!needParamsEq) = true then (w2, acceptVerdict32)
       else checkArgSlicesDefEq fuel w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0) = (w3, okP) ∧
      WorkerPostBase envAt w2 w3 ∧
      (okP = acceptVerdict32 → needParamsEq = true →
        ∀ (lim caps : UInt32), w3.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w2.taskCaps caps = true → CapsSound w2.arena.env envAt lim caps →
          KhmDefEqList (envAt lim) w3.fvars.activeDepth.toNat
            ((headRecArgs.take ctorParams.toNat).map (renCanon w3.fvars))
            ((majArgs.take ctorParams.toNat).map (renCanon w3.fvars))) := by
    cases needParamsEq with
    | false =>
      exact ⟨w2, acceptVerdict32, rfl, WorkerPostBase.refl hpb2.inv', fun _ h => Bool.noConfusion h⟩
    | true =>
      rw [Bool.not_true, ite_false_fs]
      have hSlotsPar : PairSlotsDenote w2.arena w2.wm w2.fvars
          (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0
          (headRecArgs.take ctorParams.toNat) (majArgs.take ctorParams.toNat) := by
        have hLen1 : (headRecArgs.take ctorParams.toNat).length = ctorParams.toNat := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have hLen2 : (majArgs.take ctorParams.toNat).length = ctorParams.toNat := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        refine ⟨hLen1, hLen2, Nat.zero_le _, fun j hj _ => ?_⟩
        have h1n : (1 : UInt32).toNat = 1 := rfl
        have hlt32 := st1.wm.argSp.toNat_lt
        have hadd : majArgBase + majArgCount = st1.wm.argSp :=
          u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hmacNat, hspI])
        have hlt1 : (majArgBase - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
          rw [hpb2.argSpEq]; change _ < st1.wm.argSp.toNat
          have hs1 : (majArgBase - (1 : UInt32)).toNat = majArgBase.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
          omega
        have hlt2 : (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w2.wm.argSp.toNat := by
          rw [hadd, hpb2.argSpEq]; change _ < st1.wm.argSp.toNat
          have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
          rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
          omega
        have hd1 := (hHeadD.2.2.2 j (by omega)).mono hpb2.arenaExt
        have hd2 := (hMajArgsD.2.2.2 j (by omega)).mono hpb2.arenaExt
        have hk1 := hpb2.argKept (majArgBase - (1 : UInt32) - UInt32.ofNat j) (by rw [← hpb2.argSpEq]; exact hlt1)
        have hk2 := hpb2.argKept (majArgBase + majArgCount - (1 : UInt32) - UInt32.ofNat j) (by rw [← hpb2.argSpEq]; exact hlt2)
        simp only [List.getElem_take]
        exact ⟨hlt1, hlt2, by rw [hk1]; exact hd1,
               (hpb2.activeExpr_iff _).mpr (hActHead _ (List.getElem_mem (by omega))),
               by rw [hk2, hadd]; exact hd2,
               (hpb2.activeExpr_iff _).mpr (hActMajArgs _ (List.getElem_mem (by omega)))⟩
      have hSl := ih.hSlices w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32))
        ctorParams.toNat 0 (headRecArgs.take ctorParams.toNat) (majArgs.take ctorParams.toNat) hpb2.inv' hSlotsPar
      rcases hrP : checkArgSlicesDefEq fuel w2 (majArgBase - (1 : UInt32)) (majArgBase + majArgCount - (1 : UInt32)) ctorParams.toNat 0 with ⟨w3, okP⟩
      rw [hrP] at hSl
      obtain ⟨hpb3, hSlOk⟩ := hSl
      exact ⟨w3, okP, rfl, hpb3, fun hacc _ lim caps hlim hcomp hcs => by
        simpa only [List.drop_zero] using hSlOk hacc lim caps hlim hcomp hcs⟩
  obtain ⟨w3, okP, hrP, hpb3, hParOk⟩ := hPairP
  rw [hrP]; dsimp only
  have hpb23 := hpb2.trans hpb3
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w3 hpb23) (fun hokP => ?_)
  have hokPT : okP = acceptVerdict32 := by
    cases hb : (okP == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okP != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokP; exact Bool.noConfusion hokP
  have hPairIdx : ∃ w3i okIdx,
      (if (!needIdxEq) = true then (w3, acceptVerdict32)
       else
         let resBase := w3.wm.argSp
         let (wmR, resHead, okU) := unwindAppToStackLoop w3.arena 1024 w3.wm residual
         let resArity := wmR.argSp - resBase
         let idxCount := majorIdx - rulePrefix
         if (!okU || !isConstTag (w3.arena.exprTag resHead) || !u32Le ctorParams resArity || resArity - ctorParams != idxCount) = true then
           (setWorkerArgSp w3 wmR resBase, fallbackVerdict32)
         else
           let (wI, okI) :=
             checkArgSlicesDefEq fuel { w3 with wm := wmR }
               (wmR.argSp - 1 - ctorParams)
               (majArgBase - 1 - rulePrefix)
               idxCount.toNat 0
           (setWorkerArgSp wI wI.wm resBase, okI)) = (w3i, okIdx) ∧
      WorkerPostBase envAt w3 w3i ∧
      (okIdx = acceptVerdict32 → needIdxEq = true →
        (zeta Res).getAppArgs = Res.getAppArgs.map zeta ∧
        (∀ a ∈ Res.getAppArgs, ActiveExpr w3i.fvars a) ∧
        ∀ (lim caps : UInt32), w3i.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w3.taskCaps caps = true → CapsSound w3.arena.env envAt lim caps →
          KhmDefEqList (envAt lim) w3i.fvars.activeDepth.toNat
            ((Res.getAppArgs.drop ctorParams.toNat).map (renCanon w3i.fvars))
            (((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map (renCanon w3i.fvars))) := by
    cases needIdxEq with
    | false =>
      exact ⟨w3, acceptVerdict32, rfl, WorkerPostBase.refl hpb3.inv', fun _ h => Bool.noConfusion h⟩
    | true =>
      rw [Bool.not_true, ite_false_fs]
      have hResD3 : ExprDenotes w3.arena residual Res := hResD.mono hpb3.arenaExt
      have hActRes3 : ActiveExpr w3.fvars Res := (hpb3.activeExpr_iff Res).mpr hActRes
      have huR := unwindAppToStackLoop_spec w3.arena 1024 w3.wm residual hpb3.inv'.wmWF hResD3
      rcases hruR : unwindAppToStackLoop w3.arena 1024 w3.wm residual with ⟨wmR, resHead, okU⟩
      rw [hruR] at huR; dsimp only at huR ⊢
      obtain ⟨hwmR, haCR, heSR, heSpR, heCR, hpStR, hpFdR, hpMkR, hpSpR, hpCR, _, _, _, haLeR, haKR, hokUR⟩ := huR
      have hwmResetR : (wmR.setArgSp w3.wm.argSp).WellFormed :=
        WmArea.setArgSp_wf hwmR (by rw [haCR]; exact hpb3.inv'.wmWF.1)
      have hFailIdx : WorkerPostBase envAt w3 { w3 with wm := wmR.setArgSp w3.wm.argSp } :=
        ⟨ArenaExt.refl _, hpb3.inv'.withWm hwmResetR, FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
         rfl, haCR, haKR, hpSpR, hpCR,
         fun idx _ => by dsimp only [WmArea.setArgSp]; rw [hpStR, hpFdR, hpMkR]; exact ⟨rfl, rfl, rfl⟩,
         ⟨heSpR, heCR, fun idx _ => by unfold WmArea.envAt; dsimp only [WmArea.setArgSp]; rw [heSR]⟩⟩
      cases hbad : (!okU || !isConstTag (w3.arena.exprTag resHead) || !u32Le ctorParams (wmR.argSp - w3.wm.argSp) ||
          ((wmR.argSp - w3.wm.argSp) - ctorParams != majorIdx - rulePrefix)) with
      | true =>
        rw [ite_true_fs, setWorkerArgSp_eq]
        exact ⟨_, fallbackVerdict32, rfl, hFailIdx, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
      | false =>
        rw [ite_false_fs]
        have ⟨hb123, hb4⟩ := Bool.or_eq_false_iff.mp hbad
        have ⟨hb12, hb3⟩ := Bool.or_eq_false_iff.mp hb123
        have ⟨hb1, hb2⟩ := Bool.or_eq_false_iff.mp hb12
        have hokUT : okU = true := by cases okU <;> simp at hb1 ⊢
        have hctR : isConstTag (w3.arena.exprTag resHead) = true := by
          cases hb : isConstTag (w3.arena.exprTag resHead) with | true => rfl | false => rw [hb] at hb2; cases hb2
        have hcpLeRes : ctorParams.toNat ≤ (wmR.argSp - w3.wm.argSp).toNat := by
          cases hb : u32Le ctorParams (wmR.argSp - w3.wm.argSp) with
          | true => exact (u32Le_eq_true _ _).mp hb
          | false => rw [hb] at hb3; cases hb3
        have hidxCntEq : (wmR.argSp - w3.wm.argSp) - ctorParams = majorIdx - rulePrefix := by
          cases hb : ((wmR.argSp - w3.wm.argSp) - ctorParams == majorIdx - rulePrefix) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : ((wmR.argSp - w3.wm.argSp) - ctorParams != majorIdx - rulePrefix) = true := by
              show (!beqU32 _ _) = true; exact congrArg (!·) hb
            rw [this] at hb4; cases hb4
        obtain ⟨hResHeadD, hResArgsD⟩ := hokUR hokUT
        obtain ⟨usRes, hResFnEq, _, _⟩ := hResHeadD.const_inv hctR
        have hResEq : Res = Expr.mkAppN (.const (w3.arena.env.keyOfCid (w3.arena.exprArg0 resHead)) usRes) Res.getAppArgs := by
          rw [← hResFnEq]; exact (mkAppN_getAppFn_getAppArgs Res).symm
        have hResZetaArgs : (zeta Res).getAppArgs = Res.getAppArgs.map zeta := by
          have hga : ∀ (f : Expr .anon) (as : List (Expr .anon)),
              (Expr.mkAppN f as).getAppArgs = f.getAppArgs ++ as := by
            intro f as; induction as generalizing f with
            | nil => simp [Expr.mkAppN]
            | cons a as ih => simp [Expr.mkAppN, ih (.app f a), Expr.getAppArgs, List.append_assoc]
          conv => lhs; rw [hResEq]
          rw [zeta_mkAppN, hga]; rfl
        have hActResArgs : ∀ a ∈ Res.getAppArgs, ActiveExpr w3.fvars a := by
          have h0 : FVarsOrdered (ActiveSet w3.fvars) Res := hActRes3
          rw [hResEq, fVarsOrdered_mkAppN_iff_fs] at h0; exact h0.2
        have hResArNat : (wmR.argSp - w3.wm.argSp).toNat = Res.getAppArgs.length := by
          rw [u32_sub_toNat_fs haLeR]; exact hResArgsD.2.2.1.symm
        have hIdxNat : (majorIdx - rulePrefix).toNat = majorIdx.toNat - rulePrefix.toNat :=
          u32_sub_toNat_fs hrpLeMI
        have hLenDropRes : (Res.getAppArgs.drop ctorParams.toNat).length = (majorIdx - rulePrefix).toNat := by
          have h1 := congrArg UInt32.toNat hidxCntEq
          rw [u32_sub_toNat_fs hcpLeRes, hResArNat] at h1
          rw [List.length_drop, h1]
        have hLenDropHead : ((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).length = (majorIdx - rulePrefix).toNat := by
          rw [List.length_drop, List.length_take, Nat.min_eq_left (by omega), hIdxNat]
        have hSlotsIdx : PairSlotsDenote w3.arena wmR w3.fvars
            (wmR.argSp - (1 : UInt32) - ctorParams)
            (majArgBase - (1 : UInt32) - rulePrefix)
            (majorIdx - rulePrefix).toNat 0
            (Res.getAppArgs.drop ctorParams.toNat)
            ((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat) := by
          refine ⟨hLenDropRes, hLenDropHead, Nat.zero_le _, fun j hj _ => ?_⟩
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hlt32R := wmR.argSp.toNat_lt
          have hlt32M := st1.wm.argSp.toNat_lt
          have hResLenSub : Res.getAppArgs.length - ctorParams.toNat = (majorIdx - rulePrefix).toNat := by
            rwa [List.length_drop] at hLenDropRes
          have hgeR : ctorParams.toNat + j < Res.getAppArgs.length := by omega
          have hgeR2 : Res.getAppArgs.length ≤ wmR.argSp.toNat := by
            have := hResArgsD.1; have := hResArgsD.2.2.1; omega
          have hs1R : (wmR.argSp - (1 : UInt32)).toNat = wmR.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
          have hs2R : (wmR.argSp - (1 : UInt32) - ctorParams).toNat = wmR.argSp.toNat - 1 - ctorParams.toNat := by
            rw [u32_sub_toNat_fs (by omega), hs1R]
          have hidxEqR : wmR.argSp - (1 : UInt32) - ctorParams - UInt32.ofNat j =
              wmR.argSp - (1 : UInt32) - UInt32.ofNat (ctorParams.toNat + j) := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_sub_toNat_fs (by rw [hs2R, u32_ofNat_toNat_fs (by omega)]; omega),
                hs2R, u32_ofNat_toNat_fs (by omega),
                u32_sub_toNat_fs (by rw [hs1R, u32_ofNat_toNat_fs (by omega)]; omega),
                hs1R, u32_ofNat_toNat_fs (by omega)]
            omega
          have hlt1 : (wmR.argSp - (1 : UInt32) - ctorParams - UInt32.ofNat j).toNat < wmR.argSp.toNat := by
            rw [u32_sub_toNat_fs (by rw [hs2R, u32_ofNat_toNat_fs (by omega)]; omega), hs2R, u32_ofNat_toNat_fs (by omega)]
            omega
          have hs1M : (majArgBase - (1 : UInt32)).toNat = majArgBase.toNat - 1 := u32_sub_toNat_fs (by omega)
          have hs2M : (majArgBase - (1 : UInt32) - rulePrefix).toNat = majArgBase.toNat - 1 - rulePrefix.toNat := by
            rw [u32_sub_toNat_fs (by omega), hs1M]
          have hidxEqM : majArgBase - (1 : UInt32) - rulePrefix - UInt32.ofNat j =
              majArgBase - (1 : UInt32) - UInt32.ofNat (rulePrefix.toNat + j) := by
            apply u32_eq_of_toNat_eq_fs
            rw [u32_sub_toNat_fs (by rw [hs2M, u32_ofNat_toNat_fs (by omega)]; omega),
                hs2M, u32_ofNat_toNat_fs (by omega),
                u32_sub_toNat_fs (by rw [hs1M, u32_ofNat_toNat_fs (by omega)]; omega),
                hs1M, u32_ofNat_toNat_fs (by omega)]
            omega
          have hltM3 : (majArgBase - (1 : UInt32) - rulePrefix - UInt32.ofNat j).toNat < w3.wm.argSp.toNat := by
            rw [hpb23.argSpEq]; change _ < st1.wm.argSp.toNat
            rw [u32_sub_toNat_fs (by rw [hs2M, u32_ofNat_toNat_fs (by omega)]; omega), hs2M, u32_ofNat_toNat_fs (by omega)]
            omega
          have hlt2 : (majArgBase - (1 : UInt32) - rulePrefix - UInt32.ofNat j).toNat < wmR.argSp.toNat :=
            Nat.lt_of_lt_of_le hltM3 haLeR
          have hdR := hResArgsD.2.2.2 (ctorParams.toNat + j) hgeR
          have hdM := (hHeadD.2.2.2 (rulePrefix.toNat + j) (by omega)).mono hpb23.arenaExt
          have hkM1 := haKR _ hltM3
          have hkM2 := hpb23.argKept _ (by rw [← hpb23.argSpEq]; exact hltM3)
          simp only [List.getElem_drop, List.getElem_take]
          exact ⟨hlt1, hlt2, by rw [hidxEqR]; exact hdR,
                 hActResArgs _ (List.getElem_mem hgeR),
                 by rw [hkM1, hkM2, hidxEqM]; exact hdM,
                 (hpb23.activeExpr_iff _).mpr (hActHead _ (List.getElem_mem (by omega)))⟩
        have hSlI := ih.hSlices { w3 with wm := wmR }
          (wmR.argSp - (1 : UInt32) - ctorParams) (majArgBase - (1 : UInt32) - rulePrefix)
          (majorIdx - rulePrefix).toNat 0
          (Res.getAppArgs.drop ctorParams.toNat)
          ((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat)
          (hpb3.inv'.withWm hwmR) hSlotsIdx
        rcases hrI : checkArgSlicesDefEq fuel { w3 with wm := wmR }
            (wmR.argSp - (1 : UInt32) - ctorParams) (majArgBase - (1 : UInt32) - rulePrefix)
            (majorIdx - rulePrefix).toNat 0 with ⟨wI, okI⟩
        rw [hrI] at hSlI; dsimp only at hSlI ⊢
        obtain ⟨hpbI, hSlIOk⟩ := hSlI
        have hwmIR : (wI.wm.setArgSp w3.wm.argSp).WellFormed :=
          WmArea.setArgSp_wf hpbI.inv'.wmWF (by rw [hpbI.argCapEq, haCR]; exact hpb3.inv'.wmWF.1)
        have hpb3I : WorkerPostBase envAt w3 { wI with wm := wI.wm.setArgSp w3.wm.argSp } :=
          ⟨hpbI.arenaExt, hpbI.inv'.withWm hwmIR, hpbI.fvarSame, hpbI.epEq, hpbI.tlEq, hpbI.tcEq, hpbI.mrLe,
           rfl, hpbI.argCapEq.trans haCR,
           fun idx hidx => by
             change wI.wm.argAt idx = w3.wm.argAt idx
             rw [hpbI.argKept idx (Nat.lt_of_lt_of_le hidx haLeR)]
             exact haKR idx hidx,
           hpbI.projSpEq.trans hpSpR, hpbI.projCapEq.trans hpCR,
           fun idx hidx => by
             have ⟨p1, p2, p3⟩ := hpbI.projKept idx (hpSpR ▸ hidx)
             dsimp only [WmArea.setArgSp]; rw [p1, p2, p3, hpStR, hpFdR, hpMkR]; exact ⟨rfl, rfl, rfl⟩,
           ⟨hpbI.envKept.1.trans heSpR, hpbI.envKept.2.1.trans heCR,
            fun idx hidx => (hpbI.envKept.2.2 idx (heSpR ▸ hidx)).trans (by unfold WmArea.envAt; rw [heSR])⟩⟩
        rw [setWorkerArgSp_eq]
        refine ⟨{ wI with wm := wI.wm.setArgSp w3.wm.argSp }, okI, rfl, hpb3I,
                fun hacc _ => ⟨hResZetaArgs, fun a ha => (hpbI.activeExpr_iff a).mpr (hActResArgs a ha),
                  fun lim caps hlim hcomp hcs => by
                    simpa only [List.drop_zero] using hSlIOk hacc lim caps hlim hcomp hcs⟩⟩
  obtain ⟨w3i, okIdx, hrIdx, hpb3i, hIdxOk⟩ := hPairIdx
  rw [hrIdx]; dsimp only
  have hpb23i := hpb23.trans hpb3i
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w3i hpb23i) (fun hokIdx => ?_)
  have hokIdxT : okIdx = acceptVerdict32 := by
    cases hb : (okIdx == acceptVerdict32) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (okIdx != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hokIdx; exact Bool.noConfusion hokIdx
  let recCertArgs := headRecArgs.take majorIdx.toNat ++ [MajPrep]
  have hSlotsR : CertSlotsDenote w3i.arena w3i.wm w3i.fvars recArgBase recArgCount (0 : UInt32) majPrep recCertArgs := by
    have hLenR : recCertArgs.length = recArgCount.toNat := by
      dsimp only [recCertArgs]; rw [List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left (by omega), hracNat]
    refine ⟨hLenR, Nat.zero_le _, fun j hj _ => ?_⟩
    have hjLt : j < majorIdx.toNat + 1 := by omega
    have h1n : (1 : UInt32).toNat = 1 := rfl
    have hlt32 := st1.wm.argSp.toNat_lt
    have hLastCond : (UInt32.ofNat j + (1 : UInt32) == recArgCount) = true ↔ j = majorIdx.toNat := by
      show beqU32 (UInt32.ofNat j + (1 : UInt32)) recArgCount = true ↔ j = majorIdx.toNat
      rw [beqU32_eq_true]
      constructor
      · intro heq
        have h1 := congrArg UInt32.toNat heq
        rw [u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
            u32_ofNat_toNat_fs (by omega), hracNat] at h1
        omega
      · intro heq; subst heq
        apply u32_eq_of_toNat_eq_fs
        rw [u32_add_toNat_fs (by rw [u32_ofNat_toNat_fs (by omega)]; omega),
            u32_ofNat_toNat_fs (by omega), hracNat]; rfl
    have hActSlot : ActiveExpr w3i.fvars (recCertArgs[j]'(hLenR.symm ▸ hj)) := by
      dsimp only [recCertArgs]
      by_cases hjm : j < majorIdx.toNat
      · rw [List.getElem_append_left (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm), List.getElem_take]
        exact (hpb23i.activeExpr_iff _).mpr (hActHead _ (List.getElem_mem (by omega)))
      · have hjEq : j = majorIdx.toNat := by omega
        subst hjEq
        rw [List.getElem_append_right (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact Nat.le_refl _)]
        simp only [List.length_take, Nat.min_eq_left (by omega : majorIdx.toNat ≤ headRecArgs.length),
                   Nat.sub_self, List.getElem_cons_zero]
        exact (hpb23i.activeExpr_iff _).mpr hActMaj
    refine ⟨hActSlot, fun ht => ?_, fun hf => ?_⟩
    · have ⟨_, hlast⟩ := (Bool.and_eq_true _ _).mp ht
      have hjEq : j = majorIdx.toNat := hLastCond.mp hlast
      subst hjEq
      dsimp only [recCertArgs]
      rw [List.getElem_append_right (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact Nat.le_refl _)]
      simp only [List.length_take, Nat.min_eq_left (by omega : majorIdx.toNat ≤ headRecArgs.length),
                 Nat.sub_self, List.getElem_cons_zero]
      exact hMajD.mono hpb23i.arenaExt
    · have hneNull : (majPrep != nullHandle) = true := (bneU32_eq_true _ _).mpr hMajD.ne_null
      have hnotLast : j ≠ majorIdx.toNat := fun heq => by
        have hEq : (majPrep != nullHandle && UInt32.ofNat j + (1 : UInt32) == recArgCount) = true :=
          (Bool.and_eq_true _ _).mpr ⟨hneNull, hLastCond.mpr heq⟩
        exact Bool.noConfusion (hEq.symm.trans hf)
      have hjm : j < majorIdx.toNat := by omega
      have hidxLt : (recArgBase + recArgCount - (1 : UInt32) - UInt32.ofNat j).toNat < w3i.wm.argSp.toNat := by
        rw [show recArgBase + recArgCount = majArgBase from hrecAdd, hpb23i.argSpEq]
        change _ < st1.wm.argSp.toNat
        have hs1 : (majArgBase - (1 : UInt32)).toNat = majArgBase.toNat - 1 := u32_sub_toNat_fs (by omega)
        rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
        omega
      refine ⟨hidxLt, ?_⟩
      dsimp only [recCertArgs]
      rw [List.getElem_append_left (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hjm), List.getElem_take,
          hpb23i.argKept _ (by rw [← hpb23i.argSpEq]; exact hidxLt), show recArgBase + recArgCount = majArgBase from hrecAdd]
      exact (hHeadD.2.2.2 j (by omega)).mono hpb23i.arenaExt
  have hCertR := ih.hCerts w3i recTy recArgBase recArgCount (0 : UInt32) majPrep true RecTy recCertArgs
    hpb3i.inv' (hRecD.mono hpb23i.arenaExt) ((hpb23i.activeExpr_iff RecTy).mpr hActRec) hSlotsR
  rcases hrCR : checkTelescopeCertsKhm fuel w3i recTy recArgBase recArgCount (0 : UInt32) majPrep true with ⟨w4, recRes⟩
  rw [hrCR] at hCertR
  dsimp only
  obtain ⟨hpb4, hCertROk⟩ := hCertR
  have hpb24 := hpb23i.trans hpb4
  refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
    (fun _ => hFailIota w4 hpb24) (fun hnsRec => ?_)
  obtain ⟨_, _, _, _, hCertROk'⟩ := hCertROk hnsRec
  let wmDone := w4.wm.setArgSp recArgBase
  have hwmDoneWF : wmDone.WellFormed :=
    WmArea.setArgSp_wf hpb4.inv'.wmWF (by rw [hpb24.argCapEq]; exact Nat.le_trans (by omega : recArgBase.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1)
  let wMid := { w4 with wm := wmDone }
  have hwMid : WorkerInv envAt wMid := hpb4.inv'.withWm hwmDoneWF
  have hRemMid : ArgStackDenotes w4.arena wmDone oAB wmDone.argSp remRecArgs :=
    (hRemD.mono hpb24.arenaExt).agree (Nat.le_refl _)
      (fun idx hidx => hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
  have hProjMid : ProjStackDenotes w4.arena wmDone projBase rootArgBase wmDone.projSp oAB curCtx := by
    change ProjStackDenotes w4.arena wmDone projBase rootArgBase w4.wm.projSp oAB curCtx
    rw [hpb24.projSpEq]
    exact (hProj1.mono hpb24.arenaExt).agree
      (by change st1.wm.projSp.toNat ≤ w4.wm.projSp.toNat; rw [hpb24.projSpEq]; exact Nat.le_refl _) hoLeRec
      (fun idx hidx => hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
      (fun idx hidx => hpb24.projKept idx hidx)
  have hRec := ih.hWhnfRes doDelta wMid rhsApp oAB projBase rootArgBase RhsApp remRecArgs curCtx
    hwMid (hAppD.mono hpb24.arenaExt) hRemMid hProjMid ((hpb24.activeExpr_iff _).mpr hActMid)
  rw [setWorkerArgSp_eq]
  refine WhnfResumePost.prepend_step' hw hwMid hActT (hext1.trans hpb24.arenaExt) hpb24.fvarSame
    hpb24.epEq hpb24.tlEq hpb24.tcEq (Nat.le_trans hmr1 hpb24.mrLe)
    (hpb24.argCapEq.trans haC1) (hpb24.projCapEq.trans hpC1)
    (fun idx hidx => (hpb24.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
    (fun idx hidx => by
      have ⟨q1, q2, q3⟩ := hpb24.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
      exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
    (hEnvRun.trans hpb24.envKept) hSubMid ((hpb24.activeExpr_iff _).mpr hActMid)
    (fun lim caps hlim hcomp hcs => ?_) hRec
  have hlim3i : w3i.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
  have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3i.mrLe hlim3i
  have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
  have hlim1 : st1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
  have hCC := hCertCOk' lim caps hlim2 hcomp (hext1.env_eq_get ▸ hcs)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hCC
  have hpb34 := (hpb3.trans hpb3i).trans hpb4
  have hCC4 : KhmCerts (envAt lim) w4.fvars.activeDepth.toNat true (renCanon w4.fvars CtorTy) (majArgs.map (renCanon w4.fvars)) := by
    rw [hpb34.activeDepth_eq, hpb34.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff CtorTy).mpr hActCtor)]
    have hmap : majArgs.map (renCanon w4.fvars) = majArgs.map (renCanon w2.fvars) :=
      List.map_congr_left (fun a ha => hpb34.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff a).mpr (hActMajArgs a ha)))
    rw [hmap]; exact hCC
  have hCCRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff CtorTy).mpr hActCtor)
    (fun a ha => (hpb24.activeExpr_iff a).mpr (hActMajArgs a ha)) hCC4
  have hCR := hCertROk' lim caps hlim (hpb23i.tcEq ▸ hcomp) ((hext1.trans hpb23i.arenaExt).env_eq_get ▸ hcs)
  rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hCR
  have hActRecCert : ∀ a ∈ recCertArgs, ActiveExpr w4.fvars a := by
    intro a ha; dsimp only [recCertArgs] at ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hpb24.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take h1))
    · rw [List.mem_singleton] at h2; subst a; exact (hpb24.activeExpr_iff MajPrep).mpr hActMaj
  have hCRRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff RecTy).mpr hActRec) hActRecCert hCR
  have hParRaw : needParamsEq = true →
      KhmDefEqList (envAt lim) w4.fvars.nextFVarId.toNat
        ((headRecArgs.take ctorParams.toNat).map zeta) ((majArgs.take ctorParams.toNat).map zeta) := by
    intro hnpT
    have hP3 := hParOk hokPT hnpT lim caps hlim3 (hpb2.tcEq ▸ hcomp) ((hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs)
    have hpb3i4 := hpb3i.trans hpb4
    have hP4 : KhmDefEqList (envAt lim) w4.fvars.activeDepth.toNat
        ((headRecArgs.take ctorParams.toNat).map (renCanon w4.fvars))
        ((majArgs.take ctorParams.toNat).map (renCanon w4.fvars)) := by
      rw [hpb3i4.activeDepth_eq]
      have hm1 : (headRecArgs.take ctorParams.toNat).map (renCanon w4.fvars) =
          (headRecArgs.take ctorParams.toNat).map (renCanon w3.fvars) :=
        List.map_congr_left (fun a ha => hpb3i4.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take ha))))
      have hm2 : (majArgs.take ctorParams.toNat).map (renCanon w4.fvars) =
          (majArgs.take ctorParams.toNat).map (renCanon w3.fvars) :=
        List.map_congr_left (fun a ha => hpb3i4.renCanon_eq hpb3.inv' ((hpb23.activeExpr_iff a).mpr (hActMajArgs a (List.mem_of_mem_take ha))))
      rw [hm1, hm2]; exact hP3
    exact khmDefEqList_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
      (fun a ha => (hpb24.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take ha)))
      (fun a ha => (hpb24.activeExpr_iff a).mpr (hActMajArgs a (List.mem_of_mem_take ha))) hP4
  have hIdxRaw : needIdxEq = true →
      ∃ Residual,
        piResidual (zeta CtorTy) (majArgs.map zeta) = some Residual ∧
        KhmDefEqList (envAt lim) w4.fvars.nextFVarId.toNat
          (Residual.getAppArgs.drop ctorParams.toNat)
          (((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map zeta) := by
    intro hniT
    obtain ⟨hResZArgs, hActResArgs, hIdxDE3i⟩ := hIdxOk hokIdxT hniT
    have hI3i := hIdxDE3i lim caps hlim3i (hpb23.tcEq ▸ hcomp) ((hext1.trans hpb23.arenaExt).env_eq_get ▸ hcs)
    have hI4 : KhmDefEqList (envAt lim) w4.fvars.activeDepth.toNat
        ((Res.getAppArgs.drop ctorParams.toNat).map (renCanon w4.fvars))
        (((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map (renCanon w4.fvars)) := by
      rw [hpb4.activeDepth_eq]
      have hm1 : (Res.getAppArgs.drop ctorParams.toNat).map (renCanon w4.fvars) =
          (Res.getAppArgs.drop ctorParams.toNat).map (renCanon w3i.fvars) :=
        List.map_congr_left (fun a ha => hpb4.renCanon_eq hpb3i.inv' (hActResArgs a (List.mem_of_mem_drop ha)))
      have hm2 : ((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map (renCanon w4.fvars) =
          ((headRecArgs.take majorIdx.toNat).drop rulePrefix.toNat).map (renCanon w3i.fvars) :=
        List.map_congr_left (fun a ha => hpb4.renCanon_eq hpb3i.inv' ((hpb23i.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take (List.mem_of_mem_drop ha)))))
      rw [hm1, hm2]; exact hI3i
    have hIRaw := khmDefEqList_from_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
      (fun a ha => (hpb4.activeExpr_iff a).mpr (hActResArgs a (List.mem_of_mem_drop ha)))
      (fun a ha => (hpb24.activeExpr_iff a).mpr (hActHead a (List.mem_of_mem_take (List.mem_of_mem_drop ha)))) hI4
    refine ⟨zeta Res, hPiRes, ?_⟩
    rw [hResZArgs, ← List.map_drop]
    exact hIRaw
  have hRedRaw := hIotaRed lim caps w4.fvars.nextFVarId.toNat (hdOk _ hpb24.fvarSame.nextFVar_le) hlim1 hcomp hcs hCCRaw hParRaw hIdxRaw hCRRaw
  exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb4.inv'.fvarValid hpb4.inv'.fvarChain
    ((hpb24.activeExpr_iff Target).mpr hActT) hRedRaw

private theorem resolveIota_w_mk_fs (w : ConIxWorker) (s : WmStepRes) (ab : Option UInt32) :
    (ResolveIotaRes.mk w s ab).w = w := rfl

private theorem resolveIota_m8_done_fs {P : ConIxWorker × ExprId → Prop}
    {r : ResolveIotaRes} {w0 : ConIxWorker} {out : ExprId} {ab0 : Option UInt32}
    {fD : ExprId → ConIxWorker × ExprId}
    {fF : Unit → ConIxWorker × ExprId}
    {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fM : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId}
    (hr : r = ⟨w0, .done out, ab0⟩) (h : P (fD out)) :
    P (whnfResumeLoop.match_10 (fun _ => ConIxWorker × ExprId) r.step fD fF fB fP fI fM) := by
  rw [hr]; exact h

private theorem resolveIota_m8_fallback_fs {P : ConIxWorker × ExprId → Prop}
    {r : ResolveIotaRes} {w0 : ConIxWorker} {ab0 : Option UInt32}
    {fD : ExprId → ConIxWorker × ExprId}
    {fF : Unit → ConIxWorker × ExprId}
    {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fM : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId}
    (hr : r = ⟨w0, .fallback, ab0⟩) (h : P (fF ())) :
    P (whnfResumeLoop.match_10 (fun _ => ConIxWorker × ExprId) r.step fD fF fB fP fI fM) := by
  rw [hr]; exact h

private theorem resolveIota_m8_needBeta_fs {P : ConIxWorker × ExprId → Prop}
    {r : ResolveIotaRes} {w0 : ConIxWorker} {ty body arg : ExprId} {ab pb : UInt32} {ab0 : Option UInt32}
    {fD : ExprId → ConIxWorker × ExprId}
    {fF : Unit → ConIxWorker × ExprId}
    {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fM : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId}
    (hr : r = ⟨w0, .needBeta ty body arg ab pb, ab0⟩)
    (h : P (fB ty body arg ab pb)) :
    P (whnfResumeLoop.match_10 (fun _ => ConIxWorker × ExprId) r.step fD fF fB fP fI fM) := by
  rw [hr]; exact h

private theorem resolveIota_m8_needProjCert_fs {P : ConIxWorker × ExprId → Prop}
    {r : ResolveIotaRes} {w0 : ConIxWorker} {ctorTy : ExprId} {cBase cCount : UInt32}
    {fVal : ExprId} {oAB oPB : UInt32} {ab0 : Option UInt32}
    {fD : ExprId → ConIxWorker × ExprId}
    {fF : Unit → ConIxWorker × ExprId}
    {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fM : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId}
    (hr : r = ⟨w0, .needProjCert ctorTy cBase cCount fVal oAB oPB, ab0⟩)
    (h : P (fP ctorTy cBase cCount fVal oAB oPB)) :
    P (whnfResumeLoop.match_10 (fun _ => ConIxWorker × ExprId) r.step fD fF fB fP fI fM) := by
  rw [hr]; exact h

private theorem resolveIota_m8_needIotaCert_fs {P : ConIxWorker × ExprId → Prop}
    {r : ResolveIotaRes} {w0 : ConIxWorker} {recTy ctorTy : ExprId}
    {recArgBase majorIdx rulePrefix majArgBase ctorParams nfields : UInt32}
    {majPrep rhsApp : ExprId} {needParamsEq needIdxEq : Bool} {oAB oPB : UInt32} {ab0 : Option UInt32}
    {fD : ExprId → ConIxWorker × ExprId}
    {fF : Unit → ConIxWorker × ExprId}
    {fB : ExprId → ExprId → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fP : ExprId → UInt32 → UInt32 → ExprId → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fI : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ExprId → ExprId → Bool → Bool → UInt32 → UInt32 → ConIxWorker × ExprId}
    {fM : ExprId → ExprId → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → ConIxWorker × ExprId}
    (hr : r = ⟨w0, .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB, ab0⟩)
    (h : P (fI recTy ctorTy recArgBase majorIdx rulePrefix majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB)) :
    P (whnfResumeLoop.match_10 (fun _ => ConIxWorker × ExprId) r.step fD fF fB fP fI fM) := by
  rw [hr]; exact h

theorem whnfResumeLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (doDelta : Bool) (w : ConIxWorker) (cur : ExprId)
      (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena cur Cur →
      ArgStackDenotes w.arena w.wm argBase w.wm.argSp args →
      ProjStackDenotes w.arena w.wm projBase rootArgBase w.wm.projSp argBase ctx →
      ActiveExpr w.fvars (ctx (Expr.mkAppN Cur args)) →
      WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (whnfResumeLoop (fuel + 1) doDelta w cur argBase projBase) := by
  intro doDelta w cur argBase projBase rootArgBase Cur args ctx hw hcur hargs hproj hActT
  obtain ⟨rest, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun (congrFun (congrFun hEq doDelta) w) cur) argBase) projBase]
  refine unfold_brec_step_fs (M := FastBrecM)
    (P := WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args)))
    (fun m bm => whnfResumeLoop._f m bm doDelta w cur argBase projBase) (fun m bm hm hbm => ?_)
  delta whnfResumeLoop._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM)
    (P := WhnfResumePost envAt w rootArgBase projBase (ctx (Expr.mkAppN Cur args)))
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  let Target := ctx (Expr.mkAppN Cur args)
  let st0 := w.toWmState
  have hRun := wmRunLoop_sound (fuel := fuel) (doDelta := doDelta) (allowZeta := true)
    hw.toWmState_inv hcur hargs hproj
  have hEnvRun := wmRunLoop_preserves_env fuel doDelta true st0 cur argBase projBase
  rcases hrRunW : w.runWmRunLoop fuel doDelta true cur argBase projBase with ⟨w1', stepRes⟩
  obtain ⟨st1, hrRun, rfl⟩ := runWmRunLoop_inv hrRunW
  rw [hrRun] at hRun hEnvRun
  dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [resolveIotaAfterMajor.match_4]
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr1⟩ := hRun
  let w1 := w.ofWmState st1
  have hw1 : WorkerInv envAt w1 := hw.ofWmState_inv hext1 hst1 hep1 htl1 htc1
  have hActT_occ : FVarsOrdered (OccFVarExpr Target) Target :=
    fVarsOrdered_iff_in_and_self.mpr ⟨fun _ h => h, (fVarsOrdered_iff_in_and_self.mp hActT).2⟩
  generalize hTrip : whnfResumeLoop.match_1 (fun _ => ResolveIotaRes) stepRes _ _ = trip
  revert hTrip
  refine whnfResumeLoop_match1_elim_fs (P := fun x => x = trip → _) stepRes
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro out hs ht; subst hs
    refine resolveIota_m8_done_fs ht.symm ?_; rw [← ht]
    dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
      [whnfResumeLoop.match_4]
    obtain ⟨haSp1, hpSp1, Out, hOutD, hOutOrd, hRed1⟩ := hsr1
    refine ⟨hext1, hw1, FVarSameActive.refl _, rfl, rfl, rfl, hmr1, haC1, hpC1, haK1, hpK1, hEnvRun,
            fun _ => ?_⟩
    have hOutAct : ActiveExpr w.fvars Out := hOutOrd _ hActT
    have ⟨hOutSub, hOutSelf⟩ := fVarsSub_of_fVarsOrdered_in (hOutOrd _ hActT_occ)
    refine ⟨haSp1, hpSp1, Out, hOutD, hOutSub, hOutSelf, hOutAct, fun lim caps hlim hcomp hcs => ?_⟩
    exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hw.fvarValid hw.fvarChain hActT
      (hRed1 lim caps w.fvars.nextFVarId.toNat hlim hcomp hcs)
  · intro hs ht; subst hs
    refine resolveIota_m8_fallback_fs ht.symm ?_; rw [← ht]
    dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
    rw [restoreWmStacks_eq]
    have hpb := hproj.bounds
    have hwmR : ((w1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hw1.wmWF (by change argBase.toNat ≤ st1.wm.argCap.toNat; rw [haC1]; exact Nat.le_trans hpb.2.2.2 hw.wmWF.1))
        (by dsimp only [WmArea.setArgSp]; change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact Nat.le_trans (Nat.le_trans hpb.1 hpb.2.1) hw.wmWF.2.2.2.2.1)
    exact ⟨hext1, hw1.withWm hwmR, FVarSameActive.refl _, rfl, rfl, rfl, hmr1, haC1, hpC1, haK1, hpK1, hEnvRun,
           fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
  · intro ty body arg ab pb hs ht; subst hs
    refine resolveIota_m8_needBeta_fs ht.symm ?_; rw [← ht, resolveIota_w_mk_fs]
    obtain ⟨hpbEq, habLo, habLe, hpbLe, Dom, Body, Arg, remArgs, curCtx,
            hDomD, hBodyD, hArgD, hRemD, hProj1, hfvB, hBetaRed⟩ := hsr1
    subst pb
    have ⟨hActDom, hActBody, hActArg, hActWrap⟩ := hfvB (ActiveSet w.fvars) hActT
    have ⟨_, hOccBody, hOccArg, hOccWrap⟩ := hfvB (OccFVarExpr Target) hActT_occ
    have hI := ih.hInfer true (w.ofWmState st1) arg Arg hw1 hArgD hActArg
    rcases hrI : inferKhm fuel true (w.ofWmState st1) arg with ⟨w2, ta⟩
    rw [hrI] at hI
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hIOk⟩ := hI
    have hFailBeta : ∀ (wY : ConIxWorker),
        ArenaExt w1.arena wY.arena → WorkerInv envAt wY → FVarSameActive w1.fvars wY.fvars →
        wY.curEpoch = w1.curEpoch → wY.taskLimit = w1.taskLimit → wY.taskCaps = w1.taskCaps →
        w1.maxReadLim.toNat ≤ wY.maxReadLim.toNat →
        wY.wm.argCap = w1.wm.argCap → wY.wm.projCap = w1.wm.projCap →
        (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wY.wm.argAt idx = w1.wm.argAt idx) →
        (∀ idx : Nat, idx < projBase.toNat →
          wY.wm.projStruct.getD idx 0 = w1.wm.projStruct.getD idx 0 ∧
          wY.wm.projField.getD idx 0 = w1.wm.projField.getD idx 0 ∧
          wY.wm.projArgMark.getD idx 0 = w1.wm.projArgMark.getD idx 0) →
        WmEnvKept w1.wm wY.wm →
        WhnfResumePost envAt w rootArgBase projBase Target
          (restoreWmStacks wY ab projBase, fallbackSentinel32) := by
      intro wY hextY hwY hfvY hepY htlY htcY hmrY haCY hpCY haKY hpKY hEnvY
      rw [restoreWmStacks_eq]
      have hwmR : ((wY.wm.setArgSp ab).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hwY.wmWF (by rw [haCY]; exact Nat.le_trans habLe hst1.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; rw [hpCY]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
      exact ⟨hext1.trans hextY, hwY.withWm hwmR, hfvY,
             hepY, htlY, htcY, Nat.le_trans hmr1 hmrY,
             haCY.trans haC1, hpCY.trans hpC1,
             fun idx hidx => by
               change wY.wm.argAt idx = w.wm.argAt idx
               exact (haKY idx hidx).trans (haK1 idx hidx),
             fun idx hidx => by
               dsimp only [WmArea.setArgSp, WmArea.setProjSp]
               have ⟨p1, p2, p3⟩ := hpKY idx hidx
               exact ⟨p1.trans (hpK1 idx hidx).1, p2.trans (hpK1 idx hidx).2.1, p3.trans (hpK1 idx hidx).2.2⟩,
             hEnvRun.trans hEnvY,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta w2 hpb2.arenaExt hpb2.inv' hpb2.fvarSame hpb2.epEq hpb2.tlEq hpb2.tcEq hpb2.mrLe
        hpb2.argCapEq hpb2.projCapEq
        (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
        (fun idx hidx => hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega))
        hpb2.envKept) (fun hns2 => ?_)
    obtain ⟨Ta, hTaD, _, _, hActTa, hInfA⟩ := hIOk hns2
    have hDE := ih.hDefEq w2 ta ty Ta Dom hpb2.inv' hTaD (hDomD.mono hpb2.arenaExt) hActTa
      ((hpb2.activeExpr_iff Dom).mpr hActDom)
    rcases hrDE : defEqKhm fuel w2 ta ty with ⟨w3, okEq⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb3, hDEOk⟩ := hDE
    have hpb23 := hpb2.trans hpb3
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta w3 hpb23.arenaExt hpb3.inv' hpb23.fvarSame hpb23.epEq hpb23.tlEq hpb23.tcEq hpb23.mrLe
        hpb23.argCapEq hpb23.projCapEq
        (fun idx hidx => hpb23.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
        (fun idx hidx => hpb23.projKept idx (by change idx < st1.wm.projSp.toNat; omega))
        hpb23.envKept) (fun hokEq => ?_)
    have hokEqT : okEq = acceptVerdict32 := by
      cases hb : (okEq == acceptVerdict32) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (okEq != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hokEq; exact Bool.noConfusion hokEq
    dsimp only [ConIxWorker.withWmInst1, ConIxWorker.withWmInst1Go]
    have hi1 := wmInst1_sound 1024 w3.arena w3.wm body arg w3.curEpoch hpb3.inv'.arenaInv hpb3.inv'.wmWF
      (hBodyD.mono hpb23.arenaExt) (hArgD.mono hpb23.arenaExt) (by decide)
    rcases hri1 : wmInst1 1024 w3.arena w3.wm body arg w3.curEpoch with ⟨a1, wm1, red⟩
    rw [hri1] at hi1
    dsimp only [Prod.fst, Prod.snd]
    obtain ⟨hextI, hiA1, hwm1, haS1, haSp1, haC1', heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1', _, _, _, hRedOk⟩ := hi1
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target)
      (fun _ => hFailBeta { w3 with arena := a1, wm := wm1 }
        (hpb23.arenaExt.trans hextI) (hpb3.inv'.withArenaWm hextI hiA1 hwm1) hpb23.fvarSame
        hpb23.epEq hpb23.tlEq hpb23.tcEq hpb23.mrLe
        (haC1'.trans hpb23.argCapEq) (hpC1'.trans hpb23.projCapEq)
        (fun idx hidx => by change wm1.argAt idx = _; unfold WmArea.argAt; rw [haS1]; exact hpb23.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
        (fun idx hidx => by
          change wm1.projStruct.getD idx 0 = _ ∧ _ ∧ _
          rw [hpSt1, hpFd1, hpMk1]
          exact hpb23.projKept idx (by change idx < st1.wm.projSp.toNat; omega))
        (hpb23.envKept.trans ⟨heSp1, heC1, heK1⟩))
      (fun hnsR => ?_)
    have hRedD := hRedOk hnsR
    have hZetaB : zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 :=
      wmInst1_zeta_eq hpb3.inv'.arenaInv (hBodyD.mono hpb23.arenaExt) (hArgD.mono hpb23.arenaExt)
        (by rw [hri1]; exact hnsR)
    let Mid := curCtx (Expr.mkAppN (Body.instantiate1 Arg 0) remArgs)
    have hActMid : ActiveExpr w.fvars Mid :=
      hActWrap (Body.instantiate1 Arg 0) (fVarsOrdered_instantiate1 hActArg 0 hActBody)
    have hOccMid : FVarsOrdered (OccFVarExpr Target) Mid :=
      hOccWrap (Body.instantiate1 Arg 0) (fVarsOrdered_instantiate1 hOccArg 0 hOccBody)
    have hSubMid : FVarsSub Mid Target := (fVarsSub_of_fVarsOrdered_in hOccMid).1
    let wMid := { w3 with arena := a1, wm := wm1 }
    have hwMid : WorkerInv envAt wMid := hpb3.inv'.withArenaWm hextI hiA1 hwm1
    have hRemMid : ArgStackDenotes a1 wm1 ab wm1.argSp remArgs := by
      rw [haSp1, hpb23.argSpEq]
      exact (hRemD.mono (hpb23.arenaExt.trans hextI)).agree (by rw [haSp1, hpb23.argSpEq]; exact Nat.le_refl _)
        (fun idx hidx => by unfold WmArea.argAt; rw [haS1]; exact hpb23.argKept idx hidx)
    have hProjMid : ProjStackDenotes a1 wm1 projBase rootArgBase wm1.projSp ab curCtx := by
      rw [hpSp1, hpb23.projSpEq]
      exact (hProj1.mono (hpb23.arenaExt.trans hextI)).agree
        (by rw [hpSp1, hpb23.projSpEq]; exact Nat.le_refl _)
        (by rw [haSp1, hpb23.argSpEq]; exact habLe)
        (fun idx hidx => by unfold WmArea.argAt; rw [haS1]; exact hpb23.argKept idx (Nat.lt_of_lt_of_le hidx habLe))
        (fun idx hidx => by rw [hpSt1, hpFd1, hpMk1]; exact hpb23.projKept idx hidx)
    have hRec := ih.hWhnfRes doDelta wMid red ab projBase rootArgBase (Body.instantiate1 Arg 0) remArgs curCtx
      hwMid hRedD hRemMid hProjMid ((hpb23.activeExpr_iff Mid).mpr hActMid)
    refine WhnfResumePost.prepend_step' hw hwMid hActT ((hext1.trans hpb23.arenaExt).trans hextI) hpb23.fvarSame
      hpb23.epEq hpb23.tlEq hpb23.tcEq (Nat.le_trans hmr1 hpb23.mrLe)
      ((haC1'.trans hpb23.argCapEq).trans haC1) ((hpC1'.trans hpb23.projCapEq).trans hpC1)
      (fun idx hidx => by
        change wm1.argAt idx = w.wm.argAt idx
        unfold WmArea.argAt; rw [haS1]
        exact (hpb23.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
      (fun idx hidx => by
        change wm1.projStruct.getD idx 0 = _ ∧ _ ∧ _
        rw [hpSt1, hpFd1, hpMk1]
        have ⟨q1, q2, q3⟩ := hpb23.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
        exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
      ((hEnvRun.trans hpb23.envKept).trans ⟨heSp1, heC1, heK1⟩)
      hSubMid ((hpb23.activeExpr_iff Mid).mpr hActMid) (fun lim caps hlim hcomp hcs => ?_) hRec
    have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim
    have hlim1 : st1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
    obtain ⟨Ka, hInfKa, hKaLE⟩ := hInfA lim caps hlim2 hcomp (hext1.env_eq_get ▸ hcs)
    have hDE3 := hDEOk hokEqT lim caps hlim (hpb2.tcEq ▸ hcomp) ((hext1.trans hpb2.arenaExt).env_eq_get ▸ hcs)
    rw [hpb3.renCanon_eq hpb2.inv' hActTa] at hDE3
    have hDEKa : KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat Ka (renCanon w3.fvars Dom) :=
      khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDE3 hKaLE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
    have hInfKa3 : KhmInfer (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars Arg) Ka := by
      rw [hpb3.activeDepth_eq, hpb3.renCanon_eq hpb2.inv' ((hpb2.activeExpr_iff Arg).mpr hActArg)]
      exact hInfKa
    have hKaOrd : FVarsOrdered (· < w3.fvars.activeDepth.toNat) Ka :=
      khmInfer_fVarsOrdered (hw.envSim.storeClosed lim) hInfKa3 (fun _ h => h)
        (activeExpr_renCanon_ordered hpb3.inv'.fvarValid hpb3.inv'.fvarChain ((hpb23.activeExpr_iff Arg).mpr hActArg))
    have hInfRaw := khmInfer_from_canon (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      ((hpb23.activeExpr_iff Arg).mpr hActArg) hInfKa3
    have hDERaw := khmDefEq_from_canon_left (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      hKaOrd ((hpb23.activeExpr_iff Dom).mpr hActDom) hDEKa
    have hRedRaw := hBetaRed lim caps w3.fvars.nextFVarId.toNat (Ka.renFV (invCanonShift w3.fvars))
      hlim1 hcomp hcs hInfRaw hDERaw hZetaB
    exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb3.inv'.fvarValid hpb3.inv'.fvarChain
      ((hpb23.activeExpr_iff Target).mpr hActT) hRedRaw
  · intro ctorTy cBase cCount fVal oAB oPB hs ht; subst hs
    refine resolveIota_m8_needProjCert_fs ht.symm ?_; rw [← ht]
    dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
    obtain ⟨hoPBEq, hoLo, hoLeC, hspC, hpbLe, CtorTy, FVal, cArgs, outerArgs, curCtx,
            hCtorD, hFValD, hcArgsD, hOuterArgsD, hProj1, hfvP, hProjRed⟩ := hsr1
    subst oPB
    have ⟨hActCtor, hActCArgs, hActMid⟩ := hfvP (ActiveSet w.fvars) hActT
    have ⟨_, _, hOccMid⟩ := hfvP (OccFVarExpr Target) hActT_occ
    have hSubMid : FVarsSub (curCtx (Expr.mkAppN FVal outerArgs)) Target :=
      (fVarsSub_of_fVarsOrdered_in hOccMid).1
    have hSlotsP : CertSlotsDenote w1.arena w1.wm w1.fvars cBase cCount (0 : UInt32) nullHandle cArgs := by
      have hcLen : cArgs.length = cCount.toNat := by have := hcArgsD.2.2.1; omega
      refine ⟨hcLen, Nat.zero_le _, fun j hj _ => ?_⟩
      refine ⟨hActCArgs _ (List.getElem_mem (hcLen.symm ▸ hj)),
              fun h => by simp [nullHandle] at h, fun _ => ?_⟩
      have h1n : (1 : UInt32).toNat = 1 := rfl
      have hlt32 := st1.wm.argSp.toNat_lt
      have hidxEq : cBase + cCount - (1 : UInt32) - UInt32.ofNat j = st1.wm.argSp - (1 : UInt32) - UInt32.ofNat j := by
        have hadd : cBase + cCount = st1.wm.argSp := u32_eq_of_toNat_eq_fs (by rw [u32_add_toNat_fs (by omega), hspC])
        rw [hadd]
      have hidxLt : (cBase + cCount - (1 : UInt32) - UInt32.ofNat j).toNat < w1.wm.argSp.toNat := by
        rw [hidxEq]
        have hs1 : (st1.wm.argSp - (1 : UInt32)).toNat = st1.wm.argSp.toNat - 1 := u32_sub_toNat_fs (by omega)
        change _ < st1.wm.argSp.toNat
        rw [u32_sub_toNat_fs (by rw [hs1, u32_ofNat_toNat_fs (by omega)]; omega), hs1, u32_ofNat_toNat_fs (by omega)]
        omega
      exact ⟨hidxLt, by rw [hidxEq]; exact hcArgsD.2.2.2 j (hcLen.symm ▸ hj)⟩
    have hCerts := ih.hCerts (w.ofWmState st1) ctorTy cBase cCount (0 : UInt32) nullHandle true CtorTy cArgs hw1 hCtorD hActCtor hSlotsP
    rcases hrC : checkTelescopeCertsKhm fuel (w.ofWmState st1) ctorTy cBase cCount (0 : UInt32) nullHandle true with ⟨w2, okCerts⟩
    rw [hrC] at hCerts
    dsimp only
    rw [setWorkerArgSp_eq]
    obtain ⟨hpb2, hCertsOk⟩ := hCerts
    let wmPop := w2.wm.setArgSp cBase
    have hwmPopWF : wmPop.WellFormed :=
      WmArea.setArgSp_wf hpb2.inv'.wmWF (by rw [hpb2.argCapEq]; exact Nat.le_trans (by omega : cBase.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1)
    refine ite_elim_fs (P := WhnfResumePost envAt w rootArgBase projBase Target) (fun _ => ?_) (fun hnsC => ?_)
    · rw [restoreWmStacks_eq]
      have hwmR : ((wmPop.setArgSp oAB).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hwmPopWF (by change oAB.toNat ≤ w2.wm.argCap.toNat; rw [hpb2.argCapEq]; exact Nat.le_trans (by omega : oAB.toNat ≤ st1.wm.argSp.toNat) hst1.wmWF.1))
          (by dsimp only [WmArea.setArgSp]; change projBase.toNat ≤ w2.wm.projCap.toNat; rw [hpb2.projCapEq]; exact Nat.le_trans hpbLe hst1.wmWF.2.2.2.2.1)
      exact ⟨hext1.trans hpb2.arenaExt, hpb2.inv'.withWm hwmR, hpb2.fvarSame,
             hpb2.epEq, hpb2.tlEq, hpb2.tcEq, Nat.le_trans hmr1 hpb2.mrLe,
             hpb2.argCapEq.trans haC1, hpb2.projCapEq.trans hpC1,
             fun idx hidx => by
               change w2.wm.argAt idx = w.wm.argAt idx
               exact (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx),
             fun idx hidx => by
               have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
               exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩,
             hEnvRun.trans hpb2.envKept,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    · obtain ⟨_, _, _, _, hCertsOk'⟩ := hCertsOk hnsC
      let wMid := { w2 with wm := wmPop }
      have hwMid : WorkerInv envAt wMid := hpb2.inv'.withWm hwmPopWF
      have hOuterMid : ArgStackDenotes w2.arena wmPop oAB wmPop.argSp outerArgs :=
        (hOuterArgsD.mono hpb2.arenaExt).agree (Nat.le_refl _)
          (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
      have hProjMid : ProjStackDenotes w2.arena wmPop projBase rootArgBase wmPop.projSp oAB curCtx := by
        change ProjStackDenotes w2.arena wmPop projBase rootArgBase w2.wm.projSp oAB curCtx
        rw [hpb2.projSpEq]
        exact (hProj1.mono hpb2.arenaExt).agree
          (by change st1.wm.projSp.toNat ≤ w2.wm.projSp.toNat; rw [hpb2.projSpEq]; exact Nat.le_refl _) hoLeC
          (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega))
          (fun idx hidx => hpb2.projKept idx hidx)
      have hRec := ih.hWhnfRes doDelta wMid fVal oAB projBase rootArgBase FVal outerArgs curCtx
        hwMid (hFValD.mono hpb2.arenaExt) hOuterMid hProjMid ((hpb2.activeExpr_iff _).mpr hActMid)
      refine WhnfResumePost.prepend_step' hw hwMid hActT (hext1.trans hpb2.arenaExt) hpb2.fvarSame
        hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 hpb2.mrLe)
        (hpb2.argCapEq.trans haC1) (hpb2.projCapEq.trans hpC1)
        (fun idx hidx => (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
        (fun idx hidx => by
          have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
          exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
        (hEnvRun.trans hpb2.envKept) hSubMid ((hpb2.activeExpr_iff _).mpr hActMid)
        (fun lim caps hlim hcomp hcs => ?_) hRec
      have hC2 := hCertsOk' lim caps hlim hcomp (hext1.env_eq_get ▸ hcs)
      rw [show (0 : UInt32).toNat = 0 from rfl, List.drop_zero] at hC2
      have hCRaw := khmCerts_from_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
        ((hpb2.activeExpr_iff CtorTy).mpr hActCtor)
        (fun a ha => (hpb2.activeExpr_iff a).mpr (hActCArgs a ha)) hC2
      have hRedRaw := hProjRed lim caps w2.fvars.nextFVarId.toNat (Nat.le_trans hpb2.mrLe hlim) hcomp hcs hCRaw
      exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
        ((hpb2.activeExpr_iff Target).mpr hActT) hRedRaw
  · intro recTy ctorTy recArgBase majorIdx _rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB hs ht; subst hs
    refine resolveIota_m8_needIotaCert_fs ht.symm ?_; rw [← ht]
    dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
            hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS, hfv, hRed⟩ := hsr1
    exact whnfResumeLoop_needIotaCert (dOk := fun _ => True) ih _rulePrefix hw hActT hext1 hst1 hep1 htl1 htc1 hmr1 haC1 hpC1 haK1 hpK1 hEnvRun
      (fun _ _ => trivial)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
       RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
       hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS, hfv,
       fun lim caps d _ => hRed lim caps d⟩
  · intro recHead majorRaw recCid majorIdx rulePrefix needArgs numLvls recTop oAB oPB hs ht; subst hs
    obtain ⟨hoPBEq, hoLo, hoLeSp, hpbLe, hrecTop, hmI, hrP, hneed, hnl, hvisR, hkindR, hRRead,
            us, recArgs, curCtx, hneedLe, husL, hRecHeadD, hMajRawD, hRecArgsD, hProj1, hfvM, hRedM⟩ := hsr1
    subst oPB
    have hActMid0 : ActiveExpr w1.fvars (curCtx (Expr.mkAppN (.const (w.arena.env.keyOfCid recCid) us) recArgs)) :=
      hfvM (ActiveSet w.fvars) hActT
    have hOccMid0 : FVarsOrdered (OccFVarExpr Target) (curCtx (Expr.mkAppN (.const (w.arena.env.keyOfCid recCid) us) recArgs)) :=
      hfvM (OccFVarExpr Target) hActT_occ
    have hSubMid0 : FVarsSub (curCtx (Expr.mkAppN (.const (w.arena.env.keyOfCid recCid) us) recArgs)) Target :=
      (fVarsSub_of_fVarsOrdered_in hOccMid0).1
    have hActMajRaw : ActiveExpr w1.fvars (recArgs[majorIdx.toNat]'(by omega)) := by
      have ⟨hIn, _⟩ := hProj1.fVarsOrdered_iff_raw _ hActMid0
      rw [fVarsOrdered_mkAppN_iff_fs] at hIn
      exact hIn.2 _ (List.getElem_mem (by omega))
    have hWhnfM := ih.hWhnf true w1 majorRaw (recArgs[majorIdx.toNat]'(by omega)) hw1 hMajRawD hActMajRaw
    rcases hrWM : whnfKhm fuel true w1 majorRaw with ⟨w2, majW⟩
    rw [hrWM] at hWhnfM ht
    delta whnfKhm.match_1 at ht; rw [prod_casesOn_mk_fs] at ht
    obtain ⟨hpb2, hMajWOk⟩ := hWhnfM
    have hpbBnd := hproj.bounds
    have hFailResetMaj : ∀ (wX : ConIxWorker),
        ArenaExt w.arena wX.arena → WorkerInv envAt wX → FVarSameActive w.fvars wX.fvars →
        wX.curEpoch = w.curEpoch → wX.taskLimit = w.taskLimit → wX.taskCaps = w.taskCaps →
        w.maxReadLim.toNat ≤ wX.maxReadLim.toNat →
        wX.wm.argCap = w.wm.argCap → wX.wm.projCap = w.wm.projCap →
        (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wX.wm.argAt idx = w.wm.argAt idx) →
        (∀ idx : Nat, idx < projBase.toNat →
          wX.wm.projStruct.getD idx 0 = w.wm.projStruct.getD idx 0 ∧
          wX.wm.projField.getD idx 0 = w.wm.projField.getD idx 0 ∧
          wX.wm.projArgMark.getD idx 0 = w.wm.projArgMark.getD idx 0) →
        WmEnvKept w.wm wX.wm →
        WhnfResumePost envAt w rootArgBase projBase Target
          (restoreWmStacks (restoreWmStacks wX oAB projBase) argBase projBase, fallbackSentinel32) := by
      intro wX hextX hwX hfvX hepX htlX htcX hmrX haCX hpCX haKX hpKX hEnvX
      rw [restoreWmStacks_eq, restoreWmStacks_eq]
      have hwmR : ((((wX.wm.setArgSp oAB).setProjSp projBase).setArgSp argBase).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf
          (WmArea.setArgSp_wf
            (WmArea.setProjSp_wf
              (WmArea.setArgSp_wf hwX.wmWF (by rw [haCX]; exact Nat.le_trans hoLeSp (by change st1.wm.argSp.toNat ≤ w.toWmState.wm.argCap.toNat; rw [← haC1]; exact hst1.wmWF.1)))
              (by dsimp only [WmArea.setArgSp]; rw [hpCX]; exact Nat.le_trans (Nat.le_trans hpbBnd.1 hpbBnd.2.1) hw.wmWF.2.2.2.2.1))
            (by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [haCX]; exact Nat.le_trans hpbBnd.2.2.2 hw.wmWF.1))
          (by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [hpCX]; exact Nat.le_trans (Nat.le_trans hpbBnd.1 hpbBnd.2.1) hw.wmWF.2.2.2.2.1)
      exact ⟨hextX, hwX.withWm hwmR, hfvX, hepX, htlX, htcX, hmrX, haCX, hpCX,
             haKX, hpKX, hEnvX,
             fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    cases hnsMaj : isSentinel32 majW with
    | true =>
      rw [hnsMaj, ite_true_fs] at ht
      refine resolveIota_m8_fallback_fs ht.symm ?_; rw [← ht]
      dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
      exact hFailResetMaj w2 (hext1.trans hpb2.arenaExt) hpb2.inv' hpb2.fvarSame
        hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 hpb2.mrLe)
        (hpb2.argCapEq.trans haC1) (hpb2.projCapEq.trans hpC1)
        (fun idx hidx => (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
        (fun idx hidx => by
          have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
          exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
        (hEnvRun.trans hpb2.envKept)
    | false =>
      rw [hnsMaj, ite_false_fs] at ht
      unfold resolveIotaAfterMajor at ht
      obtain ⟨MajW, hMajWD, hMajWSub, hMajWSelf, hMajWAct, hMajWRed⟩ := hMajWOk hnsMaj
      have hext02 : ArenaExt w.arena w2.arena := hext1.trans hpb2.arenaExt
      have hRecHeadD2 : ExprDenotes w2.arena recHead (.const (w2.arena.env.keyOfCid recCid) us) := by
        rw [hext02.env_eq_get]; exact hRecHeadD.mono hpb2.arenaExt
      have hRecArgsD2 : ArgStackDenotes w2.arena w2.wm oAB w2.wm.argSp recArgs := by
        rw [hpb2.argSpEq]
        exact (hRecArgsD.mono hpb2.arenaExt).agree (by rw [hpb2.argSpEq]; exact Nat.le_refl _) hpb2.argKept
      have hProj2 : ProjStackDenotes w2.arena w2.wm projBase rootArgBase w2.wm.projSp oAB curCtx := by
        rw [hpb2.projSpEq]
        exact (hProj1.mono hpb2.arenaExt).agree
          (by rw [hpb2.projSpEq]; exact Nat.le_refl _) (by rw [hpb2.argSpEq]; exact hoLeSp)
          (fun idx hidx => hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)) hpb2.projKept
      have hIota := wmIotaAfterMajor_sound (dOk := fun d => w2.fvars.nextFVarId.toNat ≤ d)
        (fUnw := 1024) (fInst := 512)
        (st := w2.toWmState) (st1 := w2.toWmState) (cs := w2.arena.env.consts)
        (recHead := recHead) (majW := majW) (recCid := recCid)
        (majorIdx := majorIdx) (rulePrefix := rulePrefix) (needArgs := needArgs)
        (numLvls := numLvls) (recTop := recTop) (outerArgBase := oAB) (outerProjBase := projBase)
        rfl (by decide) (by change recTop = w2.wm.argSp - 1; rw [hpb2.argSpEq]; exact hrecTop)
        (by rw [hext02.env_eq_get]; exact hmI) (by rw [hext02.env_eq_get]; exact hrP) hneed
        (by rw [hext02.env_eq_get]; exact hnl)
        hpb2.inv'.toWmState_inv hpb2.inv'.toWmState_inv (ArenaExt.refl _)
        rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        (by change w2.arena.env.consts.isVisibleAt recCid w2.taskLimit = true; rw [hext02.env_eq_get, hpb2.tlEq]; exact hvisR)
        (by change cmetaKind (w2.arena.env.consts.meta0At recCid) = ckindRec; rw [hext02.env_eq_get]; exact hkindR)
        (by change (w2.arena.env.consts.declLimitAt recCid + 1).toNat ≤ w2.maxReadLim.toNat; rw [hext02.env_eq_get]; exact Nat.le_trans hRRead hpb2.mrLe)
        hRecHeadD2 husL (fun j hj => hRecHeadD2.const_lvl_denotes j hj)
        hRecArgsD2 hneedLe hMajWD
        (fun S hMO => fVarsOrdered_of_sub hMO hMajWSub hMajWSelf)
        (fun lim caps d hd hlim hcomp hcs =>
          khmRedLE_from_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
            ((hpb2.activeExpr_iff _).mpr hActMajRaw) hMajWAct hd
            (hMajWRed lim caps hlim
              (by change capsCompatible w1.taskCaps caps = true; rw [← hpb2.tcEq]; exact hcomp)
              (by change CapsSound w1.arena.env envAt lim caps; rw [← hpb2.arenaExt.env_eq_get]; exact hcs)))
      have hEnvIota := wmIotaAfterMajor_preserves_env 1024 512 w2.toWmState w2.arena.env.consts
        recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop oAB projBase
      rcases hrIW : w2.runWmIotaAfterMajor recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop oAB projBase with ⟨w3', iotaRes⟩
      obtain ⟨st3, hrI, rfl⟩ := runWmIotaAfterMajor_inv hrIW
      rw [hrIW] at ht
      rw [hrI] at hIota hEnvIota
      dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [resolveIotaAfterMajor.match_4] at ht
      obtain ⟨hext3, hst3, hep3, htl3, htc3, hmr3, haC3, hpC3, haK3, hpK3, hpSp3, hsr3⟩ := hIota
      dsimp only [ConIxWorker.toWmState] at hext3 hep3 htl3 htc3 hmr3 haC3 hpC3 haK3 hpK3 hpSp3 hsr3 hEnvIota
      let w3 := w2.ofWmState st3
      have hw3 : WorkerInv envAt w3 := hpb2.inv'.ofWmState_inv hext3 hst3 hep3 htl3 htc3
      have hStep02 : ∀ (lim caps : UInt32), w2.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) w2.fvars.activeDepth.toNat
            (renCanon w2.fvars Target)
            (renCanon w2.fvars (curCtx (Expr.mkAppN (.const (w.arena.env.keyOfCid recCid) us) recArgs))) := by
        intro lim caps hlim hcomp hcs
        exact khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
          ((hpb2.activeExpr_iff Target).mpr hActT)
          (hRedM lim caps w2.fvars.nextFVarId.toNat (Nat.le_trans hpb2.mrLe hlim) hcomp hcs)
      have hFailW3 : WhnfResumePost envAt w rootArgBase projBase Target
          (restoreWmStacks (restoreWmStacks w3 oAB projBase) argBase projBase, fallbackSentinel32) :=
        hFailResetMaj w3 (hext02.trans hext3) hw3 hpb2.fvarSame
          hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe hmr3))
          (haC3.trans (hpb2.argCapEq.trans haC1)) (hpC3.trans (hpb2.projCapEq.trans hpC1))
          (fun idx hidx => (haK3 idx (by omega)).trans ((hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx)))
          (fun idx hidx => by
            have ⟨p1, p2, p3⟩ := hpK3 idx (by change idx < w2.wm.projSp.toNat; rw [hpb2.projSpEq]; change idx < st1.wm.projSp.toNat; omega)
            have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
            exact ⟨p1.trans (q1.trans (hpK1 idx hidx).1), p2.trans (q2.trans (hpK1 idx hidx).2.1), p3.trans (q3.trans (hpK1 idx hidx).2.2)⟩)
          ((hEnvRun.trans hpb2.envKept).trans hEnvIota)
      cases iotaRes with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback =>
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only
          [resolveIotaAfterMajor.match_6] at ht
        refine resolveIota_m8_fallback_fs ht.symm ?_; rw [← ht]
        dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
        exact hFailW3
      | done rIota =>
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only
          [resolveIotaAfterMajor.match_6] at ht
        dsimp only at hsr3
        cases hne0 : (rIota != nullHandle) with
        | true =>
          rw [hne0, ite_true_fs] at ht
          refine resolveIota_m8_done_fs ht.symm ?_; rw [← ht]
          dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
            [whnfResumeLoop.match_4]
          have hne0' : rIota ≠ nullHandle := (bneU32_eq_true _ _).mp hne0
          rw [prop_ite_false hne0'] at hsr3
          obtain ⟨nCons, RhsApp, hleC, hsp3, habLe3, haK3', hAppD, hremArgs3, hIotaOrd, hIotaRed⟩ := hsr3
          have hProj3 : ProjStackDenotes st3.arena st3.wm projBase rootArgBase st3.wm.projSp oAB curCtx := by
            have h0 := (hProj2.mono hext3).agree (by rw [hpSp3]; exact Nat.le_refl _) habLe3
              (fun idx hidx => haK3 idx hidx) hpK3
            rwa [← hpSp3] at h0
          have hActMid3 : ActiveExpr w3.fvars (curCtx (Expr.mkAppN RhsApp (recArgs.drop nCons))) := by
            have h0 : ActiveExpr w2.fvars (curCtx (Expr.mkAppN (.const (w.arena.env.keyOfCid recCid) us) recArgs)) :=
              (hpb2.activeExpr_iff _).mpr hActMid0
            have ⟨hIn, hWrap⟩ := hProj2.fVarsOrdered_iff_raw _ h0
            rw [← hext02.env_eq_get] at hIn
            exact hWrap _ (hIotaOrd (ActiveSet w2.fvars) hIn)
          have hSubMid3 : FVarsSub (curCtx (Expr.mkAppN RhsApp (recArgs.drop nCons))) Target := by
            have ⟨hIn, hWrap⟩ := hProj2.fVarsOrdered_iff_raw _ hOccMid0
            rw [← hext02.env_eq_get] at hIn
            exact (fVarsSub_of_fVarsOrdered_in (hWrap _ (hIotaOrd (OccFVarExpr Target) hIn))).1
          have hRec := ih.hWhnfRes doDelta w3 rIota oAB projBase rootArgBase
            RhsApp (recArgs.drop nCons) curCtx hw3 hAppD hremArgs3 hProj3 hActMid3
          refine WhnfResumePost.prepend_step' hw hw3 hActT (hext02.trans hext3) hpb2.fvarSame
            hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe hmr3))
            (haC3.trans (hpb2.argCapEq.trans haC1)) (hpC3.trans (hpb2.projCapEq.trans hpC1))
            (fun idx hidx => (haK3 idx (by omega)).trans ((hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx)))
            (fun idx hidx => by
              have ⟨p1, p2, p3⟩ := hpK3 idx (by change idx < w2.wm.projSp.toNat; rw [hpb2.projSpEq]; change idx < st1.wm.projSp.toNat; omega)
              have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
              exact ⟨p1.trans (q1.trans (hpK1 idx hidx).1), p2.trans (q2.trans (hpK1 idx hidx).2.1), p3.trans (q3.trans (hpK1 idx hidx).2.2)⟩)
            ((hEnvRun.trans hpb2.envKept).trans hEnvIota) hSubMid3 hActMid3
            (fun lim caps hlim hcomp hcs => ?_) hRec
          have h1 := hStep02 lim caps (Nat.le_trans hmr3 hlim) hcomp hcs
          have h2raw := hProj2.congr_redLE (hIotaRed lim caps w2.fvars.nextFVarId.toNat (Nat.le_refl _) hlim
            (hpb2.tcEq ▸ hcomp) (hext02.env_eq_get ▸ hcs))
          rw [hext02.env_eq_get] at h2raw
          have h2 := khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
            ((hpb2.activeExpr_iff _).mpr hActMid0) h2raw
          exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
        | false =>
          rw [hne0, ite_false_fs] at ht
          have heq0' : rIota = nullHandle := by
            cases hb : (rIota == nullHandle) with
            | true => exact (beqU32_eq_true _ _).mp hb
            | false =>
              have : (rIota != nullHandle) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
              rw [this] at hne0; exact Bool.noConfusion hne0
          rw [prop_ite_true heq0'] at hsr3
          obtain ⟨haSp3, haK3All⟩ := hsr3
          have hArgs3 : ArgStackDenotes st3.arena st3.wm oAB st3.wm.argSp recArgs := by
            have h0 := (hRecArgsD2.mono hext3).agree (by rw [haSp3]; exact Nat.le_refl _) haK3All
            rwa [← haSp3] at h0
          have hProj3 : ProjStackDenotes st3.arena st3.wm projBase rootArgBase st3.wm.projSp oAB curCtx := by
            have h0 := (hProj2.mono hext3).agree (by rw [hpSp3]; exact Nat.le_refl _)
              (by rw [haSp3, hpb2.argSpEq]; exact hoLeSp) (fun idx hidx => haK3 idx hidx) hpK3
            rwa [← hpSp3] at h0
          have hFin := wmFinishStuck_sound (fuel := fuel) (allowZeta := true) hw3.toWmState_inv
            (hRecHeadD2.mono hext3) hArgs3 hProj3
          have hEnvFin := wmFinishStuck_preserves_env fuel true w3.toWmState recHead oAB projBase
          rcases hrFW : w3.runWmFinishStuck fuel true recHead oAB projBase with ⟨w4', finRes⟩
          obtain ⟨st4, hrF, rfl⟩ := runWmFinishStuck_inv hrFW
          rw [hrFW] at ht
          rw [hrF] at hFin hEnvFin
          dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only [resolveIotaAfterMajor.match_4] at ht
          obtain ⟨hext4, hst4, hep4, htl4, htc4, hmr4, haC4, hpC4, haK4, hpK4, hsr4⟩ := hFin
          dsimp only [ConIxWorker.toWmState] at hext4 hep4 htl4 htc4 hmr4 haC4 hpC4 haK4 hpK4 hsr4 hEnvFin
          let w4 := w3.ofWmState st4
          have hw4 : WorkerInv envAt w4 := hw3.ofWmState_inv hext4 hst4 hep4 htl4 htc4
          cases finRes with
          | done out =>
            dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only
              [resolveIotaAfterMajor.match_1] at ht
            refine resolveIota_m8_done_fs ht.symm ?_; rw [← ht]
            dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
              [whnfResumeLoop.match_4]
            obtain ⟨haSp4, hpSp4, Out, hOutD, hOutOrd, hFinRed⟩ := hsr4
            have hOutAct : ActiveExpr w4.fvars Out := by
              have h0 : ActiveExpr w3.fvars (curCtx (Expr.mkAppN (.const (w2.arena.env.keyOfCid recCid) us) recArgs)) := by
                rw [hext02.env_eq_get]; exact (hpb2.activeExpr_iff _).mpr hActMid0
              exact hOutOrd _ h0
            have ⟨hOutSub0, hOutSelf⟩ := fVarsSub_of_fVarsOrdered_in (hOutOrd (OccFVarExpr Target) (by rw [hext02.env_eq_get]; exact hOccMid0))
            refine ⟨(hext02.trans hext3).trans hext4, hw4, hpb2.fvarSame,
                    hpb2.epEq, hpb2.tlEq, hpb2.tcEq,
                    Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe (Nat.le_trans hmr3 hmr4)),
                    haC4.trans (haC3.trans (hpb2.argCapEq.trans haC1)),
                    hpC4.trans (hpC3.trans (hpb2.projCapEq.trans hpC1)),
                    fun idx hidx => (haK4 idx hidx).trans ((haK3 idx (by omega)).trans ((hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))),
                    fun idx hidx => by
                      have ⟨r1, r2, r3⟩ := hpK4 idx hidx
                      have ⟨p1, p2, p3⟩ := hpK3 idx (by change idx < w2.wm.projSp.toNat; rw [hpb2.projSpEq]; change idx < st1.wm.projSp.toNat; omega)
                      have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
                      exact ⟨r1.trans (p1.trans (q1.trans (hpK1 idx hidx).1)), r2.trans (p2.trans (q2.trans (hpK1 idx hidx).2.1)), r3.trans (p3.trans (q3.trans (hpK1 idx hidx).2.2))⟩,
                    ((hEnvRun.trans hpb2.envKept).trans hEnvIota).trans hEnvFin,
                    fun _ => ⟨haSp4, hpSp4, Out, hOutD, hOutSub0, hOutSelf, hOutAct, fun lim caps hlim hcomp hcs => ?_⟩⟩
            have h1 := hStep02 lim caps (Nat.le_trans (Nat.le_trans hmr3 hmr4) hlim) hcomp hcs
            have h2raw := hFinRed lim caps w2.fvars.nextFVarId.toNat hlim
              (by change capsCompatible w2.taskCaps caps = true; rw [hpb2.tcEq]; exact hcomp)
              (by change CapsSound st3.arena.env envAt lim caps; rw [hext3.env_eq_get, hext02.env_eq_get]; exact hcs)
            rw [hext02.env_eq_get] at h2raw
            have h2 := khmRedLE_to_canon (hw.envSim.storeClosed lim) hpb2.inv'.fvarValid hpb2.inv'.fvarChain
              ((hpb2.activeExpr_iff _).mpr hActMid0) h2raw
            exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
          | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | needIotaMajorWhnf _ _ _ _ _ _ _ _ _ _ | fallback =>
            dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only
              [resolveIotaAfterMajor.match_1] at ht
            refine resolveIota_m8_fallback_fs ht.symm ?_; rw [← ht]
            dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
            exact hFailResetMaj w4 ((hext02.trans hext3).trans hext4) hw4 hpb2.fvarSame
              hpb2.epEq hpb2.tlEq hpb2.tcEq
              (Nat.le_trans hmr1 (Nat.le_trans hpb2.mrLe (Nat.le_trans hmr3 hmr4)))
              (haC4.trans (haC3.trans (hpb2.argCapEq.trans haC1)))
              (hpC4.trans (hpC3.trans (hpb2.projCapEq.trans hpC1)))
              (fun idx hidx => (haK4 idx hidx).trans ((haK3 idx (by omega)).trans ((hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))))
              (fun idx hidx => by
                have ⟨r1, r2, r3⟩ := hpK4 idx hidx
                have ⟨p1, p2, p3⟩ := hpK3 idx (by change idx < w2.wm.projSp.toNat; rw [hpb2.projSpEq]; change idx < st1.wm.projSp.toNat; omega)
                have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
                exact ⟨r1.trans (p1.trans (q1.trans (hpK1 idx hidx).1)), r2.trans (p2.trans (q2.trans (hpK1 idx hidx).2.1)), r3.trans (p3.trans (q3.trans (hpK1 idx hidx).2.2))⟩)
              (((hEnvRun.trans hpb2.envKept).trans hEnvIota).trans hEnvFin)
      | needIotaCert recTy ctorTy recArgBase majorIdx' rulePrefix'
          majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB' oPB' =>
        dsimp (config := { proj := false, zeta := false, zetaDelta := false, etaStruct := .none }) only
          [resolveIotaAfterMajor.match_6] at ht
        refine resolveIota_m8_needIotaCert_fs ht.symm ?_; rw [← ht]
        dsimp (config := { zeta := false, zetaDelta := false, etaStruct := .none }) only
        obtain ⟨hoAB', hoPB', hmajAB, haK3All, hneedLe', hrecABNat, hoABleRec, hrecAdd,
                hcpLe, hrpLe, hcpnf32, hsp3, _,
                RecTy, CtorTy, MajPrep, RhsApp, majArgs,
                hRecD, hCtorD, hMajD, hAppD, hRemD, hHeadD, hMajArgsD, hfvI, hIotaRed⟩ := hsr3
        have hProj3 : ProjStackDenotes st3.arena st3.wm projBase rootArgBase st3.wm.projSp oAB' curCtx := by
          have h0 := (hProj2.mono hext3).agree (by rw [hpSp3]; exact Nat.le_refl _)
            (by rw [hsp3, hmajAB, hpb2.argSpEq]; change oAB.toNat ≤ st1.wm.argSp.toNat + _; omega) (fun idx hidx => haK3 idx hidx) hpK3
          rw [hoAB']; rwa [← hpSp3] at h0
        have hCertStep := whnfResumeLoop_needIotaCert (dOk := fun d => w2.fvars.nextFVarId.toNat ≤ d) (doDelta := doDelta)
          ih rulePrefix' hpb2.inv' ((hpb2.activeExpr_iff _).mpr hActMid0) hext3 hst3 hep3 htl3 htc3 hmr3
          haC3 hpC3
          (fun idx hidx => haK3 idx (by omega))
          (fun idx hidx => hpK3 idx (by change idx < w2.wm.projSp.toNat; rw [hpb2.projSpEq]; change idx < st1.wm.projSp.toNat; omega))
          hEnvIota (fun _ hd => hd)
          ⟨hoPB', by rw [hoAB']; exact hoLo, by rw [hoAB']; exact hoABleRec,
           hrecAdd, by rw [hrecABNat, hmajAB]; have := hRecArgsD2.1; have := hRecArgsD2.2.2.1; omega,
           hcpLe, hrpLe, hcpnf32, hsp3, by rw [hpSp3, hpb2.projSpEq]; exact hpbLe,
           RecTy, CtorTy, MajPrep, RhsApp, recArgs.drop (majorIdx'.toNat + 1),
           recArgs.take (majorIdx'.toNat + 1), majArgs, curCtx,
           hRecD, hCtorD, hMajD, hAppD,
           by rw [List.length_take, Nat.min_eq_left hneedLe'],
           by rw [hoAB']; exact hRemD, hHeadD, hMajArgsD, hProj3,
           fun S hMidO => by
             have ⟨hIn, hWrap⟩ := hProj2.fVarsOrdered_iff_raw _ hMidO
             rw [← hext02.env_eq_get] at hIn
             have ⟨q1, q2, q3, q4, q5, q6⟩ := hfvI S hIn
             exact ⟨q1, q2, q3, q4, q5, hWrap _ q6⟩,
           fun lim caps d hd hlim hcomp hcs hC1 hP hIdx hC2 => by
             have hTakeEq : (recArgs.take (majorIdx'.toNat + 1)).take ctorParams.toNat = recArgs.take ctorParams.toNat := by
               rw [List.take_take, Nat.min_eq_left (by omega)]
             have hTakeMI : (recArgs.take (majorIdx'.toNat + 1)).take majorIdx'.toNat = recArgs.take majorIdx'.toNat := by
               rw [List.take_take, Nat.min_eq_left (by omega)]
             rw [hTakeEq] at hP; rw [hTakeMI] at hIdx hC2
             have hR := hIotaRed lim caps d hd hlim hcomp hcs hC1 hP hIdx hC2
             rw [hext02.env_eq_get] at hR
             exact hProj2.congr_redLE hR⟩
        exact WhnfResumePost.prepend_step' hw hpb2.inv' hActT hext02 hpb2.fvarSame
          hpb2.epEq hpb2.tlEq hpb2.tcEq (Nat.le_trans hmr1 hpb2.mrLe)
          (hpb2.argCapEq.trans haC1) (hpb2.projCapEq.trans hpC1)
          (fun idx hidx => (hpb2.argKept idx (by change idx.toNat < st1.wm.argSp.toNat; omega)).trans (haK1 idx hidx))
          (fun idx hidx => by
            have ⟨q1, q2, q3⟩ := hpb2.projKept idx (by change idx < st1.wm.projSp.toNat; omega)
            exact ⟨q1.trans (hpK1 idx hidx).1, q2.trans (hpK1 idx hidx).2.1, q3.trans (hpK1 idx hidx).2.2⟩)
          (hEnvRun.trans hpb2.envKept) hSubMid0 ((hpb2.activeExpr_iff _).mpr hActMid0)
          hStep02 hCertStep

theorem defEqKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w A B (defEqKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  delta defEqKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
    (fun _ => ⟨WorkerPostBase.refl hw, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun _ => ?_)
  refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hab => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp hab
    obtain rfl := hA.det hB
    exact ⟨WorkerPostBase.refl hw, fun _ _ _ _ _ _ => .refl⟩
  · have hPF1 := checkProofFastVisible_sound hw hA
    rcases hrPF1 : checkProofFastVisible w a with ⟨wF1, pf1⟩
    rw [hrPF1] at hPF1
    delta inferSpineWalkKhm.match_3; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbF1, haF1, hwmF1, hfvF1, hpf1Ok⟩ := hPF1
    have hPairF2 : ∃ wF2 pf2,
        (if pf1 = true then checkProofFastVisible wF1 b else (wF1, false)) = (wF2, pf2) ∧
        WorkerPostBase envAt wF1 wF2 ∧ wF2.arena = wF1.arena ∧ wF2.wm = wF1.wm ∧ wF2.fvars = wF1.fvars ∧
        (pf2 = true → pf1 = true ∧ ∀ lim : UInt32, wF2.maxReadLim.toNat ≤ lim.toNat →
          isProofFast (envAt lim).find? (renCanon wF1.fvars B) = true) := by
      cases pf1 with
      | false => exact ⟨wF1, false, rfl, WorkerPostBase.refl hpbF1.inv', rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
      | true =>
        have hPF2 := checkProofFastVisible_sound hpbF1.inv' (hB.mono hpbF1.arenaExt)
        rcases hrPF2 : checkProofFastVisible wF1 b with ⟨wF2, pf2⟩
        rw [hrPF2] at hPF2
        obtain ⟨hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPF2
        exact ⟨wF2, pf2, rfl, hpbF2, haF2, hwmF2, hfvF2, fun ht => ⟨rfl, hpf2Ok ht⟩⟩
    obtain ⟨wF2, pf2, hrPF2, hpbF2, haF2, hwmF2, hfvF2, hpf2Ok⟩ := hPairF2
    rw [hrPF2, prod_fst_mk_fs, prod_snd_mk_fs]
    have hpbF12 := hpbF1.trans hpbF2
    extract_lets key hit savedLim w0
    refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hpf2T => ?_) (fun _ => ?_)
    · obtain ⟨hpf1T, hpfB⟩ := hpf2Ok hpf2T
      refine ⟨hpbF12, fun _ lim caps hlim _ _ => ?_⟩
      rw [hfvF2, hfvF1]
      exact .proofFast (hpf1Ok hpf1T lim (Nat.le_trans hpbF2.mrLe hlim)) (hfvF1 ▸ hpfB lim hlim)
    · refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hHitT => ?_) (fun _ => ?_)
      · have ⟨hIsHit, hValAcc⟩ := (Bool.and_eq_true _ _).mp hHitT
        have hValEq : hit.val = acceptVerdict32 := (beqU32_eq_true _ _).mp hValAcc
        have ⟨hReqLe, cp, hcpComp, hEntry⟩ :=
          EpochMap64.getHit_sound hpbF12.inv'.defeqInv key wF2.taskLimit wF2.taskCaps hIsHit
        obtain ⟨x, y, X, Y, hKeyEq, hXD, hYD, _, _, hDe⟩ := hEntry hValEq
        have hKeyMask : key &&& keyMask63 = key := packDefEqKey_and_keyMask63 a b
        rw [hKeyMask] at hKeyEq
        have hCases := packDefEqKey_cases a b
        have hAF2 : ExprDenotes wF2.arena a A := hA.mono hpbF12.arenaExt
        have hBF2 : ExprDenotes wF2.arena b B := hB.mono hpbF12.arenaExt
        have hActAF2 : ActiveExpr wF2.fvars A := (hpbF12.activeExpr_iff A).mpr hActA
        have hActBF2 : ActiveExpr wF2.fvars B := (hpbF12.activeExpr_iff B).mpr hActB
        obtain ⟨hpbN, _, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hpbF12.inv' hReqLe
        refine ⟨hpbF12.trans hpbN, fun _ lim caps hlim hcomp hcs => ?_⟩
        rw [hfvN]
        have hlimR : hit.reqLim.toNat ≤ lim.toNat := Nat.le_trans hReqRec hlim
        have hcpC : capsCompatible cp caps = true := capsCompatible_trans hcpComp (hpbF12.tcEq ▸ hcomp)
        have hcsF2 : CapsSound wF2.arena.env envAt lim caps := hpbF12.arenaExt.env_eq_get ▸ hcs
        rcases hCases with hAB | hBA
        · have hPP : packPair30 a b = packPair30 x y := hAB.symm.trans hKeyEq
          obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hpbF12.inv'.arenaInv hAF2 hBF2 hXD hYD hPP
          exact hDe lim caps wF2.fvars.activeDepth.toNat hlimR hcpC hcsF2
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActAF2)
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActBF2)
        · have hPP : packPair30 b a = packPair30 x y := hBA.symm.trans hKeyEq
          obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hpbF12.inv'.arenaInv hBF2 hAF2 hXD hYD hPP
          exact .symm (hDe lim caps wF2.fvars.activeDepth.toNat hlimR hcpC hcsF2
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActBF2)
            (activeExpr_renCanon_ordered hpbF12.inv'.fvarValid hpbF12.inv'.fvarChain hActAF2))
      · refine ite_elim_fs (P := DefEqKhmPost envAt w A B)
          (fun _ => ⟨hpbF12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun _ => ?_)
        have hw0 : WorkerInv envAt w0 := hpbF12.inv'.withMaxReadLim (Nat.zero_le _)
        have hCore := ih.hDefEqCore w0 a b A B hw0 (hA.mono hpbF12.arenaExt) (hB.mono hpbF12.arenaExt)
          ((hpbF12.activeExpr_iff A).mpr hActA) ((hpbF12.activeExpr_iff B).mpr hActB)
        rcases hrCore : defEqCoreKhm fuel w0 a b with ⟨w1, verdict⟩
        rw [hrCore] at hCore
        delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
        obtain ⟨hpb1, hCoreOk⟩ := hCore
        have hMaxLe : (u32Max savedLim w1.maxReadLim).toNat ≤ w1.taskLimit.toNat :=
          u32Max_le_fs (hpb1.tlEq.symm ▸ hpbF12.inv'.readLimLe) hpb1.inv'.readLimLe
        refine ite_elim_fs (P := DefEqKhmPost envAt w A B) (fun hAcc => ?_) (fun _ => ?_)
        · have hAccEq : verdict = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
          extract_lets subReq
          let w2 := w1.insertDefEqC key acceptVerdict32 subReq savedLim
          have hEntry : DefEqCacheEntry envAt w1.arena w1.fvars (key &&& keyMask63) acceptVerdict32 subReq w1.taskCaps := by
            intro _
            rw [packDefEqKey_and_keyMask63 a b]
            have hActA1 : ActiveExpr w1.fvars A := (hpb1.activeExpr_iff A).mpr ((hpbF12.activeExpr_iff A).mpr hActA)
            have hActB1 : ActiveExpr w1.fvars B := (hpb1.activeExpr_iff B).mpr ((hpbF12.activeExpr_iff B).mpr hActB)
            have hOrdA1 := activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain hActA1
            have hOrdB1 := activeExpr_renCanon_ordered hpb1.inv'.fvarValid hpb1.inv'.fvarChain hActB1
            rcases packDefEqKey_cases a b with hAB | hBA
            · refine ⟨a, b, A, B, hAB, hA.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      hB.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      activeExpr_in_session hpb1.inv'.fvarValid hActA1,
                      activeExpr_in_session hpb1.inv'.fvarValid hActB1,
                      fun lim c d hlim hcomp hcs hOrdAD hOrdBD => ?_⟩
              have hDE1 := hCoreOk hAccEq lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
              exact khmDefEq_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
                (Nat.min_le_right d _) (Nat.min_le_left d _)
                (fVarsOrdered_min hOrdAD hOrdA1) (fVarsOrdered_min hOrdBD hOrdB1) hDE1
            · refine ⟨b, a, B, A, hBA, hB.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      hA.mono (hpbF12.arenaExt.trans hpb1.arenaExt),
                      activeExpr_in_session hpb1.inv'.fvarValid hActB1,
                      activeExpr_in_session hpb1.inv'.fvarValid hActA1,
                      fun lim c d hlim hcomp hcs hOrdBD hOrdAD => ?_⟩
              have hDE1 := hCoreOk hAccEq lim c hlim (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
              exact .symm (khmDefEq_lower_lift (EnvExt.refl _) (hw.envSim.storeClosed lim)
                (Nat.min_le_right d _) (Nat.min_le_left d _)
                (fVarsOrdered_min hOrdAD hOrdA1) (fVarsOrdered_min hOrdBD hOrdB1) hDE1)
          have hw2Inv : WorkerInv envAt w2 :=
            ⟨hpb1.inv'.epNe0, hpb1.inv'.arenaInv, hpb1.inv'.wmWF, hpb1.inv'.fvarValid, hpb1.inv'.fvarChain,
             hpb1.inv'.fvarEntries, hpb1.inv'.whnfCoreInv, hpb1.inv'.whnfInv,
             hpb1.inv'.rawWhnfInv, hpb1.inv'.deltaInv, hpb1.inv'.instInv,
             hpb1.inv'.inferInv, hpb1.inv'.inferIOInv, EpochMap64.insert_inv hpb1.inv'.defeqInv hEntry,
             hpb1.inv'.lvlCacheInv, hpb1.inv'.envSim, hpb1.inv'.capsSound, hMaxLe⟩
          have hpb02 : WorkerPostBase envAt wF2 w2 :=
            ⟨hpb1.arenaExt, hw2Inv, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
             (u32Max_spec_fs savedLim subReq).1, hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
             hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩
          refine ⟨hpbF12.trans hpb02, fun _ lim caps hlim hcomp hcs => ?_⟩
          exact hCoreOk hAccEq lim caps (Nat.le_trans (u32Max_spec_fs savedLim subReq).2.1 hlim)
            (hpbF12.tcEq ▸ hcomp) (hpbF12.arenaExt.env_eq_get ▸ hcs)
        · extract_lets doIns
          dsimp only [ConIxWorker.insertDefEqFailC]
          let dfc1 := if doIns = true then w1.defeqFailC.insertSession key (1 : UInt32) w1.taskEpoch else w1.defeqFailC
          have hwF : WorkerInv envAt { w1 with defeqFailC := dfc1, maxReadLim := u32Max savedLim w1.maxReadLim } :=
            hpb1.inv'.withDefeqFailC hMaxLe
          have hpb0F : WorkerPostBase envAt wF2 { w1 with defeqFailC := dfc1, maxReadLim := u32Max savedLim w1.maxReadLim } :=
            ⟨hpb1.arenaExt, hwF, hpb1.fvarSame, hpb1.epEq, hpb1.tlEq, hpb1.tcEq,
             (u32Max_spec_fs savedLim w1.maxReadLim).1, hpb1.argSpEq, hpb1.argCapEq, hpb1.argKept,
             hpb1.projSpEq, hpb1.projCapEq, hpb1.projKept, hpb1.envKept⟩
          exact ⟨hpbF12.trans hpb0F, fun h => absurd h acceptVerdict_ne_fallback_fs⟩

theorem tryFunEtaKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (lamId other : ExprId)
      (Ty1 Body1 B : Expr .anon) (mb1 : BinderMeta),
      WorkerInv envAt w →
      ExprDenotes w.arena lamId (.lam Ty1 Body1 mb1) →
      ExprDenotes w.arena other B →
      ActiveExpr w.fvars (.lam Ty1 Body1 mb1) → ActiveExpr w.fvars B →
      DefEqKhmPost envAt w (.lam Ty1 Body1 mb1) B (tryFunEtaKhm (fuel + 1) w lamId other) := by
  intro w lamId other Ty1 Body1 B mb1 hw hLam hB hActLam hActB
  obtain ⟨rest, _, _, _, _, _, _, hEq, _, _, _, _, _, _, _, _, _, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) lamId) other]
  delta tryFunEtaKhm._f
  conv => arg 5; fun; whnf
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  cases hLam with
  | @lam _ _ _ _ _ _ _ ha0 ha1 hTy1D hBody1D =>
    extract_lets ty1 body1 pw1
    have hTy1D' : ExprDenotes w.arena ty1 Ty1 := by dsimp only [ty1]; rw [ha0]; exact hTy1D
    have hBody1D' : ExprDenotes w.arena body1 Body1 := by dsimp only [body1]; rw [ha1]; exact hBody1D
    have hActTy1 : ActiveExpr w.fvars Ty1 := hActLam.1
    have hActBody1 : ActiveExpr w.fvars Body1 := hActLam.2
    have hIB := ih.hInfer true w other B hw hB hActB
    rcases hrIB : inferKhm fuel true w other with ⟨w1, tb⟩
    rw [hrIB] at hIB
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hIBOk⟩ := hIB
    refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
      (fun _ => ⟨hpb1, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hns1 => ?_)
    obtain ⟨Tb, hTbD, _, _, hActTb, hInfB⟩ := hIBOk hns1
    have hWT := ih.hWhnf true w1 tb Tb hpb1.inv' hTbD hActTb
    rcases hrWT : whnfKhm fuel true w1 tb with ⟨w2, wtb⟩
    rw [hrWT] at hWT
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hWTOk⟩ := hWT
    have hpb12 := hpb1.trans hpb2
    refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
      (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hchk2 => ?_)
    have ⟨hns2, hneF⟩ := Bool.or_eq_false_iff.mp hchk2
    have htagF : w2.arena.exprTag wtb = etagForallE := by
      cases hb : (w2.arena.exprTag wtb == etagForallE) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (w2.arena.exprTag wtb != etagForallE) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hneF; exact Bool.noConfusion hneF
    obtain ⟨Wtb, hWtbD, _, _, hActWtb, hRedWtb⟩ := hWTOk hns2
    cases hWtbD with
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htagF] at ht; exact absurd ht (by decide)
    | @forallE _ _ _ Ty2 Cod2 _ _ ha20 _ hTy2D _ =>
      extract_lets ty2 pw2
      have hTy2D' : ExprDenotes w2.arena ty2 Ty2 := by dsimp only [ty2]; rw [ha20]; exact hTy2D
      refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
        (fun _ => ⟨hpb12, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hpwChk => ?_)
      have ⟨_, hpwNe⟩ := Bool.or_eq_false_iff.mp hpwChk
      have hpwEq : pw1 = pw2 := by
        cases hb : (pw1 == pw2) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (pw1 != pw2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hpwNe; exact Bool.noConfusion hpwNe
      have hDEdom := ih.hDefEq w2 ty2 ty1 Ty2 Ty1 hpb2.inv' hTy2D' (hTy1D'.mono hpb12.arenaExt)
        hActWtb.1 ((hpb12.activeExpr_iff Ty1).mpr hActTy1)
      rcases hrDom : defEqKhm fuel w2 ty2 ty1 with ⟨w3, okDom⟩
      rw [hrDom] at hDEdom
      delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
      obtain ⟨hpb3, hDEdomOk⟩ := hDEdom
      have hpb13 := hpb12.trans hpb3
      refine ite_elim_fs (P := DefEqKhmPost envAt w (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) B)
        (fun _ => ⟨hpb13, fun h => absurd h acceptVerdict_ne_fallback_fs⟩) (fun hokDom => ?_)
      have hokDomT : okDom = acceptVerdict32 := by
        cases hb : (okDom == acceptVerdict32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (okDom != acceptVerdict32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hokDom; exact Bool.noConfusion hokDom
      rw [withOpenBinderEta_eq_fs]
      have hOpen := openBinder_spec (isPrf := false) hpb3.inv'.arenaInv hpb3.inv'.fvarValid
        hpb3.inv'.fvarChain hpb3.inv'.fvarEntries (hTy1D'.mono hpb13.arenaExt) (fun h => Bool.noConfusion h)
      rcases hrOp : w3.fvars.openBinder w3.arena ty1 w3.curEpoch false with ⟨fv1, openRes⟩
      rw [hrOp] at hOpen
      dsimp (config := { zeta := false }) only
      obtain ⟨hextOp, hiOp, hfvExtOp, hsvOp, hacOp, hentOp, hFailOp, hOkOp⟩ := hOpen
      cases hSensOp : isSentinel32 openRes.fvarExpr with
      | true =>
        rw [ite_true_fs]; dsimp (config := { zeta := false }) only; rw [isSentinel32_fallback_fs, ite_true_fs]
        have hfvEq := hFailOp hSensOp
        have hpbOp : WorkerPostBase envAt w3 { w3 with arena := openRes.arena, fvars := fv1 } :=
          ⟨hextOp, (hpb3.inv'.withArena hextOp hiOp).withFVars hfvExtOp hsvOp hacOp hentOp,
           hfvEq ▸ FVarSameActive.refl _, rfl, rfl, rfl, Nat.le_refl _,
           rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, WmEnvKept.refl _⟩
        exact ⟨hpb13.trans hpbOp, fun h => absurd h acceptVerdict_ne_fallback_fs⟩
      | false =>
        rw [ite_false_fs]
        obtain ⟨hadOp, hstkOldOp, hstkTopOp, _, _, hltOp, hcdOp, hfvExprD, hsaClose⟩ := hOkOp hSensOp
        have hiB1 := wmInst1_sound 1024 openRes.arena w3.wm body1 openRes.fvarExpr w3.curEpoch
          hiOp hpb3.inv'.wmWF ((hBody1D'.mono hpb13.arenaExt).mono hextOp) hfvExprD (by decide)
        rcases hriB1 : wmInst1 1024 openRes.arena w3.wm body1 openRes.fvarExpr w3.curEpoch with ⟨ar1, wm1, b1Open⟩
        rw [hriB1] at hiB1
        dsimp (config := { zeta := false }) only
        obtain ⟨hextB1, hiA1, hwm1, haS1, haSp1, haC1, heSp1, heC1, heK1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hB1Ok⟩ := hiB1
        have hPairApp : ∃ ar2 appOther,
            (if isSentinel32 b1Open = true then (ar1, fallbackSentinel32) else ar1.mkApp other openRes.fvarExpr w3.curEpoch) = (ar2, appOther) ∧
            ArenaExt ar1 ar2 ∧ ArenaInv ar2 ∧
            (isSentinel32 appOther = false → isSentinel32 b1Open = false ∧
              ExprDenotes ar2 appOther (.app B (.fvar openRes.fvarId.toNat Ty1))) := by
          cases hsb : isSentinel32 b1Open with
          | true => exact ⟨ar1, fallbackSentinel32, rfl, ArenaExt.refl _, hiA1, fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
          | false =>
            rw [ite_false_fs]
            have hmk := mkApp_spec ar1 other openRes.fvarExpr w3.curEpoch hiA1
              ((hB.mono hpb13.arenaExt).mono (hextOp.trans hextB1)) (hfvExprD.mono hextB1)
            rcases hrmk : ar1.mkApp other openRes.fvarExpr w3.curEpoch with ⟨ar2, appOther⟩
            rw [hrmk] at hmk
            obtain ⟨hext2, hi2, hAppOk⟩ := hmk
            exact ⟨ar2, appOther, rfl, hext2, hi2, fun hns => ⟨rfl, hAppOk hns⟩⟩
        obtain ⟨ar2, appOther, hrApp, hextA2, hiA2, hAppOk⟩ := hPairApp
        rw [hrApp]; dsimp (config := { zeta := false }) only
        have hext32 : ArenaExt w3.arena ar2 := (hextOp.trans hextB1).trans hextA2
        have ⟨hsvCl, hacCl, hentCl, hfvCl⟩ := closeBinder_spec hsvOp hacOp (hentOp.mono (hextB1.trans hextA2))
        cases hnsApp : isSentinel32 appOther with
        | true =>
          rw [ite_true_fs]; dsimp (config := { zeta := false }) only; rw [isSentinel32_fallback_fs, ite_true_fs]
          have hwFail : WorkerInv envAt { w3 with arena := ar2, wm := wm1, fvars := fv1.closeBinder } :=
            (hpb3.inv'.withArenaWm hext32 hiA2 hwm1).withFVars (hfvExtOp.trans hfvCl) hsvCl hacCl hentCl
          exact ⟨hpb13.trans ⟨hext32, hwFail, hsaClose, rfl, rfl, rfl, Nat.le_refl _,
                   haSp1, haC1, fun _ _ => by unfold WmArea.argAt; rw [haS1], hpSp1, hpC1,
                   fun _ _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, ⟨heSp1, heC1, heK1⟩⟩,
                 fun h => absurd h acceptVerdict_ne_fallback_fs⟩
        | false =>
          rw [ite_false_fs]; dsimp (config := { zeta := false }) only; rw [hnsApp, ite_false_fs]
          obtain ⟨hnsB1, hAppD⟩ := hAppOk hnsApp
          have hB1D := (hB1Ok hnsB1).mono hextA2
          let wOp := { w3 with arena := ar2, wm := wm1, fvars := fv1 }
          have hwOp : WorkerInv envAt wOp :=
            (hpb3.inv'.withArenaWm hext32 hiA2 hwm1).withFVars hfvExtOp hsvOp hacOp (hentOp.mono (hextB1.trans hextA2))
          have hZetaB1 : zeta (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) =
              (zeta Body1).instantiate1 (.fvar openRes.fvarId.toNat (zeta Ty1)) 0 :=
            wmInst1_zeta_eq hiOp ((hBody1D'.mono hpb13.arenaExt).mono hextOp) hfvExprD (by rw [hriB1]; exact hnsB1)
          have ⟨hActB1Op, hRCB1Op⟩ := renCanon_open_binder hpb3.inv'.fvarValid hsvOp hpb3.inv'.fvarChain hacOp
            hfvExtOp hadOp hstkOldOp hstkTopOp hltOp hcdOp
            ((hpb13.activeExpr_iff Ty1).mpr hActTy1) ((hpb13.activeExpr_iff Body1).mpr hActBody1)
          have hActSub : ∀ u, ActiveSet w3.fvars u → ActiveSet fv1 u := by
            rintro u ⟨m, hm, rfl⟩; exact ⟨m, by omega, by rw [hstkOldOp m hm]⟩
          have hActFv : ActiveExpr fv1 (.fvar openRes.fvarId.toNat Ty1) :=
            ⟨⟨w3.fvars.activeDepth.toNat, by omega, by rw [hstkTopOp]⟩,
             fVarsOrdered_mono (fun u hu => ⟨hActSub u hu, hltOp u hu⟩) ((hpb13.activeExpr_iff Ty1).mpr hActTy1)⟩
          have hActAppOp : ActiveExpr fv1 (.app B (.fvar openRes.fvarId.toNat Ty1)) :=
            ⟨fVarsOrdered_mono hActSub ((hpb13.activeExpr_iff B).mpr hActB), hActFv⟩
          have hDEbody := ih.hDefEq wOp b1Open appOther
            (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) (.app B (.fvar openRes.fvarId.toNat Ty1))
            hwOp hB1D hAppD hActB1Op hActAppOp
          rcases hrBody : defEqKhm fuel wOp b1Open appOther with ⟨w4, okBody⟩
          rw [hrBody] at hDEbody
          rw [prod_fst_mk_fs, prod_snd_mk_fs]
          obtain ⟨hpb4, hDEbodyOk⟩ := hDEbody
          have ⟨hsvCl4, hacCl4, hentCl4, hfvCl4⟩ := closeBinder_spec hpb4.inv'.fvarValid hpb4.inv'.fvarChain hpb4.inv'.fvarEntries
          have hsaClose4 : FVarSameActive w3.fvars w4.fvars.closeBinder := by
            have h1 : FVarSameActive fv1.closeBinder w4.fvars.closeBinder := by
              obtain ⟨hext4, had4, hstk4⟩ := hpb4.fvarSame
              unfold ScopedFVarTable.closeBinder
              have hne1 : (fv1.activeDepth == (0 : UInt32)) = false := by
                cases hb : (fv1.activeDepth == (0 : UInt32)) with
                | false => rfl
                | true =>
                  have h0 : (0 : UInt32).toNat = 0 := rfl
                  have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); omega
              have hne4 : (w4.fvars.activeDepth == (0 : UInt32)) = false := by rw [had4]; exact hne1
              rw [hne1, hne4, ite_false_fs, ite_false_fs]
              refine ⟨⟨hext4.maxFVars_eq, hext4.activeCap_eq, hext4.nextFVar_le, hext4.parent_agree⟩,
                      by dsimp only; rw [had4], fun m hm => ?_⟩
              have h1n : (1 : UInt32).toNat = 1 := rfl
              have hsub : (fv1.activeDepth - (1 : UInt32)).toNat = w3.fvars.activeDepth.toNat := by
                rw [u32_sub_toNat_fs (by show 1 ≤ fv1.activeDepth.toNat; omega), hadOp]; omega
              have hm' : m < wOp.fvars.activeDepth.toNat := by
                change m < (fv1.activeDepth - (1 : UInt32)).toNat at hm
                change m < fv1.activeDepth.toNat; omega
              exact hstk4 m hm'
            exact hsaClose.trans h1
          have hpb34 : WorkerPostBase envAt w3 { w4 with fvars := w4.fvars.closeBinder } :=
            ⟨hext32.trans hpb4.arenaExt, hpb4.inv'.withFVars hfvCl4 hsvCl4 hacCl4 hentCl4, hsaClose4,
             hpb4.epEq, hpb4.tlEq, hpb4.tcEq, hpb4.mrLe,
             hpb4.argSpEq.trans haSp1, hpb4.argCapEq.trans haC1,
             fun idx hidx => (hpb4.argKept idx (by change idx.toNat < wm1.argSp.toNat; rw [haSp1]; exact hidx)).trans
               (by unfold WmArea.argAt; rw [haS1]),
             hpb4.projSpEq.trans hpSp1, hpb4.projCapEq.trans hpC1,
             fun idx hidx => by
               have ⟨p1, p2, p3⟩ := hpb4.projKept idx (by change idx < wm1.projSp.toNat; rw [hpSp1]; exact hidx)
               rw [p1, p2, p3]; change wm1.projStruct.getD idx 0 = _ ∧ _ ∧ _
               rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
             WmEnvKept.trans ⟨heSp1, heC1, heK1⟩ hpb4.envKept⟩
          refine ⟨hpb13.trans hpb34, fun haccBody lim caps hlim hcomp hcs => ?_⟩
          have hlim3 : w3.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb4.mrLe hlim
          have hlim2 : w2.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb3.mrLe hlim3
          have hlim1 : w1.maxReadLim.toNat ≤ lim.toNat := Nat.le_trans hpb2.mrLe hlim2
          obtain ⟨Kb, hInfKb, hKbLE⟩ := hInfB lim caps hlim1 hcomp hcs
          obtain ⟨W0, hRedW0, hW0LE⟩ := hRedWtb lim caps hlim2 (hpb1.tcEq ▸ hcomp) (hpb1.arenaExt.env_eq_get ▸ hcs)
          have hDEdom3 := hDEdomOk hokDomT lim caps hlim3 (hpb12.tcEq ▸ hcomp) (hpb12.arenaExt.env_eq_get ▸ hcs)
          have hDEbod4 := hDEbodyOk haccBody lim caps hlim (hpb13.tcEq ▸ hcomp) ((hpb13.arenaExt.trans hext32).env_eq_get ▸ hcs)
          rw [hpb2.renCanon_eq hpb1.inv' hActTb] at hRedW0
          obtain ⟨W1, hW1LE2, hRedW1⟩ := khmRed_levelEquiv (hw.envSim.storeNoLetE lim) hRedW0 hKbLE.symm
          have hW1F : LevelEquivExpr W1 (.forallE (renCanon w2.fvars Ty2) (renCanon w2.fvars Cod2) { pw := decodePwCode8 (w2.arena.exprPwCode wtb) }) :=
            hW1LE2.symm.trans hW0LE
          cases hW1F with
          | @forallE Ty2' Cod2' _ _ _ hTy2LE _ =>
            rw [hpb3.renCanon_eq hpb2.inv' hActWtb.1] at hDEdom3
            have hDEdom' : KhmDefEq (envAt lim) w3.fvars.activeDepth.toNat Ty2' (renCanon w3.fvars Ty1) :=
              khmDefEq_levelEquiv (hw.envSim.storeNoLetE lim) hDEdom3 hTy2LE.symm (noLetE_levelEquiv_refl (renCanon_noLetE _ _))
            have hrcB4 : renCanon w4.fvars (.app B (.fvar openRes.fvarId.toNat Ty1)) =
                .app (renCanon w3.fvars B) (.fvar w3.fvars.activeDepth.toNat (renCanon w3.fvars Ty1)) := by
              rw [hpb4.renCanon_eq hwOp hActAppOp]
              have hrcB3 : renCanon fv1 B = renCanon w3.fvars B :=
                renCanon_ext hpb3.inv'.fvarValid hsvOp hfvExtOp (activeExpr_in_session hpb3.inv'.fvarValid ((hpb13.activeExpr_iff B).mpr hActB))
              have hrcT3 : renCanon fv1 Ty1 = renCanon w3.fvars Ty1 :=
                renCanon_ext hpb3.inv'.fvarValid hsvOp hfvExtOp (activeExpr_in_session hpb3.inv'.fvarValid ((hpb13.activeExpr_iff Ty1).mpr hActTy1))
              show Expr.app (renCanon fv1 B) (.fvar (canonDepth fv1 openRes.fvarId.toNat) (renCanon fv1 Ty1)) = _
              rw [hrcB3, hrcT3, hcdOp]
            have hrcBod4 : renCanon w4.fvars (Body1.instantiate1 (.fvar openRes.fvarId.toNat Ty1) 0) =
                (renCanon w3.fvars Body1).instantiate1 (.fvar w3.fvars.activeDepth.toNat (renCanon w3.fvars Ty1)) 0 := by
              rw [hpb4.renCanon_eq hwOp hActB1Op]; exact hRCB1Op hZetaB1
            rw [hpb4.activeDepth_eq, hadOp, hrcBod4, hrcB4] at hDEbod4
            have hpwMeta : ({ pw := decodePwCode8 (w.arena.exprPwCode lamId) } : BinderMeta).pw =
                ({ pw := decodePwCode8 (w2.arena.exprPwCode wtb) } : BinderMeta).pw := by
              dsimp only [pw1, pw2] at hpwEq; simp only [hpwEq]
            have hdCl : w4.fvars.closeBinder.activeDepth = w3.fvars.activeDepth := hsaClose4.activeDepth_eq
            have hrcLam : renCanon w4.fvars.closeBinder (.lam Ty1 Body1 { pw := decodePwCode8 (w.arena.exprPwCode lamId) }) =
                .lam (renCanon w3.fvars Ty1) (renCanon w3.fvars Body1) { pw := decodePwCode8 (w.arena.exprPwCode lamId) } :=
              renCanon_sameActive hpb3.inv'.fvarValid (hpb4.epEq ▸ hsvCl4) hsaClose4 ((hpb13.activeExpr_iff _).mpr hActLam)
            have hrcBCl : renCanon w4.fvars.closeBinder B = renCanon w3.fvars B :=
              renCanon_sameActive hpb3.inv'.fvarValid (hpb4.epEq ▸ hsvCl4) hsaClose4 ((hpb13.activeExpr_iff B).mpr hActB)
            change KhmDefEq (envAt lim) w4.fvars.closeBinder.activeDepth.toNat
              (renCanon w4.fvars.closeBinder _) (renCanon w4.fvars.closeBinder B)
            rw [hdCl, hrcLam, hrcBCl]
            have hInfKb3 : KhmInfer (envAt lim) .io w3.fvars.activeDepth.toNat (renCanon w3.fvars B) Kb := by
              rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' ((hpb1.activeExpr_iff B).mpr hActB)]
              exact hInfKb
            have hRedW13 : KhmRed (envAt lim) w3.fvars.activeDepth.toNat Kb
                (.forallE Ty2' Cod2' { pw := decodePwCode8 (w2.arena.exprPwCode wtb) }) := by
              rw [hpb3.activeDepth_eq]; exact hRedW1
            exact .eta hInfKb3 hRedW13 hDEdom' hDEbod4 hpwMeta

private theorem defEqLazyDeltaKhm_stopPost_fs {envAt : UInt32 → Env .anon}
    {w wX : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B)
    (hpbX : WorkerPostBase envAt w wX) :
    DefEqLazyDeltaPost envAt w A B (wX, a, b, false) :=
  ⟨hpbX, A, B, hA.mono hpbX.arenaExt, hB.mono hpbX.arenaExt,
   fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, (hpbX.activeExpr_iff A).mpr hActA,
   fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, (hpbX.activeExpr_iff B).mpr hActB,
   fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
   fun h => Bool.noConfusion h⟩

private theorem defEqLazyDeltaKhm_unfoldBoth_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {w wStart : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hw : WorkerInv envAt w) (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B)
    (hpbS : WorkerPostBase envAt w wStart) :
    DefEqLazyDeltaPost envAt w A B
      (whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce wStart a) fun w1 a' =>
        whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce w1 b) fun w2 b' =>
          if (a' == notFound32 || b' == notFound32 || isSentinel32 a' || isSentinel32 b') = true then
            (w2, a, b, false)
          else
            whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (whnfKhm fuel false w2 a') fun w3 aW =>
              whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                (if isSentinel32 aW = true then (w3, fallbackSentinel32) else whnfKhm fuel false w3 b') fun w4 bW =>
                if isSentinel32 bW = true then (w4, a, b, false)
                else
                  whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                    (defEqKhm fuel w4 aW bW) fun wR okR =>
                    (wR, aW, bW, beqU32 okR acceptVerdict32)) := by
  have hUa := unfoldHeadOnce_sound hpbS.inv' (hA.mono hpbS.arenaExt) ((hpbS.activeExpr_iff A).mpr hActA)
  rcases hrUa : unfoldHeadOnce wStart a with ⟨w1, a'⟩
  rw [hrUa] at hUa
  delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
  obtain ⟨hpb1, hUaOk⟩ := hUa
  have hpbS1 := hpbS.trans hpb1
  have hUb := unfoldHeadOnce_sound hpb1.inv' (hB.mono hpbS1.arenaExt) ((hpbS1.activeExpr_iff B).mpr hActB)
  rcases hrUb : unfoldHeadOnce w1 b with ⟨w2, b'⟩
  rw [hrUb] at hUb
  rw [prod_fst_mk_fs, prod_snd_mk_fs]
  obtain ⟨hpb2, hUbOk⟩ := hUb
  have hpbS2 := hpbS1.trans hpb2
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
    (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbS2) (fun hchk => ?_)
  have ⟨hc123, hnsB'⟩ := Bool.or_eq_false_iff.mp hchk
  have ⟨hc12, hnsA'⟩ := Bool.or_eq_false_iff.mp hc123
  have ⟨hneA, hneB⟩ := Bool.or_eq_false_iff.mp hc12
  have hneA' : a' ≠ notFound32 := fun h => by
    subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneA)
  have hneB' : b' ≠ notFound32 := fun h => by
    subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneB)
  obtain ⟨A', hA'D, hSubA1, hSelfA1, hActA1, hRedA1⟩ := hUaOk hneA' hnsA'
  obtain ⟨B', hB'D, hSubB1, hSelfB1, hActB1, hRedB1⟩ := hUbOk hneB' hnsB'
  have hWa := ih.hWhnf false w2 a' A' hpb2.inv' (hA'D.mono hpb2.arenaExt) ((hpb2.activeExpr_iff A').mpr hActA1)
  rcases hrWa : whnfKhm fuel false w2 a' with ⟨w3, aW⟩
  rw [hrWa] at hWa
  rw [prod_casesOn_mk_fs]
  obtain ⟨hpb3, hWaOk⟩ := hWa
  have hpbS3 := hpbS2.trans hpb3
  have hPairWb : ∃ w4 bW,
      (if isSentinel32 aW = true then (w3, fallbackSentinel32) else whnfKhm fuel false w3 b') = (w4, bW) ∧
      WorkerPostBase envAt w3 w4 ∧
      (isSentinel32 bW = false → isSentinel32 aW = false ∧
        ∃ BW, ExprDenotes w4.arena bW BW ∧ FVarsSub BW B' ∧
          FVarsSelfOrdered BW ∧ ActiveExpr w4.fvars BW ∧
          ∀ lim caps, w4.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible w3.taskCaps caps = true → CapsSound w3.arena.env envAt lim caps →
            KhmRedLE_C (envAt lim) w4.fvars.activeDepth.toNat (renCanon w4.fvars B') (renCanon w4.fvars BW)) := by
    cases hsaW : isSentinel32 aW with
    | true => exact ⟨w3, fallbackSentinel32, rfl, WorkerPostBase.refl hpb3.inv', fun h => by rw [isSentinel32_fallback_fs] at h; exact Bool.noConfusion h⟩
    | false =>
      rw [ite_false_fs]
      have hWb := ih.hWhnf false w3 b' B' hpb3.inv' (hB'D.mono hpb3.arenaExt) ((hpb3.activeExpr_iff B').mpr hActB1)
      rcases hrWb : whnfKhm fuel false w3 b' with ⟨w4, bW⟩
      rw [hrWb] at hWb
      obtain ⟨hpb4, hWbOk⟩ := hWb
      exact ⟨w4, bW, rfl, hpb4, fun hns => ⟨rfl, hWbOk hns⟩⟩
  obtain ⟨w4, bW, hrWb, hpb4, hWbOk⟩ := hPairWb
  rw [hrWb]; delta whnfResumeLoop.match_6; rw [prod_fst_mk_fs, prod_snd_mk_fs]
  have hpbS4 := hpbS3.trans hpb4
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
    (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbS4) (fun hnsBW => ?_)
  obtain ⟨hnsAW, BW, hBWD, hSubB2, hSelfB2, hActB2, hRedB2⟩ := hWbOk hnsBW
  obtain ⟨AW, hAWD, hSubA2, hSelfA2, hActA2, hRedA2⟩ := hWaOk hnsAW
  have hDE := ih.hDefEq w4 aW bW AW BW hpb4.inv' (hAWD.mono hpb4.arenaExt) hBWD
    ((hpb4.activeExpr_iff AW).mpr hActA2) hActB2
  rcases hrDE : defEqKhm fuel w4 aW bW with ⟨wR, okR⟩
  rw [hrDE] at hDE; rw [prod_casesOn_mk_fs]
  obtain ⟨hpbR, hDEOk⟩ := hDE
  have hpbSR := hpbS4.trans hpbR
  have hRedA_all : ∀ lim caps, wR.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wR.fvars.activeDepth.toNat (renCanon wR.fvars A) (renCanon wR.fvars AW) := by
    intro lim caps hlim hcomp hcs
    have h1 := hRedA1 lim (Nat.le_trans hpb2.mrLe (Nat.le_trans hpb3.mrLe (Nat.le_trans hpb4.mrLe (Nat.le_trans hpbR.mrLe hlim))))
    have h2 := hRedA2 lim caps (Nat.le_trans (Nat.le_trans hpb4.mrLe hpbR.mrLe) hlim)
      (hpbS2.tcEq ▸ hcomp) (hpbS2.arenaExt.env_eq_get ▸ hcs)
    have hpb1R := (hpb2.trans hpb3).trans (hpb4.trans hpbR)
    have hpb3R := hpb4.trans hpbR
    rw [hpb1R.activeDepth_eq, hpb1R.renCanon_eq hpb1.inv' ((hpbS1.activeExpr_iff A).mpr hActA),
        hpb3R.renCanon_eq hpb3.inv' hActA2]
    rw [(hpb2.trans hpb3).activeDepth_eq, (hpb2.trans hpb3).renCanon_eq hpb1.inv' hActA1] at h2
    exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
  have hRedB_all : ∀ lim caps, wR.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
      KhmRedLE_C (envAt lim) wR.fvars.activeDepth.toNat (renCanon wR.fvars B) (renCanon wR.fvars BW) := by
    intro lim caps hlim hcomp hcs
    have h1 := hRedB1 lim (Nat.le_trans hpb3.mrLe (Nat.le_trans hpb4.mrLe (Nat.le_trans hpbR.mrLe hlim)))
    have h2 := hRedB2 lim caps (Nat.le_trans hpbR.mrLe hlim)
      (hpbS3.tcEq ▸ hcomp) (hpbS3.arenaExt.env_eq_get ▸ hcs)
    have hpb2R := (hpb3.trans hpb4).trans hpbR
    rw [hpb2R.activeDepth_eq, hpb2R.renCanon_eq hpb2.inv' ((hpbS2.activeExpr_iff B).mpr hActB),
        hpbR.renCanon_eq hpb4.inv' hActB2]
    rw [(hpb3.trans hpb4).activeDepth_eq, (hpb3.trans hpb4).renCanon_eq hpb2.inv' hActB1] at h2
    exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
  refine ⟨hpbSR, AW, BW, (hAWD.mono hpb4.arenaExt).mono hpbR.arenaExt, hBWD.mono hpbR.arenaExt,
          fVarsSub_trans hSubA2 hSubA1, hSelfA2, (hpbR.activeExpr_iff AW).mpr ((hpb4.activeExpr_iff AW).mpr hActA2),
          fVarsSub_trans hSubB2 hSubB1, hSelfB2, (hpbR.activeExpr_iff BW).mpr hActB2,
          fun lim caps hlim hcomp hcs => ⟨hRedA_all lim caps hlim hcomp hcs, hRedB_all lim caps hlim hcomp hcs⟩,
          fun hm lim caps hlim hcomp hcs => ?_⟩
  have hDE' := hDEOk ((beqU32_eq_true _ _).mp hm) lim caps hlim (hpbS4.tcEq ▸ hcomp) (hpbS4.arenaExt.env_eq_get ▸ hcs)
  exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs)
    (khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hDE' (renCanon_noLetE _ _))
    (renCanon_noLetE _ _)

private theorem defEqLazyDeltaKhm_branchL_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {w : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hw : WorkerInv envAt w) (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B) :
    DefEqLazyDeltaPost envAt w A B
      (whnfResumeLoop.match_8 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
        (if hasProjHead w.arena b = true then
          whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × Bool) (whnfKhm fuel true w b) fun wB b1 =>
            if (!isSentinel32 b1 && !projHeadUnchanged wB.arena b b1) = true then (wB, b1, true)
            else (wB, b, false)
         else (w, b, false))
        fun wP bP projProg =>
          if projProg = true then
            whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
              (defEqKhm fuel wP a bP) fun wR okR =>
              (wR, a, bP, beqU32 okR acceptVerdict32)
          else
            whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce wP a) fun w1 a' =>
              if (a' == notFound32 || isSentinel32 a') = true then (w1, a, b, false)
              else
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (whnfKhm fuel false w1 a') fun w2 aW =>
                  if isSentinel32 aW = true then (w2, a, b, false)
                  else
                    whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                      (defEqKhm fuel w2 aW b) fun wR okR =>
                      (wR, aW, b, beqU32 okR acceptVerdict32)) := by
  have hProjB : ∃ wP bP projProg,
      (if hasProjHead w.arena b = true then
         whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × Bool) (whnfKhm fuel true w b) fun wB b1 =>
           if (!isSentinel32 b1 && !projHeadUnchanged wB.arena b b1) = true then (wB, b1, true)
           else (wB, b, false)
       else (w, b, false)) = (wP, bP, projProg) ∧
      WorkerPostBase envAt w wP ∧
      (projProg = true → ∃ BP, ExprDenotes wP.arena bP BP ∧ FVarsSub BP B ∧
        FVarsSelfOrdered BP ∧ ActiveExpr wP.fvars BP ∧
        ∀ lim caps, wP.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) wP.fvars.activeDepth.toNat (renCanon wP.fvars B) (renCanon wP.fvars BP)) := by
    cases hasProjHead w.arena b with
    | false => exact ⟨w, b, false, rfl, WorkerPostBase.refl hw, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_true_fs]
      have hWB := ih.hWhnf true w b B hw hB hActB
      rcases hrWB : whnfKhm fuel true w b with ⟨wB, b1⟩
      rw [hrWB] at hWB; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpbB, hWBOk⟩ := hWB
      cases hpr : (!isSentinel32 b1 && !projHeadUnchanged wB.arena b b1) with
      | false => rw [ite_false_fs]; exact ⟨wB, b, false, rfl, hpbB, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_true_fs]
        have hnsB : isSentinel32 b1 = false := by
          have h1 := ((Bool.and_eq_true _ _).mp hpr).1
          cases h : isSentinel32 b1 <;> simp [h] at h1 ⊢
        exact ⟨wB, b1, true, rfl, hpbB, fun _ => hWBOk hnsB⟩
  obtain ⟨wP, bP, projProg, hrPB, hpbP, hProjBOk⟩ := hProjB
  rw [hrPB]; delta whnfResumeLoop.match_8; rw [prod_casesOn_mk_fs]
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hpp => ?_) (fun _ => ?_)
  · obtain ⟨BP, hBPD, hSubP, hSelfP, hActP, hRedP⟩ := hProjBOk hpp
    have hDE := ih.hDefEq wP a bP A BP hpbP.inv' (hA.mono hpbP.arenaExt) hBPD ((hpbP.activeExpr_iff A).mpr hActA) hActP
    rcases hrDE : defEqKhm fuel wP a bP with ⟨wR, okR⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbR, hDEOk⟩ := hDE
    refine ⟨hpbP.trans hpbR, A, BP, (hA.mono hpbP.arenaExt).mono hpbR.arenaExt, hBPD.mono hpbR.arenaExt,
            fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, ((hpbP.trans hpbR).activeExpr_iff A).mpr hActA,
            hSubP, hSelfP, (hpbR.activeExpr_iff BP).mpr hActP,
            fun lim caps hlim hcomp hcs => ?_, fun hm lim caps hlim hcomp hcs => ?_⟩
    · have h1 := hRedP lim caps (Nat.le_trans hpbR.mrLe hlim) hcomp hcs
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff B).mpr hActB),
          hpbR.renCanon_eq hpbP.inv' hActP]
      exact ⟨khmRedLE_C_refl (renCanon_noLetE _ _), h1⟩
    · have hDER := hDEOk ((beqU32_eq_true _ _).mp hm) lim caps hlim (hpbP.tcEq ▸ hcomp) (hpbP.arenaExt.env_eq_get ▸ hcs)
      have h1 := hRedP lim caps (Nat.le_trans hpbR.mrLe hlim) hcomp hcs
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff A).mpr hActA),
          hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff B).mpr hActB)]
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff A).mpr hActA),
          hpbR.renCanon_eq hpbP.inv' hActP] at hDER
      exact khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) h1 hDER (renCanon_noLetE _ _)
  · have hU := unfoldHeadOnce_sound hpbP.inv' (hA.mono hpbP.arenaExt) ((hpbP.activeExpr_iff A).mpr hActA)
    rcases hrU : unfoldHeadOnce wP a with ⟨w1, a'⟩
    rw [hrU] at hU
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hUOk⟩ := hU
    have hpbP1 := hpbP.trans hpb1
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbP1) (fun hchk1 => ?_)
    have ⟨hneNF, hns1⟩ := Bool.or_eq_false_iff.mp hchk1
    have hneNF' : a' ≠ notFound32 := fun h => by
      subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneNF)
    obtain ⟨A', hA'D, hSub1, hSelf1, hAct1, hRed1⟩ := hUOk hneNF' hns1
    have hW := ih.hWhnf false w1 a' A' hpb1.inv' hA'D hAct1
    rcases hrW : whnfKhm fuel false w1 a' with ⟨w2, aW⟩
    rw [hrW] at hW
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hWOk⟩ := hW
    have hpbP2 := hpbP1.trans hpb2
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbP2) (fun hns2 => ?_)
    obtain ⟨AW, hAWD, hSub2, hSelf2, hAct2, hRed2⟩ := hWOk hns2
    have hDE := ih.hDefEq w2 aW b AW B hpb2.inv' hAWD (hB.mono hpbP2.arenaExt) hAct2 ((hpbP2.activeExpr_iff B).mpr hActB)
    rcases hrDE : defEqKhm fuel w2 aW b with ⟨wR, okR⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbR, hDEOk⟩ := hDE
    have hpbPR := hpbP2.trans hpbR
    have hpb2R := hpb2.trans hpbR
    have hRedA_all : ∀ lim caps, wR.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) wR.fvars.activeDepth.toNat (renCanon wR.fvars A) (renCanon wR.fvars AW) := by
      intro lim caps hlim hcomp hcs
      have h1 := hRed1 lim (Nat.le_trans (Nat.le_trans hpb2.mrLe hpbR.mrLe) hlim)
      have h2 := hRed2 lim caps (Nat.le_trans hpbR.mrLe hlim) (hpbP1.tcEq ▸ hcomp) (hpbP1.arenaExt.env_eq_get ▸ hcs)
      rw [hpb2R.activeDepth_eq, hpb2R.renCanon_eq hpb1.inv' ((hpbP1.activeExpr_iff A).mpr hActA),
          hpbR.renCanon_eq hpb2.inv' hAct2]
      rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' hAct1] at h2
      exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
    refine ⟨hpbPR, AW, B, hAWD.mono hpbR.arenaExt, hB.mono hpbPR.arenaExt,
            fVarsSub_trans hSub2 hSub1, hSelf2, (hpbR.activeExpr_iff AW).mpr hAct2,
            fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, (hpbPR.activeExpr_iff B).mpr hActB,
            fun lim caps hlim hcomp hcs => ⟨hRedA_all lim caps hlim hcomp hcs, khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
            fun hm lim caps hlim hcomp hcs => ?_⟩
    have hDER := hDEOk ((beqU32_eq_true _ _).mp hm) lim caps hlim (hpbP2.tcEq ▸ hcomp) (hpbP2.arenaExt.env_eq_get ▸ hcs)
    exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) (hRedA_all lim caps hlim hcomp hcs) hDER (renCanon_noLetE _ _)

private theorem defEqLazyDeltaKhm_branchR_fs {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel)
    {w : ConIxWorker} {a b : ExprId} {A B : Expr .anon}
    (hw : WorkerInv envAt w) (hA : ExprDenotes w.arena a A) (hB : ExprDenotes w.arena b B)
    (hActA : ActiveExpr w.fvars A) (hActB : ActiveExpr w.fvars B) :
    DefEqLazyDeltaPost envAt w A B
      (whnfResumeLoop.match_8 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
        (if hasProjHead w.arena a = true then
          whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × Bool) (whnfKhm fuel true w a) fun wA a1 =>
            if (!isSentinel32 a1 && !projHeadUnchanged wA.arena a a1) = true then (wA, a1, true)
            else (wA, a, false)
         else (w, a, false))
        fun wP aP projProg =>
          if projProg = true then
            whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
              (defEqKhm fuel wP aP b) fun wR okR =>
              (wR, aP, b, beqU32 okR acceptVerdict32)
          else
            whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (unfoldHeadOnce wP b) fun w1 b' =>
              if (b' == notFound32 || isSentinel32 b') = true then (w1, a, b, false)
              else
                whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × ExprId × Bool) (whnfKhm fuel false w1 b') fun w2 bW =>
                  if isSentinel32 bW = true then (w2, a, b, false)
                  else
                    whnfResumeLoop.match_6 (fun _ => ConIxWorker × ExprId × ExprId × Bool)
                      (defEqKhm fuel w2 a bW) fun wR okR =>
                      (wR, a, bW, beqU32 okR acceptVerdict32)) := by
  have hProjA : ∃ wP aP projProg,
      (if hasProjHead w.arena a = true then
         whnfKhm.match_1 (fun _ => ConIxWorker × ExprId × Bool) (whnfKhm fuel true w a) fun wA a1 =>
           if (!isSentinel32 a1 && !projHeadUnchanged wA.arena a a1) = true then (wA, a1, true)
           else (wA, a, false)
       else (w, a, false)) = (wP, aP, projProg) ∧
      WorkerPostBase envAt w wP ∧
      (projProg = true → ∃ AP, ExprDenotes wP.arena aP AP ∧ FVarsSub AP A ∧
        FVarsSelfOrdered AP ∧ ActiveExpr wP.fvars AP ∧
        ∀ lim caps, wP.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
          KhmRedLE_C (envAt lim) wP.fvars.activeDepth.toNat (renCanon wP.fvars A) (renCanon wP.fvars AP)) := by
    cases hasProjHead w.arena a with
    | false => exact ⟨w, a, false, rfl, WorkerPostBase.refl hw, fun h => Bool.noConfusion h⟩
    | true =>
      rw [ite_true_fs]
      have hWA := ih.hWhnf true w a A hw hA hActA
      rcases hrWA : whnfKhm fuel true w a with ⟨wA, a1⟩
      rw [hrWA] at hWA; delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
      obtain ⟨hpbA, hWAOk⟩ := hWA
      cases hpr : (!isSentinel32 a1 && !projHeadUnchanged wA.arena a a1) with
      | false => rw [ite_false_fs]; exact ⟨wA, a, false, rfl, hpbA, fun h => Bool.noConfusion h⟩
      | true =>
        rw [ite_true_fs]
        have hnsA : isSentinel32 a1 = false := by
          have h1 := ((Bool.and_eq_true _ _).mp hpr).1
          cases h : isSentinel32 a1 <;> simp [h] at h1 ⊢
        exact ⟨wA, a1, true, rfl, hpbA, fun _ => hWAOk hnsA⟩
  obtain ⟨wP, aP, projProg, hrPA, hpbP, hProjAOk⟩ := hProjA
  rw [hrPA]; delta whnfResumeLoop.match_8; rw [prod_casesOn_mk_fs]
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hpp => ?_) (fun _ => ?_)
  · obtain ⟨AP, hAPD, hSubP, hSelfP, hActP, hRedP⟩ := hProjAOk hpp
    have hDE := ih.hDefEq wP aP b AP B hpbP.inv' hAPD (hB.mono hpbP.arenaExt) hActP ((hpbP.activeExpr_iff B).mpr hActB)
    rcases hrDE : defEqKhm fuel wP aP b with ⟨wR, okR⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbR, hDEOk⟩ := hDE
    refine ⟨hpbP.trans hpbR, AP, B, hAPD.mono hpbR.arenaExt, (hB.mono hpbP.arenaExt).mono hpbR.arenaExt,
            hSubP, hSelfP, (hpbR.activeExpr_iff AP).mpr hActP,
            fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, ((hpbP.trans hpbR).activeExpr_iff B).mpr hActB,
            fun lim caps hlim hcomp hcs => ?_, fun hm lim caps hlim hcomp hcs => ?_⟩
    · have h1 := hRedP lim caps (Nat.le_trans hpbR.mrLe hlim) hcomp hcs
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff A).mpr hActA),
          hpbR.renCanon_eq hpbP.inv' hActP]
      exact ⟨h1, khmRedLE_C_refl (renCanon_noLetE _ _)⟩
    · have hDER := hDEOk ((beqU32_eq_true _ _).mp hm) lim caps hlim (hpbP.tcEq ▸ hcomp) (hpbP.arenaExt.env_eq_get ▸ hcs)
      have h1 := hRedP lim caps (Nat.le_trans hpbR.mrLe hlim) hcomp hcs
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff A).mpr hActA),
          hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff B).mpr hActB)]
      rw [hpbR.activeDepth_eq, hpbR.renCanon_eq hpbP.inv' hActP,
          hpbR.renCanon_eq hpbP.inv' ((hpbP.activeExpr_iff B).mpr hActB)] at hDER
      exact khmRedLE_C_defEq_left (hw.envSim.storeNoLetE lim) h1 hDER (renCanon_noLetE _ _)
  · have hU := unfoldHeadOnce_sound hpbP.inv' (hB.mono hpbP.arenaExt) ((hpbP.activeExpr_iff B).mpr hActB)
    rcases hrU : unfoldHeadOnce wP b with ⟨w1, b'⟩
    rw [hrU] at hU
    delta whnfKhm.match_1; rw [prod_casesOn_mk_fs]
    obtain ⟨hpb1, hUOk⟩ := hU
    have hpbP1 := hpbP.trans hpb1
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbP1) (fun hchk1 => ?_)
    have ⟨hneNF, hns1⟩ := Bool.or_eq_false_iff.mp hchk1
    have hneNF' : b' ≠ notFound32 := fun h => by
      subst h; exact Bool.noConfusion ((by decide : (notFound32 == notFound32) = true).symm.trans hneNF)
    obtain ⟨B', hB'D, hSub1, hSelf1, hAct1, hRed1⟩ := hUOk hneNF' hns1
    have hW := ih.hWhnf false w1 b' B' hpb1.inv' hB'D hAct1
    rcases hrW : whnfKhm fuel false w1 b' with ⟨w2, bW⟩
    rw [hrW] at hW
    rw [prod_casesOn_mk_fs]
    obtain ⟨hpb2, hWOk⟩ := hW
    have hpbP2 := hpbP1.trans hpb2
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbP2) (fun hns2 => ?_)
    obtain ⟨BW, hBWD, hSub2, hSelf2, hAct2, hRed2⟩ := hWOk hns2
    have hDE := ih.hDefEq w2 a bW A BW hpb2.inv' (hA.mono hpbP2.arenaExt) hBWD ((hpbP2.activeExpr_iff A).mpr hActA) hAct2
    rcases hrDE : defEqKhm fuel w2 a bW with ⟨wR, okR⟩
    rw [hrDE] at hDE
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbR, hDEOk⟩ := hDE
    have hpbPR := hpbP2.trans hpbR
    have hpb2R := hpb2.trans hpbR
    have hRedB_all : ∀ lim caps, wR.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible w.taskCaps caps = true → CapsSound w.arena.env envAt lim caps →
        KhmRedLE_C (envAt lim) wR.fvars.activeDepth.toNat (renCanon wR.fvars B) (renCanon wR.fvars BW) := by
      intro lim caps hlim hcomp hcs
      have h1 := hRed1 lim (Nat.le_trans (Nat.le_trans hpb2.mrLe hpbR.mrLe) hlim)
      have h2 := hRed2 lim caps (Nat.le_trans hpbR.mrLe hlim) (hpbP1.tcEq ▸ hcomp) (hpbP1.arenaExt.env_eq_get ▸ hcs)
      rw [hpb2R.activeDepth_eq, hpb2R.renCanon_eq hpb1.inv' ((hpbP1.activeExpr_iff B).mpr hActB),
          hpbR.renCanon_eq hpb2.inv' hAct2]
      rw [hpb2.activeDepth_eq, hpb2.renCanon_eq hpb1.inv' hAct1] at h2
      exact khmRedLE_C_trans (hw.envSim.storeNoLetE lim) h1 h2
    refine ⟨hpbPR, A, BW, hA.mono hpbPR.arenaExt, hBWD.mono hpbR.arenaExt,
            fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, (hpbPR.activeExpr_iff A).mpr hActA,
            fVarsSub_trans hSub2 hSub1, hSelf2, (hpbR.activeExpr_iff BW).mpr hAct2,
            fun lim caps hlim hcomp hcs => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), hRedB_all lim caps hlim hcomp hcs⟩,
            fun hm lim caps hlim hcomp hcs => ?_⟩
    have hDER := hDEOk ((beqU32_eq_true _ _).mp hm) lim caps hlim (hpbP2.tcEq ▸ hcomp) (hpbP2.arenaExt.env_eq_get ▸ hcs)
    exact khmRedLE_C_defEq_right (hw.envSim.storeNoLetE lim) (hRedB_all lim caps hlim hcomp hcs) hDER (renCanon_noLetE _ _)

set_option maxRecDepth 2000 in
theorem defEqLazyDeltaKhm_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : FastMutualIH envAt fuel) :
    ∀ (w : ConIxWorker) (a b : ExprId) (A B : Expr .anon),
      WorkerInv envAt w → ExprDenotes w.arena a A → ExprDenotes w.arena b B →
      ActiveExpr w.fvars A → ActiveExpr w.fvars B →
      DefEqLazyDeltaPost envAt w A B (defEqLazyDeltaKhm (fuel + 1) w a b) := by
  intro w a b A B hw hA hB hActA hActB
  obtain ⟨rest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ := fastBrec_all_eqs fuel
  rw [congrFun (congrFun (congrFun hEq w) a) b]
  refine unfold_brec_step_fs (M := FastBrecM)
    (P := DefEqLazyDeltaPost envAt w A B)
    (fun m bm => defEqLazyDeltaKhm._f m bm w a b) (fun m bm hm hbm => ?_)
  delta defEqLazyDeltaKhm._f
  refine whnfKhm_match3_elim_fs (M := FastBrecM)
    (P := DefEqLazyDeltaPost envAt w A B)
    m (fun n b' hm' hb' => ?_) (hm ▸ Nat.succ_ne_zero fuel)
  cases hm; cases hm'; cases hbm; cases hb'
  simp (config := { iota := false, zeta := false, zetaDelta := false, decide := false }) only
  have hStopPost : ∀ wX : ConIxWorker, WorkerPostBase envAt w wX →
      DefEqLazyDeltaPost envAt w A B (wX, a, b, false) :=
    fun wX hpbX => defEqLazyDeltaKhm_stopPost_fs hA hB hActA hActB hpbX
  refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hab => ?_) (fun _ => ?_)
  · obtain rfl := (beqU32_eq_true _ _).mp hab
    obtain rfl := hA.det hB
    exact ⟨WorkerPostBase.refl hw, A, A, hA, hA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, hActA,
           fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
           fun _ _ _ _ _ _ => .refl⟩
  · refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => hStopPost w (WorkerPostBase.refl hw)) (fun _ => ?_)
    extract_lets key hit
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hHitT => ?_) (fun _ => ?_)
    · have ⟨hIsHit, hValAcc⟩ := (Bool.and_eq_true _ _).mp hHitT
      have hValEq : hit.val = acceptVerdict32 := (beqU32_eq_true _ _).mp hValAcc
      have ⟨hReqLe, cp, hcpComp, hEntry⟩ :=
        EpochMap64.getHit_sound hw.defeqInv key w.taskLimit w.taskCaps hIsHit
      obtain ⟨x, y, X, Y, hKeyEq, hXD, hYD, _, _, hDe⟩ := hEntry hValEq
      have hKeyMask : key &&& keyMask63 = key := packDefEqKey_and_keyMask63 a b
      rw [hKeyMask] at hKeyEq
      have hCases := packDefEqKey_cases a b
      obtain ⟨hpbN, haN, _, hfvN, hReqRec⟩ := noteReadLim_workerInv hw hReqLe
      refine ⟨hpbN, A, B, by rw [haN]; exact hA, by rw [haN]; exact hB,
              fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, by rw [hfvN]; exact hActA,
              fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, by rw [hfvN]; exact hActB,
              fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
              fun _ lim caps hlim hcomp hcs => ?_⟩
      rw [hfvN]
      have hlimR : hit.reqLim.toNat ≤ lim.toNat := Nat.le_trans hReqRec hlim
      have hcpC : capsCompatible cp caps = true := capsCompatible_trans hcpComp hcomp
      rcases hCases with hAB | hBA
      · have hPP : packPair30 a b = packPair30 x y := hAB.symm.trans hKeyEq
        obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hw.arenaInv hA hB hXD hYD hPP
        exact hDe lim caps w.fvars.activeDepth.toNat hlimR hcpC hcs
          (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hActA)
          (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hActB)
      · have hPP : packPair30 b a = packPair30 x y := hBA.symm.trans hKeyEq
        obtain ⟨rfl, rfl⟩ := packPair30_denotes_eq hw.arenaInv hB hA hXD hYD hPP
        exact .symm (hDe lim caps w.fvars.activeDepth.toNat hlimR hcpC hcs
          (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hActB)
          (activeExpr_renCanon_ordered hw.fvarValid hw.fvarChain hActA))
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => hStopPost w (WorkerPostBase.refl hw)) (fun _ => ?_)
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_branchL_fs ih hw hA hB hActA hActB) (fun _ => ?_)
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B)
      (fun _ => defEqLazyDeltaKhm_branchR_fs ih hw hA hB hActA hActB) (fun _ => ?_)
    -- Equal eagerness
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_) (fun _ => hStopPost w (WorkerPostBase.refl hw))
    rcases hrg1 : getAppHeadLoop w.arena 256 a 0 with ⟨h1, n1⟩
    delta cmpHeadHint.match_3; rw [prod_casesOn_mk_fs]
    rcases hrg2 : getAppHeadLoop w.arena 256 b 0 with ⟨h2, n2⟩
    rw [prod_fst_mk_fs]
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun _ => ?_)
      (fun _ => defEqLazyDeltaKhm_unfoldBoth_fs ih hw hA hB hActA hActB (WorkerPostBase.refl hw))
    have hSame := ih.hSameConst w a b A B hw hA hB hActA hActB
    rcases hrS : trySameConstSpineKhm fuel w a b with ⟨wTry, okSame⟩
    rw [hrS] at hSame
    delta whnfResumeLoop.match_6; rw [prod_casesOn_mk_fs]
    obtain ⟨hpbTry, hSameOk⟩ := hSame
    refine ite_elim_fs (P := DefEqLazyDeltaPost envAt w A B) (fun hAcc => ?_)
      (fun _ => defEqLazyDeltaKhm_unfoldBoth_fs ih hw hA hB hActA hActB hpbTry)
    have hAccEq : okSame = acceptVerdict32 := (beqU32_eq_true _ _).mp hAcc
    exact ⟨hpbTry, A, B, hA.mono hpbTry.arenaExt, hB.mono hpbTry.arenaExt,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActA).2, (hpbTry.activeExpr_iff A).mpr hActA,
           fVarsSub_refl _, (fVarsOrdered_iff_in_and_self.mp hActB).2, (hpbTry.activeExpr_iff B).mpr hActB,
           fun _ _ _ _ _ => ⟨khmRedLE_C_refl (renCanon_noLetE _ _), khmRedLE_C_refl (renCanon_noLetE _ _)⟩,
           fun _ lim caps hlim hcomp hcs => hSameOk hAccEq lim caps hlim hcomp hcs⟩

/-! ### 5.3b Soundness of `isNatAddTyOk`, `natOffsetOfArena`, & `strLitMatchesOfList` -/

private theorem u32_eq_of_bne_false_fs {x y : UInt32} (h : (x != y) = false) : x = y := by
  cases hb : (x == y) with
  | true => exact (beqU32_eq_true _ _).mp hb
  | false =>
    have hne : (x != y) = true := by show (!beqU32 x y) = true; exact congrArg (!·) hb
    rw [hne] at h; exact Bool.noConfusion h

theorem isNatAddTyOk_sound {envAt : UInt32 → Env .anon} {w : ConIxWorker}
    (hw : WorkerInv envAt w) (hok : isNatAddTyOk w = true) :
    w.arena.env.consts.isVisibleAt cidNatAdd w.taskLimit = true ∧
    ∀ lim : UInt32, (w.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)).toNat ≤ lim.toNat →
      natAddTyOk ((envAt lim).find? natAddName) = true := by
  unfold isNatAddTyOk at hok; dsimp only at hok
  cases hvis : w.arena.env.consts.isVisibleAt cidNatAdd w.taskLimit with
  | false => rw [hvis] at hok; exact Bool.noConfusion hok
  | true =>
    rw [hvis] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    refine ⟨rfl, fun lim hlim => ?_⟩
    cases hc1 : (cmetaKind (w.arena.env.consts.meta0At cidNatAdd) != ckindDefn ||
        !cmetaCanUnfold (w.arena.env.consts.meta0At cidNatAdd) ||
        w.arena.env.consts.valAt cidNatAdd == nullHandle ||
        cmetaNumLvls (w.arena.env.consts.meta0At cidNatAdd) != (0 : UInt32)) with
    | true => rw [hc1] at hok; exact Bool.noConfusion hok
    | false =>
      rw [hc1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hc123, hnl0B⟩ := Bool.or_eq_false_iff.mp hc1
      have ⟨hc12, hvalNeB⟩ := Bool.or_eq_false_iff.mp hc123
      have ⟨hkindB, hunfB⟩ := Bool.or_eq_false_iff.mp hc12
      have hkind : cmetaKind (w.arena.env.consts.meta0At cidNatAdd) = ckindDefn :=
        u32_eq_of_bne_false_fs hkindB
      have hunf : cmetaCanUnfold (w.arena.env.consts.meta0At cidNatAdd) = true := by
        cases h : cmetaCanUnfold (w.arena.env.consts.meta0At cidNatAdd) <;> simp [h] at hunfB ⊢
      have hvalNe : w.arena.env.consts.valAt cidNatAdd ≠ nullHandle := fun h => by
        rw [h] at hvalNeB; exact absurd hvalNeB (by decide)
      have hnl0 : cmetaNumLvls (w.arena.env.consts.meta0At cidNatAdd) = (0 : UInt32) :=
        u32_eq_of_bne_false_fs hnl0B
      let ty := w.arena.env.consts.typeIdAt cidNatAdd
      cases hc2 : (ty == nullHandle || w.arena.exprTag ty != etagForallE || w.arena.exprPwCode ty != pwCodeNever) with
      | true => rw [hc2] at hok; exact Bool.noConfusion hok
      | false =>
        rw [hc2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hc21, hpwB⟩ := Bool.or_eq_false_iff.mp hc2
        have ⟨htyNeB, htyTagB⟩ := Bool.or_eq_false_iff.mp hc21
        have htyNe : ty ≠ nullHandle := fun h => by
          rw [h] at htyNeB; exact absurd htyNeB (by decide)
        have htyTag : w.arena.exprTag ty = etagForallE := u32_eq_of_bne_false_fs htyTagB
        have htyPw : w.arena.exprPwCode ty = pwCodeNever := u32_eq_of_bne_false_fs hpwB
        let d1 := w.arena.exprArg0 ty
        let b1 := w.arena.exprArg1 ty
        cases hc3 : (w.arena.exprTag d1 != etagConst0 || w.arena.exprArg0 d1 != cidNat || w.arena.exprTag b1 != etagForallE) with
        | true => rw [hc3] at hok; exact Bool.noConfusion hok
        | false =>
          rw [hc3] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          have ⟨hc31, hb1TagB⟩ := Bool.or_eq_false_iff.mp hc3
          have ⟨hd1TagB, hd1CidB⟩ := Bool.or_eq_false_iff.mp hc31
          have hd1Tag : w.arena.exprTag d1 = etagConst0 := u32_eq_of_bne_false_fs hd1TagB
          have hd1Cid : w.arena.exprArg0 d1 = cidNat := u32_eq_of_bne_false_fs hd1CidB
          have hb1Tag : w.arena.exprTag b1 = etagForallE := u32_eq_of_bne_false_fs hb1TagB
          have ⟨hc41, hc42⟩ := (Bool.and_eq_true _ _).mp hok
          have ⟨hc411, hc412⟩ := (Bool.and_eq_true _ _).mp hc41
          have ⟨hd2TagB, hd2CidB⟩ := (Bool.and_eq_true _ _).mp hc411
          have hd2Tag : w.arena.exprTag (w.arena.exprArg0 b1) = etagConst0 := (beqU32_eq_true _ _).mp hd2TagB
          have hd2Cid : w.arena.exprArg0 (w.arena.exprArg0 b1) = cidNat := (beqU32_eq_true _ _).mp hd2CidB
          have hcTag : w.arena.exprTag (w.arena.exprArg1 b1) = etagConst0 := (beqU32_eq_true _ _).mp hc412
          have hcCid : w.arena.exprArg0 (w.arena.exprArg1 b1) = cidNat := (beqU32_eq_true _ _).mp hc42
          have hvisL := isVisibleAt_of_declLimit_succ_le hvis hlim
          obtain ⟨cv, val, hint, _, hfindD, hlenD, _, _, _⟩ := hw.envSim.defnUnfold hvisL hkind hunf hvalNe
          obtain ⟨ci, TyRaw, hfindC, _, _, hTyNL, hTyDen, hTyInst⟩ := hw.envSim.constInfo hvisL htyNe
          rw [hfindD] at hfindC; injection hfindC with hciEq; subst hciEq
          have hlpNil : cv.levelParams = [] := List.eq_nil_of_length_eq_zero (by rw [hlenD, hnl0]; rfl)
          have hAddKey : w.arena.env.keyOfCid cidNatAdd = natAddName := hw.envSim.pinnedRoles cidNatAdd .natAdd rfl
          have hNatKey : w.arena.env.keyOfCid cidNat = natName := hw.envSim.pinnedRoles cidNat .nat rfl
          rw [hAddKey] at hfindD
          have hTyD := hTyDen w.arena rfl hw.arenaInv
          have hTyEq : ∃ mb2, TyRaw = .forallE (.const natName []) (.forallE (.const natName []) (.const natName []) mb2) { pw := .never } := by
            cases hTyD with
            | @forallE _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
              have hpwN : decodePwCode8 (w.arena.exprPwCode ty) = .never := by rw [htyPw]; rfl
              cases hD1 with
              | const0 _ _ hc0 =>
                cases hB1 with
                | @forallE _ _ _ D2 C _ _ hb0 hb1 hD2 hC =>
                  cases hD2 with
                  | const0 _ _ hd20 =>
                    cases hC with
                    | const0 _ _ hc0' =>
                      rw [← ha0] at hc0; rw [hd1Cid] at hc0
                      rw [← ha1] at hb0 hb1
                      rw [← hb0, hd2Cid] at hd20
                      rw [← hb1, hcCid] at hc0'
                      rw [hpwN, ← hc0, ← hd20, ← hc0', hNatKey]
                      exact ⟨_, rfl⟩
                    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb1, ← ha1, hcTag] at ht; exact absurd ht (by decide)
                  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                  | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                  | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb0, ← ha1, hd2Tag] at ht; exact absurd ht (by decide)
                | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
                | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
                | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha1, hb1Tag] at ht; exact absurd ht (by decide)
              | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
              | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
              | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
              | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha0, hd1Tag] at ht; exact absurd ht (by decide)
            | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
            | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
            | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
            | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htyTag] at ht; exact absurd ht (by decide)
          dsimp only [ConstantInfo.toConstantVal] at hTyInst
          have hInst0 := hTyInst [] (by rw [hlpNil]; rfl)
          rw [hlpNil] at hInst0
          have hInstNil : ∀ e : Expr .anon, NoLetE e → e.instantiateLevelParams [] [] = e := by
            have hs0 : ∀ u : Level, Level.subst [] [] u = u := by
              intro u; induction u with
              | zero => rfl | succ _ ih => simp [Level.subst, ih]
              | max _ _ i1 i2 | imax _ _ i1 i2 => simp [Level.subst, i1, i2] | param _ => rfl
            have hm0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
              intro ls; induction ls with | nil => rfl | cons a as ih => simp [hs0 a, ih]
            intro x; induction x with
            | bvar _ | lit _ => intro _; rfl
            | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
            | sort u => intro _; simp [Expr.instantiateLevelParams, hs0 u]
            | const _ ls => intro _; simp [Expr.instantiateLevelParams, hm0 ls]
            | app _ _ i1 i2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, i1 h1, i2 h2]
            | lam _ _ mb i1 i2 | forallE _ _ mb i1 i2 =>
              intro ⟨h1, h2⟩
              have hp : Level.substPW [] [] mb.pw = mb.pw := by
                rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
              simp [Expr.instantiateLevelParams, i1 h1, i2 h2, hp]
            | letE _ _ _ _ => intro h; exact False.elim h
            | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          have hCvNL : NoLetE cv.type := (hw.envSim.storeNoLetE lim).type hfindD
          rw [List.length_nil, List.range_zero, hInstNil TyRaw hTyNL, hInstNil cv.type hCvNL] at hInst0
          obtain ⟨mb2, hTyEq⟩ := hTyEq
          rw [hfindD]; unfold natAddTyOk
          rw [hlpNil, ← hInst0, hTyEq]
          rfl

theorem constCid_lt_size_of_visible {cs : ConstSoA} {cid lim : UInt32}
    (hvis : cs.isVisibleAt cid lim = true) : cid.toNat < cs.size := by
  unfold ConstSoA.isVisibleAt at hvis
  unfold ConstSoA.size
  have ⟨h12, _⟩ := (Bool.and_eq_true _ _).mp hvis
  have ⟨hlt, _⟩ := (Bool.and_eq_true _ _).mp h12
  exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hlt)

private theorem natOffsetOfArena_status_dom (a : ConIxArena) :
    ∀ f e', (natOffsetOfArena a f e').1 = 0 ∨ (natOffsetOfArena a f e').1 = 1 ∨ (natOffsetOfArena a f e').1 = 2
  | 0, _ => Or.inr (Or.inr rfl)
  | f' + 1, e' => by
    unfold natOffsetOfArena; dsimp only
    cases isNatTag (a.exprTag e')
    · rw [ite_false_fs]
      cases (a.exprTag e' == etagLetE)
      · rw [ite_false_fs]
        cases (a.exprTag e' == etagApp)
        · rw [ite_false_fs]; exact Or.inl rfl
        · rw [ite_true_fs]
          cases (a.exprTag (a.exprArg0 e') == etagLetE)
          · rw [ite_false_fs]
            cases isConstTag (a.exprTag (a.exprArg0 e'))
            · rw [ite_false_fs]
              cases (a.exprTag (a.exprArg0 e') == etagApp)
              · rw [ite_false_fs]; exact Or.inl rfl
              · rw [ite_true_fs]
                cases (a.exprTag (a.exprArg0 (a.exprArg0 e')) == etagLetE || a.exprTag (a.exprArg1 e') == etagLetE)
                · rw [ite_false_fs]
                  cases (isNatTag (a.exprTag (a.exprArg1 e')) && isConstTag (a.exprTag (a.exprArg0 (a.exprArg0 e'))))
                  · rw [ite_false_fs]; exact Or.inl rfl
                  · rw [ite_true_fs]
                    cases (a.exprArg0 (a.exprArg0 (a.exprArg0 e')) == cidNatAdd)
                    · rw [ite_false_fs]
                      cases Nat.ble a.env.consts.size (a.exprArg0 (a.exprArg0 (a.exprArg0 e'))).toNat
                      · rw [ite_false_fs]; exact Or.inl rfl
                      · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
                    · rw [ite_true_fs]
                      rcases natOffsetOfArena a f' (a.exprArg1 (a.exprArg0 e')) with ⟨s, _, _, _⟩
                      dsimp only
                      cases (s == 2)
                      · rw [ite_false_fs]
                        cases (s == 1)
                        · rw [ite_false_fs]; exact Or.inr (Or.inl rfl)
                        · rw [ite_true_fs]; exact Or.inr (Or.inl rfl)
                      · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
                · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
            · rw [ite_true_fs]
              cases (a.exprArg0 (a.exprArg0 e') == cidNatSucc)
              · rw [ite_false_fs]
                cases Nat.ble a.env.consts.size (a.exprArg0 (a.exprArg0 e')).toNat
                · rw [ite_false_fs]; exact Or.inl rfl
                · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
              · rw [ite_true_fs]
                rcases natOffsetOfArena a f' (a.exprArg1 e') with ⟨s, _, _, _⟩
                dsimp only
                cases (s == 2)
                · rw [ite_false_fs]
                  cases (s == 1)
                  · rw [ite_false_fs]; exact Or.inr (Or.inl rfl)
                  · rw [ite_true_fs]; exact Or.inr (Or.inl rfl)
                · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
          · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
      · rw [ite_true_fs]; exact Or.inr (Or.inr rfl)
    · rw [ite_true_fs]; exact Or.inr (Or.inl rfl)

theorem natOffsetOfArena_sound {envAt : UInt32 → Env .anon} {a : ConIxArena}
    {t : ScopedFVarTable} (hsim : FastEnvSim a.env envAt)
    (hSuccLt : cidNatSucc.toNat < a.env.consts.size)
    (hAddLt : cidNatAdd.toNat < a.env.consts.size) :
    ∀ (fuel : Nat) (e : ExprId) (E : Expr .anon),
      ExprDenotes a e E → ActiveExpr t E →
      let (st, base, k, usedAdd) := natOffsetOfArena a fuel e
      (st = (0 : UInt32) → natOffsetOf (renCanon t E) = none ∧ natOffsetAdd (renCanon t E) = false) ∧
      (st = (1 : UInt32) →
        (base = nullHandle ∧ natOffsetOf (renCanon t E) = some (.lit (.natVal 0), k) ∧
          natOffsetAdd (renCanon t E) = usedAdd) ∨
        (base ≠ nullHandle ∧ ∃ Base, ExprDenotes a base Base ∧ ActiveExpr t Base ∧
          natOffsetOf (renCanon t E) = some (renCanon t Base, k) ∧
          natOffsetAdd (renCanon t E) = usedAdd))
  | 0, _, _, _, _ =>
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | fuel + 1, e, E, hE, hAct => by
    unfold natOffsetOfArena; dsimp only
    cases hNat : isNatTag (a.exprTag e) with
    | true =>
      rw [ite_true_fs]; dsimp only
      have hEq := hE.nat_inv hNat
      refine ⟨fun h => absurd h (by decide), fun _ => Or.inl ⟨rfl, ?_, ?_⟩⟩
      · rw [hEq]; rfl
      · rw [hEq]; rfl
    | false =>
      rw [ite_false_fs]
      cases hLet : (a.exprTag e == etagLetE) with
      | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      | false =>
        rw [ite_false_fs]
        cases hApp : (a.exprTag e == etagApp) with
        | false =>
          rw [ite_false_fs]
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          cases hE with
          | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | const0 _ _ _ | const1 _ _ _ _ _
          | const _ _ _ _ _ _ _ | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _
          | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
          | app _ ht _ _ _ _ => rw [ht] at hApp; exact absurd hApp (by decide)
          | letE _ ht _ _ _ _ _ _ _ _ => rw [ht] at hLet; exact absurd hLet (by decide)
          | natImm _ ht _ _ => rw [ht] at hNat; exact absurd hNat (by decide)
          | natBig _ ht _ _ => rw [ht] at hNat; exact absurd hNat (by decide)
        | true =>
          rw [ite_true_fs]
          have htApp : a.exprTag e = etagApp := (beqU32_eq_true _ _).mp hApp
          cases hE with
          | @app _ fn arg F X _ _ ha0 ha1 hF hX =>
            rw [ha0, ha1]
            cases hFtLet : (a.exprTag fn == etagLetE) with
            | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            | false =>
              rw [ite_false_fs]
              cases hFtC : isConstTag (a.exprTag fn) with
              | true =>
                rw [ite_true_fs]
                obtain ⟨usF, hFeq, _, _⟩ := hF.const_inv hFtC
                cases hSucc : (a.exprArg0 fn == cidNatSucc) with
                | true =>
                  rw [ite_true_fs]
                  have hFcid : a.exprArg0 fn = cidNatSucc := (beqU32_eq_true _ _).mp hSucc
                  have hFrc : renCanon t F = .const natSuccName usF := by
                    rw [hFeq, hFcid, hsim.pinnedRoles cidNatSucc .natSucc rfl]; rfl
                  have hih := natOffsetOfArena_sound hsim hSuccLt hAddLt fuel arg X hX hAct.2
                  rcases hrX : natOffsetOfArena a fuel arg with ⟨stX, bX, kX, addX⟩
                  rw [hrX] at hih; dsimp only at hih ⊢
                  cases h2 : (stX == (2 : UInt32)) with
                  | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                  | false =>
                    rw [ite_false_fs]
                    cases h1 : (stX == (1 : UInt32)) with
                    | true =>
                      rw [ite_true_fs]; dsimp only
                      have hst1 : stX = (1 : UInt32) := (beqU32_eq_true _ _).mp h1
                      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                      have hrcApp : renCanon t (.app F X) = .app (.const natSuccName usF) (renCanon t X) := by
                        show Expr.app (renCanon t F) (renCanon t X) = _; rw [hFrc]
                      rw [hrcApp]; unfold natOffsetOf natOffsetAdd
                      simp only [↓reduceIte]
                      rcases hih.2 hst1 with ⟨hb0, hoX, haX⟩ | ⟨hbNe, Base, hBD, hBA, hoX, haX⟩
                      · left; exact ⟨hb0, by rw [hoX]; rfl, haX⟩
                      · right; exact ⟨hbNe, Base, hBD, hBA, by rw [hoX]; rfl, haX⟩
                    | false =>
                      rw [ite_false_fs]; dsimp only
                      have hst0 : stX = (0 : UInt32) := by
                        rcases natOffsetOfArena_status_dom a fuel arg with hs | hs | hs
                        · rw [hrX] at hs; exact hs
                        · rw [hrX] at hs; dsimp only at hs; rw [hs] at h1; exact absurd h1 (by decide)
                        · rw [hrX] at hs; dsimp only at hs; rw [hs] at h2; exact absurd h2 (by decide)
                      have ⟨hoX, haX⟩ := hih.1 hst0
                      refine ⟨fun h => absurd h (by decide), fun _ => Or.inr ⟨hX.ne_null, X, hX, hAct.2, ?_, ?_⟩⟩
                      · have hrcApp : renCanon t (.app F X) = .app (.const natSuccName usF) (renCanon t X) := by
                          show Expr.app (renCanon t F) (renCanon t X) = _; rw [hFrc]
                        rw [hrcApp]; unfold natOffsetOf; simp only [↓reduceIte, hoX]; rfl
                      · have hrcApp : renCanon t (.app F X) = .app (.const natSuccName usF) (renCanon t X) := by
                          show Expr.app (renCanon t F) (renCanon t X) = _; rw [hFrc]
                        rw [hrcApp]; unfold natOffsetAdd; simp only [↓reduceIte, haX]
                | false =>
                  rw [ite_false_fs]
                  cases hOob : Nat.ble a.env.consts.size (a.exprArg0 fn).toNat with
                  | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                  | false =>
                    rw [ite_false_fs]
                    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                    have hlt : (a.exprArg0 fn).toNat < a.env.consts.size := by
                      by_cases h : (a.exprArg0 fn).toNat < a.env.consts.size
                      · exact h
                      · exfalso; rw [Nat.ble_eq_true_of_le (by omega)] at hOob; exact Bool.noConfusion hOob
                    have hneS : a.env.keyOfCid (a.exprArg0 fn) ≠ natSuccName := by
                      intro heq
                      have hcidEq := hsim.keyInj hlt hSuccLt (heq.trans (hsim.pinnedRoles cidNatSucc .natSucc rfl).symm)
                      rw [hcidEq] at hSucc; exact absurd hSucc (by decide)
                    have hrcApp : renCanon t (.app F X) = .app (.const (a.env.keyOfCid (a.exprArg0 fn)) usF) (renCanon t X) := by
                      rw [hFeq]; rfl
                    rw [hrcApp]; unfold natOffsetOf natOffsetAdd
                    exact ⟨ite_eq_right hneS, ite_eq_right hneS⟩
              | false =>
                rw [ite_false_fs]
                cases hFtApp : (a.exprTag fn == etagApp) with
                | false =>
                  rw [ite_false_fs]
                  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  have hrcApp : renCanon t (.app F X) = .app (renCanon t F) (renCanon t X) := rfl
                  rw [hrcApp]
                  cases hF with
                  | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _
                  | natImm _ _ _ _ | natBig _ _ _ _ | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
                  | const0 _ ht _ | const1 _ ht _ _ _ | const _ ht _ _ _ _ _ =>
                    rw [ht] at hFtC; exact absurd hFtC (by decide)
                  | app _ ht _ _ _ _ => rw [ht] at hFtApp; exact absurd hFtApp (by decide)
                  | letE _ ht _ _ _ _ _ _ _ _ => rw [ht] at hFtLet; exact absurd hFtLet (by decide)
                | true =>
                  rw [ite_true_fs]
                  have htFApp : a.exprTag fn = etagApp := (beqU32_eq_true _ _).mp hFtApp
                  cases hF with
                  | @app _ ff fx FF FX _ _ hfa0 hfa1 hFF hFX =>
                    rw [hfa0, hfa1]
                    cases hL2 : (a.exprTag ff == etagLetE || a.exprTag arg == etagLetE) with
                    | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                    | false =>
                      rw [ite_false_fs]
                      have ⟨hFFLet, hXLet⟩ := Bool.or_eq_false_iff.mp hL2
                      cases hNA : (isNatTag (a.exprTag arg) && isConstTag (a.exprTag ff)) with
                      | false =>
                        rw [ite_false_fs]
                        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                        have hrcApp : renCanon t (.app (.app FF FX) X) = .app (.app (renCanon t FF) (renCanon t FX)) (renCanon t X) := rfl
                        rw [hrcApp]
                        cases hFF with
                        | const0 _ htF _ | const1 _ htF _ _ _ | const _ htF _ _ _ _ _ =>
                          have hct : isConstTag (a.exprTag ff) = true := by rw [htF]; decide
                          rw [hct, Bool.and_true] at hNA
                          cases hX with
                          | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | const0 _ _ _ | const1 _ _ _ _ _
                          | const _ _ _ _ _ _ _ | app _ _ _ _ _ _ | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _
                          | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
                          | letE _ ht _ _ _ _ _ _ _ _ => rw [ht] at hXLet; exact absurd hXLet (by decide)
                          | natImm _ ht _ _ | natBig _ ht _ _ => rw [ht] at hNA; exact absurd hNA (by decide)
                        | letE _ ht _ _ _ _ _ _ _ _ => rw [ht] at hFFLet; exact absurd hFFLet (by decide)
                        | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | app _ _ _ _ _ _
                        | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ | natImm _ _ _ _ | natBig _ _ _ _
                        | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
                      | true =>
                        rw [ite_true_fs]
                        have ⟨hXNat, hFFC⟩ := (Bool.and_eq_true _ _).mp hNA
                        have hXeq := hX.nat_inv hXNat
                        obtain ⟨usFF, hFFeq, _, _⟩ := hFF.const_inv hFFC
                        cases hAdd : (a.exprArg0 ff == cidNatAdd) with
                        | true =>
                          rw [ite_true_fs]
                          have hFFcid : a.exprArg0 ff = cidNatAdd := (beqU32_eq_true _ _).mp hAdd
                          have hrcApp : renCanon t (.app (.app FF FX) X) =
                              .app (.app (.const natAddName usFF) (renCanon t FX)) (.lit (.natVal (a.exprNatVal arg))) := by
                            show Expr.app (Expr.app (renCanon t FF) (renCanon t FX)) (renCanon t X) = _
                            rw [hFFeq, hFFcid, hsim.pinnedRoles cidNatAdd .natAdd rfl, hXeq]; rfl
                          have hih := natOffsetOfArena_sound hsim hSuccLt hAddLt fuel fx FX hFX hAct.1.2
                          rcases hrX : natOffsetOfArena a fuel fx with ⟨stX, bX, kX, addX⟩
                          rw [hrX] at hih; dsimp only at hih ⊢
                          cases h2 : (stX == (2 : UInt32)) with
                          | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                          | false =>
                            rw [ite_false_fs]
                            cases h1 : (stX == (1 : UInt32)) with
                            | true =>
                              rw [ite_true_fs]; dsimp only
                              have hst1 : stX = (1 : UInt32) := (beqU32_eq_true _ _).mp h1
                              refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                              rw [hrcApp]; unfold natOffsetOf natOffsetAdd; simp only [↓reduceIte]
                              rcases hih.2 hst1 with ⟨hb0, hoX, _⟩ | ⟨hbNe, Base, hBD, hBA, hoX, _⟩
                              · left; exact ⟨hb0, by rw [hoX]; rfl, trivial⟩
                              · right; exact ⟨hbNe, Base, hBD, hBA, by rw [hoX]; rfl, trivial⟩
                            | false =>
                              rw [ite_false_fs]; dsimp only
                              have hst0 : stX = (0 : UInt32) := by
                                rcases natOffsetOfArena_status_dom a fuel fx with hs | hs | hs
                                · rw [hrX] at hs; exact hs
                                · rw [hrX] at hs; dsimp only at hs; rw [hs] at h1; exact absurd h1 (by decide)
                                · rw [hrX] at hs; dsimp only at hs; rw [hs] at h2; exact absurd h2 (by decide)
                              have ⟨hoX, _⟩ := hih.1 hst0
                              refine ⟨fun h => absurd h (by decide), fun _ => Or.inr ⟨hFX.ne_null, FX, hFX, hAct.1.2, ?_, ?_⟩⟩
                              · rw [hrcApp]; unfold natOffsetOf; simp only [↓reduceIte, hoX]; rfl
                              · rw [hrcApp]; unfold natOffsetAdd; simp only [↓reduceIte]
                        | false =>
                          rw [ite_false_fs]
                          cases hOob : Nat.ble a.env.consts.size (a.exprArg0 ff).toNat with
                          | true => rw [ite_true_fs]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                          | false =>
                            rw [ite_false_fs]
                            refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                            have hlt : (a.exprArg0 ff).toNat < a.env.consts.size := by
                              by_cases h : (a.exprArg0 ff).toNat < a.env.consts.size
                              · exact h
                              · exfalso; rw [Nat.ble_eq_true_of_le (by omega)] at hOob; exact Bool.noConfusion hOob
                            have hneA : a.env.keyOfCid (a.exprArg0 ff) ≠ natAddName := by
                              intro heq
                              have hcidEq := hsim.keyInj hlt hAddLt (heq.trans (hsim.pinnedRoles cidNatAdd .natAdd rfl).symm)
                              rw [hcidEq] at hAdd; exact absurd hAdd (by decide)
                            have hrcApp : renCanon t (.app (.app FF FX) X) =
                                .app (.app (.const (a.env.keyOfCid (a.exprArg0 ff)) usFF) (renCanon t FX)) (.lit (.natVal (a.exprNatVal arg))) := by
                              show Expr.app (Expr.app (renCanon t FF) (renCanon t FX)) (renCanon t X) = _
                              rw [hFFeq, hXeq]; rfl
                            rw [hrcApp]; unfold natOffsetOf natOffsetAdd
                            exact ⟨ite_eq_right hneA, ite_eq_right hneA⟩
                  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
                  | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                  | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htFApp] at ht; exact absurd ht (by decide)
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
          | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
          | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp] at ht; exact absurd ht (by decide)

private theorem u8_ofNat_toNat_eq_fs {b : UInt8} {n : Nat} (h : b.toNat = n) :
    UInt8.ofNat n = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (h ▸ b.toNat_lt), h]

private theorem decodeValidUtf8Nat_sound :
    ∀ (bs : List UInt8) (cps : List Nat),
      decodeValidUtf8Nat bs = some cps →
      ∃ cs : List Char, bs = cs.flatMap String.utf8EncodeChar ∧ cs.map Char.toNat = cps
  | [], cps, h => by cases h; exact ⟨[], rfl, rfl⟩
  | b0 :: rest, cps, h => by
    unfold decodeValidUtf8Nat at h; dsimp only at h
    by_cases h1 : Nat.blt b0.toNat 0x80 = true
    · rw [h1, ite_true_fs] at h
      have hlt : b0.toNat < 0x80 := Nat.le_of_ble_eq_true h1
      cases hd : decodeValidUtf8Nat rest with
      | none => rw [hd] at h; exact nomatch h
      | some cs' =>
        rw [hd] at h; injection h with hcps; subst hcps
        obtain ⟨cs, hbs, hmap⟩ := decodeValidUtf8Nat_sound rest cs' hd
        let c : Char := ⟨UInt32.ofNat b0.toNat, Or.inl (by rw [u32_ofNat_toNat_fs (by omega)]; omega)⟩
        have hcN : c.toNat = b0.toNat := u32_ofNat_toNat_fs (by omega)
        have henc : String.utf8EncodeChar c = [b0] := by
          change (if c.toNat ≤ 127 then [UInt8.ofNat c.toNat] else _) = [b0]
          rw [hcN, ite_eq_left (by omega), u8_ofNat_toNat_eq_fs rfl]
        exact ⟨c :: cs, by simp [List.flatMap_cons, henc, hbs], by simp [hcN, hmap]⟩
    · have h1f : Nat.blt b0.toNat 0x80 = false := Bool.eq_false_iff.mpr h1
      rw [h1f, ite_false_fs] at h
      by_cases h2 : (Nat.ble 0xC2 b0.toNat && Nat.ble b0.toNat 0xDF) = true
      · rw [h2, ite_true_fs] at h
        have ⟨h2a, h2b⟩ := (Bool.and_eq_true _ _).mp h2
        have hb0Lo : 0xC2 ≤ b0.toNat := Nat.le_of_ble_eq_true h2a
        have hb0Hi : b0.toNat ≤ 0xDF := Nat.le_of_ble_eq_true h2b
        cases rest with
        | nil => exact nomatch h
        | cons b1 rest1 =>
          dsimp only at h
          cases h2c : (Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF) with
          | false => rw [h2c] at h; exact nomatch h
          | true =>
            rw [h2c, ite_true_fs] at h
            have ⟨hb1Lo, hb1Hi⟩ := (Bool.and_eq_true _ _).mp h2c
            have h1Lo : 0x80 ≤ b1.toNat := Nat.le_of_ble_eq_true hb1Lo
            have h1Hi : b1.toNat ≤ 0xBF := Nat.le_of_ble_eq_true hb1Hi
            let cp := (b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)
            cases hd : decodeValidUtf8Nat rest1 with
            | none => rw [hd] at h; exact nomatch h
            | some cs' =>
              rw [hd] at h; injection h with hcps; subst hcps
              obtain ⟨cs, hbs, hmap⟩ := decodeValidUtf8Nat_sound rest1 cs' hd
              let c : Char := ⟨UInt32.ofNat cp, Or.inl (by rw [u32_ofNat_toNat_fs (by omega)]; omega)⟩
              have hcN : c.toNat = cp := u32_ofNat_toNat_fs (by omega)
              have henc : String.utf8EncodeChar c = [b0, b1] := by
                change (if c.toNat ≤ 127 then _ else if c.toNat ≤ 2047 then
                  [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)] else _) = [b0, b1]
                rw [hcN, ite_eq_right (by omega), ite_eq_left (by omega),
                    u8_ofNat_toNat_eq_fs (b := b0) (by dsimp only [cp]; omega),
                    u8_ofNat_toNat_eq_fs (b := b1) (by dsimp only [cp]; omega)]
              exact ⟨c :: cs, by simp [List.flatMap_cons, henc, hbs], by simp [hcN, hmap, cp]⟩
      · have h2f : (Nat.ble 0xC2 b0.toNat && Nat.ble b0.toNat 0xDF) = false := Bool.eq_false_iff.mpr h2
        rw [h2f, ite_false_fs] at h
        by_cases h3 : (Nat.ble 0xE0 b0.toNat && Nat.ble b0.toNat 0xEF) = true
        · rw [h3, ite_true_fs] at h
          have ⟨h3a, h3b⟩ := (Bool.and_eq_true _ _).mp h3
          have hb0Lo : 0xE0 ≤ b0.toNat := Nat.le_of_ble_eq_true h3a
          have hb0Hi : b0.toNat ≤ 0xEF := Nat.le_of_ble_eq_true h3b
          cases rest with
          | nil => exact nomatch h
          | cons b1 rest1 =>
            cases rest1 with
            | nil => exact nomatch h
            | cons b2 rest2 =>
              dsimp only at h
              cases h3c : (Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF && Nat.ble 0x80 b2.toNat && Nat.ble b2.toNat 0xBF) with
              | false => rw [h3c] at h; exact nomatch h
              | true =>
                rw [h3c, ite_true_fs] at h
                have ⟨h3c1, h3c4⟩ := (Bool.and_eq_true _ _).mp h3c
                have ⟨h3c2, h3c3⟩ := (Bool.and_eq_true _ _).mp h3c1
                have ⟨h3c0, h3c1'⟩ := (Bool.and_eq_true _ _).mp h3c2
                have h1Lo : 0x80 ≤ b1.toNat := Nat.le_of_ble_eq_true h3c0
                have h1Hi : b1.toNat ≤ 0xBF := Nat.le_of_ble_eq_true h3c1'
                have h2Lo : 0x80 ≤ b2.toNat := Nat.le_of_ble_eq_true h3c3
                have h2Hi : b2.toNat ≤ 0xBF := Nat.le_of_ble_eq_true h3c4
                let cp := (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
                cases h3r : (Nat.ble 0x800 cp && (Nat.blt cp 0xD800 || Nat.ble 0xE000 cp)) with
                | false => rw [h3r] at h; exact nomatch h
                | true =>
                  rw [h3r, ite_true_fs] at h
                  have ⟨hcpLoB, hcpSur⟩ := (Bool.and_eq_true _ _).mp h3r
                  have hcpLo : 0x800 ≤ cp := Nat.le_of_ble_eq_true hcpLoB
                  have hvalid : (UInt32.ofNat cp).toNat.isValidChar := by
                    rw [u32_ofNat_toNat_fs (by omega)]
                    rcases (Bool.or_eq_true _ _).mp hcpSur with hltD | hgeE
                    · exact Or.inl (Nat.le_of_ble_eq_true hltD)
                    · exact Or.inr ⟨Nat.le_of_ble_eq_true hgeE, by omega⟩
                  cases hd : decodeValidUtf8Nat rest2 with
                  | none => rw [hd] at h; exact nomatch h
                  | some cs' =>
                    rw [hd] at h; injection h with hcps; subst hcps
                    obtain ⟨cs, hbs, hmap⟩ := decodeValidUtf8Nat_sound rest2 cs' hd
                    let c : Char := ⟨UInt32.ofNat cp, hvalid⟩
                    have hcN : c.toNat = cp := u32_ofNat_toNat_fs (by omega)
                    have henc : String.utf8EncodeChar c = [b0, b1, b2] := by
                      change (if c.toNat ≤ 127 then _ else if c.toNat ≤ 2047 then _ else if c.toNat ≤ 65535 then
                        [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
                         UInt8.ofNat (c.toNat % 64 + 128)] else _) = [b0, b1, b2]
                      rw [hcN, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                          u8_ofNat_toNat_eq_fs (b := b0) (by dsimp only [cp]; omega),
                          u8_ofNat_toNat_eq_fs (b := b1) (by dsimp only [cp]; omega),
                          u8_ofNat_toNat_eq_fs (b := b2) (by dsimp only [cp]; omega)]
                    exact ⟨c :: cs, by simp [List.flatMap_cons, henc, hbs], by simp [hcN, hmap, cp]⟩
        · have h3f : (Nat.ble 0xE0 b0.toNat && Nat.ble b0.toNat 0xEF) = false := Bool.eq_false_iff.mpr h3
          rw [h3f, ite_false_fs] at h
          cases h4 : (Nat.ble 0xF0 b0.toNat && Nat.ble b0.toNat 0xF4) with
          | false => rw [h4] at h; exact nomatch h
          | true =>
            rw [h4, ite_true_fs] at h
            have ⟨h4a, h4b⟩ := (Bool.and_eq_true _ _).mp h4
            have hb0Lo : 0xF0 ≤ b0.toNat := Nat.le_of_ble_eq_true h4a
            have hb0Hi : b0.toNat ≤ 0xF4 := Nat.le_of_ble_eq_true h4b
            cases rest with
            | nil => exact nomatch h
            | cons b1 rest1 =>
              cases rest1 with
              | nil => exact nomatch h
              | cons b2 rest2 =>
                cases rest2 with
                | nil => exact nomatch h
                | cons b3 rest3 =>
                  dsimp only at h
                  cases h4c : (Nat.ble 0x80 b1.toNat && Nat.ble b1.toNat 0xBF && Nat.ble 0x80 b2.toNat &&
                      Nat.ble b2.toNat 0xBF && Nat.ble 0x80 b3.toNat && Nat.ble b3.toNat 0xBF) with
                  | false => rw [h4c] at h; exact nomatch h
                  | true =>
                    rw [h4c, ite_true_fs] at h
                    have ⟨h4c1, h3HiB⟩ := (Bool.and_eq_true _ _).mp h4c
                    have ⟨h4c2, h3LoB⟩ := (Bool.and_eq_true _ _).mp h4c1
                    have ⟨h4c3, h2HiB⟩ := (Bool.and_eq_true _ _).mp h4c2
                    have ⟨h4c4, h2LoB⟩ := (Bool.and_eq_true _ _).mp h4c3
                    have ⟨h1LoB, h1HiB⟩ := (Bool.and_eq_true _ _).mp h4c4
                    have h1Lo : 0x80 ≤ b1.toNat := Nat.le_of_ble_eq_true h1LoB
                    have h1Hi : b1.toNat ≤ 0xBF := Nat.le_of_ble_eq_true h1HiB
                    have h2Lo : 0x80 ≤ b2.toNat := Nat.le_of_ble_eq_true h2LoB
                    have h2Hi : b2.toNat ≤ 0xBF := Nat.le_of_ble_eq_true h2HiB
                    have h3Lo : 0x80 ≤ b3.toNat := Nat.le_of_ble_eq_true h3LoB
                    have h3Hi : b3.toNat ≤ 0xBF := Nat.le_of_ble_eq_true h3HiB
                    let cp := (b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 + (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
                    cases h4r : (Nat.ble 0x10000 cp && Nat.ble cp 0x10FFFF) with
                    | false => rw [h4r] at h; exact nomatch h
                    | true =>
                      rw [h4r, ite_true_fs] at h
                      have ⟨hcpLoB, hcpHiB⟩ := (Bool.and_eq_true _ _).mp h4r
                      have hcpLo : 0x10000 ≤ cp := Nat.le_of_ble_eq_true hcpLoB
                      have hcpHi : cp ≤ 0x10FFFF := Nat.le_of_ble_eq_true hcpHiB
                      have hvalid : (UInt32.ofNat cp).toNat.isValidChar := by
                        rw [u32_ofNat_toNat_fs (by omega)]; exact Or.inr ⟨by omega, by omega⟩
                      cases hd : decodeValidUtf8Nat rest3 with
                      | none => rw [hd] at h; exact nomatch h
                      | some cs' =>
                        rw [hd] at h; injection h with hcps; subst hcps
                        obtain ⟨cs, hbs, hmap⟩ := decodeValidUtf8Nat_sound rest3 cs' hd
                        let c : Char := ⟨UInt32.ofNat cp, hvalid⟩
                        have hcN : c.toNat = cp := u32_ofNat_toNat_fs (by omega)
                        have henc : String.utf8EncodeChar c = [b0, b1, b2, b3] := by
                          change (if c.toNat ≤ 127 then _ else if c.toNat ≤ 2047 then _ else if c.toNat ≤ 65535 then _ else
                            [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
                             UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)]) = [b0, b1, b2, b3]
                          rw [hcN, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                              u8_ofNat_toNat_eq_fs (b := b0) (by dsimp only [cp]; omega),
                              u8_ofNat_toNat_eq_fs (b := b1) (by dsimp only [cp]; omega),
                              u8_ofNat_toNat_eq_fs (b := b2) (by dsimp only [cp]; omega),
                              u8_ofNat_toNat_eq_fs (b := b3) (by dsimp only [cp]; omega)]
                        exact ⟨c :: cs, by simp [List.flatMap_cons, henc, hbs], by simp [hcN, hmap, cp]⟩

private theorem fastStrLitBytesLoop_eq (a : ConIxArena) (isScr : Bool) (off len : Nat) :
    ∀ (rem i : Nat) (acc : List UInt8) (ba : ByteArray),
      ba.data.toList = acc.reverse →
      (a.strLitBytesLoop isScr off len rem i ba).data.toList =
        fastStrLitBytesLoop a isScr off len rem i acc
  | 0, _, _, _, h => h
  | rem + 1, i, acc, ba, h => by
    unfold ConIxArena.strLitBytesLoop fastStrLitBytesLoop
    cases Nat.ble len i with
    | true => simp only [↓reduceIte]; exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply fastStrLitBytesLoop_eq a isScr off len rem (i + 1)
      simp [ByteArray.push, h]

private theorem matchCharListArena_sound {envAt : UInt32 → Env .anon} {a : ConIxArena}
    {t : ScopedFVarTable} (hi : ArenaInv a) (hsim : FastEnvSim a.env envAt) :
    ∀ (cps : List Nat) (e : ExprId) (E : Expr .anon),
      ExprDenotes a e E →
      matchCharListArena a cps e = true →
      LevelEquivExpr (Ix.Kernel.strLitToConstructorNatListFO cps) (renCanon t E)
  | [], e, E, hE, hm => by
    unfold matchCharListArena at hm
    cases hApp : (a.exprTag e != etagApp) with
    | true => rw [hApp] at hm; exact Bool.noConfusion hm
    | false =>
      rw [hApp] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have htApp : a.exprTag e = etagApp := u32_eq_of_bne_false_fs hApp
      have ⟨hm1, hm5⟩ := (Bool.and_eq_true _ _).mp hm
      have ⟨hm2, hm4⟩ := (Bool.and_eq_true _ _).mp hm1
      have ⟨hm3, haz⟩ := (Bool.and_eq_true _ _).mp hm2
      have ⟨hfnT, hfnC⟩ := (Bool.and_eq_true _ _).mp hm3
      cases hE with
      | @app _ fn arg F X _ _ ha0 ha1 hF hX =>
        rw [ha0] at hfnT hfnC haz; rw [ha1] at hm4 hm5
        cases hF with
        | const1 _ _ hfc0 hfc1 hu =>
          cases hX with
          | const0 _ _ hxc0 =>
            have hu0 := (hi.lvlInv.flagsSound hu).1 (hfc1 ▸ haz)
            rw [← hfc0, (beqU32_eq_true _ _).mp hfnC, hsim.pinnedRoles cidListNil .listNil rfl]
            rw [← hxc0, (beqU32_eq_true _ _).mp hm5, hsim.pinnedRoles cidChar .char rfl]
            exact .app (.const (fun φ => by simp [Level.EvalEqList, Level.eval, hu0 φ])) (.const (fun _ => trivial))
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
          | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
          | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [(beqU32_eq_true _ _).mp hm4] at ht; exact absurd ht (by decide)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _
        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [(beqU32_eq_true _ _).mp hfnT] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp] at ht; exact absurd ht (by decide)
  | cp :: rest, e, E, hE, hm => by
    unfold matchCharListArena at hm
    cases hApp : (a.exprTag e != etagApp) with
    | true => rw [hApp] at hm; exact Bool.noConfusion hm
    | false =>
      rw [hApp] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have htApp : a.exprTag e = etagApp := u32_eq_of_bne_false_fs hApp
      cases hE with
      | @app _ e1 tl E1 TL _ _ ha0 ha1 hE1 hTL =>
        rw [ha0, ha1] at hm
        cases hApp1 : (a.exprTag e1 != etagApp) with
        | true => rw [hApp1] at hm; exact Bool.noConfusion hm
        | false =>
          rw [hApp1] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
          have htApp1 : a.exprTag e1 = etagApp := u32_eq_of_bne_false_fs hApp1
          cases hE1 with
          | @app _ e2 chE E2 CHE _ _ hb0 hb1 hE2 hCHE =>
            rw [hb0, hb1] at hm
            cases hApp2 : (a.exprTag e2 != etagApp || a.exprTag chE != etagApp) with
            | true => rw [hApp2] at hm; exact Bool.noConfusion hm
            | false =>
              rw [hApp2] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
              have ⟨hApp2a, hApp2b⟩ := Bool.or_eq_false_iff.mp hApp2
              have htApp2 : a.exprTag e2 = etagApp := u32_eq_of_bne_false_fs hApp2a
              have htCh : a.exprTag chE = etagApp := u32_eq_of_bne_false_fs hApp2b
              cases hE2 with
              | @app _ cCons cChar CCONS CCHAR _ _ hc0 hc1 hCCons hCChar =>
                cases hCHE with
                | @app _ cOfNat nE COFNAT NE _ _ hd0 hd1 hCOfNat hNE =>
                  rw [hc0, hc1, hd0, hd1] at hm
                  cases hcond : (a.exprTag cCons == etagConst1 && a.exprArg0 cCons == cidListCons &&
                      a.lvlIsAlwaysZero (a.exprArg1 cCons) &&
                      a.exprTag cChar == etagConst0 && a.exprArg0 cChar == cidChar &&
                      a.exprTag cOfNat == etagConst0 && a.exprArg0 cOfNat == cidCharOfNat &&
                      isNatTag (a.exprTag nE) && Nat.beq (a.exprNatVal nE) cp) with
                  | false => rw [hcond] at hm; exact Bool.noConfusion hm
                  | true =>
                    rw [hcond, ite_true_fs] at hm
                    have ⟨h1, hcpEqB⟩ := (Bool.and_eq_true _ _).mp hcond
                    have ⟨h2, hnNat⟩ := (Bool.and_eq_true _ _).mp h1
                    have ⟨h3, hofC⟩ := (Bool.and_eq_true _ _).mp h2
                    have ⟨h4, hofT⟩ := (Bool.and_eq_true _ _).mp h3
                    have ⟨h5, hchC⟩ := (Bool.and_eq_true _ _).mp h4
                    have ⟨h6, hchT⟩ := (Bool.and_eq_true _ _).mp h5
                    have ⟨h7, haz⟩ := (Bool.and_eq_true _ _).mp h6
                    have ⟨hcsT, hcsC⟩ := (Bool.and_eq_true _ _).mp h7
                    have hNEq := hNE.nat_inv hnNat
                    have hcpEq : a.exprNatVal nE = cp := Nat.eq_of_beq_eq_true hcpEqB
                    have hih := matchCharListArena_sound (t := t) hi hsim rest tl TL hTL hm
                    cases hCCons with
                    | const1 _ _ hcs0 hcs1 hu =>
                      cases hCChar with
                      | const0 _ _ hch0 =>
                        cases hCOfNat with
                        | const0 _ _ hof0 =>
                          have hu0 := (hi.lvlInv.flagsSound hu).1 (hcs1 ▸ haz)
                          rw [← hcs0, (beqU32_eq_true _ _).mp hcsC, hsim.pinnedRoles cidListCons .listCons rfl]
                          rw [← hch0, (beqU32_eq_true _ _).mp hchC, hsim.pinnedRoles cidChar .char rfl]
                          rw [← hof0, (beqU32_eq_true _ _).mp hofC, hsim.pinnedRoles cidCharOfNat .charOfNat rfl]
                          rw [hNEq, hcpEq]
                          exact .app (.app (.app (.const (fun φ => by simp [Level.EvalEqList, Level.eval, hu0 φ]))
                            (.const (fun _ => trivial))) (.app (.const (fun _ => trivial)) .lit)) hih
                        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                        | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [(beqU32_eq_true _ _).mp hofT] at ht; exact absurd ht (by decide)
                      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [(beqU32_eq_true _ _).mp hchT] at ht; exact absurd ht (by decide)
                    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _
                    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [(beqU32_eq_true _ _).mp hcsT] at ht; exact absurd ht (by decide)
                | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
                | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htCh] at ht; exact absurd ht (by decide)
              | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
              | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
              | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
              | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp2] at ht; exact absurd ht (by decide)
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
          | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
          | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp1] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp] at ht; exact absurd ht (by decide)

theorem strLitMatchesOfList_sound {envAt : UInt32 → Env .anon} {a : ConIxArena}
    {t : ScopedFVarTable} (hi : ArenaInv a) (hsim : FastEnvSim a.env envAt)
    {strExpr otherExpr : ExprId} {StrE OtherE : Expr .anon}
    (hStr : ExprDenotes a strExpr StrE) (hOther : ExprDenotes a otherExpr OtherE)
    (hm : strLitMatchesOfList a strExpr otherExpr = true)
    {env : Env .anon} {d : Nat} (hsup : strLitSupported env = true) :
    KhmDefEq env d (renCanon t StrE) (renCanon t OtherE) := by
  unfold strLitMatchesOfList at hm
  cases h0 : (a.exprTag strExpr != etagStrLit || a.exprTag otherExpr != etagApp) with
  | true => rw [h0] at hm; exact Bool.noConfusion hm
  | false =>
    rw [h0] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have ⟨h0a, h0b⟩ := Bool.or_eq_false_iff.mp h0
    have htStr : a.exprTag strExpr = etagStrLit := u32_eq_of_bne_false_fs h0a
    have htApp : a.exprTag otherExpr = etagApp := u32_eq_of_bne_false_fs h0b
    cases hStr with
    | @strLit _ sh slen _ _ ha0S ha1S _ =>
      cases hOther with
      | @app _ fn arg F X _ _ ha0O ha1O hF hX =>
        rw [ha0S, ha1S, ha0O, ha1O] at hm
        cases h1 : (a.exprTag fn != etagConst0 || a.exprArg0 fn != cidStringOfList) with
        | true => rw [h1] at hm; exact Bool.noConfusion hm
        | false =>
          rw [h1] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
          have ⟨h1a, h1b⟩ := Bool.or_eq_false_iff.mp h1
          have htFn : a.exprTag fn = etagConst0 := by
            cases h : (a.exprTag fn == etagConst0) with
            | true => exact (beqU32_eq_true _ _).mp h
            | false =>
              have hne : (a.exprTag fn != etagConst0) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
              rw [hne] at h1a; exact Bool.noConfusion h1a
          have hcidFn : a.exprArg0 fn = cidStringOfList := by
            cases h : (a.exprArg0 fn == cidStringOfList) with
            | true => exact (beqU32_eq_true _ _).mp h
            | false =>
              have hne : (a.exprArg0 fn != cidStringOfList) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
              rw [hne] at h1b; exact Bool.noConfusion h1b
          cases hF with
          | const0 _ _ hfc0 =>
            let bs := fastStrLitBytesLoop a (isScratchHandle sh) (a.strOffAt sh).toNat slen.toNat slen.toNat 0 []
            cases hd : decodeValidUtf8Nat bs with
            | none => rw [hd] at hm; exact Bool.noConfusion hm
            | some cps =>
              rw [hd] at hm
              obtain ⟨cs, hbsEq, hmapEq⟩ := decodeValidUtf8Nat_sound bs cps hd
              have hleArg := matchCharListArena_sound (t := t) hi hsim cps arg X hX hm
              have hbaEq : a.strLitBytesLoop (isScratchHandle sh) (a.strOffAt sh).toNat slen.toNat slen.toNat 0 ByteArray.empty =
                  (String.ofList cs).toByteArray := by
                apply ByteArray.ext; apply Array.ext'
                rw [fastStrLitBytesLoop_eq a (isScratchHandle sh) (a.strOffAt sh).toNat slen.toNat slen.toNat 0 [] ByteArray.empty rfl]
                change bs = (String.ofList cs).toByteArray.data.toList
                rw [Ix.Kernel.string_toByteArray_data_toList_eq_utf8, String.toList_ofList, hbsEq]
              have hfrom : String.fromUTF8? (String.ofList cs).toByteArray = some (String.ofList cs) := by
                unfold String.fromUTF8?; rw [dite_eq_left (String.ofList cs).isValidUTF8]
                exact congrArg some (String.toByteArray_inj.mp rfl)
              have hstrEq : a.strLitToString strExpr = String.ofList cs := by
                unfold ConIxArena.strLitToString; dsimp only; rw [ha0S, ha1S, hbaEq, hfrom]
              have hlistEq : Ix.Kernel.strLitToConstructorNatListFO (md := .anon) cps =
                  Ix.Kernel.strLitList (a.strLitToString strExpr).toList := by
                rw [hstrEq, String.toList_ofList, ← hmapEq, Ix.Kernel.strLitToConstructorNatListFO_map_toNat]
              rw [hlistEq] at hleArg
              have hFullLE : LevelEquivExpr (strLitToConstructor (a.strLitToString strExpr))
                  (renCanon t (.app (.const (a.env.keyOfCid (a.exprArg0 fn)) []) X)) := by
                rw [Ix.Kernel.strLitToConstructor_eq, hcidFn, hsim.pinnedRoles cidStringOfList .stringOfList rfl]
                exact .app (.const (fun _ => trivial)) hleArg
              rw [← hfc0]
              exact .redL (.strLit hsup) hFullLE.to_khmDefEq
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
          | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
          | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htFn] at ht; exact absurd ht (by decide)
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htApp] at ht; exact absurd ht (by decide)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | proj _ ht _ _ _ _ _ _ => rw [htStr] at ht; exact absurd ht (by decide)


end Ix.ConIx.Verify
