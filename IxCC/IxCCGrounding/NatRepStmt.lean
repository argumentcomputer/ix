import IxCCGrounding.NatRepModel
import IxCCGrounding.LimbFire

/-!
# The representation primitives' stored equations hold in every model
(`IxCCGrounding.NatRepStmt`)

`natRepStoredB` (`IxCC.Ground.ArrayCheck`) is sound: when it accepts, the four stored canonical
equations, read in any model `M` through `NatAccel` and the `UInt64` bridge, are `NatRepModel`'s
fields (`natRepModel_of_check`), so `toLimbs_model` and `ofLimbs_model` give the two primitives'
values on literals and on limb arrays.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel

universe w

section CheckSound

variable {env : KEnv}

theorem thm0_of_check {k : KKey} {n : Nat} {mk : List BinderMeta → KExpr}
    (h : thm0B env k n mk = true) :
    ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
      env.find? k = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧ cv.type = mk ms := by
  unfold thm0B at h
  split at h
  · rename_i cv pf hf
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact ⟨cv, pf, piMetas n cv.type, hf, h.1, h.2⟩
  · cases h

theorem const0Ty_of_check {k : KKey} {n : Nat} {mk : List BinderMeta → KExpr}
    (h : const0TyB env k n mk = true) :
    ∃ (ci : ConstantInfo .anon) (ms : List BinderMeta), env.find? k = some ci ∧
      ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = mk ms := by
  unfold const0TyB at h
  split at h
  · rename_i ci hf
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact ⟨ci, _, hf, h.1, h.2⟩
  · cases h

/-- What `natRepStoredB` decides. -/
structure NatRepStored (env : KEnv) (tk : TowKeys) (ak : ArrayKeys) (nk : NatRepKeys) : Prop where
  toTy : ∃ (ci : ConstantInfo .anon) (ms : List BinderMeta), env.find? nk.toLimbs = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = toTyK tk ak ms
  ofTy : ∃ (ci : ConstantInfo .anon) (ms : List BinderMeta), env.find? nk.ofLimbs = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = ofTyK tk ak ms
  toZero : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? nk.thmToZero = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = (fun _ => toZeroK tk ak nk.toLimbs) ms
  toSucc : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? nk.thmToSucc = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = toSuccK tk ak nk.toLimbs ms
  ofNil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? nk.thmOfNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = (fun _ => ofNilK tk ak nk.ofLimbs) ms
  ofCons : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? nk.thmOfCons = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = ofConsK tk ak nk.ofLimbs ms
  ops : ∀ o ∈ [IxCC.Src.PrimOp.add, .mul, .mod, .div], KeyStored env (primKey o)

/-- **`natRepStoredB` is sound.** -/
theorem natRepStored_of_check {tk : TowKeys} {ak : ArrayKeys} {nk : NatRepKeys}
    (h : natRepStoredB env tk ak nk = true) : NatRepStored env tk ak nk := by
  simp only [natRepStoredB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, hO⟩, hZ⟩, hS⟩, hN⟩, hC⟩, hops⟩ := h
  exact ⟨const0Ty_of_check hT, const0Ty_of_check hO, thm0_of_check hZ, thm0_of_check hS,
    thm0_of_check hN, thm0_of_check hC,
    fun o ho => keyStored_of (List.all_eq_true.mp hops o ho)⟩

end CheckSound

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

theorem size64_eq_limbRadix : size64 = limbRadix := rfl

/-- `UInt64`'s set lies in `Type`'s. -/
theorem uint64_mem_univ1 (M : Model V env) {tk : TowKeys} (hU : UInt64Basis env tk)
    (φ : LevelParam → Nat) : M.cval tk.ty φ ∈ˢ (univ 1 : V) := by
  obtain ⟨_, hfT, _, htT⟩ := hU.ty
  obtain ⟨T, hT, hm⟩ := mem_key M hfT φ (fun _ => empty)
  rw [htT] at hT
  simpa [Level.eval] using den_sort.mp hT ▸ hm

/-- **The stored equations in `M`**: `natRepStoredB`'s facts give `NatRepModel`. -/
theorem natRepModel_of_stored (M : Model V env) (hacc : NatAccel M) (hcv : CvalParams M)
    (hN : NatBasis env) (hE : EqBasis env) (hL : ListBasis env) {tk : TowKeys} {ak : ArrayKeys}
    {nk : NatRepKeys} {kB kR kS : KKey} (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hU : UInt64Basis env tk) (hA : ArrayBasis env ak) (hS : NatRepStored env tk ak nk)
    (φ : LevelParam → Nat) :
    NatRepModel M tk ak nk.toLimbs nk.ofLimbs φ := by
  have hF := natFacts M hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨ciT, hfT, hlpT, htT⟩ := hU.ty
  have hUD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (u64K tk) (M.cval tk.ty φ) :=
    fun _ => (den_const0 hfT hlpT).mpr rfl
  have hU1 := uint64_mem_univ1 M hU φ
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hA.array
  obtain ⟨cvM, _, _, hfM, hlpM, _⟩ := hA.arrayMk
  obtain ⟨cvTL, _, _, _, hfTL, hlpTL, _⟩ := hA.toList
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hL.list
  obtain ⟨ciNil, pNil, _, hfNil, hlpNil, _⟩ := hL.listNil
  obtain ⟨ciCons, pCons, _, _, _, hfCons, hlpCons, _⟩ := hL.listCons
  obtain ⟨ciON, _, hfON, hlON, _⟩ := hU.ofNat
  obtain ⟨ciTo, msTo, hfTo, hlTo, htTo⟩ := hS.toTy
  obtain ⟨ciOf, _, hfOf, hlOf, _⟩ := hS.ofTy
  obtain ⟨ciAdd, hfAdd, hlAdd⟩ := hS.ops .add (by simp)
  obtain ⟨ciMul, hfMul, hlMul⟩ := hS.ops .mul (by simp)
  obtain ⟨ciMod, hfMod, hlMod⟩ := hS.ops .mod (by simp)
  obtain ⟨ciDiv, hfDiv, hlDiv⟩ := hS.ops .div (by simp)
  have hListD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (listU64K tk)
      (app (M.cval listName (fun _ => 0)) (M.cval tk.ty φ)) :=
    fun ρ => .app ((den_const_zero1 hcv hfL hlpL).mpr rfl) (hUD ρ)
  have hTL : ∀ (ρ : BVarIdx → V) (a : KExpr) (X : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ (toListU64K tk ak a) (toListV M ak (M.cval tk.ty φ) X) :=
    fun ρ _ _ ha => .app (.app ((den_const_zero1 hcv hfTL hlpTL).mpr rfl) (hUD ρ)) ha
  have hMk : ∀ (ρ : BVarIdx → V) (l : KExpr) (X : V), Denotes M.cval env φ ρ l X →
      Denotes M.cval env φ ρ (mkU64K tk ak l)
        (app (app (M.cval ak.arrayMk (fun _ => 0)) (M.cval tk.ty φ)) X) :=
    fun ρ _ _ hl => .app (.app ((den_const_zero1 hcv hfM hlpM).mpr rfl) (hUD ρ)) hl
  have hNilD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ
      (.app (.const listNilName [.zero]) (u64K tk)) (listSet M (M.cval tk.ty φ) []) :=
    fun ρ => .app ((den_const_zero1 hcv hfNil hlpNil).mpr rfl) (hUD ρ)
  have hConsD : ∀ (ρ : BVarIdx → V) (h t : KExpr) (H T : V), Denotes M.cval env φ ρ h H →
      Denotes M.cval env φ ρ t T →
      Denotes M.cval env φ ρ (Expr.mkAppN (.const listConsName [.zero]) [u64K tk, h, t])
        (app (app (app (M.cval listConsName (fun _ => 0)) (M.cval tk.ty φ)) H) T) :=
    fun ρ _ _ _ _ hh ht => .app (.app (.app ((den_const_zero1 hcv hfCons hlpCons).mpr rfl)
      (hUD ρ)) hh) ht
  have hLit : ∀ (ρ : BVarIdx → V) (n : Nat), Denotes M.cval env φ ρ (litE n) (litSet M φ n) :=
    fun ρ n => (lit_den M hF ρ n _).mpr rfl
  have hPrim : ∀ {o : IxCC.Src.PrimOp} {ci : ConstantInfo .anon},
      env.find? (primKey o) = some ci → ci.toConstantVal.levelParams = [] →
      ∀ (ρ : BVarIdx → V) (a b : KExpr) (X Y : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ b Y →
      Denotes M.cval env φ ρ (Expr.mkAppN (.const (primKey o) []) [a, b])
        (app (app (M.cval (primKey o) φ) X) Y) :=
    fun hf hl _ _ _ _ _ ha hb => .app (.app ((den_const0 hf hl).mpr rfl) ha) hb
  have hToD : ∀ (ρ : BVarIdx → V) (a : KExpr) (X : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ (.app (.const nk.toLimbs []) a) (app (M.cval nk.toLimbs φ) X) :=
    fun _ _ _ ha => .app ((den_const0 hfTo hlTo).mpr rfl) ha
  have hOfD : ∀ (ρ : BVarIdx → V) (a : KExpr) (X : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ (.app (.const nk.ofLimbs []) a) (app (M.cval nk.ofLimbs φ) X) :=
    fun _ _ _ ha => .app ((den_const0 hfOf hlOf).mpr rfl) ha
  have hMod : ∀ a, app (app (M.cval (primKey .mod) φ) (litSet M φ a)) (litSet M φ limbRadix) =
      litSet M φ (a % size64) := fun a =>
    natPrimBin_accel M hacc hN (op := .mod) rfl hfMod hlMod φ (a := a) (b := limbRadix) rfl
  have hDiv : ∀ a, app (app (M.cval (primKey .div) φ) (litSet M φ a)) (litSet M φ limbRadix) =
      litSet M φ (a / size64) := fun a =>
    natPrimBin_accel M hacc hN (op := .div) rfl hfDiv hlDiv φ (a := a) (b := limbRadix) rfl
  have hOfNat : ∀ a, app (M.cval tk.ofNat φ) (litSet M φ (a % size64)) =
      towV M tk 64 size64 φ (a % size64) := fun a => by
    rw [ofNat_tow M hacc hN hE hBr φ, Nat.mod_mod]
  refine ⟨?toMem, ?toZero, ?toSucc, ?ofNil, ?ofCons⟩
  case toMem =>
    intro n
    obtain ⟨T, hT, hm⟩ := mem_key M hfTo φ ρ0
    rw [htTo] at hT
    obtain ⟨B, hB, hmB⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF n)
    have hB' : Denotes M.cval env φ (push (litSet M φ n) ρ0)
        (.app (.const ak.array [.zero]) (u64K tk))
        (app (M.cval ak.array (fun _ => 0)) (M.cval tk.ty φ)) :=
      .app ((den_const_zero1 hcv hfA hlpA).mpr rfl) (hUD _)
    rwa [Denotes_functional hB hB'] at hmB
  case toZero =>
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.toZero
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = toZeroK tk ak nk.toLimbs := hty
    rw [hty'] at hT
    obtain ⟨⟨x, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hT hm
    exact (Denotes_functional (hTL _ _ _ (hToD _ _ _ (hLit _ 0))) hxL).trans
      (Denotes_functional hxR (hNilD _))
  case toSucc =>
    intro n
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.toSucc
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = toSuccK tk ak nk.toLimbs ms := hty
    rw [hty'] at hT
    obtain ⟨B, hB, hmB⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF n)
    obtain ⟨⟨x, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hB hmB
    let ρ1 : BVarIdx → V := push (litSet M φ n) ρ0
    have hSn : Denotes M.cval env φ ρ1 (.app succK (.bvar 0)) (litSet M φ (n + 1)) :=
      .app ((hF.succD _ _).mpr rfl) .bvar
    have hl := Denotes_functional (hTL _ _ _ (hToD _ _ _ hSn)) hxL
    have hr := Denotes_functional hxR (hConsD _ _ _ _ _
      (.app ((den_const0 hfON hlON).mpr rfl) (hPrim hfMod hlMod _ _ _ _ _ hSn (hLit _ _)))
      (hTL _ _ _ (hToD _ _ _ (hPrim hfDiv hlDiv _ _ _ _ _ hSn (hLit _ _)))))
    rw [hl.trans hr, hMod, hDiv, hOfNat]
  case ofNil =>
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.ofNil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = ofNilK tk ak nk.ofLimbs := hty
    rw [hty'] at hT
    obtain ⟨⟨x, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hT hm
    exact (Denotes_functional (hOfD _ _ _ (hMk _ _ _ (hNilD _))) hxL).trans
      (Denotes_functional hxR (hLit _ 0))
  case ofCons =>
    intro x Xs hXs
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.ofCons
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = ofConsK tk ak nk.ofLimbs ms := hty
    rw [hty'] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF x)
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hListD _) hm1 (listSet_mem M hcv hL hU1 hXs)
    obtain ⟨⟨y, hyL, hyR⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
    let ρ2 : BVarIdx → V := push (listSet M (M.cval tk.ty φ) Xs) (push (litSet M φ x) ρ0)
    have hX : Denotes M.cval env φ ρ2 (.bvar 1) (litSet M φ x) := .bvar
    have hLs : Denotes M.cval env φ ρ2 (.bvar 0) (listSet M (M.cval tk.ty φ) Xs) := .bvar
    have hl := Denotes_functional (hOfD _ _ _ (hMk _ _ _ (hConsD _ _ _ _ _
      (.app ((den_const0 hfON hlON).mpr rfl) hX) hLs))) hyL
    have hr := Denotes_functional hyR (hPrim hfAdd hlAdd _ _ _ _ _
      (hPrim hfMod hlMod _ _ _ _ _ hX (hLit _ _))
      (hPrim hfMul hlMul _ _ _ _ _ (hLit _ _) (hOfD _ _ _ (hMk _ _ _ hLs))))
    have h := hl.trans hr
    have hx : app (M.cval tk.ofNat φ) (litSet M φ x) = towV M tk 64 size64 φ (x % size64) :=
      ofNat_tow M hacc hN hE hBr φ x
    rw [hx, hMod] at h
    exact h

end Sem

end IxCC.Grounding
