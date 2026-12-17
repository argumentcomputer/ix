import IxCCGrounding.NatRepModel
import IxCCGrounding.LimbFire

/-!
# The representation primitives' stored equations hold in every model
(`IxCCGrounding.NatRepStmt`)

`toLimbsStoredB`, `ofLimbsStoredB`, and `natRepStoredB` (`IxCC.Ground.ArrayCheck`) are sound:
when a primitive's check accepts, its stored canonical equations, read in any model `M` through
`NatAccel` and the `UInt64` bridge, give `ToLimbsModel` (`toLimbsModel_of_stored`) or
`OfLimbsModel` (`ofLimbsModel_of_stored`), combined as `NatRepModel` (`natRepModel_of_stored`),
so `toLimbs_model` and `ofLimbs_model` give each primitive's values on literals and on limb arrays.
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

/-- What `toLimbsStoredB` decides. -/
structure ToLimbsStored (env : KEnv) (tk : TowKeys) (ak : ArrayKeys)
    (kTo thmToZero thmToSucc : KKey) : Prop where
  toTy : ∃ (ci : ConstantInfo .anon) (ms : List BinderMeta), env.find? kTo = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = toTyK tk ak ms
  toZero : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? thmToZero = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = (fun _ => toZeroK tk ak kTo) ms
  toSucc : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? thmToSucc = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = toSuccK tk ak kTo ms
  ops : ∀ o ∈ [IxCC.Src.PrimOp.mod, .div], KeyStored env (primKey o)

/-- **`toLimbsStoredB` is sound.** -/
theorem toLimbsStored_of_check {tk : TowKeys} {ak : ArrayKeys} {kTo thmToZero thmToSucc : KKey}
    (h : toLimbsStoredB env tk ak kTo thmToZero thmToSucc = true) :
    ToLimbsStored env tk ak kTo thmToZero thmToSucc := by
  simp only [toLimbsStoredB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hT, hZ⟩, hS⟩, hops⟩ := h
  exact ⟨const0Ty_of_check hT, thm0_of_check hZ, thm0_of_check hS,
    fun o ho => keyStored_of (List.all_eq_true.mp hops o ho)⟩

/-- What `ofLimbsStoredB` decides. -/
structure OfLimbsStored (env : KEnv) (tk : TowKeys) (ak : ArrayKeys)
    (kOf thmOfNil thmOfCons : KKey) : Prop where
  ofTy : ∃ (ci : ConstantInfo .anon) (ms : List BinderMeta), env.find? kOf = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = ofTyK tk ak ms
  ofNil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? thmOfNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = (fun _ => ofNilK tk ak kOf) ms
  ofCons : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? thmOfCons = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      cv.type = ofConsK tk ak kOf ms
  ops : ∀ o ∈ [IxCC.Src.PrimOp.add, .mul, .mod], KeyStored env (primKey o)

/-- **`ofLimbsStoredB` is sound.** -/
theorem ofLimbsStored_of_check {tk : TowKeys} {ak : ArrayKeys} {kOf thmOfNil thmOfCons : KKey}
    (h : ofLimbsStoredB env tk ak kOf thmOfNil thmOfCons = true) :
    OfLimbsStored env tk ak kOf thmOfNil thmOfCons := by
  simp only [ofLimbsStoredB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hO, hN⟩, hC⟩, hops⟩ := h
  exact ⟨const0Ty_of_check hO, thm0_of_check hN, thm0_of_check hC,
    fun o ho => keyStored_of (List.all_eq_true.mp hops o ho)⟩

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

/-- **The stored `toLimbs` equations in `M`**: `toLimbsStoredB`'s facts give `ToLimbsModel`. -/
theorem toLimbsModel_of_stored (M : Model V env) (hacc : NatAccel M) (hcv : CvalParams M)
    (hN : NatBasis env) (hE : EqBasis env) (hL : ListBasis env) {tk : TowKeys} {ak : ArrayKeys}
    {kTo thmToZero thmToSucc kB kR kS : KKey} (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hU : UInt64Basis env tk) (hA : ArrayBasis env ak)
    (hS : ToLimbsStored env tk ak kTo thmToZero thmToSucc) (φ : LevelParam → Nat) :
    ToLimbsModel M tk ak kTo φ := by
  have hF := natFacts M hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨_, hfT, hlpT, _⟩ := hU.ty
  have hUD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (u64K tk) (M.cval tk.ty φ) :=
    fun _ => (den_const0 hfT hlpT).mpr rfl
  obtain ⟨_, _, _, hfA, hlpA, _⟩ := hA.array
  obtain ⟨_, _, _, _, hfTL, hlpTL, _⟩ := hA.toList
  obtain ⟨_, _, _, hfNil, hlpNil, _⟩ := hL.listNil
  obtain ⟨_, _, _, _, _, hfCons, hlpCons, _⟩ := hL.listCons
  obtain ⟨_, _, hfON, hlON, _⟩ := hU.ofNat
  obtain ⟨_, _, hfTo, hlTo, htTo⟩ := hS.toTy
  obtain ⟨_, hfMod, hlMod⟩ := hS.ops .mod (by simp)
  obtain ⟨_, hfDiv, hlDiv⟩ := hS.ops .div (by simp)
  have hTL : ∀ (ρ : BVarIdx → V) (a : KExpr) (X : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ (toListU64K tk ak a) (toListV M ak (M.cval tk.ty φ) X) :=
    fun ρ _ _ ha => .app (.app ((den_const_zero1 hcv hfTL hlpTL).mpr rfl) (hUD ρ)) ha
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
      Denotes M.cval env φ ρ (.app (.const kTo []) a) (app (M.cval kTo φ) X) :=
    fun _ _ _ ha => .app ((den_const0 hfTo hlTo).mpr rfl) ha
  have hMod : ∀ a, app (app (M.cval (primKey .mod) φ) (litSet M φ a)) (litSet M φ limbRadix) =
      litSet M φ (a % size64) := fun a =>
    natPrimBin_accel M hacc hN (op := .mod) rfl hfMod hlMod φ (a := a) (b := limbRadix) rfl
  have hDiv : ∀ a, app (app (M.cval (primKey .div) φ) (litSet M φ a)) (litSet M φ limbRadix) =
      litSet M φ (a / size64) := fun a =>
    natPrimBin_accel M hacc hN (op := .div) rfl hfDiv hlDiv φ (a := a) (b := limbRadix) rfl
  have hOfNat : ∀ a, app (M.cval tk.ofNat φ) (litSet M φ (a % size64)) =
      towV M tk 64 size64 φ (a % size64) := fun a => by
    rw [ofNat_tow M hacc hN hE hBr φ, Nat.mod_mod]
  refine ⟨?toMem, ?toZero, ?toSucc⟩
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
    obtain ⟨cv, pf, _, hf, _, hty⟩ := hS.toZero
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = toZeroK tk ak kTo := hty
    rw [hty'] at hT
    obtain ⟨⟨_, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hT hm
    exact (Denotes_functional (hTL _ _ _ (hToD _ _ _ (hLit _ 0))) hxL).trans
      (Denotes_functional hxR (hNilD _))
  case toSucc =>
    intro n
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.toSucc
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = toSuccK tk ak kTo ms := hty
    rw [hty'] at hT
    obtain ⟨B, hB, hmB⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF n)
    obtain ⟨⟨_, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hB hmB
    let ρ1 : BVarIdx → V := push (litSet M φ n) ρ0
    have hSn : Denotes M.cval env φ ρ1 (.app succK (.bvar 0)) (litSet M φ (n + 1)) :=
      .app ((hF.succD _ _).mpr rfl) .bvar
    have hl := Denotes_functional (hTL _ _ _ (hToD _ _ _ hSn)) hxL
    have hr := Denotes_functional hxR (hConsD _ _ _ _ _
      (.app ((den_const0 hfON hlON).mpr rfl) (hPrim hfMod hlMod _ _ _ _ _ hSn (hLit _ _)))
      (hTL _ _ _ (hToD _ _ _ (hPrim hfDiv hlDiv _ _ _ _ _ hSn (hLit _ _)))))
    rw [hl.trans hr, hMod, hDiv, hOfNat]

/-- **The stored `ofLimbs` equations in `M`**: `ofLimbsStoredB`'s facts give `OfLimbsModel`. -/
theorem ofLimbsModel_of_stored (M : Model V env) (hacc : NatAccel M) (hcv : CvalParams M)
    (hN : NatBasis env) (hE : EqBasis env) (hL : ListBasis env) {tk : TowKeys} {ak : ArrayKeys}
    {kOf thmOfNil thmOfCons kB kR kS : KKey} (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hU : UInt64Basis env tk) (hA : ArrayBasis env ak)
    (hS : OfLimbsStored env tk ak kOf thmOfNil thmOfCons) (φ : LevelParam → Nat) :
    OfLimbsModel M tk ak kOf φ := by
  have hF := natFacts M hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨_, hfT, hlpT, _⟩ := hU.ty
  have hUD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (u64K tk) (M.cval tk.ty φ) :=
    fun _ => (den_const0 hfT hlpT).mpr rfl
  have hU1 := uint64_mem_univ1 M hU φ
  obtain ⟨_, _, _, hfM, hlpM, _⟩ := hA.arrayMk
  obtain ⟨_, _, _, hfL, hlpL, _⟩ := hL.list
  obtain ⟨_, _, _, hfNil, hlpNil, _⟩ := hL.listNil
  obtain ⟨_, _, _, _, _, hfCons, hlpCons, _⟩ := hL.listCons
  obtain ⟨_, _, hfON, hlON, _⟩ := hU.ofNat
  obtain ⟨_, _, hfOf, hlOf, _⟩ := hS.ofTy
  obtain ⟨_, hfAdd, hlAdd⟩ := hS.ops .add (by simp)
  obtain ⟨_, hfMul, hlMul⟩ := hS.ops .mul (by simp)
  obtain ⟨_, hfMod, hlMod⟩ := hS.ops .mod (by simp)
  have hListD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (listU64K tk)
      (app (M.cval listName (fun _ => 0)) (M.cval tk.ty φ)) :=
    fun ρ => .app ((den_const_zero1 hcv hfL hlpL).mpr rfl) (hUD ρ)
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
  have hOfD : ∀ (ρ : BVarIdx → V) (a : KExpr) (X : V), Denotes M.cval env φ ρ a X →
      Denotes M.cval env φ ρ (.app (.const kOf []) a) (app (M.cval kOf φ) X) :=
    fun _ _ _ ha => .app ((den_const0 hfOf hlOf).mpr rfl) ha
  have hMod : ∀ a, app (app (M.cval (primKey .mod) φ) (litSet M φ a)) (litSet M φ limbRadix) =
      litSet M φ (a % size64) := fun a =>
    natPrimBin_accel M hacc hN (op := .mod) rfl hfMod hlMod φ (a := a) (b := limbRadix) rfl
  refine ⟨?ofNil, ?ofCons⟩
  case ofNil =>
    obtain ⟨cv, pf, _, hf, _, hty⟩ := hS.ofNil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = ofNilK tk ak kOf := hty
    rw [hty'] at hT
    obtain ⟨⟨_, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hT hm
    exact (Denotes_functional (hOfD _ _ _ (hMk _ _ _ (hNilD _))) hxL).trans
      (Denotes_functional hxR (hLit _ 0))
  case ofCons =>
    intro x Xs hXs
    obtain ⟨cv, pf, ms, hf, _, hty⟩ := hS.ofCons
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ0
    have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = ofConsK tk ak kOf ms := hty
    rw [hty'] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF x)
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hListD _) hm1 (listSet_mem M hcv hL hU1 hXs)
    obtain ⟨⟨_, hyL, hyR⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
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

/-- **The stored equations in `M`**: `natRepStoredB`'s facts give `NatRepModel`. -/
theorem natRepModel_of_stored (M : Model V env) (hacc : NatAccel M) (hcv : CvalParams M)
    (hN : NatBasis env) (hE : EqBasis env) (hL : ListBasis env) {tk : TowKeys} {ak : ArrayKeys}
    {nk : NatRepKeys} {kB kR kS : KKey} (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hU : UInt64Basis env tk) (hA : ArrayBasis env ak) (hS : NatRepStored env tk ak nk)
    (φ : LevelParam → Nat) :
    NatRepModel M tk ak nk.toLimbs nk.ofLimbs φ :=
  ⟨toLimbsModel_of_stored M hacc hcv hN hE hL hBr hU hA
      ⟨hS.toTy, hS.toZero, hS.toSucc, fun o ho => hS.ops o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl <;> simp)⟩ φ,
   ofLimbsModel_of_stored M hacc hcv hN hE hL hBr hU hA
      ⟨hS.ofTy, hS.ofNil, hS.ofCons, fun o ho => hS.ops o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with rfl | rfl | rfl <;> simp)⟩ φ⟩

end Sem

end IxCC.Grounding
