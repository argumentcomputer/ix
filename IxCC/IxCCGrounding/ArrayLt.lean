import IxCC.Ground.ArrayLtCheck
import IxCCGrounding.ArrayFire

/-!
# `Array.getInternal` is in range under the grounding relation (`IxCCGrounding.ArrayLt`)

SrcEval's F6a traps at `Array.getInternal a i h` exactly when `i` is out of range. At every such
fire the grounding relation holds the proof argument's denotation `Xh`, a member of what
`i < a.size` denotes (`Fits` on `getInternal`'s stored type). The model has no law that makes an
inductive proposition empty, so the stored theorem `Array_getInternal_lt`
(`IxCC.Ground.ArrayLtCheck`) does the work: were `|xs| ≤ i`, its denotation applied to the
arguments, `Xh`, and the proof `pt` of `Nat.ble |xs| i = true` (which `Model.lit_ops` computes)
would be a member of what `False` denotes, which `Model.false_empty` makes empty.

* `ArrayLtStored` and `arrayLtStmtOk_of_check`: what `arrayLtStmtOkB` establishes.
* `getInternal_lt`: in any model, the index of a fitting `getInternal` application is in range.
* `ArrayNoTrap` and `arrayNoTrap_of_facts`: F6a never returns a trap on related, fitting
  arguments at the `Array` entries of `S`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels ArrayOp)

universe w

/-- The facts `arrayLtStmtOkB env ak lo kc kLt` decides: `Bool : Type`, `Bool.true : Bool`,
`Nat.ble` stored as a definition, `kc` of `Array.getInternal`'s type with in-range hypothesis `D3`,
and `kLt` a theorem stating `arrayLtTy` at `D3`. -/
structure ArrayLtStored (env : KEnv) (ak : ArrayKeys) (lo : ListOpsKeys) (kc kLt : KKey) :
    Prop where
  bool : ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? boolName = some (.indInfo cv caps) ∧ cv.levelParams = [] ∧
    cv.type = .sort (.succ .zero)
  bTrue : ∃ cv : ConstantVal .anon,
    env.find? boolTrueName = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧
    cv.type = .const boolName []
  ble : ∃ (cv : ConstantVal .anon) (v : KExpr) (hint : ReducibilityHint),
    env.find? natBleName = some (.defnInfo cv v hint) ∧ cv.levelParams = []
  thm : ∃ (ci : ConstantInfo .anon) (pC : LevelParam) (cvT : ConstantVal .anon) (pfT : KExpr)
      (pT : LevelParam) (D3 : KExpr) (m1 m2 m3 m4 : BinderMeta) (ms : List BinderMeta),
    env.find? kc = some ci ∧ ci.toConstantVal.levelParams = [pC] ∧
    D3.allLevelParamsDefined [pC] = true ∧
    ci.toConstantVal.type =
      .forallE (.sort (.succ (.param pC))) (.forallE (arrayAppK ak (.param pC) 0)
        (.forallE natK (.forallE D3 (.bvar 3) m4) m3) m2) m1 ∧
    env.find? kLt = some (.thmInfo cvT pfT) ∧ cvT.levelParams = [pT] ∧
    cvT.type = arrayLtTy ak lo (.param pT) (D3.instantiateLevelParams [pC] [.param pT]) ms

theorem arrayLtStmtOk_of_check {env : KEnv} {ak : ArrayKeys} {lo : ListOpsKeys} {kc kLt : KKey}
    (h : arrayLtStmtOkB env ak lo kc kLt = true) : ArrayLtStored env ak lo kc kLt := by
  unfold arrayLtStmtOkB arrayLtBasisB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hB, hT⟩, hBle⟩, hS⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · split at hB
    · rename_i cv caps hf
      simp only [decide_eq_true_eq] at hB
      exact ⟨cv, caps, hf, hB.1, hB.2⟩
    · cases hB
  · split at hT
    · rename_i cv hf
      simp only [decide_eq_true_eq] at hT
      exact ⟨cv, hf, hT.1, hT.2⟩
    · cases hT
  · split at hBle
    · rename_i cv v hint hf
      simp only [decide_eq_true_eq] at hBle
      exact ⟨cv, v, hint, hf, hBle⟩
    · cases hBle
  · split at hS
    · rename_i ci cvT pfT hfC hfT
      split at hS
      · rename_i pC pT hlC hlT
        simp only [Bool.and_eq_true] at hS
        obtain ⟨hTy, hS⟩ := hS
        obtain ⟨D3, m1, m2, m3, m4, hD, hCi⟩ := arrayOpTyOk_of_check hTy
        rw [hCi] at hS
        simp only [decide_eq_true_eq] at hS
        exact ⟨ci, pC, cvT, pfT, pT, D3, m1, m2, m3, m4, _, hfC, hlC, hD, hCi, hfT, hlT, hS⟩
      · cases hS
    · cases hS

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **The in-range lemma.** In any model, if `Array.getInternal`'s arguments — a type `A` of
universe 1, the array `arraySet A Xs` of members of `A`, the index `i`, and a proof argument `Xh` —
fit its stored type, then `i < |Xs|`. -/
theorem getInternal_lt {M : Model V env} (hL : LawsCore M) (hN : NatBasis env)
    (hE : EqBasis env) (hLB : ListBasis env) {ak : ArrayKeys} (hAB : ArrayBasis env ak)
    {lo : ListOpsKeys} (hLO : ListOpsStored env lo) {kc kLt : KKey}
    (hLt : ArrayLtStored env ak lo kc kLt) {φ : LevelParam → Nat} {ρ σ : BVarIdx → V}
    {R : KExpr} {ci : ConstantInfo .anon} (hfC : env.find? kc = some ci)
    (hφ0 : ∀ q ∈ ci.toConstantVal.levelParams, φ q = 0)
    {A : V} {Xs : List V} {i : Nat} {Xh : V} (hA1 : A ∈ˢ (univ 1 : V))
    (hXs : ∀ x ∈ Xs, x ∈ˢ A)
    (hFit : Fits M.cval env φ ρ ci.toConstantVal.type
      [A, arraySet M ak A Xs, litSet M (fun _ => 0) i, Xh] σ R) :
    i < Xs.length := by
  refine Nat.lt_of_not_le fun hge => ?_
  obtain ⟨⟨cvB, capsB, hfB, hlB, htB⟩, ⟨cvT, hfT, hlT, htT⟩, ⟨cvBle, vBle, hintBle, hfBle, hlBle⟩,
    ⟨ci', pC, cvL, pfL, pT, D3, m1, m2, m3, m4, ms, hfC', hlpC, hDef3, hCiTy, hfL, hlpL, hLTy⟩⟩ :=
    hLt
  rw [hfC] at hfC'
  cases hfC'
  have hφ0' : φ pC = 0 := hφ0 pC (by rw [hlpC]; exact List.mem_singleton_self _)
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  have hF0 := natFacts M hN φ0
  obtain ⟨cvA, capsA, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨cvTL, hintTL, _, _, hfTL, hlpTL, _⟩ := hAB.toList
  obtain ⟨ciLen, pLen, hfLen, hlpLen⟩ := hLO.kLength
  have ⟨ciEq, hfEq, hlEq, _⟩ := hE
  rw [hCiTy] at hFit
  cases hFit with
  | cons _ _ hF2 =>
  cases hF2 with
  | cons _ _ hF3 =>
  cases hF3 with
  | cons _ _ hF4 =>
  cases hF4 with
  | cons hD4 hXh _ =>
  have hXsA := arraySet_mem M hL.cval_params hLB hAB hA1 hXs
  have hD4T : Denotes M.cval env φ0
      (push (litSet M φ0 i) (push (arraySet M ak A Xs) (push A ρ)))
      (D3.instantiateLevelParams [pC] [.param pT]) _ :=
    den_inst_cv M hL.cval_params (ks := [pC]) (us := [.param pT]) (φ := φ0) (ψ := φ)
      (fun q hq => by
        rw [List.mem_singleton] at hq; subst hq
        simp [Level.substFn, Level.eval, φ0, hφ0'])
      hD4 hDef3
  -- `Bool : Type 0` and `Bool.true : Bool`
  have hB1 : M.cval boolName φ0 ∈ˢ (univ 1 : V) := by
    obtain ⟨TB, hTB, hmB⟩ := mem_key M hfB φ0 ρ0
    simp only [ConstantInfo.toConstantVal, htB] at hTB
    simpa [Level.eval] using den_sort.mp hTB ▸ hmB
  have hTm : M.cval boolTrueName φ0 ∈ˢ M.cval boolName φ0 := by
    obtain ⟨TT, hTT, hmT⟩ := mem_key M hfT φ0 ρ0
    simp only [ConstantInfo.toConstantVal, htT] at hTT
    rwa [(den_const0 hfB hlB).mp hTT] at hmT
  let ρ5 : BVarIdx → V :=
    push Xh (push (litSet M φ0 i) (push (arraySet M ak A Xs) (push A ρ)))
  -- `List.length (Array.toList a)` denotes the literal `|Xs|`
  have hLenD : Denotes M.cval env φ0 ρ5
      (.app (.app (.const lo.kLength [.param pT]) (.bvar 3)) (toListAppK ak (.param pT) 3 (.bvar 2)))
      (litSet M φ0 Xs.length) := by
    have hD : Denotes M.cval env φ0 ρ5
        (.app (.app (.const lo.kLength [.param pT]) (.bvar 3)) (toListAppK ak (.param pT) 3 (.bvar 2)))
        (app (app (M.cval lo.kLength φ0) A)
          (app (app (M.cval ak.toList φ0) A) (arraySet M ak A Xs))) :=
      .app (.app (den_const_p0 hL.cval_params hfLen hlpLen) .bvar)
        (.app (.app (den_const_p0 hL.cval_params hfTL hlpTL) .bvar) .bvar)
    let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1
    rwa [toList_arraySet M hL.cval_params hLB hAB hA1 hXs,
      show lo.kLength = hLOM.kLength from rfl, listLength_accel hLOM hXs] at hD
  -- `Nat.ble |Xs| i` denotes `Bool.true`
  have hBleK : Denotes M.cval env φ0 ρ5 (.const natBleName []) (M.cval natBleName φ0) :=
    (den_const0 hfBle hlBle).mpr rfl
  have hLitD : Denotes M.cval env φ0 ρ5
      (.app (.app (.const natBleName []) (.lit (.natVal Xs.length))) (.lit (.natVal i)))
      (app (app (M.cval natBleName φ0) (litSet M φ0 Xs.length)) (litSet M φ0 i)) :=
    .app (.app hBleK ((lit_den M hF0 ρ5 _ _).mpr rfl)) ((lit_den M hF0 ρ5 _ _).mpr rfl)
  have hTrue := M.lit_ops.2.2 natBleName Nat.ble (.tail _ (.head _)) cvBle vBle hintBle hfBle
    φ0 ρ5 Xs.length i _ hLitD
  simp only [show Nat.ble Xs.length i = true from Nat.ble_eq.mpr hge, ↓reduceIte] at hTrue
  rw [den_const0 hfT hlT] at hTrue
  have hBleD : Denotes M.cval env φ0 ρ5
      (.app (.app (.const natBleName [])
        (.app (.app (.const lo.kLength [.param pT]) (.bvar 3))
          (toListAppK ak (.param pT) 3 (.bvar 2)))) (.bvar 1))
      (M.cval boolTrueName φ0) := by
    rw [← hTrue]
    exact .app (.app hBleK hLenD) .bvar
  -- the hypothesis `Nat.ble |toList a| i = true` denotes `eqv true true`, which `pt` inhabits
  have hEqK : Denotes M.cval env φ0 ρ5 (.const eqName [.succ .zero])
      (M.cval eqName (Level.substFn φ0 [0] [.succ .zero])) := by
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φ0) (ρ := ρ5)
      (us := [.succ .zero]) hfEq (by rw [hlEq]; rfl)
    rwa [hlEq] at h1
  have hBoolD : Denotes M.cval env φ0 ρ5 (.const boolName []) (M.cval boolName φ0) :=
    (den_const0 hfB hlB).mpr rfl
  have hTrueD : Denotes M.cval env φ0 ρ5 (.const boolTrueName []) (M.cval boolTrueName φ0) :=
    (den_const0 hfT hlT).mpr rfl
  have hDom5 : Denotes M.cval env φ0 ρ5
      (eqE (.succ .zero) (.const boolName [])
        (.app (.app (.const natBleName [])
          (.app (.app (.const lo.kLength [.param pT]) (.bvar 3))
            (toListAppK ak (.param pT) 3 (.bvar 2)))) (.bvar 1))
        (.const boolTrueName []))
      (eqv (M.cval boolTrueName φ0) (M.cval boolTrueName φ0)) := by
    rw [← M.eq_equality (.succ .zero) φ0 ρ5 _ _ _ _ hEqK hB1 hTm hTm]
    exact .app (.app (.app hEqK hBoolD) hBleD) hTrueD
  -- apply the theorem's denotation: the result is a member of what `False` denotes
  obtain ⟨TT, hTT, hm⟩ := mem_key M hfL φ0 ρ
  simp only [ConstantInfo.toConstantVal, hLTy, arrayLtTy] at hTT
  obtain ⟨B1, hB1', hm1⟩ := app_mem_den_pi hTT (by rw [den_sort]; simp [Level.eval, φ0]) hm hA1
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1'
    (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar) hm1 hXsA
  obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2 (lit_mem M hF0 i)
  obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 hD4T hm3 hXh
  obtain ⟨B5, hB5, hm5⟩ := app_mem_den_pi hB4 hDom5 hm4 (pt_mem_eqv_self _)
  rw [M.false_empty _ _ _ hB5] at hm5
  exact not_mem_empty _ hm5

section Fire

variable {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

theorem ofOption_ne_trap {α : Type} (o : Option α) : IxCC.Sem.Result.ofOption o ≠ .trap := by
  cases o <;> simp [IxCC.Sem.Result.ofOption]

/-- F6a returns a trap only at `getInternal`. -/
theorem arrayValue_ne_trap {op : ArrayOp} (hop : op ≠ .getInternal) (ls : Levels) (sα : Slot)
    (vs : List Value) : p.arrayValue op ls sα vs ≠ .trap := by
  intro h
  unfold Program.arrayValue at h
  split at h
  · unfold Program.natRepValue at h
    (repeat' split at h) <;> simp_all [ofOption_ne_trap]
  · split at h
    · cases h
    · split at h <;> (repeat' split at h) <;> simp_all [ofOption_ne_trap]

/-- **F6a never traps at the `Array` entries of `S`** on value arguments related to sets that,
with the type parameter's set and any trailing proof argument, fit the entry's stored type. -/
def ArrayNoTrap (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : Prop :=
  ∀ c op thm, S c → p.table.resolveOf c = some (.array op thm) →
    ∀ (ls : Levels) (φ : LevelParam → Nat) (ci : ConstantInfo .anon)
      (ρ σ : BVarIdx → V) (R : KExpr) (sα : Slot) (A : V) (As toForceAs : List V)
      (vs : List Value),
      LvAt φ (lpsOf c) ls → env.find? (κ c) = some ci →
      ci.toConstantVal.levelParams = lpsOf c →
      Fits M.cval env φ ρ ci.toConstantVal.type As σ R →
      RelVs M p κ lpsOf S Ok vs toForceAs →
      ArrayForceAs op A As toForceAs →
      p.arrayValue op ls sα vs ≠ .trap

/-- **No `Array` trap under the checked facts**: `ArrayFacts` and, at every `getInternal` entry, a
stored in-range theorem (`ArrayLtStored`) give `ArrayNoTrap` in every model. -/
theorem arrayNoTrap_of_facts (hL : LawsCore M) (hN : NatBasis env) {aux : ArrayAuxKeys}
    (hAF : ArrayFacts p env κ lpsOf S aux)
    (hLt : ∀ c thm, S c → p.table.resolveOf c = some (.array .getInternal thm) →
      ∃ kLt, ArrayLtStored env aux.ak aux.lo (κ c) kLt) :
    ArrayNoTrap M p κ lpsOf S Ok := by
  intro c op thm hSc hr ls φ ci ρ σ R sα A As toForceAs vs hlv hfC hlps hFit hRelVs hAs htrap
  by_cases hop : op ≠ .getInternal
  · exact arrayValue_ne_trap hop ls sα vs htrap
  obtain rfl : op = .getInternal := Classical.not_not.mp hop
  obtain ⟨_, hE, hLB, hAB, hLC, hLO, hPins, _⟩ := hAF c _ thm hSc hr
  obtain ⟨kLt, hLtS⟩ := hLt c thm hSc hr
  have hls0 : ls = [0] := by
    refine Classical.byContradiction fun h0 => ?_
    have hb : (ls != [0]) = true := bne_iff_ne.mpr h0
    simp [Program.arrayValue, hb] at htrap
  subst hls0
  simp only [Program.arrayValue, show IxCC.Src.ArrayOp.isNatRep .getInternal = false from rfl,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at htrap
  simp only [ArrayForceAs] at hAs
  obtain ⟨Xh, rfl⟩ := hAs
  rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨_, _⟩⟩⟩
  · simp at htrap
  · simp at htrap
  · cases vi with
    | lit i =>
      cases hRelVs with
      | @cons _ _ Xa _ hRelA hrest1 =>
        cases hrest1 with
        | cons hRelI hnil =>
          cases hnil
          cases has : p.asArray? va with
          | none => simp [has] at htrap
          | some xs =>
            cases hxi : xs[i]? with
            | some x => simp [has, hxi] at htrap
            | none =>
              have hge : xs.length ≤ i := List.getElem?_eq_none_iff.mp hxi
              have hXi := relV_lit_eq hL hN (fun _ => 0) hRelI
              subst hXi
              obtain ⟨ci', pC, _, _, _, D3, m1, m2, m3, m4, _, hfC', hlpC, _, hCiTy, _⟩ :=
                hLtS.thm
              rw [hfC] at hfC'
              cases hfC'
              have hφ0 : φ pC = 0 := by
                have h := hlv 0 pC (by rw [← hlps, hlpC]; rfl)
                simpa using h
              obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
              have hFit' := hFit
              rw [hCiTy] at hFit'
              cases hFit' with
              | cons hD1 hA1 hF2 =>
                cases hF2 with
                | cons hD2 hXa _ =>
                  have hA1' : A ∈ˢ (univ 1 : V) := by
                    rw [den_sort.mp hD1] at hA1
                    simpa [Level.eval, hφ0] using hA1
                  have hArrD : Denotes M.cval env φ (push A ρ) (arrayAppK aux.ak (.param pC) 0)
                      (app (M.cval aux.ak.array (fun _ => 0)) A) := by
                    refine .app ?_ .bvar
                    have hc := Denotes.const (cval := M.cval) (env := env) (φ := φ)
                      (ρ := push A ρ) (us := [.param pC]) hfA
                      (by simp [ConstantInfo.toConstantVal, hlpA])
                    have heq : M.cval aux.ak.array (Level.substFn φ cvA.levelParams [.param pC]) =
                        M.cval aux.ak.array (fun _ => 0) :=
                      hL.cval_params aux.ak.array (.indInfo cvA caps) hfA _ _ fun q hq => by
                        simp only [ConstantInfo.toConstantVal, hlpA, List.mem_singleton] at hq
                        subst hq
                        rw [hlpA]; simp [Level.substFn, Level.eval, hφ0]
                    simpa [ConstantInfo.toConstantVal, heq] using hc
                  have hXa' : Xa ∈ˢ app (M.cval aux.ak.array (fun _ => 0)) A := by
                    rwa [Denotes_functional hD2 hArrD] at hXa
                  obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                    array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                  subst hXaEq
                  have hlt := getInternal_lt hL hN hE hLB hAB hLO hLtS hfC
                    (fun q hq => by
                      rw [hlpC, List.mem_singleton] at hq; subst hq; exact hφ0)
                    hA1' hXsMem hFit
                  rw [← relVs_length hRelXs] at hge
                  omega
    | _ => simp at htrap
  · simp at htrap

end Fire

end Sem

end IxCC.Grounding
