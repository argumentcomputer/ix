import IxCCGrounding.BigNatBridge

/-!
# F6l's meaning from the checked 64-bit limb facts (`IxCCGrounding.LimbFire`)

Connects `SrcEval`'s F6l firing (`Resolve.limb op thm`, `Program.limbValue`) to `LimbWord`'s
already-proved model-level acceleration theorems over `Ix.Kernel.Model`:
* `clz64_accel`
* `mulWide64_accel`
* `divWide64_accel` (with `divWide64_pf_pt` discharging the 4th proof argument `Xh = pt` via `M.graded`)
* `addCarry64_accel`
* `subBorrow64_accel`

Every premise is decided by the Boolean checker `limbB` (`limbFacts_of_check`) with zero new model
laws and zero constructor canonicity.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width LimbOp)

universe w

/-! ## Keys and stored-shape specifications for F6l -/

/-- Auxiliary kernel keys beyond `TowKeys` (`w64`) needed by `LimbWord`'s acceleration theorems. -/
structure LimbAuxKeys where
  lk : LimbKeys
  kB2N_F : KKey
  kB2N_T : KKey
  kCond_T : KKey
  kCond_F : KKey
  kLog2Thm : KKey
  deriving DecidableEq

/-- `Bool : Type 0` stored in `env` with no level parameters. -/
def BoolSortStored (env : KEnv) : Prop :=
  ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? boolKey = some (.indInfo cv caps) ∧ cv.levelParams = [] ∧
    cv.type = .sort (.succ .zero)

/-- `Prod.mk.{p0, p1} : ∀ (α : Type p0) (β : Type p1), α → β → @Prod.{p0, p1} α β` stored in `env`. -/
def ProdCtorTyStored (env : KEnv) (lk : LimbKeys) : Prop :=
  ∃ (cv : ConstantVal .anon) (p0 p1 : LevelParam) (mb1 mb2 mb3 mb4 : BinderMeta),
    env.find? lk.prodMk = some (.ctorInfo cv 2 2) ∧
    cv.levelParams = [p0, p1] ∧
    cv.type =
      .forallE (.sort (.succ (.param p0)))
        (.forallE (.sort (.succ (.param p1)))
          (.forallE (.bvar 1)
            (.forallE (.bvar 1)
              (.app (.app (.const lk.prodTy [.param p0, .param p1]) (.bvar 3)) (.bvar 2))
              mb4) mb3) mb2) mb1

/-- `divWide64`'s 4th binder domain is a 4-argument spine of a `Sort 0`-valued `LT.lt` constant
with graph-regime binders, so `M.graded` forces any fitting 4th argument to be `pt`. -/
def DivWidePfTy (env : KEnv) (kc : KKey) : Prop :=
  ∃ (ci : ConstantInfo .anon) (A1 A2 A3 C : KExpr) (m1 m2 m3 m4 : BinderMeta)
    (kLT : KKey) (ls : List Level) (a1 a2 : KExpr)
    (ciL : ConstantInfo .anon) (bs : List (KExpr × BinderMeta)),
    env.find? kc = some ci ∧
    ci.toConstantVal.type =
      .forallE A1 (.forallE A2 (.forallE A3
        (.forallE (Expr.mkAppN (.const kLT ls) [a1, a2, .bvar 2, .bvar 0]) C m4) m3) m2) m1 ∧
    env.find? kLT = some ciL ∧
    ls.length = ciL.toConstantVal.levelParams.length ∧
    ciL.toConstantVal.type = piTele bs (.sort .zero) ∧
    bs.length = 4 ∧
    ∀ bm ∈ bs, bm.2.pw = .never

/-- Program-level pins needed by `Program.limbValue` and `Program.mkProd?` / `Program.boolValue`. -/
structure LimbPinsOk (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat) (S : CId → Prop)
    (tk : TowKeys) (lk : LimbKeys) : Prop where
  uint64 : ∀ c, p.known.uint64 = some c → κ c = tk.ty
  bool : ∀ c, p.known.bool = some c → κ c = boolKey
  boolTrue : ∀ c, p.known.boolTrue = some c → S c ∧ lpsOf c = [] ∧ κ c = boolTrueName
  boolFalse : ∀ c, p.known.boolFalse = some c → S c ∧ lpsOf c = [] ∧ κ c = boolFalseName
  prodMk : ∀ c, p.known.prodMk = some c → S c ∧ κ c = lk.prodMk

/-- One 64-bit hardware limb entry's checked facts. -/
def LimbEntryFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (aux : LimbAuxKeys) (c : CId) (op : LimbOp) (thm : CId) : Prop :=
  (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    op.srcArity ≤ kPis ci.toConstantVal.type) ∧
  EqBasis env ∧ BoolBasis env ∧ BoolSortStored env ∧
  BoolToNatStored env aux.lk.boolToNat aux.kB2N_F aux.kB2N_T ∧
  CondNatStored env aux.lk.cond aux.kCond_T aux.kCond_F ∧
  Log2Stored env aux.lk aux.kLog2Thm ∧
  ProdCtorTyStored env aux.lk ∧
  (op = .divWide64 → DivWidePfTy env (κ c)) ∧
  ∃ tk, WidthFacts p env κ lpsOf S .w64 tk ∧ UInt64Basis env tk ∧
    LimbPinsOk p κ lpsOf S tk aux.lk ∧
    LimbStmt env tk aux.lk (κ c) (κ thm) op

/-- Every 64-bit limb entry in `S` has its checked facts. -/
def LimbFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (aux : LimbAuxKeys) : Prop :=
  ∀ c op thm, S c → p.table.resolveOf c = some (.limb op thm) →
    LimbEntryFacts p env κ lpsOf S aux c op thm

/-! ## Decidable checkers and soundness proofs -/

section Check

variable (env : KEnv)

def boolSortB : Bool :=
  match env.find? boolKey with
  | some (.indInfo cv _) => cv.levelParams.isEmpty && cv.type == .sort (.succ .zero)
  | _ => false

def uint64BasisB (tk : TowKeys) : Bool :=
  (match env.find? tk.ty with
    | some ci => ci.toConstantVal.levelParams.isEmpty &&
        ci.toConstantVal.type == .sort (.succ .zero)
    | none => false) &&
  (match env.find? tk.ofNat with
    | some ci =>
      ci.toConstantVal.levelParams.isEmpty &&
      match ci.toConstantVal.type with
      | .forallE (.const kN []) (.const kU []) _ => kN == natName && kU == tk.ty
      | _ => false
    | none => false)

def prodCtorTyB (lk : LimbKeys) : Bool :=
  match env.find? lk.prodMk with
  | some (.ctorInfo cv 2 2) =>
    match cv.levelParams with
    | [p0, p1] =>
      match cv.type with
      | .forallE (.sort (.succ (.param q0)))
          (.forallE (.sort (.succ (.param q1)))
            (.forallE (.bvar 1)
              (.forallE (.bvar 1)
                (.app (.app (.const kP [.param r0, .param r1]) (.bvar 3)) (.bvar 2)) _) _) _) _ =>
        q0 == p0 && q1 == p1 && kP == lk.prodTy && r0 == p0 && r1 == p1
      | _ => false
    | _ => false
  | _ => false

def divWidePfTyB (kc : KKey) : Bool :=
  match env.find? kc with
  | some ci =>
    match ci.toConstantVal.type with
    | .forallE _ (.forallE _ (.forallE _
        (.forallE (.app (.app (.app (.app (.const kLT ls) _) _) (.bvar 2)) (.bvar 0)) _ _) _) _) _ =>
      match env.find? kLT with
      | some ciL =>
        decide (ls.length = ciL.toConstantVal.levelParams.length) && lt4B ciL.toConstantVal.type
      | none => false
    | _ => false
  | none => false

def limbHeadB (k : KKey) (op : LimbOp) : Bool :=
  match env.find? k with
  | some ci => decide (ci.toConstantVal.levelParams = [] ∧ op.srcArity ≤ kPis ci.toConstantVal.type)
  | none => false

end Check

section CheckProgram

variable (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)

def limbPinsOkB (tk : TowKeys) (lk : LimbKeys) : Bool :=
  (match p.known.uint64 with | some c => decide (κ c = tk.ty) | none => true) &&
  (match p.known.bool with | some c => decide (κ c = boolKey) | none => true) &&
  (match p.known.boolTrue with
    | some c => decide (c ∈ Sl ∧ lpsOf c = [] ∧ κ c = boolTrueName) | none => true) &&
  (match p.known.boolFalse with
    | some c => decide (c ∈ Sl ∧ lpsOf c = [] ∧ κ c = boolFalseName) | none => true) &&
  (match p.known.prodMk with
    | some c => decide (c ∈ Sl ∧ κ c = lk.prodMk) | none => true)

/-- **The 64-bit hardware limb check** (`LimbFacts`, fail-closed): every `.limb` entry of `Sl`
satisfies all `LimbWord` bases, pins, and stored theorem shapes. -/
def limbB (aux : LimbAuxKeys) : Bool :=
  let hasLimb := Sl.any fun c =>
    match p.table.resolveOf c with
    | some (.limb ..) => true
    | _ => false
  if !hasLimb then true
  else
    let common :=
      eqBasisB env && boolBasisB env && boolSortB env &&
      boolToNatB env aux.lk.boolToNat aux.kB2N_F aux.kB2N_T &&
      condNatB env aux.lk.cond aux.kCond_T aux.kCond_F &&
      log2StoredB env aux.lk aux.kLog2Thm &&
      prodCtorTyB env aux.lk &&
      widthB p env κ lpsOf Sl .w64 &&
      match towKeys? p κ .w64 with
      | some tk => uint64BasisB env tk && limbPinsOkB p κ lpsOf Sl tk aux.lk
      | none => false
    common &&
    match towKeys? p κ .w64 with
    | some tk =>
      Sl.all fun c =>
        match p.table.resolveOf c with
        | some (.limb op thm) =>
          limbHeadB env (κ c) op &&
          (op != .divWide64 || divWidePfTyB env (κ c)) &&
          limbStmtB env tk aux.lk (κ c) (κ thm) op
        | _ => true
    | none => false

end CheckProgram

section CheckSound

variable {env : KEnv}

theorem boolSort_of_check (h : boolSortB env = true) : BoolSortStored env := by
  unfold boolSortB at h
  split at h
  · rename_i cv caps hf
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    exact ⟨cv, caps, hf, h.1, h.2⟩
  · cases h

theorem uint64Basis_of_check {tk : TowKeys} (h : uint64BasisB env tk = true) :
    UInt64Basis env tk := by
  unfold uint64BasisB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · split at h1
    · rename_i ci hf
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h1
      exact ⟨ci, hf, h1.1, h1.2⟩
    · cases h1
  · split at h2
    · rename_i ci hf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
      obtain ⟨hlp, hty⟩ := h2
      cases ht : ci.toConstantVal.type with
      | forallE d b mb =>
        rw [ht] at hty
        cases d with
        | const kN usN =>
          cases usN with
          | nil =>
            cases b with
            | const kU usU =>
              cases usU with
              | nil =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hty
                exact ⟨ci, mb, hf, hlp, by rw [ht, hty.1, hty.2]⟩
              | cons _ _ => simp at hty
            | _ => simp at hty
          | cons _ _ => simp at hty
        | _ => simp at hty
      | _ => rw [ht] at hty; simp at hty
    · cases h2

theorem prodCtorTy_of_check {lk : LimbKeys} (h : prodCtorTyB env lk = true) :
    ProdCtorTyStored env lk := by
  unfold prodCtorTyB at h
  split at h
  · rename_i cv hf
    cases hlp : cv.levelParams with
    | nil => rw [hlp] at h; cases h
    | cons p0 rest =>
      cases rest with
      | nil => rw [hlp] at h; cases h
      | cons p1 rest2 =>
        cases rest2 with
        | cons _ _ => rw [hlp] at h; cases h
        | nil =>
          rw [hlp] at h
          cases ht : cv.type with
          | forallE d1 b1 mb1 =>
            rw [ht] at h
            cases d1 with
            | sort u1 =>
              cases u1 with
              | succ u1' =>
                cases u1' with
                | param q0 =>
                  cases b1 with
                  | forallE d2 b2 mb2 =>
                    cases d2 with
                    | sort u2 =>
                      cases u2 with
                      | succ u2' =>
                        cases u2' with
                        | param q1 =>
                          cases b2 with
                          | forallE d3 b3 mb3 =>
                            cases d3 with
                            | bvar i3 =>
                              cases i3 with
                              | zero => cases h
                              | succ i3' =>
                                cases i3' with
                                | succ _ => cases h
                                | zero =>
                                  cases b3 with
                                  | forallE d4 b4 mb4 =>
                                    cases d4 with
                                    | bvar i4 =>
                                      cases i4 with
                                      | zero => cases h
                                      | succ i4' =>
                                        cases i4' with
                                        | succ _ => cases h
                                        | zero =>
                                          cases b4 with
                                          | app f4 a4 =>
                                            cases f4 with
                                            | app f5 a5 =>
                                              cases f5 with
                                              | const kP usP =>
                                                cases usP with
                                                | nil => cases h
                                                | cons l0 us1 =>
                                                  cases l0 with
                                                  | param r0 =>
                                                    cases us1 with
                                                    | nil => cases h
                                                    | cons l1 us2 =>
                                                      cases l1 with
                                                      | param r1 =>
                                                        cases us2 with
                                                        | cons _ _ => cases h
                                                        | nil =>
                                                          cases a5 with
                                                          | bvar j3 =>
                                                            match j3 with
                                                            | 3 =>
                                                              cases a4 with
                                                              | bvar j2 =>
                                                                match j2 with
                                                                | 2 =>
                                                                  simp only [Bool.and_eq_true,
                                                                    beq_iff_eq] at h
                                                                  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
                                                                    h5⟩ := h
                                                                  exact ⟨cv, p0, p1, mb1, mb2, mb3,
                                                                    mb4, hf, hlp, by
                                                                      rw [ht, h1, h2, h3, h4, h5]⟩
                                                                | 0 | 1 | _ + 3 => cases h
                                                              | _ => cases h
                                                            | 0 | 1 | 2 | _ + 4 => cases h
                                                          | _ => cases h
                                                      | _ => cases h
                                                  | _ => cases h
                                              | _ => cases h
                                            | _ => cases h
                                          | _ => cases h
                                    | _ => cases h
                                  | _ => cases h
                            | _ => cases h
                          | _ => cases h
                        | _ => cases h
                      | _ => cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | _ => cases h
          | _ => rw [ht] at h; cases h
  · cases h

theorem divWidePfTy_of_check {kc : KKey} (h : divWidePfTyB env kc = true) :
    DivWidePfTy env kc := by
  unfold divWidePfTyB at h
  split at h
  · rename_i ci hf
    split at h
    · rename_i A1 A2 A3 kLT ls a1 a2 C m4 m3 m2 m1 hty
      split at h
      · rename_i ciL hfL
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨bs, hbs, hbl, hbn⟩ := lt4_of h.2
        exact ⟨ci, A1, A2, A3, C, m1, m2, m3, m4, kLT, ls, a1, a2, ciL, bs,
          hf, hty, hfL, h.1, hbs, hbl, hbn⟩
      · cases h
    · cases h
  · cases h

theorem limbHead_of_check {k : KKey} {op : LimbOp} (h : limbHeadB env k op = true) :
    ∃ ci : ConstantInfo .anon, env.find? k = some ci ∧ ci.toConstantVal.levelParams = [] ∧
      op.srcArity ≤ kPis ci.toConstantVal.type := by
  unfold limbHeadB at h
  split at h
  · rename_i ci hf
    obtain ⟨hl, har⟩ := of_decide_eq_true h
    exact ⟨ci, hf, hl, har⟩
  · cases h

theorem limbPinsOk_of_check {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId}
    {tk : TowKeys} {lk : LimbKeys} (h : limbPinsOkB p κ lpsOf Sl tk lk = true) :
    LimbPinsOk p κ lpsOf (· ∈ Sl) tk lk := by
  unfold limbPinsOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · simp only [hc, decide_eq_true_eq] at h1; exact h1
  · simp only [hc, decide_eq_true_eq] at h2; exact h2
  · simp only [hc, decide_eq_true_eq] at h3; exact h3
  · simp only [hc, decide_eq_true_eq] at h4; exact h4
  · simp only [hc, decide_eq_true_eq] at h5; exact h5

/-- **`limbB` is sound**: it establishes `LimbFacts`. -/
theorem limbFacts_of_check {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId}
    {aux : LimbAuxKeys} (h : limbB p env κ lpsOf Sl aux = true) :
    LimbFacts p env κ lpsOf (· ∈ Sl) aux := by
  intro c op thm hc hr
  have hhas : (Sl.any fun c => match p.table.resolveOf c with | some (.limb ..) => true | _ => false) =
      true :=
    List.any_eq_true.mpr ⟨c, hc, by simp [hr]⟩
  unfold limbB at h
  simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hB⟩, hBS⟩, hBN⟩, hCN⟩, hLog⟩, hPC⟩, hW⟩, hU⟩, hAll⟩ := h
  cases htk : towKeys? p κ .w64 with
  | none => rw [htk] at hU; cases hU
  | some tk =>
    rw [htk] at hU hAll
    simp only [Bool.and_eq_true] at hU
    have hEntry := List.all_eq_true.mp hAll c hc
    simp only [hr, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hEntry
    obtain ⟨⟨hHead, hDiv⟩, hStmt⟩ := hEntry
    refine ⟨limbHead_of_check hHead, eqBasis_of_check hE, boolBasis_of_check hB,
      boolSort_of_check hBS, boolToNat_of_check hBN, condNat_of_check hCN,
      log2Stored_of_check hLog, prodCtorTy_of_check hPC, fun hEq => ?_,
      tk, width_of hW htk, uint64Basis_of_check hU.1, limbPinsOk_of_check hU.2,
      limbStmt_of_check hStmt⟩
    rcases hDiv with hne | hpf
    · exact absurd hEq hne
    · exact divWidePfTy_of_check hpf

end CheckSound

/-! ## Semantic lemmas and `limbFires_of_facts` -/

section Fire

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {strict : Bool} {M : Model V env} {p : Program}
  {κ : CId → KKey} {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop}

/-- **`divWide64`'s 4th proof argument is `pt`**, from `M.graded` and `Fits` (exact mirror of
`WordCanon.ltProp_pt`). -/
theorem divWide64_pf_pt (hgr : GradedLaw M.cval env) {kc : KKey} (hD : DivWidePfTy env kc)
    {ci : ConstantInfo .anon} (hf : env.find? kc = some ci)
    {φ : LevelParam → Nat} {ρ σ : BVarIdx → V} {R : KExpr} {Xhi Xlo Xd Xh : V}
    (hFits : Fits M.cval env φ ρ ci.toConstantVal.type [Xhi, Xlo, Xd, Xh] σ R) : Xh = pt := by
  obtain ⟨ci', A1, A2, A3, C, m1, m2, m3, m4, kLT, ls, a1, a2, ciL, bs,
    hf', htC, hfL, hlL, htL, hbl, hbn⟩ := hD
  rw [hf] at hf'; cases hf'
  have hg := (hgr _ (find_mem hf) φ ρ).1
  rw [htC] at hg hFits
  cases hFits with
  | cons hA1 h1 h2 =>
    cases h2 with
    | cons hA2 h2' h3 =>
      cases h3 with
      | cons hA3 h3' h4 =>
        cases h4 with
        | cons hA4 h4' _ =>
          have hg1 := (gradedBy_forallE hg).2 _ hA1 _ h1
          have hg2 := (gradedBy_forallE hg1).2 _ hA2 _ h2'
          have hg3 := (gradedBy_forallE hg2).2 _ hA3 _ h3'
          have hg4 := (gradedBy_forallE hg3).1
          obtain ⟨H, Xs, hH, hXs, rfl⟩ := (den_mkAppN [a1, a2, .bvar 2, .bvar 0]).mp hA4
          have hsp := spineMem_of_graded M [a1, a2, .bvar 2, .bvar 0] hg4 hH hXs
          have hc : Denotes M.cval env φ (push Xd (push Xlo (push Xhi ρ))) (.const kLT ls)
              (M.cval kLT (Level.substFn φ ciL.toConstantVal.levelParams ls)) :=
            Denotes.const hfL hlL
          obtain rfl := Denotes_functional hH hc
          obtain ⟨T, hT, hm⟩ := mem_key M hfL (Level.substFn φ ciL.toConstantVal.levelParams ls)
            (fun _ => empty)
          rw [htL] at hT
          have hlX : Xs.length = bs.length := (denotesList_length hXs).trans (by simp [hbl])
          obtain ⟨-, Rr, hRr, hmem⟩ := fits_of_spineMem M bs (.sort .zero) hT hm hsp hlX
            (fun bm hbm => never_regime (hbn bm hbm))
          rw [den_sort.mp hRr] at hmem
          simp only [Level.eval] at hmem
          rw [univ_zero] at hmem
          exact eq_pt_of_mem_univZero hmem h4'

/-- A `Bool` constructor value read by `asBool?` relates only to `boolSet M φ b`. -/
theorem relV_asBool (hcv : CvalParams M) (hB : BoolBasis env)
    (hBT : ∀ c, p.known.boolTrue = some c → κ c = boolTrueName)
    (hBF : ∀ c, p.known.boolFalse = some c → κ c = boolFalseName)
    {v : Value} {X : V} {b : Bool}
    (hv : RelVS strict M p κ lpsOf S Ok v X) (hb : p.asBool? v = some b) (φ : LevelParam → Nat) :
    X = boolSet M φ b := by
  unfold Program.asBool? at hb
  split at hb
  · rename_i c
    cases hv with
    | @con _ _ _ _ ψ cvC np nf Ps Fs _ _ _ _ _ hf _ _ hPs hFs _ _ =>
      cases hPs; cases hFs
      simp only [List.nil_append, List.foldl_nil]
      split at hb
      · rename_i ht
        simp only [Option.some.injEq] at hb
        subst hb
        have hkc := hBT c (beq_iff_eq.mp ht).symm
        obtain ⟨cvT, hfT, hlT, -⟩ := hB.bTrue
        rw [hkc] at hf ⊢
        exact hcv boolTrueName (.ctorInfo cvT 0 0) hfT ψ φ (by simp [ConstantInfo.toConstantVal, hlT])
      · split at hb
        · rename_i hf0
          simp only [Option.some.injEq] at hb
          subst hb
          have hkc := hBF c (beq_iff_eq.mp hf0).symm
          obtain ⟨cvF, hfF, hlF, -⟩ := hB.bFalse
          rw [hkc] at hf ⊢
          exact hcv boolFalseName (.ctorInfo cvF 0 0) hfF ψ φ (by simp [ConstantInfo.toConstantVal, hlF])
        · cases hb
  · cases hb

/-- `Program.boolValue b` relates to `boolSet M φ b`. -/
theorem relV_boolValue (hB : BoolBasis env)
    (hBT : ∀ c, p.known.boolTrue = some c → S c ∧ lpsOf c = [] ∧ κ c = boolTrueName)
    (hBF : ∀ c, p.known.boolFalse = some c → S c ∧ lpsOf c = [] ∧ κ c = boolFalseName)
    {b : Bool} {v : Value} (hv : p.boolValue b = .ok v) (φ : LevelParam → Nat) :
    RelVS strict M p κ lpsOf S Ok v (boolSet M φ b) := by
  unfold Program.boolValue at hv
  cases b with
  | true =>
    simp only [↓reduceIte] at hv
    cases hc : p.known.boolTrue with
    | none => rw [hc] at hv; cases hv
    | some c =>
      rw [hc] at hv
      simp only [IxCC.Sem.Result.ok.injEq] at hv
      subst hv
      obtain ⟨hSc, hl0, hkc⟩ := hBT c hc
      obtain ⟨cvT, hfT, -, -⟩ := hB.bTrue
      have hlv : LvAt φ (lpsOf c) [] := by rw [hl0]; intro i q h; simp at h
      have h := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
        (c := c) (ls := []) (ps := []) (fs := []) (φ := φ) (Ps := []) (Fs := [])
        (ρ := fun _ => empty) hSc hlv (by rw [hkc]; exact hfT) rfl rfl .nil .nil .nil (.inl hl0)
      simpa [boolSet, hkc] using h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    cases hc : p.known.boolFalse with
    | none => rw [hc] at hv; cases hv
    | some c =>
      rw [hc] at hv
      simp only [IxCC.Sem.Result.ok.injEq] at hv
      subst hv
      obtain ⟨hSc, hl0, hkc⟩ := hBF c hc
      obtain ⟨cvF, hfF, -, -⟩ := hB.bFalse
      have hlv : LvAt φ (lpsOf c) [] := by rw [hl0]; intro i q h; simp at h
      have h := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
        (c := c) (ls := []) (ps := []) (fs := []) (φ := φ) (Ps := []) (Fs := [])
        (ρ := fun _ => empty) hSc hlv (by rw [hkc]; exact hfF) rfl rfl .nil .nil .nil (.inl hl0)
      simpa [boolSet, hkc] using h

/-- `Program.mkProd? cA cB va vb` relates to `prodV M lk.prodMk cvP.levelParams φ XA XB Xa Xb`. -/
theorem relV_mkProd (hcv : CvalParams M) {lk : LimbKeys} (hPC : ProdCtorTyStored env lk)
    {cvP : ConstantVal .anon} (hfP : env.find? lk.prodMk = some (.ctorInfo cvP 2 2))
    (hPM : ∀ c, p.known.prodMk = some c → S c ∧ κ c = lk.prodMk)
    (hOkPM : ∀ c, p.known.prodMk = some c → Ok c [0, 0])
    {cA cB : CId} {ciA ciB : ConstantInfo .anon}
    (hfA : env.find? (κ cA) = some ciA) (hlA : ciA.toConstantVal.levelParams = [])
    (htA : ciA.toConstantVal.type = .sort (.succ .zero))
    (hfB : env.find? (κ cB) = some ciB) (hlB : ciB.toConstantVal.levelParams = [])
    (htB : ciB.toConstantVal.type = .sort (.succ .zero))
    {va vb v : Value} {Xa Xb : V} (φ : LevelParam → Nat)
    (hva : RelVS strict M p κ lpsOf S Ok va Xa) (hvb : RelVS strict M p κ lpsOf S Ok vb Xb)
    (hXa : Xa ∈ˢ M.cval (κ cA) φ) (hXb : Xb ∈ˢ M.cval (κ cB) φ)
    (hmk : p.mkProd? cA cB va vb = some v) :
    RelVS strict M p κ lpsOf S Ok v
      (prodV M lk.prodMk cvP.levelParams φ (M.cval (κ cA) φ) (M.cval (κ cB) φ) Xa Xb) := by
  obtain ⟨cvP', p0, p1, mb1, mb2, mb3, mb4, hfP', hlpP', htyP'⟩ := hPC
  rw [hfP] at hfP'
  cases hfP'
  unfold Program.mkProd? at hmk
  simp only [Option.bind_eq_bind, Option.pure_def] at hmk
  cases hc : p.known.prodMk with
  | none => rw [hc] at hmk; cases hmk
  | some cPM =>
    rw [hc] at hmk
    simp only [Option.bind_some, Option.some.injEq] at hmk
    subst hmk
    obtain ⟨hSPM, hkPM⟩ := hPM cPM hc
    have hOk := hOkPM cPM hc
    have hlv0 : LvAt (fun _ => 0) (lpsOf cPM) [0, 0] := by
      intro i q _
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    have hA1 : M.cval (κ cA) φ ∈ˢ (univ 1 : V) := by
      obtain ⟨T, hT, hm⟩ := mem_key M hfA φ (fun _ => empty)
      rw [htA] at hT
      simpa [Level.eval] using den_sort.mp hT ▸ hm
    have hB1 : M.cval (κ cB) φ ∈ˢ (univ 1 : V) := by
      obtain ⟨T, hT, hm⟩ := mem_key M hfB φ (fun _ => empty)
      rw [htB] at hT
      simpa [Level.eval] using den_sort.mp hT ▸ hm
    have hU : ∀ (q : LevelParam) (ρ' : BVarIdx → V),
        Denotes M.cval env (fun _ => 0) ρ' (.sort (.succ (.param q))) (univ 1) := by
      intro q ρ'; rw [den_sort]; simp [Level.eval]
    have hFitP : Fits M.cval env (fun _ => 0) (fun _ => empty) cvP.type
        ([M.cval (κ cA) φ, M.cval (κ cB) φ] ++ [Xa, Xb])
        (push Xb (push Xa (push (M.cval (κ cB) φ) (push (M.cval (κ cA) φ) (fun _ => empty)))))
        (.app (.app (.const lk.prodTy [.param p0, .param p1]) (.bvar 3)) (.bvar 2)) := by
      rw [htyP']
      exact .cons (hU p0 _) hA1
        (.cons (hU p1 _) hB1
          (.cons (.bvar (i := 1)) hXa
            (.cons (.bvar (i := 1)) hXb .nil)))
    have hRelA : RelSlotS strict M p κ lpsOf S Ok (.val (.irr (some (.const cA [])) [] []))
        (M.cval (κ cA) φ) :=
      .val (.irr (φ := φ) (lps := []) (σ := []) (ρk := fun _ => empty) (e := .const (κ cA) [])
        (by intro i q h; simp at h) .nil
        (.const rfl (by intro _ _ _ h; simp at h))
        ((den_const0 hfA hlA).mpr rfl))
    have hRelB : RelSlotS strict M p κ lpsOf S Ok (.val (.irr (some (.const cB [])) [] []))
        (M.cval (κ cB) φ) :=
      .val (.irr (φ := φ) (lps := []) (σ := []) (ρk := fun _ => empty) (e := .const (κ cB) [])
        (by intro i q h; simp at h) .nil
        (.const rfl (by intro _ _ _ h; simp at h))
        ((den_const0 hfB hlB).mpr rfl))
    have hCvalEq : M.cval lk.prodMk (Level.substFn φ cvP.levelParams [.zero, .zero]) =
        M.cval lk.prodMk (fun _ => 0) :=
      hcv lk.prodMk (.ctorInfo cvP 2 2) hfP _ _ fun q hq => by
        simp only [ConstantInfo.toConstantVal, hlpP', List.mem_cons, List.mem_nil_iff,
          or_false] at hq
        rw [hlpP']
        rcases hq with rfl | rfl
        · simp [Level.substFn, Level.eval]
        · by_cases h01 : q = p0
          · simp [Level.substFn, Level.eval, h01]
          · simp [Level.substFn, Level.eval]
    have hCon := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
      (c := cPM) (ls := [0, 0])
      (ps := [.val (.irr (some (.const cA [])) [] []), .val (.irr (some (.const cB [])) [] [])])
      (fs := [va, vb]) (φ := fun _ => 0) (cvC := cvP) (np := 2) (nf := 2)
      (Ps := [M.cval (κ cA) φ, M.cval (κ cB) φ]) (Fs := [Xa, Xb])
      (ρ := fun _ => empty) hSPM hlv0 (by rw [hkPM]; exact hfP) rfl rfl
      (.cons hRelA (.cons hRelB .nil)) (.cons hva (.cons hvb .nil)) hFitP (.inr hOk)
    simp only [prodV, hCvalEq]
    rwa [hkPM] at hCon

/-- **F6l's meaning from the checked 64-bit limb facts (`LimbFacts`).** -/
theorem limbFires_of_facts (hL : LawsCore M) (hPL : ProjLaw M.cval env)
    (hgr : GradedLaw M.cval env) (hN : NatBasis env) {aux : LimbAuxKeys}
    (hLF : LimbFacts p env κ lpsOf S aux)
    (hOkPM : ∀ c, p.known.prodMk = some c → Ok c [0, 0]) :
    LimbFiresS strict M p κ lpsOf S Ok := by
  intro c op thm hSc hr
  obtain ⟨hHead, hE, hB, hBS, hBN, hCN, hLog, hPC, hDivPf, tk, hW, hU64, hPins, hStmt⟩ :=
    hLF c op thm hSc hr
  refine ⟨hHead, ?_⟩
  intro φ ci ρ σ R args As toForce toForceAs vs v hfC hFit _ _ hRelVs hAs hlv
  obtain ⟨kB, kR, kS, hBr⟩ := hW.bridge
  obtain ⟨ta, hT⟩ := hW.tower
  have ⟨cvP, p0, p1, mb1, mb2, mb3, mb4, hfP, hlpP, htyP⟩ := hPC
  have hlP2 : cvP.levelParams.length = 2 := by rw [hlpP]; rfl
  obtain ⟨ciU64, hfU64, hlU64, htU64⟩ := hU64.ty
  obtain ⟨cvB, capsB, hfBool, hlBool, htBool⟩ := hBS
  have hModLt : ∀ n : Nat, n % size64 < size64 := fun n => Nat.mod_lt n (Width.size_pos .w64)
  cases op with
  | clz64 =>
    simp only [LimbForceAs, reduceCtorEq, ↓reduceIte] at hAs
    subst hAs
    rcases vs with _ | ⟨vx, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    · simp [Program.limbValue] at hlv
    · cases hRelVs with
      | cons hRelX hnil =>
        cases hnil
        simp only [Program.limbValue, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlv
        cases hwx : p.asWord? .w64 vx with
        | none => simp [hwx] at hlv
        | some x =>
          simp only [hwx] at hlv
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hwx
          have hXeq := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRelX hwx φ
          subst hXeq
          have hmk := ofOption_eq_ok.mp hlv
          have hresLt : (if x == 0 then 64 else 63 - Nat.log2 x) < Width.size .w64 := by
            split <;> (simp only [Width.size, Width.bits]; omega)
          simp only [List.foldl_cons, List.foldl_nil]
          change RelVS strict M p κ lpsOf S Ok v (app (M.cval (κ c) φ) (towV M tk 64 size64 φ x))
          rw [clz64_accel M hL.nat_accel hN hB hE hBr hCN hLog hStmt φ hxs]
          exact relV_mkWord hL.nat_accel hN hgr hBr hT hW.pins hW.inS hresLt hmk φ
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
  | mulWide64 =>
    simp only [LimbForceAs, reduceCtorEq, ↓reduceIte] at hAs
    subst hAs
    rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · cases hRelVs with
      | cons hRelX hrest =>
        cases hrest with
        | cons hRelY hnil =>
          cases hnil
          simp only [Program.limbValue, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlv
          cases hwx : p.asWord? .w64 vx with
          | none => simp [hwx] at hlv
          | some x =>
            cases hwy : p.asWord? .w64 vy with
            | none => simp [hwx, hwy] at hlv
            | some y =>
              cases hcU : p.known.uint64 with
              | none => simp [hwx, hwy, hcU] at hlv
              | some cU64 =>
                simp only [hwx, hwy, hcU] at hlv
                have hdo := ofOption_eq_ok.mp hlv
                simp only [Option.bind_eq_bind] at hdo
                cases hlo : p.mkWord? .w64 ((x * y) % Width.size .w64) with
                | none => rw [hlo] at hdo; cases hdo
                | some vlo =>
                  rw [hlo] at hdo; simp only [Option.bind_some] at hdo
                  cases hhi : p.mkWord? .w64 ((x * y) / Width.size .w64) with
                  | none => rw [hhi] at hdo; cases hdo
                  | some vhi =>
                    rw [hhi] at hdo; simp only [Option.bind_some] at hdo
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hwx
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hwy
                    have hXeq := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRelX hwx φ
                    have hYeq := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRelY hwy φ
                    subst hXeq hYeq
                    have hloLt : (x * y) % size64 < size64 := hModLt _
                    have hhiLt : (x * y) / size64 < size64 := by
                      have hsz : Width.w64.size = size64 := rfl
                      rw [Nat.div_lt_iff_lt_mul (Width.size_pos .w64), hsz]
                      have h1 : x * y ≤ (size64 - 1) * (size64 - 1) :=
                        Nat.mul_le_mul (by omega) (by omega)
                      have hpos : 0 < size64 := Width.size_pos .w64
                      have h2 : (size64 - 1) * (size64 - 1) ≤ (size64 - 1) * size64 :=
                        Nat.mul_le_mul_left _ (by omega)
                      have h4 : (size64 - 1) * size64 + size64 = size64 * size64 := by
                        rw [Nat.sub_mul, Nat.one_mul]
                        have := Nat.le_mul_of_pos_left size64 hpos
                        omega
                      omega
                    have hkU64 : κ cU64 = tk.ty := hPins.uint64 cU64 hcU
                    simp only [List.foldl_cons, List.foldl_nil]
                    change RelVS strict M p κ lpsOf S Ok v
                      (app (app (M.cval (κ c) φ) (towV M tk 64 size64 φ x)) (towV M tk 64 size64 φ y))
                    rw [mulWide64_accel M hL.nat_accel hN hE hBr hfP hlP2 hStmt φ hxs hys]
                    have hRelLo := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hloLt hlo φ
                    have hRelHi := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hhiLt hhi φ
                    have hLoMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hloLt
                    have hHiMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hhiLt
                    have hP := relV_mkProd hL.cval_params hPC hfP hPins.prodMk hOkPM
                      (cA := cU64) (cB := cU64)
                      (by rw [hkU64]; exact hfU64) hlU64 htU64
                      (by rw [hkU64]; exact hfU64) hlU64 htU64
                      φ hRelLo hRelHi (by rw [hkU64]; exact hLoMem) (by rw [hkU64]; exact hHiMem) hdo
                    rwa [hkU64] at hP
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
  | divWide64 =>
    simp only [LimbForceAs, ↓reduceIte] at hAs
    obtain ⟨Xh, rfl⟩ := hAs
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨_, _⟩⟩⟩⟩
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · cases hRelVs with
      | cons hRel1 hrest1 =>
        cases hrest1 with
        | cons hRel2 hrest2 =>
          cases hrest2 with
          | cons hRel3 hnil =>
            cases hnil
            simp only [Program.limbValue] at hlv
            cases hw1 : p.asWord? .w64 v1 with
            | none => simp [hw1] at hlv
            | some hi =>
              cases hw2 : p.asWord? .w64 v2 with
              | none => simp [hw1, hw2] at hlv
              | some lo =>
                cases hw3 : p.asWord? .w64 v3 with
                | none => simp [hw1, hw2, hw3] at hlv
                | some d =>
                  cases hcU : p.known.uint64 with
                  | none => simp [hw1, hw2, hw3, hcU] at hlv
                  | some cU64 =>
                    simp only [hw1, hw2, hw3, hcU] at hlv
                    by_cases hlt : hi < d
                    · simp only [hlt, ↓reduceIte] at hlv
                      have hdo := ofOption_eq_ok.mp hlv
                      simp only [Option.bind_eq_bind] at hdo
                      cases hq : p.mkWord? .w64 ((hi * Width.size .w64 + lo) / d) with
                      | none => rw [hq] at hdo; cases hdo
                      | some vq =>
                        rw [hq] at hdo; simp only [Option.bind_some] at hdo
                        cases hr0 : p.mkWord? .w64 ((hi * Width.size .w64 + lo) % d) with
                        | none => rw [hr0] at hdo; cases hdo
                        | some vr =>
                          rw [hr0] at hdo; simp only [Option.bind_some] at hdo
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hhi⟩ := asWord?_some hw1
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlo⟩ := asWord?_some hw2
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd⟩ := asWord?_some hw3
                          have hX1 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel1 hw1 φ
                          have hX2 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel2 hw2 φ
                          have hX3 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel3 hw3 φ
                          subst hX1 hX2 hX3
                          have hXhPt : Xh = pt :=
                            divWide64_pf_pt hgr (hDivPf rfl) hfC (by simpa using hFit)
                          subst hXhPt
                          have hdPos : 0 < d := by omega
                          have hqLt : (hi * size64 + lo) / d < size64 := by
                            rw [Nat.div_lt_iff_lt_mul hdPos]
                            have hle : (hi + 1) * size64 ≤ d * size64 :=
                              Nat.mul_le_mul_right size64 hlt
                            rw [Nat.add_mul, Nat.one_mul] at hle
                            rw [Nat.mul_comm size64 d]
                            have hlo' : lo < size64 := hlo
                            omega
                          have hrLt : (hi * size64 + lo) % d < size64 :=
                            Nat.lt_trans (Nat.mod_lt _ hdPos) hd
                          have hkU64 : κ cU64 = tk.ty := hPins.uint64 cU64 hcU
                          have hAcc := divWide64_accel M hL.nat_accel hN hE hBr hfP hlP2 hStmt φ
                            hhi hlo hd hlt
                          have hFoldEq : ([towV M tk 64 size64 φ hi, towV M tk 64 size64 φ lo,
                              towV M tk 64 size64 φ d] ++ [pt]).foldl app (M.cval (κ c) φ) =
                            prodV M aux.lk.prodMk cvP.levelParams φ (M.cval tk.ty φ) (M.cval tk.ty φ)
                              (towV M tk 64 size64 φ ((hi * size64 + lo) / d))
                              (towV M tk 64 size64 φ ((hi * size64 + lo) % d)) := by
                            simpa using hAcc
                          change RelVS strict M p κ lpsOf S Ok v
                            (([towV M tk 64 size64 φ hi, towV M tk 64 size64 φ lo,
                               towV M tk 64 size64 φ d] ++ [pt]).foldl app (M.cval (κ c) φ))
                          rw [hFoldEq]
                          have hRelQ := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hqLt hq φ
                          have hRelR := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hrLt hr0 φ
                          have hQMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hqLt
                          have hRMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hrLt
                          have hP := relV_mkProd hL.cval_params hPC hfP hPins.prodMk hOkPM
                            (cA := cU64) (cB := cU64)
                            (by rw [hkU64]; exact hfU64) hlU64 htU64
                            (by rw [hkU64]; exact hfU64) hlU64 htU64
                            φ hRelQ hRelR (by rw [hkU64]; exact hQMem) (by rw [hkU64]; exact hRMem) hdo
                          rwa [hkU64] at hP
                    · simp [hlt] at hlv
    · simp [Program.limbValue] at hlv
  | addCarry64 =>
    simp only [LimbForceAs, reduceCtorEq, ↓reduceIte] at hAs
    subst hAs
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨_, _⟩⟩⟩⟩
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · cases hRelVs with
      | cons hRel1 hrest1 =>
        cases hrest1 with
        | cons hRel2 hrest2 =>
          cases hrest2 with
          | cons hRel3 hnil =>
            cases hnil
            simp only [Program.limbValue] at hlv
            cases hw1 : p.asWord? .w64 v1 with
            | none => simp [hw1] at hlv
            | some x =>
              cases hw2 : p.asWord? .w64 v2 with
              | none => simp [hw1, hw2] at hlv
              | some y =>
                cases hb3 : p.asBool? v3 with
                | none => simp [hw1, hw2, hb3] at hlv
                | some cb =>
                  cases hcU : p.known.uint64 with
                  | none => simp [hw1, hw2, hb3, hcU] at hlv
                  | some cU64 =>
                    cases hcB : p.known.bool with
                    | none => simp [hw1, hw2, hb3, hcU, hcB] at hlv
                    | some cBool =>
                      simp only [hw1, hw2, hb3, hcU, hcB] at hlv
                      cases hlo : p.mkWord? .w64 ((x + y + cb.toNat) % Width.size .w64) with
                      | none => simp [hlo] at hlv
                      | some vlo =>
                        cases hcar : p.boolValue (decide (Width.size .w64 ≤ x + y + cb.toNat)) with
                        | ok vcar =>
                          simp only [hlo, hcar] at hlv
                          have hmk := ofOption_eq_ok.mp hlv
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hw1
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hw2
                          have hX1 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel1 hw1 φ
                          have hX2 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel2 hw2 φ
                          have hX3 := relV_asBool hL.cval_params hB
                            (fun c h => (hPins.boolTrue c h).2.2)
                            (fun c h => (hPins.boolFalse c h).2.2) hRel3 hb3 φ
                          subst hX1 hX2 hX3
                          have hloLt : (x + y + cb.toNat) % size64 < size64 := hModLt _
                          have hkU64 : κ cU64 = tk.ty := hPins.uint64 cU64 hcU
                          have hkBool : κ cBool = boolKey := hPins.bool cBool hcB
                          change RelVS strict M p κ lpsOf S Ok v
                            ([towV M tk 64 size64 φ x, towV M tk 64 size64 φ y,
                              boolSet M φ cb].foldl app (M.cval (κ c) φ))
                          rw [addCarry64_accel M hL.nat_accel hN hB hE hBr hBN hfP hlP2 hStmt φ
                            hxs hys cb]
                          have hRelLo := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hloLt hlo φ
                          have hRelCar := relV_boolValue (strict := strict) (M := M) (Ok := Ok) hB hPins.boolTrue hPins.boolFalse hcar φ
                          have hLoMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hloLt
                          have hCarMem := boolLit_mem M hB φ (decide (size64 ≤ x + y + cb.toNat))
                          have hP := relV_mkProd hL.cval_params hPC hfP hPins.prodMk hOkPM
                            (cA := cU64) (cB := cBool)
                            (by rw [hkU64]; exact hfU64) hlU64 htU64
                            (ciB := .indInfo cvB capsB) (by rw [hkBool]; exact hfBool) hlBool htBool
                            φ hRelLo hRelCar
                            (by rw [hkU64]; exact hLoMem) (by rw [hkBool]; exact hCarMem) hmk
                          rwa [hkU64, hkBool] at hP
                        | _ => simp [hlo, hcar] at hlv
    · simp [Program.limbValue] at hlv
  | subBorrow64 =>
    simp only [LimbForceAs, reduceCtorEq, ↓reduceIte] at hAs
    subst hAs
    rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨_, _⟩⟩⟩⟩
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · simp [Program.limbValue] at hlv
    · cases hRelVs with
      | cons hRel1 hrest1 =>
        cases hrest1 with
        | cons hRel2 hrest2 =>
          cases hrest2 with
          | cons hRel3 hnil =>
            cases hnil
            simp only [Program.limbValue] at hlv
            cases hw1 : p.asWord? .w64 v1 with
            | none => simp [hw1] at hlv
            | some x =>
              cases hw2 : p.asWord? .w64 v2 with
              | none => simp [hw1, hw2] at hlv
              | some y =>
                cases hb3 : p.asBool? v3 with
                | none => simp [hw1, hw2, hb3] at hlv
                | some bb =>
                  cases hcU : p.known.uint64 with
                  | none => simp [hw1, hw2, hb3, hcU] at hlv
                  | some cU64 =>
                    cases hcB : p.known.bool with
                    | none => simp [hw1, hw2, hb3, hcU, hcB] at hlv
                    | some cBool =>
                      simp only [hw1, hw2, hb3, hcU, hcB] at hlv
                      let diffN := if x < y + bb.toNat then
                        Width.size .w64 + x - (y + bb.toNat) else x - (y + bb.toNat)
                      cases hlo : p.mkWord? .w64 diffN with
                      | none => simp [diffN] at hlo; simp [hlo] at hlv
                      | some vlo =>
                        cases hbor : p.boolValue (decide (x < y + bb.toNat)) with
                        | ok vbor =>
                          have hlo' : p.mkWord? .w64 (if x < y + bb.toNat then
                              Width.size .w64 + x - (y + bb.toNat) else x - (y + bb.toNat)) =
                              some vlo := hlo
                          simp only [hlo', hbor] at hlv
                          have hmk := ofOption_eq_ok.mp hlv
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hw1
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hw2
                          have hX1 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel1 hw1 φ
                          have hX2 := tower_canon hL hPL hgr hN hBr hT hW.pins rfl hRel2 hw2 φ
                          have hX3 := relV_asBool hL.cval_params hB
                            (fun c h => (hPins.boolTrue c h).2.2)
                            (fun c h => (hPins.boolFalse c h).2.2) hRel3 hb3 φ
                          subst hX1 hX2 hX3
                          have hbbLe : bb.toNat ≤ 1 := by cases bb <;> decide
                          have hdiffLt : diffN < size64 := by
                            dsimp only [diffN]
                            have hx' : x < size64 := hxs
                            have hy' : y < size64 := hys
                            change (if x < y + bb.toNat then
                              size64 + x - (y + bb.toNat) else x - (y + bb.toNat)) < size64
                            split <;> omega
                          have hkU64 : κ cU64 = tk.ty := hPins.uint64 cU64 hcU
                          have hkBool : κ cBool = boolKey := hPins.bool cBool hcB
                          change RelVS strict M p κ lpsOf S Ok v
                            ([towV M tk 64 size64 φ x, towV M tk 64 size64 φ y,
                              boolSet M φ bb].foldl app (M.cval (κ c) φ))
                          rw [subBorrow64_accel M hL.nat_accel hN hB hE hBr hBN hCN hfP hlP2 hStmt φ
                            hxs hys bb]
                          have hRelLo := relV_mkWord (strict := strict) (Ok := Ok) hL.nat_accel hN hgr hBr hT hW.pins hW.inS hdiffLt hlo φ
                          have hRelBor := relV_boolValue (strict := strict) (M := M) (Ok := Ok) hB hPins.boolTrue hPins.boolFalse hbor φ
                          have hLoMem := towV_mem_of_ofNat M hL.nat_accel hN hE hBr hU64 φ hdiffLt
                          have hBorMem := boolLit_mem M hB φ (decide (x < y + bb.toNat))
                          have hP := relV_mkProd hL.cval_params hPC hfP hPins.prodMk hOkPM
                            (cA := cU64) (cB := cBool)
                            (by rw [hkU64]; exact hfU64) hlU64 htU64
                            (ciB := .indInfo cvB capsB) (by rw [hkBool]; exact hfBool) hlBool htBool
                            φ hRelLo hRelBor
                            (by rw [hkU64]; exact hLoMem) (by rw [hkBool]; exact hBorMem) hmk
                          rwa [hkU64, hkBool] at hP
                        | _ =>
                          have hlo' : p.mkWord? .w64 (if x < y + bb.toNat then
                              Width.size .w64 + x - (y + bb.toNat) else x - (y + bb.toNat)) =
                              some vlo := hlo
                          simp [hlo', hbor] at hlv
    · simp [Program.limbValue] at hlv

end Fire

end IxCC.Grounding
