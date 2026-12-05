import IxCC.Recheck.Proof.RunFir
import IxCC.Anf.Proof.Pass.Closures
import IxCC.Sem.SimConst
import IxCC.Src.Readback

/-! # Structured First-Order Front-Half Refinement (`Src` → `Fir`)

Generalises `Recheck.front_fir` (`IxCC.Recheck.Proof.RunFir`) from `List Nat`
inputs to arbitrary first-order structured inputs (`Src.Value` / `Anf.Val` /
`Fir.Val` built from literals, erased `.box`/`.erased`, unboxed wrappers, and
recursive source constructors `.con (.src c)`).

## Key Components

1. **First-order ANF middle-end refinement (`namespace IxCC.Anf`)**:
   - `isFirstOrderVal`, `lamOfFO`, and non-lossy `BoxObs` (`lamBoxObs`, `anfBoxObs`,
     `firBoxObs`) retaining kept erased slots (`.box`/`.erased`) without collapsing
     sibling constructor fields,
   - `Pipeline.Proof.run_refines_fo_box` / `run_refines_fo` (`Lam` → `Anf`, parameterized by `cap`),
   - `Pipeline.Proof.closures_refines_fo_box` / `closures_refines_fo` (`Anf` → `Anf`,
     on exact declared counts, parameterized by `cap`).
2. **Source uniqueness & readback (`namespace IxCC.Recheck`)**:
   - `src_run_unique` and `src_run_not_stuck` directly from `Src.run_mono`,
   - `srcReadbackAll_eq_nat_iff`, `srcObs_of_readbackAll_nat`, and `FrontFir.srcBoxObs`.
3. **Structured front-to-Fir theorems (`namespace IxCC.Recheck`)**:
   - `StructuredVal`, `StructuredArgs`, and non-lossy `StructuredOutRel`
     (with `vr_boxObs_injective`, `vr_preserves_siblings`, `StructuredOutRel.preserves_siblings`),
   - `front_fir_exactDeclared_arity` (automatic `har` discharge via `closures_root_arity`),
   - `front_fir_anf_to_fir_clocked` / `front_fir_anf_to_fir_clocked_exact` (exact clock
     `kFir = kAnf` from `Fir.Proof.run_ok`),
   - `front_fir_structured`, `front_fir_structured_forward`,
     `front_fir_structured_forward_rel`, `front_fir_structured_forward_vr`,
     `front_fir_structured_forward_vr_eq`, `front_fir_structured_forward_box_eq`,
     `front_fir_structured_forward_vr_clocked`, `front_fir_structured_forward_vr_eq_clocked`,
   - `front_fir_structured_backward`, `front_fir_structured_backward_safe`,
     `front_fir_structured_backward_rel_safe`,
   - `verify_of_fir_run`, `verify_of_fir_run_one`, and `verify_of_fir_run_obs`:
     discharges the stuck-source disjunct via a total `Src.run` derivation
     (e.g. a translator soundness theorem) and concludes exact output equality.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.Anf

open IxCC.Sem (Result Behaviour ClockMono Sim SimUpTo Obs later behaviour)
open IxCC.Anf.Rel (Pw)

/-! ## Section 1: First-Order ANF Values and Middle-End Refinement -/

/-- A first-order ANF value built purely from literals, erased `.box`, and source
constructors `.con (.src c)`. -/
def isFirstOrderVal : Val → Bool
  | .lit _ => true
  | .box => true
  | .con (.src _) fs => fs.attach.all fun ⟨v, _⟩ => isFirstOrderVal v
  | .con _ _ => false
  | .clos .. => false

theorem isFirstOrderVal_con_src {c : Src.CId} {fs : List Val} :
    isFirstOrderVal (.con (.src c) fs) = true ↔ ∀ v ∈ fs, isFirstOrderVal v = true := by
  simp only [isFirstOrderVal, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

/-- The `Lam.Val` mirroring a first-order ANF value. -/
def lamOfFO : Val → Lam.Val
  | .lit l => .lit l
  | .box => .box
  | .con c fs => .con c (fs.attach.map fun ⟨v, _⟩ => lamOfFO v)
  | .clos .. => .box

theorem lamOfFO_con (c : Key.CtorKey) (fs : List Val) :
    lamOfFO (.con c fs) = .con c (fs.map lamOfFO) := by
  simp only [lamOfFO]
  congr 1
  induction fs with
  | nil => rfl
  | cons x xs _ =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (lamOfFO x :: ·) (by simp [List.attach])

/-- Any relation with `.lit`, `.box`, and `.con` relates every first-order
value to itself. -/
theorem firstOrderVal_rel {R : Val → Val → Prop}
    (hlit : ∀ l, R (.lit l) (.lit l)) (hbox : R .box .box)
    (hcon : ∀ c fs, Pw R fs fs → R (.con c fs) (.con c fs)) :
    ∀ v, isFirstOrderVal v = true → R v v
  | .lit l, _ => hlit l
  | .box, _ => hbox
  | .con (.src c) fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_src.1 h
    refine hcon (.src c) fs ?_
    exact aux fs fun v hv => firstOrderVal_rel hlit hbox hcon v (hfs v hv)
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, R v v) → Pw R fs fs
    | [], _ => .nil
    | x :: xs, h => .cons (h x List.mem_cons_self) (aux xs fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem firstOrderVals_pw {R : Val → Val → Prop}
    (hlit : ∀ l, R (.lit l) (.lit l)) (hbox : R .box .box)
    (hcon : ∀ c fs, Pw R fs fs → R (.con c fs) (.con c fs)) :
    ∀ {xs : List Val}, (∀ v ∈ xs, isFirstOrderVal v = true) → Pw R xs xs
  | [], _ => .nil
  | x :: _, h =>
    .cons (firstOrderVal_rel hlit hbox hcon x (h x List.mem_cons_self))
      (firstOrderVals_pw hlit hbox hcon fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- Lifting first-order ANF values into `Convert.Proof.VR`. -/
theorem firstOrderVal_convertVR {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ v, isFirstOrderVal v = true → Convert.Proof.VR A G (lamOfFO v) v
  | .lit l, _ => by simp only [lamOfFO]; exact .lit
  | .box, _ => by simp only [lamOfFO]; exact .box
  | .con (.src c) fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_src.1 h
    rw [lamOfFO_con]
    exact .con (aux fs fun v hv => firstOrderVal_convertVR v (hfs v hv))
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, Convert.Proof.VR A G (lamOfFO v) v) →
      Convert.Proof.VRs A G (fs.map lamOfFO) fs
    | [], _ => .nil
    | x :: xs, h =>
      .cons (h x List.mem_cons_self) (aux xs fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem firstOrderVals_convertVRs {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ {xs : List Val}, (∀ v ∈ xs, isFirstOrderVal v = true) →
      Convert.Proof.VRs A G (xs.map lamOfFO) xs
  | [], _ => .nil
  | x :: _, h =>
    .cons (firstOrderVal_convertVR x (h x List.mem_cons_self))
      (firstOrderVals_convertVRs fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- Run root `idx` of ANF program `P` on value arguments `xs`. -/
def runAt (P : Program) (idx : Nat) (xs : List Val) (k : Nat) : Result Val :=
  match P.roots[idx]? with
  | some r => Anf.run P k r xs
  | none => .stuck

theorem runAt_mono (P : Program) (idx : Nat) (xs : List Val) : ClockMono (runAt P idx xs) := by
  unfold runAt
  cases P.roots[idx]? with
  | none => exact ClockMono.const _
  | some r => exact run_mono P r xs

/-! ### Non-lossy First-Order Observation (`BoxObs`) -/

/-- Non-lossy first-order observation retaining kept erased slots (`.box`/`.erased`)
as `.erased` instead of collapsing enclosing constructors to `none`. -/
inductive BoxObs where
  | nat (n : Nat)
  | bytes (bs : List UInt8)
  | erased
  | ctor (cid : Src.CId) (fields : List BoxObs)
  deriving Repr

mutual

/-- Project a `BoxObs` down to `Sem.Obs` (collapsing `.erased` to `none`). -/
def BoxObs.toObs : BoxObs → Option Obs
  | .nat n => some (.nat n)
  | .bytes bs => some (.bytes bs)
  | .erased => none
  | .ctor cid fs => (BoxObs.toObsList fs).map (.ctor cid)

def BoxObs.toObsList : List BoxObs → Option (List Obs)
  | [] => some []
  | b :: bs =>
    match BoxObs.toObs b, BoxObs.toObsList bs with
    | some o, some os => some (o :: os)
    | _, _ => none

end

mutual

/-- Non-lossy observation of a `Lam.Val`: like `Lam.Erase.Proof.obsV`, but maps
`.box` to `some .erased` so sibling constructor fields are preserved. -/
def lamBoxObs : Lam.Val → Option BoxObs
  | .lit (.nat n) => some (.nat n)
  | .lit (.str s) => some (.bytes s.toUTF8.toList)
  | .box => some .erased
  | .con (.src c) fs => (lamBoxObsList fs).map (.ctor c)
  | _ => none

def lamBoxObsList : List Lam.Val → Option (List BoxObs)
  | [] => some []
  | v :: vs =>
    match lamBoxObs v, lamBoxObsList vs with
    | some o, some os => some (o :: os)
    | _, _ => none

end

mutual

/-- Non-lossy observation of an `Anf.Val`: like `Anf.obsV`, but maps `.box` to
`some .erased` so sibling constructor fields are preserved. -/
def anfBoxObs : Val → Option BoxObs
  | .lit (.nat n) => some (.nat n)
  | .lit (.str s) => some (.bytes s.toUTF8.toList)
  | .box => some .erased
  | .con (.src c) fs => (anfBoxObsList fs).map (.ctor c)
  | _ => none

def anfBoxObsList : List Val → Option (List BoxObs)
  | [] => some []
  | v :: vs =>
    match anfBoxObs v, anfBoxObsList vs with
    | some o, some os => some (o :: os)
    | _, _ => none

end

mutual

/-- Non-lossy observation of a `Fir.Val`: like `Fir.obsV`, but maps `.erased` to
`some .erased` so sibling constructor fields are preserved. -/
def firBoxObs : Fir.Val → Option BoxObs
  | .lit (.nat n) => some (.nat n)
  | .lit (.str s) => some (.bytes s.toUTF8.toList)
  | .erased => some .erased
  | .ctor info fs =>
    match info.key with
    | .src cid => (firBoxObsList fs).map (.ctor cid)
    | _ => none

def firBoxObsList : List Fir.Val → Option (List BoxObs)
  | [] => some []
  | v :: vs =>
    match firBoxObs v, firBoxObsList vs with
    | some o, some os => some (o :: os)
    | _, _ => none

end

mutual

theorem lamBoxObs_toObs : ∀ (v : Lam.Val), (lamBoxObs v).bind BoxObs.toObs = Lam.Erase.Proof.obsV v
  | .lit (.nat _) => rfl
  | .lit (.str _) => rfl
  | .box => rfl
  | .con (.src c) fs => by
    simp only [lamBoxObs, Lam.Erase.Proof.obsV]
    have ih := lamBoxObsList_toObs fs
    cases h : lamBoxObsList fs with
    | none => rw [h] at ih; simp only [Option.map_none, Option.bind_none]; rw [← ih]; rfl
    | some bs =>
      rw [h] at ih
      simp only [Option.map_some, Option.bind_some, BoxObs.toObs]
      rw [← ih]
      rfl
  | .con (.clo _ _) _ => rfl
  | .con .arr _ => rfl
  | .clos .. => rfl

theorem lamBoxObsList_toObs : ∀ (fs : List Lam.Val),
    (lamBoxObsList fs).bind BoxObs.toObsList = Lam.Erase.Proof.obsList fs
  | [] => rfl
  | v :: vs => by
    rw [lamBoxObsList, Lam.Erase.Proof.obsList]
    have ihv := lamBoxObs_toObs v
    have ihvs := lamBoxObsList_toObs vs
    cases hv : lamBoxObs v with
    | none =>
      rw [hv] at ihv
      simp only [Option.bind_none] at ihv ⊢
      rw [← ihv]
    | some b =>
      rw [hv] at ihv
      simp only [Option.bind_some] at ihv
      cases hvs : lamBoxObsList vs with
      | none =>
        rw [hvs] at ihvs
        simp only [Option.bind_none] at ihvs ⊢
        rw [← ihv, ← ihvs]
        cases BoxObs.toObs b <;> rfl
      | some bs =>
        rw [hvs] at ihvs
        simp only [Option.bind_some] at ihvs ⊢
        rw [BoxObs.toObsList, ← ihv, ← ihvs]
        rfl

end

mutual

theorem anfBoxObs_toObs : ∀ (v : Val), (anfBoxObs v).bind BoxObs.toObs = obsV v
  | .lit (.nat _) => rfl
  | .lit (.str _) => rfl
  | .box => rfl
  | .con (.src c) fs => by
    simp only [anfBoxObs, obsV]
    have ih := anfBoxObsList_toObs fs
    cases h : anfBoxObsList fs with
    | none => rw [h] at ih; simp only [Option.map_none, Option.bind_none]; rw [← ih]; rfl
    | some bs =>
      rw [h] at ih
      simp only [Option.map_some, Option.bind_some, BoxObs.toObs]
      rw [← ih]
      rfl
  | .con (.clo _ _) _ => rfl
  | .con .arr _ => rfl
  | .clos .. => rfl

theorem anfBoxObsList_toObs : ∀ (fs : List Val),
    (anfBoxObsList fs).bind BoxObs.toObsList = obsList fs
  | [] => rfl
  | v :: vs => by
    rw [anfBoxObsList, obsList]
    have ihv := anfBoxObs_toObs v
    have ihvs := anfBoxObsList_toObs vs
    cases hv : anfBoxObs v with
    | none =>
      rw [hv] at ihv
      simp only [Option.bind_none] at ihv ⊢
      rw [← ihv]
    | some b =>
      rw [hv] at ihv
      simp only [Option.bind_some] at ihv
      cases hvs : anfBoxObsList vs with
      | none =>
        rw [hvs] at ihvs
        simp only [Option.bind_none] at ihvs ⊢
        rw [← ihv, ← ihvs]
        cases BoxObs.toObs b <;> rfl
      | some bs =>
        rw [hvs] at ihvs
        simp only [Option.bind_some] at ihvs ⊢
        rw [BoxObs.toObsList, ← ihv, ← ihvs]
        rfl

end

mutual

theorem firBoxObs_toObs : ∀ (w : Fir.Val), (firBoxObs w).bind BoxObs.toObs = Fir.obsV w
  | .lit (.nat _) => rfl
  | .lit (.str _) => rfl
  | .erased => rfl
  | .ctor info fs => by
    simp only [firBoxObs, Fir.obsV]
    cases info.key with
    | src cid =>
      have ih := firBoxObsList_toObs fs
      cases h : firBoxObsList fs with
      | none => rw [h] at ih; simp only [Option.map_none, Option.bind_none]; rw [← ih]; rfl
      | some bs =>
        rw [h] at ih
        simp only [Option.map_some, Option.bind_some, BoxObs.toObs]
        rw [← ih]
        rfl
    | clo _ _ => rfl
    | arr => rfl

theorem firBoxObsList_toObs : ∀ (fs : List Fir.Val),
    (firBoxObsList fs).bind BoxObs.toObsList = Fir.obsList fs
  | [] => rfl
  | v :: vs => by
    rw [firBoxObsList, Fir.obsList]
    have ihv := firBoxObs_toObs v
    have ihvs := firBoxObsList_toObs vs
    cases hv : firBoxObs v with
    | none =>
      rw [hv] at ihv
      simp only [Option.bind_none] at ihv ⊢
      rw [← ihv]
    | some b =>
      rw [hv] at ihv
      simp only [Option.bind_some] at ihv
      cases hvs : firBoxObsList vs with
      | none =>
        rw [hvs] at ihvs
        simp only [Option.bind_none] at ihvs ⊢
        rw [← ihv, ← ihvs]
        cases BoxObs.toObs b <;> rfl
      | some bs =>
        rw [hvs] at ihvs
        simp only [Option.bind_some] at ihvs ⊢
        rw [BoxObs.toObsList, ← ihv, ← ihvs]
        rfl

end

mutual

theorem convertVR_boxObs {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ {v : Lam.Val} {w : Val}, Convert.Proof.VR A G v w → lamBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [lamBoxObs, anfBoxObs, convertVRs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .clo (.mk _ _ _ _ _ _ _ _ rfl rfl) _ => rfl

theorem convertVRs_boxObs {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ {vs : List Lam.Val} {ws : List Val}, Convert.Proof.VRs A G vs ws →
      lamBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [lamBoxObsList, anfBoxObsList, convertVR_boxObs hvw, convertVRs_boxObs hvs]

end

mutual

theorem walkWV_boxObs {Q : Program} {Valid Xc} :
    ∀ {v w : Val}, WalkProof.WV Q Valid Xc v w → anfBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [anfBoxObs, walkWVs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .idc .. => rfl
  | _, _, .walkc .. => rfl
  | _, _, .xc .. => rfl

theorem walkWVs_boxObs {Q : Program} {Valid Xc} :
    ∀ {vs ws : List Val}, WalkProof.WVs Q Valid Xc vs ws → anfBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, anfBoxObsList, walkWV_boxObs hvw, walkWVs_boxObs hvs]

end

mutual

theorem pruneRV_boxObs {X : Prune.Proof.Setting} :
    ∀ {v w : Val}, Prune.Proof.RV X v w → anfBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [anfBoxObs, pruneRVs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .clos .. => rfl

theorem pruneRVs_boxObs {X : Prune.Proof.Setting} :
    ∀ {vs ws : List Val}, Prune.Proof.RVs X vs ws → anfBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, anfBoxObsList, pruneRV_boxObs hvw, pruneRVs_boxObs hvs]

end

mutual

theorem idV_boxObs : ∀ {v w : Val}, Rel.IdV v w → anfBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [anfBoxObs, idVs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .clos .. => rfl

theorem idVs_boxObs : ∀ {vs ws : List Val}, Rel.IdVs vs ws → anfBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, anfBoxObsList, idV_boxObs hvw, idVs_boxObs hvs]

end

mutual

theorem defunDV_boxObs {X : Defun.Proof.Setting} :
    ∀ {v w : Val}, Defun.Proof.DV X v w → anfBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [anfBoxObs, defunDVs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .lam .. => rfl
  | _, _, .glob .. => rfl

theorem defunDVs_boxObs {X : Defun.Proof.Setting} :
    ∀ {vs ws : List Val}, Defun.Proof.DVs X vs ws → anfBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, anfBoxObsList, defunDV_boxObs hvw, defunDVs_boxObs hvs]

end

mutual

theorem deadParamDV_boxObs {X : DeadParam.Proof.Setting} :
    ∀ {v w : Val}, DeadParam.Proof.DV X v w → anfBoxObs v = anfBoxObs w
  | _, _, .lit (l := .nat _) => rfl
  | _, _, .lit (l := .str _) => rfl
  | _, _, .box => rfl
  | _, _, .con (c := .src _) hvs => by
    simp only [anfBoxObs, deadParamDVs_boxObs hvs]
  | _, _, .con (c := .clo _ _) _ => rfl
  | _, _, .con (c := .arr) _ => rfl
  | _, _, .closId .. => rfl
  | _, _, .closMask .. => rfl
  | _, _, .wrap .. => rfl

theorem deadParamDVs_boxObs {X : DeadParam.Proof.Setting} :
    ∀ {vs ws : List Val}, DeadParam.Proof.DVs X vs ws → anfBoxObsList vs = anfBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, anfBoxObsList, deadParamDV_boxObs hvw, deadParamDVs_boxObs hvs]

end

mutual

theorem firVR_boxObs {A : Program} :
    ∀ {v : Val} {w : Fir.Val}, Fir.Proof.VR A v w → anfBoxObs v = firBoxObs w
  | _, _, .lit (.nat _) => rfl
  | _, _, .lit (.str _) => rfl
  | _, _, .box => rfl
  | .con c vs, .ctor info ws, .con hi hvs _ => by
    have hk := Fir.Proof.ofKey_key hi
    cases c with
    | src cid => simp only [anfBoxObs, firBoxObs, hk, firVRs_boxObs hvs]
    | clo _ _ => simp only [anfBoxObs, firBoxObs, hk]
    | arr => simp only [anfBoxObs, firBoxObs, hk]

theorem firVRs_boxObs {A : Program} :
    ∀ {vs : List Val} {ws : List Fir.Val}, Fir.Proof.VRs A vs ws →
      anfBoxObsList vs = firBoxObsList ws
  | _, _, .nil => rfl
  | _, _, .cons hvw hvs => by
    rw [anfBoxObsList, firBoxObsList, firVR_boxObs hvw, firVRs_boxObs hvs]

end

mutual

theorem lamEraseVR_boxObs {I : Lam.Erase.Input} {G : Key.GKey → Lam.GlobalId → Prop} :
    ∀ {v : Src.Value} {v' : Lam.Val}, Lam.Erase.Proof.VR I G v v' →
      (Lam.Erase.eraseVal I v).bind lamBoxObs = lamBoxObs v'
  | _, _, .lit => by rw [Lam.Erase.eraseVal]; rfl
  | _, _, .str => by rw [Lam.Erase.eraseVal]; rfl
  | _, _, .irr => by rw [Lam.Erase.eraseVal]; rfl
  | _, _, .quot hd ha => by
    rw [Lam.Erase.Proof.eraseVal_con, hd]
    exact lamEraseVR_boxObs ha
  | _, _, .unboxed hd _ hu hj ha _ => by
    rw [Lam.Erase.Proof.eraseVal_con, hd]
    dsimp only
    rw [Lam.Erase.Input.unbox?_prof, hu]
    dsimp only
    rw [Lam.Erase.Proof.eraseNth_of_getElem? hj]
    exact lamEraseVR_boxObs ha
  | _, _, .con (c := c) (ls := ls) hd _ hu hna hk => by
    rw [Lam.Erase.Proof.eraseVal_con, hd]
    dsimp only
    rw [Lam.Erase.Input.unbox?_prof, hu]
    dsimp only
    have hf : (I.hasArray && I.known.arrayMk == some c) = false := by
      cases ha : I.hasArray with
      | false => rfl
      | true =>
        cases heq : (I.known.arrayMk == some c) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.1 heq) (hna ha)
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := lamEraseKeptR_boxObs hk (q := Src.Profile.normalize (Src.profileOf ls) (I.lvls c))
    cases he : Lam.Erase.eraseKept I c (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) 0 _ with
    | none =>
      rw [he] at ih
      simp only [Option.map_none, Option.bind_none, Lam.Erase.Input.ctorKey, lamBoxObs]
      rw [← ih]
      rfl
    | some ws =>
      rw [he] at ih
      simp only [Option.map_some, Option.bind_some, Lam.Erase.Input.ctorKey, lamBoxObs]
      rw [← ih]
      rfl
  | _, _, .arr (c := c) ha hp hmk hls _ _ _ => by
    rw [hp.hMk] at hmk; cases hmk
    obtain ⟨_, _, _, hdMk⟩ := hp.dMk
    rw [Lam.Erase.Proof.eraseVal_con, hdMk]
    dsimp only
    rw [Lam.Erase.Input.unbox?_prof, hp.noUnboxArr]
    dsimp only
    have hbeq : (I.known.arrayMk == some hp.cMk) = true := by
      rw [hp.hMk]; exact beq_iff_eq.2 rfl
    rw [ha, hbeq, hls]
    simp only [Bool.and_self, ↓reduceIte]
    have hlsEq : (([0] : Src.Levels) == [0]) = true := rfl
    rw [hlsEq]
    simp only [↓reduceIte]
    rw [hp.hNil, hp.hCons]
    dsimp only
    rw [Lam.Erase.Proof.eraseNth_of_getElem? (j := 0) rfl]
    cases Lam.Erase.eraseVal I _ with
    | none => simp [lamBoxObs]
    | some l'' =>
      cases Lam.Val.asList (.src hp.cNil) (.src hp.cCons) l'' <;> simp [lamBoxObs]
  | _, _, .clo .. => by rw [Lam.Erase.eraseVal]; rfl
  | _, _, .pap .. => by rw [Lam.Erase.eraseVal]; rfl

theorem lamEraseKeptR_boxObs {I : Lam.Erase.Input} {G : Key.GKey → Lam.GlobalId → Prop} :
    ∀ {c : Src.CId} {i : Nat} {fs : List Src.Value} {fs' : List Lam.Val},
      Lam.Erase.Proof.KeptR I G c i fs fs' → ∀ {q : Src.Profile},
      (Lam.Erase.eraseKept I c q i fs).bind lamBoxObsList = lamBoxObsList fs'
  | _, _, _, _, .nil, _ => by rw [Lam.Erase.eraseKept]; rfl
  | c, i, _, _, .kept hk hv hr, q => by
    rw [Lam.Erase.eraseKept]
    have hk' : I.kept c q i = true := by rw [Lam.Erase.Input.kept_prof]; exact hk
    have ih := lamEraseKeptR_boxObs hr (q := q)
    have hvo := lamEraseVR_boxObs hv
    rw [lamBoxObsList]
    cases hrest : Lam.Erase.eraseKept I c q (i + 1) _ with
    | none =>
      rw [hrest] at ih
      simp only [Option.bind_none] at ih ⊢
      rw [← ih]
      cases lamBoxObs _ <;> rfl
    | some rest =>
      rw [hrest] at ih
      simp only [hk', ↓reduceIte]
      cases hf : Lam.Erase.eraseVal I _ with
      | none =>
        rw [hf] at hvo
        simp only [Option.bind_none] at hvo
        rw [← hvo]
        simp
      | some w =>
        rw [hf] at hvo
        simp only [Option.bind_some] at hvo ih
        rw [← hvo, ← ih]
        simp [lamBoxObsList]
  | c, i, _, _, .drop hk _ hr, q => by
    rw [Lam.Erase.eraseKept]
    have hk' : I.kept c q i = false := by rw [Lam.Erase.Input.kept_prof]; exact hk
    have ih := lamEraseKeptR_boxObs hr (q := q)
    cases hrest : Lam.Erase.eraseKept I c q (i + 1) _ with
    | none => rw [hrest] at ih; simp only [Option.bind_none] at ih ⊢; exact ih
    | some rest =>
      rw [hrest] at ih
      simp only [hk', Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      exact ih

end

/-- Observable behaviour of ANF program `P` at root `idx` on `xs`. -/
noncomputable def behavAt (P : Program) (idx : Nat) (xs : List Val) : Behaviour (Option Obs) :=
  behaviour fun k => (runAt P idx xs k).map obsV

/-- Non-lossy (`BoxObs`) observable behaviour of ANF program `P` at root `idx` on `xs`. -/
noncomputable def behavBoxAt (P : Program) (idx : Nat) (xs : List Val) : Behaviour (Option BoxObs) :=
  behaviour fun k => (runAt P idx xs k).map anfBoxObs

/-- Run root `idx` of `Lam.Program` `L` on value arguments `xs`. -/
def lamRunAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) (k : Nat) : Result Lam.Val :=
  match L.roots[idx]? with
  | some r => Lam.run L k r xs
  | none => .stuck

theorem lamRunAt_mono (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) :
    ClockMono (lamRunAt L idx xs) := by
  unfold lamRunAt
  cases L.roots[idx]? with
  | none => exact ClockMono.const _
  | some r => exact Lam.run_mono (P := L) r xs

/-- Observable behaviour of `Lam.Program` `L` at root `idx` on `xs`. -/
noncomputable def lamBehavAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) :
    Behaviour (Option Obs) :=
  behaviour fun k => (lamRunAt L idx xs k).map Lam.Erase.Proof.obsV

/-- Non-lossy (`BoxObs`) observable behaviour of `Lam.Program` `L` at root `idx` on `xs`. -/
noncomputable def lamBehavBoxAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) :
    Behaviour (Option BoxObs) :=
  behaviour fun k => (lamRunAt L idx xs k).map lamBoxObs

/-- Refinement between ANF programs at root `idx` on argument values `xs`. -/
def RefinesFOAt (P Q : Program) (idx : Nat) (xs : List Val) : Prop :=
  Behaviour.Refines Eq (behavAt P idx xs) (behavAt Q idx xs)

/-- Non-lossy (`BoxObs`) refinement between ANF programs at root `idx` on argument values `xs`. -/
def RefinesFOBoxAt (P Q : Program) (idx : Nat) (xs : List Val) : Prop :=
  Behaviour.Refines Eq (behavBoxAt P idx xs) (behavBoxAt Q idx xs)

private theorem behaviour_map_refines {α β γ δ : Type}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β}
    (hm₁ : ClockMono c₁) (hm₂ : ClockMono c₂)
    {f₁ : α → γ} {f₂ : β → γ} (g : γ → δ)
    (href : Behaviour.Refines Eq
      (behaviour fun k => (c₁ k).map f₁)
      (behaviour fun k => (c₂ k).map f₂)) :
    Behaviour.Refines Eq
      (behaviour fun k => (c₁ k).map (fun x => g (f₁ x)))
      (behaviour fun k => (c₂ k).map (fun x => g (f₂ x))) := by
  have hmf₁ : ClockMono (fun k => (c₁ k).map f₁) := ClockMono.bind hm₁ fun _ => ClockMono.const _
  have hmf₂ : ClockMono (fun k => (c₂ k).map f₂) := ClockMono.bind hm₂ fun _ => ClockMono.const _
  have hmg₁ : ClockMono (fun k => (c₁ k).map (fun x => g (f₁ x))) :=
    ClockMono.bind hm₁ fun _ => ClockMono.const _
  have hmg₂ : ClockMono (fun k => (c₂ k).map (fun x => g (f₂ x))) :=
    ClockMono.bind hm₂ fun _ => ClockMono.const _
  have hmap_ok : ∀ {τ υ : Type} (h : τ → υ) (r : Result τ) (u : υ),
      r.map h = .ok u ↔ ∃ t, r = .ok t ∧ h t = u := by
    intro τ υ h r u; cases r <;> simp [Result.map, Result.bind]
  have hmap_tmo : ∀ {τ υ : Type} (h : τ → υ) (r : Result τ),
      r.map h = .timeout ↔ r = .timeout := by
    intro τ υ h r; cases r <;> simp [Result.map, Result.bind]
  have hmap_trap : ∀ {τ υ : Type} (h : τ → υ) (r : Result τ),
      r.map h = .trap ↔ r = .trap := by
    intro τ υ h r; cases r <;> simp [Result.map, Result.bind]
  have hmap_stuck : ∀ {τ υ : Type} (h : τ → υ) (r : Result τ),
      r.map h = .stuck ↔ r = .stuck := by
    intro τ υ h r; cases r <;> simp [Result.map, Result.bind]
  have hmap_res : ∀ {τ υ : Type} (h : τ → υ) (r : Result τ) (fl : Sem.Resource),
      r.map h = .resource fl ↔ r = .resource fl := by
    intro τ υ h r fl; cases r <;> simp [Result.map, Result.bind]
  generalize hb₁ : behaviour (fun k => (c₁ k).map f₁) = b₁ at href
  generalize hb₂ : behaviour (fun k => (c₂ k).map f₂) = b₂ at href
  cases href with
  | terminates hEq =>
    obtain ⟨k₁, hk₁⟩ := (Sem.behaviour_eq_terminates_iff hmf₁).1 hb₁
    obtain ⟨a₁, ha₁, hfa₁⟩ := (hmap_ok f₁ (c₁ k₁) _).1 hk₁
    obtain ⟨k₂, hk₂⟩ := (Sem.behaviour_eq_terminates_iff hmf₂).1 hb₂
    obtain ⟨a₂, ha₂, hfa₂⟩ := (hmap_ok f₂ (c₂ k₂) _).1 hk₂
    rw [(Sem.behaviour_eq_terminates_iff hmg₁).2 ⟨k₁, (hmap_ok _ _ _).2 ⟨a₁, ha₁, rfl⟩⟩,
        (Sem.behaviour_eq_terminates_iff hmg₂).2 ⟨k₂, (hmap_ok _ _ _).2 ⟨a₂, ha₂, rfl⟩⟩]
    exact .terminates (by rw [hfa₁, hfa₂, hEq])
  | diverges =>
    have hd₁ := (Sem.behaviour_eq_diverges_iff hmf₁).1 hb₁
    have hd₂ := (Sem.behaviour_eq_diverges_iff hmf₂).1 hb₂
    rw [(Sem.behaviour_eq_diverges_iff hmg₁).2 fun k => (hmap_tmo _ _).2 ((hmap_tmo _ _).1 (hd₁ k)),
        (Sem.behaviour_eq_diverges_iff hmg₂).2 fun k => (hmap_tmo _ _).2 ((hmap_tmo _ _).1 (hd₂ k))]
    exact .diverges
  | trap =>
    obtain ⟨k₁, hk₁⟩ := (Sem.behaviour_eq_trap_iff hmf₁).1 hb₁
    obtain ⟨k₂, hk₂⟩ := (Sem.behaviour_eq_trap_iff hmf₂).1 hb₂
    rw [(Sem.behaviour_eq_trap_iff hmg₁).2 ⟨k₁, (hmap_trap _ _).2 ((hmap_trap _ _).1 hk₁)⟩,
        (Sem.behaviour_eq_trap_iff hmg₂).2 ⟨k₂, (hmap_trap _ _).2 ((hmap_trap _ _).1 hk₂)⟩]
    exact .trap
  | stuck =>
    obtain ⟨k₁, hk₁⟩ := (Sem.behaviour_eq_stuck_iff hmf₁).1 hb₁
    rw [(Sem.behaviour_eq_stuck_iff hmg₁).2 ⟨k₁, (hmap_stuck _ _).2 ((hmap_stuck _ _).1 hk₁)⟩]
    exact .stuck
  | resource fl =>
    obtain ⟨k₂, hk₂⟩ := (Sem.behaviour_eq_resource_iff hmf₂).1 hb₂
    rw [(Sem.behaviour_eq_resource_iff hmg₂).2 ⟨k₂, (hmap_res _ _ _).2 ((hmap_res _ _ _).1 hk₂)⟩]
    exact .resource fl

theorem RefinesFOAt.refl (P : Program) (idx : Nat) (xs : List Val) : RefinesFOAt P P idx xs :=
  Behaviour.Refines.refl (fun _ => rfl)

theorem RefinesFOAt.trans {P Q R : Program} {idx : Nat} {xs : List Val}
    (h1 : RefinesFOAt P Q idx xs) (h2 : RefinesFOAt Q R idx xs) : RefinesFOAt P R idx xs :=
  (Behaviour.Refines.trans h1 h2).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

theorem RefinesFOBoxAt.refl (P : Program) (idx : Nat) (xs : List Val) : RefinesFOBoxAt P P idx xs :=
  Behaviour.Refines.refl (fun _ => rfl)

theorem RefinesFOBoxAt.trans {P Q R : Program} {idx : Nat} {xs : List Val}
    (h1 : RefinesFOBoxAt P Q idx xs) (h2 : RefinesFOBoxAt Q R idx xs) : RefinesFOBoxAt P R idx xs :=
  (Behaviour.Refines.trans h1 h2).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

theorem RefinesFOBoxAt.toRefinesFOAt {P Q : Program} {idx : Nat} {xs : List Val}
    (h : RefinesFOBoxAt P Q idx xs) : RefinesFOAt P Q idx xs := by
  have hm := behaviour_map_refines (runAt_mono P idx xs) (runAt_mono Q idx xs)
    (fun o => o.bind BoxObs.toObs) h
  unfold RefinesFOAt behavAt
  have heq₁ : (fun k => (runAt P idx xs k).map obsV) =
      (fun k => (runAt P idx xs k).map (fun v => (anfBoxObs v).bind BoxObs.toObs)) := by
    funext k; cases runAt P idx xs k <;> simp [Result.map, Result.bind, anfBoxObs_toObs]
  have heq₂ : (fun k => (runAt Q idx xs k).map obsV) =
      (fun k => (runAt Q idx xs k).map (fun v => (anfBoxObs v).bind BoxObs.toObs)) := by
    funext k; cases runAt Q idx xs k <;> simp [Result.map, Result.bind, anfBoxObs_toObs]
  rw [heq₁, heq₂]
  exact hm

theorem lamBehavBoxAt_refines_to_obs {L : Lam.Program} {Q : Program} {idx : Nat}
    {lxs : List Lam.Val} {xs : List Val}
    (h : Behaviour.Refines Eq (lamBehavBoxAt L idx lxs) (behavBoxAt Q idx xs)) :
    Behaviour.Refines Eq (lamBehavAt L idx lxs) (behavAt Q idx xs) := by
  have hm := behaviour_map_refines (lamRunAt_mono L idx lxs) (runAt_mono Q idx xs)
    (fun o => o.bind BoxObs.toObs) h
  unfold lamBehavAt behavAt
  have heq₁ : (fun k => (lamRunAt L idx lxs k).map Lam.Erase.Proof.obsV) =
      (fun k => (lamRunAt L idx lxs k).map (fun v => (lamBoxObs v).bind BoxObs.toObs)) := by
    funext k; cases lamRunAt L idx lxs k <;> simp [Result.map, Result.bind, lamBoxObs_toObs]
  have heq₂ : (fun k => (runAt Q idx xs k).map obsV) =
      (fun k => (runAt Q idx xs k).map (fun v => (anfBoxObs v).bind BoxObs.toObs)) := by
    funext k; cases runAt Q idx xs k <;> simp [Result.map, Result.bind, anfBoxObs_toObs]
  rw [heq₁, heq₂]
  exact hm

theorem refinesFOAt_of_sim {P Q : Program} {idx : Nat} {xs : List Val}
    {R : Val → Val → Prop} {f : Nat → Nat}
    (hobs : ∀ v w, R v w → obsV v = obsV w)
    (hsim : Sim R f (runAt P idx xs) (runAt Q idx xs)) :
    RefinesFOAt P Q idx xs :=
  (hsim.map_eq hobs).refines
    (ClockMono.bind (runAt_mono P idx xs) fun _ => ClockMono.const _)
    (ClockMono.bind (runAt_mono Q idx xs) fun _ => ClockMono.const _)

theorem refinesFOBoxAt_of_sim {P Q : Program} {idx : Nat} {xs : List Val}
    {R : Val → Val → Prop} {f : Nat → Nat}
    (hobs : ∀ v w, R v w → anfBoxObs v = anfBoxObs w)
    (hsim : Sim R f (runAt P idx xs) (runAt Q idx xs)) :
    RefinesFOBoxAt P Q idx xs :=
  (hsim.map_eq hobs).refines
    (ClockMono.bind (runAt_mono P idx xs) fun _ => ClockMono.const _)
    (ClockMono.bind (runAt_mono Q idx xs) fun _ => ClockMono.const _)

private theorem sim_stuck {α β : Type} {R : α → β → Prop} {f : Nat → Nat} (c₂ : Nat → Result β) :
    Sim R f (fun _ => (.stuck : Result α)) c₂ where
  forward _ _ := ⟨0, .stuck⟩
  timeout _ h := nomatch h

/-! ### Conversion (`Anf.convert`) -/

theorem convert_refines_fo_box {L : Lam.Program} {Q : Program} (h : convert L = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavBoxAt L idx (xs.map lamOfFO)) (behavBoxAt Q idx xs) := by
  obtain ⟨S, rfl, rfl⟩ := Convert.Proof.Setting.exists h
  have hsim : Sim S.V (fun k => k + 1) (lamRunAt S.L idx (xs.map lamOfFO)) (runAt S.Q idx xs) := by
    unfold lamRunAt runAt
    rw [S.roots]
    cases hr : S.L.roots[idx]? with
    | none => exact sim_stuck _
    | some g =>
      exact S.run_sim (List.mem_of_getElem? hr) (firstOrderVals_convertVRs hfo)
  exact (hsim.map_eq fun _ _ hvw => convertVR_boxObs hvw).refines
    (ClockMono.bind (lamRunAt_mono S.L idx (xs.map lamOfFO)) fun _ => ClockMono.const _)
    (ClockMono.bind (runAt_mono S.Q idx xs) fun _ => ClockMono.const _)

theorem convert_refines_fo {L : Lam.Program} {Q : Program} (h : convert L = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavAt L idx (xs.map lamOfFO)) (behavAt Q idx xs) :=
  lamBehavBoxAt_refines_to_obs (convert_refines_fo_box h idx xs hfo)

/-! ### Walk-based Passes (`Shrink`, `Inline`, `Specialize`) -/

theorem walkProof_refines_fo_box {P Q : Program} {Valid Xc}
    (H : WalkProof.Hyp P Q Valid Xc) (hroots : Q.roots = P.roots)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOBoxAt P Q idx xs := by
  refine refinesFOBoxAt_of_sim (R := WalkProof.WV Q Valid Xc) (f := id)
    (fun _ _ h => walkWV_boxObs h) ?_
  unfold runAt
  rw [hroots]
  cases P.roots[idx]? with
  | none => exact sim_stuck _
  | some r =>
    have hxs := firstOrderVals_pw (R := WalkProof.WV Q Valid Xc)
      WalkProof.structural.lit WalkProof.structural.box
      (fun c fs h => WalkProof.structural.con c fs fs h) hfo
    exact SimUpTo.sim fun n =>
      Rel.run_simUpTo WalkProof.structural (WalkProof.levels H n).2.2.2 (WalkProof.levels H n).2.1 r hxs

theorem walkProof_refines_fo {P Q : Program} {Valid Xc}
    (H : WalkProof.Hyp P Q Valid Xc) (hroots : Q.roots = P.roots)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs :=
  (walkProof_refines_fo_box H hroots idx xs hfo).toRefinesFOAt

theorem walkProg_refines_fo_box {P Q : Program} {Valid} (H : WalkProof.WalkProg P Q Valid)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOBoxAt P Q idx xs :=
  walkProof_refines_fo_box H.hyp H.roots idx xs hfo

theorem walkProg_refines_fo {P Q : Program} {Valid} (H : WalkProof.WalkProg P Q Valid)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs :=
  (walkProg_refines_fo_box H idx xs hfo).toRefinesFOAt

theorem refines_of_globals_fo_box {P Q : Program} (hroots : Q.roots = P.roots)
    (hknown : Q.known = P.known) (hg : ∀ g, Q.global? g = P.global? g)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOBoxAt P Q idx xs :=
  walkProg_refines_fo_box (Valid := fun _ _ _ _ => False)
    { roots := hroots, known := hknown
      globals := fun g gd h => ⟨gd, by rw [hg, h], rfl, .inl rfl⟩
      suffix := fun _ _ _ _ _ _ h _ _ => h, cknown := fun _ _ _ _ h => h.elim
      cglob := fun _ _ _ _ h => h.elim, cbody := fun _ _ _ _ h => h.elim
      cdisp := fun _ _ _ _ h => h.elim, inl := fun _ _ _ _ _ h => h.elim
      noRed := fun _ _ _ _ h => h.elim } idx xs hfo

theorem refines_of_globals_fo {P Q : Program} (hroots : Q.roots = P.roots)
    (hknown : Q.known = P.known) (hg : ∀ g, Q.global? g = P.global? g)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs :=
  (refines_of_globals_fo_box hroots hknown hg idx xs hfo).toRefinesFOAt

private theorem shrink_stage_refines_fo_box {P0 : Program} {p : Shrink.Params}
    (h0 : P0.GlobalsBelow) {cert : Shrink.Cert} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ i, RefinesFOBoxAt P0 (Shrink.Proof.stage P0 p cert i) idx xs
  | 0 => RefinesFOBoxAt.refl _ _ _
  | i + 1 =>
    (shrink_stage_refines_fo_box h0 idx xs hfo i).trans
      (walkProg_refines_fo_box (Shrink.Proof.roundOn_walkProg (Shrink.Proof.stage_agree h0 i)) idx xs hfo)

theorem shrink_run_refines_fo_box {P0 Q : Program} {p : Shrink.Params} {cert : Shrink.Cert}
    (h0 : P0.WF) (h : Shrink.run p cert P0 = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOBoxAt P0 Q idx xs := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Shrink.Proof.run_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0,
    (shrink_stage_refines_fo_box h0.1 idx xs hfo (cert.foldr max 0)).trans
      (refines_of_globals_fo_box (P := Shrink.Proof.stage P0 p cert (cert.foldr max 0))
        (by rw [hroots, (Shrink.Proof.stage_agree h0.1 _).roots])
        (by rw [hknown, (Shrink.Proof.stage_agree h0.1 _).known])
        (fun g => by
          rw [hQ, Shrink.Proof.stage_global h0.1,
            Nat.min_eq_right (Shrink.Proof.getD_le_foldr cert g)])
        idx xs hfo)⟩

theorem shrink_run_refines_fo {P0 Q : Program} {p : Shrink.Params} {cert : Shrink.Cert}
    (h0 : P0.WF) (h : Shrink.run p cert P0 = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P0 Q idx xs :=
  let ⟨hw, hr⟩ := shrink_run_refines_fo_box h0 h idx xs hfo
  ⟨hw, hr.toRefinesFOAt⟩

theorem inline_round_refines_fo_box {P Q : Program} {r : Inline.Round} {f : Walk.Fires}
    (h0 : P.WF) (h : Inline.round P r = .ok (Q, f))
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOBoxAt P Q idx xs := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Inline.Proof.round_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0, walkProg_refines_fo_box (Valid := Inline.Proof.V P)
    { roots := hroots, known := hknown
      globals := fun g gd hg =>
        ⟨Inline.Proof.after P r g gd, by rw [hQ, ite_eq_left (h0.1 g gd hg), hg]; rfl,
          Inline.Proof.after_walked g gd⟩
      suffix := fun _ _ _ _ _ _ hV _ _ => hV
      cknown := fun _ _ _ _ hV => by rw [hV.1]
      cglob := fun _ _ _ _ hV _ => by rw [hV.1]
      cbody := fun _ _ _ _ hV _ _ => by rw [hV.1]
      cdisp := fun _ _ _ _ hV _ _ _ hgd _ => by rw [← hV.1]; exact hgd
      inl := fun _ _ _ _ _ hV => ⟨hV.1, rfl⟩
      noRed := fun _ _ _ _ hV => hV.2 } idx xs hfo⟩

theorem inline_round_refines_fo {P Q : Program} {r : Inline.Round} {f : Walk.Fires}
    (h0 : P.WF) (h : Inline.round P r = .ok (Q, f))
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P Q idx xs :=
  let ⟨hw, hr⟩ := inline_round_refines_fo_box h0 h idx xs hfo
  ⟨hw, hr.toRefinesFOAt⟩

theorem spec_run_refines_fo_box {P Q : Program} {cert : Specialize.Cert}
    (hw : P.WF) (h : Specialize.run cert P = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOBoxAt P Q idx xs := by
  obtain ⟨st, hi, hQ⟩ := Specialize.Proof.run_inv hw h
  exact ⟨by rw [hQ]; exact hi.ok.1,
    walkProof_refines_fo_box (Specialize.Proof.hyp hw hi hQ) (by rw [hQ]; exact hi.roots) idx xs hfo⟩

theorem spec_run_refines_fo {P Q : Program} {cert : Specialize.Cert}
    (hw : P.WF) (h : Specialize.run cert P = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P Q idx xs :=
  let ⟨hw', hr⟩ := spec_run_refines_fo_box hw h idx xs hfo
  ⟨hw', hr.toRefinesFOAt⟩

/-! ### Pruning (`Prune.run`) -/

theorem prune_run_refines_fo_box {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Prune.run P).WF ∧ RefinesFOBoxAt P (Prune.run P) idx xs := by
  refine ⟨(Prune.Proof.run_refines hw).1, ?_⟩
  let X := Prune.Proof.setting hw.1 hw.2
  have hroots : X.Q.roots = X.P.roots.map fun r => X.m.getD r r := by
    show (Prune.run P).roots = _
    rw [Prune.Proof.run_eq' P]; rfl
  have hS : ∀ r ∈ X.P.roots, X.S.contains r = true := fun r hr =>
    (Prune.Proof.run_seen hw.1).2 r hr
  refine refinesFOBoxAt_of_sim (R := Prune.Proof.RV X) (f := id)
    (fun _ _ h => pruneRV_boxObs h) ?_
  unfold runAt
  rw [show Prune.run P = X.Q from rfl, hroots, List.getElem?_map]
  cases hr : P.roots[idx]? with
  | none =>
    simp only [show X.P.roots[idx]? = none from hr, Option.map_none]
    exact sim_stuck _
  | some r =>
    simp only [show X.P.roots[idx]? = some r from hr, Option.map_some]
    have hrS := hS r (List.mem_of_getElem? hr)
    have hxs := firstOrderVals_pw (R := Prune.Proof.RV X)
      Prune.Proof.base.lit Prune.Proof.base.box
      (fun c fs h => Prune.Proof.base.con c fs fs h) hfo
    refine SimUpTo.sim fun n => ?_
    obtain ⟨-, ha, -, hg⟩ := Prune.Proof.levels (X := X) n
    exact (SimUpTo.bind (evalBind_mono X.Q [] _) (fun g => applyN_mono X.Q g _)
      ((hg r hrS).congr (fun k => evalBind_glob X.P k [] r) (fun k => evalBind_glob X.Q k [] _))
      fun _ _ hfg => ha hfg hxs).congr (fun k => run_eq X.P k r _) (fun k => run_eq X.Q k _ _)

theorem prune_run_refines_fo {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Prune.run P).WF ∧ RefinesFOAt P (Prune.run P) idx xs :=
  let ⟨hw', hr⟩ := prune_run_refines_fo_box hw idx xs hfo
  ⟨hw', hr.toRefinesFOAt⟩

/-! ### Middle-End Pipeline (`Anf.Pipeline.run`) -/

private theorem checkReachable_refines_fo_box {cap : Nat} {P P1 Q : Program}
    {idx : Nat} {xs : List Val}
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (h1 : P1.WF ∧ RefinesFOBoxAt P P1 idx xs) (h : Pipeline.checkReachable P1 cap = .ok Q) :
    Q.WF ∧ RefinesFOBoxAt P Q idx xs := by
  rw [Pipeline.Proof.checkReachable_ok h]
  obtain ⟨hw2, hr2⟩ := prune_run_refines_fo_box h1.1 idx xs hfo
  exact ⟨hw2, h1.2.trans hr2⟩

private theorem step_refines_fo_box (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (s : Pipeline.Step) (P Q : Program), P.WF → s.run p P cap = .ok Q →
      Q.WF ∧ RefinesFOBoxAt P Q idx xs
  | .shrink _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨_, hs, hc⟩ := Lam.ModesOk.bind_ok h
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      exact shrink_run_refines_fo_box hw hs idx xs hfo
    · cases h
  | .inline _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨⟨_, _⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      exact checkReachable_refines_fo_box hfo (inline_round_refines_fo_box hw hr idx xs hfo) hc
    · cases h
  | .specialize _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    obtain ⟨_, hspec, hc⟩ := Lam.ModesOk.bind_ok h
    exact checkReachable_refines_fo_box hfo (spec_run_refines_fo_box hw hspec idx xs hfo) hc
  | .prune, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    cases h
    exact prune_run_refines_fo_box hw idx xs hfo

private theorem steps_refines_fo_box (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.Step) (P Q : Program), P.WF →
      steps.foldlM (fun P s => s.run p P cap) P = .ok Q →
      Q.WF ∧ RefinesFOBoxAt P Q idx xs
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hw, RefinesFOBoxAt.refl _ _ _⟩
  | s :: steps, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hr1⟩ := step_refines_fo_box p idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := steps_refines_fo_box p idx xs hfo steps P1 Q hw1 h2
    exact ⟨hw2, hr1.trans hr2⟩

/-- **`Anf.Pipeline.run` refines on all first-order arguments** under non-lossy `BoxObs`. -/
theorem Pipeline.Proof.run_refines_fo_box {cert : Pipeline.Cert} {L : Lam.Program} {Q : Program}
    {cap : Nat} (h : Pipeline.run cert L cap = .ok Q) (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavBoxAt L idx (xs.map lamOfFO)) (behavBoxAt Q idx xs) := by
  unfold Pipeline.run at h
  obtain ⟨P, h1, h2⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨P0, h0, hc⟩ := Lam.ModesOk.bind_ok h1
  obtain ⟨L', hl, h0⟩ := Lam.ModesOk.bind_ok h0
  rw [← Pipeline.Proof.checkLamNodes_ok hl] at h0
  have hP : P = P0 := Pipeline.Proof.checkGlobalNodes_ok hc
  rw [hP] at h2
  have hconv := convert_refines_fo_box h0 idx xs hfo
  have hst := (steps_refines_fo_box cert.shrink idx xs hfo cert.steps P0 Q
    (Pipeline.Proof.convert_wf h0) h2).2
  exact (hconv.trans hst).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

/-- **`Anf.Pipeline.run` refines on all first-order arguments**. -/
theorem Pipeline.Proof.run_refines_fo {cert : Pipeline.Cert} {L : Lam.Program} {Q : Program}
    {cap : Nat} (h : Pipeline.run cert L cap = .ok Q) (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavAt L idx (xs.map lamOfFO)) (behavAt Q idx xs) :=
  lamBehavBoxAt_refines_to_obs (Pipeline.Proof.run_refines_fo_box h idx xs hfo)

/-! ### Entries, Defunctionalization, Narrowing, Dead Parameters, and `Pipeline.closures` -/

theorem entry_run_refines_fo_box {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOBoxAt P E idx xs := by
  have L := Rel.Ident.level_ext (Entry.Proof.run_extends hw h)
  have hxs := firstOrderVals_pw (R := Rel.IdV)
    Rel.Ident.structural.lit Rel.Ident.structural.box
    (fun c fs h => Rel.Ident.structural.con c fs fs h) hfo
  refine refinesFOBoxAt_of_sim (R := Rel.IdV) (f := id)
    (fun _ _ h => idV_boxObs h) (SimUpTo.sim fun N => ?_)
  unfold runAt
  cases hr : E.roots[idx]? with
  | none =>
    have : P.roots[idx]? = none := by
      rw [List.getElem?_eq_none_iff] at hr ⊢
      rw [← Entry.Proof.run_roots_length h]; exact hr
    rw [this]; exact SimUpTo.stuck _
  | some r' =>
    obtain ⟨r, n, hp, hd, hcase⟩ := Entry.Proof.run_root h hr
    rw [hp]
    have hs := Rel.run_simUpTo Rel.Ident.structural (L N).glob (L N).app r hxs
    rcases hcase with ⟨-, rfl⟩ | he
    · exact hs
    · exact (SimUpTo.laterR (run_mono E r _) hs).congr (fun _ => rfl)
        (fun k => Entry.Proof.run_entry he rfl (hdecl n hd) k)

theorem entry_run_refines_fo {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOAt P E idx xs :=
  (entry_run_refines_fo_box hw h idx xs hfo hdecl).toRefinesFOAt

theorem defun_run_refines_fo_box {P Q : Program} {cap : Nat}
    (hwf : ∀ g gd, P.global? g = some gd → g < P.size) (h : Anf.defun P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (har : ∀ r gd, P.roots[idx]? = some r → P.global? r = some gd → xs.length = gd.ps.length) :
    RefinesFOBoxAt P Q idx xs := by
  obtain ⟨X, rfl, rfl, hX⟩ := Defun.Proof.run_valid hwf (Defun.Proof.defun_run h)
  have hxs : Pw (Defun.Proof.DV X) xs xs :=
    firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (Defun.Proof.dvs_of_pw h)) hfo
  refine refinesFOBoxAt_of_sim (R := Defun.Proof.DV X) (f := id)
    (fun _ _ h => defunDV_boxObs h) (SimUpTo.sim fun n => ?_)
  unfold runAt
  rw [hX.roots]
  cases hr : X.P.roots[idx]? with
  | none => exact SimUpTo.stuck _
  | some r =>
    refine SimUpTo.congr ?_ (fun k => run_eq X.P k r xs) (fun k => run_eq X.Q k r xs)
    cases hg : X.P.global? r with
    | none =>
      exact (SimUpTo.stuck _).congr (fun k => by rw [evalBind_glob, hg]; rfl) (fun _ => rfl)
    | some gd =>
      obtain ⟨gd', hq, hps, htr⟩ := hX.old r gd hg
      have hxl : xs.length = gd.ps.length := har r gd hr hg
      by_cases hnil : gd.ps = []
      · have hps' : gd'.ps = [] := by rw [hps, hnil]
        have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hxl, hnil]; rfl)
        rw [hnil] at htr
        refine (SimUpTo.bind (d := fun f k => applyN X.P k f []) (d' := fun f k => applyN X.Q k f [])
          (ClockMono.later (eval_mono X.Q [] [] gd'.body)) (fun w => applyN_mono X.Q w [])
          (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr (Nat.zero_le _) .nil .nil)
          fun v w hvw => (SimUpTo.ok hvw).congr (fun k => applyN_nil' X.P k v)
            (fun k => applyN_nil' X.Q k w)).congr (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg, hxs0]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_caf hnil]
        · rw [evalBind_glob, hq, hxs0]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_caf hps']
      · have hne' : gd'.ps ≠ [] := by rw [hps]; exact hnil
        have hN : 0 < gd.ps.length := List.length_pos_iff.2 hnil
        refine (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr
          (by rw [List.length_append, List.length_reverse, hxl]; omega)
          (Defun.Proof.dvs_of_pw (hxs.reverse.append .nil)) .nil).congr
          (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_fn hnil, Result.bind_ok, Defun.Proof.applyN_exact hxl hN]
        · rw [evalBind_glob, hq]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_fn hne', Result.bind_ok,
            Defun.Proof.applyN_exact (by rw [hxl, hps]) (by rw [hps]; exact hN)]

theorem defun_run_refines_fo {P Q : Program} {cap : Nat}
    (hwf : ∀ g gd, P.global? g = some gd → g < P.size) (h : Anf.defun P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (har : ∀ r gd, P.roots[idx]? = some r → P.global? r = some gd → xs.length = gd.ps.length) :
    RefinesFOAt P Q idx xs :=
  (defun_run_refines_fo_box hwf h idx xs hfo har).toRefinesFOAt

private theorem firstOrderVal_closOk (a : Defun.Narrow.KAbs) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ClosOk a v
  | .lit l, _ => Defun.Narrow.Proof.ClosOk.lit a l
  | .box, _ => Defun.Narrow.Proof.ClosOk.box a
  | .con (.src s) fs, _ => Defun.Narrow.Proof.ClosOk.src a s fs
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h

private theorem firstOrderVal_valOk (dc : Defun.Narrow.DecCert) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ValOk dc v
  | .lit l, _ => .lit l
  | .box, _ => .box
  | .con (.src s) fs, h => by
    have hfs := isFirstOrderVal_con_src.1 h
    have hall : ∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v :=
      aux fs fun v hv => firstOrderVal_valOk dc v (hfs v hv)
    exact .con (.src s) fs
      (fun _ v hv => hall v (List.mem_of_getElem? hv))
      (fun _ v hv => firstOrderVal_closOk _ v (hfs v (List.mem_of_getElem? hv)))
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v) →
      ∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v
    | _, h => h

private theorem applyN_valOk_sim_box {P Q : Program} {dc : Defun.Narrow.DecCert}
    {rflow : Defun.Narrow.KAbs} {n : Nat} {v w : Val}
    (hvw : Defun.Narrow.Proof.ValRel dc rflow v w) (xs : List Val) :
    SimUpTo (fun a b => anfBoxObs a = anfBoxObs b) n
      (fun k => applyN P k v xs) (fun k => applyN Q k w xs) := by
  obtain ⟨rfl, hv, _⟩ := hvw
  cases xs with
  | nil =>
    exact (SimUpTo.ok (R := fun a b => anfBoxObs a = anfBoxObs b) (v := v) (w := v) rfl).congr
      (fun k => applyN_nil' P k v) (fun k => applyN_nil' Q k v)
  | cons x rest =>
    refine (SimUpTo.stuck _).congr (fun k => applyN_not_clos P k v x rest hv.not_clos) (fun _ => rfl)

private theorem narrow_closed_refines_fo_box {P Q : Program}
    {dc : Defun.Narrow.DecCert} {S : GlobalId → Prop}
    (hcl : Defun.Narrow.Proof.Closed P Q dc S) (hroots : Q.roots = P.roots)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOBoxAt P Q idx xs := by
  refine refinesFOBoxAt_of_sim (R := fun a b => anfBoxObs a = anfBoxObs b) (f := id)
    (fun _ _ h => h) (SimUpTo.sim fun n => ?_)
  unfold runAt
  rw [hroots]
  cases hr : P.roots[idx]? with
  | none => exact SimUpTo.stuck _
  | some r =>
    dsimp only
    have hrMem : r ∈ P.roots := List.mem_of_getElem? hr
    have hSr : S r := hcl.roots r hrMem
    cases hPr : P.global? r with
    | none =>
      refine (SimUpTo.stuck _).congr (fun k => ?_) (fun _ => rfl)
      rw [run_eq, evalBind_glob, hPr]; rfl
    | some gd =>
      have hcall := Defun.Narrow.Proof.callOk_all hcl n
      cases hps : gd.ps with
      | nil =>
        have hcaf := (hcall r gd hPr (.inr hSr)).1 hps []
        refine (SimUpTo.bind (evalBind_mono Q [] (.glob r)) (fun w => applyN_mono Q w xs) hcaf
          fun v w hvw => applyN_valOk_sim_box hvw xs).congr
          (fun k => run_eq P k r xs) (fun k => run_eq Q k r xs)
      | cons bm bms =>
        have hQgd : ∃ gd', Q.global? r = some gd' ∧ gd'.ps.length = (bm :: bms).length := by
          cases hdk : Walk.isDispatchKey gd.key with
          | false =>
            obtain ⟨gd', _, hQg, hps', _, _⟩ := hcl.nonDisp r gd hPr hdk
            exact ⟨gd', hQg, by rw [hps', hps]⟩
          | true =>
            obtain ⟨hQg, _⟩ := hcl.disp r gd hSr hPr hdk
            exact ⟨gd, hQg, by rw [hps]⟩
        obtain ⟨gd', hQr, hpslen'⟩ := hQgd
        have hpsEq : gd'.ps.length = gd.ps.length := by rw [hpslen', ← hps]
        cases hps' : gd'.ps with
        | nil => simp [hps'] at hpslen'
        | cons bm' bms' =>
          cases hxs : xs with
          | nil =>
            refine (SimUpTo.ok (v := Val.clos [] gd.ps.length gd.body [])
              (w := Val.clos [] gd'.ps.length gd'.body []) rfl).congr (fun k => ?_) (fun k => ?_)
            · rw [run_eq, evalBind_glob, hPr]; simp [Result.ofOption, globVal, hps, applyN_nil']
            · rw [run_eq, evalBind_glob, hQr]; simp [Result.ofOption, globVal, hps', applyN_nil']
          | cons x0 xrest =>
            by_cases hunder : (x0 :: xrest).length < gd.ps.length
            · have hunder' : (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
              have hlt : xrest.length < bms.length := by simp [hps] at hunder; omega
              have hlt' : xrest.length < bms'.length := by simp [hps'] at hunder'; omega
              refine (SimUpTo.later fun _ _ => SimUpTo.ok
                (v := Val.clos [] gd.ps.length gd.body (x0 :: xrest))
                (w := Val.clos [] gd'.ps.length gd'.body (x0 :: xrest)) rfl).congr
                (fun k => ?_) (fun k => ?_)
              · rw [run_eq, evalBind_glob, hPr]
                simp [Result.ofOption, globVal, hps, applyN_clos, hlt]
              · rw [run_eq, evalBind_glob, hQr]
                simp [Result.ofOption, globVal, hps', applyN_clos, hlt']
            · have hunder' : ¬ (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
              let takeVs : List Val := (x0 :: xrest).take gd.ps.length
              let dropVs : List Val := (x0 :: xrest).drop gd.ps.length
              have htakeLen : takeVs.length = gd.ps.length := by
                simp only [takeVs, List.length_take]; omega
              have htakeEq : (x0 :: xrest).take gd'.ps.length = takeVs := by
                simp only [takeVs, hpsEq]
              have hdropEq : (x0 :: xrest).drop gd'.ps.length = dropVs := by
                simp only [dropVs, hpsEq]
              have htakeOk : Defun.Narrow.Proof.EnvOk dc
                  (Defun.Narrow.paramFlows P dc r gd.ps.length) takeVs := by
                intro i v hi
                have hvInXs : v ∈ xs := by
                  rw [hxs]; exact List.mem_of_mem_take (List.mem_of_getElem? hi)
                exact ⟨firstOrderVal_valOk dc v (hfo v hvInXs),
                  firstOrderVal_closOk _ v (hfo v hvInXs)⟩
              have hnlt : ¬ xrest.length < bms.length := by simp [hps] at hunder; omega
              have hnlt' : ¬ xrest.length < bms'.length := by simp [hps'] at hunder'; omega
              have htk : (x0 :: xrest).take (bms.length + 1) = takeVs := by simp [takeVs, hps]
              have hdr : (x0 :: xrest).drop (bms.length + 1) = dropVs := by simp [dropVs, hps]
              have htk' : (x0 :: xrest).take (bms'.length + 1) = takeVs := by
                rw [← htakeEq, hps']; rfl
              have hdr' : (x0 :: xrest).drop (bms'.length + 1) = dropVs := by
                rw [← hdropEq, hps']; rfl
              refine (SimUpTo.later
                (c₁ := fun k => (eval P k takeVs.reverse [] gd.body).bind fun v => applyN P (k + 1) v dropVs)
                (c₂ := fun k => (eval Q k takeVs.reverse [] gd'.body).bind fun v => applyN Q (k + 1) v dropVs)
                fun m' _ => ?_).congr (fun k => ?_) (fun k => ?_)
              · have hbodySim : SimUpTo (Defun.Narrow.Proof.ValRel dc (Defun.Narrow.retFlow dc r)) m'
                    (fun k => eval P k takeVs.reverse [] gd.body)
                    (fun k => eval Q k takeVs.reverse [] gd'.body) := by
                  have hcm := Defun.Narrow.Proof.callOk_all hcl m'
                  cases hdk : Walk.isDispatchKey gd.key with
                  | false =>
                    obtain ⟨gd1, st', hQ1, _, hck, hu⟩ := hcl.nonDisp r gd hPr hdk
                    rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                    exact Defun.Narrow.Proof.checkRewriteExp_sim hcl hcm gd.body (Nat.le_refl m')
                      (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                      (Defun.Narrow.Proof.PlainJEnv.nil P Q dc _ m') hck hu
                  | true =>
                    obtain ⟨hQ1, u, hck, hu⟩ := hcl.disp r gd hSr hPr hdk
                    rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                    exact Defun.Narrow.Proof.checkExpPlain_sim hcl hcm (Nat.le_refl m')
                      (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                      (Defun.Narrow.Proof.PlainJEnv.nil P Q dc _ m') hck hu
                refine SimUpTo.bind (eval_mono Q takeVs.reverse [] gd'.body)
                  (fun w _ _ h => applyN_mono Q w dropVs (Nat.succ_le_succ h))
                  hbodySim fun v w hvw => ?_
                obtain ⟨rfl, hv, _⟩ := hvw
                cases hdrop : dropVs with
                | nil =>
                  exact (SimUpTo.ok (R := fun a b => anfBoxObs a = anfBoxObs b) (v := v) (w := v) rfl).congr
                    (fun k => applyN_nil' P (k + 1) v)
                    (fun k => applyN_nil' Q (k + 1) v)
                | cons d0 drest =>
                  refine (SimUpTo.stuck _).congr
                    (fun k => applyN_not_clos P (k + 1) v d0 drest hv.not_clos) (fun _ => rfl)
              · rw [run_eq, evalBind_glob, hPr]
                simp only [Result.ofOption, Result.bind_ok, globVal, hps, List.length_cons,
                  applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                  Nat.add_lt_add_iff_right, hnlt, enter, List.nil_append, List.append_nil, htk, hdr]
              · rw [run_eq, evalBind_glob, hQr]
                simp only [Result.ofOption, Result.bind_ok, globVal, hps', List.length_cons,
                  applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                  Nat.add_lt_add_iff_right, hnlt', enter, List.nil_append, List.append_nil, htk', hdr']

theorem narrow_run_refines_fo_box {c : Defun.Narrow.Cert} {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Defun.Narrow.run c P).WF ∧ RefinesFOBoxAt P (Defun.Narrow.run c P) idx xs := by
  rcases Defun.Narrow.Proof.run_spec (c := c) hw with h | ⟨_, hw', _, hcl⟩
  · rw [h]; exact ⟨hw, RefinesFOBoxAt.refl _ _ _⟩
  · exact ⟨hw', narrow_closed_refines_fo_box hcl (Defun.Narrow.Proof.run_tables c P).2.2 idx xs hfo⟩

theorem narrow_run_refines_fo {c : Defun.Narrow.Cert} {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Defun.Narrow.run c P).WF ∧ RefinesFOAt P (Defun.Narrow.run c P) idx xs :=
  let ⟨hw', hr⟩ := narrow_run_refines_fo_box hw idx xs hfo
  ⟨hw', hr.toRefinesFOAt⟩

theorem deadParam_run_refines_fo_box {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (DeadParam.run P).WF ∧ RefinesFOBoxAt P (DeadParam.run P) idx xs := by
  rcases DeadParam.Proof.run_spec hw with h | ⟨hw', hglob, _, _, _⟩
  · rw [h]; exact ⟨hw, RefinesFOBoxAt.refl _ _ _⟩
  · refine ⟨hw', ?_⟩
    let X : DeadParam.Proof.Setting :=
      { P, Q := DeadParam.run P, plan := _, known := (DeadParam.Proof.run_tables P).1, oldGlob := hglob }
    have hroots : X.Q.roots = X.P.roots := DeadParam.Proof.run_roots P
    have hxs : Pw (DeadParam.Proof.DV X) xs xs :=
      firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (DeadParam.Proof.of_pw h)) hfo
    refine refinesFOBoxAt_of_sim (R := DeadParam.Proof.DV X) (f := id)
      (fun _ _ h => deadParamDV_boxObs h) (SimUpTo.sim fun n => ?_)
    unfold runAt
    rw [show DeadParam.run P = X.Q from rfl, hroots]
    cases X.P.roots[idx]? with
    | none => exact SimUpTo.stuck _
    | some r =>
      refine (SimUpTo.bind (evalBind_mono X.Q [] (.glob r)) (fun w => applyN_mono X.Q w xs)
        (((DeadParam.Proof.levels X n).2.2.2 r).congr (fun k => evalBind_glob X.P k [] r)
          (fun k => evalBind_glob X.Q k [] r))
        fun _ _ hvw => (DeadParam.Proof.levels X n).2.1 hvw hxs).congr
        (fun k => run_eq X.P k r xs) (fun k => run_eq X.Q k r xs)

theorem deadParam_run_refines_fo {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (DeadParam.run P).WF ∧ RefinesFOAt P (DeadParam.run P) idx xs :=
  let ⟨hw', hr⟩ := deadParam_run_refines_fo_box hw idx xs hfo
  ⟨hw', hr.toRefinesFOAt⟩

private theorem postStep_refines_fo_box (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) (s : Pipeline.PostStep) (P Q : Program)
    (hw : P.WF) (h : s.run prm P cap = .ok Q) : Q.WF ∧ RefinesFOBoxAt P Q idx xs := by
  cases s with
  | shrink _ =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨_, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact shrink_run_refines_fo_box hw hs idx xs hfo
    · cases h
  | inline _ =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨⟨_, _⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact inline_round_refines_fo_box hw hr idx xs hfo
    · cases h
  | prune =>
    simp only [Pipeline.PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact prune_run_refines_fo_box hw idx xs hfo
  | narrow _ =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact narrow_run_refines_fo_box hw idx xs hfo
  | deadParam =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact deadParam_run_refines_fo_box hw idx xs hfo

private theorem postSteps_refines_fo_box (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.PostStep) (P Q : Program), P.WF →
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      Q.WF ∧ RefinesFOBoxAt P Q idx xs
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hw, RefinesFOBoxAt.refl _ _ _⟩
  | s :: rest, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hr1⟩ := postStep_refines_fo_box prm idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := postSteps_refines_fo_box prm idx xs hfo rest P1 Q hw1 h2
    exact ⟨hw2, hr1.trans hr2⟩

private theorem runPost_refines_fo_box {pc : Pipeline.PostCert} {P Q : Program} {cap : Nat}
    (hw : P.WF) (h : Pipeline.runPost pc P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOBoxAt P Q idx xs := by
  unfold Pipeline.runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact ⟨hw, RefinesFOBoxAt.refl _ _ _⟩
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [Pipeline.Proof.checkGlobalNodes_ok h2]
      exact postSteps_refines_fo_box pc.shrink idx xs hfo (s :: rest) P P1 hw h1
    · cases h2

/-- **`Anf.Pipeline.closures` refines on all first-order arguments** matching
the root's declared parameter count, under non-lossy `BoxObs`. -/
theorem Pipeline.Proof.closures_refines_fo_box {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat}
    (hw : P.WF) (h : Pipeline.closures decl P post cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOBoxAt P Q idx xs := by
  rcases Pipeline.Proof.closures_cases h with ⟨-, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · exact RefinesFOBoxAt.refl _ _ _
  · have hwE := Entry.Proof.run_wf hw he
    have hE := entry_run_refines_fo_box hw he idx xs hfo hdecl
    have har : ∀ r gd, E.roots[idx]? = some r → E.global? r = some gd → xs.length = gd.ps.length := by
      intro r gd hrE hgE
      obtain ⟨_, n, -, hd, hcase⟩ := Entry.Proof.run_root he hrE
      rw [hdecl n hd]
      rcases hcase with ⟨ha, rfl⟩ | hnew
      · obtain ⟨gd0, hg0, hn⟩ := Option.map_eq_some_iff.1 ha
        rw [Entry.Proof.run_global_old hw he hg0, Option.some.injEq] at hgE
        subst hgE; exact hn.symm
      · rw [hnew, Option.some.injEq] at hgE
        subst hgE; simp [Entry.entryDef]
    have h8ref := defun_run_refines_fo_box hwE.1 h8 idx xs hfo har
    have hw8 := (Defun.Proof.step_correct hwE h8).1
    have hpost := (runPost_refines_fo_box hw8 hr idx xs hfo).2
    exact (hE.trans h8ref).trans hpost

/-- **`Anf.Pipeline.closures` refines on all first-order arguments** matching
the root's declared parameter count. -/
theorem Pipeline.Proof.closures_refines_fo {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat}
    (hw : P.WF) (h : Pipeline.closures decl P post cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOAt P Q idx xs :=
  (Pipeline.Proof.closures_refines_fo_box hw h idx xs hfo hdecl).toRefinesFOAt

end IxCC.Anf

/-! ## Section 2: Structured Front-to-Fir Refinement, Uniqueness, and Verification Bridge -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)

/-! ### Source Determinism and Readback Helpers -/

/-- Two terminating `Src.run` evaluations on the same root and arguments return the
exact same `Src.Value`. -/
theorem src_run_unique {P : Src.Program} {k k' : Nat} {c : Src.CId} {xs : List Src.Value}
    {v v' : Src.Value}
    (h1 : Src.run P k c xs = .ok v) (h2 : Src.run P k' c xs = .ok v') : v' = v := by
  have heq := (Src.run_mono P c xs).eq_of_ne_timeout (k := k) (k' := k')
    (by rw [h1]; simp) (by rw [h2]; simp)
  rw [h1, h2] at heq
  exact (Result.ok.inj heq).symm

/-- A `Src.run` evaluation that terminates with `.ok v` at some clock `k` cannot be
`.stuck` at any other clock `k'`. -/
theorem src_run_not_stuck {P : Src.Program} {k k' : Nat} {c : Src.CId} {xs : List Src.Value}
    {v : Src.Value}
    (h1 : Src.run P k c xs = .ok v) (h2 : Src.run P k' c xs = .stuck) : False := by
  have heq := (Src.run_mono P c xs).eq_of_ne_timeout (k := k) (k' := k')
    (by rw [h1]; simp) (by rw [h2]; simp)
  rw [h1, h2] at heq
  cases heq

/-- `Src.readbackAll P v = some (.nat n)` holds if and only if `v = .lit n`. -/
theorem srcReadbackAll_eq_nat_iff {P : Src.Program} {v : Src.Value} {n : Nat} :
    Src.readbackAll P v = some (.nat n) ↔ v = .lit n := by
  cases v with
  | lit m => simp [Src.readbackAll, Src.readback]
  | str _ => simp [Src.readbackAll, Src.readback]
  | con c ls _ fs =>
    constructor
    · intro h
      unfold Src.readbackAll Src.readback at h
      simp only [bind, Option.bind] at h
      cases hrf : Src.readbackFields P (fun _ _ _ => true) c ls 0 fs with
      | none => rw [hrf] at h; cases h
      | some _ => rw [hrf] at h; simp only [pure] at h; cases h
    · intro h; cases h
  | clo _ _ _ _ _ | pap _ _ _ | irr _ _ _ => simp [Src.readbackAll, Src.readback]

/-- `Src.readbackAll P v = some (.bytes bs)` holds if and only if `v = .str s` with
`s.toUTF8.toList = bs`. -/
theorem srcReadbackAll_eq_bytes_iff {P : Src.Program} {v : Src.Value} {bs : List UInt8} :
    Src.readbackAll P v = some (.bytes bs) ↔ ∃ s : String, v = .str s ∧ s.toUTF8.toList = bs := by
  cases v with
  | lit _ => simp [Src.readbackAll, Src.readback]
  | str s => simp [Src.readbackAll, Src.readback]
  | con c ls _ fs =>
    constructor
    · intro h
      unfold Src.readbackAll Src.readback at h
      simp only [bind, Option.bind] at h
      cases hrf : Src.readbackFields P (fun _ _ _ => true) c ls 0 fs with
      | none => rw [hrf] at h; cases h
      | some _ => rw [hrf] at h; simp only [pure] at h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | clo _ _ _ _ _ | pap _ _ _ | irr _ _ _ => simp [Src.readbackAll, Src.readback]

/-- Source observation through erasure for a `FrontFir` artifact's checked program. -/
def FrontFir.srcObs (f : FrontFir) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram f.src f.checked) v).bind Lam.Erase.Proof.obsV

/-- Non-lossy source observation through erasure, preserving kept erased slots
(`.irr`/`.box`) as `Anf.BoxObs.erased` instead of collapsing enclosing constructors to `none`. -/
def FrontFir.srcBoxObs (f : FrontFir) (v : Src.Value) : Option Anf.BoxObs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram f.src f.checked) v).bind Anf.lamBoxObs

theorem FrontFir.srcBoxObs_toObs (f : FrontFir) (v : Src.Value) :
    (f.srcBoxObs v).bind Anf.BoxObs.toObs = f.srcObs v := by
  unfold FrontFir.srcBoxObs FrontFir.srcObs
  cases Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram f.src f.checked) v with
  | none => rfl
  | some w => exact Anf.lamBoxObs_toObs w

theorem srcObs_lit (f : FrontFir) (n : Nat) : f.srcObs (.lit n) = some (.nat n) := rfl

theorem srcObs_of_readbackAll_nat {f : FrontFir} {v : Src.Value} {n : Nat}
    (hrb : Src.readbackAll f.src v = some (.nat n)) : f.srcObs v = some (.nat n) := by
  rw [srcReadbackAll_eq_nat_iff.mp hrb]
  rfl

theorem srcObs_of_readbackAll_bytes {f : FrontFir} {v : Src.Value} {bs : List UInt8}
    (hrb : Src.readbackAll f.src v = some (.bytes bs)) : f.srcObs v = some (.bytes bs) := by
  obtain ⟨s, rfl, hs⟩ := srcReadbackAll_eq_bytes_iff.mp hrb
  rw [← hs]
  rfl

/-! ### Structured First-Order Argument Relation -/

/-- Exact declared parameter count at root `idx` for an arbitrary argument list length. -/
def ExactDeclaredFO (src : Src.Program) (idx : Nat) (arity : Nat) : Prop :=
  ∀ addr c, src.roots[idx]? = some (addr, c) → ∀ n, declaredParams src c = some n → arity = n

/-- Coverage predicate for structured first-order inputs of arity `arity` at root `idx`:
either `arity` matches the source root's declared parameter count, or the closures step
left the middle-end program unchanged. -/
def FrontFir.CoveredFO (f : FrontFir) (cfg : Config) (c : Cert) (idx : Nat) (arity : Nat) : Prop :=
  ExactDeclaredFO f.src idx arity ∨ Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf

/-- A single first-order value aligned across `Src`, `Lam`, `Anf`, and `Fir` for `f`. -/
def StructuredVal (f : FrontFir) (sv : Src.Value) (fv : Fir.Val) : Prop :=
  ∃ anfVal : Anf.Val,
    Anf.isFirstOrderVal anfVal = true ∧
    (∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G
      sv (Anf.lamOfFO anfVal)) ∧
    Fir.Proof.VR f.anf anfVal fv

theorem StructuredVal.nat (f : FrontFir) (n : Nat) :
    StructuredVal f (.lit n) (.lit (.nat n)) :=
  ⟨.lit (.nat n), by simp [Anf.isFirstOrderVal], fun _ => by simp only [Anf.lamOfFO]; exact .lit, .lit (.nat n)⟩

theorem StructuredVal.str (f : FrontFir) (s : String) :
    StructuredVal f (.str s) (.lit (.str s)) :=
  ⟨.lit (.str s), by simp [Anf.isFirstOrderVal], fun _ => by simp only [Anf.lamOfFO]; exact .str, .lit (.str s)⟩

/-- A structured first-order argument list aligned across `Src`, `Lam`, `Anf`, and `Fir`
for a `FrontFir` artifact `f`. -/
def StructuredArgs (f : FrontFir) (srcArgs : List Src.Value) (firArgs : List Fir.Val) : Prop :=
  ∃ anfArgs : List Anf.Val,
    (∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true) ∧
    (∀ G, Lam.Erase.Proof.Forall2
      (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
      srcArgs (anfArgs.map Anf.lamOfFO)) ∧
    Fir.Proof.VRs f.anf anfArgs firArgs

theorem StructuredArgs.nil (f : FrontFir) : StructuredArgs f [] [] :=
  ⟨[], (fun _ h => by cases h), fun _ => Lam.Erase.Proof.Forall2.nil, IxCC.Sem.Forall2.nil⟩

theorem StructuredArgs.cons {f : FrontFir} {sv : Src.Value} {fv : Fir.Val}
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hv : StructuredVal f sv fv) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (sv :: srcArgs) (fv :: firArgs) := by
  obtain ⟨av, hfoV, hlamV, hfirV⟩ := hv
  obtain ⟨avs, hfoVs, hlamVs, hfirVs⟩ := hrest
  exact ⟨av :: avs,
    fun v hmem => by
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hfoV
      · exact hfoVs v htl,
    fun G => .cons (hlamV G) (hlamVs G),
    .cons hfirV hfirVs⟩

theorem StructuredArgs.cons_nat {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (n : Nat) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (.lit n :: srcArgs) (.lit (.nat n) :: firArgs) :=
  StructuredArgs.cons (.nat f n) hrest

theorem StructuredArgs.cons_str {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (s : String) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (.str s :: srcArgs) (.lit (.str s) :: firArgs) :=
  StructuredArgs.cons (.str f s) hrest

private theorem lamForall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : Lam.Erase.Proof.Forall2 R xs₁ ys₁) (h2 : Lam.Erase.Proof.Forall2 R xs₂ ys₂) :
    Lam.Erase.Proof.Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

private theorem semForall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : IxCC.Sem.Forall2 R xs₁ ys₁) (h2 : IxCC.Sem.Forall2 R xs₂ ys₂) :
    IxCC.Sem.Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem StructuredArgs.append {f : FrontFir}
    {s1 s2 : List Src.Value} {f1 f2 : List Fir.Val}
    (h1 : StructuredArgs f s1 f1) (h2 : StructuredArgs f s2 f2) :
    StructuredArgs f (s1 ++ s2) (f1 ++ f2) := by
  obtain ⟨a1, hfo1, hlam1, hfir1⟩ := h1
  obtain ⟨a2, hfo2, hlam2, hfir2⟩ := h2
  exact ⟨a1 ++ a2,
    fun v hmem => by
      rcases List.mem_append.mp hmem with hm | hm
      · exact hfo1 v hm
      · exact hfo2 v hm,
    fun G => by rw [List.map_append]; exact lamForall2_append (hlam1 G) (hlam2 G),
    semForall2_append hfir1 hfir2⟩

theorem StructuredArgs.ofNats (f : FrontFir) : ∀ (ns : List Nat),
    StructuredArgs f (ns.map .lit) (ns.map fun n => .lit (.nat n))
  | [] => .nil f
  | n :: ns => .cons_nat n (ofNats f ns)

private theorem lamForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem semForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem StructuredArgs.length_eq {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (h : StructuredArgs f srcArgs firArgs) :
    srcArgs.length = firArgs.length := by
  obtain ⟨_, _, hsrcLam, hanfFir⟩ := h
  have h1 := lamForall2_length (hsrcLam (fun _ _ => False))
  rw [List.length_map] at h1
  exact h1.trans (semForall2_length hanfFir)

/-! ### Middle-End and Front-to-Fir Refinement for Structured Inputs -/

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) :
    ∀ {idx : Nat} {a : α}, xs[idx]? = some a → ∃ b, ys[idx]? = some b ∧ R a b := by
  induction h with
  | nil => intro idx a ha; simp at ha
  | cons hab _ ih =>
    intro idx a ha
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hab⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at ha
      exact ih ha

/-- Non-lossy (`BoxObs`) middle-end refinement (`anfOf`) on arbitrary first-order arguments `xs`. -/
theorem anfOf_refines_fo_box {c : Cert} {src : Src.Program} {lam : Lam.Program} {A : Anf.Program}
    {cap : Nat} (h : anfOf c src lam cap = .ok A) (idx : Nat) (xs : List Anf.Val)
    (hfo : ∀ v ∈ xs, Anf.isFirstOrderVal v = true)
    (hcov : ExactDeclaredFO src idx xs.length ∨ Anf.Pipeline.run c.mid lam cap = .ok A) :
    Behaviour.Refines Eq (Anf.lamBehavBoxAt lam idx (xs.map Anf.lamOfFO)) (Anf.behavBoxAt A idx xs) := by
  rcases hcov with hexact | hunch
  · obtain ⟨pre, hpre, hcl⟩ := anfOf_ok h
    obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
    have hLamPre := Anf.Pipeline.Proof.run_refines_fo_box hpre idx xs hfo
    have hdeclIdx : ∀ n, decl[idx]? = some n → xs.length = n := by
      intro n hn
      obtain ⟨addr, root, hr, hd⟩ := declaredCounts_get hdecl hn
      exact hexact addr root hr n hd
    have hPreA := Anf.Pipeline.Proof.closures_refines_fo_box (Anf.Pipeline.Proof.run_wf hpre) hclos
      idx xs hfo hdeclIdx
    exact (hLamPre.trans hPreA).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  · exact Anf.Pipeline.Proof.run_refines_fo_box hunch idx xs hfo

/-- Middle-end refinement (`anfOf`) on arbitrary first-order arguments `xs`. -/
theorem anfOf_refines_fo {c : Cert} {src : Src.Program} {lam : Lam.Program} {A : Anf.Program}
    {cap : Nat} (h : anfOf c src lam cap = .ok A) (idx : Nat) (xs : List Anf.Val)
    (hfo : ∀ v ∈ xs, Anf.isFirstOrderVal v = true)
    (hcov : ExactDeclaredFO src idx xs.length ∨ Anf.Pipeline.run c.mid lam cap = .ok A) :
    Behaviour.Refines Eq (Anf.lamBehavAt lam idx (xs.map Anf.lamOfFO)) (Anf.behavAt A idx xs) :=
  Anf.lamBehavBoxAt_refines_to_obs (anfOf_refines_fo_box h idx xs hfo hcov)

private theorem mapM_getElem?_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ {idx : Nat} {x : α}, xs[idx]? = some x → ∃ y, ys[idx]? = some y ∧ f x = some y
  | [], _, h, idx, x, hx => by simp at hx
  | a :: rest, ys, h, idx, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some y =>
      rw [hfa] at h
      simp only [Option.bind_some] at h
      cases hrest : rest.mapM f with
      | none => rw [hrest] at h; cases h
      | some ys' =>
        rw [hrest] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨y, rfl, hfa⟩
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact mapM_getElem?_some hrest hx

/-- Automatic arity discharge for `runFir`: `ExactDeclaredFO f.src idx arity` implies
every `Anf` global at export `g = f.fir.exports[idx]?` has `gd.ps.length = arity`,
via `Anf.Pipeline.Proof.closures_root_arity`. -/
theorem front_fir_exactDeclared_arity {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {arity : Nat} (hexact : ExactDeclaredFO f.src idx arity) :
    ∀ gd, f.anf.global? g = some gd → arity = gd.ps.length := by
  obtain ⟨-, -, hanfOf, hfir⟩ := runFir_spec h
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok hanfOf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  obtain ⟨n, hdeclIdx, hdeclRoot⟩ := mapM_getElem?_some hdecl hsrc
  have harity : arity = n := hexact addr root hsrc n hdeclRoot
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  intro gd hgd
  exact harity.trans (Anf.Pipeline.Proof.closures_root_arity (Anf.Pipeline.Proof.run_wf hpre)
    hclos hdeclIdx hanfIdx gd hgd).symm

/-- Exact-clock `Anf` → `Fir` forward simulation (`kFir = kAnf`) exposed directly from
`Fir.Proof.run_ok` for a `FrontFir` artifact. -/
theorem front_fir_anf_to_fir_clocked {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {g : Fir.FunId}
    (hexp : f.fir.exports[idx]? = some g)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kAnf : Nat} {vAnf : Anf.Val}
    (hAnf : Anf.run f.anf kAnf g anfArgs = .ok vAnf) :
    ∃ w, Fir.run f.fir kAnf g firArgs = .ok w ∧ Fir.Proof.VR f.anf vAnf w := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hgLt
  have hlen : anfArgs.length = gd.ps.length :=
    (semForall2_length hvs).trans (har gd hgd)
  exact Fir.Proof.run_ok hfir hgLt hgd hvs hlen hAnf

/-- Exact-clock `Anf` → `Fir` forward simulation with automatic `har` discharge from
`ExactDeclaredFO`. -/
theorem front_fir_anf_to_fir_clocked_exact {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {anfArgs : List Anf.Val} {firArgs : List Fir.Val}
    (hvs : Fir.Proof.VRs f.anf anfArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kAnf : Nat} {vAnf : Anf.Val}
    (hAnf : Anf.run f.anf kAnf g anfArgs = .ok vAnf) :
    ∃ w, Fir.run f.fir kAnf g firArgs = .ok w ∧ Fir.Proof.VR f.anf vAnf w :=
  front_fir_anf_to_fir_clocked h hexp hvs
    (front_fir_exactDeclared_arity h hsrc hexp hexact) hAnf

/-- Any terminating `Fir.run` automatically implies the target function exists and
received exactly `fd.params.length` arguments. -/
theorem fir_run_ok_arity {F : Fir.Program} {k : Nat} {g : Fir.FunId} {args : List Fir.Val}
    {w : Fir.Val} (hrun : Fir.run F k g args = .ok w) :
    ∃ fd, F.fun? g = some fd ∧ args.length = fd.params.length := by
  rw [Fir.run_eq, Fir.evalCall_eq] at hrun
  cases hf : F.fun? g with
  | none => rw [hf] at hrun; cases hrun
  | some fd =>
    rw [hf] at hrun
    by_cases hlen : args.length = fd.params.length
    · exact ⟨fd, rfl, hlen⟩
    · simp [Result.ofOption, Fir.callFun, hlen] at hrun

private theorem result_ofOption_ne_resource {α : Type} (o : Option α) (fl : Sem.Resource) :
    Result.ofOption o ≠ .resource fl := by
  cases o <;> simp [Result.ofOption]

private theorem result_bind_ne_resource {α β : Type} {r : Result α} {f : α → Result β}
    {fl : Sem.Resource} (hr : r ≠ .resource fl) (hf : ∀ a, r = .ok a → f a ≠ .resource fl) :
    r.bind f ≠ .resource fl := by
  cases r with
  | ok a => exact hf a rfl
  | timeout => simp [Result.bind]
  | resource fl' =>
    intro h
    simp only [Result.bind, Result.resource.injEq] at h
    exact hr (by subst h; rfl)
  | trap => simp [Result.bind]
  | stuck => simp [Result.bind]

private theorem fir_arrResult_ne_resource (lc : Option (Fir.CtorInfo × Fir.CtorInfo))
    (op : Lam.Prim) (vs : List Fir.Val) (fl : Sem.Resource) :
    Fir.arrResult lc op vs ≠ .resource fl := by
  cases op with
  | arr aop => exact Src.ArrOp.eval_ne_resource (Fir.modelOf lc) aop vs fl
  | _ => simp [Fir.arrResult]

private theorem fir_primResult_ne_resource (P : Fir.Program) (op : Lam.Prim)
    (vs : List Fir.Val) (fl : Sem.Resource) :
    Fir.primResult P op vs ≠ .resource fl := by
  unfold Fir.primResult
  split
  · split
    · simp
    · exact result_ofOption_ne_resource _ fl
    · exact fir_arrResult_ne_resource _ op vs fl
  · exact fir_arrResult_ne_resource _ op vs fl

/-- `Fir.evalRhs` never returns `.resource`. -/
theorem fir_evalRhs_ne_resource (P : Fir.Program) (ρ : Fir.Env) (r : Fir.Rhs)
    (fl : Sem.Resource) : Fir.evalRhs P ρ r ≠ .resource fl := by
  cases r with
  | arg _ => exact result_ofOption_ne_resource _ fl
  | ctor _ _ =>
    rw [Fir.evalRhs_ctor]
    exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun _ _ => by
      split <;> simp
  | proj _ _ _ =>
    rw [Fir.evalRhs_proj]
    refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun v _ => ?_
    unfold Fir.projVal
    cases v.asCtor P.known with
    | none => simp
    | some p =>
      rcases p with ⟨c', fs⟩
      dsimp only
      split
      · exact result_ofOption_ne_resource _ fl
      · simp
  | prim op _ =>
    rw [Fir.evalRhs_prim]
    exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ =>
      fir_primResult_ne_resource P op vs fl
  | call _ _ => simp [Fir.evalRhs]

/-- `Fir.eval` never returns `.resource`. -/
theorem fir_eval_ne_resource (P : Fir.Program) (fl : Sem.Resource) :
    ∀ k ρ J c, Fir.eval P k ρ J c ≠ .resource fl := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hCall : ∀ g vs, Fir.evalCall P k g vs ≠ .resource fl := by
      intro g vs
      rw [Fir.evalCall_eq]
      refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun fd _ => ?_
      unfold Fir.callFun
      split
      · cases k with
        | zero => simp [Sem.later]
        | succ k' => exact ihK k' (Nat.lt_succ_self k') _ [] fd.body
      · simp
    have byW : ∀ w ρ J c, c.size + Fir.jweight J = w → Fir.eval P k ρ J c ≠ .resource fl := by
      intro w
      induction w using Nat.strongRecOn with
      | _ w ihW =>
        intro ρ J c hw
        cases c with
        | bind x rhs k' =>
          cases rhs with
          | call g as =>
            rw [Fir.eval_bindCall]
            refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ =>
              result_bind_ne_resource (hCall g vs) fun v _ =>
                ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                  (ρ.insert x v) J k' rfl
          | arg a =>
            rw [Fir.eval_bind_arg]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.arg a) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | ctor ci as =>
            rw [Fir.eval_bind_ctor]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.ctor ci as) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | proj y ci i =>
            rw [Fir.eval_bind_proj]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.proj y ci i) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | prim op as =>
            rw [Fir.eval_bind_prim]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.prim op as) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
        | jp j ps isRec b k' =>
          rw [Fir.eval_jp]
          exact ihW (k'.size + Fir.jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J))
            (by simp [Fir.Code.size, Fir.jweight, Fir.JEntry.weight] at hw ⊢; omega)
            ρ _ k' rfl
        | jmp j _ =>
          rw [Fir.eval_jmp]
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun p hp => ?_
          have hlook : Fir.lookupJ j J = some p := by
            cases hl : Fir.lookupJ j J with
            | none => rw [hl] at hp; cases hp
            | some _ => rw [hl] at hp; cases hp; rfl
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun _ _ => ?_
          unfold Fir.jumpTo
          split
          · cases hch : p.1.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => simp [Sem.later]
              | succ k' => exact ihK k' (Nat.lt_succ_self k') _ _ p.1.body
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hm := Fir.jump_measure hlook hch
              exact ihW (p.1.body.size + Fir.jweight (p.1.after p.2))
                (by simp [Fir.Code.size] at hm hw; omega) _ _ p.1.body rfl
          · simp
        | «case» _ alts d =>
          rw [Fir.eval_case]
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun v _ => ?_
          cases v.asCtor P.known with
          | none => simp
          | some pk =>
            have hAlts : ∀ (alts' : List Fir.Alt),
                Fir.Code.altsSize alts' + Fir.Code.optSize d + Fir.jweight J < w →
                Fir.evalAlts P k ρ J pk.1 alts' d ≠ .resource fl := by
              intro alts'
              induction alts' with
              | nil =>
                intro hlt
                rw [Fir.evalAlts_nil]
                cases d with
                | none => simp
                | some dc =>
                  exact ihW (dc.size + Fir.jweight J)
                    (by simp [Fir.Code.altsSize, Fir.Code.optSize] at hlt; omega) ρ J dc rfl
              | cons alt rest ihA =>
                intro hlt
                rcases alt with ⟨_, body⟩
                rw [Fir.evalAlts_cons]
                split
                · exact ihW (body.size + Fir.jweight J)
                    (by simp [Fir.Code.altsSize] at hlt; omega) ρ J body rfl
                · exact ihA (by
                    have hpos := Fir.Code.size_pos body
                    simp [Fir.Code.altsSize] at hlt ⊢; omega)
            exact hAlts alts (by simp [Fir.Code.size] at hw; omega)
        | ret _ =>
          rw [Fir.eval_ret]
          exact result_ofOption_ne_resource _ fl
        | tcall g _ =>
          rw [Fir.eval_tcall]
          exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ => hCall g vs
        | trap =>
          rw [Fir.eval_trap]; simp
    intro ρ J c
    exact byW (c.size + Fir.jweight J) ρ J c rfl

/-- `Fir.run` never returns `.resource`. -/
theorem fir_run_ne_resource (P : Fir.Program) (k : Nat) (g : Fir.FunId) (args : List Fir.Val)
    (fl : Sem.Resource) : Fir.run P k g args ≠ .resource fl := by
  rw [Fir.run_eq, Fir.evalCall_eq]
  refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun fd _ => ?_
  unfold Fir.callFun
  split
  · cases k with
    | zero => simp [Sem.later]
    | succ k' => exact fir_eval_ne_resource P fl k' _ [] fd.body
  · simp

/-- **Structured front-half refinement (`Src` → `Fir`)**: generalizes `Recheck.front_fir`
from `List Nat` inputs to arbitrary `StructuredArgs`. -/
theorem front_fir_structured {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k root srcArgs).map f.srcObs)
      (behaviour fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) := by
  obtain ⟨-, ⟨_, herase⟩, hanfOf, hfir⟩ := runFir_spec h
  obtain ⟨anfArgs, hfo, hsrcLam, hanfFir⟩ := hargs
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length hanfFir
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmapIdx : (f.src.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam, hlamIdx, hsimLam⟩ := forall2_getElem? hF2 hmapIdx
  have hSrcLamSim : Sem.Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k root srcArgs)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO)) :=
    hsimLam srcArgs (anfArgs.map Anf.lamOfFO) (hsrcLam G)
  have hSrcLam : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k root srcArgs).map f.srcObs)
      (Anf.lamBehavAt f.lam idx (anfArgs.map Anf.lamOfFO)) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := f.srcObs) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ hvr => Lam.Erase.Proof.vr_obs hvr).refines
      (ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam (anfArgs.map Anf.lamOfFO))
        fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlamIdx]
    exact hbeh
  -- 2. Lam → Anf
  have hcovAnf : ExactDeclaredFO f.src idx anfArgs.length ∨
      Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf := by
    rw [hlen2]; exact hcov
  have hLamAnf := anfOf_refines_fo hanfOf idx anfArgs hfo hcovAnf
  -- 3. Anf → Fir
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hgLt
  have hAnfFirSim := Fir.Proof.run_sim hfir hgLt hgd hanfFir (hlen2.trans (har gd hgd))
  have hAnfFir : Behaviour.Refines Eq
      (Anf.behavAt f.anf idx anfArgs)
      (behaviour fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) := by
    have hbeh := (hAnfFirSim.map_eq fun _ _ hvr => Fir.Proof.vr_obs hvr).refines
      (ClockMono.bind (Anf.run_mono f.anf g anfArgs) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _)
    unfold Anf.behavAt Anf.runAt
    simp only [hanfIdx]
    exact hbeh
  -- 4. Compose
  have hSrcAnf := (hSrcLam.trans hLamAnf).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (hSrcAnf.trans hAnfFir).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

private theorem result_map_eq_ok {α β : Type} {f : α → β} {r : Result α} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp [Result.map] at h; exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => simp [Result.map, Result.bind] at h

private theorem result_map_eq_stuck {α β : Type} {f : α → β} {r : Result α}
    (h : r.map f = .stuck) : r = .stuck := by
  cases r with
  | stuck => rfl
  | ok _ | timeout | resource _ | trap => simp [Result.map, Result.bind] at h

private theorem result_map_eq_resource {α β : Type} {f : α → β} {r : Result α} {fl : Sem.Resource}
    (h : r.map f = .resource fl) : r = .resource fl := by
  cases r with
  | resource fl' => simp [Result.map, Result.bind] at h; subst h; rfl
  | ok _ | timeout | trap | stuck => simp [Result.map, Result.bind] at h

/-- **Structured forward simulation (`Src` → `Fir`)**: because `Fir.run` never produces
a resource failure (`fir_run_ne_resource`), any terminating `Src.run` on aligned
structured first-order arguments yields a terminating `Fir.run` with equal observation.
This directly discharges `BoundSound.body_spec` from a translator totality theorem. -/
theorem front_fir_structured_forward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir w, Fir.run f.fir kFir g firArgs = .ok w ∧ f.srcObs vSrc = Fir.obsV w := by
  have href := front_fir_structured h hsrc hexp hargs hcov har
  have hmonoSrc : ClockMono (fun k => (Src.run f.src k root srcArgs).map f.srcObs) :=
    ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _
  have hmonoFir : ClockMono (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) :=
    ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _
  have hbehSrc : behaviour (fun k => (Src.run f.src k root srcArgs).map f.srcObs) =
      .terminates (f.srcObs vSrc) :=
    (Sem.behaviour_eq_terminates_iff hmonoSrc).2 ⟨kSrc, by simp [Result.map, hSrcRun]⟩
  rw [hbehSrc] at href
  generalize hbf : behaviour (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) = bf at href
  cases href with
  | terminates hEq =>
    obtain ⟨kFir, hkFir⟩ := (Sem.behaviour_eq_terminates_iff hmonoFir).1 hbf
    obtain ⟨w, hFirOk, hObsW⟩ := result_map_eq_ok hkFir
    exact ⟨kFir, w, hFirOk, hEq.trans hObsW.symm⟩
  | resource fl =>
    obtain ⟨kFir, hkFir⟩ := (Sem.behaviour_eq_resource_iff hmonoFir).1 hbf
    exact False.elim (fir_run_ne_resource f.fir kFir g firArgs fl (result_map_eq_resource hkFir))

/-! ### Non-lossy `StructuredOutRel`, `VR`-Retaining Forward, and Clocked/Safe Bridges -/

/-- Non-lossy end-to-end value relation across `Src` → `Lam` → `Anf` → `Fir`,
composed directly over `Lam.Erase.Proof.VR`, non-lossy `BoxObs` agreement across
the `Lam`/`Anf` middle end, and `Fir.Proof.VR`. Kept erased slots (`.irr`/`.box`/`.erased`)
map to `BoxObs.erased` and never collapse sibling constructor fields to `none = none`. -/
def StructuredOutRel (f : FrontFir) (vSrc : Src.Value) (w : Fir.Val) : Prop :=
  ∃ (vLam : Lam.Val) (vAnf : Anf.Val),
    (∃ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G vSrc vLam) ∧
    Anf.lamBoxObs vLam = Anf.anfBoxObs vAnf ∧
    Fir.Proof.VR f.anf vAnf w

theorem StructuredOutRel.vr {f : FrontFir} {vSrc : Src.Value} {w : Fir.Val}
    (h : StructuredOutRel f vSrc w) : ∃ vAnf, Fir.Proof.VR f.anf vAnf w := by
  obtain ⟨_, vAnf, -, -, hvr⟩ := h
  exact ⟨vAnf, hvr⟩

theorem StructuredOutRel.boxObs_eq {f : FrontFir} {vSrc : Src.Value} {w : Fir.Val}
    (h : StructuredOutRel f vSrc w) : f.srcBoxObs vSrc = Anf.firBoxObs w := by
  obtain ⟨vLam, vAnf, ⟨G, hvrLam⟩, hMid, hvrFir⟩ := h
  exact (Anf.lamEraseVR_boxObs hvrLam).trans (hMid.trans (Anf.firVR_boxObs hvrFir))

theorem StructuredOutRel.obs_eq {f : FrontFir} {vSrc : Src.Value} {w : Fir.Val}
    (h : StructuredOutRel f vSrc w) : f.srcObs vSrc = Fir.obsV w := by
  rw [← f.srcBoxObs_toObs vSrc, ← Anf.firBoxObs_toObs w, h.boxObs_eq]

mutual

/-- Non-lossy injectivity of `firBoxObs` under `Fir.Proof.VR`: even when constructors
contain kept `.erased` fields, `VR` uniquely pins every `CtorInfo` and every field. -/
theorem vr_boxObs_injective {A : Anf.Program} :
    ∀ {v₁ v₂ : Anf.Val} {w₁ w₂ : Fir.Val} {b : Anf.BoxObs},
      Fir.Proof.VR A v₁ w₁ → Fir.Proof.VR A v₂ w₂ →
      Anf.firBoxObs w₁ = some b → Anf.firBoxObs w₂ = some b → w₁ = w₂
  | _, _, _, _, _, .lit (.nat n₁), h₂, ho₁, ho₂ => by
    simp only [Anf.firBoxObs, Option.some.injEq] at ho₁
    subst ho₁
    cases h₂ with
    | lit l₂ =>
      cases l₂ with
      | nat n₂ =>
        simp only [Anf.firBoxObs, Option.some.injEq, Anf.BoxObs.nat.injEq] at ho₂
        subst ho₂; rfl
      | str _ => simp [Anf.firBoxObs] at ho₂
    | box => simp [Anf.firBoxObs] at ho₂
    | @con c₂ _ _ ws₂ hi₂ _ _ =>
      have hk₂ := Fir.Proof.ofKey_key hi₂
      cases c₂ with
      | src _ =>
        simp only [Anf.firBoxObs, hk₂, Option.map_eq_some_iff] at ho₂
        obtain ⟨_, _, hEq⟩ := ho₂
        cases hEq
      | clo _ _ | arr => simp [Anf.firBoxObs, hk₂] at ho₂
  | _, _, _, _, _, .lit (.str s₁), h₂, ho₁, ho₂ => by
    simp only [Anf.firBoxObs, Option.some.injEq] at ho₁
    subst ho₁
    cases h₂ with
    | lit l₂ =>
      cases l₂ with
      | nat _ => simp [Anf.firBoxObs] at ho₂
      | str s₂ =>
        simp only [Anf.firBoxObs, Option.some.injEq, Anf.BoxObs.bytes.injEq] at ho₂
        exact congrArg (fun s => Fir.Val.lit (.str s))
          (Fir.Proof.string_toUTF8_toList_inj ho₂).symm
    | box => simp [Anf.firBoxObs] at ho₂
    | @con c₂ _ _ ws₂ hi₂ _ _ =>
      have hk₂ := Fir.Proof.ofKey_key hi₂
      cases c₂ with
      | src _ =>
        simp only [Anf.firBoxObs, hk₂, Option.map_eq_some_iff] at ho₂
        obtain ⟨_, _, hEq⟩ := ho₂
        cases hEq
      | clo _ _ | arr => simp [Anf.firBoxObs, hk₂] at ho₂
  | _, _, _, _, _, .box, h₂, ho₁, ho₂ => by
    simp only [Anf.firBoxObs, Option.some.injEq] at ho₁
    subst ho₁
    cases h₂ with
    | lit l₂ => cases l₂ <;> simp [Anf.firBoxObs] at ho₂
    | box => rfl
    | @con c₂ _ _ ws₂ hi₂ _ _ =>
      have hk₂ := Fir.Proof.ofKey_key hi₂
      cases c₂ with
      | src _ =>
        simp only [Anf.firBoxObs, hk₂, Option.map_eq_some_iff] at ho₂
        obtain ⟨_, _, hEq⟩ := ho₂
        cases hEq
      | clo _ _ | arr => simp [Anf.firBoxObs, hk₂] at ho₂
  | _, _, _, _, _, .con (c := c₁) hi₁ hvs₁ _, h₂, ho₁, ho₂ => by
    have hk₁ := Fir.Proof.ofKey_key hi₁
    cases c₁ with
    | clo _ _ | arr => simp [Anf.firBoxObs, hk₁] at ho₁
    | src cid₁ =>
      simp only [Anf.firBoxObs, hk₁, Option.map_eq_some_iff] at ho₁
      obtain ⟨bs₁, hbs₁, rfl⟩ := ho₁
      cases h₂ with
      | lit l₂ => cases l₂ <;> simp [Anf.firBoxObs] at ho₂
      | box => simp [Anf.firBoxObs] at ho₂
      | @con c₂ _ _ ws₂ hi₂ hvs₂ _ =>
        have hk₂ := Fir.Proof.ofKey_key hi₂
        cases c₂ with
        | clo _ _ | arr => simp [Anf.firBoxObs, hk₂] at ho₂
        | src cid₂ =>
          simp only [Anf.firBoxObs, hk₂, Option.map_eq_some_iff] at ho₂
          obtain ⟨bs₂, hbs₂, hEq⟩ := ho₂
          injection hEq with hcid hbs
          subst hcid hbs
          rw [hi₁] at hi₂
          injection hi₂ with hinfo
          subst hinfo
          rw [vrs_boxObsList_injective hvs₁ hvs₂ hbs₁ hbs₂]

theorem vrs_boxObsList_injective {A : Anf.Program} :
    ∀ {vs₁ vs₂ : List Anf.Val} {ws₁ ws₂ : List Fir.Val} {bs : List Anf.BoxObs},
      Fir.Proof.VRs A vs₁ ws₁ → Fir.Proof.VRs A vs₂ ws₂ →
      Anf.firBoxObsList ws₁ = some bs → Anf.firBoxObsList ws₂ = some bs → ws₁ = ws₂
  | _, _, [], [], _, .nil, .nil, _, _ => rfl
  | _, _, [], w₂ :: ws₂, _, .nil, .cons _ _, ho₁, ho₂ => by
    simp only [Anf.firBoxObsList, Option.some.injEq] at ho₁
    subst ho₁
    simp only [Anf.firBoxObsList] at ho₂
    cases h1 : Anf.firBoxObs w₂ <;> cases h2 : Anf.firBoxObsList ws₂ <;> simp [h1, h2] at ho₂
  | _, _, w₁ :: ws₁, [], _, .cons _ _, .nil, ho₁, ho₂ => by
    simp only [Anf.firBoxObsList, Option.some.injEq] at ho₂
    subst ho₂
    simp only [Anf.firBoxObsList] at ho₁
    cases h1 : Anf.firBoxObs w₁ <;> cases h2 : Anf.firBoxObsList ws₁ <;> simp [h1, h2] at ho₁
  | _, _, w₁ :: ws₁, w₂ :: ws₂, _, .cons h₁ h₁s, .cons h₂ h₂s, ho₁, ho₂ => by
    simp only [Anf.firBoxObsList] at ho₁ ho₂
    cases hv₁ : Anf.firBoxObs w₁ with
    | none => simp [hv₁] at ho₁
    | some b₁ =>
      cases hvs₁ : Anf.firBoxObsList ws₁ with
      | none => simp [hv₁, hvs₁] at ho₁
      | some bs₁ =>
        simp only [hv₁, hvs₁, Option.some.injEq] at ho₁
        subst ho₁
        cases hv₂ : Anf.firBoxObs w₂ with
        | none => simp [hv₂] at ho₂
        | some b₂ =>
          cases hvs₂ : Anf.firBoxObsList ws₂ with
          | none => simp [hv₂, hvs₂] at ho₂
          | some bs₂ =>
            simp only [hv₂, hvs₂, Option.some.injEq, List.cons.injEq] at ho₂
            obtain ⟨rfl, rfl⟩ := ho₂
            rw [vr_boxObs_injective h₁ h₂ hv₁ hv₂, vrs_boxObsList_injective h₁s h₂s hvs₁ hvs₂]

end

private theorem semForall2_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) :
    ∀ {idx : Nat} {a : α}, xs[idx]? = some a → ∃ b, ys[idx]? = some b ∧ R a b := by
  induction h with
  | nil => intro idx a ha; simp at ha
  | cons hab _ ih =>
    intro idx a ha
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hab⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at ha
      exact ih ha

/-- Kept erased fields never erase sibling fields in `Fir.Proof.VR`: if `vs[j]? = some .box`,
slot `j` lowers to `.erased` while EVERY sibling slot `i` preserves its own `Fir.Proof.VR`,
`Fir.obsV`, and non-lossy `Anf.firBoxObs`. -/
theorem vr_preserves_siblings {A : Anf.Program} {c : Key.CtorKey} {info : Fir.CtorInfo}
    {vs : List Anf.Val} {ws : List Fir.Val}
    (hvr : Fir.Proof.VR A (.con c vs) (.ctor info ws))
    {j : Nat} (her : vs[j]? = some .box) :
    ws[j]? = some .erased ∧
      ∀ (i : Nat) v_i, vs[i]? = some v_i →
        ∃ w_i, ws[i]? = some w_i ∧ Fir.Proof.VR A v_i w_i ∧
          Anf.obsV v_i = Fir.obsV w_i ∧ Anf.anfBoxObs v_i = Anf.firBoxObs w_i := by
  cases hvr with
  | con _ hvs _ =>
    obtain ⟨wj, hwj, hvrj⟩ := semForall2_getElem? hvs her
    cases hvrj
    refine ⟨hwj, fun i v_i hvi => ?_⟩
    obtain ⟨w_i, hwi, hvri⟩ := semForall2_getElem? hvs hvi
    exact ⟨w_i, hwi, hvri, Fir.Proof.vr_obs hvri, Anf.firVR_boxObs hvri⟩

private theorem firBoxObsList_spec : ∀ {ws : List Fir.Val} {bs : List Anf.BoxObs},
    Anf.firBoxObsList ws = some bs →
    ws.length = bs.length ∧
      ∀ (i : Nat) b_i, bs[i]? = some b_i → ∃ w_i, ws[i]? = some w_i ∧ Anf.firBoxObs w_i = some b_i
  | [], bs, h => by
    simp only [Anf.firBoxObsList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ hb => by simp at hb⟩
  | w :: ws, bs, h => by
    simp only [Anf.firBoxObsList] at h
    cases hw : Anf.firBoxObs w with
    | none => simp [hw] at h
    | some b =>
      cases hws : Anf.firBoxObsList ws with
      | none => simp [hw, hws] at h
      | some bs' =>
        simp only [hw, hws, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := firBoxObsList_spec hws
        refine ⟨by simp [hlen], fun i b_i hb => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          exact ⟨w, rfl, hw⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hb ⊢
          exact hall i' b_i hb

/-- End-to-end sibling preservation under `StructuredOutRel`: when a source value
observes to `some (.ctor cid bs)` (even if some slots in `bs` are `BoxObs.erased`),
the related Fir value is `.ctor info ws` with canonical `CtorInfo` from `f.anf.ctors`,
and every sibling field `i` retains `ws[i]? = some w_i` with `firBoxObs w_i = some b_i`. -/
theorem StructuredOutRel.preserves_siblings {f : FrontFir} {vSrc : Src.Value} {w : Fir.Val}
    (hrel : StructuredOutRel f vSrc w) {cid : Src.CId} {bs : List Anf.BoxObs}
    (hb : f.srcBoxObs vSrc = some (.ctor cid bs)) :
    ∃ info ws, w = .ctor info ws ∧
      Fir.CtorInfo.ofKey f.anf.ctors (.src cid) = some info ∧
      ws.length = bs.length ∧
      ∀ (i : Nat) b_i, bs[i]? = some b_i →
        ∃ w_i, ws[i]? = some w_i ∧ Anf.firBoxObs w_i = some b_i := by
  have hfirB : Anf.firBoxObs w = some (.ctor cid bs) := hrel.boxObs_eq.symm.trans hb
  obtain ⟨vAnf, hvr⟩ := hrel.vr
  cases hvr with
  | lit l => cases l <;> simp [Anf.firBoxObs] at hfirB
  | box => simp [Anf.firBoxObs] at hfirB
  | @con c info vs ws hi _ _ =>
    have hk := Fir.Proof.ofKey_key hi
    cases c with
    | clo _ _ | arr => simp [Anf.firBoxObs, hk] at hfirB
    | src cid' =>
      simp only [Anf.firBoxObs, hk, Option.map_eq_some_iff] at hfirB
      obtain ⟨bs', hbs', hEq⟩ := hfirB
      injection hEq with hcid hbsEq
      subst hcid hbsEq
      obtain ⟨hlen, hall⟩ := firBoxObsList_spec hbs'
      exact ⟨info, ws, rfl, hi, hlen, hall⟩

/-- **Non-lossy structured forward simulation (`Src` → `Fir`)** (explicit `hcov` and `har`):
any terminating `Src.run` yields a terminating `Fir.run` retaining the full non-lossy
`StructuredOutRel f vSrc w` (including `Lam.Erase.Proof.VR`, `BoxObs` agreement, and
`Fir.Proof.VR`) and `f.fir.ctors = f.anf.ctors`. -/
theorem front_fir_structured_forward_rel_of_arity {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir w, Fir.run f.fir kFir g firArgs = .ok w ∧
      StructuredOutRel f vSrc w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨-, ⟨_, herase⟩, hanfOf, hfir⟩ := runFir_spec h
  obtain ⟨anfArgs, hfo, hsrcLam, hanfFir⟩ := hargs
  have hlen2 : anfArgs.length = firArgs.length := semForall2_length hanfFir
  -- 1. Src → Lam (retaining Lam.Erase.Proof.VR)
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmapIdx : (f.src.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam, hlamIdx, hsimLam⟩ := forall2_getElem? hF2 hmapIdx
  have hSrcLamSim : Sem.Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k root srcArgs)
      (fun k => Lam.run f.lam k gLam (anfArgs.map Anf.lamOfFO)) :=
    hsimLam srcArgs (anfArgs.map Anf.lamOfFO) (hsrcLam G)
  -- 2. Lam → Anf (non-lossy BoxObs refinement)
  have hcovAnf : ExactDeclaredFO f.src idx anfArgs.length ∨
      Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf := by
    rw [hlen2]; exact hcov
  have hLamAnf := anfOf_refines_fo_box hanfOf idx anfArgs hfo hcovAnf
  -- 3. Anf → Fir setup
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hgLt
  have hAnfLen : anfArgs.length = gd.ps.length := hlen2.trans (har gd hgd)
  have hAnfFirSim := Fir.Proof.run_sim hfir hgLt hgd hanfFir hAnfLen
  have hNoAnfRes : ∀ (kA : Nat) (fl : Sem.Resource),
      Anf.run f.anf kA g anfArgs = .resource fl → False := by
    intro kA fl hres
    obtain ⟨kF, hkF⟩ := hAnfFirSim.forward kA (by rw [hres]; simp)
    rw [hres] at hkF
    obtain ⟨fl', hFirRes⟩ := hkF.of_resource
    exact fir_run_ne_resource f.fir kF g firArgs fl' hFirRes
  have hmonoLam : ClockMono (fun k => (Anf.lamRunAt f.lam idx (anfArgs.map Anf.lamOfFO) k).map Anf.lamBoxObs) :=
    ClockMono.bind (Anf.lamRunAt_mono f.lam idx (anfArgs.map Anf.lamOfFO)) fun _ => ClockMono.const _
  have hmonoAnf : ClockMono (fun k => (Anf.runAt f.anf idx anfArgs k).map Anf.anfBoxObs) :=
    ClockMono.bind (Anf.runAt_mono f.anf idx anfArgs) fun _ => ClockMono.const _
  -- Step Src → Lam at clock kSrc
  obtain ⟨kLam, hkLam⟩ := hSrcLamSim.forward kSrc (by rw [hSrcRun]; simp)
  rw [hSrcRun] at hkLam
  generalize hLamRun : Lam.run f.lam kLam gLam (anfArgs.map Anf.lamOfFO) = rLam at hkLam
  cases hkLam with
  | @ok _ vLam hvrLam =>
    -- Case Lam succeeded with vLam
    have hbehLam : Anf.lamBehavBoxAt f.lam idx (anfArgs.map Anf.lamOfFO) =
        .terminates (Anf.lamBoxObs vLam) := by
      refine (Sem.behaviour_eq_terminates_iff hmonoLam).2 ⟨kLam, ?_⟩
      simp [Anf.lamRunAt, hlamIdx, Result.map, hLamRun]
    rw [hbehLam] at hLamAnf
    generalize hba : Anf.behavBoxAt f.anf idx anfArgs = ba at hLamAnf
    cases hLamAnf with
    | terminates hBoxEq =>
      obtain ⟨kAnf, hkAnf⟩ := (Sem.behaviour_eq_terminates_iff hmonoAnf).1 hba
      obtain ⟨vAnf, hAnfAt, hAnfBox⟩ := result_map_eq_ok hkAnf
      have hAnfOk : Anf.run f.anf kAnf g anfArgs = .ok vAnf := by
        simpa [Anf.runAt, hanfIdx] using hAnfAt
      obtain ⟨w, hFirOk, hvrFir⟩ := Fir.Proof.run_ok hfir hgLt hgd hanfFir hAnfLen hAnfOk
      exact ⟨kAnf, w, hFirOk,
        ⟨vLam, vAnf, ⟨G, hvrLam⟩, hBoxEq.trans hAnfBox.symm, hvrFir⟩,
        (Fir.Proof.lower_fields hfir).2.2.1⟩
    | resource fl =>
      obtain ⟨kAnf, hkAnf⟩ := (Sem.behaviour_eq_resource_iff hmonoAnf).1 hba
      have hAnfRes : Anf.run f.anf kAnf g anfArgs = .resource fl := by
        simpa [Anf.runAt, hanfIdx] using result_map_eq_resource hkAnf
      exact False.elim (hNoAnfRes kAnf fl hAnfRes)
  | resource fl =>
    -- Lam cannot return .resource because Anf → Fir never returns .resource
    have hbehLam : Anf.lamBehavBoxAt f.lam idx (anfArgs.map Anf.lamOfFO) = .resource fl := by
      refine (Sem.behaviour_eq_resource_iff hmonoLam).2 ⟨kLam, ?_⟩
      simp [Anf.lamRunAt, hlamIdx, Result.map, Result.bind, hLamRun]
    rw [hbehLam] at hLamAnf
    generalize hba : Anf.behavBoxAt f.anf idx anfArgs = ba at hLamAnf
    cases hLamAnf with
    | resource fl' =>
      obtain ⟨kAnf, hkAnf⟩ := (Sem.behaviour_eq_resource_iff hmonoAnf).1 hba
      have hAnfRes : Anf.run f.anf kAnf g anfArgs = .resource fl' := by
        simpa [Anf.runAt, hanfIdx] using result_map_eq_resource hkAnf
      exact False.elim (hNoAnfRes kAnf fl' hAnfRes)

/-- **Non-lossy structured forward simulation (`Src` → `Fir`)** with automatic `har` discharge
from `ExactDeclaredFO` (via `Anf.Pipeline.Proof.closures_root_arity`). -/
theorem front_fir_structured_forward_rel {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir w, Fir.run f.fir kFir g firArgs = .ok w ∧
      StructuredOutRel f vSrc w ∧ f.fir.ctors = f.anf.ctors :=
  front_fir_structured_forward_rel_of_arity h hsrc hexp hargs (.inl hexact)
    (front_fir_exactDeclared_arity h hsrc hexp hexact) hSrcRun

/-- **`VR`-retaining structured forward simulation (`Src` → `Fir`)** (explicit `hcov` and `har`):
retains `Fir.Proof.VR f.anf vAnf w` and `f.fir.ctors = f.anf.ctors` alongside `f.srcObs vSrc = Fir.obsV w`. -/
theorem front_fir_structured_forward_vr_of_arity {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kFir, w, hFirOk, hRel, hCtors⟩ :=
    front_fir_structured_forward_rel_of_arity h hsrc hexp hargs hcov har hSrcRun
  obtain ⟨vAnf, hvr⟩ := hRel.vr
  exact ⟨kFir, vAnf, w, hFirOk, hvr, hRel.obs_eq, hCtors⟩

/-- **`VR`-retaining structured forward simulation (`Src` → `Fir`)** with NO external `har`
hypothesis: derives `har` automatically from `ExactDeclaredFO` via `closures_root_arity` and
retains `Fir.Proof.VR f.anf vAnf w` and `f.fir.ctors = f.anf.ctors`. -/
theorem front_fir_structured_forward_vr {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors :=
  front_fir_structured_forward_vr_of_arity h hsrc hexp hargs (.inl hexact)
    (front_fir_exactDeclared_arity h hsrc hexp hexact) hSrcRun

/-- Direct `Fir.run ... = .ok v` forward bridge (explicit `hcov` and `har`): pins the exact
`Fir.Val` `v` via `Fir.Proof.vr_obsV_injective`. -/
theorem front_fir_structured_forward_vr_eq_of_arity {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {v : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hoSrc : f.srcObs vSrc = some o) (hoV : Fir.obsV v = some o) :
    ∃ kFir, Fir.run f.fir kFir g firArgs = .ok v := by
  obtain ⟨kFir, vAnf, w, hFirOk, hvrW, hObsEq, -⟩ :=
    front_fir_structured_forward_vr_of_arity h hsrc hexp hargs hcov har hSrcRun
  obtain ⟨vAnf0, hvrV⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = v := Fir.Proof.vr_obsV_injective hvrW hvrV hoW hoV
  exact ⟨kFir, hwEq ▸ hFirOk⟩

/-- Direct `Fir.run ... = .ok v` forward bridge with NO external `har` hypothesis:
when `v` has a `Fir.Proof.VR` witness and `f.srcObs vSrc = some o = Fir.obsV v`,
concludes `∃ kFir, Fir.run f.fir kFir g firArgs = .ok v` directly. -/
theorem front_fir_structured_forward_vr_eq {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {v : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hoSrc : f.srcObs vSrc = some o) (hoV : Fir.obsV v = some o) :
    ∃ kFir, Fir.run f.fir kFir g firArgs = .ok v :=
  front_fir_structured_forward_vr_eq_of_arity h hsrc hexp hargs (.inl hexact)
    (front_fir_exactDeclared_arity h hsrc hexp hexact) hSrcRun hv hoSrc hoV

/-- Non-lossy direct `Fir.run ... = .ok v` forward bridge via `BoxObs`:
works even when `v` is a constructor containing kept `.erased` proof slots! -/
theorem front_fir_structured_forward_box_eq {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {v : Fir.Val} {b : Anf.BoxObs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hbSrc : f.srcBoxObs vSrc = some b) (hbV : Anf.firBoxObs v = some b) :
    ∃ kFir, Fir.run f.fir kFir g firArgs = .ok v := by
  obtain ⟨kFir, w, hFirOk, hRel, -⟩ :=
    front_fir_structured_forward_rel h hsrc hexp hargs hexact hSrcRun
  obtain ⟨vAnf, hvrW⟩ := hRel.vr
  obtain ⟨vAnf0, hvrV⟩ := hv
  have hbW : Anf.firBoxObs w = some b := hRel.boxObs_eq.symm.trans hbSrc
  have hwEq : w = v := vr_boxObs_injective hvrW hvrV hbW hbV
  exact ⟨kFir, hwEq ▸ hFirOk⟩

/-- Clock-bounded `VR`-retaining structured forward simulation: upgrades
`front_fir_structured_forward_vr` with any clock-bound witness `hClock` via `Fir.run_mono`. -/
theorem front_fir_structured_forward_vr_clocked {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {bound : Nat} (hClock : ∃ kB wB, kB ≤ bound ∧ Fir.run f.fir kB g firArgs = .ok wB) :
    ∃ kFir vAnf w, kFir ≤ bound ∧ Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs vSrc = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors := by
  obtain ⟨kUnb, vAnf, w, hRunUnb, hvr, hObs, hCtors⟩ :=
    front_fir_structured_forward_vr h hsrc hexp hargs hexact hSrcRun
  obtain ⟨kB, wB, hkB, hRunB⟩ := hClock
  have hwEq : wB = w := by
    have heq := (Fir.run_mono f.fir g firArgs).eq_of_ne_timeout (k := kB) (k' := kUnb)
      (by rw [hRunB]; simp) (by rw [hRunUnb]; simp)
    rw [hRunB, hRunUnb] at heq
    exact Result.ok.inj heq
  subst hwEq
  exact ⟨kB, vAnf, wB, hkB, hRunB, hvr, hObs, hCtors⟩

/-- Clock-bounded direct `Fir.run ... = .ok v` forward bridge with NO external `har`
hypothesis: directly discharges clocked `BoundSound` obligations for structured values. -/
theorem front_fir_structured_forward_vr_eq_clocked {cfg : Config} {P : Src.Program}
    {c : Cert} {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {v : Fir.Val} {o : Obs}
    (hv : ∃ vAnf0, Fir.Proof.VR f.anf vAnf0 v)
    (hoSrc : f.srcObs vSrc = some o) (hoV : Fir.obsV v = some o)
    {bound : Nat} (hClock : ∃ kB wB, kB ≤ bound ∧ Fir.run f.fir kB g firArgs = .ok wB) :
    ∃ kFir, kFir ≤ bound ∧ Fir.run f.fir kFir g firArgs = .ok v := by
  obtain ⟨kFir, vAnf, w, hkFir, hRun, hvrW, hObsEq, -⟩ :=
    front_fir_structured_forward_vr_clocked h hsrc hexp hargs hexact hSrcRun hClock
  obtain ⟨vAnf0, hvrV⟩ := hv
  have hoW : Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = v := Fir.Proof.vr_obsV_injective hvrW hvrV hoW hoV
  exact ⟨kFir, hkFir, hwEq ▸ hRun⟩

/-- **Structured backward simulation (`Fir` → `Src`)**: any terminating `Fir.run` on
structured first-order arguments comes from a terminating `Src.run` with equal observation,
or a stuck `Src.run`. Exact arity is discharged automatically from `hrun`. -/
theorem front_fir_structured_backward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w) :
    (∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧ f.srcObs v = Fir.obsV w) ∨
      ∃ k', Src.run f.src k' root srcArgs = .stuck := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨fd, hfd, hargLen⟩ := fir_run_ok_arity hrun
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  have har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length := by
    intro gd hgd
    obtain ⟨fd', hfd', hfun⟩ := Fir.Proof.lower_fun hfir hgd hgLt
    rw [hfd, Option.some.injEq] at hfd'
    subst hfd'
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    rw [hargLen, hfp]
    simp
  have href := front_fir_structured h hsrc hexp hargs hcov har
  have hmonoSrc : ClockMono (fun k => (Src.run f.src k root srcArgs).map f.srcObs) :=
    ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _
  have hmonoFir : ClockMono (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) :=
    ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _
  have hbehFir : behaviour (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) =
      .terminates (Fir.obsV w) :=
    (Sem.behaviour_eq_terminates_iff hmonoFir).2 ⟨k, by simp [Result.map, hrun]⟩
  rw [hbehFir] at href
  rcases href.of_terminates with ⟨o, ho, hEq⟩ | hst
  · obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoSrc).1 ho
    obtain ⟨v, hSrcOk, hObsV⟩ := result_map_eq_ok hk'
    exact .inl ⟨k', v, hSrcOk, hObsV.trans hEq⟩
  · obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoSrc).1 hst
    exact .inr ⟨k', result_map_eq_stuck hk'⟩

/-- **Safe structured backward simulation (`Fir` → `Src`)**: eliminates the `.stuck`
disjunct cleanly given a non-stuck source guarantee `hns`. -/
theorem front_fir_structured_backward_safe {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w)
    (hns : ∀ k', Src.run f.src k' root srcArgs ≠ .stuck) :
    ∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧ f.srcObs v = Fir.obsV w := by
  rcases front_fir_structured_backward h hsrc hexp hargs hcov hrun with
    ⟨k', v, hSrcOk, hObs⟩ | ⟨kStuck, hStuck⟩
  · exact ⟨k', v, hSrcOk, hObs⟩
  · exact False.elim (hns kStuck hStuck)

/-- **Safe non-lossy structured backward simulation (`Fir` → `Src`)**: eliminates the
`.stuck` disjunct via `hns` and retains the full non-lossy `StructuredOutRel f v w`
(including `Fir.Proof.VR` and sibling-preserving `BoxObs` agreement). -/
theorem front_fir_structured_backward_rel_safe {cfg : Config} {P : Src.Program} {c : Cert}
    {f : FrontFir} (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w)
    (hns : ∀ k', Src.run f.src k' root srcArgs ≠ .stuck) :
    ∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧
      StructuredOutRel f v w ∧ f.srcObs v = Fir.obsV w := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨fd, hfd, hargLen⟩ := fir_run_ok_arity hrun
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  have har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length := by
    intro gd hgd
    obtain ⟨fd', hfd', hfun⟩ := Fir.Proof.lower_fun hfir hgd hgLt
    rw [hfd, Option.some.injEq] at hfd'
    subst hfd'
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    rw [hargLen, hfp]
    simp
  obtain ⟨k', v, hSrcOk, hObs⟩ :=
    front_fir_structured_backward_safe h hsrc hexp hargs hcov hrun hns
  obtain ⟨kFir, w', hRun', hRel, -⟩ :=
    front_fir_structured_forward_rel_of_arity h hsrc hexp hargs hcov har hSrcOk
  have hwEq : w' = w := by
    have heq := (Fir.run_mono f.fir g firArgs).eq_of_ne_timeout (k := kFir) (k' := k)
      (by rw [hRun']; simp) (by rw [hrun]; simp)
    rw [hRun', hrun] at heq
    exact Result.ok.inj heq
  subst hwEq
  exact ⟨k', v, hSrcOk, hRel, hObs⟩

/-- **Structured verification bridge (general observation):**
combining `Recheck.runFir`, `StructuredArgs`, `CoveredFO`, a total `Src.run` proof
(removing the stuck-source disjunct via `src_run_not_stuck` and `src_run_unique`),
and a terminating `Fir.run` proves their observations are equal. -/
theorem verify_of_fir_run_obs {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value}
    (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.run f.fir kFir g firArgs = .ok w) :
    f.srcObs vSrc = Fir.obsV w := by
  rcases front_fir_structured_backward h hsrc hexp hargs hcov hrun with
    ⟨k', v', hSrcRun', hObs⟩ | ⟨kStuck, hStuck⟩
  · have hv : v' = vSrc := src_run_unique hSrcRun hSrcRun'
    rwa [hv] at hObs
  · exact False.elim (src_run_not_stuck hSrcRun hStuck)

/-- **Structured verification bridge (`Nat` result):**
given `Recheck.runFir cfg P c = .ok f`, aligned structured inputs, a total translator
evaluation `∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧ Src.readbackAll f.src vSrc = some (.nat n)`,
and a terminating Fir execution `Fir.run f.fir kFir g firArgs = .ok (.lit (.nat m))`,
concludes `n = m`. -/
theorem verify_of_fir_run {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {n m : Nat}
    (htrans : ∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧
      Src.readbackAll f.src vSrc = some (.nat n))
    {kFir : Nat} (hrun : Fir.run f.fir kFir g firArgs = .ok (.lit (.nat m))) :
    n = m := by
  obtain ⟨kSrc, vSrc, hSrcRun, hRb⟩ := htrans
  have hobs := verify_of_fir_run_obs h hsrc hexp hargs hcov hSrcRun hrun
  rw [srcObs_of_readbackAll_nat hRb] at hobs
  have hfirObs : Fir.obsV (.lit (.nat m)) = some (.nat m) := rfl
  rw [hfirObs] at hobs
  cases hobs
  rfl

/-- Specialization of `verify_of_fir_run` for a `1` (`true` / accepted) Fir outcome. -/
theorem verify_of_fir_run_one {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {n : Nat}
    (htrans : ∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧
      Src.readbackAll f.src vSrc = some (.nat n))
    {kFir : Nat} (hrun : Fir.run f.fir kFir g firArgs = .ok (.lit (.nat 1))) :
    n = 1 :=
  verify_of_fir_run h hsrc hexp hargs hcov htrans hrun

/-! ## Axiom Fences -/

/--
info: 'IxCC.Recheck.front_fir_structured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured

/--
info: 'IxCC.Recheck.front_fir_structured_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward

/--
info: 'IxCC.Recheck.front_fir_structured_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_backward

/--
info: 'IxCC.Recheck.verify_of_fir_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_of_fir_run

/--
info: 'IxCC.Recheck.front_fir_structured_forward_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_rel

/--
info: 'IxCC.Recheck.front_fir_structured_forward_vr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_vr

/--
info: 'IxCC.Recheck.front_fir_structured_forward_vr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_vr_eq

/--
info: 'IxCC.Recheck.front_fir_structured_forward_box_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_box_eq

/--
info: 'IxCC.Recheck.front_fir_structured_forward_vr_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward_vr_clocked

/--
info: 'IxCC.Recheck.front_fir_structured_backward_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_backward_safe

/--
info: 'IxCC.Recheck.front_fir_structured_backward_rel_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_backward_rel_safe

/--
info: 'IxCC.Recheck.front_fir_anf_to_fir_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_anf_to_fir_clocked

end IxCC.Recheck
