import IxVM_A_Refinement.Decl.ConstsAtLevels
import IxVM_A_Refinement.Assembly.NativeBlockFinalRetHead
import IxVM_A_Refinement.Assembly.NativeAtFacts

/-! # Stored Inductive Block Invariant (`IndBlockFacts`)

Carries the env-and-store facts about previously installed inductive blocks needed to construct
`Decl.InstalledContFacts` whenever a later modeled inductive block nests an earlier block:

* `ind_pos_lps` / `ctor_pos_lps`: every stored inductive and constructor uses positional level
  parameters `List.range n`.
* `nonBasisBlocks`: every stored non-basis inductive at an `iPrj` record belongs to a `.muts ms`
  block stored in `E` whose `.indc` entries occupy a prefix `0 ..< ak`, with every member and
  constructor stored in `env` and uniform own-level occurrences (`Decl.ConstsAtLevels`) on every
  constructor body after stripping `nPc` leading parameter binders (`Expr.stripPis nPc`).

Provided constructors:
* `indBlockFacts_basis`: holds at `TableInhabit.basisEnv` (decided on the 6 basis blocks;
  `nonBasisBlocks` is vacuous by `basisEnv_find_ind_reserved`).
* `IndBlockFacts.step_noIndCtor`: preserved across any extension adding no `.indInfo` or `.ctorInfo`.
* `IndBlockFacts.install_native`: preserved across a one-member native inductive install
  (both telescope and alias formers), deriving `Decl.ConstsAtLevels` from `nativeFieldsOk` and
  `SumCtorsRunJ`.
* `IndBlockFacts.install_modeled`: preserved across a modeled inductive block install whose
  constructors satisfy `Decl.ConstsAtLevels` after stripping `nP` parameter binders (Gate G2).
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open IxVM.Consistency
open Ix.Kernel (Mode ConstantInfo ConstantVal IndCaps Key Level LevelParam Expr Env EnvExt
  openPisAtFvars)
open Ix.Kernel.Semantics (NativeFam SumCtorsRunJ SumCtorRunJ)
open IxVM.Refinement.Decl (ConstsAtLevels constsAtLevels_of_openPisAtFvars
  constsAtLevels_of_getApp stripPis_of_openPisAtFvars)

/-! ## `ConstsAtLevels` from `constsResolveShallow` and `nativeOpenedOk` -/

private theorem constsAtLevels_of_constsResolve {md : Mode} [BEq (Key md)] [LawfulBEq (Key md)]
    {env : Env md} {T : Key md} {us : List Level} (hnone : env.find? T = none) :
    ∀ {e : Expr md}, e.constsResolve env = true → ConstsAtLevels [T] us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c vs, h => by
    intro hc
    have hce : c = T := List.mem_singleton.mp hc
    subst hce
    simp [Expr.constsResolve, hnone] at h
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1, constsAtLevels_of_constsResolve hnone h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1, constsAtLevels_of_constsResolve hnone h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1.1,
      constsAtLevels_of_constsResolve hnone h.1.2,
      constsAtLevels_of_constsResolve hnone h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsAtLevels_of_constsResolve (e := e) hnone h.2

private theorem constsAtLevels_of_eraseFvarTypes {md : Mode} {names : List (Key md)}
    {us : List Level} :
    ∀ {e : Expr md}, ConstsAtLevels names us (Expr.eraseFvarTypes e) → ConstsAtLevels names us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const _ _, h => h
  | .app f a, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := f) h.1, constsAtLevels_of_eraseFvarTypes (e := a) h.2⟩
  | .lam t b _, h | .forallE t b _, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := t) h.1, constsAtLevels_of_eraseFvarTypes (e := b) h.2⟩
  | .letE t v b _, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := t) h.1, constsAtLevels_of_eraseFvarTypes (e := v) h.2.1,
      constsAtLevels_of_eraseFvarTypes (e := b) h.2.2⟩
  | .proj _ _ e, h => constsAtLevels_of_eraseFvarTypes (e := e) h

private theorem constsAtLevels_of_constsResolveShallow {md : Mode} [BEq (Key md)]
    [LawfulBEq (Key md)] {env : Env md} {T : Key md} {us : List Level}
    (hnone : env.find? T = none) {e : Expr md} (h : e.constsResolveShallow env = true) :
    ConstsAtLevels [T] us e :=
  constsAtLevels_of_eraseFvarTypes (constsAtLevels_of_constsResolve hnone h)

private theorem openPisAtFvars_isFvar {md : Mode} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) →
      ∀ x ∈ fvs, ∃ i ty, x = .fvar i ty
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    intro _ hm; cases hm
  | n + 1, .forallE dom body _, d, fvs, crest, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with hfvs _
      subst hfvs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨d, dom, rfl⟩
      · exact openPisAtFvars_isFvar hop x hx'
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem openPisAtFvars_length {md : Mode} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, .forallE dom body _, d, fvs, crest, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with hfvs _
      subst hfvs
      simp [openPisAtFvars_length hop]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem constsAtLevels_of_appHead_fvs {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP : Nat} {fvsP : List (Expr .anon)} {e : Expr .anon}
    (hnone : env.find? T = none)
    (hfvs : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty)
    (hfn : e.getAppFn = .const T (lps.map .param))
    (htake : e.getAppArgs.take nP = fvsP)
    (hdrop : (e.getAppArgs.drop nP).all (fun a => a.constsResolveShallow env) = true) :
    ConstsAtLevels [T] (lps.map .param) e := by
  refine constsAtLevels_of_getApp ?_ ?_
  · rw [hfn]
    intro _; rfl
  · intro a ha
    have hsplit : a ∈ e.getAppArgs.take nP ++ e.getAppArgs.drop nP := by
      rw [List.take_append_drop]; exact ha
    rcases List.mem_append.mp hsplit with h1 | h2
    · rw [htake] at h1
      obtain ⟨i, ty, rfl⟩ := hfvs a h1
      trivial
    · exact constsAtLevels_of_constsResolveShallow hnone (List.all_eq_true.mp hdrop a h2)

/-- For any native constructor validated by `SumCtorRunJ` and `nativeOpenedOk` against a pre-block
environment `env` where `T` is fresh, stripping `nP` leading parameter binders yields a body with
uniform own-level occurrences `ConstsAtLevels [T] (lps.map .param)`. -/
theorem constsAtLevels_of_nativeOpenedOk {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP nIdx nF : Nat} {cty : Expr .anon}
    {ks : List Ix.Kernel.RecFieldKind} {fvsP : List (Expr .anon)} {crest : Expr .anon}
    {xFvs idxArgs : List (Expr .anon)}
    (hnone : env.find? T = none)
    (hopP : openPisAtFvars nP cty 0 = some (fvsP, crest))
    (hopF : openPisAtFvars nF crest nP = some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)))
    (hok : Ix.Kernel.nativeOpenedOk env T lps nP nIdx cty nF ks = true) :
    ∀ pbs body, cty.stripPis nP = some (pbs, body) →
      ConstsAtLevels [T] (lps.map .param) body := by
  unfold Ix.Kernel.nativeOpenedOk at hok
  rw [hopP] at hok
  dsimp only at hok
  rw [hopF] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hresDrop, hfields⟩ := hok
  have hfvs_is : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty := openPisAtFvars_isFvar hopP
  have hfvs_len : fvsP.length = nP := openPisAtFvars_length hopP
  have hxFvs_len : xFvs.length = nF := openPisAtFvars_length hopF
  have hcrest : ConstsAtLevels [T] (lps.map .param) crest := by
    refine constsAtLevels_of_openPisAtFvars hopF ?_ ?_
    · intro x hx
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
      have hiF : i < nF := hxFvs_len ▸ hi
      have hfi := List.all_eq_true.mp hfields i (List.mem_range.mpr hiF)
      have hget? : xFvs[i]? = some x := by rw [List.getElem?_eq_getElem hi, hget]
      rw [hget?] at hfi
      cases hk : ks.getD i .ordinary with
      | ordinary =>
        rw [hk] at hfi
        exact constsAtLevels_of_constsResolveShallow hnone hfi
      | recursive =>
        rw [hk] at hfi
        simp only [Bool.and_eq_true, beq_iff_eq] at hfi
        exact constsAtLevels_of_appHead_fvs hnone hfvs_is hfi.1.1.1.1.1 hfi.1.1.1.1.2 hfi.1.1.2
      | reflexive =>
        rw [hk] at hfi
        dsimp only at hfi
        cases hopA : openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
        | none => rw [hopA] at hfi; cases hfi
        | some pA =>
          rw [hopA] at hfi
          dsimp only at hfi
          simp only [Bool.and_eq_true, beq_iff_eq] at hfi
          refine constsAtLevels_of_openPisAtFvars hopA ?_ ?_
          · intro a ha
            exact constsAtLevels_of_constsResolveShallow hnone
              (List.all_eq_true.mp hfi.1.1.1.1.1.1.2 a ha)
          · exact constsAtLevels_of_appHead_fvs hnone hfvs_is
              hfi.1.1.1.1.1.2 hfi.1.1.1.1.2 hfi.1.1.2
      | negative => rw [hk] at hfi; cases hfi
      | unsupported => rw [hk] at hfi; cases hfi
    · refine constsAtLevels_of_appHead_fvs hnone hfvs_is ?_ ?_ hresDrop
      · rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
      · rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
        change (List.take nP ([] ++ (fvsP ++ idxArgs))) = fvsP
        rw [List.nil_append, List.take_append_of_le_length (le_of_eq hfvs_len.symm),
          List.take_of_length_le (le_of_eq hfvs_len)]
  intro pbs body hst
  obtain ⟨pbs₀, body₀, hst₀, hiff⟩ := stripPis_of_openPisAtFvars hopP
  rw [hst₀] at hst
  injection hst with heq
  injection heq with _ hbody
  subst hbody
  exact (hiff [T] (lps.map .param)).mp hcrest

/-! ## `IndBlockFacts` -/

/-- Facts about every stored inductive type and constructor in `env`, carried in `FamRegistryWith`
and `FoldClauseWith` so later modeled inductive blocks can discharge `Decl.InstalledContFacts`. -/
structure IndBlockFacts (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (env : Env .anon) : Prop where
  /-- Every stored inductive stores positional level parameters `List.range n`. -/
  ind_pos_lps : ∀ {k : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? k = some (.indInfo cv caps) → cv.levelParams = List.range cv.levelParams.length
  /-- Every stored constructor stores positional level parameters `List.range n`. -/
  ctor_pos_lps : ∀ {k : Key .anon} {cv : ConstantVal .anon} {nP nF : Nat},
    env.find? k = some (.ctorInfo cv nP nF) → cv.levelParams = List.range cv.levelParams.length
  /-- Every stored non-basis inductive at an `iPrj` record belongs to a `.muts ms` block stored
  in `E` whose `.indc` entries occupy a prefix `0 ..< ak`, with every member and constructor
  stored in `env` and uniform own-level occurrences after stripping `nPc` parameter binders. -/
  nonBasisBlocks : ∀ {a : _root_.Address} {cm : Ixon.Constant} {ip : Ixon.InductiveProj}
    {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? (Core.keyOf t a) = some (.indInfo cv caps) →
    Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) = false →
    Ix.Cert.recordAt E a = some cm → cm.info = .iPrj ip →
    ∃ (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ak : Nat),
      Ix.Cert.recordAt E ip.block = some cb ∧
      cb.info = .muts ms ∧
      0 < ak ∧ ak ≤ ms.size ∧ ak < 4294967296 ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      (∀ i < ak, ∀ ind, ms[i]? = some (.indc ind) →
        (∃ cvM capsM, env.find? (Core.keyOf t (Core.iprjAddr ip.block i)) = some (.indInfo cvM capsM)) ∧
        (∀ j < ind.ctors.size,
          ∃ cvC nPc nFj,
            env.find? (Core.keyOf t (Core.cprjAddr ip.block i j)) = some (.ctorInfo cvC nPc nFj) ∧
            ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
              ConstsAtLevels ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr ip.block m))
                (cvC.levelParams.map .param) body))

/-! ## Initialization at `basisEnv` -/

private theorem basisEnv_ind_pos_lps_check :
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .indInfo cv _ => cv.levelParams == List.range cv.levelParams.length
      | _ => true) = true := by
  decide +kernel

private theorem basisEnv_ctor_pos_lps_check :
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .ctorInfo cv _ _ => cv.levelParams == List.range cv.levelParams.length
      | _ => true) = true := by
  decide +kernel

/-- `IndBlockFacts` holds at `TableInhabit.basisEnv` for every table and store. -/
theorem indBlockFacts_basis (t : Ix.Kernel.RoleTable) (E : Ixon.Env) :
    IndBlockFacts t E IxVM.Refinement.TableInhabit.basisEnv where
  ind_pos_lps := by
    intro k cv caps hf
    obtain ⟨hmem, -⟩ := basisEnv_find_mem hf
    exact beq_iff_eq.mp (List.all_eq_true.mp basisEnv_ind_pos_lps_check _ hmem)
  ctor_pos_lps := by
    intro k cv nP nF hf
    obtain ⟨hmem, -⟩ := basisEnv_find_mem hf
    exact beq_iff_eq.mp (List.all_eq_true.mp basisEnv_ctor_pos_lps_check _ hmem)
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr _ _
    rw [basisEnv_find_ind_reserved hf] at hnr
    cases hnr

/-! ## Preservation steps -/

/-- Any extension adding no `.indInfo` or `.ctorInfo` preserves `IndBlockFacts`. -/
theorem IndBlockFacts.step_noIndCtor {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} (h : IndBlockFacts t E env) (hext : EnvExt env env₂)
    (hnoInd : ∀ (k : Key .anon) (cv : ConstantVal .anon) (caps : IndCaps .anon),
      env₂.find? k = some (.indInfo cv caps) → env.find? k = none → False)
    (hnoCtor : ∀ (k : Key .anon) (cv : ConstantVal .anon) (nP nF : Nat),
      env₂.find? k = some (.ctorInfo cv nP nF) → env.find? k = none → False) :
    IndBlockFacts t E env₂ where
  ind_pos_lps := by
    intro k cv caps hf
    cases hold : env.find? k with
    | none => exact (hnoInd k cv caps hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_pos_lps hold
  ctor_pos_lps := by
    intro k cv nP nF hf
    cases hold : env.find? k with
    | none => exact (hnoCtor k cv nP nF hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .ctorInfo cv nP nF := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ctor_pos_lps hold
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr hcm hinfo
    cases hold : env.find? (Core.keyOf t a) with
    | none => exact (hnoInd _ cv caps hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      obtain ⟨cb, ms, ak, hcb, hms, h1, h2', h3, hpref, hmems⟩ :=
        h.nonBasisBlocks hold hnr hcm hinfo
      refine ⟨cb, ms, ak, hcb, hms, h1, h2', h3, hpref, fun i hi ind hind => ?_⟩
      obtain ⟨⟨cvM, capsM, hfindM⟩, hctors⟩ := hmems i hi ind hind
      refine ⟨⟨cvM, capsM, hext.find hfindM⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩

/-- A one-member native inductive block install (either telescope or alias former) preserves
`IndBlockFacts`. -/
theorem IndBlockFacts.install_native {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {fam : NativeFam .anon} {B : _root_.Address}
    {cb : Ixon.Constant} {ind : Ixon.Inductive} {caps : IndCaps .anon}
    {sortss : List (List Level)}
    (h : IndBlockFacts t E env) (htwf : t.wf = true) (hext : EnvExt env env₂)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat)
    (hCtors : SumCtorsRunJ Ix.Kernel.Model.rulesJ ⟨.indInfo fam.cvS caps :: env.consts⟩
      ⟨.indInfo fam.cvS caps :: env.consts⟩ fam.p.cvT.name fam.p.cvT.levelParams
      fam.p.nP fam.p.nIdx fam.p.resSort fam.p.isProp fam.p.large fam.cvTa fam.p.ctors
      fam.ctorsA sortss)
    (hFOk : Ix.Kernel.nativeFieldsOk env fam.p.cvT.name fam.p.cvT.levelParams fam.p.nP fam.p.nIdx
      fam.ctorsA fam.p.kinds = true)
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ where
  ind_pos_lps := by
    intro k cv caps' hf
    cases hold : env.find? k with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_pos_lps hold
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        rw [hcv, hlpsS, hlpsT, List.length_range]
      · rw [hold] at ho; cases ho
  ctor_pos_lps := by
    intro k cv nP nF hf
    cases hold : env.find? k with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .ctorInfo cv nP nF := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ctor_pos_lps hold
    | none =>
      obtain ⟨new, henv, hct⟩ := hnewCtor
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · obtain ⟨j, cA, hcA, hcv⟩ := hct _ hm cv nP nF rfl
        rw [hcv, (hctorMeta j cA hcA).2, List.length_range]
      · rw [hold] at ho; cases ho
  nonBasisBlocks := by
    intro a cm ip cv caps' hf hnr hcm hinfo
    cases hold : env.find? (Core.keyOf t a) with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      obtain ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, hmems⟩ :=
        h.nonBasisBlocks hold hnr hcm hinfo
      refine ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, fun i hi ind' hind' => ?_⟩
      obtain ⟨⟨cvM, capsM, hfindM⟩, hctors⟩ := hmems i hi ind' hind'
      refine ⟨⟨cvM, capsM, hext.find hfindM⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        have hname : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
        have hnameS : fam.cvS.name = fam.p.cvT.name :=
          Core.WhnfAux.name_of_find hstored.former
        have ha_eq : a = Core.iprjAddr B 0 :=
          Core.keyOf_inj htwf (hname.symm.trans (by rw [hcv, hnameS, hnameT]))
        rw [ha_eq, hrecF] at hcm
        have hcm_eq : cm = memberProjection B 0 (.indc ind) := (Option.some.inj hcm).symm
        rw [hcm_eq] at hinfo
        have hip_eq : ip = ⟨(0 : Nat).toUInt64, B⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
        have hblk_eq : ip.block = B := by rw [hip_eq]
        rw [hblk_eq]
        refine ⟨cb, #[.indc ind], 1, hcb, hms, by omega, by simp, by decide, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact ⟨fun _ => by omega, fun _ => ⟨ind, rfl⟩⟩
        · intro i hi ind' hind'
          have hi0 : i = 0 := by omega
          subst hi0
          have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hind'.symm)
          subst hind_eq
          refine ⟨⟨fam.cvS, _, hnameT ▸ hstored.former⟩, fun j hj => ?_⟩
          have hjA : j < fam.ctorsA.length := hlenA ▸ hj
          obtain ⟨cA, hcA⟩ : ∃ cA, fam.ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hjA⟩
          obtain ⟨hnameC, hlpsC⟩ := hctorMeta j cA hcA
          have hfindC := (hstored.ctor j cA hcA).1
          rw [hnameC] at hfindC
          refine ⟨cA.1, fam.p.nP, cA.2, hfindC, fun pbs body hst => ?_⟩
          have hjP : j < fam.p.ctors.length := hCtors.1 ▸ hjA
          obtain ⟨c, hc⟩ : ∃ c, fam.p.ctors[j]? = some c := ⟨_, List.getElem?_eq_getElem hjP⟩
          obtain ⟨hcA2, sorts, _, hCtor⟩ := hCtors.2.2 j c cA hc hcA
          obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, -, -, hopF, -, -, -, -⟩ := hCtor
          unfold Ix.Kernel.nativeFieldsOk at hFOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hFOk
          have hfj := List.all_eq_true.mp hFOk.2 j (List.mem_range.mpr hjA)
          rw [hcA] at hfj
          have hjK : j < fam.p.kinds.length := hFOk.1 ▸ hjA
          obtain ⟨ks, hks⟩ : ∃ ks, fam.p.kinds[j]? = some ks := ⟨_, List.getElem?_eq_getElem hjK⟩
          rw [hks] at hfj
          simp only [Bool.and_eq_true] at hfj
          have hcal := constsAtLevels_of_nativeOpenedOk hfreshT hopP (hcA2 ▸ hopF) hfj.2 pbs body hst
          have hnames_eq :
              ((List.range 1).map fun m => Core.keyOf t (Core.iprjAddr B m)) = [fam.p.cvT.name] := by
            simp [hnameT]
          rw [hnames_eq, hlpsC, ← hlpsT]
          exact hcal
      · rw [hold] at ho; cases ho

theorem IndBlockFacts.of_nativeNoRec {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)} {nP : Nat}
    {p₀ : Ix.Kernel.NativeParts .anon} {fam : NativeFam .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    (h : IndBlockFacts t E env) (htwf : t.wf = true) (hext : EnvExt env env₂)
    (hfacts : NativeNoRecFacts env env₂ blk nP p₀ fam)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorNames : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j))
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ := by
  obtain ⟨-, -, isRec, cvS, cvTa, caps, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hfam, -, -, hCtors, -, -, -, -, hFOk, -, -⟩ := hfacts
  subst hfam
  have hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat := fun j cA hcA =>
    ⟨hctorNames j cA hcA, (hstored.ctor j cA hcA).2.1.trans hlpsT⟩
  exact IndBlockFacts.install_native h htwf hext hfreshT hcb hms hrecF hnameT hlpsT hlpsS
    hstored hlenA hctorMeta hCtors hFOk hnewInd hnewCtor

theorem IndBlockFacts.of_nativeAt {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)} {nP nIdx : Nat}
    {p₀ : Ix.Kernel.NativeParts .anon} {fam : NativeFam .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    (h : IndBlockFacts t E env) (htwf : t.wf = true)
    (hfacts : NativeAtFacts env env₂ blk nP nIdx p₀ fam)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorNames : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j))
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ := by
  have hext := hfacts.envExt
  obtain ⟨-, -, isRec, cvS, cvTa, caps, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hfam, -, -, hCtors, -, -, -, -, hFOk, -, -⟩ := hfacts
  subst hfam
  have hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat := fun j cA hcA =>
    ⟨hctorNames j cA hcA, (hstored.ctor j cA hcA).2.1.trans hlpsT⟩
  exact IndBlockFacts.install_native h htwf hext hfreshT hcb hms hrecF hnameT hlpsT hlpsS
    hstored hlenA hctorMeta hCtors hFOk hnewInd hnewCtor

/-- A modeled inductive block install preserves `IndBlockFacts` when every newly added inductive
and constructor belongs to the block `A` (`ms`, all `.indc` members) with positional level params
and uniform own-level occurrences after stripping `nPc` parameter binders. -/
theorem IndBlockFacts.install_modeled {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env : Env .anon} {new : List (ConstantInfo .anon)}
    {A : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (h : IndBlockFacts t E env) (htwf : t.wf = true)
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hcb : Ix.Cert.recordAt E A = some cb) (hms : cb.info = .muts ms)
    (hpos : 0 < ms.size) (hlt : ms.size < 4294967296)
    (hindcs : ∀ m ∈ ms, ∃ ind, m = .indc ind)
    (hmemRec : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
      Ix.Cert.recordAt E (Core.iprjAddr A i) = some (memberProjection A i (.indc ind)))
    (hnewInd : ∀ ci ∈ new, ∀ cv caps, ci = .indInfo cv caps →
      cv.levelParams = List.range cv.levelParams.length ∧
      ∃ i < ms.size, cv.name = Core.keyOf t (Core.iprjAddr A i))
    (hnewCtor : ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
      cv.levelParams = List.range cv.levelParams.length)
    (hstored : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
      (∃ cvM capsM, (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr A i)) =
        some (.indInfo cvM capsM)) ∧
      (∀ j < ind.ctors.size,
        ∃ cvC nPc nFj,
          (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr A i j)) =
            some (.ctorInfo cvC nPc nFj) ∧
          ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
            ConstsAtLevels ((List.range ms.size).map fun m => Core.keyOf t (Core.iprjAddr A m))
              (cvC.levelParams.map .param) body)) :
    IndBlockFacts t E ⟨new ++ env.consts⟩ where
  ind_pos_lps := by
    intro k cv caps hf
    rcases find?_append_cases new hf with hm | ho
    · exact (hnewInd _ hm cv caps rfl).1
    · exact h.ind_pos_lps ho
  ctor_pos_lps := by
    intro k cv nP nF hf
    rcases find?_append_cases new hf with hm | ho
    · exact hnewCtor _ hm cv nP nF rfl
    · exact h.ctor_pos_lps ho
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr hcm hinfo
    rcases find?_append_cases new hf with hm | ho
    · obtain ⟨-, i, hi, hname⟩ := hnewInd _ hm cv caps rfl
      have hk : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
      have ha_eq : a = Core.iprjAddr A i := Core.keyOf_inj htwf (hk.symm.trans hname)
      obtain ⟨m, hm_get⟩ : ∃ m, ms[i]? = some m := ⟨_, Array.getElem?_eq_getElem hi⟩
      obtain ⟨ind, rfl⟩ := hindcs m (Array.mem_of_getElem? hm_get)
      have hrecI := hmemRec i hi ind hm_get
      rw [ha_eq, hrecI] at hcm
      have hcm_eq : cm = memberProjection A i (.indc ind) := (Option.some.inj hcm).symm
      rw [hcm_eq] at hinfo
      have hip_eq : ip = ⟨i.toUInt64, A⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
      have hblk_eq : ip.block = A := by rw [hip_eq]
      rw [hblk_eq]
      refine ⟨cb, ms, ms.size, hcb, hms, hpos, Nat.le_refl _, hlt, ?_, hstored⟩
      intro m' hm'
      refine ⟨fun _ => hm', fun _ => ?_⟩
      obtain ⟨mm, hmm⟩ : ∃ mm, ms[m']? = some mm := ⟨_, Array.getElem?_eq_getElem hm'⟩
      obtain ⟨ind', rfl⟩ := hindcs mm (Array.mem_of_getElem? hmm)
      exact ⟨ind', hmm⟩
    · obtain ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, hmems⟩ :=
        h.nonBasisBlocks ho hnr hcm hinfo
      refine ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, fun i hi ind' hind' => ?_⟩
      obtain ⟨⟨cvM, capsM, hfindM⟩, hctors⟩ := hmems i hi ind' hind'
      refine ⟨⟨cvM, capsM, hext.find hfindM⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩

end IxVM.Refinement.Typing
