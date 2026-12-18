module

public import IxCK.Kernel.Semantics.WeakenU.Stages
public import IxCK.Kernel.Semantics.WeakenU.Pos
public import IxCK.Kernel.Semantics.WeakenU.Recs
public import IxCK.Kernel.Semantics.WeakenU.Shape
import IxCK.Kernel.Semantics.DeclWeaken
import IxCK.Kernel.Verify.EnvWF

@[expose] public section

/-!
# Uniform block weakening: the assembly (`WeakenU/Block`)

`DeclUniformRunJ.weakenU`: a uniform block record from a leaf `env` transports to any
extension `X` along an extension relation `R` (`EnvRelU`, `JudgeRelU`), adding exactly the
same constants, given that everything the block installs is fresh in `X`
(`UniformBlockFresh`). The witness keeps every field but the pass environment, which becomes
`consBlockInds p₁ isRec cvTas 0 X`.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level ConstantInfo ConstantVal IndCaps BlockShape BlockParts
  MemberShape blockParts? consBlockInds consBlockCtors blockCapsAt projTableName projFnName)

/-! ## Lookups in prefixed environments -/

theorem env_eq_of_consts {E : Env md} {L : List (ConstantInfo md)} (h : E.consts = L) :
    E = ⟨L⟩ := by
  cases E; cases h; rfl

/-- A lookup in `L ++ E` hits `L` or falls through to `E`. -/
theorem find?_append_cases {L : List (ConstantInfo md)} {E : Env md} {k : Key md}
    {c : ConstantInfo md} (h : (⟨L ++ E.consts⟩ : Env md).find? k = some c) :
    (c ∈ L ∧ c.name = k) ∨ ((⟨L⟩ : Env md).find? k = none ∧ E.find? k = some c) := by
  unfold Env.find? at h ⊢
  rw [List.find?_append] at h
  cases hL : L.find? (·.name == k) with
  | some c' =>
    rw [hL] at h
    cases h
    exact Or.inl ⟨List.mem_of_find?_eq_some hL, by simpa using List.find?_some hL⟩
  | none =>
    rw [hL] at h
    exact Or.inr ⟨rfl, h⟩

/-- A key absent from `L ++ E` is absent from `E`. -/
theorem find?_append_none_right {L : List (ConstantInfo md)} {E : Env md} {k : Key md}
    (h : (⟨L ++ E.consts⟩ : Env md).find? k = none) : E.find? k = none := by
  unfold Env.find? at h ⊢
  rw [List.find?_append] at h
  cases hL : L.find? (·.name == k) with
  | some c' => rw [hL] at h; exact nomatch h
  | none => rw [hL] at h; exact h

/-- A key named in an all-inductive prefix is found there as an inductive. -/
theorem find?_append_of_mem_ind {E : Env md} {n : Key md} :
    ∀ {L : List (ConstantInfo md)}, (∀ c ∈ L, ∃ cv caps, c = .indInfo cv caps) →
      (∃ c ∈ L, c.name = n) →
      ∃ cv caps, (⟨L ++ E.consts⟩ : Env md).find? n = some (.indInfo cv caps)
  | [], _, ⟨_, hc, _⟩ => nomatch hc
  | c :: rest, hall, ⟨c', hc', hn⟩ => by
    change ∃ cv caps, Env.find? ⟨c :: (⟨rest ++ E.consts⟩ : Env md).consts⟩ n = _
    rw [Ix.Kernel.Env.find?_cons]
    by_cases hcn : c.name = n
    · rw [if_pos hcn]
      obtain ⟨cv, caps, rfl⟩ := hall c List.mem_cons_self
      exact ⟨cv, caps, rfl⟩
    · rw [if_neg hcn]
      rcases List.mem_cons.mp hc' with rfl | hr
      · exact absurd hn hcn
      · exact find?_append_of_mem_ind (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨c', hr, hn⟩

/-! ## The formers' prefix -/

theorem blockCapsAt_ctors (p : BlockShape md) (mi : Nat) (isRec : Bool) :
    (blockCapsAt p mi isRec).ctors = (p.members.getD mi default).ctors.map (·.1.name) := by
  unfold blockCapsAt
  split <;> simp_all

theorem consBlockInds_mem (p : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (L0 : List (ConstantInfo md)) (c : ConstantInfo md),
      c ∈ (consBlockInds p isRec cvTas i ⟨L0⟩).consts ↔
        c ∈ L0 ∨ ∃ j cvTa, cvTas[j]? = some cvTa ∧ c = .indInfo cvTa (blockCapsAt p (i + j) isRec)
  | [], _, L0, c => by
    show c ∈ L0 ↔ _
    simp
  | cvTa :: rest, i, L0, c => by
    have ih := consBlockInds_mem p isRec rest (i + 1)
      (.indInfo cvTa (blockCapsAt p i isRec) :: L0) c
    change c ∈ (consBlockInds p isRec rest (i + 1)
      ⟨.indInfo cvTa (blockCapsAt p i isRec) :: L0⟩).consts ↔ _
    rw [ih]
    constructor
    · rintro (hm | ⟨j, cv, hj, rfl⟩)
      · rcases List.mem_cons.mp hm with rfl | h0
        · exact Or.inr ⟨0, cvTa, rfl, by simp⟩
        · exact Or.inl h0
      · exact Or.inr ⟨j + 1, cv, by simpa using hj, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩
    · rintro (h0 | ⟨j, cv, hj, rfl⟩)
      · exact Or.inl (List.mem_cons_of_mem _ h0)
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact Or.inl (by simp)
        | succ j =>
          refine Or.inr ⟨j, cv, by simpa using hj, ?_⟩
          rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem consBlockInds_all_ind (p : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md))
    (i : Nat) : ∀ c ∈ (consBlockInds p isRec cvTas i ⟨[]⟩).consts, ∃ cv caps, c = .indInfo cv caps := by
  intro c hc
  rcases (consBlockInds_mem p isRec cvTas i [] c).mp hc with h | ⟨j, cv, _, rfl⟩
  · exact nomatch h
  · exact ⟨_, _, rfl⟩

/-- `IndBlockFresh` plus `NoProjFnNames` yields `UniformBlockFresh`. -/
theorem UniformBlockFresh.of_indBlockFresh {X : Env md} {block : List (ConstantInfo md)}
    {nP : Nat} (h : IndBlockFresh X block nP) (hnpf : NoProjFnNames X) :
    UniformBlockFresh X block nP where
  members := fun p₀ hp ms hms => by
    obtain ⟨caps, hmem⟩ := blockParts?_former_info hp hms
    exact h.members _ hmem
  projTables := fun p₀ hp ms hms => by
    obtain ⟨caps, hmem⟩ := blockParts?_former_info hp hms
    exact h.projTables _ hmem ⟨ms.cvT, caps, rfl⟩
  projFns := fun _ _ ms _ j => hnpf ms.cvT.name j
  ctors := fun p₀ hp c hc => by
    obtain ⟨nPc, hmem⟩ := blockParts?_ctor_mem hp hc
    exact h.members _ hmem
  recs := fun p₀ hp rc hrc => by
    obtain ⟨mI, rP, rules, hmem⟩ := blockParts?_rec_info hp hrc
    exact h.members _ hmem

/-- A former's name is found as an inductive after consing the formers. -/
theorem consBlockInds_find_ind (p : BlockShape md) (isRec : Bool) {cvTas : List (ConstantVal md)}
    (E : Env md) {n : Key md} (hn : ∃ cvTa ∈ cvTas, cvTa.name = n) :
    ∃ cv caps, (consBlockInds p isRec cvTas 0 E).find? n = some (.indInfo cv caps) := by
  rw [env_eq_of_consts (consBlockInds_consts p isRec cvTas 0 E)]
  refine find?_append_of_mem_ind (consBlockInds_all_ind p isRec cvTas 0) ?_
  obtain ⟨cvTa, hmem, rfl⟩ := hn
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨_, (consBlockInds_mem p isRec cvTas 0 [] _).mpr (Or.inr ⟨j, cvTa, hj, rfl⟩), rfl⟩

/-- Every member is named by its checked former. -/
theorem BlockIndsRunJ.member_cvTa {J : Judgements md} {E env₁ : Env md} {p₀ : BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {sorts : List Level} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J E p₀ isRec env₁ cvTas sorts p₁) {ms : MemberShape md}
    (hms : ms ∈ p₀.members) : ∃ cvTa ∈ cvTas, cvTa.name = ms.cvT.name := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
  have hc : i < cvTas.length := by rw [h.len_eq]; exact hi
  have hs : i < sorts.length := by rw [h.sorts_len]; exact hi
  obtain ⟨rawTy, bs, ⟨t, -, heq⟩, -, -⟩ :=
    h.members_ok i p₀.members[i] cvTas[i] sorts[i] (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hs)
  exact ⟨cvTas[i], List.getElem_mem hc, by rw [heq]⟩

/-- The formers' constructors are the members' constructors. -/
theorem BlockIndsRunJ.caps_ctor_mem {J : Judgements md} {E env₁ : Env md} {p₀ : BlockParts md}
    {isRec : Bool} {cvTas : List (ConstantVal md)} {sorts : List Level} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J E p₀ isRec env₁ cvTas sorts p₁) {j : Nat} {cvTa : ConstantVal md}
    (hj : cvTas[j]? = some cvTa) {cn : Key md} (hcn : cn ∈ (blockCapsAt p₁ j isRec).ctors) :
    ∃ c ∈ p₀.allCtors, c.1.name = cn := by
  rw [blockCapsAt_ctors] at hcn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcn
  have hjl : j < p₀.members.length := by
    rw [← h.len_eq]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hp1 : p₁.members = p₀.members := by rw [h.head_sort]; rfl
  simp only [hp1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at hc
  exact ⟨c, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hjl, rfl⟩, hc⟩, rfl⟩

/-! ## The recursors' prefix -/

theorem consBlockRecsT_consts_gen (f : Key md → Option (ConstantInfo md)) (r : Expr md → Bool)
    (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md)))
      (L : List (ConstantInfo md)) (E : Env md),
      (Ix.Kernel.consBlockRecsT f r p m out ⟨L ++ E.consts⟩).consts =
        (Ix.Kernel.consBlockRecsT f r p m out ⟨L⟩).consts ++ E.consts
  | _, [], _, _ => rfl
  | m, (cv, M, rhss) :: rest, L, E =>
    consBlockRecsT_consts_gen f r p (m + 1) rest
      (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (Ix.Kernel.tgtStoredRules f r cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: L) E

theorem consBlockRecsT_consts (f : Key md → Option (ConstantInfo md)) (r : Expr md → Bool)
    (p : BlockShape md) (m : Nat)
    (out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md))) (E : Env md) :
    (Ix.Kernel.consBlockRecsT f r p m out E).consts =
      (Ix.Kernel.consBlockRecsT f r p m out ⟨[]⟩).consts ++ E.consts :=
  consBlockRecsT_consts_gen f r p m out [] E

theorem consBlockRecsT_mem_rec (f : Key md → Option (ConstantInfo md)) (r : Expr md → Bool)
    (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md)))
      (L0 : List (ConstantInfo md)) (c : ConstantInfo md),
      c ∈ (Ix.Kernel.consBlockRecsT f r p m out ⟨L0⟩).consts →
        c ∈ L0 ∨ ∃ cv mI rP rules, c = .recInfo cv mI rP rules
  | _, [], _, _, h => Or.inl h
  | m, (cv, M, rhss) :: rest, L0, c, h => by
    rcases consBlockRecsT_mem_rec f r p (m + 1) rest _ c h with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr ⟨_, _, _, _, rfl⟩
      · exact Or.inl h2
    · exact Or.inr h1

/-! ## Constructor-name freshness through the formers -/

/-- A name absent from the consed formers over `E` and from `XE` is absent from the
consed formers over `XE`. -/
theorem consBlockInds_none (p : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md))
    {E XE : Env md} {k : Key md} (hE : (consBlockInds p isRec cvTas 0 E).find? k = none)
    (hX : XE.find? k = none) : (consBlockInds p isRec cvTas 0 XE).find? k = none := by
  rw [env_eq_of_consts (consBlockInds_consts p isRec cvTas 0 E)] at hE
  rw [env_eq_of_consts (consBlockInds_consts p isRec cvTas 0 XE)]
  exact find?_append_none_of_base hE hX

/-- A key stored in `E` stays stored under a prefix. -/
theorem find?_append_isSome {L : List (ConstantInfo md)} {E : Env md} {k : Key md}
    (h : (E.find? k).isSome = true) : ((⟨L ++ E.consts⟩ : Env md).find? k).isSome = true := by
  unfold Env.find? at h ⊢
  rw [List.find?_append]
  cases hL : L.find? (·.name == k) with
  | some c' => rfl
  | none => exact h

/-- Every annotated constructor type resolves at the formers' environment. -/
theorem BlockCtorsRunJ.ctorsA_resolve {J : Judgements md} {E E₁ : Env md} {p : BlockShape md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} {allSub : Bool}
    (h : BlockCtorsRunJ J E E₁ p cvTas ctorsAs sortsss allSub)
    (hlen : cvTas.length = p.members.length) :
    ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.constsResolve E₁ = true := by
  intro cs hcs c hc
  obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
  have hm : mi < p.members.length := h.1 ▸ hmi
  have ht : mi < cvTas.length := hlen ▸ hm
  have hs : mi < sortsss.length := by rw [h.2.1]; exact hm
  obtain ⟨hl1, hl2, hall⟩ := h.2.2 mi _ _ _ _ (List.getElem?_eq_getElem hm)
    (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hs)
  have hmc : ci < p.members[mi].ctors.length := hl1 ▸ hci
  have hsc : ci < sortsss[mi].length := by rw [hl2]; exact hmc
  obtain ⟨-, sub, -, hcr⟩ := hall ci _ _ _ (List.getElem?_eq_getElem hmc)
    (List.getElem?_eq_getElem hci) (List.getElem?_eq_getElem hsc)
  obtain ⟨⟨t, hrun, heq⟩, -⟩ := hcr
  rw [heq]
  exact hrun.2.2.2.2.2.2.2.2.1

section Main

variable {R : Env md → Env md → Prop} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop}

/-- **Uniform block transport (relative-freshness form)**: supports both proper extensions
(`EnvExtCoherent`, via `UniformBlockFresh`) and symmetric equivalences (`EnvCohEquiv`,
where relative freshness holds unconditionally without `UniformBlockFresh`). -/
theorem DeclUniformRunJ.weakenU_rel (hR : EnvRelU R) (hJ : JudgeRelU R J W)
    (hT : ∀ {E XE : Env md}, R E XE → ThmProjStableU E XE)
    {env X env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hx : R env X)
    (hX1 : ∀ (p₁ : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md)),
      (∀ cvTa ∈ cvTas, cvTa.name.isProjFnShape = false) →
      (∀ cvTa ∈ cvTas, ∃ p₀, blockParts? nP block = some p₀ ∧ ∃ ms ∈ p₀.members,
        cvTa.name = ms.cvT.name) →
      R (consBlockInds p₁ isRec cvTas 0 env) (consBlockInds p₁ isRec cvTas 0 X))
    (hfreshM : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members,
      env.find? ms.cvT.name = none → X.find? ms.cvT.name = none)
    (hfreshC : ∀ p₀, blockParts? nP block = some p₀ → ∀ c ∈ p₀.allCtors,
      env.find? c.1.name = none → X.find? c.1.name = none)
    (hfreshR : ∀ p₀, blockParts? nP block = some p₀ → ∀ rc ∈ p₀.recs,
      env.find? rc.cvR.name = none → X.find? rc.cvR.name = none)
    (hfreshPT : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members,
      env.find? (projTableName ms.cvT.name) = none → X.find? (projTableName ms.cvT.name) = none)
    (hfreshPF : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members, ∀ j,
      env.find? (projFnName ms.cvT.name j) = none → X.find? (projFnName ms.cvT.name j) = none)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP' nF : Nat},
      env.find? k = some (.ctorInfo cv nP' nF) → cv.type.constsResolve env = true)
    (hshape : Ix.Kernel.indShapeOk env.find? block = true)
    (h : DeclUniformRunJ J W env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclUniformRunJ J W X block nP ⟨added ++ X.consts⟩ := by
  obtain ⟨w, hw⟩ := h
  have hparts := hw.parts_ok
  have hI := hw.inds_ok
  have hp1m : w.p₁.members = w.p₀.members := by rw [hI.head_sort]; rfl
  have hp1c : w.p₁.allCtors = w.p₀.allCtors := by rw [hI.head_sort]; rfl
  have hp1n : w.p₁.memberNames = w.p₀.memberNames := by rw [hI.head_sort]; rfl
  have hp1r : w.p₁.recs = w.p₀.recs := by rw [hI.head_sort]; rfl
  have henv₁ : w.env₁ = consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 env :=
    hI.env_eq
  -- the formers' environment over `X`
  have hx1 : R w.env₁ (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X) := by
    rw [henv₁]
    exact hX1 w.p₁ _ w.cvTas
      (fun cvTa hc => by obtain ⟨_, _, _, hsh⟩ := hI.cvTa_mem hc; exact hsh)
      (fun cvTa hc => by obtain ⟨ms, hms, hn, _⟩ := hI.cvTa_mem hc; exact ⟨w.p₀, hparts, ms, hms, hn⟩)
  have hnone1 : ∀ {k : Key md}, w.env₁.find? k = none → X.find? k = none →
      (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X).find? k = none :=
    fun hE hX => consBlockInds_none _ _ _ (henv₁ ▸ hE) hX
  have hmem1 : ∀ n ∈ w.p₁.memberNames, ∃ cv caps, w.env₁.find? n = some (.indInfo cv caps) := by
    intro n hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hn
    rw [henv₁]
    exact consBlockInds_find_ind _ _ env (hI.member_cvTa (hp1m ▸ hms))
  have hT1 : ThmProjStableU _ _ := hT hx1
  have hmono : ∀ {k : Key md}, (env.find? k).isSome = true → (w.env₁.find? k).isSome = true := by
    intro k hk
    rw [henv₁, env_eq_of_consts (consBlockInds_consts _ _ w.cvTas 0 env)]
    exact find?_append_isSome hk
  have hres1 : ∀ {e : Expr md}, e.constsResolve env = true → e.constsResolve w.env₁ = true :=
    fun he => Ix.Kernel.Expr.constsResolve_le (fun _ hn => hmono hn) he
  have hctorRes1 : ∀ {k : Key md} {cv : ConstantVal md} {nP' nF : Nat},
      w.env₁.find? k = some (.ctorInfo cv nP' nF) → cv.type.constsResolve w.env₁ = true := by
    intro k cv nP' nF hk
    rw [henv₁, env_eq_of_consts (consBlockInds_consts _ _ w.cvTas 0 env)] at hk
    rcases find?_append_cases hk with ⟨hmem, -⟩ | ⟨-, hE⟩
    · obtain ⟨_, _, hc⟩ := consBlockInds_all_ind _ _ w.cvTas 0 _ hmem
      exact nomatch hc
    · exact hres1 (hctorRes hE)
  have hrecs1 : ∀ rc ∈ w.p₁.recs,
      (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X).find? rc.cvR.name = none := by
    intro rc hrc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrc
    have hi' : i < w.cvRis.length := by rw [hw.recs_ok.gen.cvRis_len]; exact hi
    obtain ⟨t, hrun, -⟩ := hw.recs_ok.gen.cvRis_ok i _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    have hC := Option.isNone_iff_eq_none.mp hrun.1
    rw [env_eq_of_consts (consBlockCtors_consts _ w.ctorsAs w.env₁)] at hC
    have hE1 : w.env₁.find? w.p₁.recs[i].cvR.name = none := find?_append_none_right hC
    have hE0 : env.find? w.p₁.recs[i].cvR.name = none := by
      rw [henv₁, env_eq_of_consts (consBlockInds_consts _ _ w.cvTas 0 env)] at hE1
      exact find?_append_none_right hE1
    exact hnone1 hE1 (hfreshR w.p₀ hparts _ (hp1r ▸ List.getElem_mem hi) hE0)
  have hctorsAs1 := hw.ctors_ok.ctorsA_resolve (by rw [hp1m]; exact hI.len_eq)
  have hbody1 : ∀ c ∈ w.p₁.allCtors, ∀ b, Ix.Kernel.instPisWith w.params c.1.type = some b →
      b.constsResolve w.env₁ = true := by
    refine bodyResU_of (fun c hc => ?_) ?_
    · rw [hp1c] at hc
      exact blockParts?_raw_ctor_resolve hparts hshape (fun k hk => hmono hk)
        (fun n hn => by
          obtain ⟨cv, caps, hf⟩ := hmem1 n (hp1n ▸ hn)
          rw [hf]; rfl) c hc
    · obtain ⟨cvTa0, rest, h0, hop⟩ := hw.params_ok
      have hk0 : 0 < w.p₀.members.length := hI.k_pos
      have hs0 : 0 < w.sorts.length := by rw [hI.sorts_len]; exact hk0
      obtain ⟨rawTy, bs, ⟨t, hrun, heq⟩, -, -⟩ :=
        hI.members_ok 0 w.p₀.members[0] cvTa0 w.sorts[0] (List.getElem?_eq_getElem hk0) h0
          (List.getElem?_eq_getElem hs0)
      have hty : cvTa0.type.constsResolve w.env₁ = true := by
        rw [heq]; exact hres1 hrun.2.2.2.2.2.2.2.2.1
      exact (openPisAtFvars_resolve hty hop).1
  -- the recursors' and the tables' prefixes
  obtain ⟨recs, hTE, hTX⟩ := hw.recs_ok.consBlockRecsT_weakenU hR hx1 hT1 hctorRes1 hctorsAs1
  have hrecsRec : ∀ c ∈ recs, ∀ cv caps, c ≠ .indInfo cv caps := by
    intro c hc cv caps hci
    have hconsts := congrArg Env.consts hTE
    rw [consBlockRecsT_consts] at hconsts
    have hL := List.append_cancel_right hconsts
    rw [← hL] at hc
    rcases consBlockRecsT_mem_rec _ _ _ 0 w.out [] c hc with h0 | ⟨_, _, _, _, hr⟩
    · exact nomatch h0
    · rw [hr] at hci; exact nomatch hci
  let ctL := (consBlockCtors w.p₁.nP w.ctorsAs ⟨[]⟩).consts
  let indL := (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 ⟨[]⟩).consts
  have hTA : Ix.Kernel.consBlockRecsT (consBlockCtors w.p₁.nP w.ctorsAs w.env₁).find?
      (·.constsResolve (consBlockCtors w.p₁.nP w.ctorsAs w.env₁)) w.p₁ 0 w.out
      (consBlockCtors w.p₁.nP w.ctorsAs w.env₁) = ⟨(recs ++ (ctL ++ indL)) ++ env.consts⟩ := by
    rw [hTE, consBlockCtors_consts _ w.ctorsAs w.env₁, henv₁, consBlockInds_consts _ _ w.cvTas 0 env]
    simp only [List.append_assoc, ctL, indL]
  have hXTA : Ix.Kernel.consBlockRecsT
      (consBlockCtors w.p₁.nP w.ctorsAs (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X)).find?
      (·.constsResolve (consBlockCtors w.p₁.nP w.ctorsAs
        (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X))) w.p₁ 0 w.out
      (consBlockCtors w.p₁.nP w.ctorsAs (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X)) =
      ⟨(recs ++ (ctL ++ indL)) ++ X.consts⟩ := by
    rw [hTX, consBlockCtors_consts _ w.ctorsAs, consBlockInds_consts _ _ w.cvTas 0 X]
    simp only [List.append_assoc, ctL, indL]
  have hxT : R ⟨(recs ++ (ctL ++ indL)) ++ env.consts⟩ ⟨(recs ++ (ctL ++ indL)) ++ X.consts⟩ := by
    rw [← hTA, ← hXTA, hTE, hTX]
    exact hR.append (hR.consBlockCtors _ hx1) (fun c hc cv caps hci => absurd hci (hrecsRec c hc cv caps))
  obtain ⟨added, hE2, hXtab⟩ := BlockTablesRunJ.weakenU hR (B := env) (XB := X)
    (fun ms hms hnone => hfreshPT w.p₀ hparts ms (hp1m ▸ hms) hnone)
    (fun ms hms j hnone => hfreshPF w.p₀ hparts ms (hp1m ▸ hms) j hnone)
    hw.tables_ok _ hTA (fun q hq => (List.of_mem_zip hq).1) hxT
  refine ⟨added ++ (recs ++ (ctL ++ indL)), by simp only [hE2, List.append_assoc],
    { w with env₁ := consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 X }, ?_⟩
  have hfreshM' : ∀ ms ∈ w.p₀.members, X.find? ms.cvT.name = none := by
    intro ms hms
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
    have hc : i < w.cvTas.length := by rw [hI.len_eq]; exact hi
    have hs : i < w.sorts.length := by rw [hI.sorts_len]; exact hi
    obtain ⟨_, _, ⟨_, hrun, _⟩, -, -⟩ := hI.members_ok i _ _ _
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hs)
    exact hfreshM w.p₀ hparts _ (List.getElem_mem hi) (Option.isNone_iff_eq_none.mp hrun.1)
  exact
    { parts_ok := hw.parts_ok
      ctors_nodup := hw.ctors_nodup
      members_nodup := hw.members_nodup
      no_bool_true := hw.no_bool_true
      no_bool_false := hw.no_bool_false
      inds_ok := hI.weakenU hR hJ hx hfreshM'
      ctors_ok := hw.ctors_ok.weakenU hR hJ hx hx1 (fun ms hms c hc hE =>
        hnone1 hE (hfreshC w.p₀ hparts c
          (List.mem_flatten.mpr ⟨ms.ctors, List.mem_map.mpr ⟨ms, hp1m ▸ hms, rfl⟩, hc⟩)
          (by
            rw [henv₁, env_eq_of_consts (consBlockInds_consts _ _ w.cvTas 0 env)] at hE
            exact find?_append_none_right hE)))
      params_ok := hw.params_ok
      holes_ok := (nestHoles_weakenU hR hx1 hmem1).trans hw.holes_ok
      nest_raw_ok := fun ms hms c hc =>
        (nestUniformOk_nestCtx _ _ _ _ _).trans (hw.nest_raw_ok ms hms c hc)
      nest_ann_ok := fun csA hcs cA hc =>
        (nestUniformOk_nestCtx _ _ _ _ _).trans (hw.nest_ann_ok csA hcs cA hc)
      posCtx_eq := hw.posCtx_eq
      ctors_pos := fun mi csA hcs ci cA hc =>
        let ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hinf, hsr, hpt, hdm, hrm,
          absBms, xqAbs, absSorts, hbl, hop, hbfs⟩ :=
          hw.ctors_pos mi csA hcs ci cA hc
        ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hJ.infer hx1 hinf, hJ.sort hx1 hsr,
          PosTeleRunJ.weakenU_root hR hJ hx1 (by rw [hw.posCtx_eq]; exact hmem1) hpt, hdm, hrm,
          absBms, xqAbs, absSorts, hbl, hop, hbfs.weakenU hJ hx1⟩
      idxSorts_ok := hw.idxSorts_ok.weakenU hJ hx1
      recs_ok := hw.recs_ok.weakenU hR hJ hx1 hT1 hrecs1 hctorRes1 hbody1
      tbl_ok := fun e he => TblEntryOk.weakenU hR hJ hx1 hmem1 (hw.tbl_ok e he)
      keys_ok := fun M hM hnone =>
        let ⟨hds, hcp⟩ := hw.keys_ok M hM hnone
        ⟨hds, hcp.weakenU hR hJ hx1 (by rw [hw.posCtx_eq]; exact hmem1)⟩
      tables_ok := by
        show BlockTablesRunJ _ _ _ _
        rw [hXTA]
        simpa only [List.append_assoc] using hXtab }

/-- **Uniform block weakening**: a uniform block record from `env` replays from any
`R`-extension `X`, adding exactly the same constants. -/
theorem DeclUniformRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W)
    (hT : ∀ {E XE : Env md}, R E XE → ThmProjStableU E XE)
    {env X env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hx : R env X) (hfresh : UniformBlockFresh X block nP)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP' nF : Nat},
      env.find? k = some (.ctorInfo cv nP' nF) → cv.type.constsResolve env = true)
    (hshape : Ix.Kernel.indShapeOk env.find? block = true)
    (h : DeclUniformRunJ J W env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclUniformRunJ J W X block nP ⟨added ++ X.consts⟩ :=
  h.weakenU_rel hR hJ hT hx
    (fun p₁ isRec cvTas hsh hms => hR.consBlockInds p₁ isRec hx
      (fun cvTa hc => by
        obtain ⟨p₀, hp, ms, hm, hn⟩ := hms cvTa hc
        rw [hn]
        exact hfresh.projTables p₀ hp ms hm)
      hsh)
    (fun p₀ hp ms hms _ => hfresh.members p₀ hp ms hms)
    (fun p₀ hp c hc _ => hfresh.ctors p₀ hp c hc)
    (fun p₀ hp rc hrc _ => hfresh.recs p₀ hp rc hrc)
    (fun p₀ hp ms hms _ => hfresh.projTables p₀ hp ms hms)
    (fun p₀ hp ms hms j _ => hfresh.projFns p₀ hp ms hms j)
    hctorRes hshape

end Main

/-! ## What a uniform block installs -/

theorem consBlockCtors_mem_ctor (nP : Nat) :
    ∀ (ctorss : List (List (ConstantVal md × Nat))) (L : List (ConstantInfo md))
      (c : ConstantInfo md), c ∈ (consBlockCtors nP ctorss ⟨L⟩).consts →
        c ∈ L ∨ ∃ cv nP' nF, c = .ctorInfo cv nP' nF
  | [], _, _, h => Or.inl h
  | cA :: rest, L, c, h => by
    change c ∈ (consBlockCtors nP rest (Ix.Kernel.consSumCtors nP cA ⟨L⟩)).consts at h
    rw [consSumCtors_eq_append] at h
    rcases consBlockCtors_mem_ctor nP rest _ c h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · simp only [sumCtorInfos, List.mem_reverse, List.mem_map] at h2
        obtain ⟨x, -, rfl⟩ := h2
        exact Or.inr ⟨_, _, _, rfl⟩
      · exact Or.inl h2
    · exact Or.inr h1

/-- The projection tables add projection tables only. -/
theorem BlockTablesRunJ.added {p : BlockShape md}
    {L : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {E E' : Env md} (h : BlockTablesRunJ p L E E') :
    ∃ tbls, E' = ⟨tbls ++ E.consts⟩ ∧ ∀ c ∈ tbls, ∃ t, c = .projInfo t := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ hc => nomatch hc⟩
  | @cons_table ms cA sorts rest env env' bodies _ _ _ _ _ _ _ ih =>
    obtain ⟨tbls, rfl, hall⟩ := ih
    refine ⟨tbls ++ [.projInfo ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2, p.resSort, bodies,
      Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩], by rw [List.append_assoc]; rfl,
      fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h1 | h1
    · exact hall c h1
    · rcases List.mem_singleton.mp h1 with rfl
      exact ⟨_, rfl⟩
  | cons_skip _ _ ih => exact ih

/-- **A uniform block installs no definition**: everything it adds is an inductive, a
constructor, a recursor or a projection table. -/
theorem DeclUniformRunJ.added_noDefn {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (h : DeclUniformRunJ J W env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      ∀ c ∈ added, ∀ cv v hint, c ≠ .defnInfo cv v hint := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨tbls, hE2, htbls⟩ := hw.tables_ok.added
  let C := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  let f := C.find?
  let r : Expr md → Bool := (·.constsResolve C)
  let recsL := (Ix.Kernel.consBlockRecsT f r w.p₁ 0 w.out ⟨[]⟩).consts
  let ctL := (consBlockCtors w.p₁.nP w.ctorsAs ⟨[]⟩).consts
  let indL := (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 ⟨[]⟩).consts
  refine ⟨tbls ++ (recsL ++ (ctL ++ indL)), ?_, ?_⟩
  · rw [hE2]
    show (⟨tbls ++ (Ix.Kernel.consBlockRecsT f r w.p₁ 0 w.out C).consts⟩ : Env md) = _
    rw [consBlockRecsT_consts, consBlockCtors_consts _ w.ctorsAs w.env₁, hw.inds_ok.env_eq,
      consBlockInds_consts _ _ w.cvTas 0 env]
    simp only [List.append_assoc, recsL, ctL, indL, C, f, r]
  · intro c hc cv v hint hcd
    subst hcd
    rcases List.mem_append.mp hc with h1 | h1
    · obtain ⟨_, ht⟩ := htbls _ h1
      exact nomatch ht
    rcases List.mem_append.mp h1 with h2 | h2
    · rcases consBlockRecsT_mem_rec f r w.p₁ 0 w.out [] _ h2 with h3 | ⟨_, _, _, _, h3⟩
      · exact nomatch h3
      · exact nomatch h3
    rcases List.mem_append.mp h2 with h3 | h3
    · rcases consBlockCtors_mem_ctor w.p₁.nP w.ctorsAs [] _ h3 with h4 | ⟨_, _, _, h4⟩
      · exact nomatch h4
      · exact nomatch h4
    · obtain ⟨_, _, h4⟩ := consBlockInds_all_ind _ _ w.cvTas 0 _ h3
      exact nomatch h4

private theorem projTableName_ne_projFnName (T₁ T₂ : Key md) (j : Nat) :
    projTableName T₁ ≠ projFnName T₂ j := by
  intro h
  unfold projTableName projFnName at h
  cases h

private theorem name_ne_projFnName_of_not_shape {n : Key md} (h : n.isProjFnShape = false)
    (T : Key md) (j : Nat) : n ≠ projFnName T j := by
  intro heq
  have h1 : (projFnName T j).isProjFnShape = true := rfl
  rw [heq, h1] at h
  exact nomatch h

private theorem consBlockCtors_mem_name (nP : Nat) :
    ∀ (ctorss : List (List (ConstantVal md × Nat))) (L : List (ConstantInfo md))
      (c : ConstantInfo md), c ∈ (consBlockCtors nP ctorss ⟨L⟩).consts →
        c ∈ L ∨ ∃ cs ∈ ctorss, ∃ cA ∈ cs, c = .ctorInfo cA.1 nP cA.2
  | [], _, _, h => Or.inl h
  | cs :: rest, L, c, h => by
    change c ∈ (consBlockCtors nP rest (Ix.Kernel.consSumCtors nP cs ⟨L⟩)).consts at h
    rw [consSumCtors_eq_append] at h
    rcases consBlockCtors_mem_name nP rest _ c h with h1 | ⟨cs', hcs', cA, hcA, rfl⟩
    · rcases List.mem_append.mp h1 with h2 | h2
      · simp only [sumCtorInfos, List.mem_reverse, List.mem_map] at h2
        obtain ⟨cA, hcA, rfl⟩ := h2
        exact Or.inr ⟨cs, List.mem_cons_self, cA, hcA, rfl⟩
      · exact Or.inl h2
    · exact Or.inr ⟨cs', List.mem_cons_of_mem _ hcs', cA, hcA, rfl⟩

private theorem consBlockRecsT_mem_name (f : Key md → Option (ConstantInfo md))
    (r : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × Ix.Kernel.TargetMajor md × List (Expr md)))
      (L0 : List (ConstantInfo md)) (c : ConstantInfo md),
      c ∈ (Ix.Kernel.consBlockRecsT f r p m out ⟨L0⟩).consts →
        c ∈ L0 ∨ ∃ entry ∈ out, c.name = entry.1.name
  | _, [], _, _, h => Or.inl h
  | m, entry :: rest, L0, c, h => by
    rcases consBlockRecsT_mem_name f r p (m + 1) rest _ c h with h1 | ⟨e, he, hn⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr ⟨entry, List.mem_cons_self, rfl⟩
      · exact Or.inl h2
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hn⟩

/-- **A uniform block preserves `NoProjFnNames`**: every constant it installs either has
`isProjFnShape = false` (formers, constructors, recursors) or is a projection table
(`projTableName`, disjoint from `projFnName`). -/
theorem DeclUniformRunJ.preserves_noProjFnNames {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hnpf : NoProjFnNames env)
    (h : DeclUniformRunJ J W env block nP env₂) : NoProjFnNames env₂ := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨tbls, hE2, htbls⟩ := hw.tables_ok.added
  let C := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  let f := C.find?
  let r : Expr md → Bool := (·.constsResolve C)
  let recsL := (Ix.Kernel.consBlockRecsT f r w.p₁ 0 w.out ⟨[]⟩).consts
  let ctL := (consBlockCtors w.p₁.nP w.ctorsAs ⟨[]⟩).consts
  let indL := (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) w.cvTas 0 ⟨[]⟩).consts
  have hconsts : env₂ = ⟨(tbls ++ (recsL ++ (ctL ++ indL))) ++ env.consts⟩ := by
    rw [hE2]
    show (⟨tbls ++ (Ix.Kernel.consBlockRecsT f r w.p₁ 0 w.out C).consts⟩ : Env md) = _
    rw [consBlockRecsT_consts, consBlockCtors_consts _ w.ctorsAs w.env₁, hw.inds_ok.env_eq,
      consBlockInds_consts _ _ w.cvTas 0 env]
    simp only [List.append_assoc, recsL, ctL, indL, C, f, r]
  intro T j
  rw [hconsts]
  cases hf : (⟨(tbls ++ (recsL ++ (ctL ++ indL))) ++ env.consts⟩ : Env md).find? (projFnName T j) with
  | none => rfl
  | some c =>
    exfalso
    rcases find?_append_cases hf with ⟨hmem, hnm⟩ | ⟨-, hE⟩
    · rcases List.mem_append.mp hmem with h1 | h1
      · obtain ⟨tbl, rfl⟩ := htbls c h1
        exact projTableName_ne_projFnName tbl.structName T j hnm
      rcases List.mem_append.mp h1 with h2 | h2
      · rcases consBlockRecsT_mem_name f r w.p₁ 0 w.out [] c h2 with h0 | ⟨entry, hent, hce⟩
        · exact nomatch h0
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hent
          have hiR : i < w.p₁.recs.length := by rw [← hw.recs_ok.gen.out_len]; exact hi
          have hiG : i < w.cvGs.length := by rw [hw.recs_ok.gen.cvGs_len]; exact hiR
          have hiRi : i < w.cvRis.length := by rw [hw.recs_ok.gen.cvRis_len]; exact hiR
          have hiCls : i < w.rd.recCls.length := by rw [hw.recs_ok.gen.recCls_len]; exact hiR
          have h1e := (hw.recs_ok.gen.out_ok i _ _ _ (List.getElem?_eq_getElem hiG)
            (List.getElem?_eq_getElem hiCls) (List.getElem?_eq_getElem hi)).1
          have hrt := hw.recs_ok.gen.recTys_ok i _ _ _ _ (List.getElem?_eq_getElem hiR)
            (List.getElem?_eq_getElem hiRi) (List.getElem?_eq_getElem hiCls)
            (List.getElem?_eq_getElem hiG)
          obtain ⟨_, _, _, _, _, ⟨_, hrun, heq⟩, -, -, -⟩ := hrt
          have hsh : w.out[i].1.name.isProjFnShape = false := by
            rw [h1e, heq]; exact hrun.2.2.1
          exact name_ne_projFnName_of_not_shape (hce ▸ hsh) T j hnm
      rcases List.mem_append.mp h2 with h3 | h3
      · rcases consBlockCtors_mem_name w.p₁.nP w.ctorsAs [] c h3 with h0 | ⟨cs, hcs, cA, hcA, rfl⟩
        · exact nomatch h0
        · obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
          obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hcA
          have hm : mi < w.p₁.members.length := hw.ctors_ok.1 ▸ hmi
          have ht : mi < w.cvTas.length := by
            have hp1m : w.p₁.members = w.p₀.members := by rw [hw.inds_ok.head_sort]; rfl
            rw [hw.inds_ok.len_eq, ← hp1m]; exact hm
          have hs : mi < w.sortsss.length := by rw [hw.ctors_ok.2.1]; exact hm
          obtain ⟨hl1, hl2, hall⟩ := hw.ctors_ok.2.2 mi _ _ _ _ (List.getElem?_eq_getElem hm)
            (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem hmi) (List.getElem?_eq_getElem hs)
          have hmc : ci < w.p₁.members[mi].ctors.length := hl1 ▸ hci
          have hsc : ci < w.sortsss[mi].length := by rw [hl2]; exact hmc
          obtain ⟨-, _, -, ⟨_, hrun, heq⟩, -⟩ := hall ci _ _ _ (List.getElem?_eq_getElem hmc)
            (List.getElem?_eq_getElem hci) (List.getElem?_eq_getElem hsc)
          have hsh : w.ctorsAs[mi][ci].1.name.isProjFnShape = false := by
            rw [heq]; exact hrun.2.2.1
          exact name_ne_projFnName_of_not_shape hsh T j hnm
      · rcases (consBlockInds_mem _ _ w.cvTas 0 [] c).mp h3 with h0 | ⟨k, cvTa, hk, rfl⟩
        · exact nomatch h0
        · obtain ⟨_, _, _, hsh⟩ := hw.inds_ok.cvTa_mem (List.mem_of_getElem? hk)
          exact name_ne_projFnName_of_not_shape hsh T j hnm
    · rw [hnpf T j] at hE; exact nomatch hE

end Ix.Kernel.Semantics
