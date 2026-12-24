module

public import IxCK.Kernel.Inductives.BlockParts
public import IxCK.Kernel.CheckerBase

@[expose] public section

/-!
# Uniform block weakening: block-shape membership facts (`WeakenU/Shape`)

Facts read off the uniform recogniser `blockParts?` and the `.indDecl` shape
guard `indShapeOk`:

* every recognised constructor is a `ctorInfo` record of the block
  (`blockParts?_ctor_mem`), and every type former of the block is a recognised
  member (`blockParts?_former_mem`);
* the shape guard resolves every declared constructor type against the
  environment and the block's formers (`indShapeOk_ctor_resolveBy`), hence
  (`blockParts?_raw_ctor_resolve`) against any environment that extends the
  lookup and stores the members;
* resolution is monotone in the lookup (`Expr.constsResolveBy_mono`) and is the
  lookup-abstracted walk at `find?` (`Expr.constsResolve_iff_by`);
* opening a `∀`-telescope at free variables preserves resolution
  (`openPisAtFvars_resolve`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key ConstantInfo ConstantVal RecRule BlockShape BlockParts
  MemberShape blockParts? blockShape? blockSplit blockGroups blockMemberCounts? indShapeOk
  indShapeHas indFormerNames openPisAtFvars)

/-! ## Resolution: monotonicity, the `find?` instance, substitution -/

/-- `constsResolveBy` is monotone in the lookup. -/
theorem Expr.constsResolveBy_mono {has has' : Key md → Bool}
    (hle : ∀ k, has k = true → has' k = true) :
    ∀ {e : Expr md}, e.constsResolveBy has = true → e.constsResolveBy has' = true := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | sort u => intro _; rfl
  | const n us =>
    intro h
    simp only [Expr.constsResolveBy] at h ⊢
    exact hle _ h
  | lit l =>
    intro h
    cases l <;> simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    · exact ⟨⟨hle _ h.1.1, hle _ h.1.2⟩, hle _ h.2⟩
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hle _ h1, hle _ h2⟩, hle _ h3⟩, hle _ h4⟩, hle _ h5⟩, hle _ h6⟩,
        hle _ h7⟩, hle _ h8⟩, hle _ h9⟩, hle _ h10⟩
  | fvar idx ty ih =>
    intro h
    simp only [Expr.constsResolveBy] at h ⊢
    exact ih h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b m iht ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b m iht ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b m iht ihv ihb =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i sub ih =>
    intro h
    simp only [Expr.constsResolveBy, Bool.and_eq_true] at h ⊢
    exact ⟨hle _ h.1, ih h.2⟩

/-- `constsResolve env` is `constsResolveBy` at the environment's lookup. -/
theorem Expr.constsResolve_iff_by {env : Env md} (e : Expr md) :
    e.constsResolve env = e.constsResolveBy (fun n => (env.find? n).isSome) := by
  induction e with
  | lit l => cases l <;> rfl
  | _ => simp_all [Expr.constsResolve, Expr.constsResolveBy]

/-- Resolution survives substitution by a resolving term. -/
theorem shapeCr_instantiate1 {E : Env md} {v : Expr md} (hv : v.constsResolve E = true) :
    ∀ (e : Expr md) (d : Nat), e.constsResolve E = true →
      (e.instantiate1 v d).constsResolve E = true := by
  intro e
  induction e <;> intro k h <;>
    simp_all [Expr.instantiate1, Expr.constsResolve]
  case bvar i =>
    split
    · exact hv
    · split <;> simp [Expr.constsResolve]

/-- Opening a `∀`-telescope at free variables preserves resolution: the
free variables (annotated with the opened domains) and the body resolve. -/
theorem openPisAtFvars_resolve {E : Env md} :
    ∀ {n : Nat} {e : Expr md} {i : Nat} {fvs : List (Expr md)} {body : Expr md},
      e.constsResolve E = true → openPisAtFvars n e i = some (fvs, body) →
        (∀ x ∈ fvs, x.constsResolve E = true) ∧ body.constsResolve E = true := by
  intro n
  induction n with
  | zero =>
    intro e i fvs body he h
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, he⟩
  | succ n ih =>
    intro e i fvs body he h
    cases e with
    | forallE dom b m =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      have hfv : (Expr.fvar i dom : Expr md).constsResolve E = true := by
        simp only [Expr.constsResolve]; exact he.1
      simp only [openPisAtFvars] at h
      split at h
      · next fvs' e' hrec =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih (shapeCr_instantiate1 hfv b 0 he.2) hrec
        refine ⟨?_, h2⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hfv
        · exact h1 x hx
      · simp at h
    | _ => simp [openPisAtFvars] at h

/-! ## The recogniser's structure -/

theorem blockSplit_ind_mem :
    ∀ {block : List (ConstantInfo md)} {ts : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplit block = some (ts, cs, rs) →
        ∀ cv ∈ ts, ∃ caps, ConstantInfo.indInfo cv caps ∈ block := by
  intro block
  induction block with
  | nil =>
    intro ts cs rs h cv hcv
    simp only [blockSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp at hcv
  | cons ci rest ih =>
    intro ts cs rs h cv hcv
    cases ci with
    | indInfo cv0 caps0 =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        rcases List.mem_cons.1 hcv with rfl | hcv
        · exact ⟨caps0, List.mem_cons_self⟩
        · obtain ⟨caps, hmem⟩ := ih hr cv hcv
          exact ⟨caps, List.mem_cons_of_mem _ hmem⟩
    | ctorInfo cv0 nP nF =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨caps, hmem⟩ := ih hr cv hcv
        exact ⟨caps, List.mem_cons_of_mem _ hmem⟩
    | recInfo cv0 mI rP rules =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        obtain ⟨caps, hmem⟩ := ih hr cv hcv
        exact ⟨caps, List.mem_cons_of_mem _ hmem⟩
    | _ => simp [blockSplit] at h

theorem blockSplit_rec_mem :
    ∀ {block : List (ConstantInfo md)} {ts : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplit block = some (ts, cs, rs) →
        ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ block := by
  intro block
  induction block with
  | nil =>
    intro ts cs rs h r hr
    simp only [blockSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    simp at hr
  | cons ci rest ih =>
    intro ts cs rs h r hr0
    cases ci with
    | indInfo cv0 caps0 =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r' =>
        obtain ⟨ts', cs', rs'⟩ := r'
        simp [hr] at h
        obtain ⟨-, -, rfl⟩ := h
        exact List.mem_cons_of_mem _ (ih hr r hr0)
    | ctorInfo cv0 nP nF =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r' =>
        obtain ⟨ts', cs', rs'⟩ := r'
        simp [hr] at h
        obtain ⟨-, -, rfl⟩ := h
        exact List.mem_cons_of_mem _ (ih hr r hr0)
    | recInfo cv0 mI rP rules =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r' =>
        obtain ⟨ts', cs', rs'⟩ := r'
        simp [hr] at h
        obtain ⟨-, -, rfl⟩ := h
        rcases List.mem_cons.1 hr0 with rfl | hr0
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr r hr0)
    | _ => simp [blockSplit] at h

theorem blockSplit_ctor_mem :
    ∀ {block : List (ConstantInfo md)} {ts : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplit block = some (ts, cs, rs) →
        ∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ block := by
  intro block
  induction block with
  | nil =>
    intro ts cs rs h c hc
    simp only [blockSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp at hc
  | cons ci rest ih =>
    intro ts cs rs h c hc
    cases ci with
    | indInfo cv x =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨-, rfl, -⟩ := h
        exact List.mem_cons_of_mem _ (ih hr c hc)
    | ctorInfo cv nP nF =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨-, rfl, -⟩ := h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr c hc)
    | recInfo cv mI rP rules =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨-, rfl, -⟩ := h
        exact List.mem_cons_of_mem _ (ih hr c hc)
    | _ => simp [blockSplit] at h

theorem blockSplit_formerNames :
    ∀ {block : List (ConstantInfo md)} {ts : List (ConstantVal md)}
      {cs : List (ConstantVal md × Nat × Nat)}
      {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      blockSplit block = some (ts, cs, rs) → indFormerNames block = ts.map (·.name) := by
  intro block
  induction block with
  | nil =>
    intro ts cs rs h
    simp only [blockSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl
  | cons ci rest ih =>
    intro ts cs rs h
    cases ci with
    | indInfo cv x =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        have := ih hr
        show cv.name :: indFormerNames rest = (cv :: ts').map (·.name)
        rw [this]; rfl
    | ctorInfo cv nP nF =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ih hr
    | recInfo cv mI rP rules =>
      simp only [blockSplit] at h
      cases hr : blockSplit rest with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨ts', cs', rs'⟩ := r
        simp [hr] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ih hr
    | _ => simp [blockSplit] at h

theorem blockMemberCounts?_length {nPd k nC : Nat} {names : List (Key md)}
    {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))} :
    ∀ {ts : List (ConstantVal md)} {m : Nat} {ns : List Nat},
      blockMemberCounts? nPd k nC names rs m ts = some ns → ns.length = ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro m ns h
    simp only [blockMemberCounts?, Option.some.injEq] at h
    subst h; rfl
  | cons cvT ts ih =>
    intro m ns h
    simp only [blockMemberCounts?] at h
    split at h
    · cases hr : blockMemberCounts? nPd k nC names rs (m + 1) ts with
      | none => simp [hr] at h
      | some ns' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        simp [ih hr]
    · simp at h

theorem blockGroups_length (names : List (Key md)) (lps : List Ix.Kernel.LevelParam)
    (nP k : Nat) (cs : List (ConstantVal md × Nat)) :
    (blockGroups names lps nP k cs).length = k := by
  unfold blockGroups
  split
  · rename_i hk
    simp only [beq_iff_eq] at hk
    simp [hk]
  · simp

theorem blockGroups_mem {names : List (Key md)} {lps : List Ix.Kernel.LevelParam}
    {nP k : Nat} {cs : List (ConstantVal md × Nat)} {g : List (ConstantVal md × Nat)}
    (hg : g ∈ blockGroups names lps nP k cs) {c : ConstantVal md × Nat} (hc : c ∈ g) :
    c ∈ cs := by
  unfold blockGroups at hg
  split at hg
  · simp only [List.mem_singleton] at hg
    subst hg; exact hc
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg
    exact (List.mem_filter.1 hc).1

/-- The recogniser's members: the formers zipped with their index counts and
constructor groups. -/
theorem blockShape?_members {nPd : Nat} {block : List (ConstantInfo md)} {p : BlockShape md}
    (h : blockShape? nPd block = some p) :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) (nIdxs : List Nat)
      (lps : List Ix.Kernel.LevelParam),
      blockSplit block = some (cvTs, cs, rs) ∧
      blockMemberCounts? nPd cvTs.length cs.length (cvTs.map (·.name)) rs 0 cvTs =
        some nIdxs ∧
      p.members = ((cvTs.zip nIdxs).zip (blockGroups (cvTs.map (·.name)) lps nPd
        cvTs.length (cs.map fun c => (c.1, c.2.2)))).map
          fun a => (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md) := by
  unfold blockShape? at h
  split at h
  next cvTs cs rs hs =>
    split at h
    next =>
      dsimp only at h
      split at h
      next => simp at h
      next nIdxs hc =>
        split at h
        next =>
          repeat' split at h
          all_goals first
            | (injection h with h; subst h; exact ⟨_, _, _, _, _, hs, hc, rfl⟩)
            | (simp only [Option.some.injEq] at h; subst h;
                exact ⟨_, _, _, _, _, hs, hc, rfl⟩)
            | simp at h
        next => simp at h
    next => simp at h
  next => simp at h

/-- The recogniser's recursors come directly from `blockSplit`. -/
theorem blockShape?_recs {nPd : Nat} {block : List (ConstantInfo md)} {p : BlockShape md}
    (h : blockShape? nPd block = some p) :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
      blockSplit block = some (cvTs, cs, rs) ∧
      p.recs = rs.map fun r =>
        (⟨r.1, r.2.2.1, r.2.1, Ix.Kernel.recTargetOf (cvTs.map (·.name)) r.2.1 r.1.type,
          r.2.2.2⟩ : Ix.Kernel.RecShape md) := by
  unfold blockShape? at h
  split at h
  next cvTs cs rs hs =>
    split at h
    next =>
      dsimp only at h
      split at h
      next => simp at h
      next nIdxs hc =>
        split at h
        next =>
          repeat' split at h
          all_goals first
            | (injection h with h; subst h; exact ⟨_, _, _, hs, rfl⟩)
            | (simp only [Option.some.injEq] at h; subst h; exact ⟨_, _, _, hs, rfl⟩)
            | simp at h
        next => simp at h
    next => simp at h
  next => simp at h

theorem blockParts?_shape {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : blockParts? nP block = some p₀) : blockShape? nP block = some p₀.toBlockShape := by
  unfold blockParts? at h
  cases hs : blockShape? nP block with
  | none => rw [hs] at h; cases h
  | some p => rw [hs] at h; cases h; rfl

/-! ## Membership -/

/-- Every recognised member is an inductive record of the block. -/
theorem blockParts?_former_info {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : blockParts? nP block = some p₀) {ms : MemberShape md} (hms : ms ∈ p₀.members) :
    ∃ caps, ConstantInfo.indInfo ms.cvT caps ∈ block := by
  obtain ⟨cvTs, cs, rs, nIdxs, lps, hs, -, hm⟩ := blockShape?_members (blockParts?_shape h)
  rw [hm] at hms
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hms
  exact blockSplit_ind_mem hs _ (List.of_mem_zip (List.of_mem_zip ha).1).1

/-- Every recognised recursor is a recursor record of the block. -/
theorem blockParts?_rec_info {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : blockParts? nP block = some p₀) {rc : Ix.Kernel.RecShape md} (hrc : rc ∈ p₀.recs) :
    ∃ mI rP rules, ConstantInfo.recInfo rc.cvR mI rP rules ∈ block := by
  obtain ⟨cvTs, cs, rs, hs, hrecs⟩ := blockShape?_recs (blockParts?_shape h)
  rw [hrecs] at hrc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrc
  exact ⟨r.2.1, r.2.2.1, r.2.2.2, blockSplit_rec_mem hs r hr⟩

/-- Every recognised constructor is a constructor record of the block. -/
theorem blockParts?_ctor_mem {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : blockParts? nP block = some p₀) {c : ConstantVal md × Nat} (hc : c ∈ p₀.allCtors) :
    ∃ nPc, ConstantInfo.ctorInfo c.1 nPc c.2 ∈ block := by
  obtain ⟨cvTs, cs, rs, nIdxs, lps, hs, -, hm⟩ := blockShape?_members (blockParts?_shape h)
  rw [BlockShape.allCtors, List.mem_flatten] at hc
  obtain ⟨g, hg, hcg⟩ := hc
  obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hg
  rw [hm] at hmem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
  have hcl := blockGroups_mem (List.of_mem_zip ha).2 hcg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcl
  exact ⟨x.2.1, blockSplit_ctor_mem hs x hx⟩

/-- Every type former of the block is a recognised member. -/
theorem blockParts?_former_mem {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : blockParts? nP block = some p₀) {n : Key md} (hn : n ∈ indFormerNames block) :
    n ∈ p₀.memberNames := by
  obtain ⟨cvTs, cs, rs, nIdxs, lps, hs, hc, hm⟩ := blockShape?_members (blockParts?_shape h)
  rw [blockSplit_formerNames hs] at hn
  obtain ⟨cv, hcv, rfl⟩ := List.mem_map.1 hn
  have hlenN := blockMemberCounts?_length hc
  have e2 : (cvTs.zip nIdxs).map Prod.fst = cvTs :=
    List.map_fst_zip (by simp [hlenN])
  have e1 : ((cvTs.zip nIdxs).zip (blockGroups (cvTs.map (·.name)) lps nP
      cvTs.length (cs.map fun c => (c.1, c.2.2)))).map Prod.fst = cvTs.zip nIdxs :=
    List.map_fst_zip (by simp [blockGroups_length, hlenN])
  have hcv' : cv ∈ ((((cvTs.zip nIdxs).zip (blockGroups (cvTs.map (·.name)) lps nP
      cvTs.length (cs.map fun c => (c.1, c.2.2)))).map Prod.fst).map Prod.fst) := by
    rw [e1, e2]; exact hcv
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hcv'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  show _ ∈ p₀.toBlockShape.members.map (·.cvT.name)
  rw [hm, List.mem_map]
  exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩

/-- The shape guard resolves every declared constructor type against the
environment and the block's type formers. -/
theorem indShapeOk_ctor_resolveBy {find? : Key md → Option (ConstantInfo md)}
    {block : List (ConstantInfo md)} (h : indShapeOk find? block = true)
    {cv : ConstantVal md} {nPc nF : Nat} (hc : ConstantInfo.ctorInfo cv nPc nF ∈ block) :
    cv.type.constsResolveBy (indShapeHas find? block) = true := by
  simp only [indShapeOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1 _ hc

/-- **Headline.** Every recognised constructor's raw declared type resolves in
any environment `E₁` that extends the lookup of `E` (the guard's environment)
and stores the block's members. -/
theorem blockParts?_raw_ctor_resolve {nP : Nat} {block : List (ConstantInfo md)}
    {p₀ : BlockParts md} {E : Env md} (h : blockParts? nP block = some p₀)
    (hshape : indShapeOk E.find? block = true) {E₁ : Env md}
    (hE : ∀ k, (E.find? k).isSome = true → (E₁.find? k).isSome = true)
    (hM : ∀ n ∈ p₀.memberNames, (E₁.find? n).isSome = true) :
    ∀ c ∈ p₀.allCtors, c.1.type.constsResolve E₁ = true := by
  intro c hc
  obtain ⟨nPc, hmem⟩ := blockParts?_ctor_mem h hc
  have hby := indShapeOk_ctor_resolveBy hshape hmem
  rw [Expr.constsResolve_iff_by]
  refine Expr.constsResolveBy_mono (fun k hk => ?_) hby
  simp only [indShapeHas, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact hE k hk
  · exact hM k (blockParts?_former_mem h (List.contains_iff_mem.mp hk))

end Ix.Kernel.Semantics
