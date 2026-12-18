module

public import IxCK.Kernel.Verify.Rename.Native4
public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Verify.CheckerF
public import IxCK.Kernel.Checker

@[expose] public section

/-!
# What the uniform inductive installer installs

`checkBlock` extends the environment only by constants named by the block's
members, constructors and stream recursors, and by the members' projection
tables: each new name fresh in the old environment, no two alike. The
statements are unfolded (`∃ new, e.consts = new ++ env.consts ∧ …`), the
growth predicate `Grows Q env e` of `Rename/Installs.lean` spelled out.
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

namespace RenPost

variable {md : Mode}

/-! ## Run postconditions and growth (local copies) -/

/-- A postcondition of a run: every success satisfies `P`. -/
def ExPost {ε α : Type} (x : Except ε α) (P : α → Prop) : Prop := ∀ a, x = .ok a → P a

section ExPostLemmas

variable {ε α β : Type} {P : β → Prop}

@[simp] theorem post_bind {x : Except ε α} {k : α → Except ε β} :
    ExPost (x >>= k) P ↔ ExPost x (fun a => ExPost (k a) P) := by
  constructor
  · intro h a ha b hb
    exact h b (by rw [ha]; exact hb)
  · intro h b hb
    cases hx : x with
    | error e => rw [hx] at hb; exact nomatch hb
    | ok a => rw [hx] at hb; exact h a hx b hb

@[simp] theorem post_pure {b : β} : ExPost (pure b : Except ε β) P ↔ P b :=
  ⟨fun h => h b rfl, fun h _ ha => by cases ha; exact h⟩

@[simp] theorem post_throw {e : ε} : ExPost (throw e : Except ε β) P ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩

@[simp] theorem post_ite {c : Prop} [Decidable c] {x y : Except ε β} :
    ExPost (if c then x else y) P ↔ (c → ExPost x P) ∧ (¬c → ExPost y P) := by
  by_cases h : c <;> simp [h]

@[simp] theorem post_map {g : α → β} {x : Except ε α} :
    ExPost (g <$> x) P ↔ ExPost x (fun a => P (g a)) := by
  constructor
  · intro h a ha
    exact h (g a) (by rw [ha]; rfl)
  · intro h b hb
    cases hx : x with
    | error e => rw [hx] at hb; exact nomatch hb
    | ok a => rw [hx] at hb; cases hb; exact h a hx

@[simp] theorem post_ok {b : β} : ExPost (.ok b : Except ε β) P ↔ P b :=
  ⟨fun h => h b rfl, fun h _ ha => by cases ha; exact h⟩

@[simp] theorem post_error {e : ε} : ExPost (.error e : Except ε β) P ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩

@[simp] theorem post_true {x : Except ε β} : ExPost x (fun _ => True) ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ => trivial⟩

theorem of_forall {x : Except ε β} (h : ∀ b, P b) : ExPost x P := fun b _ => h b

theorem mono {Q : β → Prop} {x : Except ε β} (hPQ : ∀ b, P b → Q b) (h : ExPost x P) :
    ExPost x Q :=
  fun b hb => hPQ b (h b hb)

end ExPostLemmas

/-- Growth: `env'` is `env` with fresh, pairwise distinct `Q`-named constants in front. -/
def Grows (Q : Key md → Prop) (env env' : Env md) : Prop :=
  ∃ new : List (ConstantInfo md), env'.consts = new ++ env.consts ∧
    (∀ c ∈ new, Q c.name ∧ env.find? c.name = none) ∧ (new.map (·.name)).Nodup

theorem Grows.refl (Q : Key md → Prop) (env : Env md) : Grows Q env env :=
  ⟨[], rfl, (fun _ h => nomatch h), List.nodup_nil⟩

theorem find?_none_of_append {new : List (ConstantInfo md)} {env : Env md} {k : Key md}
    (h : (⟨new ++ env.consts⟩ : Env md).find? k = none) : env.find? k = none := by
  simp only [Env.find?, List.find?_append, Option.or_eq_none_iff] at h
  exact h.2

theorem find?_none_ne {env : Env md} {k : Key md} (h : env.find? k = none)
    {c : ConstantInfo md} (hc : c ∈ env.consts) : c.name ≠ k := by
  intro he
  unfold Env.find? at h
  exact (List.find?_eq_none.mp h) c hc (beq_iff_eq.mpr he)

theorem find?_cons_ne {env : Env md} {c : ConstantInfo md} {k : Key md} (h : c.name ≠ k) :
    (⟨c :: env.consts⟩ : Env md).find? k = env.find? k := by
  simp [Env.find?, List.find?_cons, h]

theorem Grows.trans {Q : Key md → Prop} {e₁ e₂ e₃ : Env md} (h₁ : Grows Q e₁ e₂)
    (h₂ : Grows Q e₂ e₃) : Grows Q e₁ e₃ := by
  obtain ⟨n₁, h₁, q₁, d₁⟩ := h₁
  obtain ⟨n₂, h₂, q₂, d₂⟩ := h₂
  refine ⟨n₂ ++ n₁, by rw [h₂, h₁, List.append_assoc], fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · refine ⟨(q₂ c hc).1, ?_⟩
      have h := (q₂ c hc).2
      obtain ⟨cs₂⟩ := e₂
      simp only at h₁
      subst h₁
      exact find?_none_of_append h
    · exact q₁ c hc
  · rw [List.map_append, List.nodup_append]
    refine ⟨d₂, d₁, fun a ha b hb hab => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hb
    have hmem : c' ∈ e₂.consts := by rw [h₁]; exact List.mem_append_left _ hc'
    exact find?_none_ne (q₂ c hc).2 hmem hab.symm

theorem Grows.push {Q : Key md → Prop} {env : Env md} {c : ConstantInfo md} (hc : Q c.name)
    (hf : env.find? c.name = none) : Grows Q env ⟨c :: env.consts⟩ :=
  ⟨[c], rfl, (fun c' h => by rcases List.mem_singleton.mp h with rfl; exact ⟨hc, hf⟩),
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem grows_pre {ε : Type} {Q : Key md → Prop} {e₀ e₁ : Env md} {x : Except ε (Env md)}
    (hg : Grows Q e₀ e₁) (h : ExPost x (Grows Q e₁)) : ExPost x (Grows Q e₀) :=
  mono (fun _ he => hg.trans he) h

/-! ## Constant checks -/

section Checks

variable {ops : (CheckerOps md) (CheckM md)}

theorem checkConstantVal_post (env : Env md) (cv : ConstantVal md) :
    ExPost (checkConstantVal ops env cv)
      (fun cv' => cv'.name = cv.name ∧ env.find? cv.name = none) := by
  unfold checkConstantVal
  by_cases hf : (env.find? cv.name).isSome = true
  · simp [hf]
  · have hn : env.find? cv.name = none := by simpa using hf
    simp [hn]

theorem checkConstantValF_post (fe : FEnv md) (cv : ConstantVal md) :
    ExPost (checkConstantValF ops fe cv)
      (fun cv' => cv'.name = cv.name ∧ fe.find? cv.name = none) := by
  unfold checkConstantValF
  by_cases hf : (fe.find? cv.name).isSome = true
  · simp [hf]
  · have hn : fe.find? cv.name = none := by simpa using hf
    simp [hn]

theorem checkSumTele_post (env : Env md) (cv : ConstantVal md) (n : Nat) (cvTa₀ : ConstantVal md)
    (h₀ : cvTa₀.name = cv.name) :
    ExPost (checkSumTele ops env cv n cvTa₀) (fun r => r.1.name = cv.name) := by
  unfold checkSumTele
  split
  · simp [h₀]
  · simp [checkConstantVal]

theorem checkStructProjTable_post (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    ExPost (checkStructProjTable T C lps nP nF resSort guards off cvCa env : CheckM md (Env md))
      (fun e => ∃ tbl : ProjTable md, tbl.structName = T ∧ e = ⟨.projInfo tbl :: env.consts⟩ ∧
        env.find? (projTableName T) = none) := by
  simp (config := { contextual := true }) [checkStructProjTable]

/-! ## Conses -/

theorem consSumCtors_grows {Q : Key md → Prop} (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (env : Env md),
      (∀ c ∈ cs, Q c.1.name ∧ env.find? c.1.name = none) → (cs.map (·.1.name)).Nodup →
      Grows Q env (consSumCtors nP cs env)
  | [], env, _, _ => Grows.refl Q env
  | c :: cs, env, h, hnd => by
    simp only [consSumCtors]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine (Grows.push (c := .ctorInfo c.1 nP c.2) (h c List.mem_cons_self).1
      (h c List.mem_cons_self).2).trans (consSumCtors_grows nP cs _ (fun c' hc' => ?_) hnd.2)
    refine ⟨(h c' (List.mem_cons_of_mem _ hc')).1, ?_⟩
    rw [find?_cons_ne]
    · exact (h c' (List.mem_cons_of_mem _ hc')).2
    · intro he
      exact hnd.1 ⟨c', hc', he.symm⟩

theorem consSumCtors_append (nP : Nat) :
    ∀ (a b : List (ConstantVal md × Nat)) (env : Env md),
      consSumCtors nP (a ++ b) env = consSumCtors nP b (consSumCtors nP a env)
  | [], _, _ => rfl
  | _ :: a, b, _ => by
    rw [List.cons_append]
    exact consSumCtors_append nP a b _

theorem consBlockCtors_eq (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (env : Env md),
      consBlockCtors nP css env = consSumCtors nP css.flatten env
  | [], _ => rfl
  | cs :: css, env => by
    rw [List.flatten_cons, consSumCtors_append]
    exact consBlockCtors_eq nP css _

theorem consBlockInds_grows {Q : Key md → Prop} (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvs : List (ConstantVal md)) (i : Nat) (env : Env md),
      (∀ cv ∈ cvs, Q cv.name ∧ env.find? cv.name = none) → (cvs.map (·.name)).Nodup →
      Grows Q env (consBlockInds p₁ isRec cvs i env)
  | [], _, env, _, _ => Grows.refl Q env
  | cv :: cvs, i, env, h, hnd => by
    simp only [consBlockInds]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine (Grows.push (c := .indInfo cv (blockCapsAt p₁ i isRec)) (h cv List.mem_cons_self).1
      (h cv List.mem_cons_self).2).trans
      (consBlockInds_grows p₁ isRec cvs (i + 1) _ (fun c' hc' => ?_) hnd.2)
    refine ⟨(h c' (List.mem_cons_of_mem _ hc')).1, ?_⟩
    rw [find?_cons_ne]
    · exact (h c' (List.mem_cons_of_mem _ hc')).2
    · intro he
      exact hnd.1 ⟨c', hc', he.symm⟩

theorem consBlockRecsT_grows {Q : Key md → Prop} (find? : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (p : BlockShape md) :
    ∀ (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (i : Nat) (env : Env md),
      (∀ x ∈ out, Q x.1.name ∧ env.find? x.1.name = none) → (out.map (·.1.name)).Nodup →
      Grows Q env (consBlockRecsT find? res p i out env)
  | [], _, env, _, _ => Grows.refl Q env
  | (cv, M, rhss) :: out, i, env, h, hnd => by
    simp only [consBlockRecsT]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine (Grows.push (c := .recInfo cv (p.majorIdxAt i) (p.rulePrefixAt i)
      (tgtStoredRules find? res cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss))
      (h _ List.mem_cons_self).1 (h _ List.mem_cons_self).2).trans
      (consBlockRecsT_grows find? res p out (i + 1) _ (fun c' hc' => ?_) hnd.2)
    refine ⟨(h c' (List.mem_cons_of_mem _ hc')).1, ?_⟩
    rw [find?_cons_ne]
    · exact (h c' (List.mem_cons_of_mem _ hc')).2
    · intro he
      exact hnd.1 ⟨c', hc', he.symm⟩

theorem zip_map_fst {α β γ : Type} (f : α → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length ≤ l₂.length →
      (l₁.zip l₂).map (fun x => f x.1) = l₁.map f
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.length_cons] at h ⊢
    rw [zip_map_fst f l₁ l₂ (by omega)]

/-! ## Stage 1: formers -/

theorem checkBlockTele_post (env : Env md) (nP : Nat) (ms : MemberShape md) :
    ExPost (checkBlockTele ops env nP ms)
      (fun r => r.1.name = ms.cvT.name ∧ env.find? r.1.name = none) := by
  unfold checkBlockTele
  rw [post_bind]
  refine mono (fun cvTa₀ h₀ => ?_) (checkConstantVal_post env ms.cvT)
  rw [post_bind]
  refine mono (fun r h₁ => ?_) (checkSumTele_post env ms.cvT _ cvTa₀ h₀.1)
  obtain ⟨cvTa, s⟩ := r
  try dsimp only at h₁ ⊢
  rw [post_bind]
  refine of_forall fun x => ?_
  obtain ⟨_, tbody⟩ := x
  try dsimp only
  simp [h₁, h₀.2]

theorem checkBlockTeles_post (env : Env md) (nP : Nat) :
    ∀ l : List (MemberShape md), ExPost (checkBlockTeles ops env nP l)
      (fun rs => rs.map (·.1.name) = l.map (·.cvT.name) ∧ ∀ r ∈ rs, env.find? r.1.name = none)
  | [] => by simp [checkBlockTeles]
  | ms :: rest => by
    simp only [checkBlockTeles]
    rw [post_bind]
    refine mono (fun r h₀ => ?_) (checkBlockTele_post env nP ms)
    rw [post_bind]
    refine mono (fun rs h₁ => ?_) (checkBlockTeles_post env nP rest)
    rw [post_pure]
    refine ⟨by simp only [List.map_cons, h₀.1, h₁.1], fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h₀.2
    · exact h₁.2 r' hr'

theorem checkBlockInds_post {Q : Key md → Prop} (env : Env md) (p : BlockParts md)
    (isRec : Bool) (hT : ∀ k ∈ p.memberNames, Q k) (hnd : p.memberNames.Nodup) :
    ExPost (checkBlockInds ops env p isRec) (fun r => Grows Q env r.1 ∧
      r.2.1.map (·.name) = p.memberNames ∧ ∃ s, r.2.2 = p.toBlockShape.withSort s) := by
  unfold checkBlockInds
  split
  · simp
  · rename_i ms0 rest hm
    rw [post_bind]
    refine mono (fun r h₀ => ?_) (checkBlockTele_post env p.nP ms0)
    obtain ⟨cvTa0, s0⟩ := r
    try dsimp only at h₀ ⊢
    rw [post_bind]
    refine mono (fun cvs h₁ => ?_) (checkBlockTeles_post env p.nP rest)
    rw [post_bind]
    refine of_forall fun _ => ?_
    try dsimp only
    rw [post_pure]
    have hnames : (cvTa0 :: cvs.map (·.1)).map (·.name) = p.memberNames := by
      rw [List.map_cons, List.map_map, BlockShape.memberNames, hm, List.map_cons, h₀.1]
      exact congrArg _ h₁.1
    have hmem : ∀ cv ∈ cvTa0 :: cvs.map (·.1), cv.name ∈ p.memberNames := by
      intro cv hcv
      rw [← hnames]
      exact List.mem_map_of_mem hcv
    refine ⟨consBlockInds_grows _ _ _ 0 env (fun cv hcv => ⟨hT _ (hmem cv hcv), ?_⟩)
      (by rw [hnames]; exact hnd), hnames, s0, rfl⟩
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact h₀.2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcv
      exact h₁.2 r hr

/-! ## Stage 1b: constructors -/

theorem checkBlockCtor_post (env₀ env₁ : Env md) (p : BlockShape md) (ms : MemberShape md)
    (cvTa cvC : ConstantVal md) (nF : Nat) :
    ExPost (checkBlockCtor ops env₀ env₁ p ms cvTa cvC nF)
      (fun r => r.1.name = cvC.name ∧ env₁.find? cvC.name = none) := by
  unfold checkBlockCtor
  rw [post_bind]
  refine mono (fun cvCa h₀ => ?_) (checkConstantVal_post env₁ cvC)
  rw [post_bind]
  refine of_forall fun x => ?_
  obtain ⟨_, cbody⟩ := x
  try dsimp only
  simp [h₀]

theorem checkBlockMemberCtors_post (env₀ env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat), ExPost (checkBlockMemberCtors ops env₀ env₁ p ms cvTa cs)
      (fun r => r.1.map (·.1.name) = cs.map (·.1.name) ∧ ∀ c ∈ r.1, env₁.find? c.1.name = none)
  | [] => by simp [checkBlockMemberCtors]
  | c :: cs => by
    simp only [checkBlockMemberCtors]
    rw [post_bind]
    refine mono (fun r h₁ => ?_) (checkBlockCtor_post env₀ env₁ p ms cvTa c.1 c.2)
    obtain ⟨cvCa, sorts, sub⟩ := r
    try dsimp only at h₁ ⊢
    rw [post_bind]
    refine mono (fun r h₂ => ?_) (checkBlockMemberCtors_post env₀ env₁ p ms cvTa cs)
    obtain ⟨rest, srest, subRest⟩ := r
    try dsimp only at h₂ ⊢
    rw [post_pure]
    refine ⟨by simp only [List.map_cons, h₁.1, h₂.1], fun c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · show env₁.find? cvCa.name = none
      rw [h₁.1]
      exact h₁.2
    · exact h₂.2 c' hc'

theorem checkBlockCtors_post (env₀ env₁ : Env md) (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md), ExPost (checkBlockCtors ops env₀ env₁ p l)
      (fun r => r.1.flatten.map (·.1.name) = (l.map (·.1.ctors)).flatten.map (·.1.name) ∧
        ∀ c ∈ r.1.flatten, env₁.find? c.1.name = none)
  | [] => by simp [checkBlockCtors]
  | (ms, cvTa) :: rest => by
    simp only [checkBlockCtors]
    rw [post_bind]
    refine mono (fun r h₁ => ?_) (checkBlockMemberCtors_post env₀ env₁ p ms cvTa ms.ctors)
    obtain ⟨ctorsA, sortss, sub⟩ := r
    try dsimp only at h₁ ⊢
    rw [post_bind]
    refine mono (fun r h₂ => ?_) (checkBlockCtors_post env₀ env₁ p rest)
    obtain ⟨restC, restS, restSub⟩ := r
    try dsimp only at h₂ ⊢
    rw [post_pure]
    refine ⟨by simp only [List.flatten_cons, List.map_cons, List.map_append, h₁.1, h₂.1],
      fun c hc => ?_⟩
    simp only [List.flatten_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · exact h₁.2 c hc
    · exact h₂.2 c hc

/-! ## The pass -/

theorem checkBlockPass_post {Q : Key md → Prop} (env : Env md) (p₀ : BlockParts md)
    (isRec : Bool) (hT : ∀ k ∈ p₀.memberNames, Q k) (hnd : p₀.memberNames.Nodup) :
    ExPost (checkBlockPass ops env p₀ isRec) (fun q =>
      Grows Q env q.env₁ ∧ q.p.members = p₀.members ∧ q.p.recs = p₀.recs ∧
        q.ctorsAs.flatten.map (·.1.name) = p₀.allCtors.map (·.1.name) ∧
        ∀ c ∈ q.ctorsAs.flatten, q.env₁.find? c.1.name = none) := by
  unfold checkBlockPass
  rw [post_bind]
  refine mono (fun r h₁ => ?_) (checkBlockInds_post env p₀ isRec hT hnd)
  obtain ⟨env₁, cvTas, p₁⟩ := r
  obtain ⟨hg, hn, s, hp₁⟩ := h₁
  try dsimp only at hg hn hp₁ ⊢
  subst hp₁
  have hlen : p₀.members.length ≤ cvTas.length := by
    have h := congrArg List.length hn
    simp only [List.length_map, BlockShape.memberNames] at h
    omega
  rw [post_bind]
  refine mono (fun r h₂ => ?_) (checkBlockCtors_post env env₁ _ _)
  obtain ⟨ctorsAs, sortsss, sub⟩ := r
  try dsimp only at h₂ ⊢
  rw [post_bind]
  refine of_forall fun r => ?_
  obtain ⟨ctx, holes⟩ := r
  try dsimp only
  rw [post_bind]
  refine of_forall fun r => ?_
  obtain ⟨rd, Ms, auxList⟩ := r
  try dsimp only
  rw [post_bind]
  refine of_forall fun r => ?_
  obtain ⟨kinds, nfs, pos⟩ := r
  try dsimp only
  rw [post_bind]
  refine of_forall fun st => ?_
  rw [post_pure]
  refine ⟨hg, rfl, rfl, ?_, h₂.2⟩
  simp only [BlockParts.complete, BlockShape.withSort_members] at h₂
  show ctorsAs.flatten.map (·.1.name) = _
  rw [h₂.1, zip_map_fst (fun ms : MemberShape md => ms.ctors) p₀.members cvTas hlen]
  rfl

/-! ## The generated recursors -/

theorem targetRecPins_post (p : BlockShape md) (block : List (ConstantInfo md)) :
    ExPost (targetRecPins p block : CheckM md Unit)
      (fun _ => (p.recs.map (·.cvR.name)).Nodup) := by
  by_cases h : (p.recs.map (·.cvR.name)).Nodup
  · exact of_forall fun _ => h
  · unfold targetRecPins
    simp [h]

theorem classRecTyOk_post (fe : FEnv md) (g : ClassGen md) (k : Nat) (rc : RecShape md)
    (cvRi : ConstantVal md) (c : Nat) :
    ExPost (classRecTyOk ops fe g k rc cvRi c)
      (fun cvG => cvG.name = rc.cvR.name ∧ fe.find? rc.cvR.name = none) := by
  unfold classRecTyOk
  try dsimp only
  split
  · split
    · rw [post_bind]; refine of_forall fun gty => ?_
      rw [post_bind]
      refine mono (fun cvG h => ?_) (checkConstantValF_post fe { rc.cvR with type := gty })
      obtain ⟨h1, h2⟩ := h
      try dsimp only at h1 h2
      split
      · rw [post_bind]; refine of_forall fun _ => ?_
        simp [h1, h2]
      · simp
    · simp
  · simp

theorem classRecTysOk_post (fe : FEnv md) (g : ClassGen md) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      ExPost (classRecTysOk ops fe g k rcs cvs cs)
        (fun r => r.map (·.name) = rcs.map (·.cvR.name) ∧ ∀ rc ∈ rcs, fe.find? rc.cvR.name = none)
  | [], [], [] => by simp [classRecTysOk]
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    simp only [classRecTysOk]
    rw [post_bind]
    refine mono (fun x hx => ?_) (classRecTyOk_post fe g k rc cvRi c)
    rw [post_bind]
    refine mono (fun xs hxs => ?_) (classRecTysOk_post fe g k rcs cvs cs)
    rw [post_pure]
    refine ⟨by simp only [List.map_cons, hx.1, hxs.1], fun rc' hrc' => ?_⟩
    rcases List.mem_cons.mp hrc' with rfl | hrc'
    · exact hx.2
    · exact hxs.2 rc' hrc'
  | [], [], _ :: _ => by simp [classRecTysOk]
  | [], _ :: _, _ => by simp [classRecTysOk]
  | _ :: _, [], _ => by simp [classRecTysOk]
  | _ :: _, _ :: _, [] => by simp [classRecTysOk]

theorem classRecsRulesOk_post (w : StructWalkers md) (feT feR : FEnv md) (g : ClassGen md)
    (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      ExPost (classRecsRulesOk ops w feT feR g recOf pw cvs cs)
        (fun out => (out.map (·.1)).Sublist cvs)
  | cvG :: cvs, c :: cs => by
    simp only [classRecsRulesOk]
    rw [post_bind]; refine of_forall fun rhss => ?_
    rw [post_bind]
    refine mono (fun xs hxs => ?_) (classRecsRulesOk_post w feT feR g recOf pw cvs cs)
    rw [post_pure]
    exact List.Sublist.cons₂ cvG hxs
  | [], _ => by simp [classRecsRulesOk]
  | _ :: _, [] => by simp [classRecsRulesOk]

theorem genRecCheck_post (so : ShadowOps md (CheckM md)) (fe : FEnv md) (p : BlockShape md)
    (nestedBit singleCtorSub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    ExPost (genRecCheck so fe p nestedBit singleCtorSub params tbl rd Ms auxList cvTas block)
      (fun r => (∀ x ∈ r.1, x.1.name ∈ p.recs.map (·.cvR.name) ∧ fe.find? x.1.name = none) ∧
        (r.1.map (·.1.name)).Nodup) := by
  unfold genRecCheck
  try dsimp only
  rw [post_bind]
  refine mono (fun _ hnd => ?_) (targetRecPins_post p block)
  rw [post_bind]; refine of_forall fun cvRis => ?_
  split
  rotate_left
  · simp
  split
  rotate_left
  · simp
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_bind]; refine of_forall fun _ => ?_
  split
  rotate_left
  · simp
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_bind]
  refine mono (fun cvGs hG => ?_) (classRecTysOk_post (ops := so.opsAt fe) fe _ p.k p.recs cvRis
    rd.recCls)
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_bind]
  refine mono (fun out hout => ?_) (classRecsRulesOk_post _ _ _ _ _ _ cvGs rd.recCls)
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_pure]
  have hsub : (out.map (·.1.name)).Sublist (p.recs.map (·.cvR.name)) := by
    rw [← hG.1]
    have h := hout.map (fun cv : ConstantVal md => cv.name)
    rw [List.map_map] at h
    exact h
  refine ⟨fun x hx => ⟨hsub.subset (List.mem_map_of_mem hx), ?_⟩, hnd.sublist hsub⟩
  obtain ⟨rc, hrc, he⟩ := List.mem_map.mp (hsub.subset (List.mem_map_of_mem hx))
  rw [← he]
  exact hG.2 rc hrc

/-! ## Tables and the tail -/

theorem checkBlockTables_post {Q : Key md → Prop} (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      (env : Env md), (∀ x ∈ l, Q (projTableName x.1.cvT.name)) →
      ExPost (checkBlockTables p l env : CheckM md (Env md)) (Grows Q env)
  | [], env, _ => by simp [checkBlockTables, Grows.refl]
  | (ms, ctorsA, sortss) :: rest, env, h => by
    simp only [checkBlockTables]
    rw [post_bind]
    refine mono (fun e he => grows_pre he
      (checkBlockTables_post p rest e (fun x hx => h x (List.mem_cons_of_mem _ hx)))) ?_
    have hT : Q (projTableName ms.cvT.name) := h _ List.mem_cons_self
    split
    · split
      · refine mono (fun e he => ?_) (checkStructProjTable_post _ _ _ _ _ _ _ _ _ env)
        obtain ⟨tbl, htbl, rfl, hf⟩ := he
        have hn : (ConstantInfo.projInfo tbl).name = projTableName ms.cvT.name := by
          rw [show (ConstantInfo.projInfo tbl).name = projTableName tbl.structName from rfl, htbl]
        exact Grows.push (by rw [hn]; exact hT) (by rw [hn]; exact hf)
      · simp [Grows.refl]
    · simp [Grows.refl]

theorem checkBlockTail_post {Q : Key md → Prop} (block : List (ConstantInfo md))
    (q : BlockPass md (Env md))
    (hC : ∀ c ∈ q.ctorsAs.flatten, Q c.1.name ∧ q.env₁.find? c.1.name = none)
    (hCnd : (q.ctorsAs.flatten.map (·.1.name)).Nodup)
    (hR : ∀ rc ∈ q.p.recs, Q rc.cvR.name)
    (hPT : ∀ ms ∈ q.p.members, Q (projTableName ms.cvT.name)) :
    ExPost (checkBlockTail ops block q) (Grows Q q.env₁) := by
  unfold checkBlockTail checkBlockRec
  try dsimp only
  rw [post_bind]; refine of_forall fun _ => ?_
  rw [post_bind]
  refine mono (fun r hr => ?_) (genRecCheck_post _ _ _ _ _ _ _ _ _ _ _ _)
  obtain ⟨out, feR, cvRis⟩ := r
  try dsimp only at hr ⊢
  rw [post_bind]; refine of_forall fun _ => ?_
  have hg₂ : Grows Q q.env₁ (consBlockCtors q.p.nP q.ctorsAs q.env₁) := by
    rw [consBlockCtors_eq]
    exact consSumCtors_grows _ _ _ hC hCnd
  refine grows_pre (hg₂.trans (consBlockRecsT_grows _ _ _ out 0 _ (fun x hx => ⟨?_, ?_⟩) hr.2))
    (checkBlockTables_post _ _ _ ?_)
  · obtain ⟨rc, hrc, he⟩ := List.mem_map.mp (hr.1 x hx).1
    rw [← he]
    exact hR rc hrc
  · rw [← mkFEnv_find?]
    exact (hr.1 x hx).2
  · rintro ⟨ms, rest⟩ hx
    exact hPT ms (List.of_mem_zip hx).1

end Checks

end RenPost

/-! ## Deliverables -/

variable {md : Mode}

open RenPost in
/-- **What the uniform installer installs**: an accepted block extends the
environment by fresh, pairwise distinct constants named by its members,
constructors and stream recursors, or by its members' projection tables
(this is `ExPost (checkBlock ops env block p₀) (Grows Q env)`, unfolded). -/
theorem checkBlock_post {Q : Key md → Prop} {ops : (CheckerOps md) (CheckM md)} (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md)
    (hT : ∀ k ∈ p₀.memberNames, Q k) (hR : ∀ rc ∈ p₀.recs, Q rc.cvR.name)
    (hC : ∀ c ∈ p₀.allCtors, Q c.1.name) (hPT : ∀ k ∈ p₀.memberNames, Q (projTableName k)) :
    ∀ e, checkBlock ops env block p₀ = .ok e → ∃ new : List (ConstantInfo md),
      e.consts = new ++ env.consts ∧ (∀ c ∈ new, Q c.name ∧ env.find? c.name = none) ∧
        (new.map (·.name)).Nodup := by
  show ExPost (checkBlock ops env block p₀) (Grows Q env)
  unfold checkBlock
  try dsimp only
  split
  rotate_left
  · simp
  rename_i hnd'
  split
  rotate_left
  · simp
  rw [post_bind]
  refine mono (fun q hq => ?_) (checkBlockPass_post env p₀ _ hT hnd'.2)
  obtain ⟨hg, hm, hr, hn, hf⟩ := hq
  refine grows_pre hg (checkBlockTail_post block q (fun c hc => ⟨?_, hf c hc⟩)
    (by rw [hn]; exact hnd'.1) ?_ ?_)
  · have hmem : c.1.name ∈ p₀.allCtors.map (·.1.name) := by
      rw [← hn]
      exact List.mem_map_of_mem hc
    obtain ⟨c', hc', he⟩ := List.mem_map.mp hmem
    rw [← he]
    exact hC c' hc'
  · intro rc hrc
    exact hR rc (hr ▸ hrc)
  · intro ms hms
    have hms' : ms ∈ p₀.members := hm ▸ hms
    exact hPT _ (List.mem_map_of_mem (f := fun x : MemberShape md => x.cvT.name) hms')

open RenPost in
/-- The shapeless route never accepts. -/
theorem checkShapeless_post {ops : (CheckerOps md) (CheckM md)} (env : Env md)
    (block : List (ConstantInfo md)) (e : Env md) : checkShapeless ops env block ≠ .ok e := by
  have h : ExPost (checkShapeless ops env block) (fun _ => False) := by
    unfold checkShapeless
    rw [post_bind]
    exact of_forall fun _ => by simp
  exact h e

end Ix.Kernel
