module

public import IxCK.Kernel.Verify.Cached.RecErasure
public import IxCK.Kernel.Verify.Inductives.StoredRecsInv
public import IxCK.Kernel.Verify.Inductives.BlockInv
import IxCK.Kernel.Verify.Inductives.StructWF

public section

/-!
# Stored recursors at the positions the installer checks

The recursor at position `j` is checked against the generated major at that
position. Rule `k` keeps the declared field count and the annotation of the
declared right-hand side. Its declared constructor key must match the
major's kth constructor before the installer stamps the firing data.
-/

namespace Ix.Kernel

variable {md : Mode} {find? : Key md → Option (ConstantInfo md)}
  {p : BlockShape md} {rd : ClassRead md} {lets : Bool} {i : Nat}
  {s : ConstantVal md × Nat × Nat × List (RecRule md)}
  {g x : ConstantVal md × TargetMajor md × List (Expr md)}

/-- The exact comparison and both alignments of a successful stored recursor.
The caller supplies the actual let policy and absolute recursor index. -/
structure StoredRecFidelity (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (lets : Bool) (i : Nat)
    (s : ConstantVal md × Nat × Nat × List (RecRule md))
    (g x : ConstantVal md × TargetMajor md × List (Expr md)) : Prop where
  checked : checkStoredRec (m := CheckM md) find? p rd lets i s g = .ok x
  name : x.1.name = s.1.name
  levels : x.1.levelParams = s.1.levelParams
  major : x.2.1 = g.2.1
  compared : ∃ sh, storedRecShape p rd i g.2.1 = some sh ∧
    Semantics.leanRecEq find? g.1.levelParams { sh with lets } g.1.type g.2.2 s.1.type
      (s.2.2.2.map (·.rhs)) = .ok (x.1.type, x.2.2)
  type : AnnotOf s.1.type x.1.type
  rhs : Semantics.Forall₂ AnnotOf (s.2.2.2.map (·.rhs)) x.2.2
  numGenerated : s.2.2.2.length = g.2.2.length
  numCtors : s.2.2.2.length = x.2.1.ctors.length
  numBuilt : s.2.2.2.length = x.2.2.length
  ruleHeaders : (s.2.2.2.zip x.2.1.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2) = true

theorem checkStoredRec_fidelity
    (h : checkStoredRec (m := CheckM md) find? p rd lets i s g = .ok x) :
    StoredRecFidelity find? p rd lets i s g x := by
  obtain ⟨cvS, mI, rP, rs⟩ := s
  obtain ⟨cvG, M, gs⟩ := g
  have checked := h
  have hk := checkStoredRec_kShape h
  have accepted := checkStoredRec_inv h
  have hn : (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) = true :=
    by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨accepted.1, accepted.2.1⟩
  unfold checkStoredRec at h
  dsimp only at h hk
  simp only [hn, ↓reduceIte] at h
  by_cases hc : (rs.length == gs.length && rs.length == M.ctors.length &&
      (rs.zip M.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)) = true
  case neg =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hc, hk, ↓reduceIte] at h
  cases hsh : storedRecShape p rd i M with
  | none => simp only [hsh] at h; exact nomatch h
  | some sh =>
    simp only [hsh] at h
    split at h
    · rename_i ty xs he
      have hx : x = ({ cvG with type := ty }, M, xs) := by
        repeat' split at h
        all_goals cases h <;> rfl
      subst x
      simp only [Bool.and_eq_true, beq_iff_eq] at hn hc
      obtain ⟨ht, hr⟩ := Semantics.leanRecEq_annotOf he
      have hl : (rs.map (·.rhs)).length = xs.length := Semantics.forall₂_length hr
      exact ⟨checked, hn.1.symm, hn.2.symm, rfl, ⟨sh, hsh, he⟩, ht, hr,
        hc.1.1, hc.1.2, by simpa using hl, hc.2⟩
    all_goals exact nomatch h

/-- The rule determined by a checked major, one constructor and one built RHS.
An outside major replaces the plain firing test and cannot carry K. -/
@[expose] def targetRuleAt (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (c : ConstantVal md × Nat)
    (rhs : Expr md) : RecRule md :=
  { ctor := c.1.name, nfields := c.2, ctorParams := M.nPc, rhs, paramsBlind := true
    eta := recRuleEtaOf f cv.name c.1.name
    k := if M.member.isNone then false else recRuleKOf f c.1.name
    fire := if M.member.isNone then auxRuleFireR res cv mI rP M.nPc
      else if Expr.recRulePlain cv.type mI rP M.nPc c.1.levelParams then .plain else .inert }

/-- Stamping and marking outside rules preserve constructor order. -/
theorem tgtStoredRules_eq_zipWith (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (xs : List (Expr md)) :
    tgtStoredRules f res cv mI rP M xs =
      M.ctors.zipWith (targetRuleAt f res cv mI rP M) xs := by
  unfold tgtStoredRules
  generalize M.ctors = cs
  induction cs generalizing xs with
  | nil => cases M.member <;> simp [sumRules]
  | cons c cs ih =>
    cases xs with
    | nil => cases M.member <;> simp [sumRules]
    | cons x xs =>
      cases hm : M.member <;> simpa only [hm, sumRules, List.map_cons, List.zipWith_cons_cons,
        targetRuleAt, recRuleBits, Option.isNone_none, Option.isNone_some, ↓reduceIte,
        Bool.false_eq_true, List.cons.injEq, true_and] using ih xs

private theorem annotOf_at {ds xs : List (Expr md)} (h : Semantics.Forall₂ AnnotOf ds xs)
    {k : Nat} {d : Expr md} (hd : ds[k]? = some d) :
    ∃ x, xs[k]? = some x ∧ AnnotOf d x := by
  induction h generalizing k with
  | nil => simp at hd
  | cons h₁ _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst d
      exact ⟨_, rfl, h₁⟩
    | succ k => exact ih hd

theorem StoredRecFidelity.ruleCount (h : StoredRecFidelity find? p rd lets i s g x)
    (res : Expr md → Bool) :
    (tgtStoredRules find? res x.1 (p.majorIdxAt i) (p.rulePrefixAt i) x.2.1 x.2.2).length =
      s.2.2.2.length := by
  rw [tgtStoredRules_eq_zipWith, List.length_zipWith, ← h.numCtors, ← h.numBuilt, Nat.min_self]

/-- Every declared rule has a built rule at its own position, including
its constructor key, field count and the annotations of its RHS. -/
theorem StoredRecFidelity.ruleAt (h : StoredRecFidelity find? p rd lets i s g x)
    (res : Expr md → Bool) {k : Nat} {r : RecRule md} (hr : s.2.2.2[k]? = some r) :
    ∃ c rhs, x.2.1.ctors[k]? = some c ∧ x.2.2[k]? = some rhs ∧
      r.ctor = c.1.name ∧ r.nfields = c.2 ∧ AnnotOf r.rhs rhs ∧
      (tgtStoredRules find? res x.1 (p.majorIdxAt i) (p.rulePrefixAt i) x.2.1 x.2.2)[k]? =
        some (targetRuleAt find? res x.1 (p.majorIdxAt i) (p.rulePrefixAt i) x.2.1 c rhs) := by
  have hk : k < x.2.1.ctors.length := h.numCtors ▸ (List.getElem?_eq_some_iff.mp hr).1
  let c := x.2.1.ctors[k]
  have hc : x.2.1.ctors[k]? = some c := List.getElem?_eq_getElem hk
  obtain ⟨rhs, hx, ha⟩ := annotOf_at h.rhs (k := k) (d := r.rhs) (by simp [hr])
  have hzip : (s.2.2.2.zip x.2.1.ctors)[k]? = some (r, c) :=
    List.getElem?_zip_eq_some.mpr ⟨hr, hc⟩
  have header := List.all_eq_true.mp h.ruleHeaders _ (List.mem_of_getElem? hzip)
  simp only [Bool.and_eq_true, beq_iff_eq] at header
  refine ⟨c, rhs, hc, hx, header.1, header.2, ha, ?_⟩
  rw [tgtStoredRules_eq_zipWith]
  exact List.getElem?_zipWith_eq_some.mpr ⟨c, rhs, hc, hx, rfl⟩


/-- The loop advances the recursor index once per pair, keeping the
lookup and the let policy fixed across all recursive calls. -/
theorem checkStoredRecsFrom_at
    {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
    {gs xs : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkStoredRecsFrom (m := CheckM md) find? p rd lets i rs gs = .ok xs)
    {j : Nat} (hs : rs[j]? = some s) :
    ∃ g x, gs[j]? = some g ∧ xs[j]? = some x ∧ StoredRecFidelity find? p rd lets (i+j) s g x := by
  induction rs generalizing i gs xs j with
  | nil => simp at hs
  | cons r rs ih =>
    cases gs with
    | nil => exact nomatch h
    | cons g gs =>
      unfold checkStoredRecsFrom at h
      obtain ⟨x, hx, h⟩ := exceptBind_ok h
      obtain ⟨tail, ht, h⟩ := exceptBind_ok h
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
        subst s
        exact ⟨g, x, rfl, rfl, checkStoredRec_fidelity hx⟩
      | succ j =>
        obtain ⟨g', x', hg', hx', rec⟩ := ih ht (j := j) hs
        exact ⟨g', x', hg', hx', by rwa [Nat.add_assoc, Nat.add_comm 1 j] at rec⟩

theorem checkStoredRecs_fidelity {block : List (ConstantInfo md)}
    {gs xs : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkStoredRecs (m := CheckM md) find? p rd block gs = .ok xs) :
    ∃ ts cs rs, blockSplit block = some (ts, cs, rs) ∧ rs.length = gs.length ∧
      xs.length = gs.length ∧
      ∀ j s, rs[j]? = some s → ∃ g x, gs[j]? = some g ∧ xs[j]? = some x ∧
        StoredRecFidelity find? p rd (blockHasLet p) j s g x := by
  unfold checkStoredRecs at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
    obtain ⟨ts, cs, rs⟩ := sp
    simp only [hsp] at h
    obtain ⟨h₁, h₂, -⟩ := checkStoredRecsFrom_inv h
    refine ⟨ts, cs, rs, rfl, h₁, h₂, fun j s hs => ?_⟩
    simpa only [Nat.zero_add] using checkStoredRecsFrom_at h hs

private theorem consBlockRecsT_keep (f : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (p : BlockShape md) (i : Nat)
    (xs : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md)
    {c : ConstantInfo md} (hc : c ∈ env.consts) :
    c ∈ (consBlockRecsT f res p i xs env).consts := by
  induction xs generalizing i env with
  | nil => exact hc
  | cons t xs ih =>
    obtain ⟨cv, M, rhss⟩ := t
    rw [consBlockRecsT]
    exact ih _ _ (List.mem_cons_of_mem _ hc)

private theorem consBlockRecsT_at (f : Key md → Option (ConstantInfo md))
    (res : Expr md → Bool) (p : BlockShape md) (i : Nat)
    {xs : List (ConstantVal md × TargetMajor md × List (Expr md))} (env : Env md)
    {j : Nat} (hx : xs[j]? = some x) :
    .recInfo x.1 (p.majorIdxAt (i+j)) (p.rulePrefixAt (i+j))
      (tgtStoredRules f res x.1 (p.majorIdxAt (i+j)) (p.rulePrefixAt (i+j)) x.2.1 x.2.2)
      ∈ (consBlockRecsT f res p i xs env).consts := by
  induction xs generalizing i env j with
  | nil => simp at hx
  | cons t xs ih =>
    obtain ⟨cv, M, rhss⟩ := t
    rw [consBlockRecsT]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst x
      exact consBlockRecsT_keep _ _ _ _ _ _ List.mem_cons_self
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ih _ _ (j := j) hx

private theorem checkBlockTables_keep
    {entries : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
    {env env' : Env md} {c : ConstantInfo md}
    (h : checkBlockTables (m := CheckM md) p entries env = .ok env') (hc : c ∈ env.consts) :
    c ∈ env'.consts := by
  induction entries generalizing env with
  | nil => cases h; exact hc
  | cons t entries ih =>
    obtain ⟨ms, cs, sorts, u⟩ := t
    unfold checkBlockTables at h
    obtain ⟨e, he, h⟩ := exceptBind_ok h
    apply ih h
    split at he
    · split at he
      · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv he
        exact List.mem_cons_of_mem _ hc
      · cases he; exact hc
    · cases he; exact hc


/-- In an accepted block tail, every declared recursor has its own
generated and installed slots. Its final rule list fires and can be read
positionally with `StoredRecFidelity.ruleAt`. -/
theorem checkBlockTail_recursors {mode : CheckMode} {F : Nat}
    {q : BlockPass md (Env md)} {block : List (ConstantInfo md)} {env : Env md}
    (h : checkBlockTail (m := CheckM md) (fueledOps mode F) block q = .ok env) :
    let e := consBlockCtors q.p.nP q.ctorsAs q.env₁
    let p := q.p.toBlockShape
    ∃ ts cs rs gs xs, blockSplit block = some (ts, cs, rs) ∧
      checkBlockRec (fueledOps mode F) e q.p (blockNestedBit p q.kinds) q.params q.tbl.toList
        q.rd q.cls block q.cvTas = .ok gs ∧
      checkStoredRecs (m := CheckM md) e.find? p q.rd block gs = .ok xs ∧
      rs.length = gs.length ∧ xs.length = gs.length ∧
      ∀ j s, rs[j]? = some s → ∃ g x, gs[j]? = some g ∧ xs[j]? = some x ∧
        StoredRecFidelity e.find? p q.rd (blockHasLet p) j s g x ∧
        let rules := tgtStoredRules e.find? (·.constsResolve e) x.1
          (p.majorIdxAt j) (p.rulePrefixAt j) x.2.1 x.2.2
        .recInfo x.1 (p.majorIdxAt j) (p.rulePrefixAt j) rules ∈ env.consts ∧
        ∀ r ∈ rules, r.fire ≠ .inert := by
  intro e p
  obtain ⟨_, gs, xs, _, hg, hx, fire, tables⟩ := checkBlockTail_inv h
  obtain ⟨ts, cs, rs, split, h₁, h₂, atSlot⟩ := checkStoredRecs_fidelity hx
  refine ⟨ts, cs, rs, gs, xs, split, hg, hx, h₁, h₂, fun j s hs => ?_⟩
  obtain ⟨g, x, hgj, hxj, slot⟩ := atSlot j s hs
  refine ⟨g, x, hgj, hxj, slot, checkBlockTables_keep tables ?_, fire j x hxj⟩
  simpa only [Nat.zero_add] using
    consBlockRecsT_at e.find? (·.constsResolve e) p 0 e hxj

end Ix.Kernel
