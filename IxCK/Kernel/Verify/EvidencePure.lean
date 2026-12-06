module

public import IxCK.Kernel.Checker.EvidencePure
public import IxCK.Kernel.Verify.KeyTrie
public import IxCK.Kernel.Verify.EqFast

public section

/-!
# Soundness of `evidenceLocalTrie`

Proves `evidenceLocalTrie_sound`: whenever the pure `KeyTrie`-backed locality
check (`Ix.Kernel.evidenceLocalTrie`) returns `true`, the original `Std.HashSet`
locality check (`Ix.Kernel.evidenceLocal`) also returns `true`.
-/

namespace Ix.Kernel

/-! ## Syntactic constant-key membership -/

/-- Constant keys syntactically referenced by an expression (including implicit
literal support keys), matching `constKeysGo` and `exprKeysIn`. -/
def ExprKeyMem (k : Key md) : Expr md → Prop
  | .const n _ => k = n
  | .proj s _ x => k = s ∨ ExprKeyMem k x
  | .fvar _ t => ExprKeyMem k t
  | .app f a => ExprKeyMem k f ∨ ExprKeyMem k a
  | .lam t b _ => ExprKeyMem k t ∨ ExprKeyMem k b
  | .forallE t b _ => ExprKeyMem k t ∨ ExprKeyMem k b
  | .letE t v b _ => ExprKeyMem k t ∨ ExprKeyMem k v ∨ ExprKeyMem k b
  | .lit (.natVal _) => k ∈ litNatKeys
  | .lit (.strVal _) => k ∈ litStrKeys
  | .bvar _ | .sort _ => False

theorem exprNodes_pos : ∀ (e : Expr md), 1 ≤ exprNodes e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl 1
  | .fvar _ _ | .proj _ _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ => by
    simp only [exprNodes]; omega

private theorem allKeysIn_eq (cl : KeyTrie md Unit) :
    ∀ ks : List (Key md), allKeysIn cl ks = ks.all cl.contains
  | [] => rfl
  | k :: rest => by simp only [allKeysIn, List.all_cons, allKeysIn_eq cl rest]

private theorem allProofsIn_eq (cl : KeyTrie md Unit) (c : Key md) (annVal : Expr md) :
    ∀ proofs : List (Expr md),
      allProofsIn cl c annVal proofs =
        proofs.all (fun p => exprKeysIn cl (Expr.substConstAll c annVal p))
  | [] => rfl
  | p :: rest => by
    simp only [allProofsIn, exprSubstConstAllFO_eq, List.all_cons, allProofsIn_eq cl c annVal rest]

theorem exprKeysIn_sound {cl : KeyTrie md Unit} :
    ∀ {e : Expr md}, exprKeysIn cl e = true → ∀ {k : Key md}, ExprKeyMem k e →
      cl.contains k = true := by
  intro e
  induction e with
  | bvar _ => intro _ _ hk; exact nomatch hk
  | sort _ => intro _ _ hk; exact nomatch hk
  | const n _ =>
    intro h k hk
    simp only [ExprKeyMem] at hk
    subst hk
    exact h
  | proj s _ x ih =>
    intro h k hk
    simp only [exprKeysIn, Bool.and_eq_true] at h
    rcases hk with rfl | hk
    · exact h.1
    · exact ih h.2 hk
  | fvar _ t ih =>
    intro h k hk
    exact ih h hk
  | app f a ihf iha =>
    intro h k hk
    simp only [exprKeysIn, Bool.and_eq_true] at h
    rcases hk with hk | hk
    · exact ihf h.1 hk
    · exact iha h.2 hk
  | lam t b _ iht ihb =>
    intro h k hk
    simp only [exprKeysIn, Bool.and_eq_true] at h
    rcases hk with hk | hk
    · exact iht h.1 hk
    · exact ihb h.2 hk
  | forallE t b _ iht ihb =>
    intro h k hk
    simp only [exprKeysIn, Bool.and_eq_true] at h
    rcases hk with hk | hk
    · exact iht h.1 hk
    · exact ihb h.2 hk
  | letE t v b _ iht ihv ihb =>
    intro h k hk
    simp only [exprKeysIn, Bool.and_eq_true] at h
    rcases hk with hk | hk | hk
    · exact iht h.1.1 hk
    · exact ihv h.1.2 hk
    · exact ihb h.2 hk
  | lit l =>
    cases l with
    | natVal _ =>
      intro h k hk
      simp only [exprKeysIn, allKeysIn_eq] at h
      exact List.all_eq_true.mp h k hk
    | strVal _ =>
      intro h k hk
      simp only [exprKeysIn, allKeysIn_eq] at h
      exact List.all_eq_true.mp h k hk

/-! ## `constKeysGo` soundness, length bound, and completeness -/

private theorem keysAcc_add_mem_imp {acc : KeysAcc md} {k x : Key md}
    (h : x ∈ (acc.add k).2) : x = k ∨ x ∈ acc.2 := by
  unfold KeysAcc.add at h
  split at h
  · exact Or.inr h
  · exact List.mem_cons.mp h

private theorem keysAcc_foldl_mem_imp :
    ∀ (ks : List (Key md)) {acc : KeysAcc md} {x : Key md},
      x ∈ (ks.foldl KeysAcc.add acc).2 → x ∈ ks ∨ x ∈ acc.2
  | [], _, _, h => Or.inr h
  | k :: ks, acc, x, h => by
    simp only [List.foldl_cons] at h
    rcases keysAcc_foldl_mem_imp ks h with hks | hacc
    · exact Or.inl (List.mem_cons_of_mem k hks)
    · rcases keysAcc_add_mem_imp hacc with rfl | hacc'
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hacc'

theorem constKeysGo_sound :
    ∀ (n : Nat) (todo : List (Expr md)) (seen : Std.HashSet (Expr md)) (acc : KeysAcc md)
      {k : Key md},
      k ∈ (constKeysGo n todo seen acc).2 →
      k ∈ acc.2 ∨ ∃ e ∈ todo, ExprKeyMem k e
  | 0, _, _, _, _, h => Or.inl h
  | _ + 1, [], _, _, _, h => Or.inl h
  | n + 1, e :: todo, seen, acc, k, h => by
    simp only [constKeysGo] at h
    split at h
    · rcases constKeysGo_sound n todo seen acc h with hacc | ⟨x, hx, hmem⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨x, List.mem_cons_of_mem e hx, hmem⟩
    · cases e with
      | const m us =>
        rcases constKeysGo_sound n todo (seen.insert (.const m us)) (acc.add m) h with hacc | ⟨x, hx, hmem⟩
        · rcases keysAcc_add_mem_imp hacc with hkm | hacc'
          · rw [hkm]; exact Or.inr ⟨.const m us, List.mem_cons_self, rfl⟩
          · exact Or.inl hacc'
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hmem⟩
      | proj s i x =>
        rcases constKeysGo_sound n (x :: todo) (seen.insert (.proj s i x)) (acc.add s) h with hacc | ⟨y, hy, hmem⟩
        · rcases keysAcc_add_mem_imp hacc with hks | hacc'
          · rw [hks]; exact Or.inr ⟨.proj s i x, List.mem_cons_self, Or.inl rfl⟩
          · exact Or.inl hacc'
        · rcases List.mem_cons.mp hy with hyx | hy
          · rw [hyx] at hmem; exact Or.inr ⟨.proj s i x, List.mem_cons_self, Or.inr hmem⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | fvar idx t =>
        rcases constKeysGo_sound n (t :: todo) (seen.insert (.fvar idx t)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hy with hyt | hy
          · rw [hyt] at hmem; exact Or.inr ⟨.fvar idx t, List.mem_cons_self, hmem⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | app f a =>
        rcases constKeysGo_sound n (f :: a :: todo) (seen.insert (.app f a)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hy with hyf | hy
          · rw [hyf] at hmem; exact Or.inr ⟨.app f a, List.mem_cons_self, Or.inl hmem⟩
          · rcases List.mem_cons.mp hy with hya | hy
            · rw [hya] at hmem; exact Or.inr ⟨.app f a, List.mem_cons_self, Or.inr hmem⟩
            · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | lam t b m =>
        rcases constKeysGo_sound n (t :: b :: todo) (seen.insert (.lam t b m)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hy with hyt | hy
          · rw [hyt] at hmem; exact Or.inr ⟨.lam t b m, List.mem_cons_self, Or.inl hmem⟩
          · rcases List.mem_cons.mp hy with hyb | hy
            · rw [hyb] at hmem; exact Or.inr ⟨.lam t b m, List.mem_cons_self, Or.inr hmem⟩
            · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | forallE t b m =>
        rcases constKeysGo_sound n (t :: b :: todo) (seen.insert (.forallE t b m)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hy with hyt | hy
          · rw [hyt] at hmem; exact Or.inr ⟨.forallE t b m, List.mem_cons_self, Or.inl hmem⟩
          · rcases List.mem_cons.mp hy with hyb | hy
            · rw [hyb] at hmem; exact Or.inr ⟨.forallE t b m, List.mem_cons_self, Or.inr hmem⟩
            · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | letE t v b m =>
        rcases constKeysGo_sound n (t :: v :: b :: todo) (seen.insert (.letE t v b m)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hy with hyt | hy
          · rw [hyt] at hmem; exact Or.inr ⟨.letE t v b m, List.mem_cons_self, Or.inl hmem⟩
          · rcases List.mem_cons.mp hy with hyv | hy
            · rw [hyv] at hmem; exact Or.inr ⟨.letE t v b m, List.mem_cons_self, Or.inr (Or.inl hmem)⟩
            · rcases List.mem_cons.mp hy with hyb | hy
              · rw [hyb] at hmem; exact Or.inr ⟨.letE t v b m, List.mem_cons_self, Or.inr (Or.inr hmem)⟩
              · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | lit l =>
        cases l with
        | natVal nv =>
          rcases constKeysGo_sound n todo (seen.insert (.lit (.natVal nv)))
              (litNatKeys.foldl KeysAcc.add acc) h with hacc | ⟨y, hy, hmem⟩
          · rcases keysAcc_foldl_mem_imp litNatKeys hacc with hlit | hacc'
            · exact Or.inr ⟨.lit (.natVal nv), List.mem_cons_self, hlit⟩
            · exact Or.inl hacc'
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
        | strVal sv =>
          rcases constKeysGo_sound n todo (seen.insert (.lit (.strVal sv)))
              (litStrKeys.foldl KeysAcc.add acc) h with hacc | ⟨y, hy, hmem⟩
          · rcases keysAcc_foldl_mem_imp litStrKeys hacc with hlit | hacc'
            · exact Or.inr ⟨.lit (.strVal sv), List.mem_cons_self, hlit⟩
            · exact Or.inl hacc'
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | bvar i =>
        rcases constKeysGo_sound n todo (seen.insert (.bvar i)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩
      | sort u =>
        rcases constKeysGo_sound n todo (seen.insert (.sort u)) acc h with hacc | ⟨y, hy, hmem⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hmem⟩

theorem mem_constKeysOf_imp {es : List (Expr md)} {k : Key md}
    (h : k ∈ constKeysOf es) : ∃ e ∈ es, ExprKeyMem k e := by
  unfold constKeysOf at h
  rw [List.mem_reverse] at h
  rcases constKeysGo_sound walkFuel es {} ({}, []) h with hnil | hres
  · exact nomatch hnil
  · exact hres

theorem mem_constKeyList_imp {e : Expr md} {k : Key md}
    (h : k ∈ e.constKeyList) : ExprKeyMem k e := by
  obtain ⟨x, hx, hmem⟩ := mem_constKeysOf_imp h
  simp only [List.mem_singleton] at hx
  subst hx
  exact hmem

private theorem keysAcc_add_length_le (acc : KeysAcc md) (k : Key md) :
    (acc.add k).2.length ≤ acc.2.length + 1 := by
  unfold KeysAcc.add
  split
  · omega
  · simp

private theorem keysAcc_foldl_length_le :
    ∀ (ks : List (Key md)) (acc : KeysAcc md),
      (ks.foldl KeysAcc.add acc).2.length ≤ acc.2.length + ks.length
  | [], _ => by simp
  | k :: ks, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := keysAcc_foldl_length_le ks (acc.add k)
    have h2 := keysAcc_add_length_le acc k
    omega

theorem constKeysGo_length_le :
    ∀ (n : Nat) (todo : List (Expr md)) (seen : Std.HashSet (Expr md)) (acc : KeysAcc md),
      (constKeysGo n todo seen acc).2.length ≤ acc.2.length + exprListKeyCap todo
  | 0, _, _, _ => by simp [constKeysGo]
  | _ + 1, [], _, _ => by simp [constKeysGo, exprListKeyCap]
  | n + 1, e :: todo, seen, acc => by
    simp only [constKeysGo, exprListKeyCap]
    split
    · have ih := constKeysGo_length_le n todo seen acc
      omega
    · cases e with
      | const m us =>
        have ih := constKeysGo_length_le n todo (seen.insert (.const m us)) (acc.add m)
        have h1 := keysAcc_add_length_le acc m
        simp only [exprKeyCap]
        omega
      | proj s i x =>
        have ih := constKeysGo_length_le n (x :: todo) (seen.insert (.proj s i x)) (acc.add s)
        have h1 := keysAcc_add_length_le acc s
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | fvar idx t =>
        have ih := constKeysGo_length_le n (t :: todo) (seen.insert (.fvar idx t)) acc
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | app f a =>
        have ih := constKeysGo_length_le n (f :: a :: todo) (seen.insert (.app f a)) acc
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | lam t b m =>
        have ih := constKeysGo_length_le n (t :: b :: todo) (seen.insert (.lam t b m)) acc
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | forallE t b m =>
        have ih := constKeysGo_length_le n (t :: b :: todo) (seen.insert (.forallE t b m)) acc
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | letE t v b m =>
        have ih := constKeysGo_length_le n (t :: v :: b :: todo) (seen.insert (.letE t v b m)) acc
        simp only [exprListKeyCap, exprKeyCap] at ih ⊢
        omega
      | lit l =>
        cases l with
        | natVal nv =>
          have ih := constKeysGo_length_le n todo (seen.insert (.lit (.natVal nv)))
            (litNatKeys.foldl KeysAcc.add acc)
          have h1 := keysAcc_foldl_length_le (litNatKeys (md := md)) acc
          have hlen : (litNatKeys (md := md)).length = 3 := rfl
          simp only [exprKeyCap]
          omega
        | strVal sv =>
          have ih := constKeysGo_length_le n todo (seen.insert (.lit (.strVal sv)))
            (litStrKeys.foldl KeysAcc.add acc)
          have h1 := keysAcc_foldl_length_le (litStrKeys (md := md)) acc
          have hlen : (litStrKeys (md := md)).length = 10 := rfl
          simp only [exprKeyCap]
          omega
      | bvar i =>
        have ih := constKeysGo_length_le n todo (seen.insert (.bvar i)) acc
        simp only [exprKeyCap]
        omega
      | sort u =>
        have ih := constKeysGo_length_le n todo (seen.insert (.sort u)) acc
        simp only [exprKeyCap]
        omega

theorem constKeysOf_length_le (es : List (Expr md)) :
    (constKeysOf es).length ≤ exprListKeyCap es := by
  unfold constKeysOf
  rw [List.length_reverse]
  simpa using constKeysGo_length_le walkFuel es {} ({}, [])

/-- Synchronization invariant between the set and list halves of `KeysAcc`. -/
private def AccSync (acc : KeysAcc md) : Prop :=
  ∀ k, acc.1.contains k = true ↔ k ∈ acc.2

private theorem accSync_empty : AccSync (({}, []) : KeysAcc md) := by
  intro k
  simp

private theorem accSync_add {acc : KeysAcc md} (h : AccSync acc) (k : Key md) :
    AccSync (acc.add k) := by
  intro x
  unfold KeysAcc.add
  split
  · exact h x
  · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ((h x).mp hx)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ((h x).mpr hx)

private theorem mem_keysAcc_add_self {acc : KeysAcc md} (h : AccSync acc) (k : Key md) :
    k ∈ (acc.add k).2 := by
  unfold KeysAcc.add
  split
  · next hc => exact (h k).mp hc
  · exact List.mem_cons_self

private theorem mem_keysAcc_add_of_mem {acc : KeysAcc md} {k x : Key md}
    (hx : x ∈ acc.2) : x ∈ (acc.add k).2 := by
  unfold KeysAcc.add
  split
  · exact hx
  · exact List.mem_cons_of_mem k hx

private theorem accSync_foldl :
    ∀ (ks : List (Key md)) {acc : KeysAcc md}, AccSync acc → AccSync (ks.foldl KeysAcc.add acc)
  | [], _, h => h
  | k :: ks, acc, h => by
    simp only [List.foldl_cons]
    exact accSync_foldl ks (accSync_add h k)

private theorem mem_keysAcc_foldl_of_mem :
    ∀ (ks : List (Key md)) {acc : KeysAcc md} {x : Key md},
      x ∈ acc.2 → x ∈ (ks.foldl KeysAcc.add acc).2
  | [], _, _, hx => hx
  | k :: ks, acc, _, hx => by
    simp only [List.foldl_cons]
    exact mem_keysAcc_foldl_of_mem ks (mem_keysAcc_add_of_mem hx)

private theorem mem_keysAcc_foldl_self :
    ∀ (ks : List (Key md)) {acc : KeysAcc md}, AccSync acc →
      ∀ k ∈ ks, k ∈ (ks.foldl KeysAcc.add acc).2
  | [], _, _, _, hk => nomatch hk
  | a :: ks, acc, hs, k, hk => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with hka | hk'
    · rw [hka]; exact mem_keysAcc_foldl_of_mem ks (mem_keysAcc_add_self hs a)
    · exact mem_keysAcc_foldl_self ks (accSync_add hs a) k hk'

/-- Per-node clause of the worklist closure invariant for `constKeysGo`. -/
private def SeenNode (todo : List (Expr md)) (seen : Std.HashSet (Expr md)) (acc : KeysAcc md) :
    Expr md → Prop
  | .const k _ => k ∈ acc.2
  | .proj st _ x => st ∈ acc.2 ∧ (seen.contains x = true ∨ x ∈ todo)
  | .fvar _ t => seen.contains t = true ∨ t ∈ todo
  | .app f a => (seen.contains f = true ∨ f ∈ todo) ∧ (seen.contains a = true ∨ a ∈ todo)
  | .lam t b _ => (seen.contains t = true ∨ t ∈ todo) ∧ (seen.contains b = true ∨ b ∈ todo)
  | .forallE t b _ => (seen.contains t = true ∨ t ∈ todo) ∧ (seen.contains b = true ∨ b ∈ todo)
  | .letE t v b _ =>
    (seen.contains t = true ∨ t ∈ todo) ∧
    (seen.contains v = true ∨ v ∈ todo) ∧
    (seen.contains b = true ∨ b ∈ todo)
  | .lit (.natVal _) => ∀ k ∈ litNatKeys, k ∈ acc.2
  | .lit (.strVal _) => ∀ k ∈ litStrKeys, k ∈ acc.2
  | .bvar _ | .sort _ => True

/-- Worklist closure invariant for `constKeysGo`: every subterm in `seen` already
has its direct keys in `acc.2` and its immediate children in `seen ∪ todo`. -/
private def SeenInv (todo : List (Expr md)) (seen : Std.HashSet (Expr md)) (acc : KeysAcc md) :
    Prop :=
  ∀ s : Expr md, seen.contains s = true → SeenNode todo seen acc s

private theorem seenInv_mono {todo todo' : List (Expr md)}
    {seen seen' : Std.HashSet (Expr md)} {acc acc' : KeysAcc md}
    (hinv : SeenInv todo seen acc)
    (hchild : ∀ x, (seen.contains x = true ∨ x ∈ todo) → (seen'.contains x = true ∨ x ∈ todo'))
    (hacc : ∀ k, k ∈ acc.2 → k ∈ acc'.2)
    {s : Expr md} (hs : seen.contains s = true) :
    SeenNode todo' seen' acc' s := by
  have h0 := hinv s hs
  cases s with
  | const k _ => exact hacc k h0
  | proj st _ x => exact ⟨hacc st h0.1, hchild x h0.2⟩
  | fvar _ t => exact hchild t h0
  | app f a => exact ⟨hchild f h0.1, hchild a h0.2⟩
  | lam t b _ => exact ⟨hchild t h0.1, hchild b h0.2⟩
  | forallE t b _ => exact ⟨hchild t h0.1, hchild b h0.2⟩
  | letE t v b _ => exact ⟨hchild t h0.1, hchild v h0.2.1, hchild b h0.2.2⟩
  | lit l =>
    cases l with
    | natVal _ => exact fun k hk => hacc k (h0 k hk)
    | strVal _ => exact fun k hk => hacc k (h0 k hk)
  | bvar _ | sort _ => trivial

private theorem seenInv_step_insert {e : Expr md} {todo todo' : List (Expr md)}
    {seen : Std.HashSet (Expr md)} {acc acc' : KeysAcc md}
    (hinv : SeenInv (e :: todo) seen acc)
    (htodo : ∀ x ∈ todo, x ∈ todo')
    (hacc : ∀ k, k ∈ acc.2 → k ∈ acc'.2)
    (hnew : SeenNode todo' (seen.insert e) acc' e) :
    SeenInv todo' (seen.insert e) acc' := by
  intro s hs
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with hse | hs'
  · rw [← hse]; exact hnew
  · refine seenInv_mono hinv ?_ hacc hs'
    intro x hx
    rcases hx with hx | hx
    · left
      rw [Std.HashSet.contains_insert, Bool.or_eq_true]
      exact Or.inr hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · left
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        exact Or.inl rfl
      · exact Or.inr (htodo x hx')

private theorem constKeysGo_exists_seen :
    ∀ (n : Nat) (todo : List (Expr md)) (seen : Std.HashSet (Expr md)) (acc : KeysAcc md),
      exprListNodes todo ≤ n →
      AccSync acc →
      SeenInv todo seen acc →
      ∃ seen_f : Std.HashSet (Expr md),
        (∀ x, (seen.contains x = true ∨ x ∈ todo) → seen_f.contains x = true) ∧
        SeenInv [] seen_f (constKeysGo n todo seen acc)
  | 0, [], seen, acc, _, _, hinv =>
    ⟨seen, fun _ hx => hx.elim id (fun h => nomatch h), hinv⟩
  | _ + 1, [], seen, acc, _, _, hinv =>
    ⟨seen, fun _ hx => hx.elim id (fun h => nomatch h), hinv⟩
  | 0, e :: todo, _, _, hle, _, _ => by
    have hp := exprNodes_pos e
    simp only [exprListNodes] at hle
    omega
  | n + 1, e :: todo, seen, acc, hle, hsync, hinv => by
    simp only [constKeysGo]
    split
    · next hseen =>
      have hp := exprNodes_pos e
      simp only [exprListNodes] at hle
      have hinv' : SeenInv todo seen acc := by
        intro s hs
        refine seenInv_mono hinv ?_ (fun _ h => h) hs
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl hseen
          · exact Or.inr hx'
      obtain ⟨seen_f, hcov, hinv_f⟩ :=
        constKeysGo_exists_seen n todo seen acc (by omega) hsync hinv'
      refine ⟨seen_f, ?_, hinv_f⟩
      intro x hx
      apply hcov
      rcases hx with hx | hx
      · exact Or.inl hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl hseen
        · exact Or.inr hx'
    · cases e with
      | const m us =>
        have hinv' := seenInv_step_insert hinv (fun _ h => h)
          (fun _ h => mem_keysAcc_add_of_mem h) (mem_keysAcc_add_self hsync m)
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n todo (seen.insert (.const m us)) (acc.add m)
            (by omega) (accSync_add hsync m) hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro x hx
        apply hcov
        rcases hx with hx | hx
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hx
        · rcases List.mem_cons.mp hx with rfl | hx'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr hx'
      | proj s i x =>
        have hinv' := seenInv_step_insert (todo' := x :: todo) hinv
          (fun _ h => List.mem_cons_of_mem x h)
          (fun _ h => mem_keysAcc_add_of_mem h)
          ⟨mem_keysAcc_add_self hsync s, Or.inr List.mem_cons_self⟩
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (x :: todo) (seen.insert (.proj s i x)) (acc.add s)
            (by simp only [exprListNodes]; omega) (accSync_add hsync s) hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem x hy')
      | fvar idx t =>
        have hinv' := seenInv_step_insert (todo' := t :: todo) hinv
          (fun _ h => List.mem_cons_of_mem t h)
          (fun _ h => h)
          (Or.inr List.mem_cons_self)
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (t :: todo) (seen.insert (.fvar idx t)) acc
            (by simp only [exprListNodes]; omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem t hy')
      | app f a =>
        have hinv' := seenInv_step_insert (todo' := f :: a :: todo) hinv
          (fun _ h => List.mem_cons_of_mem f (List.mem_cons_of_mem a h))
          (fun _ h => h)
          ⟨Or.inr List.mem_cons_self, Or.inr (List.mem_cons_of_mem f List.mem_cons_self)⟩
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (f :: a :: todo) (seen.insert (.app f a)) acc
            (by simp only [exprListNodes]; omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem f (List.mem_cons_of_mem a hy'))
      | lam t b m =>
        have hinv' := seenInv_step_insert (todo' := t :: b :: todo) hinv
          (fun _ h => List.mem_cons_of_mem t (List.mem_cons_of_mem b h))
          (fun _ h => h)
          ⟨Or.inr List.mem_cons_self, Or.inr (List.mem_cons_of_mem t List.mem_cons_self)⟩
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (t :: b :: todo) (seen.insert (.lam t b m)) acc
            (by simp only [exprListNodes]; omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem t (List.mem_cons_of_mem b hy'))
      | forallE t b m =>
        have hinv' := seenInv_step_insert (todo' := t :: b :: todo) hinv
          (fun _ h => List.mem_cons_of_mem t (List.mem_cons_of_mem b h))
          (fun _ h => h)
          ⟨Or.inr List.mem_cons_self, Or.inr (List.mem_cons_of_mem t List.mem_cons_self)⟩
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (t :: b :: todo) (seen.insert (.forallE t b m)) acc
            (by simp only [exprListNodes]; omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem t (List.mem_cons_of_mem b hy'))
      | letE t v b m =>
        have hinv' := seenInv_step_insert (todo' := t :: v :: b :: todo) hinv
          (fun _ h => List.mem_cons_of_mem t (List.mem_cons_of_mem v (List.mem_cons_of_mem b h)))
          (fun _ h => h)
          ⟨Or.inr List.mem_cons_self,
            Or.inr (List.mem_cons_of_mem t List.mem_cons_self),
            Or.inr (List.mem_cons_of_mem t (List.mem_cons_of_mem v List.mem_cons_self))⟩
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n (t :: v :: b :: todo) (seen.insert (.letE t v b m)) acc
            (by simp only [exprListNodes]; omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr
              (List.mem_cons_of_mem t (List.mem_cons_of_mem v (List.mem_cons_of_mem b hy')))
      | lit l =>
        cases l with
        | natVal nv =>
          have hinv' := seenInv_step_insert (todo' := todo) hinv
            (fun _ h => h)
            (fun _ h => mem_keysAcc_foldl_of_mem litNatKeys h)
            (fun k hk => mem_keysAcc_foldl_self litNatKeys hsync k hk)
          simp only [exprListNodes, exprNodes] at hle
          obtain ⟨seen_f, hcov, hinv_f⟩ :=
            constKeysGo_exists_seen n todo (seen.insert (.lit (.natVal nv)))
              (litNatKeys.foldl KeysAcc.add acc)
              (by omega) (accSync_foldl litNatKeys hsync) hinv'
          refine ⟨seen_f, ?_, hinv_f⟩
          intro y hy
          apply hcov
          rcases hy with hy | hy
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
          · rcases List.mem_cons.mp hy with rfl | hy'
            · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
            · exact Or.inr hy'
        | strVal sv =>
          have hinv' := seenInv_step_insert (todo' := todo) hinv
            (fun _ h => h)
            (fun _ h => mem_keysAcc_foldl_of_mem litStrKeys h)
            (fun k hk => mem_keysAcc_foldl_self litStrKeys hsync k hk)
          simp only [exprListNodes, exprNodes] at hle
          obtain ⟨seen_f, hcov, hinv_f⟩ :=
            constKeysGo_exists_seen n todo (seen.insert (.lit (.strVal sv)))
              (litStrKeys.foldl KeysAcc.add acc)
              (by omega) (accSync_foldl litStrKeys hsync) hinv'
          refine ⟨seen_f, ?_, hinv_f⟩
          intro y hy
          apply hcov
          rcases hy with hy | hy
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
          · rcases List.mem_cons.mp hy with rfl | hy'
            · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
            · exact Or.inr hy'
      | bvar i =>
        have hinv' := seenInv_step_insert (todo' := todo) hinv
          (fun _ h => h) (fun _ h => h) trivial
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n todo (seen.insert (.bvar i)) acc (by omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr hy'
      | sort u =>
        have hinv' := seenInv_step_insert (todo' := todo) hinv
          (fun _ h => h) (fun _ h => h) trivial
        simp only [exprListNodes, exprNodes] at hle
        obtain ⟨seen_f, hcov, hinv_f⟩ :=
          constKeysGo_exists_seen n todo (seen.insert (.sort u)) acc (by omega) hsync hinv'
        refine ⟨seen_f, ?_, hinv_f⟩
        intro y hy
        apply hcov
        rcases hy with hy | hy
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hy
        · rcases List.mem_cons.mp hy with rfl | hy'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr hy'

private theorem seenInv_nil_sound {seen : Std.HashSet (Expr md)} {acc : KeysAcc md}
    (hinv : SeenInv [] seen acc) :
    ∀ {e : Expr md}, seen.contains e = true → ∀ {k : Key md}, ExprKeyMem k e → k ∈ acc.2 := by
  intro e
  induction e with
  | bvar _ => intro _ _ hk; exact nomatch hk
  | sort _ => intro _ _ hk; exact nomatch hk
  | const m _ =>
    intro hs k hk
    simp only [ExprKeyMem] at hk
    subst hk
    exact hinv _ hs
  | proj st _ x ih =>
    intro hs k hk
    have ⟨hst, hx⟩ := hinv _ hs
    rcases hk with rfl | hk
    · exact hst
    · exact ih (hx.elim id (fun h => nomatch h)) hk
  | fvar _ t ih =>
    intro hs k hk
    have ht := hinv _ hs
    exact ih (ht.elim id (fun h => nomatch h)) hk
  | app f a ihf iha =>
    intro hs k hk
    have ⟨hf, ha⟩ := hinv _ hs
    rcases hk with hk | hk
    · exact ihf (hf.elim id (fun h => nomatch h)) hk
    · exact iha (ha.elim id (fun h => nomatch h)) hk
  | lam t b _ iht ihb =>
    intro hs k hk
    have ⟨ht, hb⟩ := hinv _ hs
    rcases hk with hk | hk
    · exact iht (ht.elim id (fun h => nomatch h)) hk
    · exact ihb (hb.elim id (fun h => nomatch h)) hk
  | forallE t b _ iht ihb =>
    intro hs k hk
    have ⟨ht, hb⟩ := hinv _ hs
    rcases hk with hk | hk
    · exact iht (ht.elim id (fun h => nomatch h)) hk
    · exact ihb (hb.elim id (fun h => nomatch h)) hk
  | letE t v b _ iht ihv ihb =>
    intro hs k hk
    have ⟨ht, hv, hb⟩ := hinv _ hs
    rcases hk with hk | hk | hk
    · exact iht (ht.elim id (fun h => nomatch h)) hk
    · exact ihv (hv.elim id (fun h => nomatch h)) hk
    · exact ihb (hb.elim id (fun h => nomatch h)) hk
  | lit l =>
    cases l with
    | natVal _ => intro hs k hk; exact hinv _ hs k hk
    | strVal _ => intro hs k hk; exact hinv _ hs k hk

theorem constKeysOf_complete {es : List (Expr md)} (hle : exprListNodes es ≤ walkFuel)
    {e : Expr md} (he : e ∈ es) {k : Key md} (hk : ExprKeyMem k e) :
    k ∈ constKeysOf es := by
  unfold constKeysOf
  rw [List.mem_reverse]
  have hinv0 : SeenInv es ({} : Std.HashSet (Expr md)) (({}, []) : KeysAcc md) := by
    intro s hs; simp at hs
  obtain ⟨seen_f, hcov, hinv_f⟩ :=
    constKeysGo_exists_seen walkFuel es {} ({}, []) hle accSync_empty hinv0
  exact seenInv_nil_sound hinv_f (hcov e (Or.inr he)) hk

theorem constKeyList_complete {e : Expr md} (hle : exprNodes e ≤ walkFuel)
    {k : Key md} (hk : ExprKeyMem k e) :
    k ∈ e.constKeyList :=
  constKeysOf_complete (by simp only [exprListNodes]; omega) List.mem_cons_self hk

/-! ## `collectExprKeys` and `collectExprKeysList` specifications -/

private theorem contains_false_of_or_iff {b₁ b₀ : Bool} {P : Prop}
    (h : b₁ = true ↔ b₀ = true ∨ P) :
    b₁ = false ↔ b₀ = false ∧ ¬P := by
  cases b₁ with
  | true =>
    have h0 := h.mp rfl
    cases b₀ with
    | true => simp
    | false =>
      rcases h0 with hfalse | hp
      · exact nomatch hfalse
      · simp [hp]
  | false =>
    have hnot : ¬(b₀ = true ∨ P) := fun hp => nomatch h.mpr hp
    cases b₀ with
    | true => exact (hnot (Or.inl rfl)).elim
    | false =>
      exact ⟨fun _ => ⟨rfl, fun hp => hnot (Or.inr hp)⟩, fun _ => rfl⟩

theorem addKeysToTrie_spec :
    ∀ (ks : List (Key md)) (seen : KeyTrie md Unit) (acc : List (Key md)),
      seen.WF →
      let r := addKeysToTrie ks seen acc
      r.1.WF ∧
      (∀ k, r.1.contains k = true ↔ seen.contains k = true ∨ k ∈ ks) ∧
      (∀ k, k ∈ r.2 ↔ k ∈ acc ∨ (k ∈ ks ∧ seen.contains k = false))
  | [], seen, acc, hwf => by
    simp only [addKeysToTrie]
    refine ⟨hwf, ?_, ?_⟩
    · intro k; simp
    · intro k; simp
  | a :: ks, seen, acc, hwf => by
    simp only [addKeysToTrie]
    cases ha : seen.contains a with
    | true =>
      simp only [↓reduceIte]
      have ⟨hwf', hmem, hacc⟩ := addKeysToTrie_spec ks seen acc hwf
      refine ⟨hwf', ?_, ?_⟩
      · intro k
        rw [hmem k]
        simp only [List.mem_cons]
        constructor
        · rintro (hs | hk)
          · exact Or.inl hs
          · exact Or.inr (Or.inr hk)
        · rintro (hs | rfl | hk)
          · exact Or.inl hs
          · exact Or.inl ha
          · exact Or.inr hk
      · intro k
        rw [hacc k]
        simp only [List.mem_cons]
        constructor
        · rintro (h0 | ⟨hk, hns⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨Or.inr hk, hns⟩
        · rintro (h0 | ⟨rfl | hk, hns⟩)
          · exact Or.inl h0
          · rw [ha] at hns; exact nomatch hns
          · exact Or.inr ⟨hk, hns⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hwf1 : (seen.insert a ()).WF := KeyTrie.WF_insert hwf a ()
      have ⟨hwf', hmem, hacc⟩ := addKeysToTrie_spec ks (seen.insert a ()) (a :: acc) hwf1
      refine ⟨hwf', ?_, ?_⟩
      · intro k
        rw [hmem k, KeyTrie.contains_insert hwf]
        simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((rfl | hs) | hk)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hs
          · exact Or.inr (Or.inr hk)
        · rintro (hs | rfl | hk)
          · exact Or.inl (Or.inr hs)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hk
      · intro k
        rw [hacc k, KeyTrie.contains_insert hwf]
        simp only [List.mem_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        constructor
        · rintro ((rfl | h0) | ⟨hk, ⟨_, hns⟩⟩)
          · exact Or.inr ⟨Or.inl rfl, ha⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Or.inr hk, hns⟩
        · rintro (h0 | ⟨rfl | hk, hns⟩)
          · exact Or.inl (Or.inr h0)
          · exact Or.inl (Or.inl rfl)
          · by_cases hka : k = a
            · subst hka; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hk, ⟨hka, hns⟩⟩

theorem collectExprKeys_spec :
    ∀ (e : Expr md) (seen : KeyTrie md Unit) (acc : List (Key md)) (nodes cap : Nat),
      seen.WF →
      let r := collectExprKeys e seen acc nodes cap
      r.1.WF ∧
      (∀ k, r.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k e) ∧
      (∀ k, k ∈ r.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k e ∧ seen.contains k = false)) ∧
      r.2.2.1 = nodes + exprNodes e ∧
      r.2.2.2 = cap + exprKeyCap e
  | .bvar _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    refine ⟨hwf, ?_, ?_, rfl, by omega⟩
    · intro k; simp
    · intro k; simp
  | .sort _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    refine ⟨hwf, ?_, ?_, rfl, by omega⟩
    · intro k; simp
    · intro k; simp
  | .const m _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    cases hm : seen.contains m with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hwf, ?_, ?_, trivial, trivial⟩
      · intro k
        constructor
        · exact Or.inl
        · rintro (hk | rfl); exact hk; exact hm
      · intro k
        constructor
        · exact Or.inl
        · rintro (hk | ⟨rfl, hns⟩)
          · exact hk
          · rw [hm] at hns; exact nomatch hns
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨KeyTrie.WF_insert hwf m (), ?_, ?_, trivial, trivial⟩
      · intro k
        rw [KeyTrie.contains_insert hwf, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (rfl | hk); exact Or.inr rfl; exact Or.inl hk
        · rintro (hk | rfl); exact Or.inr hk; exact Or.inl rfl
      · intro k
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hk)
          · exact Or.inr ⟨rfl, hm⟩
          · exact Or.inl hk
        · rintro (hk | ⟨rfl, _⟩)
          · exact Or.inr hk
          · exact Or.inl rfl
  | .proj s _ x, seen, acc, nodes, cap, hwf => by
    simp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    cases hs : seen.contains s with
    | true =>
      simp only [↓reduceIte]
      have ⟨hwf', hmem, hacc, hn, hc⟩ := collectExprKeys_spec x seen acc (nodes + 1) (cap + 1) hwf
      refine ⟨hwf', ?_, ?_, by omega, by omega⟩
      · intro k
        rw [hmem k]
        constructor
        · rintro (h0 | hx); exact Or.inl h0; exact Or.inr (Or.inr hx)
        · rintro (h0 | rfl | hx)
          · exact Or.inl h0
          · exact Or.inl hs
          · exact Or.inr hx
      · intro k
        rw [hacc k]
        constructor
        · rintro (h0 | ⟨hx, hns⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨Or.inr hx, hns⟩
        · rintro (h0 | ⟨rfl | hx, hns⟩)
          · exact Or.inl h0
          · rw [hs] at hns; exact nomatch hns
          · exact Or.inr ⟨hx, hns⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hwf1 := KeyTrie.WF_insert hwf s ()
      have ⟨hwf', hmem, hacc, hn, hc⟩ :=
        collectExprKeys_spec x (seen.insert s ()) (s :: acc) (nodes + 1) (cap + 1) hwf1
      refine ⟨hwf', ?_, ?_, by omega, by omega⟩
      · intro k
        rw [hmem k, KeyTrie.contains_insert hwf, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ((rfl | h0) | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h0
          · exact Or.inr (Or.inr hx)
        · rintro (h0 | rfl | hx)
          · exact Or.inl (Or.inr h0)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hx
      · intro k
        rw [hacc k, KeyTrie.contains_insert hwf]
        simp only [List.mem_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        constructor
        · rintro ((rfl | h0) | ⟨hx, ⟨_, hns⟩⟩)
          · exact Or.inr ⟨Or.inl rfl, hs⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Or.inr hx, hns⟩
        · rintro (h0 | ⟨rfl | hx, hns⟩)
          · exact Or.inl (Or.inr h0)
          · exact Or.inl (Or.inl rfl)
          · by_cases hks : k = s
            · subst hks; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hx, ⟨hks, hns⟩⟩
  | .fvar _ t, seen, acc, nodes, cap, hwf => by
    simp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    have ⟨hwf', hmem, hacc, hn, hc⟩ := collectExprKeys_spec t seen acc (nodes + 1) cap hwf
    exact ⟨hwf', hmem, hacc, by omega, by omega⟩
  | .app f a, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    let r1 := collectExprKeys f seen acc (nodes + 1) cap
    have ⟨hwf1, hmem1, hacc1, hn1, hc1⟩ :
        r1.1.WF ∧
        (∀ k, r1.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k f) ∧
        (∀ k, k ∈ r1.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k f ∧ seen.contains k = false)) ∧
        r1.2.2.1 = nodes + 1 + exprNodes f ∧
        r1.2.2.2 = cap + exprKeyCap f :=
      collectExprKeys_spec f seen acc (nodes + 1) cap hwf
    have ⟨hwf2, hmem2, hacc2, hn2, hc2⟩ :=
      collectExprKeys_spec a r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hwf1
    refine ⟨hwf2, ?_, ?_, by rw [hn2, hn1]; omega, by rw [hc2, hc1]; omega⟩
    · intro k
      rw [hmem2 k, hmem1 k]
      constructor
      · rintro ((hs | hf) | ha)
        · exact Or.inl hs
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr ha)
      · rintro (hs | hf | ha)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr hf)
        · exact Or.inr ha
    · intro k
      rw [hacc2 k, hacc1 k, contains_false_of_or_iff (hmem1 k)]
      constructor
      · rintro ((h0 | ⟨hf, hns⟩) | ⟨ha, hns, _⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl hf, hns⟩
        · exact Or.inr ⟨Or.inr ha, hns⟩
      · rintro (h0 | ⟨hf | ha, hns⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨hf, hns⟩)
        · by_cases hfp : ExprKeyMem k f
          · exact Or.inl (Or.inr ⟨hfp, hns⟩)
          · exact Or.inr ⟨ha, hns, hfp⟩
  | .lam t b _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    let r1 := collectExprKeys t seen acc (nodes + 1) cap
    have ⟨hwf1, hmem1, hacc1, hn1, hc1⟩ :
        r1.1.WF ∧
        (∀ k, r1.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k t) ∧
        (∀ k, k ∈ r1.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k t ∧ seen.contains k = false)) ∧
        r1.2.2.1 = nodes + 1 + exprNodes t ∧
        r1.2.2.2 = cap + exprKeyCap t :=
      collectExprKeys_spec t seen acc (nodes + 1) cap hwf
    have ⟨hwf2, hmem2, hacc2, hn2, hc2⟩ :=
      collectExprKeys_spec b r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hwf1
    refine ⟨hwf2, ?_, ?_, by rw [hn2, hn1]; omega, by rw [hc2, hc1]; omega⟩
    · intro k
      rw [hmem2 k, hmem1 k]
      constructor
      · rintro ((hs | ht) | hb)
        · exact Or.inl hs
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr hb)
      · rintro (hs | ht | hb)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ht)
        · exact Or.inr hb
    · intro k
      rw [hacc2 k, hacc1 k, contains_false_of_or_iff (hmem1 k)]
      constructor
      · rintro ((h0 | ⟨ht, hns⟩) | ⟨hb, hns, _⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl ht, hns⟩
        · exact Or.inr ⟨Or.inr hb, hns⟩
      · rintro (h0 | ⟨ht | hb, hns⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨ht, hns⟩)
        · by_cases htp : ExprKeyMem k t
          · exact Or.inl (Or.inr ⟨htp, hns⟩)
          · exact Or.inr ⟨hb, hns, htp⟩
  | .forallE t b _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    let r1 := collectExprKeys t seen acc (nodes + 1) cap
    have ⟨hwf1, hmem1, hacc1, hn1, hc1⟩ :
        r1.1.WF ∧
        (∀ k, r1.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k t) ∧
        (∀ k, k ∈ r1.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k t ∧ seen.contains k = false)) ∧
        r1.2.2.1 = nodes + 1 + exprNodes t ∧
        r1.2.2.2 = cap + exprKeyCap t :=
      collectExprKeys_spec t seen acc (nodes + 1) cap hwf
    have ⟨hwf2, hmem2, hacc2, hn2, hc2⟩ :=
      collectExprKeys_spec b r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hwf1
    refine ⟨hwf2, ?_, ?_, by rw [hn2, hn1]; omega, by rw [hc2, hc1]; omega⟩
    · intro k
      rw [hmem2 k, hmem1 k]
      constructor
      · rintro ((hs | ht) | hb)
        · exact Or.inl hs
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr hb)
      · rintro (hs | ht | hb)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ht)
        · exact Or.inr hb
    · intro k
      rw [hacc2 k, hacc1 k, contains_false_of_or_iff (hmem1 k)]
      constructor
      · rintro ((h0 | ⟨ht, hns⟩) | ⟨hb, hns, _⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl ht, hns⟩
        · exact Or.inr ⟨Or.inr hb, hns⟩
      · rintro (h0 | ⟨ht | hb, hns⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨ht, hns⟩)
        · by_cases htp : ExprKeyMem k t
          · exact Or.inl (Or.inr ⟨htp, hns⟩)
          · exact Or.inr ⟨hb, hns, htp⟩
  | .letE t v b _, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    let r1 := collectExprKeys t seen acc (nodes + 1) cap
    have ⟨hwf1, hmem1, hacc1, hn1, hc1⟩ :
        r1.1.WF ∧
        (∀ k, r1.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k t) ∧
        (∀ k, k ∈ r1.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k t ∧ seen.contains k = false)) ∧
        r1.2.2.1 = nodes + 1 + exprNodes t ∧
        r1.2.2.2 = cap + exprKeyCap t :=
      collectExprKeys_spec t seen acc (nodes + 1) cap hwf
    let r2 := collectExprKeys v r1.1 r1.2.1 r1.2.2.1 r1.2.2.2
    have ⟨hwf2, hmem2, hacc2, hn2, hc2⟩ :
        r2.1.WF ∧
        (∀ k, r2.1.contains k = true ↔ r1.1.contains k = true ∨ ExprKeyMem k v) ∧
        (∀ k, k ∈ r2.2.1 ↔ k ∈ r1.2.1 ∨ (ExprKeyMem k v ∧ r1.1.contains k = false)) ∧
        r2.2.2.1 = r1.2.2.1 + exprNodes v ∧
        r2.2.2.2 = r1.2.2.2 + exprKeyCap v :=
      collectExprKeys_spec v r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hwf1
    have ⟨hwf3, hmem3, hacc3, hn3, hc3⟩ :=
      collectExprKeys_spec b r2.1 r2.2.1 r2.2.2.1 r2.2.2.2 hwf2
    refine ⟨hwf3, ?_, ?_, by rw [hn3, hn2, hn1]; omega, by rw [hc3, hc2, hc1]; omega⟩
    · intro k
      rw [hmem3 k, hmem2 k, hmem1 k]
      constructor
      · rintro (((hs | ht) | hv) | hb)
        · exact Or.inl hs
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (Or.inl hv))
        · exact Or.inr (Or.inr (Or.inr hb))
      · rintro (hs | ht | hv | hb)
        · exact Or.inl (Or.inl (Or.inl hs))
        · exact Or.inl (Or.inl (Or.inr ht))
        · exact Or.inl (Or.inr hv)
        · exact Or.inr hb
    · intro k
      have hmem2' : r2.1.contains k = true ↔ seen.contains k = true ∨ (ExprKeyMem k t ∨ ExprKeyMem k v) := by
        rw [hmem2 k, hmem1 k]
        constructor
        · rintro ((hs | ht) | hv)
          · exact Or.inl hs
          · exact Or.inr (Or.inl ht)
          · exact Or.inr (Or.inr hv)
        · rintro (hs | ht | hv)
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr ht)
          · exact Or.inr hv
      rw [hacc3 k, hacc2 k, hacc1 k, contains_false_of_or_iff (hmem1 k),
        contains_false_of_or_iff hmem2']
      constructor
      · rintro (((h0 | ⟨ht, hns⟩) | ⟨hv, hns, _⟩) | ⟨hb, hns, _⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨Or.inl ht, hns⟩
        · exact Or.inr ⟨Or.inr (Or.inl hv), hns⟩
        · exact Or.inr ⟨Or.inr (Or.inr hb), hns⟩
      · rintro (h0 | ⟨ht | hv | hb, hns⟩)
        · exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inl (Or.inr ⟨ht, hns⟩))
        · by_cases htp : ExprKeyMem k t
          · exact Or.inl (Or.inl (Or.inr ⟨htp, hns⟩))
          · exact Or.inl (Or.inr ⟨hv, hns, htp⟩)
        · by_cases htp : ExprKeyMem k t
          · exact Or.inl (Or.inl (Or.inr ⟨htp, hns⟩))
          · by_cases hvp : ExprKeyMem k v
            · exact Or.inl (Or.inr ⟨hvp, hns, htp⟩)
            · exact Or.inr ⟨hb, hns, fun htv => htv.elim htp hvp⟩
  | .lit (.natVal _), seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    have ⟨hwf', hmem, hacc⟩ := addKeysToTrie_spec litNatKeys seen acc hwf
    exact ⟨hwf', hmem, hacc, rfl, rfl⟩
  | .lit (.strVal _), seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeys, exprNodes, exprKeyCap, ExprKeyMem]
    have ⟨hwf', hmem, hacc⟩ := addKeysToTrie_spec litStrKeys seen acc hwf
    exact ⟨hwf', hmem, hacc, rfl, rfl⟩

theorem collectExprKeysList_spec :
    ∀ (es : List (Expr md)) (seen : KeyTrie md Unit) (acc : List (Key md)) (nodes cap : Nat),
      seen.WF →
      let r := collectExprKeysList es seen acc nodes cap
      r.1.WF ∧
      (∀ k, r.1.contains k = true ↔ seen.contains k = true ∨ ∃ e ∈ es, ExprKeyMem k e) ∧
      (∀ k, k ∈ r.2.1 ↔ k ∈ acc ∨ ((∃ e ∈ es, ExprKeyMem k e) ∧ seen.contains k = false)) ∧
      r.2.2.1 = nodes + exprListNodes es ∧
      r.2.2.2 = cap + exprListKeyCap es
  | [], seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeysList, exprListNodes, exprListKeyCap]
    refine ⟨hwf, ?_, ?_, by omega, by omega⟩
    · intro k; simp
    · intro k; simp
  | e :: es, seen, acc, nodes, cap, hwf => by
    dsimp only [collectExprKeysList, exprListNodes, exprListKeyCap]
    let r1 := collectExprKeys e seen acc nodes cap
    have ⟨hwf1, hmem1, hacc1, hn1, hc1⟩ :
        r1.1.WF ∧
        (∀ k, r1.1.contains k = true ↔ seen.contains k = true ∨ ExprKeyMem k e) ∧
        (∀ k, k ∈ r1.2.1 ↔ k ∈ acc ∨ (ExprKeyMem k e ∧ seen.contains k = false)) ∧
        r1.2.2.1 = nodes + exprNodes e ∧
        r1.2.2.2 = cap + exprKeyCap e :=
      collectExprKeys_spec e seen acc nodes cap hwf
    have ⟨hwf2, hmem2, hacc2, hn2, hc2⟩ :=
      collectExprKeysList_spec es r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hwf1
    refine ⟨hwf2, ?_, ?_, by rw [hn2, hn1]; omega, by rw [hc2, hc1]; omega⟩
    · intro k
      rw [hmem2 k, hmem1 k]
      constructor
      · rintro ((hs | he) | ⟨x, hx, hkx⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨e, List.mem_cons_self, he⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem e hx, hkx⟩
      · rintro (hs | ⟨x, hx, hkx⟩)
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl (Or.inr hkx)
          · exact Or.inr ⟨x, hx', hkx⟩
    · intro k
      rw [hacc2 k, hacc1 k, contains_false_of_or_iff (hmem1 k)]
      constructor
      · rintro ((h0 | ⟨he, hns⟩) | ⟨⟨x, hx, hkx⟩, hns, _⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨⟨e, List.mem_cons_self, he⟩, hns⟩
        · exact Or.inr ⟨⟨x, List.mem_cons_of_mem e hx, hkx⟩, hns⟩
      · rintro (h0 | ⟨⟨x, hx, hkx⟩, hns⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases he : ExprKeyMem k e
          · exact Or.inl (Or.inr ⟨he, hns⟩)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd hkx he
            · exact Or.inr ⟨⟨x, hx', hkx⟩, hns, he⟩

/-! ## `refClosureTrie` specification and `refClosureGo` completeness -/

/-- Reachability from `roots` through `look` following `refKeys` and `ExprKeyMem` of `refExprs`. -/
inductive RefReach (look : Key md → Option (ConstantInfo md)) (roots : List (Key md)) :
    Key md → Prop where
  | root {k} : k ∈ roots → RefReach look roots k
  | step {k x ci} : RefReach look roots k → look k = some ci →
      (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) → RefReach look roots x

theorem refReach_of_sub {look : Key md → Option (ConstantInfo md)} {r₁ r₂ : List (Key md)}
    (hsub : ∀ k ∈ r₁, k ∈ r₂) {k : Key md} (h : RefReach look r₁ k) :
    RefReach look r₂ k := by
  induction h with
  | root hk => exact .root (hsub _ hk)
  | step _ hlk hstep ih => exact .step ih hlk hstep

/-- Step cost charged to `goBudget` when key `k` is first expanded. -/
private def keyStepCost (look : Key md → Option (ConstantInfo md)) (k : Key md) : Nat :=
  match look k with
  | none => 0
  | some ci => ci.refKeys.length + exprListKeyCap ci.refExprs

/-- Total expansion cost of a list of distinct keys. -/
private def costSum (look : Key md → Option (ConstantInfo md)) (ks : List (Key md)) : Nat :=
  (ks.map (keyStepCost look)).sum

private theorem costSum_nil (look : Key md → Option (ConstantInfo md)) :
    costSum look [] = 0 := rfl

private theorem costSum_cons (look : Key md → Option (ConstantInfo md)) (k : Key md)
    (ks : List (Key md)) :
    costSum look (k :: ks) = keyStepCost look k + costSum look ks := rfl

private theorem list_filter_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.filter_cons, h a List.mem_cons_self]
    rw [list_filter_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem list_filter_all_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.filter_cons, h a List.mem_cons_self, ↓reduceIte]
    rw [list_filter_all_true (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem refClosureTrie_spec (look : Key md → Option (ConstantInfo md))
    (roots : List (Key md)) :
    ∀ (fuel : Nat) (todo : List (Key md)) (cl : KeyTrie md Unit) (goBudget : Nat)
      (visited : List (Key md)) {cl' : KeyTrie md Unit},
      cl.WF →
      visited.Nodup →
      (∀ k, cl.contains k = true ↔ k ∈ visited) →
      (∀ k ∈ visited, RefReach look roots k) →
      (∀ k ∈ todo, RefReach look roots k) →
      (∀ k ∈ visited, ∀ ci, look k = some ci →
        exprListNodes ci.refExprs ≤ walkFuel ∧
        ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) →
          x ∈ visited ∨ x ∈ todo) →
      refClosureTrie look fuel todo cl goBudget = some cl' →
      ∃ visited' : List (Key md),
        cl'.WF ∧
        visited'.Nodup ∧
        (∀ k, cl'.contains k = true ↔ k ∈ visited') ∧
        (∀ k ∈ visited, k ∈ visited') ∧
        (∀ k ∈ todo, k ∈ visited') ∧
        (∀ k ∈ visited', RefReach look roots k) ∧
        (∀ k ∈ visited', ∀ ci, look k = some ci →
          exprListNodes ci.refExprs ≤ walkFuel ∧
          ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) → x ∈ visited') ∧
        costSum look visited' ≤ costSum look visited + goBudget
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ + 1, [], cl, goBudget, visited, cl', hwf, hnd, hmem, hreachV, _, hclosed, h => by
    simp only [refClosureTrie, Option.some.injEq] at h
    subst h
    refine ⟨visited, hwf, hnd, hmem, (fun _ hk => hk), (fun _ hk => nomatch hk), hreachV, ?_, by omega⟩
    intro k hk ci hlk
    obtain ⟨hn, hx⟩ := hclosed k hk ci hlk
    exact ⟨hn, fun x hstep => (hx x hstep).elim id (fun h => nomatch h)⟩
  | fuel + 1, k :: todo, cl, goBudget, visited, cl', hwf, hnd, hmem, hreachV, hreachT, hclosed, h => by
    simp only [refClosureTrie] at h
    cases hc : cl.contains k with
    | true =>
      simp only [hc, ↓reduceIte] at h
      have hkV : k ∈ visited := (hmem k).mp hc
      have hreachT' : ∀ x ∈ todo, RefReach look roots x :=
        fun x hx => hreachT x (List.mem_cons_of_mem k hx)
      have hclosed' : ∀ v ∈ visited, ∀ ci, look v = some ci →
          exprListNodes ci.refExprs ≤ walkFuel ∧
          ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) → x ∈ visited ∨ x ∈ todo := by
        intro v hv ci hlk
        obtain ⟨hn, hx⟩ := hclosed v hv ci hlk
        refine ⟨hn, fun x hstep => ?_⟩
        rcases hx x hstep with hvx | htx
        · exact Or.inl hvx
        · rcases List.mem_cons.mp htx with rfl | htx'
          · exact Or.inl hkV
          · exact Or.inr htx'
      obtain ⟨visited', hwf', hnd', hmem', hsubV, hsubT, hreach', hcl', hcost'⟩ :=
        refClosureTrie_spec look roots fuel todo cl goBudget visited hwf hnd hmem hreachV
          hreachT' hclosed' h
      refine ⟨visited', hwf', hnd', hmem', hsubV, ?_, hreach', hcl', hcost'⟩
      intro x hx
      rcases List.mem_cons.mp hx with hxk | hx'
      · rw [hxk]; exact hsubV k hkV
      · exact hsubT x hx'
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hkNotV : k ∉ visited := fun hk => by
        have := (hmem k).mpr hk; rw [hc] at this; exact nomatch this
      have hwf1 : (cl.insert k ()).WF := KeyTrie.WF_insert hwf k ()
      have hnd1 : (k :: visited).Nodup := List.nodup_cons.mpr ⟨hkNotV, hnd⟩
      have hmem1 : ∀ x, (cl.insert k ()).contains x = true ↔ x ∈ k :: visited := by
        intro x
        rw [KeyTrie.contains_insert hwf, Bool.or_eq_true, beq_iff_eq, hmem x, List.mem_cons]
      have hkReach : RefReach look roots k := hreachT k List.mem_cons_self
      have hreachV1 : ∀ x ∈ k :: visited, RefReach look roots x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hkReach
        · exact hreachV x hx'
      cases hlk : look k with
      | none =>
        simp only [hlk] at h
        have hcostK : keyStepCost look k = 0 := by simp [keyStepCost, hlk]
        have hreachT1 : ∀ x ∈ todo, RefReach look roots x :=
          fun x hx => hreachT x (List.mem_cons_of_mem k hx)
        have hclosed1 : ∀ v ∈ k :: visited, ∀ ci, look v = some ci →
            exprListNodes ci.refExprs ≤ walkFuel ∧
            ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) →
              x ∈ k :: visited ∨ x ∈ todo := by
          intro v hv ci hlv
          rcases List.mem_cons.mp hv with rfl | hv'
          · rw [hlk] at hlv; exact nomatch hlv
          · obtain ⟨hn, hx⟩ := hclosed v hv' ci hlv
            refine ⟨hn, fun x hstep => ?_⟩
            rcases hx x hstep with hvx | htx
            · exact Or.inl (List.mem_cons_of_mem k hvx)
            · rcases List.mem_cons.mp htx with rfl | htx'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr htx'
        obtain ⟨visited', hwf', hnd', hmem', hsubV, hsubT, hreach', hcl', hcost'⟩ :=
          refClosureTrie_spec look roots fuel todo (cl.insert k ()) goBudget (k :: visited)
            hwf1 hnd1 hmem1 hreachV1 hreachT1 hclosed1 h
        rw [costSum_cons, hcostK, Nat.zero_add] at hcost'
        refine ⟨visited', hwf', hnd', hmem',
          fun x hx => hsubV x (List.mem_cons_of_mem k hx), ?_, hreach', hcl', hcost'⟩
        intro x hx
        rcases List.mem_cons.mp hx with hxk | hx'
        · rw [hxk]; exact hsubV k List.mem_cons_self
        · exact hsubT x hx'
      | some ci =>
        simp only [hlk, constantInfoRefExprsFO_eq, constantInfoRefKeysFO_eq] at h
        let res := collectExprKeysList ci.refExprs (cl.insert k ()) [] 0 0
        have ⟨_, _, haccExpr, hnodes, hcap⟩ :
            res.1.WF ∧
            (∀ k', res.1.contains k' = true ↔ (cl.insert k ()).contains k' = true ∨ ∃ e ∈ ci.refExprs, ExprKeyMem k' e) ∧
            (∀ k', k' ∈ res.2.1 ↔ k' ∈ ([] : List (Key md)) ∨ ((∃ e ∈ ci.refExprs, ExprKeyMem k' e) ∧ (cl.insert k ()).contains k' = false)) ∧
            res.2.2.1 = 0 + exprListNodes ci.refExprs ∧
            res.2.2.2 = 0 + exprListKeyCap ci.refExprs :=
          collectExprKeysList_spec ci.refExprs (cl.insert k ()) [] 0 0 hwf1
        have hnodesEq : res.2.2.1 = exprListNodes ci.refExprs := by rw [hnodes]; omega
        have hcapEq : res.2.2.2 = exprListKeyCap ci.refExprs := by rw [hcap]; omega
        change (if (decide (res.2.2.1 ≤ walkFuel) &&
            decide (ci.refKeys.length + res.2.2.2 ≤ goBudget)) = true then
              refClosureTrie look fuel (ci.refKeys ++ res.2.1 ++ todo)
                (cl.insert k ()) (goBudget - (ci.refKeys.length + res.2.2.2))
            else none) = some cl' at h
        have hcond : (decide (res.2.2.1 ≤ walkFuel) &&
            decide (ci.refKeys.length + res.2.2.2 ≤ goBudget)) = true := by
          cases hcnd : (decide (res.2.2.1 ≤ walkFuel) &&
              decide (ci.refKeys.length + res.2.2.2 ≤ goBudget)) with
          | true => rfl
          | false =>
            rw [hcnd] at h
            exact nomatch h
        rw [hcond] at h
        simp only [↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hnodesLe, hcostLe⟩ := hcond
        rw [hnodesEq] at hnodesLe
        rw [hcapEq] at hcostLe
        have hcostK : keyStepCost look k = ci.refKeys.length + exprListKeyCap ci.refExprs := by
          simp [keyStepCost, hlk]
        have hreachT1 : ∀ x ∈ ci.refKeys ++ res.2.1 ++ todo, RefReach look roots x := by
          intro x hx
          simp only [List.mem_append] at hx
          rcases hx with (h1 | h2) | h3
          · exact .step hkReach hlk (Or.inl h1)
          · have h2' := (haccExpr x).mp h2
            rcases h2' with hnil | ⟨hexpr, _⟩
            · exact nomatch hnil
            · exact .step hkReach hlk (Or.inr hexpr)
          · exact hreachT x (List.mem_cons_of_mem k h3)
        have hclosed1 : ∀ v ∈ k :: visited, ∀ ci', look v = some ci' →
            exprListNodes ci'.refExprs ≤ walkFuel ∧
            ∀ x, (x ∈ ci'.refKeys ∨ ∃ e ∈ ci'.refExprs, ExprKeyMem x e) →
              x ∈ k :: visited ∨ x ∈ ci.refKeys ++ res.2.1 ++ todo := by
          intro v hv ci' hlv
          rcases List.mem_cons.mp hv with hvk | hv'
          · rw [hvk, hlk] at hlv
            obtain rfl := Option.some.inj hlv
            refine ⟨hnodesLe, fun x hstep => ?_⟩
            rcases hstep with h1 | h2
            · exact Or.inr (by simp [h1])
            · cases hc1 : (cl.insert k ()).contains x with
              | true => exact Or.inl ((hmem1 x).mp hc1)
              | false =>
                have hxAcc : x ∈ res.2.1 := (haccExpr x).mpr (Or.inr ⟨h2, hc1⟩)
                exact Or.inr (by simp [hxAcc])
          · obtain ⟨hn, hx⟩ := hclosed v hv' ci' hlv
            refine ⟨hn, fun x hstep => ?_⟩
            rcases hx x hstep with hvx | htx
            · exact Or.inl (List.mem_cons_of_mem k hvx)
            · rcases List.mem_cons.mp htx with rfl | htx'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (by simp [htx'])
        obtain ⟨visited', hwf', hnd', hmem', hsubV, hsubT, hreach', hcl', hcost'⟩ :=
          refClosureTrie_spec look roots fuel (ci.refKeys ++ res.2.1 ++ todo)
            (cl.insert k ()) (goBudget - (ci.refKeys.length + res.2.2.2)) (k :: visited)
            hwf1 hnd1 hmem1 hreachV1 hreachT1 hclosed1 h
        rw [costSum_cons, hcostK, hcapEq] at hcost'
        refine ⟨visited', hwf', hnd', hmem',
          fun x hx => hsubV x (List.mem_cons_of_mem k hx), ?_, hreach', hcl', by omega⟩
        intro x hx
        rcases List.mem_cons.mp hx with hxk | hx'
        · rw [hxk]; exact hsubV k List.mem_cons_self
        · exact hsubT x (by simp [hx'])

/-- Removing a single key `k` from `l.filter (!s.contains ·)` by inserting `k` into `s`
drops `costSum` by exactly `keyStepCost look k`. -/
private theorem costSum_filter_insert (look : Key md → Option (ConstantInfo md)) :
    ∀ (l : List (Key md)), l.Nodup →
      ∀ (s : Std.HashSet (Key md)) (k : Key md),
        k ∈ l → s.contains k = false →
        costSum look (l.filter (fun x => !(s.insert k).contains x)) + keyStepCost look k =
          costSum look (l.filter (fun x => !s.contains x))
  | [], _, _, _, hk, _ => nomatch hk
  | a :: rest, hnd, s, k, hk, hns => by
    rw [List.nodup_cons] at hnd
    obtain ⟨haNot, hndRest⟩ := hnd
    rcases List.mem_cons.mp hk with rfl | hkRest
    · have hfiltEq : rest.filter (fun x => !(s.insert k).contains x) =
          rest.filter (fun x => !s.contains x) := by
        apply list_filter_congr
        intro x hx
        have hne : k ≠ x := fun heq => haNot (heq ▸ hx)
        simp only [Std.HashSet.contains_insert, beq_eq_false_iff_ne.mpr hne, Bool.false_or]
      have hself : (s.insert k).contains k = true := by
        simp [Std.HashSet.contains_insert]
      simp only [List.filter_cons, hself, hns, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, costSum_cons, hfiltEq]
      omega
    · have hne : k ≠ a := fun heq => haNot (heq ▸ hkRest)
      have hca : (s.insert k).contains a = s.contains a := by
        simp only [Std.HashSet.contains_insert, beq_eq_false_iff_ne.mpr hne, Bool.false_or]
      have ih := costSum_filter_insert look rest hndRest s k hkRest hns
      simp only [List.filter_cons, hca]
      cases hsc : s.contains a with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | false =>
        simp only [Bool.not_false, ↓reduceIte, costSum_cons]
        omega

/-- Closure invariant for `refClosureGo`: every key in `seen` has its `look`-neighbors
in `seen ∪ todo`. -/
private def GoSeenClosed (look : Key md → Option (ConstantInfo md))
    (todo : List (Key md)) (seen : Std.HashSet (Key md)) : Prop :=
  ∀ k, seen.contains k = true → ∀ ci, look k = some ci →
    ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) →
      seen.contains x = true ∨ x ∈ todo

private theorem refClosureGo_complete (look : Key md → Option (ConstantInfo md))
    (visited : List (Key md)) (hnd : visited.Nodup)
    (hclosedV : ∀ k ∈ visited, ∀ ci, look k = some ci →
      exprListNodes ci.refExprs ≤ walkFuel ∧
      ∀ x, (x ∈ ci.refKeys ∨ ∃ e ∈ ci.refExprs, ExprKeyMem x e) → x ∈ visited) :
    ∀ (n : Nat) (todo : List (Key md)) (seen : Std.HashSet (Key md)),
      (∀ k ∈ todo, k ∈ visited) →
      (∀ k, seen.contains k = true → k ∈ visited) →
      todo.length + costSum look (visited.filter (fun x => !seen.contains x)) ≤ n →
      GoSeenClosed look todo seen →
      let seen_f := refClosureGo look n todo seen
      (∀ k, (seen.contains k = true ∨ k ∈ todo) → seen_f.contains k = true) ∧
      GoSeenClosed look [] seen_f
  | 0, [], seen, _, _, _, hsc =>
    ⟨fun _ hk => hk.elim id (fun h => nomatch h), hsc⟩
  | _ + 1, [], seen, _, _, _, hsc =>
    ⟨fun _ hk => hk.elim id (fun h => nomatch h), hsc⟩
  | 0, _ :: _, _, _, _, hpot, _ => by
    simp only [List.length_cons] at hpot
    omega
  | n + 1, k :: todo, seen, hsubT, hsubS, hpot, hsc => by
    simp only [refClosureGo]
    cases hc : seen.contains k with
    | true =>
      simp only [↓reduceIte]
      have hsc' : GoSeenClosed look todo seen := by
        intro v hv ci hlv x hstep
        rcases hsc v hv ci hlv x hstep with hsx | htx
        · exact Or.inl hsx
        · rcases List.mem_cons.mp htx with rfl | htx'
          · exact Or.inl hc
          · exact Or.inr htx'
      have ⟨hcov, hscf⟩ := refClosureGo_complete look visited hnd hclosedV n todo seen
        (fun x hx => hsubT x (List.mem_cons_of_mem k hx))
        hsubS
        (by simp only [List.length_cons] at hpot; omega)
        hsc'
      refine ⟨?_, hscf⟩
      intro x hx
      apply hcov
      rcases hx with hsx | htx
      · exact Or.inl hsx
      · rcases List.mem_cons.mp htx with rfl | htx'
        · exact Or.inl hc
        · exact Or.inr htx'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hkV : k ∈ visited := hsubT k List.mem_cons_self
      have hdrop := costSum_filter_insert look visited hnd seen k hkV hc
      have hsubS1 : ∀ x, (seen.insert k).contains x = true → x ∈ visited := by
        intro x hx
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx'
        · exact hkV
        · exact hsubS x hx'
      cases hlk : look k with
      | none =>
        have hcost0 : keyStepCost look k = 0 := by simp [keyStepCost, hlk]
        have hpot' : todo.length +
            costSum look (visited.filter (fun x => !(seen.insert k).contains x)) ≤ n := by
          simp only [List.length_cons] at hpot
          omega
        have hsc' : GoSeenClosed look todo (seen.insert k) := by
          intro v hv ci hlv x hstep
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with rfl | hv'
          · rw [hlk] at hlv; exact nomatch hlv
          · rcases hsc v hv' ci hlv x hstep with hsx | htx
            · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hsx
            · rcases List.mem_cons.mp htx with rfl | htx'
              · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
              · exact Or.inr htx'
        have ⟨hcov, hscf⟩ := refClosureGo_complete look visited hnd hclosedV n todo (seen.insert k)
          (fun x hx => hsubT x (List.mem_cons_of_mem k hx))
          hsubS1 hpot' hsc'
        refine ⟨?_, hscf⟩
        intro x hx
        apply hcov
        rcases hx with hsx | htx
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hsx
        · rcases List.mem_cons.mp htx with rfl | htx'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr htx'
      | some ci =>
        have ⟨hnodesLe, hstepV⟩ := hclosedV k hkV ci hlk
        have hcostK : keyStepCost look k = ci.refKeys.length + exprListKeyCap ci.refExprs := by
          simp [keyStepCost, hlk]
        have hlenCK := constKeysOf_length_le ci.refExprs
        have hpot' : (ci.refKeys ++ constKeysOf ci.refExprs ++ todo).length +
            costSum look (visited.filter (fun x => !(seen.insert k).contains x)) ≤ n := by
          simp only [List.length_append, List.length_cons] at hpot ⊢
          omega
        have hsubT' : ∀ x ∈ ci.refKeys ++ constKeysOf ci.refExprs ++ todo, x ∈ visited := by
          intro x hx
          simp only [List.mem_append] at hx
          rcases hx with (h1 | h2) | h3
          · exact hstepV x (Or.inl h1)
          · exact hstepV x (Or.inr (mem_constKeysOf_imp h2))
          · exact hsubT x (List.mem_cons_of_mem k h3)
        have hsc' : GoSeenClosed look (ci.refKeys ++ constKeysOf ci.refExprs ++ todo)
            (seen.insert k) := by
          intro v hv ci' hlv x hstep
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with rfl | hv'
          · rw [hlk] at hlv
            obtain rfl := Option.some.inj hlv
            right
            rcases hstep with h1 | ⟨e, he, hmem⟩
            · simp [h1]
            · have hxCK := constKeysOf_complete hnodesLe he hmem
              simp [hxCK]
          · rcases hsc v hv' ci' hlv x hstep with hsx | htx
            · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hsx
            · rcases List.mem_cons.mp htx with rfl | htx'
              · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
              · exact Or.inr (by simp [htx'])
        have ⟨hcov, hscf⟩ := refClosureGo_complete look visited hnd hclosedV n
          (ci.refKeys ++ constKeysOf ci.refExprs ++ todo) (seen.insert k)
          hsubT' hsubS1 hpot' hsc'
        refine ⟨?_, hscf⟩
        intro x hx
        apply hcov
        rcases hx with hsx | htx
        · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true]; exact Or.inr hsx
        · rcases List.mem_cons.mp htx with rfl | htx'
          · left; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]; exact Or.inl rfl
          · exact Or.inr (by simp [htx'])

private theorem refReach_in_goSeen {look : Key md → Option (ConstantInfo md)}
    {roots : List (Key md)} {seen : Std.HashSet (Key md)}
    (hroots : ∀ k ∈ roots, seen.contains k = true)
    (hclosed : GoSeenClosed look [] seen)
    {k : Key md} (hr : RefReach look roots k) :
    seen.contains k = true := by
  induction hr with
  | root hk => exact hroots _ hk
  | step _ hlk hstep ih =>
    exact (hclosed _ ih _ hlk _ hstep).elim id (fun h => nomatch h)

/-! ## Main soundness theorem -/

/-- **Soundness of `evidenceLocalTrie`**: whenever the pure `KeyTrie` locality
check accepts, `Ix.Kernel.evidenceLocal` accepts as well. -/
theorem evidenceLocalTrie_sound (look : Key md → Option (ConstantInfo md))
    (c : Key md) (annVal : Expr md) (proofs : List (Expr md))
    (h : evidenceLocalTrie look c annVal proofs = true) :
    evidenceLocal look c annVal proofs = true := by
  unfold evidenceLocalTrie at h
  simp only [evidenceDepKeysFO_eq] at h
  let annR := collectExprKeys annVal (KeyTrie.empty : KeyTrie md Unit) [] 0 0
  have ⟨_, _, hAnnAcc, hAnnNodes, hAnnCap⟩ :
      annR.1.WF ∧
      (∀ k, annR.1.contains k = true ↔ (KeyTrie.empty : KeyTrie md Unit).contains k = true ∨ ExprKeyMem k annVal) ∧
      (∀ k, k ∈ annR.2.1 ↔ k ∈ ([] : List (Key md)) ∨ (ExprKeyMem k annVal ∧ (KeyTrie.empty : KeyTrie md Unit).contains k = false)) ∧
      annR.2.2.1 = 0 + exprNodes annVal ∧
      annR.2.2.2 = 0 + exprKeyCap annVal :=
    collectExprKeys_spec annVal (KeyTrie.empty : KeyTrie md Unit) [] 0 0 KeyTrie.WF_empty
  have hAnnNodes' : annR.2.2.1 = exprNodes annVal := by rw [hAnnNodes]; omega
  have hAnnCap' : annR.2.2.2 = exprKeyCap annVal := by rw [hAnnCap]; omega
  let deps := evidenceDepKeys c
  let initCost := annR.2.2.2 + deps.length
  change (if (decide (annR.2.2.1 ≤ walkFuel) && decide (initCost ≤ walkFuel)) = true then
      match refClosureTrie look walkFuel (annR.2.1 ++ deps) .empty (walkFuel - initCost) with
      | none => false
      | some cl => allProofsIn cl c annVal proofs
    else false) = true at h
  have hguard : (decide (annR.2.2.1 ≤ walkFuel) && decide (initCost ≤ walkFuel)) = true := by
    cases hg : (decide (annR.2.2.1 ≤ walkFuel) && decide (initCost ≤ walkFuel)) with
    | true => rfl
    | false =>
      rw [hg] at h
      exact nomatch h
  rw [hguard] at h
  simp only [↓reduceIte] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
  obtain ⟨hNodesLe, hInitLe⟩ := hguard
  rw [hAnnNodes'] at hNodesLe
  cases hrc : refClosureTrie look walkFuel (annR.2.1 ++ deps) .empty (walkFuel - initCost) with
  | none =>
    rw [hrc] at h
    exact nomatch h
  | some cl =>
    rw [hrc] at h
    dsimp only at h
    rw [allProofsIn_eq] at h
    have hmem0 : ∀ k, (KeyTrie.empty : KeyTrie md Unit).contains k = true ↔ k ∈ ([] : List (Key md)) := by
      intro k
      simp [KeyTrie.contains_empty]
    obtain ⟨visited, _, hnd, hmemV, _, hsubInit, hreachV, hclosedV, hcostV⟩ :=
      refClosureTrie_spec look (annR.2.1 ++ deps) walkFuel (annR.2.1 ++ deps)
        .empty (walkFuel - initCost) [] KeyTrie.WF_empty List.nodup_nil hmem0
        (fun _ hk => nomatch hk) (fun _ hk => .root hk) (fun _ hk => nomatch hk) hrc
    rw [costSum_nil, Nat.zero_add] at hcostV
    -- `annVal.constKeyList` and `annR.2.1` contain the exact same keys.
    have hAnnKeyIff : ∀ k, k ∈ annR.2.1 ↔ ExprKeyMem k annVal := by
      intro k
      rw [hAnnAcc k]
      simp [KeyTrie.contains_empty]
    have hRootsEq : ∀ k, k ∈ annR.2.1 ++ deps ↔ k ∈ annVal.constKeyList ++ deps := by
      intro k
      simp only [List.mem_append, hAnnKeyIff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl (constKeyList_complete hNodesLe h1)
        · exact Or.inr h2
      · rintro (h1 | h2)
        · exact Or.inl (mem_constKeyList_imp h1)
        · exact Or.inr h2
    -- Length of `annVal.constKeyList ++ deps` is bounded by `initCost`.
    have hRootLen : (annVal.constKeyList ++ deps).length ≤ initCost := by
      have hlen1 : annVal.constKeyList.length ≤ exprKeyCap annVal := by
        have := constKeysOf_length_le [annVal]
        simpa [Expr.constKeyList, exprListKeyCap] using this
      simp only [List.length_append, initCost, hAnnCap']
      omega
    -- Initial filter over `{}` is `visited` itself.
    have hFiltEmpty : visited.filter (fun x => !({} : Std.HashSet (Key md)).contains x) = visited := by
      apply list_filter_all_true
      intro x _
      simp
    have hPot0 : (annVal.constKeyList ++ deps).length +
        costSum look (visited.filter (fun x => !({} : Std.HashSet (Key md)).contains x)) ≤
        walkFuel := by
      rw [hFiltEmpty]
      omega
    have ⟨hGoCov, hGoClosed⟩ := refClosureGo_complete look visited hnd hclosedV walkFuel
      (annVal.constKeyList ++ deps) {}
      (fun k hk => hsubInit k ((hRootsEq k).mpr hk))
      (fun k hk => by simp at hk)
      hPot0
      (fun k hk => by simp at hk)
    -- Every key in `cl` is contained in `refClosureGo`.
    have hClSubGo : ∀ k, cl.contains k = true →
        (refClosureGo look walkFuel (annVal.constKeyList ++ deps) {}).contains k = true := by
      intro k hk
      have hkV : k ∈ visited := (hmemV k).mp hk
      have hr1 : RefReach look (annR.2.1 ++ deps) k := hreachV k hkV
      have hr2 : RefReach look (annVal.constKeyList ++ deps) k :=
        refReach_of_sub (fun x hx => (hRootsEq x).mp hx) hr1
      exact refReach_in_goSeen (fun x hx => hGoCov x (Or.inr hx)) hGoClosed hr2
    -- Conclude `evidenceLocal`.
    unfold evidenceLocal
    rw [List.all_eq_true] at h
    rw [List.all_eq_true]
    intro p hp
    rw [List.all_eq_true]
    intro k hk
    exact hClSubGo k (exprKeysIn_sound (h p hp) (mem_constKeyList_imp hk))

end Ix.Kernel
