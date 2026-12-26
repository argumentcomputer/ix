import IxCC.Src.Syntax
import IxCC.Src.Proof.NatMap

/-! # Shared terms: expansion and the constants it can mention

`Shared.expand` builds each entry once from the entries below it; every constant the expanded
term mentions is among the constants of the entries and the root (`Shared.consts_expand`), which
`Shared.consts` enumerates visiting each stored node once. -/

namespace IxCC.Src

namespace NatMap

/-- A value found after inserting `x` is `x` or was there before. -/
theorem get?_setF_some {α : Type} {x : α} :
    ∀ (fuel : Nat) (m : NatMap α) (k j : Nat) {w : α},
      (setF fuel m k (some x)).get? j = some w → w = x ∨ m.get? j = some w
  | 0, m, _, j, w, h => by
    rw [get?_parts m j]
    unfold setF at h
    generalize m.parts = p at h ⊢
    obtain ⟨v, z, o⟩ := p
    simp only [get?_node_eq] at h ⊢
    split at h
    · exact Or.inl (Option.some.inj h).symm
    · next hj => exact Or.inr (by simp only [hj, Bool.false_eq_true, ↓reduceIte]; exact h)
  | fuel + 1, m, k, j, w, h => by
    rw [get?_parts m j]
    rw [setF_succ_eq] at h
    generalize m.parts = p at h ⊢
    obtain ⟨v, z, o⟩ := p
    dsimp only at h ⊢
    split at h
    · simp only [get?_node_eq] at h
      split at h
      · exact Or.inl (Option.some.inj h).symm
      · next hj => exact Or.inr (by simp only [hj, Bool.false_eq_true, ↓reduceIte]; exact h)
    · split at h
      · simp only [get?_node_eq] at h
        split at h
        · next hj => exact Or.inr (by simp only [hj, ↓reduceIte]; exact h)
        · next hj =>
          split at h
          · next he =>
            rcases get?_setF_some fuel z (k / 2) (j / 2) h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (by simp only [hj, he, Bool.false_eq_true, ↓reduceIte]; exact h')
          · next he => exact Or.inr (by simp only [hj, he, Bool.false_eq_true, ↓reduceIte]; exact h)
      · simp only [get?_node_eq] at h
        split at h
        · next hj => exact Or.inr (by simp only [hj, ↓reduceIte]; exact h)
        · next hj =>
          split at h
          · next he => exact Or.inr (by simp only [hj, he, Bool.false_eq_true, ↓reduceIte]; exact h)
          · next he =>
            rcases get?_setF_some fuel o (k / 2) (j / 2) h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (by simp only [hj, he, Bool.false_eq_true, ↓reduceIte]; exact h')

end NatMap

namespace STerm

theorem mentions_expand {env : NatMap Term} {c : CId} :
    ∀ (t : STerm), (t.expand env).mentions c = true →
      t.mentions c = true ∨ ∃ i u, env.get? i = some u ∧ u.mentions c = true
  | .var _, h | .sort _, h | .natLit _, h | .strLit _, h => by simp [expand, Term.mentions] at h
  | .const _ _, h => Or.inl (by simpa [expand, Term.mentions, mentions] using h)
  | .app f a _ _, h => by
    simp only [expand, Term.mentions, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases mentions_expand f h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
    · rcases mentions_expand a h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | .lam _ d t, h | .pi _ d t, h => by
    simp only [expand, Term.mentions, Bool.or_eq_true] at h
    rcases h with h | h
    · rcases mentions_expand d h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
    · rcases mentions_expand t h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | .letE _ _ _ t v b, h => by
    simp only [expand, Term.mentions, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rcases mentions_expand t h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
    · rcases mentions_expand v h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
    · rcases mentions_expand b h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | .proj s _ e, h => by
    simp only [expand, Term.mentions, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (by simp [mentions, h])
    · rcases mentions_expand e h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | .ref i, h => by
    simp only [expand] at h
    cases hg : env.get? i with
    | none => rw [hg] at h; simp [Term.unreadProof, Term.mentions] at h
    | some u => rw [hg] at h; exact Or.inr ⟨i, u, hg, h⟩

private theorem mem_addConst {c x : CId} {acc : List CId} (hx : x ∈ acc) :
    x ∈ (if acc.contains c then acc else c :: acc) := by
  split
  · exact hx
  · exact List.mem_cons_of_mem _ hx

private theorem self_mem_addConst {c : CId} {acc : List CId} :
    c ∈ (if acc.contains c then acc else c :: acc) := by
  split
  · next hin => exact List.contains_iff_mem.1 hin
  · exact List.mem_cons_self

/-- `consts` extends `acc` with every constant `t` itself mentions. -/
theorem consts_sound :
    ∀ (t : STerm) (acc : List CId),
      (∀ x ∈ acc, x ∈ t.consts acc) ∧ ∀ c, t.mentions c = true → c ∈ t.consts acc
  | .var _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ | .ref _, _ =>
    ⟨fun _ h => h, fun _ h => by simp [mentions] at h⟩
  | .const d _, acc => by
    refine ⟨fun x hx => mem_addConst hx, fun c hc => ?_⟩
    have hcd : c = d := by simpa [mentions] using hc
    subst hcd
    exact self_mem_addConst
  | .app f a _ _, acc => by
    simp only [consts, forceThen_eq]
    obtain ⟨hf1, hf2⟩ := consts_sound f acc
    obtain ⟨ha1, ha2⟩ := consts_sound a (f.consts acc)
    refine ⟨fun x hx => ha1 x (hf1 x hx), fun c hc => ?_⟩
    simp only [mentions, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact ha1 c (hf2 c hc)
    · exact ha2 c hc
  | .lam _ d t, acc | .pi _ d t, acc => by
    simp only [consts, forceThen_eq]
    obtain ⟨hd1, hd2⟩ := consts_sound d acc
    obtain ⟨ht1, ht2⟩ := consts_sound t (d.consts acc)
    refine ⟨fun x hx => ht1 x (hd1 x hx), fun c hc => ?_⟩
    simp only [mentions, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact ht1 c (hd2 c hc)
    · exact ht2 c hc
  | .letE _ _ _ t v b, acc => by
    simp only [consts, forceThen_eq]
    obtain ⟨ht1, ht2⟩ := consts_sound t acc
    obtain ⟨hv1, hv2⟩ := consts_sound v (t.consts acc)
    obtain ⟨hb1, hb2⟩ := consts_sound b (v.consts (t.consts acc))
    refine ⟨fun x hx => hb1 x (hv1 x (ht1 x hx)), fun c hc => ?_⟩
    simp only [mentions, Bool.or_eq_true] at hc
    rcases hc with (hc | hc) | hc
    · exact hb1 c (hv1 c (ht2 c hc))
    · exact hb1 c (hv2 c hc)
    · exact hb2 c hc
  | .proj s _ e, acc => by
    obtain ⟨he1, he2⟩ := consts_sound e (if acc.contains s then acc else s :: acc)
    refine ⟨fun x hx => he1 x (mem_addConst hx), fun c hc => ?_⟩
    simp only [mentions, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc
    · exact he1 _ self_mem_addConst
    · exact he2 c hc

theorem expand_ofTerm (env : NatMap Term) : ∀ t : Term, (STerm.ofTerm t).expand env = t
  | .var _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a _ _ => by
    simp only [ofTerm, expand, expand_ofTerm env f, expand_ofTerm env a]
  | .lam _ d t | .pi _ d t => by
    simp only [ofTerm, expand, expand_ofTerm env d, expand_ofTerm env t]
  | .letE _ _ _ t v b => by
    simp only [ofTerm, expand, expand_ofTerm env t, expand_ofTerm env v, expand_ofTerm env b]
  | .proj _ _ e => by simp only [ofTerm, expand, expand_ofTerm env e]

theorem refsBelow_ofTerm (n : Nat) : ∀ t : Term, (STerm.ofTerm t).refsBelow n = true
  | .var _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a _ _ => by
    simp only [ofTerm, refsBelow, refsBelow_ofTerm n f, refsBelow_ofTerm n a, Bool.and_self]
  | .lam _ d t | .pi _ d t => by
    simp only [ofTerm, refsBelow, refsBelow_ofTerm n d, refsBelow_ofTerm n t, Bool.and_self]
  | .letE _ _ _ t v b => by
    simp only [ofTerm, refsBelow, refsBelow_ofTerm n t, refsBelow_ofTerm n v,
      refsBelow_ofTerm n b, Bool.and_self]
  | .proj _ _ e => by simp only [ofTerm, refsBelow, refsBelow_ofTerm n e]

end STerm

namespace Shared

/-- Every entry `expandFrom` adds mentions only constants that an entry, or a term already in
`env`, mentions. -/
theorem expandFrom_get {c : CId} (P : Prop) :
    ∀ (es : List STerm) (n : Nat) (env : NatMap Term),
      (∀ i u, env.get? i = some u → u.mentions c = true → P) →
      (∀ e ∈ es, e.mentions c = true → P) →
      ∀ i u, (expandFrom es n env).get? i = some u → u.mentions c = true → P
  | [], _, _, henv, _, i, u, hg, hm => henv i u hg hm
  | e :: es, n, env, henv, hes, i, u, hg, hm => by
    refine expandFrom_get P es (n + 1) _ ?_ (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
      i u hg hm
    intro j w hj hw
    rcases NatMap.get?_setF_some (n + 1) env n j hj with rfl | hj
    · rcases STerm.mentions_expand e hw with h | ⟨k, v, hk, hv⟩
      · exact hes e List.mem_cons_self h
      · exact henv k v hk hv
    · exact henv j w hj hw

/-- The constants `s.expand` mentions are among those of its entries and root. -/
theorem mentions_expand {s : Shared} {c : CId} (h : s.expand.mentions c = true) :
    s.root.mentions c = true ∨ ∃ e ∈ s.entries, e.mentions c = true := by
  rcases STerm.mentions_expand s.root h with h | ⟨i, u, hg, hm⟩
  · exact Or.inl h
  · exact Or.inr (expandFrom_get (∃ e ∈ s.entries, e.mentions c = true) s.entries 0 .leaf
      (fun j w hj _ => by simp [NatMap.get?] at hj) (fun e he hm => ⟨e, he, hm⟩) i u hg hm)

theorem foldl_consts :
    ∀ (es : List STerm) (acc : List CId),
      (∀ x ∈ acc, x ∈ es.foldl (fun acc e => e.consts acc) acc) ∧
      ∀ e ∈ es, ∀ c, e.mentions c = true → c ∈ es.foldl (fun acc e => e.consts acc) acc
  | [], _ => ⟨fun _ h => h, fun _ he => by cases he⟩
  | e :: es, acc => by
    obtain ⟨he1, he2⟩ := STerm.consts_sound e acc
    obtain ⟨hs1, hs2⟩ := foldl_consts es (e.consts acc)
    refine ⟨fun x hx => hs1 x (he1 x hx), fun e' he' c hc => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hs1 c (he2 c hc)
    · exact hs2 e' he' c hc

theorem consts_go :
    ∀ (es : List STerm) (acc : List CId),
      consts.go es acc = es.foldl (fun acc e => e.consts acc) acc
  | [], _ => rfl
  | e :: es, acc => by
    simp only [consts.go, forceThen_eq, List.foldl_cons]
    exact consts_go es _

/-- **Every constant `s.expand` mentions is in `s.consts`**, which visits each stored node
once, whatever the size of the expansion. -/
theorem consts_expand {s : Shared} {c : CId} (h : s.expand.mentions c = true) :
    c ∈ s.consts := by
  rw [consts, consts_go]
  obtain ⟨hs1, hs2⟩ := foldl_consts s.entries (s.root.consts [])
  rcases mentions_expand h with h | ⟨e, he, hm⟩
  · exact hs1 c ((STerm.consts_sound s.root []).2 c h)
  · exact hs2 e he c hm

theorem expandFrom_append :
    ∀ (es es' : List STerm) (n : Nat) (env : NatMap Term),
      expandFrom (es ++ es') n env = expandFrom es' (n + es.length) (expandFrom es n env)
  | [], _, _, _ => rfl
  | e :: es, es', n, env => by
    simp only [List.cons_append, expandFrom, List.length_cons]
    rw [expandFrom_append es es' (n + 1)]
    congr 1
    omega

theorem expand_ofTerm (t : Term) : (ofTerm t).expand = t :=
  STerm.expand_ofTerm _ t

theorem wellScoped_ofTerm (t : Term) : (ofTerm t).wellScoped = true := by
  simp only [wellScoped, ofTerm, wellScoped.go, STerm.refsBelow_ofTerm, Bool.and_self]

end Shared

end IxCC.Src
