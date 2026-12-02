module

public import IxCK.Kernel.Env.KeyTrie

@[expose] public section

/-!
# Lawfulness of `KeyTrie`

Proves `find?_empty`, `find?_insert`, `contains_empty`, and `contains_insert`
for `Ix.Kernel.KeyTrie` (covering `AddrTrie`, `RoleTrie`, `KeyNode`,
and `IdTrie`) using only standard Lean core (`Init`).
-/

namespace Ix.Kernel

/-! ## `Nat.beq` and `addressEq` lawfulness -/

theorem natBeq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · simp [Nat.ne_of_beq_eq_false h]
  · simp [Nat.eq_of_beq_eq_true h]

theorem natBeq_eq_true (a b : Nat) : (Nat.beq a b = true) ↔ a = b := by
  rw [natBeq_eq_beq, beq_iff_eq]

theorem natBeq_refl (a : Nat) : Nat.beq a a = true := by
  rw [natBeq_eq_beq]; exact beq_self_eq_true a

theorem natBeq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [natBeq_eq_beq]; exact beq_false_of_ne h

theorem uint8ListEq_eq : ∀ (xs ys : List UInt8), uint8ListEq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [uint8ListEq, uint8ListEq_eq xs ys]
    by_cases hxy : x = y
    · subst hxy
      simp only [natBeq_refl, Bool.true_and]
      by_cases hxs : xs = ys <;> simp [hxs]
    · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt8.toNat_inj.mp h)
      simp [natBeq_eq_false_of_ne hne, hxy]

theorem addressEq_eq (a b : Address) : addressEq a b = decide (a = b) := by
  unfold addressEq
  rw [uint8ListEq_eq]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  by_cases h : la = lb
  · subst h; simp
  · simp [h]

theorem addressEq_iff {a b : Address} : addressEq a b = true ↔ a = b := by
  rw [addressEq_eq, decide_eq_true_iff]

@[simp] theorem roleEqFO_eq (a b : Role) : roleEqFO a b = (a == b) := by
  unfold roleEqFO
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toIdx ≠ b.toIdx := fun heq => h (Role.toIdx_inj heq)
    simp [natBeq_eq_false_of_ne hne, beq_false_of_ne h]

@[simp] theorem crumbEqFO_eq (a b : Crumb) : crumbEqFO a b = (a == b) := by
  cases a <;> cases b <;> rfl

private def derivedOfTagArg (t a : Nat) : Option Derived :=
  match t with
  | 0 => some .model | 1 => some .impl | 2 => some .tag | 3 => some .auxFamily
  | 4 => some (.member a) | 5 => some (.ctor a) | 6 => some .recursor | 7 => some (.iota a)
  | 8 => some .eta | 9 => some .unitlike | 10 => some (.projModel a) | 11 => some .projIota
  | 12 => some (.projFn a) | 13 => some .projTable | 14 => some (.pack a)
  | 15 => some (.unpack a) | 16 => some (.unpackPack a) | 17 => some (.packUnpack a)
  | 18 => some (.congrPack a) | 19 => some .unpackAll | 20 => some .packUnpackAll
  | 21 => some .implRec | _ => none

private theorem derivedOfTagArg_self (d : Derived) :
    derivedOfTagArg (derivedTag d) (derivedArg d) = some d := by
  cases d <;> rfl

private theorem derived_eq_of_tag_arg {a b : Derived}
    (ht : derivedTag a = derivedTag b) (ha : derivedArg a = derivedArg b) : a = b := by
  have h1 := derivedOfTagArg_self a
  rw [ht, ha, derivedOfTagArg_self] at h1
  exact (Option.some.inj h1).symm

@[simp] theorem derivedEqFO_eq (a b : Derived) : derivedEqFO a b = (a == b) := by
  unfold derivedEqFO
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h]
    cases ht : Nat.beq (derivedTag a) (derivedTag b) with
    | false => rfl
    | true =>
      cases ha : Nat.beq (derivedArg a) (derivedArg b) with
      | false => rfl
      | true =>
        exact absurd (derived_eq_of_tag_arg (Nat.eq_of_beq_eq_true ht)
          (Nat.eq_of_beq_eq_true ha)) h

@[simp] theorem derivedListEqFO_eq : ∀ (xs ys : List Derived), derivedListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [derivedListEqFO, derivedEqFO_eq, derivedListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem stringEqFO_eq (a b : String) : stringEqFO a b = (a == b) := by
  unfold stringEqFO
  rw [uint8ListEq_eq, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    have hd : a.toByteArray.data = b.toByteArray.data := Array.toList_inj.mp h
    have hba : a.toByteArray = b.toByteArray := by
      cases h1 : a.toByteArray
      cases h2 : b.toByteArray
      simp_all
    exact String.toByteArray_inj.mp hba
  · intro h; subst h; rfl

@[simp] theorem nameEqFO_eq : ∀ (a b : Name), nameEqFO a b = (a == b)
  | .anonymous, b => by
    cases b with
    | anonymous => exact (beq_self_eq_true Name.anonymous).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .str p₁ s₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str p₂ s₂ =>
      simp only [nameEqFO, stringEqFO_eq, nameEqFO_eq p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.str.injEq]
      exact ⟨fun ⟨hs, hp⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hs, hp⟩⟩
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .num p₁ n₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num p₂ n₂ =>
      simp only [nameEqFO, nameEqFO_eq p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, Name.num.injEq]
      exact ⟨fun ⟨hn, hp⟩ => ⟨hp, hn⟩, fun ⟨hp, hn⟩ => ⟨hn, hp⟩⟩

@[simp] theorem keyIdEqFO_eq {md : Mode} (a b : md.Id) : keyIdEqFO a b = (a == b) := by
  cases md with
  | anon => exact (addressEq_eq a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | «meta» => exact (addressEq_eq a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | source => exact nameEqFO_eq a b

@[simp] theorem keyEqFO_eq : ∀ (a b : Key md), keyEqFO a b = (a == b)
  | .id a, b => by
    cases b with
    | id a₂ =>
      simp only [keyEqFO, keyIdEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Key.id.injEq]
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .role r₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role r₂ =>
      simp only [keyEqFO, roleEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Key.role.injEq]
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .aux k₁ d₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux k₂ d₂ =>
      simp only [keyEqFO, derivedEqFO_eq, keyEqFO_eq k₁ k₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Key.aux.injEq]
      exact ⟨fun ⟨hd, hk⟩ => ⟨hk, hd⟩, fun ⟨hk, hd⟩ => ⟨hd, hk⟩⟩

/-! ## `ByteCursor` crumb-stream injectivity -/

/-- Exact 4-crumb expansion of a single byte (LSB-first 2-bit digits). -/
def crumbsOfByte (b : UInt8) : List Crumb :=
  let n := b.toNat
  [crumbOfNat (n % 4), crumbOfNat ((n / 4) % 4),
   crumbOfNat ((n / 16) % 4), crumbOfNat ((n / 64) % 4)]

/-- Full remaining crumb sequence yielded by a `ByteCursor`. -/
def ByteCursor.toCrumbs : ByteCursor → List Crumb
  | .done rest => rest.flatMap crumbsOfByte
  | .rem3 c1 c2 c3 rest =>
    crumbOfNat c1 :: crumbOfNat c2 :: crumbOfNat c3 :: rest.flatMap crumbsOfByte
  | .rem2 c2 c3 rest =>
    crumbOfNat c2 :: crumbOfNat c3 :: rest.flatMap crumbsOfByte
  | .rem1 c3 rest =>
    crumbOfNat c3 :: rest.flatMap crumbsOfByte

theorem ByteCursor.toCrumbs_of_next_none {cur : ByteCursor}
    (h : cur.next = none) : cur.toCrumbs = [] := by
  cases cur with
  | done rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp only [ByteCursor.next, byteCrumbs4] at h; cases h
  | rem1 _ _ => cases h
  | rem2 _ _ _ => cases h
  | rem3 _ _ _ _ => cases h

theorem ByteCursor.toCrumbs_of_next_some {cur cur' : ByteCursor} {c : Crumb}
    (h : cur.next = some (c, cur')) : cur.toCrumbs = c :: cur'.toCrumbs := by
  cases cur with
  | done rest =>
    cases rest with
    | nil => cases h
    | cons _ _ =>
      simp only [ByteCursor.next, byteCrumbs4, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | rem3 _ _ _ _ =>
    simp only [ByteCursor.next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | rem2 _ _ _ =>
    simp only [ByteCursor.next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | rem1 _ _ =>
    simp only [ByteCursor.next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem crumbOfNat_inj {x y : Nat} (hx : x < 4) (hy : y < 4)
    (h : crumbOfNat x = crumbOfNat y) : x = y := by
  match x, y with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    cases h
  | _ + 4, _ => omega
  | _, _ + 4 => omega

theorem crumbsOfByte_inj {a b : UInt8} (h : crumbsOfByte a = crumbsOfByte b) : a = b := by
  simp only [crumbsOfByte, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 := crumbOfNat_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h0
  have e1 := crumbOfNat_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1
  have e2 := crumbOfNat_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h2
  have e3 := crumbOfNat_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h3
  have ha := UInt8.toNat_lt a
  have hb := UInt8.toNat_lt b
  have hnat : a.toNat = b.toNat := by omega
  exact UInt8.toNat_inj.mp hnat

theorem flatMap_crumbsOfByte_inj : ∀ {xs ys : List UInt8},
    xs.flatMap crumbsOfByte = ys.flatMap crumbsOfByte → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [crumbsOfByte] at h
  | _ :: _, [], h => by simp [crumbsOfByte] at h
  | a :: xs, b :: ys, h => by
    simp only [List.flatMap_cons, crumbsOfByte, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, hrest⟩ := h
    have hab : a = b := crumbsOfByte_inj (by simp only [crumbsOfByte, h0, h1, h2, h3])
    rw [hab, flatMap_crumbsOfByte_inj hrest]

theorem crumbsOfAddress_inj {a b : Address}
    (h : (ByteCursor.ofAddress a).toCrumbs = (ByteCursor.ofAddress b).toCrumbs) : a = b := by
  simp only [ByteCursor.ofAddress, ByteCursor.toCrumbs] at h
  have hlist := flatMap_crumbsOfByte_inj h
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  simp only at hlist
  subst hlist
  rfl

/-! ## `AddrTrie` well-formedness and lawfulness -/

namespace AddrTrie

variable {α : Type}

/-- Reference 1-crumb-at-a-time cursor lookup (spec for unrolled `findGo`). -/
def findCur : ByteCursor → Address → AddrTrie α → Option α
  | _, _, .empty => none
  | _, k, .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
  | cur, k, .here v next =>
    match cur.next with
    | none => some v
    | some _ => findCur cur k next
  | cur, k, .branch c0 c1 c2 c3 =>
    match cur.next with
    | none => none
    | some (.c0, cur') => findCur cur' k c0
    | some (.c1, cur') => findCur cur' k c1
    | some (.c2, cur') => findCur cur' k c2
    | some (.c3, cur') => findCur cur' k c3

/-- Every leaf stored at prefix `p` carries the exact remaining crumb cursor for its key;
`.here` nodes occur only at byte-aligned prefixes wrapping a `.branch`. -/
def WF (p : List Crumb) : AddrTrie α → Prop
  | .empty => True
  | .leaf cur k _ => (ByteCursor.ofAddress k).toCrumbs = p ++ cur.toCrumbs
  | .branch c0 c1 c2 c3 =>
    WF (p ++ [.c0]) c0 ∧ WF (p ++ [.c1]) c1 ∧ WF (p ++ [.c2]) c2 ∧ WF (p ++ [.c3]) c3
  | .here _ next =>
    p.length % 4 = 0 ∧ (∃ c0 c1 c2 c3, next = .branch c0 c1 c2 c3) ∧ WF p next

private theorem flatMap_crumbsOfByte_length :
    ∀ (bs : List UInt8), (bs.flatMap crumbsOfByte).length = 4 * bs.length
  | [] => rfl
  | _ :: rest => by
    simp only [List.flatMap_cons, crumbsOfByte, List.cons_append, List.nil_append,
      List.length_cons, flatMap_crumbsOfByte_length rest]
    omega

private theorem ofAddress_toCrumbs_mod4 (k : Address) :
    (ByteCursor.ofAddress k).toCrumbs.length % 4 = 0 := by
  simp only [ByteCursor.ofAddress, ByteCursor.toCrumbs, flatMap_crumbsOfByte_length]
  omega

theorem WF_empty (p : List Crumb) : (AddrTrie.empty : AddrTrie α).WF p := trivial

theorem WF_mkSingle {p : List Crumb} {c : Crumb} {sub : AddrTrie α}
    (hsub : sub.WF (p ++ [c])) : (mkSingle c sub).WF p := by
  cases c <;> simp [mkSingle, WF, hsub]

private theorem mkSingle_isBranch (c : Crumb) (sub : AddrTrie α) :
    ∃ c0 c1 c2 c3, mkSingle c sub = .branch c0 c1 c2 c3 := by
  cases c <;> exact ⟨_, _, _, _, rfl⟩

theorem WF_mkPair {p : List Crumb} {c₁ c₂ : Crumb} {t₁ t₂ : AddrTrie α}
    (h₁ : t₁.WF (p ++ [c₁])) (h₂ : t₂.WF (p ++ [c₂])) (hne : c₁ ≠ c₂) :
    (mkPair c₁ t₁ c₂ t₂).WF p := by
  cases c₁ <;> cases c₂ <;> first
    | exact absurd rfl hne
    | simp [mkPair, mkSingle, WF, h₁, h₂]

theorem findCur_mkSingle {c : Crumb} {sub : AddrTrie α}
    {cur : ByteCursor} {k : Address} :
    findCur cur k (mkSingle c sub) =
      match cur.next with
      | none => none
      | some (c', cur') => if c' = c then findCur cur' k sub else none := by
  cases h : cur.next with
  | none => cases c <;> simp [mkSingle, findCur, h]
  | some p =>
    obtain ⟨c', cur'⟩ := p
    cases c <;> cases c' <;> simp [mkSingle, findCur, h]

theorem findCur_mkPair {c₁ c₂ : Crumb} {t₁ t₂ : AddrTrie α}
    (hne : c₁ ≠ c₂) {cur : ByteCursor} {k : Address} :
    findCur cur k (mkPair c₁ t₁ c₂ t₂) =
      match cur.next with
      | none => none
      | some (c', cur') =>
        if c' = c₁ then findCur cur' k t₁
        else if c' = c₂ then findCur cur' k t₂
        else none := by
  cases h : cur.next with
  | none => cases c₁ <;> cases c₂ <;> simp [mkPair, mkSingle, findCur, h]
  | some p =>
    obtain ⟨c', cur'⟩ := p
    cases c₁ <;> cases c₂ <;> first
      | exact absurd rfl hne
      | (cases c' <;> simp [mkPair, mkSingle, findCur, h])

private theorem ne_of_crumbs_ne {p : List Crumb} {k₁ k₂ : Address} {cs₁ cs₂ : List Crumb}
    (h₁ : (ByteCursor.ofAddress k₁).toCrumbs = p ++ cs₁)
    (h₂ : (ByteCursor.ofAddress k₂).toCrumbs = p ++ cs₂)
    (hne : cs₁ ≠ cs₂) : k₁ ≠ k₂ := by
  intro heq
  subst heq
  rw [h₁] at h₂
  exact hne (List.append_cancel_left h₂)

private theorem eq_of_crumbs_eq {p : List Crumb} {k₁ k₂ : Address} {cs : List Crumb}
    (h₁ : (ByteCursor.ofAddress k₁).toCrumbs = p ++ cs)
    (h₂ : (ByteCursor.ofAddress k₂).toCrumbs = p ++ cs) : k₁ = k₂ :=
  crumbsOfAddress_inj (h₁.trans h₂.symm)

theorem splitLeaf_spec :
    ∀ (rem : Nat) (cur₀ : ByteCursor) (k₀ : Address) (v₀ : α)
      (cur : ByteCursor) (k : Address) (v : α) (p : List Crumb),
      cur₀.len < rem →
      (ByteCursor.ofAddress k₀).toCrumbs = p ++ cur₀.toCrumbs →
      (ByteCursor.ofAddress k).toCrumbs = p ++ cur.toCrumbs →
      k ≠ k₀ →
      (splitLeaf rem cur₀ k₀ v₀ cur k v).WF p ∧
      ∀ (cur' : ByteCursor) (k' : Address),
        (ByteCursor.ofAddress k').toCrumbs = p ++ cur'.toCrumbs →
        findCur cur' k' (splitLeaf rem cur₀ k₀ v₀ cur k v) =
          if k' = k then some v else if k' = k₀ then some v₀ else none
  | 0, _, _, _, _, _, _, _, hrem, _, _, _ => by omega
  | rem + 1, cur₀, k₀, v₀, cur, k, v, p, hrem, h₀, h₁, hne => by
    unfold splitLeaf
    cases hn0 : cur₀.next with
    | none =>
      cases hn1 : cur.next with
      | none =>
        have hc0 := ByteCursor.toCrumbs_of_next_none hn0
        have hc1 := ByteCursor.toCrumbs_of_next_none hn1
        rw [hc0] at h₀
        rw [hc1] at h₁
        exact absurd (eq_of_crumbs_eq h₁ h₀) hne
      | some q1 =>
        obtain ⟨c, cur₁⟩ := q1
        simp only
        have hc0 := ByteCursor.toCrumbs_of_next_none hn0
        have hc1 := ByteCursor.toCrumbs_of_next_some hn1
        have hmod : p.length % 4 = 0 := by
          have hp0 : (ByteCursor.ofAddress k₀).toCrumbs = p := by
            rw [h₀, hc0, List.append_nil]
          rw [← hp0]; exact ofAddress_toCrumbs_mod4 k₀
        have h₁' : (ByteCursor.ofAddress k).toCrumbs = (p ++ [c]) ++ cur₁.toCrumbs := by
          rw [h₁, hc1, List.append_assoc, List.singleton_append]
        refine ⟨⟨hmod, mkSingle_isBranch c _, WF_mkSingle h₁'⟩, ?_⟩
        intro cur' k' h₂
        unfold findCur
        cases hn' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hn'
          rw [hc0] at h₀; rw [hc'] at h₂
          have heq0 : k' = k₀ := eq_of_crumbs_eq h₂ h₀
          subst heq0
          simp [Ne.symm hne]
        | some q =>
          obtain ⟨c', cur''⟩ := q
          dsimp only
          rw [findCur_mkSingle, hn']
          have hc' := ByteCursor.toCrumbs_of_next_some hn'
          have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp)
          by_cases hcc : c' = c
          · subst hcc
            simp only [↓reduceIte, findCur, addressEq_eq, decide_eq_true_iff, hne0]
          · have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp [hcc])
            simp [hcc, hne0, hne1]
    | some q0 =>
      obtain ⟨c₀, cur₀'⟩ := q0
      cases hn1 : cur.next with
      | none =>
        simp only
        have hc0 := ByteCursor.toCrumbs_of_next_some hn0
        have hc1 := ByteCursor.toCrumbs_of_next_none hn1
        have hmod : p.length % 4 = 0 := by
          have hp1 : (ByteCursor.ofAddress k).toCrumbs = p := by
            rw [h₁, hc1, List.append_nil]
          rw [← hp1]; exact ofAddress_toCrumbs_mod4 k
        have h₀' : (ByteCursor.ofAddress k₀).toCrumbs = (p ++ [c₀]) ++ cur₀'.toCrumbs := by
          rw [h₀, hc0, List.append_assoc, List.singleton_append]
        refine ⟨⟨hmod, mkSingle_isBranch c₀ _, WF_mkSingle h₀'⟩, ?_⟩
        intro cur' k' h₂
        unfold findCur
        cases hn' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hn'
          rw [hc1] at h₁; rw [hc'] at h₂
          have heq1 : k' = k := eq_of_crumbs_eq h₂ h₁
          simp [heq1]
        | some q =>
          obtain ⟨c', cur''⟩ := q
          dsimp only
          rw [findCur_mkSingle, hn']
          have hc' := ByteCursor.toCrumbs_of_next_some hn'
          have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp)
          by_cases hcc : c' = c₀
          · subst hcc
            simp only [↓reduceIte, findCur, addressEq_eq, decide_eq_true_iff, hne1]
          · have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp [hcc])
            simp [hcc, hne0, hne1]
      | some q1 =>
        obtain ⟨c, cur₁⟩ := q1
        simp only
        have hc0 := ByteCursor.toCrumbs_of_next_some hn0
        have hc1 := ByteCursor.toCrumbs_of_next_some hn1
        have h₀' : (ByteCursor.ofAddress k₀).toCrumbs = (p ++ [c₀]) ++ cur₀'.toCrumbs := by
          rw [h₀, hc0, List.append_assoc, List.singleton_append]
        have h₁' : (ByteCursor.ofAddress k).toCrumbs = (p ++ [c]) ++ cur₁.toCrumbs := by
          rw [h₁, hc1, List.append_assoc, List.singleton_append]
        by_cases hcc : c₀ = c
        · subst hcc
          have hrem' : cur₀'.len < rem := by
            have l0 := ByteCursor.len_next hn0
            omega
          have ⟨hwfSub, hfindSub⟩ :=
            splitLeaf_spec rem cur₀' k₀ v₀ cur₁ k v (p ++ [c₀]) hrem' h₀' h₁' hne
          simp only [crumbEqFO_eq, beq_self_eq_true, ↓reduceIte]
          refine ⟨WF_mkSingle hwfSub, ?_⟩
          intro cur' k' h₂
          rw [findCur_mkSingle]
          cases hn' : cur'.next with
          | none =>
            have hc' := ByteCursor.toCrumbs_of_next_none hn'
            have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp)
            have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp)
            simp [hne0, hne1]
          | some q =>
            obtain ⟨c', cur''⟩ := q
            have hc' := ByteCursor.toCrumbs_of_next_some hn'
            by_cases hcc' : c' = c₀
            · subst hcc'
              simp only [↓reduceIte]
              exact hfindSub cur'' k' (by rw [h₂, hc', List.append_assoc, List.singleton_append])
            · have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp [hcc'])
              have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp [hcc'])
              simp [hcc', hne0, hne1]
        · simp only [crumbEqFO_eq, beq_iff_eq, hcc, ↓reduceIte]
          refine ⟨WF_mkPair h₀' h₁' hcc, ?_⟩
          intro cur' k' h₂
          rw [findCur_mkPair hcc]
          cases hn' : cur'.next with
          | none =>
            have hc' := ByteCursor.toCrumbs_of_next_none hn'
            have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp)
            have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp)
            simp [hne0, hne1]
          | some q =>
            obtain ⟨c', cur''⟩ := q
            have hc' := ByteCursor.toCrumbs_of_next_some hn'
            by_cases hc'0 : c' = c₀
            · subst hc'0
              have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp [hcc])
              simp [hne1, findCur, addressEq_eq]
            · by_cases hc'1 : c' = c
              · subst hc'1
                have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp [hc'0])
                simp [hc'0, hne0, findCur, addressEq_eq]
              · have hne0 : k' ≠ k₀ := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₀, hc0]) (by simp [hc'0])
                have hne1 : k' ≠ k := ne_of_crumbs_ne (by rw [h₂, hc']) (by rw [h₁, hc1]) (by simp [hc'1])
                simp [hc'0, hc'1, hne0, hne1]

private theorem upsertGo_branch_isBranch {f : Option α → α} {cur cur' : ByteCursor}
    {c : Crumb} {k : Address} {c0 c1 c2 c3 : AddrTrie α}
    (hnext : cur.next = some (c, cur')) :
    ∃ d0 d1 d2 d3, upsertGo f cur k (.branch c0 c1 c2 c3) = .branch d0 d1 d2 d3 := by
  cases c <;> simp only [upsertGo, hnext] <;> exact ⟨_, _, _, _, rfl⟩

theorem upsertGo_spec (f : Option α → α) :
    ∀ (t : AddrTrie α) (p : List Crumb) (cur : ByteCursor) (k : Address),
      t.WF p →
      (ByteCursor.ofAddress k).toCrumbs = p ++ cur.toCrumbs →
      (upsertGo f cur k t).WF p ∧
      ∀ (cur' : ByteCursor) (k' : Address),
        (ByteCursor.ofAddress k').toCrumbs = p ++ cur'.toCrumbs →
        findCur cur' k' (upsertGo f cur k t) =
          if k' = k then some (f (findCur cur k t)) else findCur cur' k' t
  | .empty, _, _, _, _, hk => by
    refine ⟨hk, ?_⟩
    intro cur' k' _
    simp only [upsertGo, findCur, addressEq_eq, decide_eq_true_iff]
  | .leaf cur₀ k₀ v₀, p, cur, k, hwf, hk => by
    unfold upsertGo
    by_cases hkk : k = k₀
    · subst hkk
      simp only [addressEq_eq, decide_true, ↓reduceIte]
      refine ⟨hk, ?_⟩
      intro cur' k' _
      by_cases hk' : k' = k <;> simp [hk', findCur, addressEq_eq]
    · simp only [addressEq_eq, decide_eq_false hkk, Bool.false_eq_true, ↓reduceIte]
      have ⟨hwfS, hfindS⟩ :=
        splitLeaf_spec (cur₀.len + 1) cur₀ k₀ v₀ cur k (f none) p (Nat.lt_succ_self _) hwf hk hkk
      refine ⟨hwfS, ?_⟩
      intro cur' k' hk'
      rw [hfindS cur' k' hk']
      simp only [findCur, addressEq_eq, decide_eq_false hkk, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_iff]
  | .here _ next, p, cur, k, hwf, hk => by
    obtain ⟨hmod, hbr, hwn⟩ := hwf
    unfold upsertGo
    cases hnext : cur.next with
    | none =>
      have hc := ByteCursor.toCrumbs_of_next_none hnext
      refine ⟨⟨hmod, hbr, hwn⟩, ?_⟩
      intro cur' k' hk'
      simp only [findCur, hnext]
      cases hnext' : cur'.next with
      | none =>
        have hc' := ByteCursor.toCrumbs_of_next_none hnext'
        have heq : k' = k := eq_of_crumbs_eq (by rw [hk', hc']) (by rw [hk, hc])
        simp [heq]
      | some q' =>
        rcases q' with ⟨_, _⟩
        have hc' := ByteCursor.toCrumbs_of_next_some hnext'
        have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
        simp [hne]
    | some q =>
      rcases q with ⟨_, _⟩
      have hc := ByteCursor.toCrumbs_of_next_some hnext
      have ⟨hwn', hfn'⟩ := upsertGo_spec f next p cur k hwn hk
      have hbr' : ∃ d0 d1 d2 d3, upsertGo f cur k next = .branch d0 d1 d2 d3 := by
        obtain ⟨_, _, _, _, hne⟩ := hbr
        rw [hne]
        exact upsertGo_branch_isBranch hnext
      refine ⟨⟨hmod, hbr', hwn'⟩, ?_⟩
      intro cur' k' hk'
      simp only [findCur, hnext]
      cases hnext' : cur'.next with
      | none =>
        have hc' := ByteCursor.toCrumbs_of_next_none hnext'
        have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
        simp [hne]
      | some _ =>
        exact hfn' cur' k' hk'
  | .branch c0 c1 c2 c3, p, cur, k, hwf, hk => by
    obtain ⟨hw0, hw1, hw2, hw3⟩ := hwf
    unfold upsertGo
    cases hnext : cur.next with
    | none =>
      have hc := ByteCursor.toCrumbs_of_next_none hnext
      have hmod : p.length % 4 = 0 := by
        have hpk : (ByteCursor.ofAddress k).toCrumbs = p := by
          rw [hk, hc, List.append_nil]
        rw [← hpk]; exact ofAddress_toCrumbs_mod4 k
      refine ⟨⟨hmod, ⟨c0, c1, c2, c3, rfl⟩, ⟨hw0, hw1, hw2, hw3⟩⟩, ?_⟩
      intro cur' k' hk'
      simp only [findCur, hnext]
      cases hnext' : cur'.next with
      | none =>
        have hc' := ByteCursor.toCrumbs_of_next_none hnext'
        have heq : k' = k := eq_of_crumbs_eq (by rw [hk', hc']) (by rw [hk, hc])
        simp [heq]
      | some q =>
        obtain ⟨c', _⟩ := q
        have hc' := ByteCursor.toCrumbs_of_next_some hnext'
        have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
        cases c' <;> simp [hne]
    | some q =>
      obtain ⟨c, cur₁⟩ := q
      have hc := ByteCursor.toCrumbs_of_next_some hnext
      have hk₁ : (ByteCursor.ofAddress k).toCrumbs = (p ++ [c]) ++ cur₁.toCrumbs := by
        rw [hk, hc, List.append_assoc, List.singleton_append]
      cases c with
      | c0 =>
        have ⟨hw0', hf0'⟩ := upsertGo_spec f c0 (p ++ [.c0]) cur₁ k hw0 hk₁
        refine ⟨⟨hw0', hw1, hw2, hw3⟩, ?_⟩
        intro cur' k' hk'
        simp only [findCur, hnext]
        cases hnext' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hnext'
          have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
          simp [hne]
        | some q' =>
          obtain ⟨c', cur''⟩ := q'
          have hc' := ByteCursor.toCrumbs_of_next_some hnext'
          cases c' with
          | c0 => exact hf0' cur'' k' (by rw [hk', hc', List.append_assoc, List.singleton_append])
          | c1 | c2 | c3 =>
            have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
            simp [hne]
      | c1 =>
        have ⟨hw1', hf1'⟩ := upsertGo_spec f c1 (p ++ [.c1]) cur₁ k hw1 hk₁
        refine ⟨⟨hw0, hw1', hw2, hw3⟩, ?_⟩
        intro cur' k' hk'
        simp only [findCur, hnext]
        cases hnext' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hnext'
          have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
          simp [hne]
        | some q' =>
          obtain ⟨c', cur''⟩ := q'
          have hc' := ByteCursor.toCrumbs_of_next_some hnext'
          cases c' with
          | c1 => exact hf1' cur'' k' (by rw [hk', hc', List.append_assoc, List.singleton_append])
          | c0 | c2 | c3 =>
            have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
            simp [hne]
      | c2 =>
        have ⟨hw2', hf2'⟩ := upsertGo_spec f c2 (p ++ [.c2]) cur₁ k hw2 hk₁
        refine ⟨⟨hw0, hw1, hw2', hw3⟩, ?_⟩
        intro cur' k' hk'
        simp only [findCur, hnext]
        cases hnext' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hnext'
          have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
          simp [hne]
        | some q' =>
          obtain ⟨c', cur''⟩ := q'
          have hc' := ByteCursor.toCrumbs_of_next_some hnext'
          cases c' with
          | c2 => exact hf2' cur'' k' (by rw [hk', hc', List.append_assoc, List.singleton_append])
          | c0 | c1 | c3 =>
            have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
            simp [hne]
      | c3 =>
        have ⟨hw3', hf3'⟩ := upsertGo_spec f c3 (p ++ [.c3]) cur₁ k hw3 hk₁
        refine ⟨⟨hw0, hw1, hw2, hw3'⟩, ?_⟩
        intro cur' k' hk'
        simp only [findCur, hnext]
        cases hnext' : cur'.next with
        | none =>
          have hc' := ByteCursor.toCrumbs_of_next_none hnext'
          have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
          simp [hne]
        | some q' =>
          obtain ⟨c', cur''⟩ := q'
          have hc' := ByteCursor.toCrumbs_of_next_some hnext'
          cases c' with
          | c3 => exact hf3' cur'' k' (by rw [hk', hc', List.append_assoc, List.singleton_append])
          | c0 | c1 | c2 =>
            have hne : k' ≠ k := ne_of_crumbs_ne (by rw [hk', hc']) (by rw [hk, hc]) (by simp)
            simp [hne]

private def pickCrumb (c : Crumb) (v0 v1 v2 v3 : AddrTrie α) : AddrTrie α :=
  match c with
  | .c0 => v0 | .c1 => v1 | .c2 => v2 | .c3 => v3

private theorem pick4_eq (x : Nat) (hx : x < 4) (v0 v1 v2 v3 : AddrTrie α) :
    pick4 x v0 v1 v2 v3 = pickCrumb (crumbOfNat x) v0 v1 v2 v3 := by
  match x with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

private theorem stepCrumb_WF {p : List Crumb} {c0 c1 c2 c3 : AddrTrie α}
    (hwf : (AddrTrie.branch c0 c1 c2 c3).WF p) (c : Crumb) :
    (pickCrumb c c0 c1 c2 c3).WF (p ++ [c]) := by
  cases c with
  | c0 => exact hwf.1
  | c1 => exact hwf.2.1
  | c2 => exact hwf.2.2.1
  | c3 => exact hwf.2.2.2

private theorem findCur_branch_next {c0 c1 c2 c3 : AddrTrie α} {cur cur' : ByteCursor}
    {c : Crumb} {k : Address} (hnext : cur.next = some (c, cur')) :
    findCur cur k (.branch c0 c1 c2 c3) =
      findCur cur' k (pickCrumb c c0 c1 c2 c3) := by
  cases c <;> simp only [findCur, hnext, pickCrumb]

/-- Unrolled 4-crumb-per-byte `findGo` equals 1-crumb `findCur` on every
well-formed trie at a byte-aligned prefix. -/
theorem findGo_eq_findCur :
    ∀ (bs : List UInt8) (k : Address) (t : AddrTrie α) (p : List Crumb),
      t.WF p → p.length % 4 = 0 →
      findGo bs k t = findCur (.done bs) k t
  | [], _, t, _, _, _ => by
    unfold findGo; cases t <;> rfl
  | _ :: _, _, .empty, _, _, _ => by
    unfold findGo; rfl
  | _ :: _, _, .leaf _ _ _, _, _, _ => by
    unfold findGo; rfl
  | b :: rest, k, .branch c0 c1 c2 c3, _, hwf, hmod => by
    unfold findGo
    dsimp only [byteCrumbs4]
    have h0 : b.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    have h1 : (b.toNat / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : (b.toNat / 16) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h3 : (b.toNat / 64) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [findCur_branch_next (c := crumbOfNat (b.toNat % 4))
      (cur' := .rem3 ((b.toNat / 4) % 4) ((b.toNat / 16) % 4) ((b.toNat / 64) % 4) rest) rfl]
    rw [pick4_eq (b.toNat % 4) h0]
    have hwf1 := stepCrumb_WF hwf (crumbOfNat (b.toNat % 4))
    generalize pickCrumb (crumbOfNat (b.toNat % 4)) c0 c1 c2 c3 = t1 at hwf1 ⊢
    cases t1 with
    | empty => rfl
    | leaf _ _ _ => rfl
    | here _ _ => exact absurd hwf1.1 (by simp only [List.length_append, List.length_singleton]; omega)
    | branch d0 d1 d2 d3 =>
      dsimp only
      rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 4) % 4))
        (cur' := .rem2 ((b.toNat / 16) % 4) ((b.toNat / 64) % 4) rest) rfl]
      rw [pick4_eq ((b.toNat / 4) % 4) h1]
      have hwf2 := stepCrumb_WF hwf1 (crumbOfNat ((b.toNat / 4) % 4))
      generalize pickCrumb (crumbOfNat ((b.toNat / 4) % 4)) d0 d1 d2 d3 = t2 at hwf2 ⊢
      cases t2 with
      | empty => rfl
      | leaf _ _ _ => rfl
      | here _ _ => exact absurd hwf2.1 (by simp only [List.length_append, List.length_singleton]; omega)
      | branch e0 e1 e2 e3 =>
        dsimp only
        rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 16) % 4))
          (cur' := .rem1 ((b.toNat / 64) % 4) rest) rfl]
        rw [pick4_eq ((b.toNat / 16) % 4) h2]
        have hwf3 := stepCrumb_WF hwf2 (crumbOfNat ((b.toNat / 16) % 4))
        generalize pickCrumb (crumbOfNat ((b.toNat / 16) % 4)) e0 e1 e2 e3 = t3 at hwf3 ⊢
        cases t3 with
        | empty => rfl
        | leaf _ _ _ => rfl
        | here _ _ => exact absurd hwf3.1 (by simp only [List.length_append, List.length_singleton]; omega)
        | branch f0 f1 f2 f3 =>
          dsimp only
          rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 64) % 4))
            (cur' := .done rest) rfl]
          rw [pick4_eq ((b.toNat / 64) % 4) h3]
          have hwf4 := stepCrumb_WF hwf3 (crumbOfNat ((b.toNat / 64) % 4))
          exact findGo_eq_findCur rest k _ _ hwf4
            (by simp only [List.length_append, List.length_singleton]; omega)
  | b :: rest, k, .here _ _, _, hwf, hmod => by
    obtain ⟨_, ⟨c0, c1, c2, c3, rfl⟩, hwn⟩ := hwf
    unfold findGo
    change findGo rest k (stepByteCold b (.branch c0 c1 c2 c3)) =
      findCur (.done (b :: rest)) k (.branch c0 c1 c2 c3)
    unfold stepByteCold
    dsimp only [byteCrumbs4]
    have h0 : b.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    have h1 : (b.toNat / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h2 : (b.toNat / 16) % 4 < 4 := Nat.mod_lt _ (by decide)
    have h3 : (b.toNat / 64) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [findCur_branch_next (c := crumbOfNat (b.toNat % 4))
      (cur' := .rem3 ((b.toNat / 4) % 4) ((b.toNat / 16) % 4) ((b.toNat / 64) % 4) rest) rfl]
    rw [pick4_eq (b.toNat % 4) h0]
    have hwf1 := stepCrumb_WF hwn (crumbOfNat (b.toNat % 4))
    generalize pickCrumb (crumbOfNat (b.toNat % 4)) c0 c1 c2 c3 = t1 at hwf1 ⊢
    cases t1 with
    | empty => unfold findGo; rfl
    | leaf _ _ _ => unfold findGo; rfl
    | here _ _ => exact absurd hwf1.1 (by simp only [List.length_append, List.length_singleton]; omega)
    | branch d0 d1 d2 d3 =>
      dsimp only
      rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 4) % 4))
        (cur' := .rem2 ((b.toNat / 16) % 4) ((b.toNat / 64) % 4) rest) rfl]
      rw [pick4_eq ((b.toNat / 4) % 4) h1]
      have hwf2 := stepCrumb_WF hwf1 (crumbOfNat ((b.toNat / 4) % 4))
      generalize pickCrumb (crumbOfNat ((b.toNat / 4) % 4)) d0 d1 d2 d3 = t2 at hwf2 ⊢
      cases t2 with
      | empty => unfold findGo; rfl
      | leaf _ _ _ => unfold findGo; rfl
      | here _ _ => exact absurd hwf2.1 (by simp only [List.length_append, List.length_singleton]; omega)
      | branch e0 e1 e2 e3 =>
        dsimp only
        rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 16) % 4))
          (cur' := .rem1 ((b.toNat / 64) % 4) rest) rfl]
        rw [pick4_eq ((b.toNat / 16) % 4) h2]
        have hwf3 := stepCrumb_WF hwf2 (crumbOfNat ((b.toNat / 16) % 4))
        generalize pickCrumb (crumbOfNat ((b.toNat / 16) % 4)) e0 e1 e2 e3 = t3 at hwf3 ⊢
        cases t3 with
        | empty => unfold findGo; rfl
        | leaf _ _ _ => unfold findGo; rfl
        | here _ _ => exact absurd hwf3.1 (by simp only [List.length_append, List.length_singleton]; omega)
        | branch f0 f1 f2 f3 =>
          dsimp only
          rw [findCur_branch_next (c := crumbOfNat ((b.toNat / 64) % 4))
            (cur' := .done rest) rfl]
          rw [pick4_eq ((b.toNat / 64) % 4) h3]
          have hwf4 := stepCrumb_WF hwf3 (crumbOfNat ((b.toNat / 64) % 4))
          exact findGo_eq_findCur rest k _ _ hwf4
            (by simp only [List.length_append, List.length_singleton]; omega)

theorem find?_eq_findCur {t : AddrTrie α} (hwf : t.WF []) (k : Address) :
    t.find? k = findCur (ByteCursor.ofAddress k) k t :=
  findGo_eq_findCur k.hash.data.toList k t [] hwf rfl

theorem WF_upsert {t : AddrTrie α} (hwf : t.WF []) (k : Address) (f : Option α → α) :
    (t.upsert k f).WF [] :=
  (upsertGo_spec f t [] (ByteCursor.ofAddress k) k hwf rfl).1

theorem find?_empty (k : Address) : (AddrTrie.empty : AddrTrie α).find? k = none := by
  unfold find? findGo; rfl

theorem find?_upsert {t : AddrTrie α} (hwf : t.WF []) (k k' : Address) (f : Option α → α) :
    (t.upsert k f).find? k' = if k' = k then some (f (t.find? k)) else t.find? k' := by
  unfold upsert
  have hspec := upsertGo_spec f t [] (ByteCursor.ofAddress k) k hwf rfl
  rw [find?_eq_findCur hspec.1 k', find?_eq_findCur hwf k, find?_eq_findCur hwf k']
  exact hspec.2 (ByteCursor.ofAddress k') k' rfl

end AddrTrie

/-! ## `RoleTrie` well-formedness and lawfulness -/

namespace RoleTrie

variable {α : Type}

/-- Every leaf stored at remaining 2-bit digit depth `rem` and low-digit prefix `path`
carries `r₀.toIdx / 4^(4 - rem)` and satisfies `r₀.toIdx % 4^(4 - rem) = path`. -/
def WF (rem path : Nat) : RoleTrie α → Prop
  | .empty => True
  | .leaf idx₀ r₀ _ =>
    rem ≤ 4 ∧ idx₀ = r₀.toIdx / (4 ^ (4 - rem)) ∧ r₀.toIdx % (4 ^ (4 - rem)) = path
  | .branch c0 c1 c2 c3 =>
    0 < rem ∧ rem ≤ 4 ∧
    WF (rem - 1) path c0 ∧
    WF (rem - 1) (path + 4 ^ (4 - rem)) c1 ∧
    WF (rem - 1) (path + 2 * 4 ^ (4 - rem)) c2 ∧
    WF (rem - 1) (path + 3 * 4 ^ (4 - rem)) c3

private theorem div_pow4_succ (n k : Nat) : (n / 4 ^ k) / 4 = n / 4 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem mod_pow4_succ (n k : Nat) :
    n % 4 ^ (k + 1) = n % 4 ^ k + 4 ^ k * ((n / 4 ^ k) % 4) := by
  have hpos : 0 < 4 ^ k := Nat.pow_pos (show 0 < 4 by decide)
  have h1 : n = 4 ^ k * (n / 4 ^ k) + n % 4 ^ k := (Nat.div_add_mod n (4 ^ k)).symm
  have h2 : n / 4 ^ k = 4 * ((n / 4 ^ k) / 4) + (n / 4 ^ k) % 4 :=
    (Nat.div_add_mod (n / 4 ^ k) 4).symm
  have hlt : n % 4 ^ k < 4 ^ k := Nat.mod_lt n hpos
  have hdig : (n / 4 ^ k) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hrem : n % 4 ^ k + 4 ^ k * ((n / 4 ^ k) % 4) < 4 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hle : (n / 4 ^ k) % 4 ≤ 3 := by omega
    have hmul : 4 ^ k * ((n / 4 ^ k) % 4) ≤ 4 ^ k * 3 := Nat.mul_le_mul_left _ hle
    omega
  have hdecomp : n = 4 ^ (k + 1) * ((n / 4 ^ k) / 4) + (n % 4 ^ k + 4 ^ k * ((n / 4 ^ k) % 4)) := by
    calc n = 4 ^ k * (4 * ((n / 4 ^ k) / 4) + (n / 4 ^ k) % 4) + n % 4 ^ k := by
              conv => lhs; rw [h1, h2]
      _ = 4 ^ k * (4 * ((n / 4 ^ k) / 4)) + 4 ^ k * ((n / 4 ^ k) % 4) + n % 4 ^ k := by
              rw [Nat.mul_add]
      _ = (4 ^ k * 4) * ((n / 4 ^ k) / 4) + (n % 4 ^ k + 4 ^ k * ((n / 4 ^ k) % 4)) := by
              rw [Nat.mul_assoc]; omega
      _ = 4 ^ (k + 1) * ((n / 4 ^ k) / 4) + (n % 4 ^ k + 4 ^ k * ((n / 4 ^ k) % 4)) := by
              rw [← Nat.pow_succ]
  conv => lhs; rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

private theorem mod_pow4_succ_eq {n k d : Nat} (hd : (n / 4 ^ k) % 4 = d) :
    n % 4 ^ (k + 1) = n % 4 ^ k + d * 4 ^ k := by
  rw [mod_pow4_succ, hd, Nat.mul_comm]

private theorem role_ne_of_digit_ne {r₁ r₂ : Role} {k : Nat}
    (hb : (r₁.toIdx / 4 ^ k) % 4 ≠ (r₂.toIdx / 4 ^ k) % 4) : r₁ ≠ r₂ := by
  intro h; subst h; exact hb rfl

private theorem WF_mkSingle {rem path d : Nat} {sub : RoleTrie α}
    (hpos : 0 < rem) (hle : rem ≤ 4) (hd : d < 4)
    (hsub : sub.WF (rem - 1) (path + d * 4 ^ (4 - rem))) :
    (mkSingle d sub).WF rem path := by
  match d with
  | 0 =>
    simp only [Nat.zero_mul, Nat.add_zero] at hsub
    exact ⟨hpos, hle, hsub, trivial, trivial, trivial⟩
  | 1 =>
    simp only [Nat.one_mul] at hsub
    exact ⟨hpos, hle, trivial, hsub, trivial, trivial⟩
  | 2 => exact ⟨hpos, hle, trivial, trivial, hsub, trivial⟩
  | 3 => exact ⟨hpos, hle, trivial, trivial, trivial, hsub⟩
  | _ + 4 => omega

private theorem WF_mkPair {rem path d₁ d₂ : Nat} {t₁ t₂ : RoleTrie α}
    (hpos : 0 < rem) (hle : rem ≤ 4) (hd₁ : d₁ < 4) (hd₂ : d₂ < 4) (hne : d₁ ≠ d₂)
    (h₁ : t₁.WF (rem - 1) (path + d₁ * 4 ^ (4 - rem)))
    (h₂ : t₂.WF (rem - 1) (path + d₂ * 4 ^ (4 - rem))) :
    (mkPair d₁ t₁ d₂ t₂).WF rem path := by
  match d₁, d₂ with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hne
  | 0, 1 =>
    simp only [Nat.zero_mul, Nat.add_zero] at h₁; simp only [Nat.one_mul] at h₂
    exact ⟨hpos, hle, h₁, h₂, trivial, trivial⟩
  | 0, 2 =>
    simp only [Nat.zero_mul, Nat.add_zero] at h₁
    exact ⟨hpos, hle, h₁, trivial, h₂, trivial⟩
  | 0, 3 =>
    simp only [Nat.zero_mul, Nat.add_zero] at h₁
    exact ⟨hpos, hle, h₁, trivial, trivial, h₂⟩
  | 1, 0 =>
    simp only [Nat.one_mul] at h₁; simp only [Nat.zero_mul, Nat.add_zero] at h₂
    exact ⟨hpos, hle, h₂, h₁, trivial, trivial⟩
  | 1, 2 =>
    simp only [Nat.one_mul] at h₁
    exact ⟨hpos, hle, trivial, h₁, h₂, trivial⟩
  | 1, 3 =>
    simp only [Nat.one_mul] at h₁
    exact ⟨hpos, hle, trivial, h₁, trivial, h₂⟩
  | 2, 0 =>
    simp only [Nat.zero_mul, Nat.add_zero] at h₂
    exact ⟨hpos, hle, h₂, trivial, h₁, trivial⟩
  | 2, 1 =>
    simp only [Nat.one_mul] at h₂
    exact ⟨hpos, hle, trivial, h₂, h₁, trivial⟩
  | 2, 3 => exact ⟨hpos, hle, trivial, trivial, h₁, h₂⟩
  | 3, 0 =>
    simp only [Nat.zero_mul, Nat.add_zero] at h₂
    exact ⟨hpos, hle, h₂, trivial, trivial, h₁⟩
  | 3, 1 =>
    simp only [Nat.one_mul] at h₂
    exact ⟨hpos, hle, trivial, h₂, trivial, h₁⟩
  | 3, 2 => exact ⟨hpos, hle, trivial, trivial, h₂, h₁⟩
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private theorem findGo_mkSingle {d idx : Nat} {sub : RoleTrie α} {r : Role}
    (hd : d < 4) :
    findGo idx r (mkSingle d sub) = if idx % 4 = d then findGo (idx / 4) r sub else none := by
  have hm : idx % 4 < 4 := Nat.mod_lt idx (by decide)
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have hm_cases : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl <;>
    rcases hm_cases with h | h | h | h <;>
    simp [mkSingle, findGo, h]

private theorem findGo_mkPair {d₁ d₂ idx : Nat} {t₁ t₂ : RoleTrie α} {r : Role}
    (hd₁ : d₁ < 4) (hd₂ : d₂ < 4) (hne : d₁ ≠ d₂) :
    findGo idx r (mkPair d₁ t₁ d₂ t₂) =
      if idx % 4 = d₁ then findGo (idx / 4) r t₁
      else if idx % 4 = d₂ then findGo (idx / 4) r t₂
      else none := by
  have hm : idx % 4 < 4 := Nat.mod_lt idx (by decide)
  have h1 : d₁ = 0 ∨ d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 := by omega
  have h2 : d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3 := by omega
  have hm_cases : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (rcases hm_cases with h | h | h | h <;> simp [mkPair, mkSingle, findGo, h])

theorem splitLeaf_spec : ∀ (rem path idx₀ : Nat) (r₀ : Role) (v₀ : α)
    (idx : Nat) (r : Role) (v : α),
    rem ≤ 4 →
    idx₀ = r₀.toIdx / 4 ^ (4 - rem) → r₀.toIdx % 4 ^ (4 - rem) = path →
    idx = r.toIdx / 4 ^ (4 - rem) → r.toIdx % 4 ^ (4 - rem) = path →
    r ≠ r₀ →
    (splitLeaf rem idx₀ r₀ v₀ idx r v).WF rem path ∧
    ∀ (idx' : Nat) (r' : Role),
      idx' = r'.toIdx / 4 ^ (4 - rem) → r'.toIdx % 4 ^ (4 - rem) = path →
      findGo idx' r' (splitLeaf rem idx₀ r₀ v₀ idx r v) =
        if r' = r then some v else if r' = r₀ then some v₀ else none
  | 0, _, _, r₀, _, _, r, _, _, _, hmod₀, _, hmod, hne => by
    have hlt₀ := Role.toIdx_lt r₀
    have hlt := Role.toIdx_lt r
    simp only [Nat.sub_zero] at hmod₀ hmod
    rw [Nat.mod_eq_of_lt (by omega : r₀.toIdx < 4 ^ 4)] at hmod₀
    rw [Nat.mod_eq_of_lt (by omega : r.toIdx < 4 ^ 4)] at hmod
    exact absurd (Role.toIdx_inj (hmod.trans hmod₀.symm)) hne
  | rem + 1, path, idx₀, r₀, v₀, idx, r, v, hle, hdiv₀, hmod₀, hdiv, hmod, hne => by
    have hk : 4 - rem = (4 - (rem + 1)) + 1 := by omega
    have hle' : rem ≤ 4 := by omega
    have hd₀' : idx₀ / 4 = r₀.toIdx / 4 ^ (4 - rem) := by
      rw [hdiv₀, hk, div_pow4_succ]
    have hd' : idx / 4 = r.toIdx / 4 ^ (4 - rem) := by
      rw [hdiv, hk, div_pow4_succ]
    have hlt₀ : idx₀ % 4 < 4 := Nat.mod_lt _ (by decide)
    have hlt : idx % 4 < 4 := Nat.mod_lt _ (by decide)
    have hm₀' : r₀.toIdx % 4 ^ (4 - rem) = path + (idx₀ % 4) * 4 ^ (4 - (rem + 1)) := by
      rw [hk, mod_pow4_succ_eq (by rw [← hdiv₀]), hmod₀]
    have hm' : r.toIdx % 4 ^ (4 - rem) = path + (idx % 4) * 4 ^ (4 - (rem + 1)) := by
      rw [hk, mod_pow4_succ_eq (by rw [← hdiv]), hmod]
    unfold splitLeaf
    dsimp only
    by_cases hdd : idx₀ % 4 = idx % 4
    · rw [if_pos (natBeq_eq_true _ _ |>.mpr hdd)]
      have hm₀'' : r₀.toIdx % 4 ^ (4 - rem) = path + (idx % 4) * 4 ^ (4 - (rem + 1)) := by
        rw [← hdd]; exact hm₀'
      have ⟨hwfS, hfindS⟩ := splitLeaf_spec rem (path + (idx % 4) * 4 ^ (4 - (rem + 1)))
        (idx₀ / 4) r₀ v₀ (idx / 4) r v hle' hd₀' hm₀'' hd' hm' hne
      refine ⟨WF_mkSingle (Nat.succ_pos _) hle hlt hwfS, ?_⟩
      intro idx' r' hdiv' hmod'
      rw [findGo_mkSingle hlt]
      by_cases hdi : idx' % 4 = idx % 4
      · rw [if_pos hdi]
        exact hfindS (idx' / 4) r' (by rw [hdiv', hk, div_pow4_succ])
          (by rw [hk, mod_pow4_succ_eq (by rw [← hdiv', hdi]), hmod'])
      · rw [if_neg hdi]
        have hne1 : r' ≠ r := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv]; exact hdi)
        have hne0 : r' ≠ r₀ := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv₀, hdd]; exact hdi)
        simp [hne1, hne0]
    · rw [if_neg (by rw [natBeq_eq_true]; exact hdd)]
      refine ⟨WF_mkPair (Nat.succ_pos _) hle hlt₀ hlt hdd ⟨hle', hd₀', hm₀'⟩ ⟨hle', hd', hm'⟩, ?_⟩
      intro idx' r' hdiv' hmod'
      rw [findGo_mkPair hlt₀ hlt hdd]
      by_cases hd'0 : idx' % 4 = idx₀ % 4
      · rw [if_pos hd'0]
        have hne1 : r' ≠ r := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv, hd'0]; exact hdd)
        simp [findGo, hne1]
      · rw [if_neg hd'0]
        by_cases hd'1 : idx' % 4 = idx % 4
        · rw [if_pos hd'1]
          have hne0 : r' ≠ r₀ := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv₀]; exact hd'0)
          simp [findGo, hne0]
        · rw [if_neg hd'1]
          have hne1 : r' ≠ r := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv]; exact hd'1)
          have hne0 : r' ≠ r₀ := role_ne_of_digit_ne (k := 4 - (rem + 1)) (by rw [← hdiv', ← hdiv₀]; exact hd'0)
          simp [hne1, hne0]

theorem upsertGo_spec (f : Option α → α) :
    ∀ (t : RoleTrie α) (rem path idx : Nat) (r : Role),
      t.WF rem path → rem ≤ 4 →
      idx = r.toIdx / 4 ^ (4 - rem) → r.toIdx % 4 ^ (4 - rem) = path →
      (upsertGo f rem idx r t).WF rem path ∧
      ∀ (idx' : Nat) (r' : Role),
        idx' = r'.toIdx / 4 ^ (4 - rem) → r'.toIdx % 4 ^ (4 - rem) = path →
        findGo idx' r' (upsertGo f rem idx r t) =
          if r' = r then some (f (findGo idx r t)) else findGo idx' r' t
  | .empty, rem, path, idx, r, _, hle, hdiv, hmod => by
    refine ⟨⟨hle, hdiv, hmod⟩, ?_⟩
    intro idx' r' _ _
    simp [upsertGo, findGo]
  | .leaf idx₀ r₀ v₀, rem, path, idx, r, hwf, hle, hdiv, hmod => by
    obtain ⟨_, hdiv₀, hmod₀⟩ := hwf
    unfold upsertGo
    by_cases hrr : r = r₀
    · subst hrr
      simp only [roleEqFO_eq, beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨hle, hdiv, hmod⟩, ?_⟩
      intro idx' r' _ _
      by_cases hr' : r' = r <;> simp [hr', findGo]
    · simp only [roleEqFO_eq, beq_iff_eq, hrr, ↓reduceIte]
      have ⟨hwfS, hfindS⟩ := splitLeaf_spec rem path idx₀ r₀ v₀ idx r (f none)
        hle hdiv₀ hmod₀ hdiv hmod hrr
      refine ⟨hwfS, ?_⟩
      intro idx' r' hdiv' hmod'
      rw [hfindS idx' r' hdiv' hmod']
      simp [findGo, hrr]
  | .branch c0 c1 c2 c3, rem, path, idx, r, hwf, hle, hdiv, hmod => by
    obtain ⟨hpos, _, hw0, hw1, hw2, hw3⟩ := hwf
    have hk : 4 - (rem - 1) = (4 - rem) + 1 := by omega
    have hle' : rem - 1 ≤ 4 := by omega
    have hlt : idx % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd_cases : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
    rcases hd_cases with hd | hd | hd | hd
    · have hm : r.toIdx % 4 ^ (4 - (rem - 1)) = path := by
        rw [hk, mod_pow4_succ_eq (by rw [← hdiv, hd]), hmod]; simp
      have ⟨hw0', hf0'⟩ := upsertGo_spec f c0 (rem - 1) path (idx / 4) r hw0 hle'
        (by rw [hdiv, hk, div_pow4_succ]) hm
      simp only [upsertGo, hd]
      refine ⟨⟨hpos, hle, hw0', hw1, hw2, hw3⟩, ?_⟩
      intro idx' r' hdiv' hmod'
      have hlt' : idx' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hd'_cases : idx' % 4 = 0 ∨ idx' % 4 = 1 ∨ idx' % 4 = 2 ∨ idx' % 4 = 3 := by omega
      rcases hd'_cases with hd' | hd' | hd' | hd'
      · simp only [findGo, hd, hd']
        exact hf0' (idx' / 4) r' (by rw [hdiv', hk, div_pow4_succ])
          (by rw [hk, mod_pow4_succ_eq (by rw [← hdiv', hd']), hmod']; simp)
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
    · have hm : r.toIdx % 4 ^ (4 - (rem - 1)) = path + 4 ^ (4 - rem) := by
        rw [hk, mod_pow4_succ_eq (by rw [← hdiv, hd]), hmod]; simp
      have ⟨hw1', hf1'⟩ := upsertGo_spec f c1 (rem - 1) (path + 4 ^ (4 - rem)) (idx / 4) r hw1 hle'
        (by rw [hdiv, hk, div_pow4_succ]) hm
      simp only [upsertGo, hd]
      refine ⟨⟨hpos, hle, hw0, hw1', hw2, hw3⟩, ?_⟩
      intro idx' r' hdiv' hmod'
      have hlt' : idx' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hd'_cases : idx' % 4 = 0 ∨ idx' % 4 = 1 ∨ idx' % 4 = 2 ∨ idx' % 4 = 3 := by omega
      rcases hd'_cases with hd' | hd' | hd' | hd'
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · simp only [findGo, hd, hd']
        exact hf1' (idx' / 4) r' (by rw [hdiv', hk, div_pow4_succ])
          (by rw [hk, mod_pow4_succ_eq (by rw [← hdiv', hd']), hmod']; simp)
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
    · have hm : r.toIdx % 4 ^ (4 - (rem - 1)) = path + 2 * 4 ^ (4 - rem) := by
        rw [hk, mod_pow4_succ_eq (by rw [← hdiv, hd]), hmod]
      have ⟨hw2', hf2'⟩ := upsertGo_spec f c2 (rem - 1) (path + 2 * 4 ^ (4 - rem)) (idx / 4) r hw2 hle'
        (by rw [hdiv, hk, div_pow4_succ]) hm
      simp only [upsertGo, hd]
      refine ⟨⟨hpos, hle, hw0, hw1, hw2', hw3⟩, ?_⟩
      intro idx' r' hdiv' hmod'
      have hlt' : idx' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hd'_cases : idx' % 4 = 0 ∨ idx' % 4 = 1 ∨ idx' % 4 = 2 ∨ idx' % 4 = 3 := by omega
      rcases hd'_cases with hd' | hd' | hd' | hd'
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · simp only [findGo, hd, hd']
        exact hf2' (idx' / 4) r' (by rw [hdiv', hk, div_pow4_succ])
          (by rw [hk, mod_pow4_succ_eq (by rw [← hdiv', hd']), hmod'])
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
    · have hm : r.toIdx % 4 ^ (4 - (rem - 1)) = path + 3 * 4 ^ (4 - rem) := by
        rw [hk, mod_pow4_succ_eq (by rw [← hdiv, hd]), hmod]
      have ⟨hw3', hf3'⟩ := upsertGo_spec f c3 (rem - 1) (path + 3 * 4 ^ (4 - rem)) (idx / 4) r hw3 hle'
        (by rw [hdiv, hk, div_pow4_succ]) hm
      simp only [upsertGo, hd]
      refine ⟨⟨hpos, hle, hw0, hw1, hw2, hw3'⟩, ?_⟩
      intro idx' r' hdiv' hmod'
      have hlt' : idx' % 4 < 4 := Nat.mod_lt _ (by decide)
      have hd'_cases : idx' % 4 = 0 ∨ idx' % 4 = 1 ∨ idx' % 4 = 2 ∨ idx' % 4 = 3 := by omega
      rcases hd'_cases with hd' | hd' | hd' | hd'
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · have hne : r' ≠ r := role_ne_of_digit_ne (k := 4 - rem) (by rw [← hdiv', ← hdiv, hd, hd']; omega)
        simp only [findGo, hd', hne, ↓reduceIte]
      · simp only [findGo, hd, hd']
        exact hf3' (idx' / 4) r' (by rw [hdiv', hk, div_pow4_succ])
          (by rw [hk, mod_pow4_succ_eq (by rw [← hdiv', hd']), hmod'])

theorem WF_empty : (RoleTrie.empty : RoleTrie α).WF 4 0 := trivial

theorem WF_upsert {t : RoleTrie α} (hwf : t.WF 4 0) (r : Role) (f : Option α → α) :
    (t.upsert r f).WF 4 0 :=
  (upsertGo_spec f t 4 0 r.toIdx r hwf (Nat.le_refl 4) (by simp) (by simp [Nat.mod_one])).1

theorem find?_empty (r : Role) : (RoleTrie.empty : RoleTrie α).find? r = none := rfl

theorem find?_upsert {t : RoleTrie α} (hwf : t.WF 4 0) (r r' : Role) (f : Option α → α) :
    (t.upsert r f).find? r' = if r' = r then some (f (t.find? r)) else t.find? r' :=
  (upsertGo_spec f t 4 0 r.toIdx r hwf (Nat.le_refl 4) (by simp) (by simp [Nat.mod_one])).2
    r'.toIdx r' (by simp) (by simp [Nat.mod_one])

end RoleTrie

/-! ## `KeyNode`, `IdTrie`, and `KeyTrie` lawfulness -/

theorem auxFind?_auxInsert {α : Type} (ds ds' : List Derived) (v : α) :
    ∀ (m : List (List Derived × α)),
      auxFind? ds' (auxInsert ds v m) =
        if ds' = ds then some v else auxFind? ds' m
  | [] => by simp only [auxInsert, auxFind?, derivedListEqFO_eq, beq_iff_eq]
  | (p, v₀) :: rest => by
    unfold auxInsert
    by_cases hdp : ds = p
    · subst hdp
      simp only [derivedListEqFO_eq, beq_self_eq_true, ↓reduceIte]
      by_cases h' : ds' = ds <;> simp [h', auxFind?]
    · simp only [derivedListEqFO_eq, beq_iff_eq, hdp, ↓reduceIte, auxFind?]
      by_cases h' : ds' = p
      · subst h'
        have hne : ds' ≠ ds := Ne.symm hdp
        simp [hne]
      · simp only [h', ↓reduceIte]
        exact auxFind?_auxInsert ds ds' v rest

theorem KeyNode.findPath_empty {α : Type} :
    ∀ (ds : List Derived), (KeyNode.empty : KeyNode α).findPath ds = none
  | [] => rfl
  | _ :: _ => rfl

theorem KeyNode.findPath_insertPath {α : Type} :
    ∀ (ds ds' : List Derived) (v : α) (node : KeyNode α),
      (node.insertPath ds v).findPath ds' =
        if ds' = ds then some v else node.findPath ds'
  | [], [], _, .mk _ _ => rfl
  | [], _ :: _, _, .mk _ _ => rfl
  | _ :: _, [], _, .mk _ _ => rfl
  | d :: ds, d' :: ds', v, .mk _ aux =>
    auxFind?_auxInsert (d :: ds) (d' :: ds') v aux

theorem nameAssocFind?_upsert {α : Type} (n n' : Name) (f : Option α → α) :
    ∀ (xs : List (Name × α)),
      nameAssocFind? n' (nameAssocUpsert n f xs) =
        if n' = n then some (f (nameAssocFind? n xs)) else nameAssocFind? n' xs
  | [] => by simp [nameAssocUpsert, nameAssocFind?]
  | (k, v) :: rest => by
    unfold nameAssocUpsert
    rw [nameEqFO_eq]
    by_cases hnk : n = k
    · subst hnk
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hn' : n' = n <;> simp [hn', nameAssocFind?]
    · simp only [beq_iff_eq, hnk, ↓reduceIte, nameAssocFind?, nameEqFO_eq]
      by_cases h'k : n' = k
      · subst h'k
        have hne : n' ≠ n := Ne.symm hnk
        simp [hne]
      · simp only [h'k, ↓reduceIte]
        exact nameAssocFind?_upsert n n' f rest

/-- Well-formedness of `IdTrie md α`. -/
def IdTrie.WF {α : Type} : (md : Mode) → IdTrie md α → Prop
  | .anon, t => AddrTrie.WF [] t
  | .meta, t => AddrTrie.WF [] t
  | .source, _ => True

theorem IdTrie.WF_empty {α : Type} (md : Mode) : IdTrie.WF md (IdTrie.empty (α := α) md) := by
  cases md <;> trivial

theorem IdTrie.WF_upsert {α : Type} {md : Mode} {t : IdTrie md α}
    (hwf : IdTrie.WF md t) (i : md.Id) (f : Option α → α) :
    IdTrie.WF md (IdTrie.upsert t i f) := by
  cases md with
  | anon => exact AddrTrie.WF_upsert hwf i f
  | «meta» => exact AddrTrie.WF_upsert hwf i f
  | source => trivial

theorem IdTrie.find?_empty {α : Type} {md : Mode} (i : md.Id) :
    IdTrie.find? (IdTrie.empty (α := α) md) i = none := by
  cases md with
  | anon => exact AddrTrie.find?_empty i
  | «meta» => exact AddrTrie.find?_empty i
  | source => rfl

theorem IdTrie.find?_upsert {α : Type} {md : Mode} {t : IdTrie md α}
    (hwf : IdTrie.WF md t) (i i' : md.Id) (f : Option α → α) :
    IdTrie.find? (IdTrie.upsert t i f) i' =
      if i' = i then some (f (IdTrie.find? t i)) else IdTrie.find? t i' := by
  cases md with
  | anon => exact AddrTrie.find?_upsert hwf i i' f
  | «meta» => exact AddrTrie.find?_upsert hwf i i' f
  | source => exact nameAssocFind?_upsert i i' f t

/-! ## `splitKeyAux` characterization -/

/-- Rebuild a key from a base key and outermost-last `Derived` path. -/
def rebuildKey : Key md → List Derived → Key md
  | base, [] => base
  | base, d :: ds => rebuildKey (.aux base d) ds

theorem rebuildKey_splitKeyAux : ∀ (k : Key md) (acc : List Derived),
    rebuildKey (splitKeyAux k acc).1 (splitKeyAux k acc).2 = rebuildKey k acc
  | .id _, _ => rfl
  | .role _, _ => rfl
  | .aux b d, acc => rebuildKey_splitKeyAux b (d :: acc)

theorem splitKeyAux_not_aux : ∀ (k : Key md) (acc : List Derived) (b' : Key md) (d' : Derived),
    (splitKeyAux k acc).1 ≠ .aux b' d'
  | .id _, _, _, _ => fun h => nomatch h
  | .role _, _, _, _ => fun h => nomatch h
  | .aux b d, acc, b', d' => splitKeyAux_not_aux b (d :: acc) b' d'

theorem splitKeyAux_snd_ne_nil : ∀ (k : Key md) (d : Derived) (acc : List Derived),
    (splitKeyAux k (d :: acc)).2 ≠ []
  | .id _, _, _ => List.cons_ne_nil _ _
  | .role _, _, _ => List.cons_ne_nil _ _
  | .aux b d', d, acc => splitKeyAux_snd_ne_nil b d' (d :: acc)

theorem splitKeyAux_inj {k₁ k₂ : Key md} {acc₁ acc₂ : List Derived}
    (h : splitKeyAux k₁ acc₁ = splitKeyAux k₂ acc₂) :
    rebuildKey k₁ acc₁ = rebuildKey k₂ acc₂ := by
  rw [← rebuildKey_splitKeyAux k₁ acc₁, ← rebuildKey_splitKeyAux k₂ acc₂, h]

theorem splitKeyAux_eq_iff {k₁ k₂ : Key md} :
    splitKeyAux k₁ [] = splitKeyAux k₂ [] ↔ k₁ = k₂ := by
  constructor
  · intro h
    have hr := splitKeyAux_inj h
    simpa [rebuildKey] using hr
  · intro h; subst h; rfl

theorem AddrTrie.insertKeyNodeGo_eq_upsertGo {α : Type} (ds : List Derived) (v : α) :
    ∀ (cur : ByteCursor) (k : Address) (t : AddrTrie (KeyNode α)),
      AddrTrie.insertKeyNodeGo ds v cur k t =
        AddrTrie.upsertGo (KeyNode.insertPathOpt ds v) cur k t
  | _, _, .empty => rfl
  | _, _, .leaf _ _ _ => by
    simp only [AddrTrie.insertKeyNodeGo, AddrTrie.upsertGo, KeyNode.insertPathOpt]
  | cur, k, .here _ next => by
    unfold AddrTrie.insertKeyNodeGo AddrTrie.upsertGo
    cases cur.next with
    | none => rfl
    | some _ => simp only [AddrTrie.insertKeyNodeGo_eq_upsertGo ds v cur k next]
  | cur, k, .branch _ _ _ _ => by
    unfold AddrTrie.insertKeyNodeGo AddrTrie.upsertGo
    cases cur.next with
    | none => rfl
    | some p =>
      rcases p with ⟨c, cur'⟩
      cases c <;> simp only [AddrTrie.insertKeyNodeGo_eq_upsertGo ds v cur' k]

theorem AddrTrie.insertKeyNode_eq_upsert {α : Type} (t : AddrTrie (KeyNode α))
    (k : Address) (ds : List Derived) (v : α) :
    AddrTrie.insertKeyNode t k ds v = AddrTrie.upsert t k (KeyNode.insertPathOpt ds v) :=
  AddrTrie.insertKeyNodeGo_eq_upsertGo ds v (ByteCursor.ofAddress k) k t

theorem RoleTrie.insertKeyNodeGo_eq_upsertGo {α : Type} (ds : List Derived) (v : α) :
    ∀ (rem idx : Nat) (r : Role) (t : RoleTrie (KeyNode α)),
      RoleTrie.insertKeyNodeGo ds v rem idx r t =
        RoleTrie.upsertGo (KeyNode.insertPathOpt ds v) rem idx r t
  | _, _, _, .empty => rfl
  | _, _, _, .leaf _ _ _ => by
    simp only [RoleTrie.insertKeyNodeGo, RoleTrie.upsertGo, KeyNode.insertPathOpt]
  | rem, idx, r, .branch _ _ _ _ => by
    unfold RoleTrie.insertKeyNodeGo RoleTrie.upsertGo
    dsimp only
    have hm : idx % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize idx % 4 = m at hm ⊢
    match m with
    | 0 | 1 | 2 | 3 => simp only [RoleTrie.insertKeyNodeGo_eq_upsertGo ds v (rem - 1) (idx / 4) r]
    | _ + 4 => omega

theorem RoleTrie.insertKeyNode_eq_upsert {α : Type} (t : RoleTrie (KeyNode α))
    (r : Role) (ds : List Derived) (v : α) :
    RoleTrie.insertKeyNode t r ds v = RoleTrie.upsert t r (KeyNode.insertPathOpt ds v) :=
  RoleTrie.insertKeyNodeGo_eq_upsertGo ds v 4 r.toIdx r t

theorem nameAssocInsertKeyNode_eq_upsert {α : Type} (n : Name) (ds : List Derived) (v : α) :
    ∀ (xs : List (Name × KeyNode α)),
      nameAssocInsertKeyNode n ds v xs = nameAssocUpsert n (KeyNode.insertPathOpt ds v) xs
  | [] => rfl
  | (k, _) :: rest => by
    unfold nameAssocInsertKeyNode nameAssocUpsert
    cases nameEqFO n k with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, nameAssocInsertKeyNode_eq_upsert n ds v rest]

theorem IdTrie.insertKeyNode_eq_upsert {α : Type} {md : Mode} (t : IdTrie md (KeyNode α))
    (i : md.Id) (ds : List Derived) (v : α) :
    IdTrie.insertKeyNode t i ds v = IdTrie.upsert t i (KeyNode.insertPathOpt ds v) := by
  cases md with
  | anon => exact AddrTrie.insertKeyNode_eq_upsert t i ds v
  | «meta» => exact AddrTrie.insertKeyNode_eq_upsert t i ds v
  | source => exact nameAssocInsertKeyNode_eq_upsert i ds v t

/-! ## `KeyTrie` well-formedness and lawfulness -/

namespace KeyTrie

variable {md : Mode} {α : Type}

/-- Structural well-formedness invariant of `KeyTrie`. -/
def WF (t : KeyTrie md α) : Prop :=
  t.roles.WF 4 0 ∧ IdTrie.WF md t.ids

theorem WF_empty : (KeyTrie.empty : KeyTrie md α).WF :=
  ⟨RoleTrie.WF_empty, IdTrie.WF_empty md⟩

theorem find?_eq_split (t : KeyTrie md α) (k : Key md) :
    t.find? k =
      match splitKeyAux k [] with
      | (.role r, ds) =>
        match t.roles.find? r with
        | some node => node.findPath ds
        | none => none
      | (.id i, ds) =>
        match IdTrie.find? t.ids i with
        | some node => node.findPath ds
        | none => none
      | (.aux _ _, _) => none := by
  cases k with
  | role r =>
    simp only [find?, splitKeyAux]
    cases t.roles.find? r with
    | none => rfl
    | some node => cases node; rfl
  | id i =>
    simp only [find?, splitKeyAux]
    cases IdTrie.find? t.ids i with
    | none => rfl
    | some node => cases node; rfl
  | aux b d => rfl

theorem insert_eq_split (t : KeyTrie md α) (k : Key md) (v : α) :
    t.insert k v =
      match splitKeyAux k [] with
      | (.role r, ds) =>
        { t with roles := t.roles.upsert r fun
            | some node => node.insertPath ds v
            | none => KeyNode.empty.insertPath ds v }
      | (.id i, ds) =>
        { t with ids := IdTrie.upsert t.ids i fun
            | some node => node.insertPath ds v
            | none => KeyNode.empty.insertPath ds v }
      | (.aux _ _, _) => t := by
  have hfn (ds : List Derived) :
      KeyNode.insertPathOpt ds v =
        (fun | some node => node.insertPath ds v | none => KeyNode.empty.insertPath ds v) := by
    funext o; cases o <;> rfl
  cases k with
  | role r =>
    simp only [insert, splitKeyAux, RoleTrie.insertKeyNode_eq_upsert, hfn]
  | id i =>
    simp only [insert, splitKeyAux, IdTrie.insertKeyNode_eq_upsert, hfn]
  | aux b d =>
    simp only [insert, splitKeyAux]
    cases splitKeyAux b [d] with
    | mk base ds =>
      cases base with
      | role r =>
        simp only [RoleTrie.insertKeyNode_eq_upsert, hfn]
      | id i =>
        simp only [IdTrie.insertKeyNode_eq_upsert, hfn]
      | aux _ _ => rfl

theorem WF_insert {t : KeyTrie md α} (hwf : t.WF) (k : Key md) (v : α) :
    (t.insert k v).WF := by
  rw [insert_eq_split]
  obtain ⟨hr, hi⟩ := hwf
  cases hs : splitKeyAux k [] with
  | mk base ds =>
    cases base with
    | role r => exact ⟨RoleTrie.WF_upsert hr r _, hi⟩
    | id i => exact ⟨hr, IdTrie.WF_upsert hi i _⟩
    | aux b d => exact absurd (congrArg Prod.fst hs) (splitKeyAux_not_aux k [] b d)

theorem find?_empty (k : Key md) : (KeyTrie.empty : KeyTrie md α).find? k = none := by
  rw [find?_eq_split]
  cases splitKeyAux k [] with
  | mk base ds =>
    cases base with
    | role r => simp [KeyTrie.empty, RoleTrie.find?_empty]
    | id i => simp [KeyTrie.empty, IdTrie.find?_empty]
    | aux _ _ => rfl

theorem find?_insert {t : KeyTrie md α} (hwf : t.WF) (k k' : Key md) (v : α) :
    (t.insert k v).find? k' = if k' == k then some v else t.find? k' := by
  rw [find?_eq_split, find?_eq_split, insert_eq_split]
  obtain ⟨hr, hi⟩ := hwf
  cases hs : splitKeyAux k [] with
  | mk base ds =>
    cases hs' : splitKeyAux k' [] with
    | mk base' ds' =>
      have hkey : (k' == k) = decide (base' = base ∧ ds' = ds) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq, decide_eq_true_iff, ← splitKeyAux_eq_iff, hs, hs', Prod.mk.injEq]
      rw [hkey]
      cases base with
      | role r =>
        cases base' with
        | role r' =>
          dsimp only
          rw [RoleTrie.find?_upsert hr r r']
          by_cases hrr : r' = r
          · subst hrr
            simp only [↓reduceIte, true_and, decide_eq_true_iff]
            cases hrf : t.roles.find? r' with
            | none =>
              rw [KeyNode.findPath_insertPath, KeyNode.findPath_empty]
            | some node =>
              rw [KeyNode.findPath_insertPath]
          · simp [hrr]
        | id i' => simp
        | aux _ _ => simp
      | id i =>
        cases base' with
        | role r' => simp
        | id i' =>
          dsimp only
          rw [IdTrie.find?_upsert hi i i']
          by_cases hii : i' = i
          · subst hii
            simp only [↓reduceIte, true_and, decide_eq_true_iff]
            cases hif : IdTrie.find? t.ids i' with
            | none =>
              rw [KeyNode.findPath_insertPath, KeyNode.findPath_empty]
            | some node =>
              rw [KeyNode.findPath_insertPath]
          · simp [hii]
        | aux _ _ => simp
      | aux b d => exact absurd (congrArg Prod.fst hs) (splitKeyAux_not_aux k [] b d)

theorem contains_empty (k : Key md) : (KeyTrie.empty : KeyTrie md α).contains k = false := by
  simp [contains, find?_empty]

theorem contains_insert {t : KeyTrie md α} (hwf : t.WF) (k k' : Key md) (v : α) :
    (t.insert k v).contains k' = (k' == k || t.contains k') := by
  simp only [contains, find?_insert hwf]
  by_cases h : (k' == k) = true
  · simp [h]
  · simp [h]

end KeyTrie

end Ix.Kernel
