import IxCC.Src.NatMap
import IxCC.Src.Proof.NatMap
import IxCC.Ixon.Address

/-! # A persistent address-keyed map every kernel can evaluate (`Src.AddrMap`)

`Std.HashMap Ixon.Address α` hashes its key through `instHashableAddress` →
`instHashableArray` → `mixHash`, an `@[extern]` `opaque` constant, and indexes its
buckets with a `USize` of `System.Platform.numBits` bits, whose value is the
`opaque` `System.Platform.getNumBits`: neither Lean's kernel nor IxVM's reducer can
evaluate a lookup (`IxCCTests.EvalCert.VmProbes`, the evaluation-certificate lane's
notes). `AddrMap α` is a `NatMap` (a binary trie, structural in every operation)
keyed by a pure function of the address's first eight bytes (`addrKey`), with
the (rare) addresses that share them kept in a bucket list searched by address
equality. Lookups and insertions reduce on closed terms, in time logarithmic in the
key and linear in the bucket. A map is also a closed term: a decoded environment
(`Ixon.V3.Env`, whose records and blobs are `AddrMap`s) can be written as a literal
that reduces, which a `Std.HashMap` value, built only by hashing insertions, cannot.

`insert` replaces the value at an address already present, as `Std.HashMap.insert`
does, so a map built by the same insertions answers every `get?` as the hash map
does (`get?_insert_self`, `get?_insert_ne`). The producer's address index of a program
(`Src.Table.addrIndex`) is one; `IxCCTests.EvalCert.AddrMapProbe` evaluates it on the fib program
under Lean's kernel and IxVM.

**Order.** `toList` (and `toArray`, `keys`, `fold`, `for … in`) lists the entries in the
order of their addresses' first eight bytes read big-endian, i.e. in address order up to
those bytes: `addrKey` stores the eight bytes bit-reversed above a top bit (`2^64`), so the
trie, which branches on the key's low bit first, branches on the address's high bit first,
and every key has the same 65 bits (no entry sits on another's path). Entries sharing the
eight bytes (one bucket) are listed in insertion order, which is address order for maps
built in ascending address order, as the decoder builds an environment's (its sections are
strictly ascending). A `Std.HashMap` lists its entries in hash order. -/

set_option autoImplicit false

namespace IxCC.Src

/-- A byte's eight bits in reverse order (for `b < 256`: the multiply spreads five copies of
the byte, the mask keeps one bit of each in reversed position, and the residue modulo
`2^10 - 1` sums them). Three operations every kernel computes on literals. -/
def revByte (b : Nat) : Nat := ((b * 0x0202020202) &&& 0x010884422010) % 1023

/-- The key of an address: its first eight bytes, each bit-reversed, little-endian, above the
top bit `2^64` (module note, "Order"). -/
def addrKey (a : Ixon.Address) : Nat :=
  (a.hash.data.toList.take 8).foldr (fun b n => n * 256 + revByte b.toNat) 1

/-- A map from addresses to `α`: a trie on `addrKey`, each node a bucket of the
entries whose addresses share the key. -/
structure AddrMap (α : Type) where
  trie : NatMap (List (Ixon.Address × α))
  deriving Inhabited

namespace AddrMap

variable {α : Type}

def empty : AddrMap α := ⟨.empty⟩

instance : EmptyCollection (AddrMap α) := ⟨empty⟩

/-- The value at `a` in a bucket. -/
def bucketGet? (a : Ixon.Address) : List (Ixon.Address × α) → Option α
  | [] => none
  | (b, x) :: rest => if a == b then some x else bucketGet? a rest

/-- A bucket with `a` bound to `x` (replacing the entry for `a`, else appended). -/
def bucketSet (a : Ixon.Address) (x : α) : List (Ixon.Address × α) → List (Ixon.Address × α)
  | [] => [(a, x)]
  | (b, y) :: rest => if a == b then (a, x) :: rest else (b, y) :: bucketSet a x rest

def get? (m : AddrMap α) (a : Ixon.Address) : Option α :=
  match m.trie.get? (addrKey a) with
  | some bucket => bucketGet? a bucket
  | none => none

def contains (m : AddrMap α) (a : Ixon.Address) : Bool := (m.get? a).isSome

def insert (m : AddrMap α) (a : Ixon.Address) (x : α) : AddrMap α :=
  let k := addrKey a
  { trie := m.trie.insert k (bucketSet a x ((m.trie.get? k).getD [])) }

/-- The map without an entry for `a`. -/
def erase (m : AddrMap α) (a : Ixon.Address) : AddrMap α :=
  match m.trie.get? (addrKey a) with
  | some bucket => { trie := m.trie.insert (addrKey a) (bucket.filter fun p => !(p.1 == a)) }
  | none => m

/-- The map with the pairs inserted from left to right (a later pair wins). -/
def ofList (xs : List (Ixon.Address × α)) : AddrMap α :=
  xs.foldl (fun m (a, x) => m.insert a x) empty

/-- Every entry, in the order of the module note ("Order"). -/
def toList (m : AddrMap α) : List (Ixon.Address × α) :=
  m.trie.toList.flatMap fun p => p.2

def toArray (m : AddrMap α) : Array (Ixon.Address × α) := m.toList.toArray

/-- The addresses with an entry, in `toList`'s order. -/
def keys (m : AddrMap α) : List Ixon.Address := m.toList.map (·.1)

/-- The number of entries. -/
def size (m : AddrMap α) : Nat := m.toList.length

def isEmpty (m : AddrMap α) : Bool := m.toList.isEmpty

/-- Fold over the entries in `toList`'s order (`Std.HashMap.fold`'s argument order). -/
def fold {β : Type} (f : β → Ixon.Address → α → β) (init : β) (m : AddrMap α) : β :=
  m.toList.foldl (fun acc p => f acc p.1 p.2) init

instance : GetElem? (AddrMap α) Ixon.Address α (fun m a => m.contains a = true) where
  getElem m a h := (m.get? a).get h
  getElem? m a := m.get? a

instance {m : Type → Type} [Monad m] : ForIn m (AddrMap α) (Ixon.Address × α) where
  forIn x b f := forIn x.toList b f

/-! ## Lookups after an insertion or erasure -/

theorem getElem?_eq (m : AddrMap α) (a : Ixon.Address) : m[a]? = m.get? a := rfl

theorem get?_empty (a : Ixon.Address) : (empty : AddrMap α).get? a = none := rfl

theorem bucketGet?_bucketSet_self (a : Ixon.Address) (x : α) (b : List (Ixon.Address × α)) :
    bucketGet? a (bucketSet a x b) = some x := by
  induction b with
  | nil => simp [bucketSet, bucketGet?]
  | cons p rest ih =>
    obtain ⟨c, y⟩ := p
    by_cases h : a == c
    · simp [bucketSet, bucketGet?, h]
    · simp [bucketSet, bucketGet?, h, ih]

theorem bucketGet?_bucketSet_ne {a a' : Ixon.Address} (x : α) (b : List (Ixon.Address × α))
    (hne : (a' == a) = false) :
    bucketGet? a' (bucketSet a x b) = bucketGet? a' b := by
  induction b with
  | nil => simp [bucketSet, bucketGet?, hne]
  | cons p rest ih =>
    obtain ⟨c, y⟩ := p
    by_cases h : a == c
    · have hc : c = a := (Ixon.Address.eq_of_beq h).symm
      subst hc
      simp [bucketSet, bucketGet?, hne]
    · simp [bucketSet, bucketGet?, h, ih]

theorem get?_insert_self (m : AddrMap α) (a : Ixon.Address) (x : α) :
    (m.insert a x).get? a = some x := by
  unfold get? insert
  simp only [NatMap.get?_insert_self, bucketGet?_bucketSet_self]

theorem get?_insert_ne (m : AddrMap α) {a a' : Ixon.Address} (x : α) (hne : (a' == a) = false) :
    (m.insert a x).get? a' = m.get? a' := by
  unfold get? insert
  by_cases hk : addrKey a' = addrKey a
  · simp only [hk, NatMap.get?_insert_self, bucketGet?_bucketSet_ne x _ hne]
    cases m.trie.get? (addrKey a) <;> rfl
  · simp only [NatMap.get?_insert_ne _ _ hk]

theorem bucketGet?_filter_self (a : Ixon.Address) (b : List (Ixon.Address × α)) :
    bucketGet? a (b.filter fun p => !(p.1 == a)) = none := by
  induction b with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, y⟩ := p
    by_cases h : c = a
    · subst h
      simp [List.filter, ih]
    · have h1 : (c == a) = false := (beq_eq_false_iff_ne).2 h
      have h2 : (a == c) = false := (beq_eq_false_iff_ne).2 (Ne.symm h)
      simp [List.filter, h1, bucketGet?, h2, ih]

theorem bucketGet?_filter_ne {a a' : Ixon.Address} (b : List (Ixon.Address × α))
    (hne : (a' == a) = false) :
    bucketGet? a' (b.filter fun p => !(p.1 == a)) = bucketGet? a' b := by
  induction b with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, y⟩ := p
    by_cases h : c = a
    · subst h
      simp [List.filter, bucketGet?, hne, ih]
    · have h1 : (c == a) = false := (beq_eq_false_iff_ne).2 h
      simp [List.filter, h1, bucketGet?, ih]

theorem get?_erase_self (m : AddrMap α) (a : Ixon.Address) : (m.erase a).get? a = none := by
  unfold erase
  cases hb : m.trie.get? (addrKey a) with
  | none => simp only [get?, hb]
  | some bucket =>
    simp only [get?, NatMap.get?_insert_self, bucketGet?_filter_self]

theorem get?_erase_ne (m : AddrMap α) {a a' : Ixon.Address} (hne : (a' == a) = false) :
    (m.erase a).get? a' = m.get? a' := by
  unfold erase
  cases hb : m.trie.get? (addrKey a) with
  | none => rfl
  | some bucket =>
    unfold get?
    by_cases hk : addrKey a' = addrKey a
    · simp only [hk, NatMap.get?_insert_self, hb, bucketGet?_filter_ne _ hne]
    · simp only [NatMap.get?_insert_ne _ _ hk]

/-! ## Membership in `toList` -/

theorem mem_of_bucketGet? {a : Ixon.Address} {x : α} :
    ∀ {b : List (Ixon.Address × α)}, bucketGet? a b = some x → (a, x) ∈ b
  | [], h => by cases h
  | (c, y) :: rest, h => by
    by_cases hc : a = c
    · subst hc
      simp only [bucketGet?, BEq.rfl, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hc' : (a == c) = false := (beq_eq_false_iff_ne).2 hc
      simp only [bucketGet?, hc', Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_bucketGet? h)

/-- Every lookup is listed. -/
theorem mem_toList_of_get? {m : AddrMap α} {a : Ixon.Address} {x : α} (h : m.get? a = some x) :
    (a, x) ∈ m.toList := by
  unfold get? at h
  cases hb : m.trie.get? (addrKey a) with
  | none => simp [hb] at h
  | some bucket =>
    simp only [hb] at h
    exact List.mem_flatMap.2 ⟨(addrKey a, bucket), NatMap.mem_toList hb, mem_of_bucketGet? h⟩

/-- The maps `empty`, `insert`, `erase` and `ofList` build: a trie `NatMap.Inv`, and in each
bucket addresses of the bucket's key, none twice. -/
def WF (m : AddrMap α) : Prop :=
  m.trie.Inv ∧ ∀ k b, m.trie.get? k = some b → (∀ p ∈ b, addrKey p.1 = k) ∧ (b.map (·.1)).Nodup

theorem bucketGet?_of_mem {a : Ixon.Address} {x : α} :
    ∀ {b : List (Ixon.Address × α)}, (b.map (·.1)).Nodup → (a, x) ∈ b → bucketGet? a b = some x
  | [], _, h => by cases h
  | (c, y) :: rest, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hc : a = c
    · subst hc
      rcases List.mem_cons.1 h with e | h
      · cases e
        simp [bucketGet?]
      · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hn.1
    · have hc' : (a == c) = false := (beq_eq_false_iff_ne).2 hc
      simp only [bucketGet?, hc', Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.1 h with e | h
      · cases e; exact absurd rfl hc
      · exact bucketGet?_of_mem hn.2 h

/-- On a map `WF`, the listed entries are exactly the lookups. -/
theorem mem_toList_iff {m : AddrMap α} (hm : m.WF) {a : Ixon.Address} {x : α} :
    (a, x) ∈ m.toList ↔ m.get? a = some x := by
  refine ⟨fun h => ?_, mem_toList_of_get?⟩
  obtain ⟨⟨k, b⟩, hkb, hab⟩ := List.mem_flatMap.1 h
  have hget := NatMap.get?_of_mem_toList hm.1 hkb
  obtain ⟨hkeys, hn⟩ := hm.2 k b hget
  have hk : addrKey a = k := hkeys (a, x) hab
  unfold get?
  rw [hk, hget]
  exact bucketGet?_of_mem hn hab

/-- On a map `WF`, the keys are exactly the addresses with an entry. -/
theorem mem_keys_iff {m : AddrMap α} (hm : m.WF) {a : Ixon.Address} :
    a ∈ m.keys ↔ m.contains a = true := by
  unfold keys contains
  constructor
  · intro h
    obtain ⟨⟨a', x⟩, hp, e⟩ := List.mem_map.1 h
    dsimp only at e
    subst e
    have hx := (mem_toList_iff hm).1 hp
    simp [hx]
  · intro h
    cases hx : m.get? a with
    | none => simp [hx] at h
    | some x => exact List.mem_map.2 ⟨(a, x), mem_toList_of_get? hx, rfl⟩

theorem mem_bucketSet {a : Ixon.Address} {x : α} {p : Ixon.Address × α} :
    ∀ {b : List (Ixon.Address × α)}, p ∈ bucketSet a x b → p = (a, x) ∨ p ∈ b
  | [], h => .inl (List.mem_singleton.1 h)
  | (c, y) :: rest, h => by
    by_cases hc : a = c
    · subst hc
      simp only [bucketSet, BEq.rfl, ↓reduceIte] at h
      rcases List.mem_cons.1 h with e | h
      · exact .inl e
      · exact .inr (List.mem_cons_of_mem _ h)
    · have hc' : (a == c) = false := (beq_eq_false_iff_ne).2 hc
      simp only [bucketSet, hc', Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.1 h with e | h
      · exact .inr (by rw [e]; exact List.mem_cons_self)
      · rcases mem_bucketSet h with e | h
        · exact .inl e
        · exact .inr (List.mem_cons_of_mem _ h)

theorem nodup_bucketSet {a : Ixon.Address} {x : α} :
    ∀ {b : List (Ixon.Address × α)}, (b.map (·.1)).Nodup → ((bucketSet a x b).map (·.1)).Nodup
  | [], _ => by simp [bucketSet]
  | (c, y) :: rest, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hc : a = c
    · subst hc
      simp only [bucketSet, BEq.rfl, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact hn
    · have hc' : (a == c) = false := (beq_eq_false_iff_ne).2 hc
      simp only [bucketSet, hc', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_bucketSet hn.2⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hmem
      rcases mem_bucketSet hp with e' | hp
      · subst e'
        exact hc e
      · exact hn.1 (List.mem_map.2 ⟨p, hp, e⟩)

theorem wf_empty : (empty : AddrMap α).WF :=
  ⟨NatMap.inv_leaf, fun _ _ h => by cases h⟩

theorem wf_insert {m : AddrMap α} (hm : m.WF) (a : Ixon.Address) (x : α) : (m.insert a x).WF := by
  refine ⟨NatMap.inv_insert hm.1 _ _, fun k b hb => ?_⟩
  have hb' : (m.trie.insert (addrKey a) (bucketSet a x ((m.trie.get? (addrKey a)).getD []))).get? k
      = some b := hb
  rw [NatMap.get?_insert] at hb'
  split at hb'
  · rename_i hk
    subst hk
    cases hb'
    have hold : (∀ p ∈ (m.trie.get? (addrKey a)).getD [], addrKey p.1 = addrKey a) ∧
        (((m.trie.get? (addrKey a)).getD []).map (·.1)).Nodup := by
      cases ho : m.trie.get? (addrKey a) with
      | none => exact ⟨fun _ h => (by cases h), List.nodup_nil⟩
      | some ob => exact hm.2 _ ob ho
    refine ⟨fun p hp => ?_, nodup_bucketSet hold.2⟩
    rcases mem_bucketSet hp with e | hp
    · subst e; rfl
    · exact hold.1 p hp
  · exact hm.2 k b hb'

theorem wf_erase {m : AddrMap α} (hm : m.WF) (a : Ixon.Address) : (m.erase a).WF := by
  unfold erase
  cases ho : m.trie.get? (addrKey a) with
  | none => exact hm
  | some ob =>
    refine ⟨NatMap.inv_insert hm.1 _ _, fun k b hb => ?_⟩
    have hb' : (m.trie.insert (addrKey a) (ob.filter fun p => !(p.1 == a))).get? k = some b := hb
    rw [NatMap.get?_insert] at hb'
    split at hb'
    · rename_i hk
      subst hk
      cases hb'
      obtain ⟨hkeys, hn⟩ := hm.2 _ ob ho
      refine ⟨fun p hp => hkeys p (List.mem_filter.1 hp).1, ?_⟩
      exact hn.sublist ((List.filter_sublist).map _)
    · exact hm.2 k b hb'

theorem wf_ofList (xs : List (Ixon.Address × α)) : (ofList xs).WF := by
  unfold ofList
  suffices h : ∀ (ys : List (Ixon.Address × α)) (m : AddrMap α), m.WF →
      (ys.foldl (fun m (a, x) => m.insert a x) m).WF from h xs empty wf_empty
  intro ys
  induction ys with
  | nil => exact fun _ h => h
  | cons p ys ih =>
    obtain ⟨a, x⟩ := p
    exact fun m h => ih _ (wf_insert h a x)

/-! ## Building from a list -/

theorem get?_foldl_insert {f : AddrMap α → Ixon.Address × α → AddrMap α}
    (hf : ∀ m p, f m p = m.insert p.1 p.2) :
    ∀ (xs : List (Ixon.Address × α)) (m : AddrMap α), (xs.map (·.1)).Nodup →
      (∀ a, a ∉ xs.map (·.1) → (xs.foldl f m).get? a = m.get? a) ∧
        ∀ a x, (a, x) ∈ xs → (xs.foldl f m).get? a = some x
  | [], _, _ => ⟨fun _ _ => rfl, fun _ _ h => by cases h⟩
  | (a₀, x₀) :: xs, m, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h₁, h₂⟩ := get?_foldl_insert hf xs (f m (a₀, x₀)) hn.2
    rw [List.foldl_cons]
    refine ⟨fun a ha => ?_, fun a x ha => ?_⟩
    · rw [List.map_cons, List.mem_cons, not_or] at ha
      rw [h₁ a ha.2, hf, get?_insert_ne _ _ ((beq_eq_false_iff_ne).2 ha.1)]
    · rcases List.mem_cons.1 ha with e | ha
      · cases e
        rw [h₁ _ hn.1, hf, get?_insert_self]
      · exact h₂ a x ha

/-- A pair of a list without repeated addresses is a lookup of the map built from it. -/
theorem get?_ofList {xs : List (Ixon.Address × α)} (hn : (xs.map (·.1)).Nodup) {a : Ixon.Address}
    {x : α} (h : (a, x) ∈ xs) : (ofList xs).get? a = some x :=
  (get?_foldl_insert (fun _ _ => rfl) xs empty hn).2 a x h

/-- An address no pair of such a list names has no entry. -/
theorem get?_ofList_of_not_mem {xs : List (Ixon.Address × α)} (hn : (xs.map (·.1)).Nodup)
    {a : Ixon.Address} (h : a ∉ xs.map (·.1)) : (ofList xs).get? a = none :=
  (get?_foldl_insert (fun _ _ => rfl) xs empty hn).1 a h

end AddrMap

end IxCC.Src
