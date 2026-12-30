module

public import IxCK.Kernel.Key

@[expose] public section

/-!
# Pure persistent `KeyTrie`

A Mathlib-free, `Std`-free, `UInt64`-hash-free persistent map keyed by `Key md`:
* `.role r` keys live in a 4-way leaf-compressed radix trie (`RoleTrie`,
  depth `≤ 4` for all 108 roles);
* `.id a` keys in `.anon`/`.meta` mode (`Address`) live in a 4-way leaf-compressed
  radix trie (`AddrTrie`) with 4-word `.branch` nodes and 4-crumb-per-byte
  unrolled lookup directly over `a.hash.data.toList` (zero `ByteCursor`
  allocations on lookup, zero random-access indexing, zero `USize`, zero `UInt64`
  hashing, ~2 lookup calls on 5,000–99,000 BLAKE3 addresses);
* `.aux base d` keys branch off their base key's `KeyNode` via a flat
  `List (List Derived × α)` association list (non-mutual so `IxCC` erasure
  compiles with zero mutual recursors).

Every operation is pure, total, and structurally terminating; lawfulness
(`find?_insert`) is proved in `IxCK/Kernel/Verify/KeyTrie.lean`.
-/

namespace Ix.Kernel

/-! ## First-order structural equalities (zero `DecidableEq` / `List.beq` closures) -/

/-- Byte-first structural equality on `List UInt8` (nested single-scrutinee `match`, zero closures). -/
def uint8ListEq : List UInt8 → List UInt8 → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => Nat.beq x.toNat y.toNat && uint8ListEq xs ys'

private theorem uint8ListEq_eq_dec : ∀ (xs ys : List UInt8), uint8ListEq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [uint8ListEq, uint8ListEq_eq_dec xs ys]
    by_cases hxy : x = y
    · subst hxy
      have hr : Nat.beq x.toNat x.toNat = true := Nat.beq_refl _
      simp only [hr, Bool.true_and]
      by_cases hxs : xs = ys <;> simp [hxs]
    · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt8.toNat_inj.mp h)
      have hf : Nat.beq x.toNat y.toNat = false := by
        cases h : Nat.beq x.toNat y.toNat with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hne
      simp [hf, hxy]

/-- Byte-first structural equality on `Address` (`addressEq_eq` proves it equals `BEq.beq`). -/
def addressEq (a b : Address) : Bool :=
  uint8ListEq a.hash.data.toList b.hash.data.toList

private theorem addressEq_eq_dec_kt (a b : Address) : addressEq a b = decide (a = b) := by
  unfold addressEq
  rw [uint8ListEq_eq_dec]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  by_cases h : la = lb
  · subst h; simp
  · simp [h]

@[csimp] theorem addressEq_eq_fast : @addressEq = @addrBeqFast := by
  funext a b
  rw [addressEq_eq_dec_kt, addrBeqFast_eq]

/-- First-order equality on `Role` via its bijective index (`0..107`), avoiding 108-ctor `DecidableEq`. -/
@[inline] def roleEqFO (a b : Role) : Bool :=
  Nat.beq a.toIdx b.toIdx

/-- Constructor tag of `Derived` (`0..21`), enumerating all 22 constructors explicitly. -/
def derivedTag : Derived → Nat
  | .model => 0 | .impl => 1 | .tag => 2 | .auxFamily => 3
  | .member _ => 4 | .ctor _ => 5 | .recursor => 6 | .iota _ => 7
  | .eta => 8 | .unitlike => 9 | .projModel _ => 10 | .projIota => 11
  | .projFn _ => 12 | .projTable => 13 | .pack _ => 14 | .unpack _ => 15
  | .unpackPack _ => 16 | .packUnpack _ => 17 | .congrPack _ => 18
  | .unpackAll => 19 | .packUnpackAll => 20 | .implRec => 21

/-- Numeric payload of `Derived` (`0` for nullary constructors), enumerating all 22 constructors explicitly. -/
def derivedArg : Derived → Nat
  | .model => 0 | .impl => 0 | .tag => 0 | .auxFamily => 0
  | .member k => k | .ctor j => j | .recursor => 0 | .iota j => j
  | .eta => 0 | .unitlike => 0 | .projModel i => i | .projIota => 0
  | .projFn i => i | .projTable => 0 | .pack j => j | .unpack j => j
  | .unpackPack j => j | .packUnpack j => j | .congrPack j => j
  | .unpackAll => 0 | .packUnpackAll => 0 | .implRec => 0

/-- First-order equality on `Derived` (2 `Nat.beq`s, zero `DecidableEq` closures). -/
@[inline] def derivedEqFO (a b : Derived) : Bool :=
  Nat.beq (derivedTag a) (derivedTag b) && Nat.beq (derivedArg a) (derivedArg b)

/-- First-order equality on `List Derived` (nested single-scrutinee `match`, zero `List.beq`). -/
def derivedListEqFO : List Derived → List Derived → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => derivedEqFO x y && derivedListEqFO xs ys'

/-- First-order equality on `String` via its UTF-8 bytes (zero `String.decEq`,
zero `List.hasDecEq`, zero `Char` decoding). -/
def stringEqFO (a b : String) : Bool :=
  uint8ListEq a.toByteArray.data.toList b.toByteArray.data.toList

@[inline] def stringEqFOFast (a b : String) : Bool := a == b

@[csimp] theorem stringEqFO_eq_fast : @stringEqFO = @stringEqFOFast := by
  funext a b
  unfold stringEqFO stringEqFOFast
  rw [uint8ListEq_eq_dec, Bool.eq_iff_iff]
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

/-- First-order structural equality on `Name` (nested single-scrutinee `match`,
zero `DecidableEq Name`, zero `String.decEq`). -/
def nameEqFO : Name → Name → Bool
  | .anonymous, b =>
    match b with
    | .anonymous => true
    | .str _ _ => false
    | .num _ _ => false
  | .str p₁ s₁, b =>
    match b with
    | .anonymous => false
    | .str p₂ s₂ => stringEqFO s₁ s₂ && nameEqFO p₁ p₂
    | .num _ _ => false
  | .num p₁ n₁, b =>
    match b with
    | .anonymous => false
    | .str _ _ => false
    | .num p₂ n₂ => Nat.beq n₁ n₂ && nameEqFO p₁ p₂

/-- Mode-specialized first-order equality on `md.Id` (`addressEq` in `.anon`/`.meta`,
`nameEqFO` in `.source`; zero `DecidableEq`). -/
def keyIdEqFO : {md : Mode} → md.Id → md.Id → Bool
  | .anon, a, b => addressEq a b
  | .meta, a, b => addressEq a b
  | .source, a, b => nameEqFO a b

/-- First-order structural equality on `Key md` (nested single-scrutinee `match`, zero `DecidableEq`). -/
def keyEqFO : Key md → Key md → Bool
  | .id a, b =>
    match b with
    | .id b' => keyIdEqFO a b'
    | .role _ => false
    | .aux _ _ => false
  | .role r₁, b =>
    match b with
    | .id _ => false
    | .role r₂ => roleEqFO r₁ r₂
    | .aux _ _ => false
  | .aux k₁ d₁, b =>
    match b with
    | .id _ => false
    | .role _ => false
    | .aux k₂ d₂ => derivedEqFO d₁ d₂ && keyEqFO k₁ k₂

private def derivedOfTagArgKT (t a : Nat) : Option Derived :=
  match t with
  | 0 => some .model | 1 => some .impl | 2 => some .tag | 3 => some .auxFamily
  | 4 => some (.member a) | 5 => some (.ctor a) | 6 => some .recursor | 7 => some (.iota a)
  | 8 => some .eta | 9 => some .unitlike | 10 => some (.projModel a) | 11 => some .projIota
  | 12 => some (.projFn a) | 13 => some .projTable | 14 => some (.pack a)
  | 15 => some (.unpack a) | 16 => some (.unpackPack a) | 17 => some (.packUnpack a)
  | 18 => some (.congrPack a) | 19 => some .unpackAll | 20 => some .packUnpackAll
  | 21 => some .implRec | _ => none

private theorem derivedOfTagArgKT_self (d : Derived) :
    derivedOfTagArgKT (derivedTag d) (derivedArg d) = some d := by
  cases d <;> rfl

private theorem derivedEqFO_eq_beq_kt (a b : Derived) : derivedEqFO a b = (a == b) := by
  unfold derivedEqFO
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨ht, ha⟩
    have h1 := derivedOfTagArgKT_self a
    rw [Nat.eq_of_beq_eq_true ht, Nat.eq_of_beq_eq_true ha, derivedOfTagArgKT_self] at h1
    exact (Option.some.inj h1).symm
  · intro h; subst h; exact ⟨Nat.beq_refl _, Nat.beq_refl _⟩

private theorem roleEqFO_eq_beq_kt (a b : Role) : roleEqFO a b = (a == b) := by
  unfold roleEqFO
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => Role.toIdx_inj (Nat.eq_of_beq_eq_true h), fun h => by subst h; exact Nat.beq_refl _⟩

private theorem nameEqFO_eq_beq_kt : ∀ (a b : Name), nameEqFO a b = (a == b)
  | .anonymous, b => by
    cases b with
    | anonymous => exact (beq_self_eq_true Name.anonymous).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .str p₁ s₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str p₂ s₂ =>
      have hs := congrFun (congrFun stringEqFO_eq_fast s₁) s₂
      unfold stringEqFOFast at hs
      simp only [nameEqFO, hs, nameEqFO_eq_beq_kt p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.str.injEq]
      exact ⟨fun ⟨hs, hp⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hs, hp⟩⟩
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .num p₁ n₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num p₂ n₂ =>
      simp only [nameEqFO, nameEqFO_eq_beq_kt p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.num.injEq]
      exact ⟨fun ⟨hn, hp⟩ => ⟨hp, Nat.eq_of_beq_eq_true hn⟩,
             fun ⟨hp, hn⟩ => ⟨by subst hn; exact Nat.beq_refl _, hp⟩⟩

private theorem keyIdEqFO_eq_beq_kt {md : Mode} (a b : md.Id) : keyIdEqFO a b = (a == b) := by
  cases md with
  | anon => exact (addressEq_eq_dec_kt a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | «meta» => exact (addressEq_eq_dec_kt a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | source => exact nameEqFO_eq_beq_kt a b

private theorem keyEqFO_eq_beq_aux : ∀ {md : Mode} (a b : Key md), keyEqFO a b = (a == b)
  | _, .id a, b => by
    cases b with
    | id b' =>
      simp only [keyEqFO, keyIdEqFO_eq_beq_kt]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Key.id.injEq]
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | _, .role r₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role r₂ =>
      simp only [keyEqFO, roleEqFO_eq_beq_kt]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Key.role.injEq]
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | _, .aux k₁ d₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux k₂ d₂ =>
      simp only [keyEqFO, derivedEqFO_eq_beq_kt, keyEqFO_eq_beq_aux k₁ k₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Key.aux.injEq]
      exact ⟨fun ⟨hd, hk⟩ => ⟨hk, hd⟩, fun ⟨hk, hd⟩ => ⟨hd, hk⟩⟩

@[inline] def keyEqFOFast {md : Mode} (a b : Key md) : Bool := a == b

@[csimp] theorem keyEqFO_eq_fast : @keyEqFO = @keyEqFOFast := by
  funext md a b
  exact keyEqFO_eq_beq_aux a b

/-! ## 2-bit crumb stream over `Address` bytes -/

/-- One 2-bit radix digit (`0..3`). -/
inductive Crumb where
  | c0 | c1 | c2 | c3
  deriving DecidableEq, Repr, Inhabited

/-- Numeric tag of `Crumb` (`0..3`). -/
@[inline] def crumbTag : Crumb → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

/-- First-order equality on `Crumb` (zero `DecidableEq`). -/
@[inline] def crumbEqFO (a b : Crumb) : Bool :=
  Nat.beq (crumbTag a) (crumbTag b)

/-- Map a 2-bit natural number (`0..3`) to its `Crumb`. -/
@[inline] def crumbOfNat : Nat → Crumb
  | 0 => .c0
  | 1 => .c1
  | 2 => .c2
  | _ => .c3

/-- The four little-endian 2-bit crumbs (`0..3` each) of a single byte. -/
structure ByteCrumbs4 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving Repr, Inhabited

/-- Decompose a byte into its four little-endian 2-bit crumbs (`0..3` each).
Matches the `ixvm.bytes.byte_crumbs4` bit-decomposition layout. -/
def byteCrumbs4 (b : UInt8) : ByteCrumbs4 :=
  let n := b.toNat
  ⟨n % 4, (n / 4) % 4, (n / 16) % 4, (n / 64) % 4⟩

/-- Streaming cursor yielding the 2-bit crumbs of an `Address`'s byte list in
little-endian crumb order within each byte, without random-access indexing. -/
inductive ByteCursor where
  | done (rest : List UInt8)
  | rem1 (c3 : Nat) (rest : List UInt8)
  | rem2 (c2 c3 : Nat) (rest : List UInt8)
  | rem3 (c1 c2 c3 : Nat) (rest : List UInt8)
  deriving Repr, Inhabited

namespace ByteCursor

/-- Cursor positioned at the start of `a.hash.data.toList`. -/
@[inline] def ofAddress (a : Address) : ByteCursor :=
  .done a.hash.data.toList

/-- Exact number of crumbs remaining in `cur`. -/
def len : ByteCursor → Nat
  | .done rest => 4 * rest.length
  | .rem1 _ rest => 4 * rest.length + 1
  | .rem2 _ _ rest => 4 * rest.length + 2
  | .rem3 _ _ _ rest => 4 * rest.length + 3

/-- Pop the next 2-bit crumb and advance the cursor. -/
def next : ByteCursor → Option (Crumb × ByteCursor)
  | .done [] => none
  | .done (b :: rest) =>
    match byteCrumbs4 b with
    | .mk c0 c1 c2 c3 => some (crumbOfNat c0, .rem3 c1 c2 c3 rest)
  | .rem3 c1 c2 c3 rest => some (crumbOfNat c1, .rem2 c2 c3 rest)
  | .rem2 c2 c3 rest => some (crumbOfNat c2, .rem1 c3 rest)
  | .rem1 c3 rest => some (crumbOfNat c3, .done rest)

theorem len_next {cur cur' : ByteCursor} {c : Crumb}
    (h : cur.next = some (c, cur')) : cur'.len + 1 = cur.len := by
  cases cur with
  | done rest =>
    cases rest with
    | nil => cases h
    | cons _ _ =>
      simp only [next, byteCrumbs4, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [len, List.length_cons]
      omega
  | rem1 _ _ =>
    simp only [next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [len]
  | rem2 _ _ _ =>
    simp only [next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [len]
  | rem3 _ _ _ _ =>
    simp only [next, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [len]

end ByteCursor

/-! ## 4-way leaf-compressed radix trie for `Address` -/

/-- 4-way leaf-compressed radix trie keyed by `Address`.
`.branch` carries only the 4 child pointers (zero dead `Option α` payload on
internal nodes); `.here` handles the byte-aligned strict-prefix corner case
(never constructed for fixed-length 32-byte BLAKE3 addresses) while keeping
`AddrTrie.find?_insert` unconditional for arbitrary `Address` byte lengths. -/
inductive AddrTrie (α : Type) where
  | empty
  | leaf (cur : ByteCursor) (k : Address) (v : α)
  | branch (c0 c1 c2 c3 : AddrTrie α)
  | here (v : α) (next : AddrTrie α)
  deriving Repr, Inhabited

namespace AddrTrie

variable {α : Type}

/-- Build a branch with a single populated child `sub` at crumb `c`. -/
def mkSingle (c : Crumb) (sub : AddrTrie α) : AddrTrie α :=
  match c with
  | .c0 => .branch sub .empty .empty .empty
  | .c1 => .branch .empty sub .empty .empty
  | .c2 => .branch .empty .empty sub .empty
  | .c3 => .branch .empty .empty .empty sub

/-- Build a branch with two populated children at distinct crumbs `c₁` and `c₂`. -/
def mkPair (c₁ : Crumb) (t₁ : AddrTrie α) (c₂ : Crumb) (t₂ : AddrTrie α) : AddrTrie α :=
  let b0 := mkSingle c₁ t₁
  match b0 with
  | .branch x0 x1 x2 x3 =>
    match c₂ with
    | .c0 => .branch t₂ x1 x2 x3
    | .c1 => .branch x0 t₂ x2 x3
    | .c2 => .branch x0 x1 t₂ x3
    | .c3 => .branch x0 x1 x2 t₂
  | .empty => b0
  | .leaf _ _ _ => b0
  | .here _ _ => b0

/-- Select one of four trie children by a 2-bit radix digit (`0..3`). -/
@[inline] def pick4 (d : Nat) (c0 c1 c2 c3 : AddrTrie α) : AddrTrie α :=
  match d with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

/-- Cold 4-crumb byte step used only by the strict-prefix `.here` constructor
(unreachable for fixed-length 32-byte BLAKE3 addresses). -/
def stepByteCold (b : UInt8) (t : AddrTrie α) : AddrTrie α :=
  match t with
  | .branch c0 c1 c2 c3 =>
    match byteCrumbs4 b with
    | .mk cr0 cr1 cr2 cr3 =>
      let t1 := pick4 cr0 c0 c1 c2 c3
      match t1 with
      | .empty => .empty
      | .leaf _ _ _ => t1
      | .here _ _ => .empty
      | .branch d0 d1 d2 d3 =>
        let t2 := pick4 cr1 d0 d1 d2 d3
        match t2 with
        | .empty => .empty
        | .leaf _ _ _ => t2
        | .here _ _ => .empty
        | .branch e0 e1 e2 e3 =>
          let t3 := pick4 cr2 e0 e1 e2 e3
          match t3 with
          | .empty => .empty
          | .leaf _ _ _ => t3
          | .here _ _ => .empty
          | .branch f0 f1 f2 f3 =>
            pick4 cr3 f0 f1 f2 f3
  | .empty => .empty
  | .leaf _ _ _ => .empty
  | .here _ _ => .empty

/-- Unrolled 4-crumb-per-byte lookup of `k` along remaining bytes `bs`.
Zero `ByteCursor` allocations; structurally recursive on `bs`. -/
def findGo : List UInt8 → Address → AddrTrie α → Option α
  | bs, k, t =>
    match t with
    | .empty => none
    | .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
    | .here v next =>
      match bs with
      | [] => some v
      | b :: rest => findGo rest k (stepByteCold b next)
    | .branch c0 c1 c2 c3 =>
      match bs with
      | [] => none
      | b :: rest =>
        match byteCrumbs4 b with
        | .mk cr0 cr1 cr2 cr3 =>
          let t1 := pick4 cr0 c0 c1 c2 c3
          match t1 with
          | .empty => none
          | .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
          | .here _ _ => none
          | .branch d0 d1 d2 d3 =>
            let t2 := pick4 cr1 d0 d1 d2 d3
            match t2 with
            | .empty => none
            | .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
            | .here _ _ => none
            | .branch e0 e1 e2 e3 =>
              let t3 := pick4 cr2 e0 e1 e2 e3
              match t3 with
              | .empty => none
              | .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
              | .here _ _ => none
              | .branch f0 f1 f2 f3 =>
                findGo rest k (pick4 cr3 f0 f1 f2 f3)

/-- Lookup `k` in `t`. -/
@[inline] def find? (t : AddrTrie α) (k : Address) : Option α :=
  findGo k.hash.data.toList k t

/-- Split two distinct leaves along their remaining crumb cursors (structurally recursive
on remaining crumb budget `rem`, nested single-scrutinee `match`, zero closures). -/
def splitLeaf : Nat → ByteCursor → Address → α → ByteCursor → Address → α → AddrTrie α
  | 0, _, _, _, cur, k, v => .leaf cur k v
  | rem + 1, cur₀, k₀, v₀, cur, k, v =>
    match cur₀.next with
    | none =>
      match cur.next with
      | none => .leaf cur k v
      | some (c, cur') => .here v₀ (mkSingle c (.leaf cur' k v))
    | some (c₀, cur₀') =>
      match cur.next with
      | none => .here v (mkSingle c₀ (.leaf cur₀' k₀ v₀))
      | some (c, cur') =>
        if crumbEqFO c₀ c then
          mkSingle c (splitLeaf rem cur₀' k₀ v₀ cur' k v)
        else
          mkPair c₀ (.leaf cur₀' k₀ v₀) c (.leaf cur' k v)

/-- Update or insert entry at `k` using `f : Option α → α` in one pass. -/
def upsertGo (f : Option α → α) : ByteCursor → Address → AddrTrie α → AddrTrie α
  | cur, k, .empty => .leaf cur k (f none)
  | cur, k, .leaf cur₀ k₀ v₀ =>
    if addressEq k k₀ then .leaf cur k (f (some v₀))
    else splitLeaf (cur₀.len + 1) cur₀ k₀ v₀ cur k (f none)
  | cur, k, .here v next =>
    match cur.next with
    | none => .here (f (some v)) next
    | some _ => .here v (upsertGo f cur k next)
  | cur, k, .branch c0 c1 c2 c3 =>
    match cur.next with
    | none => .here (f none) (.branch c0 c1 c2 c3)
    | some (.c0, cur') => .branch (upsertGo f cur' k c0) c1 c2 c3
    | some (.c1, cur') => .branch c0 (upsertGo f cur' k c1) c2 c3
    | some (.c2, cur') => .branch c0 c1 (upsertGo f cur' k c2) c3
    | some (.c3, cur') => .branch c0 c1 c2 (upsertGo f cur' k c3)

/-- Update or insert `k` in `t`. -/
@[inline] def upsert (t : AddrTrie α) (k : Address) (f : Option α → α) : AddrTrie α :=
  upsertGo f (ByteCursor.ofAddress k) k t

/-- Insert `(k, v)` into `t`. -/
@[inline] def insert (t : AddrTrie α) (k : Address) (v : α) : AddrTrie α :=
  t.upsert k (fun _ => v)

end AddrTrie

/-! ## 4-way leaf-compressed radix trie for `Role` -/

/-- 4-way leaf-compressed radix trie keyed by `Role` (`0..107 < 256 = 4^4`). -/
inductive RoleTrie (α : Type) where
  | empty
  | leaf (remIdx : Nat) (r : Role) (v : α)
  | branch (c0 c1 c2 c3 : RoleTrie α)
  deriving Repr, Inhabited

namespace RoleTrie

variable {α : Type}

/-- Build a 4-way role branch with a single populated child `sub` at 2-bit digit `d`. -/
def mkSingle (d : Nat) (sub : RoleTrie α) : RoleTrie α :=
  match d with
  | 0 => .branch sub .empty .empty .empty
  | 1 => .branch .empty sub .empty .empty
  | 2 => .branch .empty .empty sub .empty
  | _ => .branch .empty .empty .empty sub

/-- Build a 4-way role branch with two populated children at distinct 2-bit digits `d₁`, `d₂`. -/
def mkPair (d₁ : Nat) (t₁ : RoleTrie α) (d₂ : Nat) (t₂ : RoleTrie α) : RoleTrie α :=
  let b0 := mkSingle d₁ t₁
  match b0 with
  | .branch x0 x1 x2 x3 =>
    match d₂ with
    | 0 => .branch t₂ x1 x2 x3
    | 1 => .branch x0 t₂ x2 x3
    | 2 => .branch x0 x1 t₂ x3
    | _ => .branch x0 x1 x2 t₂
  | .empty => b0
  | .leaf _ _ _ => b0

/-- Lookup `r` along shifted 2-bit radix digits `idx`. Structurally recursive on the trie. -/
def findGo : Nat → Role → RoleTrie α → Option α
  | _, _, .empty => none
  | _, r, .leaf _ r₀ v₀ => if roleEqFO r r₀ then some v₀ else none
  | idx, r, .branch c0 c1 c2 c3 =>
    let nextIdx := idx / 4
    match idx % 4 with
    | 0 => findGo nextIdx r c0
    | 1 => findGo nextIdx r c1
    | 2 => findGo nextIdx r c2
    | _ => findGo nextIdx r c3

/-- Lookup `r` in `t`. -/
@[inline] def find? (t : RoleTrie α) (r : Role) : Option α :=
  findGo r.toIdx r t

/-- Split two distinct role leaves along at most `rem` remaining 2-bit digits. -/
def splitLeaf : Nat → Nat → Role → α → Nat → Role → α → RoleTrie α
  | 0, _, _, _, idx, r, v => .leaf idx r v
  | rem + 1, idx₀, r₀, v₀, idx, r, v =>
    let d₀ := idx₀ % 4
    let d := idx % 4
    if Nat.beq d₀ d then
      mkSingle d (splitLeaf rem (idx₀ / 4) r₀ v₀ (idx / 4) r v)
    else
      mkPair d₀ (.leaf (idx₀ / 4) r₀ v₀) d (.leaf (idx / 4) r v)

/-- Update or insert `r` in one pass with remaining 2-bit digit budget `rem`. -/
def upsertGo (f : Option α → α) : Nat → Nat → Role → RoleTrie α → RoleTrie α
  | _, idx, r, .empty => .leaf idx r (f none)
  | rem, idx, r, .leaf idx₀ r₀ v₀ =>
    if roleEqFO r r₀ then .leaf idx r (f (some v₀))
    else splitLeaf rem idx₀ r₀ v₀ idx r (f none)
  | rem, idx, r, .branch c0 c1 c2 c3 =>
    let rem' := rem - 1
    let nextIdx := idx / 4
    match idx % 4 with
    | 0 => .branch (upsertGo f rem' nextIdx r c0) c1 c2 c3
    | 1 => .branch c0 (upsertGo f rem' nextIdx r c1) c2 c3
    | 2 => .branch c0 c1 (upsertGo f rem' nextIdx r c2) c3
    | _ => .branch c0 c1 c2 (upsertGo f rem' nextIdx r c3)

/-- Update or insert `r` in `t`. -/
@[inline] def upsert (t : RoleTrie α) (r : Role) (f : Option α → α) : RoleTrie α :=
  upsertGo f 4 r.toIdx r t

/-- Insert `(r, v)` into `t`. -/
@[inline] def insert (t : RoleTrie α) (r : Role) (v : α) : RoleTrie α :=
  t.upsert r (fun _ => v)

end RoleTrie

/-! ## `Derived`-indexed suffix nodes and `KeyTrie` -/

/-- Lookup a `Derived` suffix path in a flat association list. -/
def auxFind? {α : Type} (path : List Derived) : List (List Derived × α) → Option α
  | [] => none
  | (p, v) :: rest => if derivedListEqFO path p then some v else auxFind? path rest

/-- Insert or overwrite a `Derived` suffix path in a flat association list. -/
def auxInsert {α : Type} (path : List Derived) (v : α) :
    List (List Derived × α) → List (List Derived × α)
  | [] => [(path, v)]
  | (p, v₀) :: rest =>
    if derivedListEqFO path p then (p, v) :: rest
    else (p, v₀) :: auxInsert path v rest

/-- Node stored at a base key (`.role r` or `.id i`), carrying an optional value
for the base key itself and a flat association list for `.aux _ d` suffix paths.
Non-mutual so `IxCC` erasure compiles it with zero mutual recursors. -/
structure KeyNode (α : Type) where
  val : Option α
  aux : List (List Derived × α)
  deriving Repr

instance {α : Type} : Inhabited (KeyNode α) := ⟨.mk none []⟩

namespace KeyNode

variable {α : Type}

/-- Empty node with no value and no derived children. -/
@[inline] def empty : KeyNode α := .mk none []

/-- Lookup along a `Derived` suffix path. -/
def findPath : List Derived → KeyNode α → Option α
  | [], .mk val _ => val
  | d :: ds, .mk _ aux => auxFind? (d :: ds) aux

/-- Insert `v` at a `Derived` suffix path. -/
def insertPath : List Derived → α → KeyNode α → KeyNode α
  | [], v, .mk _ aux => .mk (some v) aux
  | d :: ds, v, .mk val aux => .mk val (auxInsert (d :: ds) v aux)

/-- Insert `v` at `ds` into an optional `KeyNode`. -/
@[inline] def insertPathOpt (ds : List Derived) (v : α) : Option (KeyNode α) → KeyNode α
  | some node => node.insertPath ds v
  | none => KeyNode.empty.insertPath ds v

end KeyNode

/-- First-order `KeyNode` insertion into `AddrTrie` along `ds` (zero `Option → _` closure). -/
def AddrTrie.insertKeyNodeGo {α : Type} (ds : List Derived) (v : α) :
    ByteCursor → Address → AddrTrie (KeyNode α) → AddrTrie (KeyNode α)
  | cur, k, .empty => .leaf cur k (KeyNode.empty.insertPath ds v)
  | cur, k, .leaf cur₀ k₀ v₀ =>
    if addressEq k k₀ then .leaf cur k (v₀.insertPath ds v)
    else splitLeaf (cur₀.len + 1) cur₀ k₀ v₀ cur k (KeyNode.empty.insertPath ds v)
  | cur, k, .here hv next =>
    match cur.next with
    | none => .here (hv.insertPath ds v) next
    | some _ => .here hv (insertKeyNodeGo ds v cur k next)
  | cur, k, .branch c0 c1 c2 c3 =>
    match cur.next with
    | none => .here (KeyNode.empty.insertPath ds v) (.branch c0 c1 c2 c3)
    | some p =>
      match p.1 with
      | .c0 => .branch (insertKeyNodeGo ds v p.2 k c0) c1 c2 c3
      | .c1 => .branch c0 (insertKeyNodeGo ds v p.2 k c1) c2 c3
      | .c2 => .branch c0 c1 (insertKeyNodeGo ds v p.2 k c2) c3
      | .c3 => .branch c0 c1 c2 (insertKeyNodeGo ds v p.2 k c3)

/-- First-order `KeyNode` insertion at address `k` (zero closure). -/
@[inline] def AddrTrie.insertKeyNode {α : Type} (t : AddrTrie (KeyNode α))
    (k : Address) (ds : List Derived) (v : α) : AddrTrie (KeyNode α) :=
  insertKeyNodeGo ds v (ByteCursor.ofAddress k) k t

/-- First-order `KeyNode` insertion into `RoleTrie` along `ds` (zero closure). -/
def RoleTrie.insertKeyNodeGo {α : Type} (ds : List Derived) (v : α) :
    Nat → Nat → Role → RoleTrie (KeyNode α) → RoleTrie (KeyNode α)
  | _, idx, r, .empty => .leaf idx r (KeyNode.empty.insertPath ds v)
  | rem, idx, r, .leaf idx₀ r₀ v₀ =>
    if roleEqFO r r₀ then .leaf idx r (v₀.insertPath ds v)
    else splitLeaf rem idx₀ r₀ v₀ idx r (KeyNode.empty.insertPath ds v)
  | rem, idx, r, .branch c0 c1 c2 c3 =>
    let rem' := rem - 1
    let nextIdx := idx / 4
    match idx % 4 with
    | 0 => .branch (insertKeyNodeGo ds v rem' nextIdx r c0) c1 c2 c3
    | 1 => .branch c0 (insertKeyNodeGo ds v rem' nextIdx r c1) c2 c3
    | 2 => .branch c0 c1 (insertKeyNodeGo ds v rem' nextIdx r c2) c3
    | _ => .branch c0 c1 c2 (insertKeyNodeGo ds v rem' nextIdx r c3)

/-- First-order `KeyNode` insertion at role `r` (zero closure). -/
@[inline] def RoleTrie.insertKeyNode {α : Type} (t : RoleTrie (KeyNode α))
    (r : Role) (ds : List Derived) (v : α) : RoleTrie (KeyNode α) :=
  insertKeyNodeGo ds v 4 r.toIdx r t

/-- Association list fallback for `.source` mode (`Name` ids); erased in `.anon`/`.meta`. -/
def nameAssocFind? {α : Type} (n : Name) : List (Name × α) → Option α
  | [] => none
  | (k, v) :: rest => if nameEqFO n k then some v else nameAssocFind? n rest

/-- Update or insert `n` in a `.source`-mode association list. -/
def nameAssocUpsert {α : Type} (n : Name) (f : Option α → α) :
    List (Name × α) → List (Name × α)
  | [] => [(n, f none)]
  | (k, v) :: rest =>
    if nameEqFO n k then (k, f (some v)) :: rest
    else (k, v) :: nameAssocUpsert n f rest

/-- First-order `KeyNode` insertion into a `.source`-mode association list (zero closure). -/
def nameAssocInsertKeyNode {α : Type} (n : Name) (ds : List Derived) (v : α) :
    List (Name × KeyNode α) → List (Name × KeyNode α)
  | [] => [(n, KeyNode.empty.insertPath ds v)]
  | (k, v₀) :: rest =>
    if nameEqFO n k then (k, v₀.insertPath ds v) :: rest
    else (k, v₀) :: nameAssocInsertKeyNode n ds v rest

/-- Mode-specialized trie for `.id` keys: `AddrTrie` in `.anon`/`.meta`, assoc list in `.source`. -/
abbrev IdTrie : Mode → Type → Type
  | .anon, α => AddrTrie α
  | .meta, α => AddrTrie α
  | .source, α => List (Name × α)

/-- Empty `IdTrie` for mode `md`. -/
def IdTrie.empty {α : Type} : (md : Mode) → IdTrie md α
  | .anon => AddrTrie.empty
  | .meta => AddrTrie.empty
  | .source => []

/-- Lookup in `IdTrie md α`. -/
def IdTrie.find? {α : Type} : {md : Mode} → IdTrie md α → md.Id → Option α
  | .anon, t, a => AddrTrie.find? t a
  | .meta, t, a => AddrTrie.find? t a
  | .source, t, n => nameAssocFind? n t

/-- Update or insert in `IdTrie md α`. -/
def IdTrie.upsert {α : Type} : {md : Mode} → IdTrie md α → md.Id → (Option α → α) → IdTrie md α
  | .anon, t, a, f => AddrTrie.upsert t a f
  | .meta, t, a, f => AddrTrie.upsert t a f
  | .source, t, n, f => nameAssocUpsert n f t

/-- First-order `KeyNode` insertion in `IdTrie md (KeyNode α)` (zero closure). -/
def IdTrie.insertKeyNode {α : Type} :
    {md : Mode} → IdTrie md (KeyNode α) → md.Id → List Derived → α → IdTrie md (KeyNode α)
  | .anon, t, a, ds, v => AddrTrie.insertKeyNode t a ds v
  | .meta, t, a, ds, v => AddrTrie.insertKeyNode t a ds v
  | .source, t, n, ds, v => nameAssocInsertKeyNode n ds v t

/-- Split a `Key` into its non-`.aux` base key and outermost-last `Derived` path. -/
def splitKeyAux : Key md → List Derived → Key md × List Derived
  | .id i, acc => (.id i, acc)
  | .role r, acc => (.role r, acc)
  | .aux b d, acc => splitKeyAux b (d :: acc)

/-- Pure persistent trie keyed by `Key md`. -/
structure KeyTrie (md : Mode) (α : Type) where
  roles : RoleTrie (KeyNode α)
  ids : IdTrie md (KeyNode α)

namespace KeyTrie

variable {md : Mode} {α : Type}

/-- The empty `KeyTrie`. -/
def empty : KeyTrie md α :=
  { roles := .empty, ids := IdTrie.empty md }

instance : Inhabited (KeyTrie md α) := ⟨empty⟩

/-- Lookup `k` in `t`. Fast-paths direct `.role` and `.id` keys without list allocation. -/
def find? (t : KeyTrie md α) : Key md → Option α
  | .role r =>
    match t.roles.find? r with
    | some (.mk val _) => val
    | none => none
  | .id i =>
    match IdTrie.find? t.ids i with
    | some (.mk val _) => val
    | none => none
  | .aux b d =>
    match splitKeyAux b [d] with
    | (.role r, ds) =>
      match t.roles.find? r with
      | some node => node.findPath ds
      | none => none
    | (.id i, ds) =>
      match IdTrie.find? t.ids i with
      | some node => node.findPath ds
      | none => none
    | (.aux _ _, _) => none

/-- Membership test on `KeyTrie`. -/
@[inline] def contains (t : KeyTrie md α) (k : Key md) : Bool :=
  (t.find? k).isSome

/-- Insert `(k, v)` into `t` (overwriting any prior value at `k`, preserving `.aux` siblings). -/
def insert (t : KeyTrie md α) (k : Key md) (v : α) : KeyTrie md α :=
  match k with
  | .role r =>
    { t with roles := RoleTrie.insertKeyNode t.roles r [] v }
  | .id i =>
    { t with ids := IdTrie.insertKeyNode t.ids i [] v }
  | .aux b d =>
    match splitKeyAux b [d] with
    | (.role r, ds) =>
      { t with roles := RoleTrie.insertKeyNode t.roles r ds v }
    | (.id i, ds) =>
      { t with ids := IdTrie.insertKeyNode t.ids i ds v }
    | (.aux _ _, _) => t

/-- Insert a list of pairs into `t` from left to right. -/
def insertList (t : KeyTrie md α) : List (Key md × α) → KeyTrie md α
  | [] => t
  | (k, v) :: rest => (t.insert k v).insertList rest

end KeyTrie

end Ix.Kernel
