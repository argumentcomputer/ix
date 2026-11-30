module

public import IxCK.Kernel.Key

@[expose] public section

/-!
# Pure persistent `KeyTrie`

A Mathlib-free, `Std`-free, `UInt64`-hash-free persistent map keyed by `Key md`:
* `.role r` keys live in a 7-bit leaf-compressed binary radix trie (`RoleTrie`,
  depth `≤ 7` for all 108 roles);
* `.id a` keys in `.anon`/`.meta` mode (`Address`) live in a 4-way leaf-compressed
  radix trie (`AddrTrie`) streaming 2-bit crumbs directly from `a.hash.data.toList`
  (zero random-access indexing, zero `USize`, zero `UInt64` hashing, expected depth
  `~6` on 5,000 BLAKE3 addresses);
* `.aux base d` keys branch off their base key's `KeyNode` via a flat
  `List (List Derived × α)` association list (non-mutual so `IxCC` erasure
  compiles with zero mutual recursors).

Every operation is pure, total, and structurally or measure-terminating; lawfulness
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

/-- Byte-first structural equality on `Address` (`addressEq_eq` proves it equals `BEq.beq`). -/
@[inline] def addressEq (a b : Address) : Bool :=
  uint8ListEq a.hash.data.toList b.hash.data.toList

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
@[inline] def stringEqFO (a b : String) : Bool :=
  uint8ListEq a.toByteArray.data.toList b.toByteArray.data.toList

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

/-- 4-way leaf-compressed radix trie keyed by `Address`. -/
inductive AddrTrie (α : Type) where
  | empty
  | leaf (cur : ByteCursor) (k : Address) (v : α)
  | branch (here : Option α) (c0 c1 c2 c3 : AddrTrie α)
  deriving Repr, Inhabited

namespace AddrTrie

variable {α : Type}

/-- Build a branch with a single populated child `sub` at crumb `c`. -/
def mkSingle (here : Option α) (c : Crumb) (sub : AddrTrie α) : AddrTrie α :=
  match c with
  | .c0 => .branch here sub .empty .empty .empty
  | .c1 => .branch here .empty sub .empty .empty
  | .c2 => .branch here .empty .empty sub .empty
  | .c3 => .branch here .empty .empty .empty sub

/-- Build a branch with two populated children at distinct crumbs `c₁` and `c₂`. -/
def mkPair (c₁ : Crumb) (t₁ : AddrTrie α) (c₂ : Crumb) (t₂ : AddrTrie α) : AddrTrie α :=
  let b0 := mkSingle none c₁ t₁
  match b0 with
  | .branch h x0 x1 x2 x3 =>
    match c₂ with
    | .c0 => .branch h t₂ x1 x2 x3
    | .c1 => .branch h x0 t₂ x2 x3
    | .c2 => .branch h x0 x1 t₂ x3
    | .c3 => .branch h x0 x1 x2 t₂
  | _ => b0

/-- Lookup `k` starting from cursor `cur`. Structurally recursive on the trie. -/
def findGo : ByteCursor → Address → AddrTrie α → Option α
  | _, _, .empty => none
  | _, k, .leaf _ k₀ v₀ => if addressEq k k₀ then some v₀ else none
  | cur, k, .branch here c0 c1 c2 c3 =>
    match cur.next with
    | none => here
    | some (.c0, cur') => findGo cur' k c0
    | some (.c1, cur') => findGo cur' k c1
    | some (.c2, cur') => findGo cur' k c2
    | some (.c3, cur') => findGo cur' k c3

/-- Lookup `k` in `t`. -/
@[inline] def find? (t : AddrTrie α) (k : Address) : Option α :=
  findGo (ByteCursor.ofAddress k) k t

/-- Split two distinct leaves along their remaining crumb cursors (structurally recursive
on remaining crumb budget `rem`, nested single-scrutinee `match`, zero closures). -/
def splitLeaf : Nat → ByteCursor → Address → α → ByteCursor → Address → α → AddrTrie α
  | 0, _, _, _, cur, k, v => .leaf cur k v
  | rem + 1, cur₀, k₀, v₀, cur, k, v =>
    match cur₀.next with
    | none =>
      match cur.next with
      | none => .branch (some v) .empty .empty .empty .empty
      | some (c, cur') => mkSingle (some v₀) c (.leaf cur' k v)
    | some (c₀, cur₀') =>
      match cur.next with
      | none => mkSingle (some v) c₀ (.leaf cur₀' k₀ v₀)
      | some (c, cur') =>
        if crumbEqFO c₀ c then
          mkSingle none c (splitLeaf rem cur₀' k₀ v₀ cur' k v)
        else
          mkPair c₀ (.leaf cur₀' k₀ v₀) c (.leaf cur' k v)

/-- Update or insert entry at `k` using `f : Option α → α` in one pass. -/
def upsertGo (f : Option α → α) : ByteCursor → Address → AddrTrie α → AddrTrie α
  | cur, k, .empty => .leaf cur k (f none)
  | cur, k, .leaf cur₀ k₀ v₀ =>
    if addressEq k k₀ then .leaf cur k (f (some v₀))
    else splitLeaf (cur₀.len + 1) cur₀ k₀ v₀ cur k (f none)
  | cur, k, .branch here c0 c1 c2 c3 =>
    match cur.next with
    | none => .branch (some (f here)) c0 c1 c2 c3
    | some (.c0, cur') => .branch here (upsertGo f cur' k c0) c1 c2 c3
    | some (.c1, cur') => .branch here c0 (upsertGo f cur' k c1) c2 c3
    | some (.c2, cur') => .branch here c0 c1 (upsertGo f cur' k c2) c3
    | some (.c3, cur') => .branch here c0 c1 c2 (upsertGo f cur' k c3)

/-- Update or insert `k` in `t`. -/
@[inline] def upsert (t : AddrTrie α) (k : Address) (f : Option α → α) : AddrTrie α :=
  upsertGo f (ByteCursor.ofAddress k) k t

/-- Insert `(k, v)` into `t`. -/
@[inline] def insert (t : AddrTrie α) (k : Address) (v : α) : AddrTrie α :=
  t.upsert k (fun _ => v)

end AddrTrie

/-! ## 7-bit leaf-compressed binary radix trie for `Role` -/

/-- 7-bit leaf-compressed binary radix trie keyed by `Role` (`0..107 < 128`). -/
inductive RoleTrie (α : Type) where
  | empty
  | leaf (remIdx : Nat) (r : Role) (v : α)
  | branch (l r : RoleTrie α)
  deriving Repr, Inhabited

namespace RoleTrie

variable {α : Type}

/-- Lookup `r` along shifted bits `idx`. Structurally recursive on the trie. -/
def findGo : Nat → Role → RoleTrie α → Option α
  | _, _, .empty => none
  | _, r, .leaf _ r₀ v₀ => if roleEqFO r r₀ then some v₀ else none
  | idx, r, .branch tl tr =>
    if idx % 2 == 0 then findGo (idx / 2) r tl else findGo (idx / 2) r tr

/-- Lookup `r` in `t`. -/
@[inline] def find? (t : RoleTrie α) (r : Role) : Option α :=
  findGo r.toIdx r t

/-- Split two distinct role leaves along at most `rem` remaining bits. -/
def splitLeaf : Nat → Nat → Role → α → Nat → Role → α → RoleTrie α
  | 0, _, _, _, idx, r, v => .leaf idx r v
  | rem + 1, idx₀, r₀, v₀, idx, r, v =>
    let b₀ := idx₀ % 2 == 0
    let b := idx % 2 == 0
    if b₀ == b then
      let sub := splitLeaf rem (idx₀ / 2) r₀ v₀ (idx / 2) r v
      if b then .branch sub .empty else .branch .empty sub
    else
      if b then .branch (.leaf (idx / 2) r v) (.leaf (idx₀ / 2) r₀ v₀)
      else .branch (.leaf (idx₀ / 2) r₀ v₀) (.leaf (idx / 2) r v)

/-- Update or insert `r` in one pass with remaining bit budget `rem`. -/
def upsertGo (f : Option α → α) : Nat → Nat → Role → RoleTrie α → RoleTrie α
  | _, idx, r, .empty => .leaf idx r (f none)
  | rem, idx, r, .leaf idx₀ r₀ v₀ =>
    if roleEqFO r r₀ then .leaf idx r (f (some v₀))
    else splitLeaf rem idx₀ r₀ v₀ idx r (f none)
  | rem, idx, r, .branch tl tr =>
    if idx % 2 == 0 then .branch (upsertGo f (rem - 1) (idx / 2) r tl) tr
    else .branch tl (upsertGo f (rem - 1) (idx / 2) r tr)

/-- Update or insert `r` in `t`. -/
@[inline] def upsert (t : RoleTrie α) (r : Role) (f : Option α → α) : RoleTrie α :=
  upsertGo f 7 r.toIdx r t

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
  | cur, k, .branch here c0 c1 c2 c3 =>
    match cur.next with
    | none => .branch (some (KeyNode.insertPathOpt ds v here)) c0 c1 c2 c3
    | some p =>
      match p.1 with
      | .c0 => .branch here (insertKeyNodeGo ds v p.2 k c0) c1 c2 c3
      | .c1 => .branch here c0 (insertKeyNodeGo ds v p.2 k c1) c2 c3
      | .c2 => .branch here c0 c1 (insertKeyNodeGo ds v p.2 k c2) c3
      | .c3 => .branch here c0 c1 c2 (insertKeyNodeGo ds v p.2 k c3)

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
  | rem, idx, r, .branch tl tr =>
    if idx % 2 == 0 then .branch (insertKeyNodeGo ds v (rem - 1) (idx / 2) r tl) tr
    else .branch tl (insertKeyNodeGo ds v (rem - 1) (idx / 2) r tr)

/-- First-order `KeyNode` insertion at role `r` (zero closure). -/
@[inline] def RoleTrie.insertKeyNode {α : Type} (t : RoleTrie (KeyNode α))
    (r : Role) (ds : List Derived) (v : α) : RoleTrie (KeyNode α) :=
  insertKeyNodeGo ds v 7 r.toIdx r t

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
