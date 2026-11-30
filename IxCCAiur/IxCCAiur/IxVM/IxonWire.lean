import IxCCAiur.IxVM.Wire
import IxCK.Kernel.Checker
import IxCK.Kernel.Checker.EqFast

/-! # Pure First-Order Ixon v5 Codec, RoleTable & AssumptionTree (`IxCCAiur.IxVM.IxonWire`)

Pure, total, Mathlib-free, first-order Ixon v5 constant decoder/serializer,
pure list-based `RoleTable` decoder & well-formedness validator, pure
`AssumptionTree` Merkle verifier, and direct `WConstant → Ix.Kernel` lowering.

## Design
* **Zero `EStateM` / `GetM` / `StateM` closures**: every parser returns a
  monomorphic parse-result structure over `Wire.ByteList`, avoiding the ANF
  defunctionalization blowup of monadic `Ixon.deConstant`.
* **Zero `Std.HashMap` / `Std.HashSet` / `USize` / `Array`**: all lookup tables
  (`sharing`, `refs`, `univs`, `RoleTable` bindings, assumption-tree leaves) use
  pure lists and structural recursion with explicit byte/step fuel.
* **Zero `Nat` literals `≥ 2^56`**: 64-bit TagN payloads use split `(lo32, hi32)`
  32-bit words via `Wire.parseTagN{0,2,4}`.
* **Exact wire fidelity**: matches `IxCK/Ixon/Codec.lean`,
  `IxCK/Kernel/Ixon/RoleTable.lean`, `IxVM/IxVM/Source/KernelRoleSpec.lean`,
  `IxVM/IxVM/Source/KernelRoles.lean`, and `IxVM/IxVM/Source/KernelClaim.lean`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.IxonWire

open Ix.Kernel
open IxCCAiur.IxVM.Wire

/-! ## Section 1: Monomorphic Ixon v5 Wire AST -/

/-- Monomorphic list of `ByteList`s (32-byte addresses, leaves, etc.). -/
inductive ByteListList where
  | nil
  | cons (head : ByteList) (tail : ByteListList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 universe term. -/
inductive WUniv where
  | zero
  | succ (u : WUniv)
  | max (a b : WUniv)
  | imax (a b : WUniv)
  | var (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 expression term. -/
inductive WExpr where
  | sort (uIdx : Nat)
  | var (bvar : Nat)
  | ref (refIdx : Nat) (univIdxs : NatList)
  | recur (recIdx : Nat) (univIdxs : NatList)
  | prj (typeRefIdx : Nat) (fieldIdx : Nat) (val : WExpr)
  | str (blobRefIdx : Nat)
  | nat (blobRefIdx : Nat)
  | app (fn arg : WExpr)
  | lam (ty body : WExpr)
  | all (ty body : WExpr)
  | letE (nonDep : Bool) (modeCode : Nat) (ty val body : WExpr)
  | share (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order definition kind (`0 = defn`, `1 = opaq`, `2 = thm`). -/
inductive WDefKind where
  | defn | opaq | thm
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order definition safety (`0 = unsaf`, `1 = safe`, `2 = part`). -/
inductive WDefSafety where
  | unsaf | safe | part
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 definition record. -/
structure WDef where
  kind : WDefKind
  safety : WDefSafety
  assertsCode : Nat
  lvls : Nat
  typ : WExpr
  value : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 recursor rule. -/
structure WRecRule where
  fields : Nat
  rhs : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 recursor record. -/
structure WRec where
  k : Bool
  isUnsafe : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  typ : WExpr
  rules : List WRecRule
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 axiom record. -/
structure WAxiom where
  isUnsafe : Bool
  lvls : Nat
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 quotient record. -/
structure WQuot where
  kind : Ix.Kernel.QuotKind
  lvls : Nat
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 constructor record. -/
structure WCtor where
  isUnsafe : Bool
  lvls : Nat
  cidx : Nat
  params : Nat
  fields : Nat
  listedModes : Bool
  fieldModes : NatList
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 inductive record. -/
structure WInd where
  isUnsafe : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  typ : WExpr
  ctors : List WCtor
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 mutual-block member. -/
inductive WMutConst where
  | defn (d : WDef)
  | indc (i : WInd)
  | recr (r : WRec)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 constant-info payload (flat 8-word `DigestWords` projection owners). -/
inductive WConstInfo where
  | defn (d : WDef)
  | recr (r : WRec)
  | axio (a : WAxiom)
  | quot (q : WQuot)
  | cPrj (idx cidx : Nat) (block : DigestWords)
  | rPrj (idx : Nat) (block : DigestWords)
  | iPrj (idx : Nat) (block : DigestWords)
  | dPrj (idx : Nat) (block : DigestWords)
  | muts (members : List WMutConst)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 binder-data node. -/
inductive WBinderNode where
  | never (modeCode : Nat)
  | zero (modeCode : Nat)
  | ifAllZero (params : NatList) (modeCode : Nat)
  | share (variant : Nat)
  | undecided (modeCode : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 binder-data block. -/
structure WBinderBlock where
  shared : Bool
  index : Nat
  variant : Nat
  nodes : List WBinderNode
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 top-level constant record (flat 8-word `DigestWords` refs). -/
structure WConstant where
  info : WConstInfo
  sharing : List WExpr
  refs : List DigestWords
  univs : List WUniv
  binders : List WBinderBlock
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Section 1b: Pure First-Order Radix Tries (`AddrNatTrie`, `BlobTrie`, `Idx*Tree`) -/

/-- Select the `depth`-th base-4 digit (`0..5`) from a `SplitRadix6`. -/
def quadAt (r : SplitRadix6) : Nat → Quad
  | 0 => r.d0
  | 1 => r.d1
  | 2 => r.d2
  | 3 => r.d3
  | 4 => r.d4
  | _ => r.d5

/-- Collision bucket for `AddrNatTrie` (rare 12-bit `w0` collisions, verified via `digestWordsEq`). -/
inductive AddrNatBucket where
  | nil
  | cons (key : DigestWords) (val : Nat) (rest : AddrNatBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping `DigestWords → Nat` (`0` = absent, `v > 0` = present;
4,096 buckets on `w0` low 12 bits + exact collision bucket). Serves as both `AddrSet` (`v = 1`)
and `RoleTable` reverse map (`v = roleIdx + 1`) with zero `Option` allocations. -/
inductive AddrNatTrie where
  | empty
  | leaf (key : DigestWords) (val : Nat)
  | branch (c0 c1 c2 c3 : AddrNatTrie)
  | bucket (entries : AddrNatBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def addrNatBucketLookup (k : DigestWords) : AddrNatBucket → Nat
  | .nil => 0
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => ev
    | false => addrNatBucketLookup k rest

def addrNatBucketInsert (k : DigestWords) (v : Nat) : AddrNatBucket → AddrNatBucket
  | .nil => .cons k v .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek v rest
    | false => .cons ek ev (addrNatBucketInsert k v rest)

def addrNatLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) : AddrNatTrie → Nat
  | .empty => 0
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => ev
    | false => 0
  | .bucket es => addrNatBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => addrNatLookupAux k r nd c0
    | .q1 => addrNatLookupAux k r nd c1
    | .q2 => addrNatLookupAux k r nd c2
    | .q3 => addrNatLookupAux k r nd c3

def addrNatLookup (t : AddrNatTrie) (k : DigestWords) : Nat :=
  match t with
  | .empty => 0
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => ev
    | false => 0
  | .branch .. => addrNatLookupAux k (splitRadix6 k.w0) 0 t
  | .bucket es => addrNatBucketLookup k es

def addrNatInsertAux (k : DigestWords) (v : Nat) (r : SplitRadix6) :
    Nat → Nat → AddrNatTrie → AddrNatTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false => .bucket (.cons k v (.cons ek ev .nil))
    | .bucket es => .bucket (addrNatBucketInsert k v es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false =>
        let eq := quadAt (splitRadix6 ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (addrNatInsertAux k v r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (addrNatInsertAux k v r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (addrNatInsertAux k v r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (addrNatInsertAux k v r rem nd c3)
    | .bucket es => .bucket (addrNatBucketInsert k v es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (addrNatInsertAux k v r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (addrNatInsertAux k v r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (addrNatInsertAux k v r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (addrNatInsertAux k v r rem nd c3)

def addrNatInsert (t : AddrNatTrie) (k : DigestWords) (v : Nat) : AddrNatTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => addrNatInsertAux k v (splitRadix6 k.w0) 6 0 t

/-- Membership check using `AddrNatTrie` as an address set (`0` = absent, `> 0` = present). -/
def addrSetContains (t : AddrNatTrie) (k : DigestWords) : Bool :=
  !Nat.beq (addrNatLookup t k) 0

/-- Insert `k` into an `AddrNatTrie`-backed address set. -/
def addrSetInsert (t : AddrNatTrie) (k : DigestWords) : AddrNatTrie :=
  addrNatInsert t k 1

/-- Build an `AddrNatTrie` address set from a `DigestWordsList`. -/
def addrSetOfDigestWordsList (acc : AddrNatTrie) : DigestWordsList → AddrNatTrie
  | .nil => acc
  | .cons h t => addrSetOfDigestWordsList (addrSetInsert acc h) t

/-- Collision bucket for `BlobTrie` (`DigestWords → ByteList`). -/
inductive BlobBucket where
  | nil
  | cons (key : DigestWords) (val : ByteList) (rest : BlobBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping literal blob `DigestWords → ByteList`. -/
inductive BlobTrie where
  | empty
  | leaf (key : DigestWords) (val : ByteList)
  | branch (c0 c1 c2 c3 : BlobTrie)
  | bucket (entries : BlobBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def blobBucketLookup (k : DigestWords) : BlobBucket → Option ByteList
  | .nil => none
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => some ev
    | false => blobBucketLookup k rest

def blobBucketInsert (k : DigestWords) (v : ByteList) : BlobBucket → BlobBucket
  | .nil => .cons k v .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek v rest
    | false => .cons ek ev (blobBucketInsert k v rest)

def blobTrieLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) : BlobTrie → Option ByteList
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => blobBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => blobTrieLookupAux k r nd c0
    | .q1 => blobTrieLookupAux k r nd c1
    | .q2 => blobTrieLookupAux k r nd c2
    | .q3 => blobTrieLookupAux k r nd c3

def blobTrieLookup (t : BlobTrie) (k : DigestWords) : Option ByteList :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .branch .. => blobTrieLookupAux k (splitRadix6 k.w0) 0 t
  | .bucket es => blobBucketLookup k es

def blobTrieInsertAux (k : DigestWords) (v : ByteList) (r : SplitRadix6) :
    Nat → Nat → BlobTrie → BlobTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false => .bucket (.cons k v (.cons ek ev .nil))
    | .bucket es => .bucket (blobBucketInsert k v es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false =>
        let eq := quadAt (splitRadix6 ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (blobTrieInsertAux k v r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (blobTrieInsertAux k v r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (blobTrieInsertAux k v r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (blobTrieInsertAux k v r rem nd c3)
    | .bucket es => .bucket (blobBucketInsert k v es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (blobTrieInsertAux k v r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (blobTrieInsertAux k v r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (blobTrieInsertAux k v r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (blobTrieInsertAux k v r rem nd c3)

def blobTrieInsert (t : BlobTrie) (k : DigestWords) (v : ByteList) : BlobTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => blobTrieInsertAux k v (splitRadix6 k.w0) 6 0 t

/-- Model-advice key override entry: maps a channel-2 model record address to its
`IxCK` `auxKey ... .model` / `auxKey (auxKey ... .model) (.iota j)` key, plus
optional `largeIndLvls?` when the model record belongs to a large-eliminator recursor
(`recLevelParams indLvls d.lvls = indLvls :: [0..indLvls-1]`). -/
structure ModelKeyEntry where
  key : Key .anon
  remapLarge : Bool
  indLvls : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Bucket list for 6-level radix `DigestWords → ModelKeyEntry` trie. -/
inductive AddrModelBucket where
  | nil
  | cons (k : DigestWords) (v : ModelKeyEntry) (rest : AddrModelBucket)
  deriving BEq, DecidableEq, Inhabited

/-- 4-way radix trie mapping `DigestWords → ModelKeyEntry` (`O(1)` `.empty` fast-path). -/
inductive AddrModelTrie where
  | empty
  | leaf (k : DigestWords) (v : ModelKeyEntry)
  | branch (c0 c1 c2 c3 : AddrModelTrie)
  | bucket (es : AddrModelBucket)
  deriving BEq, DecidableEq, Inhabited

def addrModelBucketLookup (k : DigestWords) : AddrModelBucket → Option ModelKeyEntry
  | .nil => none
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => some ev
    | false => addrModelBucketLookup k rest

def addrModelBucketInsert (k : DigestWords) (v : ModelKeyEntry) : AddrModelBucket → AddrModelBucket
  | .nil => .cons k v .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek v rest
    | false => .cons ek ev (addrModelBucketInsert k v rest)

def addrModelLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) :
    AddrModelTrie → Option ModelKeyEntry
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => addrModelBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => addrModelLookupAux k r nd c0
    | .q1 => addrModelLookupAux k r nd c1
    | .q2 => addrModelLookupAux k r nd c2
    | .q3 => addrModelLookupAux k r nd c3

def addrModelLookup (t : AddrModelTrie) (k : DigestWords) : Option ModelKeyEntry :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .branch .. => addrModelLookupAux k (splitRadix6 k.w0) 0 t
  | .bucket es => addrModelBucketLookup k es

def addrModelInsertAux (k : DigestWords) (v : ModelKeyEntry) (r : SplitRadix6) :
    Nat → Nat → AddrModelTrie → AddrModelTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false => .bucket (.cons k v (.cons ek ev .nil))
    | .bucket es => .bucket (addrModelBucketInsert k v es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false =>
        let eq := quadAt (splitRadix6 ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (addrModelInsertAux k v r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (addrModelInsertAux k v r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (addrModelInsertAux k v r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (addrModelInsertAux k v r rem nd c3)
    | .bucket es => .bucket (addrModelBucketInsert k v es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (addrModelInsertAux k v r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (addrModelInsertAux k v r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (addrModelInsertAux k v r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (addrModelInsertAux k v r rem nd c3)

def addrModelInsert (t : AddrModelTrie) (k : DigestWords) (v : ModelKeyEntry) : AddrModelTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => addrModelInsertAux k v (splitRadix6 k.w0) 6 0 t

/-- Bucket list for 6-level radix `DigestWords → DigestWords` trie (`blockAddr → recBlock`). -/
inductive AddrDigestBucket where
  | nil
  | cons (k : DigestWords) (v : DigestWords) (rest : AddrDigestBucket)
  deriving BEq, DecidableEq, Inhabited

/-- 4-way radix trie mapping `DigestWords → DigestWords` (`O(1)` `.empty` fast-path). -/
inductive AddrDigestTrie where
  | empty
  | leaf (k : DigestWords) (v : DigestWords)
  | branch (c0 c1 c2 c3 : AddrDigestTrie)
  | bucket (es : AddrDigestBucket)
  deriving BEq, DecidableEq, Inhabited

def addrDigestBucketLookup (k : DigestWords) : AddrDigestBucket → Option DigestWords
  | .nil => none
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => some ev
    | false => addrDigestBucketLookup k rest

def addrDigestBucketInsert (k : DigestWords) (v : DigestWords) : AddrDigestBucket → AddrDigestBucket
  | .nil => .cons k v .nil
  | .cons ek ev rest =>
    match digestWordsEq ek k with
    | true => .cons ek v rest
    | false => .cons ek ev (addrDigestBucketInsert k v rest)

def addrDigestLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) :
    AddrDigestTrie → Option DigestWords
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => addrDigestBucketLookup k es
  | .branch c0 c1 c2 c3 =>
    let nd := Nat.succ depth
    match quadAt r depth with
    | .q0 => addrDigestLookupAux k r nd c0
    | .q1 => addrDigestLookupAux k r nd c1
    | .q2 => addrDigestLookupAux k r nd c2
    | .q3 => addrDigestLookupAux k r nd c3

def addrDigestLookup (t : AddrDigestTrie) (k : DigestWords) : Option DigestWords :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .branch .. => addrDigestLookupAux k (splitRadix6 k.w0) 0 t
  | .bucket es => addrDigestBucketLookup k es

def addrDigestInsertAux (k : DigestWords) (v : DigestWords) (r : SplitRadix6) :
    Nat → Nat → AddrDigestTrie → AddrDigestTrie
  | 0, _, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false => .bucket (.cons k v (.cons ek ev .nil))
    | .bucket es => .bucket (addrDigestBucketInsert k v es)
    | .branch .. => t
  | rem + 1, depth, t =>
    match t with
    | .empty => .leaf k v
    | .leaf ek ev =>
      match digestWordsEq ek k with
      | true => .leaf ek v
      | false =>
        let eq := quadAt (splitRadix6 ek.w0) depth
        let c0 := match eq with | .q0 => .leaf ek ev | .q1 | .q2 | .q3 => .empty
        let c1 := match eq with | .q1 => .leaf ek ev | .q0 | .q2 | .q3 => .empty
        let c2 := match eq with | .q2 => .leaf ek ev | .q0 | .q1 | .q3 => .empty
        let c3 := match eq with | .q3 => .leaf ek ev | .q0 | .q1 | .q2 => .empty
        let nd := Nat.succ depth
        match quadAt r depth with
        | .q0 => .branch (addrDigestInsertAux k v r rem nd c0) c1 c2 c3
        | .q1 => .branch c0 (addrDigestInsertAux k v r rem nd c1) c2 c3
        | .q2 => .branch c0 c1 (addrDigestInsertAux k v r rem nd c2) c3
        | .q3 => .branch c0 c1 c2 (addrDigestInsertAux k v r rem nd c3)
    | .bucket es => .bucket (addrDigestBucketInsert k v es)
    | .branch c0 c1 c2 c3 =>
      let nd := Nat.succ depth
      match quadAt r depth with
      | .q0 => .branch (addrDigestInsertAux k v r rem nd c0) c1 c2 c3
      | .q1 => .branch c0 (addrDigestInsertAux k v r rem nd c1) c2 c3
      | .q2 => .branch c0 c1 (addrDigestInsertAux k v r rem nd c2) c3
      | .q3 => .branch c0 c1 c2 (addrDigestInsertAux k v r rem nd c3)

def addrDigestInsert (t : AddrDigestTrie) (k : DigestWords) (v : DigestWords) : AddrDigestTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => addrDigestInsertAux k v (splitRadix6 k.w0) 6 0 t

/-- 4-way radix index set `Nat → Bool` (`O(log_4 N)` via Tier-2 `splitQuad`). -/
inductive IdxBoolTree where
  | empty
  | node (present : Bool) (c0 c1 c2 c3 : IdxBoolTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxBoolLookup : IdxBoolTree → Nat → Bool
  | .empty, _ => false
  | .node p c0 c1 c2 c3, idx =>
    match idx with
    | 0 => p
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxBoolLookup c0 sp.q
      | .q1 => idxBoolLookup c1 sp.q
      | .q2 => idxBoolLookup c2 sp.q
      | .q3 => idxBoolLookup c3 sp.q

def idxBoolInsertFuel : Nat → IdxBoolTree → Nat → IdxBoolTree
  | 0, t, _ => t
  | fuel + 1, t, idx =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node true .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node false (idxBoolInsertFuel fuel .empty sp.q) .empty .empty .empty
        | .q1 => .node false .empty (idxBoolInsertFuel fuel .empty sp.q) .empty .empty
        | .q2 => .node false .empty .empty (idxBoolInsertFuel fuel .empty sp.q) .empty
        | .q3 => .node false .empty .empty .empty (idxBoolInsertFuel fuel .empty sp.q)
    | .node p c0 c1 c2 c3 =>
      match idx with
      | 0 => .node true c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node p (idxBoolInsertFuel fuel c0 sp.q) c1 c2 c3
        | .q1 => .node p c0 (idxBoolInsertFuel fuel c1 sp.q) c2 c3
        | .q2 => .node p c0 c1 (idxBoolInsertFuel fuel c2 sp.q) c3
        | .q3 => .node p c0 c1 c2 (idxBoolInsertFuel fuel c3 sp.q)

def idxBoolInsert (t : IdxBoolTree) (idx : Nat) : IdxBoolTree :=
  idxBoolInsertFuel 17 t idx

/-- 4-way radix index map `Nat → DigestWords` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxDigestTree where
  | empty
  | node (hasVal : Bool) (val : DigestWords) (c0 c1 c2 c3 : IdxDigestTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxDigestLookup : IdxDigestTree → Nat → Option DigestWords
  | .empty, _ => none
  | .node hv v c0 c1 c2 c3, idx =>
    match idx with
    | 0 => match hv with | true => some v | false => none
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxDigestLookup c0 sp.q
      | .q1 => idxDigestLookup c1 sp.q
      | .q2 => idxDigestLookup c2 sp.q
      | .q3 => idxDigestLookup c3 sp.q

def idxDigestInsertFuel : Nat → IdxDigestTree → Nat → DigestWords → IdxDigestTree
  | 0, t, _, _ => t
  | fuel + 1, t, idx, v =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node true v .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node false zeroDigestWords (idxDigestInsertFuel fuel .empty sp.q v) .empty .empty .empty
        | .q1 => .node false zeroDigestWords .empty (idxDigestInsertFuel fuel .empty sp.q v) .empty .empty
        | .q2 => .node false zeroDigestWords .empty .empty (idxDigestInsertFuel fuel .empty sp.q v) .empty
        | .q3 => .node false zeroDigestWords .empty .empty .empty (idxDigestInsertFuel fuel .empty sp.q v)
    | .node hv ev c0 c1 c2 c3 =>
      match idx with
      | 0 => .node true v c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node hv ev (idxDigestInsertFuel fuel c0 sp.q v) c1 c2 c3
        | .q1 => .node hv ev c0 (idxDigestInsertFuel fuel c1 sp.q v) c2 c3
        | .q2 => .node hv ev c0 c1 (idxDigestInsertFuel fuel c2 sp.q v) c3
        | .q3 => .node hv ev c0 c1 c2 (idxDigestInsertFuel fuel c3 sp.q v)

def idxDigestInsert (t : IdxDigestTree) (idx : Nat) (v : DigestWords) : IdxDigestTree :=
  idxDigestInsertFuel 17 t idx v

def buildIdxDigestTreeAux (idx : Nat) (acc : IdxDigestTree) : List DigestWords → IdxDigestTree
  | [] => acc
  | d :: rest => buildIdxDigestTreeAux (Nat.succ idx) (idxDigestInsert acc idx d) rest

def buildIdxDigestTree (ds : List DigestWords) : IdxDigestTree :=
  buildIdxDigestTreeAux 0 .empty ds

/-- 4-way radix index map `Nat → Key .anon` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxKeyTree where
  | empty
  | node (val : Option (Key .anon)) (c0 c1 c2 c3 : IdxKeyTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxKeyLookup : IdxKeyTree → Nat → Option (Key .anon)
  | .empty, _ => none
  | .node v c0 c1 c2 c3, idx =>
    match idx with
    | 0 => v
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxKeyLookup c0 sp.q
      | .q1 => idxKeyLookup c1 sp.q
      | .q2 => idxKeyLookup c2 sp.q
      | .q3 => idxKeyLookup c3 sp.q

def idxKeyInsertFuel : Nat → IdxKeyTree → Nat → Key .anon → IdxKeyTree
  | 0, t, _, _ => t
  | fuel + 1, t, idx, v =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node (some v) .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node none (idxKeyInsertFuel fuel .empty sp.q v) .empty .empty .empty
        | .q1 => .node none .empty (idxKeyInsertFuel fuel .empty sp.q v) .empty .empty
        | .q2 => .node none .empty .empty (idxKeyInsertFuel fuel .empty sp.q v) .empty
        | .q3 => .node none .empty .empty .empty (idxKeyInsertFuel fuel .empty sp.q v)
    | .node ev c0 c1 c2 c3 =>
      match idx with
      | 0 => .node (some v) c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node ev (idxKeyInsertFuel fuel c0 sp.q v) c1 c2 c3
        | .q1 => .node ev c0 (idxKeyInsertFuel fuel c1 sp.q v) c2 c3
        | .q2 => .node ev c0 c1 (idxKeyInsertFuel fuel c2 sp.q v) c3
        | .q3 => .node ev c0 c1 c2 (idxKeyInsertFuel fuel c3 sp.q v)

def idxKeyInsert (t : IdxKeyTree) (idx : Nat) (v : Key .anon) : IdxKeyTree :=
  idxKeyInsertFuel 17 t idx v

def buildIdxKeyTreeAux (idx : Nat) (acc : IdxKeyTree) : List (Key .anon) → IdxKeyTree
  | [] => acc
  | k :: rest => buildIdxKeyTreeAux (Nat.succ idx) (idxKeyInsert acc idx k) rest

def buildIdxKeyTree (ks : List (Key .anon)) : IdxKeyTree :=
  buildIdxKeyTreeAux 0 .empty ks

/-- 4-way radix index map `Nat → Ix.Kernel.Level` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxLevelTree where
  | empty
  | node (val : Option Ix.Kernel.Level) (c0 c1 c2 c3 : IdxLevelTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxLevelLookup : IdxLevelTree → Nat → Option Ix.Kernel.Level
  | .empty, _ => none
  | .node v c0 c1 c2 c3, idx =>
    match idx with
    | 0 => v
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxLevelLookup c0 sp.q
      | .q1 => idxLevelLookup c1 sp.q
      | .q2 => idxLevelLookup c2 sp.q
      | .q3 => idxLevelLookup c3 sp.q

def idxLevelInsertFuel : Nat → IdxLevelTree → Nat → Ix.Kernel.Level → IdxLevelTree
  | 0, t, _, _ => t
  | fuel + 1, t, idx, v =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node (some v) .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node none (idxLevelInsertFuel fuel .empty sp.q v) .empty .empty .empty
        | .q1 => .node none .empty (idxLevelInsertFuel fuel .empty sp.q v) .empty .empty
        | .q2 => .node none .empty .empty (idxLevelInsertFuel fuel .empty sp.q v) .empty
        | .q3 => .node none .empty .empty .empty (idxLevelInsertFuel fuel .empty sp.q v)
    | .node ev c0 c1 c2 c3 =>
      match idx with
      | 0 => .node (some v) c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node ev (idxLevelInsertFuel fuel c0 sp.q v) c1 c2 c3
        | .q1 => .node ev c0 (idxLevelInsertFuel fuel c1 sp.q v) c2 c3
        | .q2 => .node ev c0 c1 (idxLevelInsertFuel fuel c2 sp.q v) c3
        | .q3 => .node ev c0 c1 c2 (idxLevelInsertFuel fuel c3 sp.q v)

def idxLevelInsert (t : IdxLevelTree) (idx : Nat) (v : Ix.Kernel.Level) : IdxLevelTree :=
  idxLevelInsertFuel 17 t idx v

def buildIdxLevelTreeAux (idx : Nat) (acc : IdxLevelTree) : List Ix.Kernel.Level → IdxLevelTree
  | [] => acc
  | u :: rest => buildIdxLevelTreeAux (Nat.succ idx) (idxLevelInsert acc idx u) rest

def buildIdxLevelTree (us : List Ix.Kernel.Level) : IdxLevelTree :=
  buildIdxLevelTreeAux 0 .empty us

/-- 4-way radix index map `Nat → Ix.Kernel.Expr .anon` for bottom-up DAG-preserving `sharing`
conversion (`O(log_4 S)` lookup per `.share i`, eliminating exponential re-expansion). -/
inductive IdxExprTree where
  | empty
  | node (val : Option (Ix.Kernel.Expr .anon)) (c0 c1 c2 c3 : IdxExprTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxExprLookup : IdxExprTree → Nat → Option (Ix.Kernel.Expr .anon)
  | .empty, _ => none
  | .node v c0 c1 c2 c3, idx =>
    match idx with
    | 0 => v
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxExprLookup c0 sp.q
      | .q1 => idxExprLookup c1 sp.q
      | .q2 => idxExprLookup c2 sp.q
      | .q3 => idxExprLookup c3 sp.q

def idxExprInsertFuel : Nat → IdxExprTree → Nat → Ix.Kernel.Expr .anon → IdxExprTree
  | 0, t, _, _ => t
  | fuel + 1, t, idx, v =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node (some v) .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node none (idxExprInsertFuel fuel .empty sp.q v) .empty .empty .empty
        | .q1 => .node none .empty (idxExprInsertFuel fuel .empty sp.q v) .empty .empty
        | .q2 => .node none .empty .empty (idxExprInsertFuel fuel .empty sp.q v) .empty
        | .q3 => .node none .empty .empty .empty (idxExprInsertFuel fuel .empty sp.q v)
    | .node ev c0 c1 c2 c3 =>
      match idx with
      | 0 => .node (some v) c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node ev (idxExprInsertFuel fuel c0 sp.q v) c1 c2 c3
        | .q1 => .node ev c0 (idxExprInsertFuel fuel c1 sp.q v) c2 c3
        | .q2 => .node ev c0 c1 (idxExprInsertFuel fuel c2 sp.q v) c3
        | .q3 => .node ev c0 c1 c2 (idxExprInsertFuel fuel c3 sp.q v)

def idxExprInsert (t : IdxExprTree) (idx : Nat) (v : Ix.Kernel.Expr .anon) : IdxExprTree :=
  idxExprInsertFuel 17 t idx v

/-- 4-way radix index map `Nat → WExpr` storing binder-bearing raw sharing entries for
exact Ixon v5 `BinderBlock` pre-annotation (`O(log_4 S)` lookup). -/
inductive IdxWExprTree where
  | empty
  | node (val : Option WExpr) (c0 c1 c2 c3 : IdxWExprTree)
  deriving BEq, DecidableEq, Inhabited

def idxWExprLookup : IdxWExprTree → Nat → Option WExpr
  | .empty, _ => none
  | .node v c0 c1 c2 c3, idx =>
    match idx with
    | 0 => v
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxWExprLookup c0 sp.q
      | .q1 => idxWExprLookup c1 sp.q
      | .q2 => idxWExprLookup c2 sp.q
      | .q3 => idxWExprLookup c3 sp.q

def idxWExprInsertFuel : Nat → IdxWExprTree → Nat → WExpr → IdxWExprTree
  | 0, t, _, _ => t
  | fuel + 1, t, idx, v =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node (some v) .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node none (idxWExprInsertFuel fuel .empty sp.q v) .empty .empty .empty
        | .q1 => .node none .empty (idxWExprInsertFuel fuel .empty sp.q v) .empty .empty
        | .q2 => .node none .empty .empty (idxWExprInsertFuel fuel .empty sp.q v) .empty
        | .q3 => .node none .empty .empty .empty (idxWExprInsertFuel fuel .empty sp.q v)
    | .node ev c0 c1 c2 c3 =>
      match idx with
      | 0 => .node (some v) c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node ev (idxWExprInsertFuel fuel c0 sp.q v) c1 c2 c3
        | .q1 => .node ev c0 (idxWExprInsertFuel fuel c1 sp.q v) c2 c3
        | .q2 => .node ev c0 c1 (idxWExprInsertFuel fuel c2 sp.q v) c3
        | .q3 => .node ev c0 c1 c2 (idxWExprInsertFuel fuel c3 sp.q v)

def idxWExprInsert (t : IdxWExprTree) (idx : Nat) (v : WExpr) : IdxWExprTree :=
  idxWExprInsertFuel 17 t idx v

/-! ## Section 2: Small List & TagN Helpers -/

/-- Reverse-append for `NatList`. -/
def natListRevAppend : NatList → NatList → NatList
  | .nil, acc => acc
  | .cons x xs, acc => natListRevAppend xs (.cons x acc)

/-- Reverse a `NatList`. -/
def natListReverse (xs : NatList) : NatList :=
  natListRevAppend xs .nil

/-- Convert a `NatList` to a `List Nat`. -/
def natListToList : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: natListToList xs

/-- Length of a `NatList`. -/
def natListLen : NatList → Nat
  | .nil => 0
  | .cons _ xs => Nat.succ (natListLen xs)

/-- Direct structural equality on `NatList` (nested 1-arg `match`, zero `match_1` wildcard closures). -/
def natListEq (xs ys : NatList) : Bool :=
  match xs with
  | .nil =>
    match ys with
    | .nil => true
    | .cons _ _ => false
  | .cons a as =>
    match ys with
    | .nil => false
    | .cons b bs =>
      match Nat.beq a b with
      | true => natListEq as bs
      | false => false

/-- Check membership in a `ByteListList`. -/
def byteListInList (target : ByteList) : ByteListList → Bool
  | .nil => false
  | .cons h t =>
    match byteListEq target h with
    | true => true
    | false => byteListInList target t

/-- Append two `ByteListList`s. -/
def byteListListAppend : ByteListList → ByteListList → ByteListList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (byteListListAppend xs ys)

/-- Check membership of a `ByteList` in a `List ByteList`. -/
def memByteList (target : ByteList) : List ByteList → Bool
  | [] => false
  | h :: t => byteListEq target h || memByteList target t

/-- Check that all `ByteList`s in a list are pairwise distinct. -/
def nodupByteLists : List ByteList → Bool
  | [] => true
  | h :: t => !memByteList h t && nodupByteLists t

/-- Read a `TagN(0)` integer guaranteed to fit in 32 bits (`hi32 == 0`). -/
structure ParseSmallNat where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse a `TagN(0)` index/count `< 2^32`. -/
def parseTagN0Small (s : ByteList) : ParseSmallNat :=
  let t := parseTagN0 s
  if t.ok && t.hi32 == 0 then
    { ok := true, val := t.lo32, rest := t.rest }
  else
    { ok := false, val := 0, rest := s }

/-- Parse `count` small `TagN(0)` values into a `NatList`. -/
structure ParseNatList where
  ok : Bool
  vals : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseTagN0ListAux (acc : NatList) : Nat → ByteList → ParseNatList
  | 0, s => { ok := true, vals := natListReverse acc, rest := s }
  | n + 1, s =>
    let p := parseTagN0Small s
    if p.ok then parseTagN0ListAux (.cons p.val acc) n p.rest
    else { ok := false, vals := .nil, rest := s }

def parseTagN0List (n : Nat) (s : ByteList) : ParseNatList :=
  parseTagN0ListAux .nil n s

/-! ## Section 3: First-Order Ixon v5 Decoders -/

/-- Add `k` `.succ` layers outside `base`. -/
def wUnivAddSucc : Nat → WUniv → WUniv
  | 0, base => base
  | k + 1, base => .succ (wUnivAddSucc k base)

/-- Parse result for `WUniv`. -/
structure ParseWUniv where
  ok : Bool
  val : WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- First-order structurally recursive Ixon v5 universe decoder (`IxCK/Ixon/Codec.lean:473-498`). -/
def parseWUnivFuel : Nat → ByteList → ParseWUniv
  | 0, s => { ok := false, val := .zero, rest := s }
  | fuel + 1, s =>
    let fail : ParseWUniv := { ok := false, val := .zero, rest := s }
    let t := parseTagN2 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => fail
    | true =>
      match t.flag with
      | 0 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := true, val := .zero, rest := t.rest }
        | false =>
          let base := parseWUnivFuel fuel t.rest
          match base.ok with
          | true => { ok := true, val := wUnivAddSucc t.lo32 base.val, rest := base.rest }
          | false => fail
      | 1 =>
        let a := parseWUnivFuel fuel t.rest
        match a.ok with
        | false => fail
        | true =>
          let b := parseWUnivFuel fuel a.rest
          match b.ok with
          | true => { ok := true, val := .max a.val b.val, rest := b.rest }
          | false => fail
      | 2 =>
        let a := parseWUnivFuel fuel t.rest
        match a.ok with
        | false => fail
        | true =>
          let b := parseWUnivFuel fuel a.rest
          match b.ok with
          | true => { ok := true, val := .imax a.val b.val, rest := b.rest }
          | false => fail
      | 3 => { ok := true, val := .var t.lo32, rest := t.rest }
      | _ => fail

/-- Parse result for `WExpr`. -/
structure ParseWExpr where
  ok : Bool
  val : WExpr
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse result for a list of `WExpr`. -/
structure ParseWExprList where
  ok : Bool
  vals : List WExpr
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Fold a binder telescope `binders` (outer-to-inner) around `body`. -/
def foldWLam : List WExpr → WExpr → WExpr
  | [], body => body
  | ty :: rest, body => .lam ty (foldWLam rest body)

/-- Fold a forall telescope `binders` (outer-to-inner) around `body`. -/
def foldWAll : List WExpr → WExpr → WExpr
  | [], body => body
  | ty :: rest, body => .all ty (foldWAll rest body)

/-- Fold an application spine `args` (left-to-right) onto `base`. -/
def foldWApp : WExpr → List WExpr → WExpr
  | base, [] => base
  | base, a :: rest => foldWApp (.app base a) rest

/-- True iff `e` is `.app`. -/
def wExprIsApp : WExpr → Bool
  | .app _ _ => true
  | _ => false

/-- True iff `e` is `.lam`. -/
def wExprIsLam : WExpr → Bool
  | .lam _ _ => true
  | _ => false

/-- True iff `e` is `.all`. -/
def wExprIsAll : WExpr → Bool
  | .all _ _ => true
  | _ => false

mutual

/-- First-order structurally recursive Ixon v5 expression decoder (`IxCK/Ixon/Codec.lean:783-848`). -/
def parseWExprFuel : Nat → ByteList → ParseWExpr
  | 0, s => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, s =>
    let t := parseTagN4 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => { ok := false, val := .sort 0, rest := s }
    | true =>
      match t.flag with
      | 0 => { ok := true, val := .sort t.lo32, rest := t.rest }
      | 1 => { ok := true, val := .var t.lo32, rest := t.rest }
      | 2 =>
        let pRef := parseTagN0Small t.rest
        match pRef.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pUs := parseTagN0List t.lo32 pRef.rest
          match pUs.ok with
          | true => { ok := true, val := .ref pRef.val pUs.vals, rest := pUs.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 3 =>
        let pRec := parseTagN0Small t.rest
        match pRec.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pUs := parseTagN0List t.lo32 pRec.rest
          match pUs.ok with
          | true => { ok := true, val := .recur pRec.val pUs.vals, rest := pUs.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 4 =>
        let pTy := parseTagN0Small t.rest
        match pTy.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pVal := parseWExprFuel fuel pTy.rest
          match pVal.ok with
          | true => { ok := true, val := .prj pTy.val t.lo32 pVal.val, rest := pVal.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 5 => { ok := true, val := .str t.lo32, rest := t.rest }
      | 6 => { ok := true, val := .nat t.lo32, rest := t.rest }
      | 7 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false =>
          let pBase := parseWExprFuel fuel t.rest
          match pBase.ok && !wExprIsApp pBase.val with
          | false => { ok := false, val := .sort 0, rest := s }
          | true => parseWAppFoldFuel fuel t.lo32 pBase.val pBase.rest
      | 8 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false => parseWLamFoldFuel fuel t.lo32 t.rest
      | 9 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false => parseWAllFoldFuel fuel t.lo32 t.rest
      | 10 =>
        match Nat.blt t.lo32 16 with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let sp := splitQuad t.lo32
          let nonDep := match sp.r with | .q1 | .q3 => true | .q0 | .q2 => false
          let bit1 := match sp.r with | .q2 | .q3 => 1 | .q0 | .q1 => 0
          let modeCode := Nat.add (Nat.add sp.q sp.q) bit1
          let pTy := parseWExprFuel fuel t.rest
          match pTy.ok with
          | false => { ok := false, val := .sort 0, rest := s }
          | true =>
            let pVal := parseWExprFuel fuel pTy.rest
            match pVal.ok with
            | false => { ok := false, val := .sort 0, rest := s }
            | true =>
              let pBody := parseWExprFuel fuel pVal.rest
              match pBody.ok with
              | true => { ok := true, val := .letE nonDep modeCode pTy.val pVal.val pBody.val, rest := pBody.rest }
              | false => { ok := false, val := .sort 0, rest := s }
      | 11 => { ok := true, val := .share t.lo32, rest := t.rest }
      | _ => { ok := false, val := .sort 0, rest := s }

/-- Parse `n` application arguments sequentially and left-fold `.app` directly onto `acc`
(eliminating intermediate `List WExpr` cons allocation and `foldWApp` traversal). -/
def parseWAppFoldFuel : Nat → Nat → WExpr → ByteList → ParseWExpr
  | 0, _, _, s => { ok := false, val := .sort 0, rest := s }
  | _ + 1, 0, acc, s => { ok := true, val := acc, rest := s }
  | fuel + 1, n + 1, acc, s =>
    let pArg := parseWExprFuel fuel s
    match pArg.ok with
    | false => { ok := false, val := .sort 0, rest := s }
    | true =>
      let acc' : WExpr := .app acc pArg.val
      match Nat.beq n 0 with
      | true => { ok := true, val := acc', rest := pArg.rest }
      | false => parseWAppFoldFuel fuel n acc' pArg.rest

/-- Parse `n` lambda binder types followed by a canonical non-`.lam` body and right-fold `.lam`
directly (eliminating intermediate `List WExpr` cons allocation and `foldWLam` traversal). -/
def parseWLamFoldFuel : Nat → Nat → ByteList → ParseWExpr
  | 0, _, s => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, 0, s =>
    let pBody := parseWExprFuel fuel s
    match pBody.ok && !wExprIsLam pBody.val with
    | true => pBody
    | false => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, n + 1, s =>
    let pTy := parseWExprFuel fuel s
    match pTy.ok with
    | false => { ok := false, val := .sort 0, rest := s }
    | true =>
      match Nat.beq n 0 with
      | true =>
        let pBody := parseWExprFuel fuel pTy.rest
        match pBody.ok && !wExprIsLam pBody.val with
        | true => { ok := true, val := .lam pTy.val pBody.val, rest := pBody.rest }
        | false => { ok := false, val := .sort 0, rest := s }
      | false =>
        let pRest := parseWLamFoldFuel fuel n pTy.rest
        match pRest.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true => { ok := true, val := .lam pTy.val pRest.val, rest := pRest.rest }

/-- Parse `n` forall binder types followed by a canonical non-`.all` body and right-fold `.all`
directly (eliminating intermediate `List WExpr` cons allocation and `foldWAll` traversal). -/
def parseWAllFoldFuel : Nat → Nat → ByteList → ParseWExpr
  | 0, _, s => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, 0, s =>
    let pBody := parseWExprFuel fuel s
    match pBody.ok && !wExprIsAll pBody.val with
    | true => pBody
    | false => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, n + 1, s =>
    let pTy := parseWExprFuel fuel s
    match pTy.ok with
    | false => { ok := false, val := .sort 0, rest := s }
    | true =>
      match Nat.beq n 0 with
      | true =>
        let pBody := parseWExprFuel fuel pTy.rest
        match pBody.ok && !wExprIsAll pBody.val with
        | true => { ok := true, val := .all pTy.val pBody.val, rest := pBody.rest }
        | false => { ok := false, val := .sort 0, rest := s }
      | false =>
        let pRest := parseWAllFoldFuel fuel n pTy.rest
        match pRest.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true => { ok := true, val := .all pTy.val pRest.val, rest := pRest.rest }

/-- Parse `count` expressions sequentially under shared recursion fuel. -/
def parseWExprListFuel : Nat → Nat → ByteList → ParseWExprList
  | 0, _, s => { ok := false, vals := [], rest := s }
  | _ + 1, 0, s => { ok := true, vals := [], rest := s }
  | fuel + 1, n + 1, s =>
    let pHead := parseWExprFuel fuel s
    match pHead.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pTail := parseWExprListFuel fuel n pHead.rest
      match pTail.ok with
      | true => { ok := true, vals := pHead.val :: pTail.vals, rest := pTail.rest }
      | false => { ok := false, vals := [], rest := s }

end

/-- Valid `DefAsserts` 4-bit code (`IxCK/Ixon/Types/Modes.lean:354-365`): `{0, 1, 2, 4, 5, 6}`. -/
def validDefAssertsCode (c : Nat) : Bool :=
  c == 0 || c == 1 || c == 2 || c == 4 || c == 5 || c == 6

/-- Valid `AllMode` 5-bit code (`IxCK/Ixon/Types/Modes.lean:167-171`): `< 32` and `c % 8 != 7`
(uses Tier-2 `splitByte8`, zero `divmod_56`). -/
def validAllModeCode (c : Nat) : Bool :=
  Nat.blt c 32 && !Nat.beq (splitByte8 c).r 7

/-- Parse result for `WDef`. -/
structure ParseWDef where
  ok : Bool
  val : WDef
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWDef (fuel : Nat) (s : ByteList) : ParseWDef :=
  let fail : ParseWDef := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok with
  | false => fail
  | true =>
    let sp4 := splitTag4 pFlags.val
    let spQ := splitQuad sp4.r
    let assertsCode := sp4.q
    let kindCode := spQ.q
    let safetyCode := quadVal spQ.r
    match Nat.ble kindCode 2 && Nat.ble safetyCode 2 && validDefAssertsCode assertsCode with
    | false => fail
    | true =>
      let kind : WDefKind := match kindCode with | 0 => .defn | 1 => .opaq | _ => .thm
      let safety : WDefSafety := match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part
      let pLvls := parseTagN0Small pFlags.rest
      match pLvls.ok with
      | false => fail
      | true =>
        let pTyp := parseWExprFuel fuel pLvls.rest
        match pTyp.ok with
        | false => fail
        | true =>
          let pVal := parseWExprFuel fuel pTyp.rest
          match pVal.ok with
          | false => fail
          | true =>
            { ok := true
              val := { kind, safety, assertsCode, lvls := pLvls.val, typ := pTyp.val, value := pVal.val }
              rest := pVal.rest }

structure ParseWRecRules where
  ok : Bool
  vals : List WRecRule
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRecRules (fuel : Nat) : Nat → ByteList → ParseWRecRules
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWRecRules := { ok := false, vals := [], rest := s }
    let pFields := parseTagN0Small s
    match pFields.ok with
    | false => fail
    | true =>
      let pRhs := parseWExprFuel fuel pFields.rest
      match pRhs.ok with
      | false => fail
      | true =>
        let pRest := parseWRecRules fuel n pRhs.rest
        match pRest.ok with
        | false => fail
        | true =>
          { ok := true, vals := { fields := pFields.val, rhs := pRhs.val } :: pRest.vals, rest := pRest.rest }

structure ParseWRec where
  ok : Bool
  val : WRec
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRec (fuel : Nat) (s : ByteList) : ParseWRec :=
  let fail : ParseWRec := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let k := match pFlags.val with | 1 | 3 => true | _ => false
    let isUnsafe := match pFlags.val with | 2 | 3 => true | _ => false
    let pLvls := parseTagN0Small pFlags.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let pMotives := parseTagN0Small pIndices.rest
          match pMotives.ok with
          | false => fail
          | true =>
            let pMinors := parseTagN0Small pMotives.rest
            match pMinors.ok with
            | false => fail
            | true =>
              let pTyp := parseWExprFuel fuel pMinors.rest
              match pTyp.ok with
              | false => fail
              | true =>
                let pNumRules := parseTagN0Small pTyp.rest
                match pNumRules.ok with
                | false => fail
                | true =>
                  let pRules := parseWRecRules fuel pNumRules.val pNumRules.rest
                  match pRules.ok with
                  | false => fail
                  | true =>
                    { ok := true
                      val := {
                        k, isUnsafe, lvls := pLvls.val, params := pParams.val,
                        indices := pIndices.val, motives := pMotives.val,
                        minors := pMinors.val, typ := pTyp.val, rules := pRules.vals
                      }
                      rest := pRules.rest }

structure ParseWAxiom where
  ok : Bool
  val : WAxiom
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWAxiom (fuel : Nat) (s : ByteList) : ParseWAxiom :=
  let fail : ParseWAxiom := { ok := false, val := default, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pTyp := parseWExprFuel fuel pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true
          val := { isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val, typ := pTyp.val }
          rest := pTyp.rest }

structure ParseWQuot where
  ok : Bool
  val : WQuot
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWQuot (fuel : Nat) (s : ByteList) : ParseWQuot :=
  let fail : ParseWQuot := { ok := false, val := default, rest := s }
  let pK := parseU8 s
  match pK.ok && Nat.ble pK.val 3 with
  | false => fail
  | true =>
    let kind : Ix.Kernel.QuotKind :=
      match pK.val with
      | 0 => .type
      | 1 => .ctor
      | 2 => .lift
      | _ => .ind
    let pLvls := parseTagN0Small pK.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pTyp := parseWExprFuel fuel pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true, val := { kind, lvls := pLvls.val, typ := pTyp.val }, rest := pTyp.rest }

structure ParseFieldModes where
  ok : Bool
  anyShared : Bool
  modes : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseFieldModesAux (acc : NatList) (anyShared : Bool) : Nat → ByteList → ParseFieldModes
  | 0, s => { ok := anyShared, anyShared, modes := natListReverse acc, rest := s }
  | n + 1, s =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | false => { ok := false, anyShared := false, modes := .nil, rest := s }
    | true => parseFieldModesAux (.cons p.val acc) (anyShared || Nat.beq p.val 1) n p.rest

structure ParseWCtor where
  ok : Bool
  val : WCtor
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtor (fuel : Nat) (s : ByteList) : ParseWCtor :=
  let fail : ParseWCtor := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let isUnsafe := match pFlags.val with | 1 | 3 => true | _ => false
    let listedModes := match pFlags.val with | 2 | 3 => true | _ => false
    let pLvls := parseTagN0Small pFlags.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pCidx := parseTagN0Small pLvls.rest
      match pCidx.ok with
      | false => fail
      | true =>
        let pParams := parseTagN0Small pCidx.rest
        match pParams.ok with
        | false => fail
        | true =>
          let pFields := parseTagN0Small pParams.rest
          match pFields.ok with
          | false => fail
          | true =>
            let pModes : ParseFieldModes :=
              match listedModes with
              | true => parseFieldModesAux .nil false pFields.val pFields.rest
              | false => { ok := true, anyShared := false, modes := .nil, rest := pFields.rest }
            match pModes.ok with
            | false => fail
            | true =>
              let pTyp := parseWExprFuel fuel pModes.rest
              match pTyp.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe, lvls := pLvls.val, cidx := pCidx.val,
                    params := pParams.val, fields := pFields.val,
                    listedModes, fieldModes := pModes.modes, typ := pTyp.val
                  }
                  rest := pTyp.rest }

structure ParseWCtors where
  ok : Bool
  vals : List WCtor
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtors (fuel : Nat) : Nat → ByteList → ParseWCtors
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWCtors := { ok := false, vals := [], rest := s }
    let pC := parseWCtor fuel s
    match pC.ok with
    | false => fail
    | true =>
      let pRest := parseWCtors fuel n pC.rest
      match pRest.ok with
      | false => fail
      | true => { ok := true, vals := pC.val :: pRest.vals, rest := pRest.rest }

structure ParseWInd where
  ok : Bool
  val : WInd
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWInd (fuel : Nat) (s : ByteList) : ParseWInd :=
  let fail : ParseWInd := { ok := false, val := default, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let pTyp := parseWExprFuel fuel pIndices.rest
          match pTyp.ok with
          | false => fail
          | true =>
            let pNumCtors := parseTagN0Small pTyp.rest
            match pNumCtors.ok with
            | false => fail
            | true =>
              let pCtors := parseWCtors fuel pNumCtors.val pNumCtors.rest
              match pCtors.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val,
                    params := pParams.val, indices := pIndices.val,
                    typ := pTyp.val, ctors := pCtors.vals
                  }
                  rest := pCtors.rest }

structure ParseWMutConsts where
  ok : Bool
  vals : List WMutConst
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWMutConsts (fuel : Nat) : Nat → ByteList → ParseWMutConsts
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWMutConsts := { ok := false, vals := [], rest := s }
    let pTag := parseU8 s
    match pTag.ok with
    | false => fail
    | true =>
      match pTag.val with
      | 0 =>
        let pD := parseWDef fuel pTag.rest
        match pD.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pD.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .defn pD.val :: pRest.vals, rest := pRest.rest }
      | 1 =>
        let pI := parseWInd fuel pTag.rest
        match pI.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pI.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .indc pI.val :: pRest.vals, rest := pRest.rest }
      | 2 =>
        let pR := parseWRec fuel pTag.rest
        match pR.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pR.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .recr pR.val :: pRest.vals, rest := pRest.rest }
      | _ => fail

structure ParseWConstInfo where
  ok : Bool
  val : WConstInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWConstFlag13 (fuel tag : Nat) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, rest := s }
  match tag with
  | 0 =>
    let p := parseWDef fuel s
    match p.ok with
    | true => { ok := true, val := .defn p.val, rest := p.rest }
    | false => fail
  | 1 =>
    let p := parseWRec fuel s
    match p.ok with
    | true => { ok := true, val := .recr p.val, rest := p.rest }
    | false => fail
  | 2 =>
    let p := parseWAxiom fuel s
    match p.ok with
    | true => { ok := true, val := .axio p.val, rest := p.rest }
    | false => fail
  | 3 =>
    let p := parseWQuot fuel s
    match p.ok with
    | true => { ok := true, val := .quot p.val, rest := p.rest }
    | false => fail
  | 4 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pCidx := parseTagN0Small pIdx.rest
      match pCidx.ok with
      | false => fail
      | true =>
        let pBlk := parseAddrWords pCidx.rest
        match pBlk.ok with
        | true => { ok := true, val := .cPrj pIdx.val pCidx.val pBlk.addr, rest := pBlk.rest }
        | false => fail
  | 5 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .rPrj pIdx.val pBlk.addr, rest := pBlk.rest }
      | false => fail
  | 6 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .iPrj pIdx.val pBlk.addr, rest := pBlk.rest }
      | false => fail
  | 7 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .dPrj pIdx.val pBlk.addr, rest := pBlk.rest }
      | false => fail
  | _ => fail

def parseWConstInfo (fuel : Nat) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, rest := s }
  let t := parseTagN4 s
  match t.ok && Nat.beq t.hi32 0 with
  | false => fail
  | true =>
    match t.flag with
    | 12 =>
      -- FLAG_MUTS (0xC)
      let pMuts := parseWMutConsts fuel t.lo32 t.rest
      match pMuts.ok with
      | true => { ok := true, val := .muts pMuts.vals, rest := pMuts.rest }
      | false => fail
    | 13 =>
      -- FLAG (0xD)
      parseWConstFlag13 fuel t.lo32 t.rest
    | _ => fail

structure ParseAddrWordsList where
  ok : Bool
  vals : List DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseAddrWordsList : Nat → ByteList → ParseAddrWordsList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pA := parseAddrWords s
    match pA.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pRest := parseAddrWordsList n pA.rest
      match pRest.ok with
      | true => { ok := true, vals := pA.addr :: pRest.vals, rest := pRest.rest }
      | false => { ok := false, vals := [], rest := s }

structure ParseWUnivList where
  ok : Bool
  vals : List WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWUnivList (fuel : Nat) : Nat → ByteList → ParseWUnivList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pU := parseWUnivFuel fuel s
    if !pU.ok then { ok := false, vals := [], rest := s }
    else
      let pRest := parseWUnivList fuel n pU.rest
      if pRest.ok then { ok := true, vals := pU.val :: pRest.vals, rest := pRest.rest }
      else { ok := false, vals := [], rest := s }

structure ParseWBinderNode where
  ok : Bool
  val : WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNode (s : ByteList) : ParseWBinderNode :=
  let fail : ParseWBinderNode := { ok := false, val := .never 0, rest := s }
  let pB := parseU8 s
  match pB.ok with
  | false => fail
  | true =>
    match Nat.beq pB.val 3 with
    | true =>
      let pV := parseTagN0Small pB.rest
      match pV.ok with
      | true => { ok := true, val := .share pV.val, rest := pV.rest }
      | false => fail
    | false =>
      let sp := splitByte8 pB.val
      let modeCode := sp.q
      let tag := sp.r
      match validAllModeCode modeCode with
      | false => fail
      | true =>
        match tag with
        | 0 => { ok := true, val := .never modeCode, rest := pB.rest }
        | 1 => { ok := true, val := .zero modeCode, rest := pB.rest }
        | 2 =>
          let pCnt := parseTagN0Small pB.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pPs := parseTagN0List pCnt.val pCnt.rest
            match pPs.ok with
            | true => { ok := true, val := .ifAllZero pPs.vals modeCode, rest := pPs.rest }
            | false => fail
        | 4 => { ok := true, val := .undecided modeCode, rest := pB.rest }
        | _ => fail

structure ParseWBinderNodeList where
  ok : Bool
  vals : List WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNodeList : Nat → ByteList → ParseWBinderNodeList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWBinderNodeList := { ok := false, vals := [], rest := s }
    let pN := parseWBinderNode s
    match pN.ok with
    | false => fail
    | true =>
      let pRest := parseWBinderNodeList n pN.rest
      match pRest.ok with
      | true => { ok := true, vals := pN.val :: pRest.vals, rest := pRest.rest }
      | false => fail

structure ParseWBinderBlockList where
  ok : Bool
  vals : List WBinderBlock
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderBlockList : Nat → ByteList → ParseWBinderBlockList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWBinderBlockList := { ok := false, vals := [], rest := s }
    let pShared := parseU8 s
    match pShared.ok && Nat.ble pShared.val 1 with
    | false => fail
    | true =>
      let pIdx := parseTagN0Small pShared.rest
      match pIdx.ok with
      | false => fail
      | true =>
        let pVar := parseTagN0Small pIdx.rest
        match pVar.ok with
        | false => fail
        | true =>
          let pCnt := parseTagN0Small pVar.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pNodes := parseWBinderNodeList pCnt.val pCnt.rest
            match pNodes.ok with
            | false => fail
            | true =>
              let pRest := parseWBinderBlockList n pNodes.rest
              match pRest.ok with
              | false => fail
              | true =>
                let blk : WBinderBlock := {
                  shared := Nat.beq pShared.val 1, index := pIdx.val,
                  variant := pVar.val, nodes := pNodes.vals
                }
                { ok := true, vals := blk :: pRest.vals, rest := pRest.rest }

/-- Parse one complete canonical Ixon v5 `WConstant`, rejecting trailing bytes
(explicit 2-arm `match` — zero `if !p.ok` default-arm chains). -/
def parseWConstantExact (bs : ByteList) : Option WConstant :=
  let fuel := wireParseFuel
  let pInfo := parseWConstInfo fuel bs
  match pInfo.ok with
  | false => none
  | true =>
    let pNumShare := parseTagN0Small pInfo.rest
    match pNumShare.ok with
    | false => none
    | true =>
      let pSharing := parseWExprListFuel fuel pNumShare.val pNumShare.rest
      match pSharing.ok with
      | false => none
      | true =>
        let pNumRefs := parseTagN0Small pSharing.rest
        match pNumRefs.ok with
        | false => none
        | true =>
          let pRefs := parseAddrWordsList pNumRefs.val pNumRefs.rest
          match pRefs.ok with
          | false => none
          | true =>
            let pNumUnivs := parseTagN0Small pRefs.rest
            match pNumUnivs.ok with
            | false => none
            | true =>
              let pUnivs := parseWUnivList fuel pNumUnivs.val pNumUnivs.rest
              match pUnivs.ok with
              | false => none
              | true =>
                let pNumBinders := parseTagN0Small pUnivs.rest
                match pNumBinders.ok with
                | false => none
                | true =>
                  let pBinders := parseWBinderBlockList pNumBinders.val pNumBinders.rest
                  match pBinders.ok with
                  | false => none
                  | true =>
                    match pBinders.rest with
                    | .nil =>
                      some {
                        info := pInfo.val
                        sharing := pSharing.vals
                        refs := pRefs.vals
                        univs := pUnivs.vals
                        binders := pBinders.vals
                      }
                    | .cons _ _ => none

/-! ## Section 3b: Zero-Allocation Ixon v5 Section Skippers (For `Reveal`) -/

/-- Exact canonical byte length of a `< 2^32` `TagN(0)` integer. -/
def tagN0ByteLen (v : Nat) : Nat :=
  match Nat.blt v 128 with
  | true => 1
  | false =>
    match Nat.blt v 16512 with
    | true => 2
    | false =>
      match Nat.blt v 82048 with
      | true => 3
      | false =>
        match Nat.blt v 16859264 with
        | true => 4
        | false => 5

/-- Exact canonical byte length of a `< 2^32` `TagN(4)` integer. -/
def tagN4ByteLen (v : Nat) : Nat :=
  match Nat.blt v 8 with
  | true => 1
  | false =>
    match Nat.blt v 1032 with
    | true => 2
    | false =>
      match Nat.blt v 66568 with
      | true => 3
      | false =>
        match Nat.blt v 16843784 with
        | true => 4
        | false => 5

/-- Zero-allocation byte-skip result tracking exact consumed byte length. -/
structure SkipCountRes where
  ok : Bool
  nBytes : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Zero-allocation `WExpr` validator tracking head `flag` (for canonical spine checks)
and exact consumed byte length (so revealed expressions can slice raw bytes directly
without allocating `WExpr` ASTs or running `serWExpr`). -/
structure SkipExprRes where
  ok : Bool
  flag : Nat
  nBytes : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def skipTagN0ListCountAux (acc : Nat) : Nat → ByteList → SkipCountRes
  | 0, s => { ok := true, nBytes := acc, rest := s }
  | n + 1, s =>
    let p := parseTagN0Small s
    match p.ok with
    | false => { ok := false, nBytes := 0, rest := s }
    | true => skipTagN0ListCountAux (Nat.add acc (tagN0ByteLen p.val)) n p.rest

def skipTagN0ListCount (n : Nat) (s : ByteList) : SkipCountRes :=
  skipTagN0ListCountAux 0 n s

/-- Zero-allocation canonical Ixon v5 universe validator (exact parity with `parseWUnivFuel`). -/
def skipWUnivFuel : Nat → ByteList → SkipRes
  | 0, s => { ok := false, rest := s }
  | fuel + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let t := parseTagN2 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => fail
    | true =>
      match t.flag with
      | 0 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := true, rest := t.rest }
        | false => skipWUnivFuel fuel t.rest
      | 1 | 2 =>
        let a := skipWUnivFuel fuel t.rest
        match a.ok with
        | false => fail
        | true => skipWUnivFuel fuel a.rest
      | 3 => { ok := true, rest := t.rest }
      | _ => fail

def skipWUnivList (fuel : Nat) : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let p := skipWUnivFuel fuel s
    match p.ok with
    | false => { ok := false, rest := s }
    | true => skipWUnivList fuel n p.rest

mutual

/-- Zero-allocation canonical Ixon v5 `WExpr` validator (exact parity with `parseWExprFuel`). -/
def skipWExprFuel : Nat → ByteList → SkipExprRes
  | 0, s => { ok := false, flag := 0, nBytes := 0, rest := s }
  | fuel + 1, s =>
    let fail : SkipExprRes := { ok := false, flag := 0, nBytes := 0, rest := s }
    let t := parseTagN4 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => fail
    | true =>
      let hdrLen := tagN4ByteLen t.lo32
      match t.flag with
      | 0 | 1 | 5 | 6 | 11 =>
        { ok := true, flag := t.flag, nBytes := hdrLen, rest := t.rest }
      | 2 | 3 =>
        let pRef := parseTagN0Small t.rest
        match pRef.ok with
        | false => fail
        | true =>
          let pUs := skipTagN0ListCount t.lo32 pRef.rest
          match pUs.ok with
          | false => fail
          | true =>
            { ok := true, flag := t.flag,
              nBytes := Nat.add (Nat.add hdrLen (tagN0ByteLen pRef.val)) pUs.nBytes,
              rest := pUs.rest }
      | 4 =>
        let pTy := parseTagN0Small t.rest
        match pTy.ok with
        | false => fail
        | true =>
          let pVal := skipWExprFuel fuel pTy.rest
          match pVal.ok with
          | false => fail
          | true =>
            { ok := true, flag := 4,
              nBytes := Nat.add (Nat.add hdrLen (tagN0ByteLen pTy.val)) pVal.nBytes,
              rest := pVal.rest }
      | 7 =>
        match Nat.beq t.lo32 0 with
        | true => fail
        | false =>
          let pBase := skipWExprFuel fuel t.rest
          match pBase.ok && !Nat.beq pBase.flag 7 with
          | false => fail
          | true =>
            let pArgs := skipWExprListFuel fuel t.lo32 pBase.rest
            match pArgs.ok with
            | false => fail
            | true =>
              { ok := true, flag := 7,
                nBytes := Nat.add (Nat.add hdrLen pBase.nBytes) pArgs.nBytes,
                rest := pArgs.rest }
      | 8 =>
        match Nat.beq t.lo32 0 with
        | true => fail
        | false =>
          let pBinders := skipWExprListFuel fuel t.lo32 t.rest
          match pBinders.ok with
          | false => fail
          | true =>
            let pBody := skipWExprFuel fuel pBinders.rest
            match pBody.ok && !Nat.beq pBody.flag 8 with
            | false => fail
            | true =>
              { ok := true, flag := 8,
                nBytes := Nat.add (Nat.add hdrLen pBinders.nBytes) pBody.nBytes,
                rest := pBody.rest }
      | 9 =>
        match Nat.beq t.lo32 0 with
        | true => fail
        | false =>
          let pBinders := skipWExprListFuel fuel t.lo32 t.rest
          match pBinders.ok with
          | false => fail
          | true =>
            let pBody := skipWExprFuel fuel pBinders.rest
            match pBody.ok && !Nat.beq pBody.flag 9 with
            | false => fail
            | true =>
              { ok := true, flag := 9,
                nBytes := Nat.add (Nat.add hdrLen pBinders.nBytes) pBody.nBytes,
                rest := pBody.rest }
      | 10 =>
        match Nat.blt t.lo32 16 with
        | false => fail
        | true =>
          let pTy := skipWExprFuel fuel t.rest
          match pTy.ok with
          | false => fail
          | true =>
            let pVal := skipWExprFuel fuel pTy.rest
            match pVal.ok with
            | false => fail
            | true =>
              let pBody := skipWExprFuel fuel pVal.rest
              match pBody.ok with
              | false => fail
              | true =>
                { ok := true, flag := 10,
                  nBytes := Nat.add (Nat.add (Nat.add hdrLen pTy.nBytes) pVal.nBytes) pBody.nBytes,
                  rest := pBody.rest }
      | _ => fail

def skipWExprListFuel : Nat → Nat → ByteList → SkipCountRes
  | 0, _, s => { ok := false, nBytes := 0, rest := s }
  | _ + 1, 0, s => { ok := true, nBytes := 0, rest := s }
  | fuel + 1, n + 1, s =>
    let pHead := skipWExprFuel fuel s
    match pHead.ok with
    | false => { ok := false, nBytes := 0, rest := s }
    | true =>
      let pTail := skipWExprListFuel fuel n pHead.rest
      match pTail.ok with
      | false => { ok := false, nBytes := 0, rest := s }
      | true => { ok := true, nBytes := Nat.add pHead.nBytes pTail.nBytes, rest := pTail.rest }

end

/-- Zero-allocation canonical Ixon v5 binder-node validator (exact parity with `parseWBinderNode`). -/
def skipWBinderNode (s : ByteList) : SkipRes :=
  let fail : SkipRes := { ok := false, rest := s }
  let pB := parseU8 s
  match pB.ok with
  | false => fail
  | true =>
    match Nat.beq pB.val 3 with
    | true =>
      let pV := parseTagN0Small pB.rest
      match pV.ok with
      | true => { ok := true, rest := pV.rest }
      | false => fail
    | false =>
      let sp := splitByte8 pB.val
      match validAllModeCode sp.q with
      | false => fail
      | true =>
        match sp.r with
        | 0 | 1 | 4 => { ok := true, rest := pB.rest }
        | 2 =>
          let pCnt := parseTagN0Small pB.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pPs := skipTagN0ListCount pCnt.val pCnt.rest
            match pPs.ok with
            | true => { ok := true, rest := pPs.rest }
            | false => fail
        | _ => fail

def skipWBinderNodeList : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let pN := skipWBinderNode s
    match pN.ok with
    | false => { ok := false, rest := s }
    | true => skipWBinderNodeList n pN.rest

def skipWBinderBlockList : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let fail : SkipRes := { ok := false, rest := s }
    let pShared := parseU8 s
    match pShared.ok && Nat.ble pShared.val 1 with
    | false => fail
    | true =>
      let pIdx := parseTagN0Small pShared.rest
      match pIdx.ok with
      | false => fail
      | true =>
        let pVar := parseTagN0Small pIdx.rest
        match pVar.ok with
        | false => fail
        | true =>
          let pCnt := parseTagN0Small pVar.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pNodes := skipWBinderNodeList pCnt.val pCnt.rest
            match pNodes.ok with
            | false => fail
            | true => skipWBinderBlockList n pNodes.rest

/-- Validate a complete binder section (`TagN0(numBinders) || blocks`) to exact EOF without
allocating `WBinderBlock`s. Because Ixon v5 binder encoding is strictly canonical, any accepted
`s` is bit-for-bit identical to `serWBinderBlocks c.binders`. -/
def skipWBinderSectionExact (s : ByteList) : Bool :=
  let pNum := parseTagN0Small s
  match pNum.ok with
  | false => false
  | true =>
    let pBlks := skipWBinderBlockList pNum.val pNum.rest
    match pBlks.ok with
    | false => false
    | true =>
      match pBlks.rest with
      | .nil => true
      | .cons _ _ => false

/-- Validate and skip the trailing sections of an Ixon v5 constant (`sharing || refs || univs || binders`)
starting right after `info`, returning `some rawBindersSlice` on valid EOF (0 AST allocations!). -/
def skipConstTailForReveal (fuel : Nat) (afterInfo : ByteList) : Option ByteList :=
  let pNumShare := parseTagN0Small afterInfo
  match pNumShare.ok with
  | false => none
  | true =>
    let pSharing := skipWExprListFuel fuel pNumShare.val pNumShare.rest
    match pSharing.ok with
    | false => none
    | true =>
      let pNumRefs := parseTagN0Small pSharing.rest
      match pNumRefs.ok with
      | false => none
      | true =>
        let pRefs := skipAddrsN pNumRefs.val pNumRefs.rest
        match pRefs.ok with
        | false => none
        | true =>
          let pNumUnivs := parseTagN0Small pRefs.rest
          match pNumUnivs.ok with
          | false => none
          | true =>
            let pUnivs := skipWUnivList fuel pNumUnivs.val pNumUnivs.rest
            match pUnivs.ok with
            | false => none
            | true =>
              let bindersSlice := pUnivs.rest
              match skipWBinderSectionExact bindersSlice with
              | true => some bindersSlice
              | false => none

/-! ## Section 4: First-Order Canonical Serializers (`TagN`, `WExpr`, `WBinderBlock`, Projections) -/

/-- Prepend `k` little-endian bytes of `v` onto `rest` (uses Tier-2 `splitByte256`). -/
def prependTrimmedLE : Nat → Nat → ByteList → ByteList
  | 0, _, rest => rest
  | k + 1, v, rest =>
    let sp := splitByte256 v
    .cons sp.r (prependTrimmedLE k sp.q rest)

/-- Compute the header byte `(flag * shift + payload) % 256` (top-level, zero local closure). -/
def tagNHdr (flag shift payload : Nat) : Nat :=
  (splitByte256 (Nat.add (Nat.mul flag shift) payload)).r

/-- Encode a `< 2^32` TagN value for fixed `(f, flag, r1, r2, r3, r4)` into `rest`. -/
def prependTagNSmall (f flag v r1 r2 r3 r4 : Nat) (rest : ByteList) : ByteList :=
  let shift := match f with | 0 => 256 | 2 => 64 | _ => 16
  let lead := match f with | 0 => 128 | 2 => 32 | _ => 8
  let mbit := match f with | 0 => 64 | 2 => 16 | _ => 4
  match Nat.blt v r1 with
  | true => .cons (tagNHdr flag shift v) rest
  | false =>
    match Nat.blt v r2 with
    | true =>
      let sp := splitByte256 (v - r1)
      .cons (tagNHdr flag shift (Nat.add lead sp.q)) (.cons sp.r rest)
    | false =>
      match Nat.blt v r3 with
      | true => .cons (tagNHdr flag shift (Nat.add lead mbit)) (prependTrimmedLE 2 (v - r2) rest)
      | false =>
        match Nat.blt v r4 with
        | true => .cons (tagNHdr flag shift (Nat.add (Nat.add lead mbit) 1)) (prependTrimmedLE 3 (v - r3) rest)
        | false => .cons (tagNHdr flag shift (Nat.add (Nat.add lead mbit) 2)) (prependTrimmedLE 4 (v - r4) rest)

/-- Prepend a canonical `TagN(0)` integer (`< 2^32`) onto `rest`. -/
def prependTagN0 (v : Nat) (rest : ByteList) : ByteList :=
  prependTagNSmall 0 0 v 128 16512 82048 16859264 rest

/-- Prepend a canonical `TagN(4)` integer (`< 2^32`) onto `rest`. -/
def prependTagN4 (flag v : Nat) (rest : ByteList) : ByteList :=
  prependTagNSmall 4 flag v 8 1032 66568 16843784 rest

/-- Prepend a `NatList` as consecutive `TagN(0)` integers onto `rest`. -/
def prependTagN0List : NatList → ByteList → ByteList
  | .nil, rest => rest
  | .cons x xs, rest => prependTagN0 x (prependTagN0List xs rest)

/-- Collect a lambda telescope (`WExpr.lam` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectLamFuel : Nat → WExpr → List WExpr × WExpr
  | 0, e => ([], e)
  | fuel + 1, e =>
    match e with
    | .lam ty body =>
      let (bs, base) := wExprCollectLamFuel fuel body
      (ty :: bs, base)
    | _ => ([], e)

/-- Collect a forall telescope (`WExpr.all` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAllFuel : Nat → WExpr → List WExpr × WExpr
  | 0, e => ([], e)
  | fuel + 1, e =>
    match e with
    | .all ty body =>
      let (bs, base) := wExprCollectAllFuel fuel body
      (ty :: bs, base)
    | _ => ([], e)

/-- Collect an application spine (`WExpr.app` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAppFuel : Nat → List WExpr → WExpr → List WExpr × WExpr
  | 0, acc, e => (acc, e)
  | fuel + 1, acc, e =>
    match e with
    | .app f a => wExprCollectAppFuel fuel (a :: acc) f
    | _ => (acc, e)

mutual

/-- Canonical Ixon v5 `WExpr` serializer (exact mirror of `IxCK/Ixon/Codec.lean:putExpr`,
strictly `Nat`-fuel recursive — zero `WExpr.rec`). -/
def prependWExprFuel : Nat → WExpr → ByteList → ByteList
  | 0, _, rest => rest
  | fuel + 1, e, rest =>
    match e with
    | .sort idx => prependTagN4 0 idx rest
    | .var idx => prependTagN4 1 idx rest
    | .ref refIdx us =>
      prependTagN4 2 (natListLen us) (prependTagN0 refIdx (prependTagN0List us rest))
    | .recur recIdx us =>
      prependTagN4 3 (natListLen us) (prependTagN0 recIdx (prependTagN0List us rest))
    | .prj tyIdx fIdx val =>
      prependTagN4 4 fIdx (prependTagN0 tyIdx (prependWExprFuel fuel val rest))
    | .str idx => prependTagN4 5 idx rest
    | .nat idx => prependTagN4 6 idx rest
    | .app f a =>
      let (args, base) := wExprCollectAppFuel fuel [a] f
      prependTagN4 7 args.length (prependWExprFuel fuel base (prependWExprListFuel fuel args rest))
    | .lam ty body =>
      let (bs, base) := wExprCollectLamFuel fuel body
      let binders := ty :: bs
      prependTagN4 8 binders.length (prependWExprListFuel fuel binders (prependWExprFuel fuel base rest))
    | .all ty body =>
      let (bs, base) := wExprCollectAllFuel fuel body
      let binders := ty :: bs
      prependTagN4 9 binders.length (prependWExprListFuel fuel binders (prependWExprFuel fuel base rest))
    | .letE nonDep modeCode ty val body =>
      let hdr := (match nonDep with | true => 1 | false => 0) + 2 * modeCode
      prependTagN4 10 hdr
        (prependWExprFuel fuel ty (prependWExprFuel fuel val (prependWExprFuel fuel body rest)))
    | .share idx => prependTagN4 11 idx rest

def prependWExprListFuel : Nat → List WExpr → ByteList → ByteList
  | _, [], rest => rest
  | 0, _, rest => rest
  | fuel + 1, e :: es, rest => prependWExprFuel fuel e (prependWExprListFuel fuel es rest)

end

/-- Serialize a `WExpr` into canonical Ixon v5 bytes (`Reveal` `expr_addr` preimage,
zero `WExpr.rec`). -/
def serWExpr (e : WExpr) : ByteList :=
  prependWExprFuel wireParseFuel e .nil

/-- Serialize one `WBinderNode` onto `rest`. -/
def prependWBinderNode : WBinderNode → ByteList → ByteList
  | .never m, rest => .cons (m * 8) rest
  | .zero m, rest => .cons (1 + m * 8) rest
  | .ifAllZero ps m, rest => .cons (2 + m * 8) (prependTagN0 (natListLen ps) (prependTagN0List ps rest))
  | .share v, rest => .cons 3 (prependTagN0 v rest)
  | .undecided m, rest => .cons (4 + m * 8) rest

def prependWBinderNodeList : List WBinderNode → ByteList → ByteList
  | [], rest => rest
  | n :: ns, rest => prependWBinderNode n (prependWBinderNodeList ns rest)

def prependWBinderBlock (b : WBinderBlock) (rest : ByteList) : ByteList :=
  .cons (if b.shared then 1 else 0) <|
  prependTagN0 b.index <|
  prependTagN0 b.variant <|
  prependTagN0 b.nodes.length <|
  prependWBinderNodeList b.nodes rest

def prependWBinderBlocks : List WBinderBlock → ByteList → ByteList
  | [], rest => rest
  | b :: bs, rest => prependWBinderBlock b (prependWBinderBlocks bs rest)

/-- Serialize a binder-data section (`Reveal` `section_addr` preimage). -/
def serWBinderBlocks (bs : List WBinderBlock) : ByteList :=
  prependTagN0 bs.length (prependWBinderBlocks bs .nil)

/-- Serialize an empty-table projection record (`cPrj`/`rPrj`/`iPrj`/`dPrj`)
matching `Ingress::projection_addr` for reconstructing omitted projection addresses
(uses `prependDigestWords`, zero `byteListAppend`). -/
def serWProjConstant (variant idx : Nat) (optCidx : Option Nat) (blockAddr : DigestWords) : ByteList :=
  let tail : ByteList := prependDigestWords blockAddr (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))
  match optCidx with
  | some cidx => prependTagN4 13 variant (prependTagN0 idx (prependTagN0 cidx tail))
  | none => prependTagN4 13 variant (prependTagN0 idx tail)

/-! ## Section 5: Pure Radix-Indexed `RoleTable` Decoder, Validator & Spec Constants -/

/-- One role binding entry (`roleIdx` in `Role.all`, flat 8-word `DigestWords`). -/
structure WRoleBinding where
  roleIdx : Nat
  addr : DigestWords
  deriving BEq, DecidableEq, Repr

/-- One role evidence item (`0 = defeq`, `1 || addr32 = proof`). -/
inductive WRoleEvidence where
  | defeq
  | proof (addr : DigestWords)
  deriving BEq, DecidableEq, Repr

/-- One role's evidence list. -/
structure WRoleEvEntry where
  roleIdx : Nat
  items : List WRoleEvidence
  deriving BEq, DecidableEq, Repr

/-- Pure radix-indexed decoded `RoleTable` (zero `Std.HashSet`, zero `Array`,
O(1) `byAddr` & `byRole` lookups and O(R) duplicate-address check built in one pass). -/
structure WRoleTable where
  version : Nat
  bound : List WRoleBinding
  evidence : List WRoleEvEntry
  byAddr : AddrNatTrie := .empty
  byRole : IdxDigestTree := .empty
  hasDupAddr : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Balanced binary-tree chunks for `roleOfIdx?` (`0 .. 107`), keeping each
constant tiny (zero `O(N²)` `Nat`-literal `match_1` eliminator). -/
def roleOfIdx0 (i : Nat) : Role :=
  match Nat.blt i 7 with
  | true =>
    match Nat.blt i 4 with
    | true =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .nat | false => .natZero
      | false => match Nat.blt i 3 with | true => .natSucc | false => .natRec
    | false =>
      match Nat.blt i 6 with
      | true => match Nat.blt i 5 with | true => .bool | false => .boolFalse
      | false => .boolTrue
  | false =>
    match Nat.blt i 11 with
    | true =>
      match Nat.blt i 9 with
      | true => match Nat.blt i 8 with | true => .boolRec | false => .eq
      | false => match Nat.blt i 10 with | true => .eqRefl | false => .eqRec
    | false =>
      match Nat.blt i 13 with
      | true => match Nat.blt i 12 with | true => .punit | false => .punitUnit
      | false => .punitRec

def roleOfIdx1 (i : Nat) : Role :=
  match Nat.blt i 21 with
  | true =>
    match Nat.blt i 18 with
    | true =>
      match Nat.blt i 16 with
      | true => match Nat.blt i 15 with | true => .empty | false => .emptyRec
      | false => match Nat.blt i 17 with | true => .false | false => .falseRec
    | false =>
      match Nat.blt i 20 with
      | true => match Nat.blt i 19 with | true => .true | false => .trueIntro
      | false => .and
  | false =>
    match Nat.blt i 25 with
    | true =>
      match Nat.blt i 23 with
      | true => match Nat.blt i 22 with | true => .andIntro | false => .andRec
      | false => match Nat.blt i 24 with | true => .iff | false => .iffIntro
    | false =>
      match Nat.blt i 27 with
      | true => match Nat.blt i 26 with | true => .iffRec | false => .nonempty
      | false => .nonemptyIntro

def roleOfIdx2 (i : Nat) : Role :=
  match Nat.blt i 35 with
  | true =>
    match Nat.blt i 32 with
    | true =>
      match Nat.blt i 30 with
      | true => match Nat.blt i 29 with | true => .nonemptyRec | false => .list
      | false => match Nat.blt i 31 with | true => .listNil | false => .listCons
    | false =>
      match Nat.blt i 34 with
      | true => match Nat.blt i 33 with | true => .quot | false => .quotMk
      | false => .quotLift
  | false =>
    match Nat.blt i 39 with
    | true =>
      match Nat.blt i 37 with
      | true => match Nat.blt i 36 with | true => .quotInd | false => .quotSound
      | false => match Nat.blt i 38 with | true => .string | false => .stringOfList
    | false =>
      match Nat.blt i 41 with
      | true => match Nat.blt i 40 with | true => .char | false => .charOfNat
      | false => .natPred

def roleOfIdx3 (i : Nat) : Role :=
  match Nat.blt i 49 with
  | true =>
    match Nat.blt i 46 with
    | true =>
      match Nat.blt i 44 with
      | true => match Nat.blt i 43 with | true => .natAdd | false => .natSub
      | false => match Nat.blt i 45 with | true => .natMul | false => .natPow
    | false =>
      match Nat.blt i 48 with
      | true => match Nat.blt i 47 with | true => .natBeq | false => .natBle
      | false => .natDiv
  | false =>
    match Nat.blt i 53 with
    | true =>
      match Nat.blt i 51 with
      | true => match Nat.blt i 50 with | true => .natMod | false => .natGcd
      | false => match Nat.blt i 52 with | true => .natLand | false => .natLor
    | false =>
      match Nat.blt i 55 with
      | true => match Nat.blt i 54 with | true => .natXor | false => .natShiftLeft
      | false => .natShiftRight

def roleOfIdx4 (i : Nat) : Role :=
  match Nat.blt i 63 with
  | true =>
    match Nat.blt i 60 with
    | true =>
      match Nat.blt i 58 with
      | true => match Nat.blt i 57 with | true => .propext | false => .choice
      | false => match Nat.blt i 59 with | true => .sorryAx | false => .decidable
    | false =>
      match Nat.blt i 62 with
      | true => match Nat.blt i 61 with | true => .decidableIsTrue | false => .decidableIsFalse
      | false => .notProp
  | false =>
    match Nat.blt i 67 with
    | true =>
      match Nat.blt i 65 with
      | true => match Nat.blt i 64 with | true => .ofDecideEqTrue | false => .ofDecideEqFalse
      | false => match Nat.blt i 66 with | true => .decidableDecide | false => .natLe
    | false =>
      match Nat.blt i 69 with
      | true => match Nat.blt i 68 with | true => .natDecEq | false => .natDecLe
      | false => .natDecLt

def roleOfIdx5 (i : Nat) : Role :=
  match Nat.blt i 77 with
  | true =>
    match Nat.blt i 74 with
    | true =>
      match Nat.blt i 72 with
      | true => match Nat.blt i 71 with | true => .int | false => .intOfNat
      | false => match Nat.blt i 73 with | true => .intNegSucc | false => .intNegOfNat
    | false =>
      match Nat.blt i 76 with
      | true => match Nat.blt i 75 with | true => .intSubNatNat | false => .intNeg
      | false => .intAdd
  | false =>
    match Nat.blt i 81 with
    | true =>
      match Nat.blt i 79 with
      | true => match Nat.blt i 78 with | true => .intSub | false => .intMul
      | false => match Nat.blt i 80 with | true => .intNatAbs | false => .intEdiv
    | false =>
      match Nat.blt i 83 with
      | true => match Nat.blt i 82 with | true => .intEmod | false => .intPow
      | false => .bitVec

def roleOfIdx6 (i : Nat) : Role :=
  match Nat.blt i 91 with
  | true =>
    match Nat.blt i 88 with
    | true =>
      match Nat.blt i 86 with
      | true => match Nat.blt i 85 with | true => .bitVecOfNat | false => .bitVecToNat
      | false => match Nat.blt i 87 with | true => .bitVecUlt | false => .stringDecEq
    | false =>
      match Nat.blt i 90 with
      | true => match Nat.blt i 89 with | true => .byteArray | false => .byteArrayEmpty
      | false => .stringToByteArray
  | false =>
    match Nat.blt i 95 with
    | true =>
      match Nat.blt i 93 with
      | true => match Nat.blt i 92 with | true => .listAppend | false => .stringAppend
      | false => match Nat.blt i 94 with | true => .ifThenElse | false => .intLe
    | false =>
      match Nat.blt i 97 with
      | true => match Nat.blt i 96 with | true => .intDecEq | false => .intDecLe
      | false => .intDecLt

def roleOfIdx7 (i : Nat) : Role :=
  match Nat.blt i 103 with
  | true =>
    match Nat.blt i 101 with
    | true =>
      match Nat.blt i 99 with
      | true => .intBmod
      | false => match Nat.blt i 100 with | true => .intBdiv | false => .charUtf8Size
    | false => match Nat.blt i 102 with | true => .stringUtf8ByteSize | false => .stringBack
  | false =>
    match Nat.blt i 106 with
    | true =>
      match Nat.blt i 104 with
      | true => .trustCompiler
      | false => match Nat.blt i 105 with | true => .reduceBool | false => .reduceNat
    | false => match Nat.blt i 107 with | true => .ofReduceBool | false => .ofReduceNat

/-- O(log 108) = 7-comparison role lookup by index in `Ix.Kernel.Role.all` (`0 .. 107`). -/
def roleOfIdx? (i : Nat) : Option Role :=
  match Nat.blt i 108 with
  | false => none
  | true =>
    let r : Role :=
      match Nat.blt i 56 with
      | true =>
        match Nat.blt i 28 with
        | true => match Nat.blt i 14 with | true => roleOfIdx0 i | false => roleOfIdx1 i
        | false => match Nat.blt i 42 with | true => roleOfIdx2 i | false => roleOfIdx3 i
      | false =>
        match Nat.blt i 84 with
        | true => match Nat.blt i 70 with | true => roleOfIdx4 i | false => roleOfIdx5 i
        | false => match Nat.blt i 98 with | true => roleOfIdx6 i | false => roleOfIdx7 i
    some r

/-- Direct O(1) index of `r` in `Ix.Kernel.Role.all` (`0 .. 107`, zero list scan). -/
def roleIdx : Role → Nat
  | .nat => 0 | .natZero => 1 | .natSucc => 2 | .natRec => 3
  | .bool => 4 | .boolFalse => 5 | .boolTrue => 6 | .boolRec => 7
  | .eq => 8 | .eqRefl => 9 | .eqRec => 10
  | .punit => 11 | .punitUnit => 12 | .punitRec => 13
  | .empty => 14 | .emptyRec => 15 | .false => 16 | .falseRec => 17
  | .true => 18 | .trueIntro => 19
  | .and => 20 | .andIntro => 21 | .andRec => 22
  | .iff => 23 | .iffIntro => 24 | .iffRec => 25
  | .nonempty => 26 | .nonemptyIntro => 27 | .nonemptyRec => 28
  | .list => 29 | .listNil => 30 | .listCons => 31
  | .quot => 32 | .quotMk => 33 | .quotLift => 34 | .quotInd => 35 | .quotSound => 36
  | .string => 37 | .stringOfList => 38 | .char => 39 | .charOfNat => 40
  | .natPred => 41 | .natAdd => 42 | .natSub => 43 | .natMul => 44
  | .natPow => 45 | .natBeq => 46 | .natBle => 47
  | .natDiv => 48 | .natMod => 49 | .natGcd => 50
  | .natLand => 51 | .natLor => 52 | .natXor => 53
  | .natShiftLeft => 54 | .natShiftRight => 55
  | .propext => 56 | .choice => 57 | .sorryAx => 58
  | .decidable => 59 | .decidableIsTrue => 60 | .decidableIsFalse => 61
  | .notProp => 62 | .ofDecideEqTrue => 63 | .ofDecideEqFalse => 64
  | .decidableDecide => 65 | .natLe => 66
  | .natDecEq => 67 | .natDecLe => 68 | .natDecLt => 69
  | .int => 70 | .intOfNat => 71 | .intNegSucc => 72
  | .intNegOfNat => 73 | .intSubNatNat => 74 | .intNeg => 75
  | .intAdd => 76 | .intSub => 77 | .intMul => 78
  | .intNatAbs => 79 | .intEdiv => 80 | .intEmod => 81 | .intPow => 82
  | .bitVec => 83 | .bitVecOfNat => 84 | .bitVecToNat => 85 | .bitVecUlt => 86
  | .stringDecEq => 87 | .byteArray => 88 | .byteArrayEmpty => 89
  | .stringToByteArray => 90 | .listAppend => 91 | .stringAppend => 92
  | .ifThenElse => 93 | .intLe => 94
  | .intDecEq => 95 | .intDecLe => 96 | .intDecLt => 97
  | .intBmod => 98 | .intBdiv => 99
  | .charUtf8Size => 100 | .stringUtf8ByteSize => 101 | .stringBack => 102
  | .trustCompiler => 103 | .reduceBool => 104 | .reduceNat => 105
  | .ofReduceBool => 106 | .ofReduceNat => 107

/-- Check strictly ascending role indices `< 108` over `List WRoleBinding`. -/
def strictAscBindings (minNext : Nat) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    Nat.ble minNext b.roleIdx && Nat.blt b.roleIdx 108 && strictAscBindings (Nat.succ b.roleIdx) rest

/-- Check strictly ascending role indices `< 108` over `List WRoleEvEntry`. -/
def strictAscEvEntries (minNext : Nat) : List WRoleEvEntry → Bool
  | [] => true
  | e :: rest =>
    Nat.ble minNext e.roleIdx && Nat.blt e.roleIdx 108 && strictAscEvEntries (Nat.succ e.roleIdx) rest

/-- Structural membership in `List Nat` (zero `BEq` closures). -/
def natInList (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => if Nat.beq h x then true else natInList x t

def bindingAddrs : List WRoleBinding → List DigestWords
  | [] => []
  | b :: rest => b.addr :: bindingAddrs rest

def buildBoundRoleSet (acc : IdxBoolTree) : List WRoleBinding → IdxBoolTree
  | [] => acc
  | b :: rest => buildBoundRoleSet (idxBoolInsert acc b.roleIdx) rest

def buildEvRoleSet (acc : IdxBoolTree) : List WRoleEvEntry → IdxBoolTree
  | [] => acc
  | e :: rest => buildEvRoleSet (idxBoolInsert acc e.roleIdx) rest

def allRoleIdxsInTree (boundSet : IdxBoolTree) : List Role → Bool
  | [] => true
  | r :: rest => idxBoolLookup boundSet (roleIdx r) && allRoleIdxsInTree boundSet rest

structure ParseRoleBindings where
  ok : Bool
  vals : List WRoleBinding
  byAddr : AddrNatTrie
  byRole : IdxDigestTree
  hasDupAddr : Bool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def revRoleBindingsAux : List WRoleBinding → List WRoleBinding → List WRoleBinding
  | [], acc => acc
  | b :: rest, acc => revRoleBindingsAux rest (b :: acc)

def parseRoleBindingsAux (accRev : List WRoleBinding) (byAddr : AddrNatTrie)
    (byRole : IdxDigestTree) (hasDup : Bool) : Nat → ByteList → ParseRoleBindings
  | 0, s =>
    { ok := true, vals := revRoleBindingsAux accRev [], byAddr := byAddr, byRole := byRole,
      hasDupAddr := hasDup, rest := s }
  | n + 1, s =>
    let fail : ParseRoleBindings :=
      { ok := false, vals := [], byAddr := .empty, byRole := .empty, hasDupAddr := false, rest := s }
    let pR := parseU8 s
    match pR.ok && Nat.blt pR.val 108 with
    | false => fail
    | true =>
      let pA := parseAddrWords pR.rest
      match pA.ok with
      | false => fail
      | true =>
        let dupNow := hasDup || !Nat.beq (addrNatLookup byAddr pA.addr) 0
        let byAddr' := addrNatInsert byAddr pA.addr (Nat.succ pR.val)
        let byRole' := idxDigestInsert byRole pR.val pA.addr
        let item : WRoleBinding := { roleIdx := pR.val, addr := pA.addr }
        parseRoleBindingsAux (item :: accRev) byAddr' byRole' dupNow n pA.rest

def parseRoleBindings (n : Nat) (s : ByteList) : ParseRoleBindings :=
  parseRoleBindingsAux [] .empty .empty false n s

structure ParseRoleEvItems where
  ok : Bool
  vals : List WRoleEvidence
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvItems : Nat → ByteList → ParseRoleEvItems
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pTag := parseU8 s
    match pTag.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      match pTag.val with
      | 0 =>
        let pRest := parseRoleEvItems n pTag.rest
        match pRest.ok with
        | true => { ok := true, vals := .defeq :: pRest.vals, rest := pRest.rest }
        | false => { ok := false, vals := [], rest := s }
      | 1 =>
        let pA := parseAddrWords pTag.rest
        match pA.ok with
        | false => { ok := false, vals := [], rest := s }
        | true =>
          let pRest := parseRoleEvItems n pA.rest
          match pRest.ok with
          | true => { ok := true, vals := .proof pA.addr :: pRest.vals, rest := pRest.rest }
          | false => { ok := false, vals := [], rest := s }
      | _ => { ok := false, vals := [], rest := s }

structure ParseRoleEvEntries where
  ok : Bool
  vals : List WRoleEvEntry
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvEntries : Nat → ByteList → ParseRoleEvEntries
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pR := parseU8 s
    match pR.ok && Nat.blt pR.val 108 with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pK := parseU8 pR.rest
      match pK.ok with
      | false => { ok := false, vals := [], rest := s }
      | true =>
        let pItems := parseRoleEvItems pK.val pK.rest
        match pItems.ok with
        | false => { ok := false, vals := [], rest := s }
        | true =>
          let pRest := parseRoleEvEntries n pItems.rest
          match pRest.ok with
          | true =>
            { ok := true, vals := { roleIdx := pR.val, items := pItems.vals } :: pRest.vals, rest := pRest.rest }
          | false => { ok := false, vals := [], rest := s }

/-- Canonical first-order decoder of the `0xE8 0x03` role-table binding section
(`IxCK/Kernel/Ixon/RoleTable.lean:181-194`), rejecting trailing bytes and
non-ascending role indices while populating radix indices `byAddr` & `byRole` in one pass. -/
def parseWRoleTableExact (bs : ByteList) : Option WRoleTable :=
  match bs with
  | .cons b0 (.cons b1 (.cons ver (.cons n rest0))) =>
    match Nat.beq b0 0xE8 && Nat.beq b1 0x03 with
    | false => none
    | true =>
      let pBound := parseRoleBindings n rest0
      match pBound.ok with
      | false => none
      | true =>
        match pBound.rest with
        | .cons m rest1 =>
          let pEv := parseRoleEvEntries m rest1
          match pEv.ok with
          | false => none
          | true =>
            match pEv.rest with
            | .nil =>
              match strictAscBindings 0 pBound.vals && strictAscEvEntries 0 pEv.vals with
              | true =>
                some {
                  version := ver, bound := pBound.vals, evidence := pEv.vals,
                  byAddr := pBound.byAddr, byRole := pBound.byRole,
                  hasDupAddr := pBound.hasDupAddr
                }
              | false => none
            | .cons _ _ => none
        | .nil => none
  | _ => none

/-- Look up the bound flat 8-word address for role index `rIdx` in `O(1)` (`≤ 4` steps). -/
def lookupBoundAddr (t : WRoleTable) (rIdx : Nat) : Option DigestWords :=
  idxDigestLookup t.byRole rIdx

/-- Look up the `Role` bound to a flat 8-word address `a` in `O(1)` (`≤ 6` steps). -/
def lookupRoleByAddr (t : WRoleTable) (a : DigestWords) : Option Role :=
  match addrNatLookup t.byAddr a with
  | 0 => none
  | idx + 1 => roleOfIdx? idx

/-- Check whether one `WRoleEvidence` is allowed by `Spec.evidenceAllowed`'s entry. -/
def wEvidenceAllowedBy (ev : WRoleEvidence) (allowed : Option Bool) : Bool :=
  match allowed with
  | none => true
  | some b =>
    match ev with
    | .defeq => b
    | .proof _ => !b

def wEvidenceMatchesAllowed (evs : List WRoleEvidence) (ks : List (Option Bool)) : Bool :=
  match evs with
  | [] =>
    match ks with
    | [] => true
    | _ :: _ => false
  | e :: es =>
    match ks with
    | [] => false
    | k :: ks' => wEvidenceAllowedBy e k && wEvidenceMatchesAllowed es ks'

def checkBindingsClosure (boundSet : IdxBoolTree) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      allRoleIdxsInTree boundSet r.block &&
      allRoleIdxsInTree boundSet r.deps &&
      checkBindingsClosure boundSet rest

def checkEvEntriesValid (boundSet : IdxBoolTree) : List WRoleEvEntry → Bool
  | [] => true
  | entry :: rest =>
    idxBoolLookup boundSet entry.roleIdx &&
    match roleOfIdx? entry.roleIdx with
    | none => false
    | some r =>
      let kinds := Role.evidenceAllowedFO r
      !kinds.isEmpty && wEvidenceMatchesAllowed entry.items kinds &&
      checkEvEntriesValid boundSet rest

def checkBindingsHaveEv (evSet : IdxBoolTree) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      ((Role.evidenceAllowedFO r).isEmpty || idxBoolLookup evSet b.roleIdx) &&
      checkBindingsHaveEv evSet rest

/-- Pure radix-indexed `RoleTable.check` (zero `Std.HashSet`, zero $O(R^2)$ `nodupByteLists`,
exact mirror of `IxCK/Kernel/Ixon/RoleTable.lean:486-511`):
* `t.version == Ix.Kernel.specVersion` (`4`);
* strictly ascending distinct role indices `< 108`;
* injective addresses (`!t.hasDupAddr`, checked via `AddrNatTrie` in O(R));
* closure under `Role.block` and `Role.deps` (via `IdxBoolTree`);
* evidence entries exactly match the bound roles whose `Role.spec` has
  equations (`Spec.evidenceAllowed`). -/
def checkWRoleTable (t : WRoleTable) : Bool :=
  let boundSet := buildBoundRoleSet .empty t.bound
  let evSet := buildEvRoleSet .empty t.evidence
  Nat.beq t.version Ix.Kernel.specVersion &&
  strictAscBindings 0 t.bound &&
  strictAscEvEntries 0 t.evidence &&
  !t.hasDupAddr &&
  checkBindingsClosure boundSet t.bound &&
  checkEvEntriesValid boundSet t.evidence &&
  checkBindingsHaveEv evSet t.bound

/-- Exact 32-byte `IxVM` role-specification digest (`KernelRoleSpec.lean:25`). -/
def specDigestBytes : ByteList :=
  .cons 124 (.cons 137 (.cons 75 (.cons 130 (.cons 182 (.cons 185 (.cons 131 (.cons 200
  (.cons 17 (.cons 155 (.cons 228 (.cons 250 (.cons 112 (.cons 242 (.cons 86 (.cons 223
  (.cons 44 (.cons 118 (.cons 202 (.cons 139 (.cons 203 (.cons 208 (.cons 15 (.cons 211
  (.cons 39 (.cons 86 (.cons 197 (.cons 36 (.cons 97 (.cons 141 (.cons 222 (.cons 162 .nil)))))))))))))))))))))))))))))))

/-! ## Section 6: Pure `AssumptionTree` Merkle Decoder & Verifier (`KernelClaim.lean:346-398`) -/

/-- Zero 32-byte digest for padding nodes in an `AssumptionTree`. -/
def zeroAddr32 : ByteList :=
  .cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))))))))))))))))))))))))))))))

/-- Monomorphic parse result for an `AssumptionTree` subtree (flat 8-word `DigestWords`). -/
structure ParseATreeWords where
  ok : Bool
  rootHash : DigestWords
  leaves : DigestWordsList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for an `AssumptionTree` subtree (`ByteList` host twin). -/
structure ParseATree where
  ok : Bool
  rootHash : ByteList
  leaves : ByteListList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- First-order structurally recursive `AssumptionTree` Merkle body parser
parameterized by a pure 32-byte hash function `hashFn`.
* tag `0`: leaf `addr32`, hash = `hashFn (0x00 :: addr32)`, leaves = `[addr32]`.
* tag `1`: padding, hash = `[0; 32]`, leaves = `[]`.
* tag `2`: internal node, hash = `hashFn (0x01 :: lh ++ rh)`, leaves = `ll ++ rl`. -/
def parseATreeBodyFuel (hashFn : ByteList → ByteList) : Nat → ByteList → ParseATree
  | 0, s => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let pTag := parseU8 s
    if !pTag.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
    else if pTag.val == 0 then
      let pA := parseAddrBytes pTag.rest
      if !pA.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
      else
        let h := hashFn (.cons 0 pA.addrBytes)
        { ok := true, rootHash := h, leaves := .cons pA.addrBytes .nil, rest := pA.rest }
    else if pTag.val == 1 then
      { ok := true, rootHash := zeroAddr32, leaves := .nil, rest := pTag.rest }
    else if pTag.val == 2 then
      let pL := parseATreeBodyFuel hashFn fuel pTag.rest
      if !pL.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
      else
        let pR := parseATreeBodyFuel hashFn fuel pL.rest
        if !pR.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
        else
          let h := hashFn (.cons 1 (byteListAppend pL.rootHash pR.rootHash))
          { ok := true, rootHash := h, leaves := byteListListAppend pL.leaves pR.leaves, rest := pR.rest }
    else
      { ok := false, rootHash := .nil, leaves := .nil, rest := s }

/-- Verify an `AssumptionTree` blob (`0xE2` leading TagN byte, exact EOF,
recomputed Merkle root == `expectedRoot`), returning its leaf list. -/
def verifyAssumptionTreeWith (hashFn : ByteList → ByteList)
    (expectedRoot rawBytes : ByteList) : Option ByteListList :=
  match rawBytes with
  | .cons tag rest =>
    if tag != 226 then none
    else
      let fuel := wireParseFuel
      let p := parseATreeBodyFuel hashFn fuel rest
      if !p.ok then none
      else
        match p.rest with
        | .nil =>
          if byteListEq p.rootHash expectedRoot then some p.leaves else none
        | .cons _ _ => none
  | .nil => none

/-! ## Section 7: Pure First-Order `WConstant → Ix.Kernel` Lowering -/

/-- Convert a decoded `WUniv` directly to an `Ix.Kernel.Level`. -/
def wUnivToLevel : WUniv → Ix.Kernel.Level
  | .zero => .zero
  | .succ u => .succ (wUnivToLevel u)
  | .max a b => .max (wUnivToLevel a) (wUnivToLevel b)
  | .imax a b => .imax (wUnivToLevel a) (wUnivToLevel b)
  | .var idx => .param idx

/-- Monomorphic result of decoding a canonical arbitrary-precision `Nat` literal blob
(isolated from polymorphic `Option Nat` so `BigNat` taint never escapes into `Option.some.0`). -/
inductive NatBlobRes where
  | fail
  | ok (n : Nat)
  deriving BEq, DecidableEq, Repr

/-- Decode a canonical little-endian natural-number literal blob (`Ix.Kernel.Reader.canonicalNatural`:
non-empty, and no trailing zero byte unless the blob is `[0]`). -/
def decodeNatBlobResAux (mult acc : Nat) : ByteList → NatBlobRes
  | .nil => .fail
  | .cons b rest =>
    match rest with
    | .nil =>
      if Nat.beq b 0 && Nat.blt 1 mult then .fail
      else .ok (acc + b * mult)
    | .cons _ _ =>
      decodeNatBlobResAux (mult * 256) (acc + b * mult) rest

/-- Decode a canonical natural-number literal blob to monomorphic `NatBlobRes`. -/
def canonicalNatBlobRes (bs : ByteList) : NatBlobRes :=
  decodeNatBlobResAux 1 0 bs

/-- Decode a canonical natural-number literal blob to `Option Nat` (host/guard helper). -/
def canonicalNatBlob? (bs : ByteList) : Option Nat :=
  match canonicalNatBlobRes bs with
  | .ok n => some n
  | .fail => none

/-- Decode a UTF-8 byte list into a `String` for `.lit (.strVal s)`. -/
def decodeStringBlob? (bs : ByteList) : Option String :=
  String.fromUTF8? (byteArrayOfByteList bs)

/-- Positional level parameter list `[0, 1, ..., n - 1]`. -/
def levelParamsRangeAux (i : Nat) : Nat → List LevelParam
  | 0 => []
  | n + 1 => i :: levelParamsRangeAux (i + 1) n

def levelParamsRange (n : Nat) : List LevelParam :=
  levelParamsRangeAux 0 n

/-- Authenticated literal blob entry shared between `IxonWire` and `ClaimVerify`. -/
structure BlobEntry where
  addr : DigestWords
  bytes : ByteList
  deriving BEq, DecidableEq, Repr

def nthWExpr? : List WExpr → Nat → Option WExpr
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, n + 1 => nthWExpr? es n

def nthDigestWords? : List DigestWords → Nat → Option DigestWords
  | [], _ => none
  | d :: _, 0 => some d
  | _ :: ds, n + 1 => nthDigestWords? ds n

def mapWUnivs : List WUniv → List Ix.Kernel.Level
  | [] => []
  | u :: rest => wUnivToLevel u :: mapWUnivs rest

/-- Resolve a `NatList` of universe-table indices via `IdxLevelTree` (`O(log_4 U)` per index). -/
def resolveUnivIdxsTree (univsTree : IdxLevelTree) : NatList → Option (List Ix.Kernel.Level)
  | .nil => some []
  | .cons idx rest =>
    match idxLevelLookup univsTree idx with
    | none => none
    | some u =>
      match resolveUnivIdxsTree univsTree rest with
      | some us => some (u :: us)
      | none => none

/-- Convert a flat 8-word `DigestWords` into an `Ix.Kernel.Key .anon`, renaming any address
bound in `roleTable` to its `roleKey` (`O(1)` `AddrNatTrie` lookup). -/
def keyOfAddr (roleTable : WRoleTable) (addr : DigestWords) : Key .anon :=
  match lookupRoleByAddr roleTable addr with
  | some r => roleKey r
  | none => .id (addressOfDigestWords addr)

def mapRefKeys (roleTable : WRoleTable) : List DigestWords → List (Key .anon)
  | [] => []
  | a :: rest => keyOfAddr roleTable a :: mapRefKeys roleTable rest

/-- Convert a flat 8-word `DigestWords` into an `Ix.Kernel.Key .anon`, checking
channel-7 model overrides (`modelKeys`) first and then `roleTable`. -/
def keyOfAddrWith (roleTable : WRoleTable) (modelKeys : AddrModelTrie)
    (addr : DigestWords) : Key .anon :=
  match addrModelLookup modelKeys addr with
  | some entry => entry.key
  | none => keyOfAddr roleTable addr

/-- Build `IdxKeyTree` directly from `c.refs : List DigestWords` in one pass. -/
def buildRefKeysTreeAux (rt : WRoleTable) (idx : Nat) (acc : IdxKeyTree) :
    List DigestWords → IdxKeyTree
  | [] => acc
  | a :: rest => buildRefKeysTreeAux rt (Nat.succ idx) (idxKeyInsert acc idx (keyOfAddr rt a)) rest

def buildRefKeysTree (rt : WRoleTable) (refs : List DigestWords) : IdxKeyTree :=
  buildRefKeysTreeAux rt 0 .empty refs

/-- Build `IdxKeyTree` from `c.refs` with optional channel-7 model key overrides. -/
def buildRefKeysTreeWithAux (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (idx : Nat) (acc : IdxKeyTree) : List DigestWords → IdxKeyTree
  | [] => acc
  | a :: rest =>
    buildRefKeysTreeWithAux rt modelKeys (Nat.succ idx)
      (idxKeyInsert acc idx (keyOfAddrWith rt modelKeys a)) rest

def buildRefKeysTreeWith (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (refs : List DigestWords) : IdxKeyTree :=
  match modelKeys with
  | .empty => buildRefKeysTree rt refs
  | .leaf .. | .branch .. | .bucket .. => buildRefKeysTreeWithAux rt modelKeys 0 .empty refs

/-- Read-only constant conversion tables packed into one struct (boxed to 1 pointer
column by `&D<d>` instead of threading 5 separate table arguments across every AST step). -/
structure ConvCtx where
  refsTree : IdxDigestTree
  refKeysTree : IdxKeyTree
  recurKeysTree : IdxKeyTree
  univsTree : IdxLevelTree
  blobs : BlobTrie
  deriving BEq, DecidableEq, Inhabited

/-- Result of converting one `WExpr` while tracking whether it contains any `.lam`/`.all` binder
(directly or through `.share`). -/
structure ConvExprRes where
  ok : Bool
  expr : Ix.Kernel.Expr .anon
  hasBinder : Bool
  deriving BEq, DecidableEq

/-- Out-of-line helper converting a `.nat bIdx` literal node (isolates `NatBlobRes` / `BigNat`
columns out of hot `wExprToKernelExprConvFuel` and `annotateWExprWithBindersFuel`). -/
def convNatLitRes (ctx : ConvCtx) (bIdx : Nat) : ConvExprRes :=
  let fail : ConvExprRes := { ok := false, expr := .bvar 0, hasBinder := false }
  match idxDigestLookup ctx.refsTree bIdx with
  | none => fail
  | some a =>
    match blobTrieLookup ctx.blobs a with
    | none => fail
    | some bs =>
      match canonicalNatBlobRes bs with
      | .ok n => { ok := true, expr := .lit (.natVal n), hasBinder := false }
      | .fail => fail

/-- Out-of-line helper converting a `.str bIdx` literal node (isolates `decodeStringBlob?`
columns out of hot `wExprToKernelExprConvFuel` and `annotateWExprWithBindersFuel`). -/
def convStrLitRes (ctx : ConvCtx) (bIdx : Nat) : ConvExprRes :=
  let fail : ConvExprRes := { ok := false, expr := .bvar 0, hasBinder := false }
  match idxDigestLookup ctx.refsTree bIdx with
  | none => fail
  | some a =>
    match blobTrieLookup ctx.blobs a with
    | none => fail
    | some bs =>
      match decodeStringBlob? bs with
      | some s => { ok := true, expr := .lit (.strVal s), hasBinder := false }
      | none => fail

/-- Pure first-order conversion of a `WExpr` to `Ix.Kernel.Expr .anon` against
pre-converted bottom-up `shareTree : IdxExprTree` (`O(log_4 S)` lookup per `.share i` —
eliminates exponential DAG re-expansion!) and packed read-only `ctx : ConvCtx`
(zero closures, zero linear table scans). -/
def wExprToKernelExprTreeFuel
    (shareTree : IdxExprTree)
    (ctx : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .sort uIdx =>
      match idxLevelLookup ctx.univsTree uIdx with
      | some u => some (.sort u)
      | none => none
    | .var i => some (.bvar i)
    | .ref rIdx us =>
      match idxKeyLookup ctx.refKeysTree rIdx with
      | none => none
      | some k =>
        match resolveUnivIdxsTree ctx.univsTree us with
        | some ls => some (.const k ls)
        | none => none
    | .recur rIdx us =>
      match idxKeyLookup ctx.recurKeysTree rIdx with
      | none => none
      | some k =>
        match resolveUnivIdxsTree ctx.univsTree us with
        | some ls => some (.const k ls)
        | none => none
    | .prj tyIdx fIdx val =>
      match idxKeyLookup ctx.refKeysTree tyIdx with
      | none => none
      | some k =>
        match wExprToKernelExprTreeFuel shareTree ctx fuel val with
        | some v => some (.proj k fIdx v)
        | none => none
    | .nat bIdx =>
      let r := convNatLitRes ctx bIdx
      match r.ok with
      | true => some r.expr
      | false => none
    | .str bIdx =>
      let r := convStrLitRes ctx bIdx
      match r.ok with
      | true => some r.expr
      | false => none
    | .app f a =>
      match wExprToKernelExprTreeFuel shareTree ctx fuel f with
      | none => none
      | some kf =>
        match wExprToKernelExprTreeFuel shareTree ctx fuel a with
        | some ka => some (.app kf ka)
        | none => none
    | .lam ty body =>
      match wExprToKernelExprTreeFuel shareTree ctx fuel ty with
      | none => none
      | some kt =>
        match wExprToKernelExprTreeFuel shareTree ctx fuel body with
        | some kb => some (.lam kt kb BinderMeta.leanNever)
        | none => none
    | .all ty body =>
      match wExprToKernelExprTreeFuel shareTree ctx fuel ty with
      | none => none
      | some kt =>
        match wExprToKernelExprTreeFuel shareTree ctx fuel body with
        | some kb => some (.forallE kt kb BinderMeta.leanNever)
        | none => none
    | .letE nonDep _ ty val body =>
      match wExprToKernelExprTreeFuel shareTree ctx fuel ty with
      | none => none
      | some kt =>
        match wExprToKernelExprTreeFuel shareTree ctx fuel val with
        | none => none
        | some kv =>
          match wExprToKernelExprTreeFuel shareTree ctx fuel body with
          | some kb => some (.letE kt kv kb { nonDep })
          | none => none
    | .share idx => idxExprLookup shareTree idx

/-- Syntactic depth fuel (`2^40 ≥ 2^39`, `< 2^56`) for `WExpr → Expr` conversion (enables exact `FuelErase`). -/
def wExprDepthFuel : Nat := 1099511627776

/-- Convert `c.sharing` ONCE bottom-up in forward index order `0, 1, ..., S-1` into an
`IdxExprTree` (preserving DAG sharing and matching `IxCK/Kernel/Ixon/Reader.lean:724`:
a sharing entry that fails leaves its slot empty and fails only if referenced). -/
def buildSharingTreeAux
    (ctx : ConvCtx)
    (idx : Nat) (acc : IdxExprTree) : List WExpr → IdxExprTree
  | [] => acc
  | se :: rest =>
    let nextAcc :=
      match wExprToKernelExprTreeFuel acc ctx wExprDepthFuel se with
      | some ke => idxExprInsert acc idx ke
      | none => acc
    buildSharingTreeAux ctx (Nat.succ idx) nextAcc rest

def buildSharingTree
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (sharing : List WExpr) : IdxExprTree :=
  match sharing with
  | [] => .empty
  | _ :: _ => buildSharingTreeAux { refsTree, refKeysTree, recurKeysTree, univsTree, blobs } 0 .empty sharing

/-! ### Ixon v5 `BinderBlock` Pre-Annotation (`PropWhen` Attachment, Item 3.4) -/

/-- Bottom-up sharing tables built once per `WConstant` for DAG-preserving conversion
plus O(log_4 S) binder-block pre-annotation. -/
structure ShareTables where
  exprTree : IdxExprTree
  rawTree : IdxWExprTree
  hasBinderTree : IdxBoolTree
  deriving BEq, DecidableEq, Inhabited

/-- Read-only binder-annotation context packed into one struct (boxed to 1 pointer
column by `&D<d>` instead of threading 9 read-only arguments across every AST step). -/
structure AnnotCtx where
  st : ShareTables
  conv : ConvCtx
  blocks : List WBinderBlock
  remapLarge : Bool
  indLvls : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Convert `WExpr` to `Ix.Kernel.Expr .anon` while tracking `hasBinder` bottom-up
against packed read-only `st : ShareTables` and `ctx : ConvCtx`. -/
def wExprToKernelExprConvFuel
    (st : ShareTables)
    (ctx : ConvCtx) :
    Nat → WExpr → ConvExprRes
  | 0, _ => { ok := false, expr := .bvar 0, hasBinder := false }
  | fuel + 1, e =>
    let fail : ConvExprRes := { ok := false, expr := .bvar 0, hasBinder := false }
    match e with
    | .sort uIdx =>
      match idxLevelLookup ctx.univsTree uIdx with
      | some u => { ok := true, expr := .sort u, hasBinder := false }
      | none => fail
    | .var i => { ok := true, expr := .bvar i, hasBinder := false }
    | .ref rIdx us =>
      match idxKeyLookup ctx.refKeysTree rIdx with
      | none => fail
      | some k =>
        match resolveUnivIdxsTree ctx.univsTree us with
        | some ls => { ok := true, expr := .const k ls, hasBinder := false }
        | none => fail
    | .recur rIdx us =>
      match idxKeyLookup ctx.recurKeysTree rIdx with
      | none => fail
      | some k =>
        match resolveUnivIdxsTree ctx.univsTree us with
        | some ls => { ok := true, expr := .const k ls, hasBinder := false }
        | none => fail
    | .prj tyIdx fIdx val =>
      match idxKeyLookup ctx.refKeysTree tyIdx with
      | none => fail
      | some k =>
        let pv := wExprToKernelExprConvFuel st ctx fuel val
        match pv.ok with
        | false => fail
        | true => { ok := true, expr := .proj k fIdx pv.expr, hasBinder := pv.hasBinder }
    | .nat bIdx => convNatLitRes ctx bIdx
    | .str bIdx => convStrLitRes ctx bIdx
    | .app f a =>
      let pf := wExprToKernelExprConvFuel st ctx fuel f
      match pf.ok with
      | false => fail
      | true =>
        let pa := wExprToKernelExprConvFuel st ctx fuel a
        match pa.ok with
        | false => fail
        | true => { ok := true, expr := .app pf.expr pa.expr, hasBinder := pf.hasBinder || pa.hasBinder }
    | .lam ty body =>
      let pt := wExprToKernelExprConvFuel st ctx fuel ty
      match pt.ok with
      | false => fail
      | true =>
        let pb := wExprToKernelExprConvFuel st ctx fuel body
        match pb.ok with
        | false => fail
        | true => { ok := true, expr := .lam pt.expr pb.expr BinderMeta.leanNever, hasBinder := true }
    | .all ty body =>
      let pt := wExprToKernelExprConvFuel st ctx fuel ty
      match pt.ok with
      | false => fail
      | true =>
        let pb := wExprToKernelExprConvFuel st ctx fuel body
        match pb.ok with
        | false => fail
        | true => { ok := true, expr := .forallE pt.expr pb.expr BinderMeta.leanNever, hasBinder := true }
    | .letE nonDep _ ty val body =>
      let pt := wExprToKernelExprConvFuel st ctx fuel ty
      match pt.ok with
      | false => fail
      | true =>
        let pv := wExprToKernelExprConvFuel st ctx fuel val
        match pv.ok with
        | false => fail
        | true =>
          let pb := wExprToKernelExprConvFuel st ctx fuel body
          match pb.ok with
          | false => fail
          | true =>
            { ok := true, expr := .letE pt.expr pv.expr pb.expr { nonDep },
              hasBinder := pt.hasBinder || pv.hasBinder || pb.hasBinder }
    | .share idx =>
      match idxExprLookup st.exprTree idx with
      | none => fail
      | some ke => { ok := true, expr := ke, hasBinder := idxBoolLookup st.hasBinderTree idx }

/-- Build `ShareTables` once bottom-up over `c.sharing` (`0 .. S - 1`). -/
def buildShareTablesAux
    (ctx : ConvCtx)
    (idx : Nat) (acc : ShareTables) : List WExpr → ShareTables
  | [] => acc
  | se :: rest =>
    let res := wExprToKernelExprConvFuel acc ctx wExprDepthFuel se
    let nextAcc : ShareTables :=
      match res.ok with
      | false => acc
      | true =>
        let exprT := idxExprInsert acc.exprTree idx res.expr
        match res.hasBinder with
        | false => { acc with exprTree := exprT }
        | true =>
          { exprTree := exprT,
            rawTree := idxWExprInsert acc.rawTree idx se,
            hasBinderTree := idxBoolInsert acc.hasBinderTree idx }
    buildShareTablesAux ctx (Nat.succ idx) nextAcc rest

def buildShareTables
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (sharing : List WExpr) : ShareTables :=
  match sharing with
  | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
  | _ :: _ =>
    buildShareTablesAux { refsTree, refKeysTree, recurKeysTree, univsTree, blobs } 0
      { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty } sharing

/-- Lookup a `WBinderBlock` by `(shared, index, variant)` (first-order, zero `BEq` dict or `.match_1`). -/
def lookupBinderBlock (shared : Bool) (index variant : Nat) :
    List WBinderBlock → Option (List WBinderNode)
  | [] => none
  | b :: rest =>
    let sharedEq := match b.shared with
      | true => shared
      | false => !shared
    match sharedEq && Nat.beq b.index index && Nat.beq b.variant variant with
    | true => some b.nodes
    | false => lookupBinderBlock shared index variant rest

/-- Remap positional Ixon universe variables of a large-eliminator recursor or model
(`0 ↦ indLvls`, `k + 1 ↦ k`). -/
def remapLargeElimLevelIxon (indLvls : Nat) : Ix.Kernel.Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ u => .succ (remapLargeElimLevelIxon indLvls u)
  | .max a b => .max (remapLargeElimLevelIxon indLvls a) (remapLargeElimLevelIxon indLvls b)
  | .imax a b => .imax (remapLargeElimLevelIxon indLvls a) (remapLargeElimLevelIxon indLvls b)
  | .param 0 => .param indLvls
  | .param (k + 1) => .param k

def mapWUnivsLargeIxon (indLvls : Nat) : List WUniv → List Ix.Kernel.Level
  | [] => []
  | u :: rest => remapLargeElimLevelIxon indLvls (wUnivToLevel u) :: mapWUnivsLargeIxon indLvls rest

def remapLargeParamNatList (indLvls : Nat) : NatList → List LevelParam
  | .nil => []
  | .cons p rest =>
    let p' := match p with
      | 0 => indLvls
      | k + 1 => k
    p' :: remapLargeParamNatList indLvls rest

/-- Decode one `WBinderNode` into a pre-annotated `Ix.Kernel.BinderMeta`
(`IxVM/IxVM/Source/Convert.lean:357-370`); returns `none` for `.undecided`/`.share`.
When `remapLarge = true`, remaps positional Ixon params `0 ↦ indLvls, k+1 ↦ k`. -/
def wBinderNodeToMetaWith? (remapLarge : Bool) (indLvls : Nat) : WBinderNode → Option BinderMeta
  | .never _ => some BinderMeta.leanNever
  | .zero _ => some BinderMeta.leanAlways
  | .ifAllZero ps _ =>
    let lps := match remapLarge with
      | false => natListToList ps
      | true => remapLargeParamNatList indLvls ps
    some { pw := PropWhen.ifAllZero lps }
  | .share _ => none
  | .undecided _ => none

def wBinderNodeToMeta? (n : WBinderNode) : Option BinderMeta :=
  wBinderNodeToMetaWith? false 0 n

/-- Result of pre-order `BinderBlock` annotation of a `WExpr`. -/
structure AnnotExprRes where
  ok : Bool
  expr : Ix.Kernel.Expr .anon
  restNodes : List WBinderNode
  deriving BEq, DecidableEq

/-- Pre-order `BinderBlock` attachment (`IxVM/IxVM/Source/Convert.lean:388-494`):
consumes 1 `WBinderNode` per `.lam`/`.all` and 1 `.share variant` per binder-bearing `.share`,
reusing pre-converted `actx.st.exprTree` in O(log_4 S) for every binder-free `.share` against
one packed `actx : AnnotCtx` (boxed to 1 pointer column by `&D<d>`). -/
def annotateWExprWithBindersFuel
    (actx : AnnotCtx) :
    Nat → WExpr → List WBinderNode → AnnotExprRes
  | 0, _, nodes => { ok := false, expr := .bvar 0, restNodes := nodes }
  | fuel + 1, e, nodes =>
    let fail : AnnotExprRes := { ok := false, expr := .bvar 0, restNodes := nodes }
    match e with
    | .sort uIdx =>
      match idxLevelLookup actx.conv.univsTree uIdx with
      | some u => { ok := true, expr := .sort u, restNodes := nodes }
      | none => fail
    | .var i => { ok := true, expr := .bvar i, restNodes := nodes }
    | .ref rIdx us =>
      let conv := actx.conv
      match idxKeyLookup conv.refKeysTree rIdx with
      | none => fail
      | some k =>
        match resolveUnivIdxsTree conv.univsTree us with
        | some ls => { ok := true, expr := .const k ls, restNodes := nodes }
        | none => fail
    | .recur rIdx us =>
      let conv := actx.conv
      match idxKeyLookup conv.recurKeysTree rIdx with
      | none => fail
      | some k =>
        match resolveUnivIdxsTree conv.univsTree us with
        | some ls => { ok := true, expr := .const k ls, restNodes := nodes }
        | none => fail
    | .nat bIdx =>
      let r := convNatLitRes actx.conv bIdx
      match r.ok with
      | true => { ok := true, expr := r.expr, restNodes := nodes }
      | false => fail
    | .str bIdx =>
      let r := convStrLitRes actx.conv bIdx
      match r.ok with
      | true => { ok := true, expr := r.expr, restNodes := nodes }
      | false => fail
    | .prj tyIdx fIdx inner =>
      match idxKeyLookup actx.conv.refKeysTree tyIdx with
      | none => fail
      | some k =>
        let rI := annotateWExprWithBindersFuel actx fuel inner nodes
        match rI.ok with
        | false => fail
        | true => { ok := true, expr := .proj k fIdx rI.expr, restNodes := rI.restNodes }
    | .app f a =>
      let rF := annotateWExprWithBindersFuel actx fuel f nodes
      match rF.ok with
      | false => fail
      | true =>
        let rA := annotateWExprWithBindersFuel actx fuel a rF.restNodes
        match rA.ok with
        | false => fail
        | true => { ok := true, expr := .app rF.expr rA.expr, restNodes := rA.restNodes }
    | .lam ty body =>
      match nodes with
      | [] => fail
      | nd :: n0 =>
        match wBinderNodeToMetaWith? actx.remapLarge actx.indLvls nd with
        | none => fail
        | some mb =>
          let rT := annotateWExprWithBindersFuel actx fuel ty n0
          match rT.ok with
          | false => fail
          | true =>
            let rB := annotateWExprWithBindersFuel actx fuel body rT.restNodes
            match rB.ok with
            | false => fail
            | true => { ok := true, expr := .lam rT.expr rB.expr mb, restNodes := rB.restNodes }
    | .all ty body =>
      match nodes with
      | [] => fail
      | nd :: n0 =>
        match wBinderNodeToMetaWith? actx.remapLarge actx.indLvls nd with
        | none => fail
        | some mb =>
          let rT := annotateWExprWithBindersFuel actx fuel ty n0
          match rT.ok with
          | false => fail
          | true =>
            let rB := annotateWExprWithBindersFuel actx fuel body rT.restNodes
            match rB.ok with
            | false => fail
            | true => { ok := true, expr := .forallE rT.expr rB.expr mb, restNodes := rB.restNodes }
    | .letE nonDep _ ty val body =>
      let rT := annotateWExprWithBindersFuel actx fuel ty nodes
      match rT.ok with
      | false => fail
      | true =>
        let rV := annotateWExprWithBindersFuel actx fuel val rT.restNodes
        match rV.ok with
        | false => fail
        | true =>
          let rB := annotateWExprWithBindersFuel actx fuel body rV.restNodes
          match rB.ok with
          | false => fail
          | true => { ok := true, expr := .letE rT.expr rV.expr rB.expr { nonDep }, restNodes := rB.restNodes }
    | .share idx =>
      let st := actx.st
      match idxBoolLookup st.hasBinderTree idx with
      | false =>
        match idxExprLookup st.exprTree idx with
        | none => fail
        | some ke => { ok := true, expr := ke, restNodes := nodes }
      | true =>
        match nodes with
        | [] => fail
        | nd :: n1 =>
          match nd with
          | .share variant =>
            match lookupBinderBlock true idx variant actx.blocks with
            | none => fail
            | some entryNodes =>
              match idxWExprLookup st.rawTree idx with
              | none => fail
              | some se =>
                let rS := annotateWExprWithBindersFuel actx fuel se entryNodes
                match rS.ok with
                | false => fail
                | true =>
                  match rS.restNodes with
                  | [] => { ok := true, expr := rS.expr, restNodes := n1 }
                  | _ :: _ => fail
          | .never _ | .zero _ | .ifAllZero .. | .undecided _ => fail

/-- Result of converting one root expression `r` of a `WConstant` with optional `BinderBlock`
pre-annotation (`preAnnotated = true` iff every binder carries its exact Ixon v5 `PropWhen`). -/
structure RootConvRes where
  ok : Bool
  expr : Ix.Kernel.Expr .anon
  preAnnotated : Bool
  deriving BEq, DecidableEq

/-- Convert root expression `rootIdx` in 1 pass against packed `actx : AnnotCtx`: checks
`lookupBinderBlock` FIRST so binder-bearing roots run `annotateWExprWithBindersFuel`
directly without discarding an unannotated pre-walk, falling back to
`wExprToKernelExprConvFuel` only when no valid binder block applies. -/
def convertRootExprCtx (actx : AnnotCtx) (rootIdx : Nat) (e : WExpr) : RootConvRes :=
  let fail : RootConvRes := { ok := false, expr := .bvar 0, preAnnotated := false }
  let annRes : RootConvRes :=
    match lookupBinderBlock false rootIdx 0 actx.blocks with
    | none => fail
    | some rootNodes =>
      let rAnn := annotateWExprWithBindersFuel actx wExprDepthFuel e rootNodes
      match rAnn.ok with
      | false => fail
      | true =>
        match rAnn.restNodes with
        | [] => { ok := true, expr := rAnn.expr, preAnnotated := true }
        | _ :: _ => fail
  match annRes.ok with
  | true => annRes
  | false =>
    let conv := wExprToKernelExprConvFuel actx.st actx.conv wExprDepthFuel e
    match conv.ok with
    | false => fail
    | true => { ok := true, expr := conv.expr, preAnnotated := !conv.hasBinder }

/-- Convert root expression `rootIdx` of a `WConstant` with optional large-eliminator param remapping. -/
def convertRootExprWith
    (st : ShareTables)
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (blocks : List WBinderBlock)
    (remapLarge : Bool) (indLvls : Nat)
    (rootIdx : Nat) (e : WExpr) : RootConvRes :=
  let conv : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
  convertRootExprCtx { st, conv, blocks, remapLarge, indLvls } rootIdx e

def convertRootExpr
    (st : ShareTables)
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (blocks : List WBinderBlock)
    (rootIdx : Nat) (e : WExpr) : RootConvRes :=
  let conv : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs }
  convertRootExprCtx { st, conv, blocks, remapLarge := false, indLvls := 0 } rootIdx e

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into `(Declaration .anon, preAnnotated)`
with optional channel-7 model key overrides (`modelKeys`, supporting `auxKey ... .model`,
`auxKey (auxKey ... .model) (.iota j)`, and large-eliminator `levelParams` remapping). -/
def wSingletonToDeclPreWith
    (roleTable : WRoleTable)
    (modelKeys : AddrModelTrie)
    (selfAddr : DigestWords)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : BlobTrie) :
    Option (Declaration .anon × Bool) :=
  let (selfKey, remapLarge, indLvls) := match addrModelLookup modelKeys selfAddr with
    | some entry => (entry.key, entry.remapLarge, entry.indLvls)
    | none => (keyOfAddr roleTable selfAddr, false, 0)
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTreeWith roleTable modelKeys c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (match remapLarge with
        | true => mapWUnivsLargeIxon indLvls c.univs
        | false => mapWUnivs c.univs)
      blobs }
  let st : ShareTables :=
    match c.sharing with
    | [] => { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
    | _ :: _ =>
      buildShareTablesAux conv 0 { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty } c.sharing
  match c.info with
  | .defn d =>
    let actx : AnnotCtx := { st, conv, blocks := c.binders, remapLarge, indLvls }
    let lps := match remapLarge && Nat.beq d.lvls (Nat.succ indLvls) with
      | true => indLvls :: levelParamsRange indLvls
      | false => levelParamsRange d.lvls
    match d.kind with
    | .defn =>
      match d.safety with
      | .safe =>
        let rt := convertRootExprCtx actx 0 d.typ
        match rt.ok with
        | false => none
        | true =>
          let rv := convertRootExprCtx actx 1 d.value
          match rv.ok with
          | false => none
          | true => some (.defnDecl ⟨selfKey, lps, rt.expr⟩ rv.expr hint, rt.preAnnotated && rv.preAnnotated)
      | .unsaf | .part => none
    | .thm =>
      let rt := convertRootExprCtx actx 0 d.typ
      match rt.ok with
      | false => none
      | true =>
        let rv := convertRootExprCtx actx 1 d.value
        match rv.ok with
        | false => none
        | true => some (.thmDecl ⟨selfKey, lps, rt.expr⟩ rv.expr, rt.preAnnotated && rv.preAnnotated)
    | .opaq =>
      match d.safety with
      | .unsaf => none
      | .safe | .part =>
        let rt := convertRootExprCtx actx 0 d.typ
        match rt.ok with
        | false => none
        | true =>
          let rv := convertRootExprCtx actx 1 d.value
          match rv.ok with
          | false => none
          | true => some (.opaqueDecl ⟨selfKey, lps, rt.expr⟩ rv.expr, rt.preAnnotated && rv.preAnnotated)
  | .axio a =>
    match a.isUnsafe with
    | true => none
    | false =>
      let actx : AnnotCtx := { st, conv, blocks := c.binders, remapLarge := false, indLvls := 0 }
      let rt := convertRootExprCtx actx 0 a.typ
      match rt.ok with
      | false => none
      | true => some (.axiomDecl ⟨selfKey, levelParamsRange a.lvls, rt.expr⟩, rt.preAnnotated)
  | .quot q =>
    let actx : AnnotCtx := { st, conv, blocks := c.binders, remapLarge := false, indLvls := 0 }
    let rt := convertRootExprCtx actx 0 q.typ
    match rt.ok with
    | false => none
    | true => some (.quotDecl q.kind ⟨selfKey, levelParamsRange q.lvls, rt.expr⟩, rt.preAnnotated)
  | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => none

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into `(Declaration .anon, preAnnotated)`
using bottom-up DAG `buildShareTables` + `convertRootExpr` (attaching exact Ixon v5 `BinderBlock`
`PropWhen` tags whenever present & decided). -/
def wSingletonToDeclPre
    (roleTable : WRoleTable)
    (selfAddr : DigestWords)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : BlobTrie) :
    Option (Declaration .anon × Bool) :=
  wSingletonToDeclPreWith roleTable .empty selfAddr c hint blobs

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into one
`Ix.Kernel.Declaration .anon` (projection over `wSingletonToDeclPre`). -/
def wSingletonToDecl
    (roleTable : WRoleTable)
    (selfAddr : DigestWords)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : BlobTrie) :
    Option (Declaration .anon) :=
  match wSingletonToDeclPre roleTable selfAddr c hint blobs with
  | some p => some p.1
  | none => none

/-! ## Section 8: Pure `#guard` Round-Trip & Fixture Self-Tests -/

-- Exact match between flat 8-word `specDigestWords` and 32-byte `specDigestBytes`
#guard byteListEq (digestWordsToByteList specDigestWords) specDigestBytes

-- TagN0 / TagN4 roundtrip & exact byte-length check across rung boundaries
#guard (parseTagN0 (prependTagN0 0 .nil)).lo32 == 0 && tagN0ByteLen 0 == byteListLen (prependTagN0 0 .nil)
#guard (parseTagN0 (prependTagN0 127 .nil)).lo32 == 127 && tagN0ByteLen 127 == byteListLen (prependTagN0 127 .nil)
#guard (parseTagN0 (prependTagN0 128 .nil)).lo32 == 128 && tagN0ByteLen 128 == byteListLen (prependTagN0 128 .nil)
#guard (parseTagN0 (prependTagN0 16511 .nil)).lo32 == 16511 && tagN0ByteLen 16511 == byteListLen (prependTagN0 16511 .nil)
#guard (parseTagN0 (prependTagN0 16512 .nil)).lo32 == 16512 && tagN0ByteLen 16512 == byteListLen (prependTagN0 16512 .nil)
#guard (parseTagN0 (prependTagN0 82048 .nil)).lo32 == 82048 && tagN0ByteLen 82048 == byteListLen (prependTagN0 82048 .nil)
#guard (parseTagN0 (prependTagN0 16859264 .nil)).lo32 == 16859264 && tagN0ByteLen 16859264 == byteListLen (prependTagN0 16859264 .nil)
#guard (parseTagN4 (prependTagN4 14 4 .nil)).flag == 14 && tagN4ByteLen 4 == byteListLen (prependTagN4 14 4 .nil)
#guard (parseTagN4 (prependTagN4 14 7 .nil)).lo32 == 7 && tagN4ByteLen 7 == byteListLen (prependTagN4 14 7 .nil)
#guard (parseTagN4 (prependTagN4 14 8 .nil)).lo32 == 8 && tagN4ByteLen 8 == byteListLen (prependTagN4 14 8 .nil)
#guard (parseTagN4 (prependTagN4 14 1032 .nil)).lo32 == 1032 && tagN4ByteLen 1032 == byteListLen (prependTagN4 14 1032 .nil)
#guard (parseTagN4 (prependTagN4 14 66568 .nil)).lo32 == 66568 && tagN4ByteLen 66568 == byteListLen (prependTagN4 14 66568 .nil)
#guard (parseTagN4 (prependTagN4 14 16843784 .nil)).lo32 == 16843784 && tagN4ByteLen 16843784 == byteListLen (prependTagN4 14 16843784 .nil)

-- WExpr canonical roundtrip & zero-allocation skipWExprFuel exact byte-length match
private def sampleIdTy : WExpr := .all (.sort 0) (.all (.var 0) (.var 1))
private def sampleIdVal : WExpr := .lam (.sort 0) (.lam (.var 0) (.var 0))
#guard (parseWExprFuel 32 (serWExpr sampleIdTy)).ok == true
#guard (parseWExprFuel 32 (serWExpr sampleIdTy)).val == sampleIdTy
#guard (parseWExprFuel 32 (serWExpr sampleIdVal)).ok == true
#guard (parseWExprFuel 32 (serWExpr sampleIdVal)).val == sampleIdVal
#guard let bs := serWExpr sampleIdTy
       let sk := skipWExprFuel 32 bs
       sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil
#guard let bs := serWExpr sampleIdVal
       let sk := skipWExprFuel 32 bs
       sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil

-- AddrNatTrie lookup/insert + forced 12-bit w0 collision bucket test
private def colA : DigestWords := { w0 := 0x00000123, w1 := 1, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
private def colB : DigestWords := { w0 := 0x00001123, w1 := 2, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
private def colC : DigestWords := { w0 := 0x00002123, w1 := 3, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
#guard let t := addrNatInsert (addrNatInsert (addrNatInsert .empty colA 10) colB 20) colC 30
       addrNatLookup t colA == 10 && addrNatLookup t colB == 20 && addrNatLookup t colC == 30 &&
       addrNatLookup t specDigestWords == 0

-- Deep 40-level chained `.share` DAG (2^40 nodes if expanded naively; O(40) with bottom-up IdxExprTree!)
private def mkDeepShareTableAux (idx : Nat) : Nat → List WExpr
  | 0 => []
  | n + 1 => .app (.share idx) (.share idx) :: mkDeepShareTableAux (Nat.succ idx) n

private def deepShareTable40 : List WExpr :=
  .var 0 :: mkDeepShareTableAux 0 40

#guard let st := buildSharingTree .empty .empty .empty .empty .empty deepShareTable40
       (idxExprLookup st 0).isSome && (idxExprLookup st 40).isSome && (idxExprLookup st 41).isNone

-- Canonical natural-number literal decoding
#guard canonicalNatBlob? (byteListOfNatList [0]) == some 0
#guard canonicalNatBlob? (byteListOfNatList [5]) == some 5
#guard canonicalNatBlob? (byteListOfNatList [0, 1]) == some 256
#guard canonicalNatBlob? .nil == none
#guard canonicalNatBlob? (byteListOfNatList [0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [5, 0]) == none

-- Empty RoleTable (v4, 0 bindings, 0 evidence) decodes and passes checkWRoleTable
private def emptyRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 4, 0, 0]
#guard match parseWRoleTableExact emptyRoleTableBytes with
  | some t => checkWRoleTable t
  | none => false

-- Wrong version RoleTable fails checkWRoleTable
private def badVerRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 3, 0, 0]
#guard match parseWRoleTableExact badVerRoleTableBytes with
  | some t => !checkWRoleTable t
  | none => false

-- End-to-end pure decode -> wSingletonToDecl -> unmodified Ix.Kernel.checkDeclsPure!
private def sampleIdBytes : ByteList :=
  -- TagN4(13, 0) = 0xD0 (DEFN), flags = 0x01 (defn=0, safe=1, asserts=0), lvls = 1
  -- typ = sampleIdTy, val = sampleIdVal
  -- sharing = 0, refs = 0, univs = 1 (.var 0 = TagN2(3, 0) = 0xC0), binders = 0
  .cons 0xD0 <| .cons 0x01 <| .cons 0x01 <|
  prependWExprFuel 16 sampleIdTy <|
  prependWExprFuel 16 sampleIdVal <|
  byteListOfNatList [0, 0, 1, 0xC0, 0]

#guard match parseWConstantExact sampleIdBytes with
  | none => false
  | some c =>
    let d1 : DigestWords := { w0 := 1, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
    match wSingletonToDecl default d1 c (.regular 1) .empty with
    | none => false
    | some d =>
      match checkDeclsPure .verified (fueledOps .verified 64) [] [d] with
      | .ok _ => true
      | .error _ => false

-- 1-pass convertRootExprCtx parity checks (valid block, missing block, trailing node, binder-free, invalid expr)
#guard let conv : ConvCtx :=
         { refsTree := .empty, refKeysTree := .empty, recurKeysTree := .empty,
           univsTree := idxLevelInsert .empty 0 (.param 0), blobs := .empty }
       let st : ShareTables := { exprTree := .empty, rawTree := .empty, hasBinderTree := .empty }
       let blkOk : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0] }
       let blkTrail : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0, .never 0] }
       let r1 := convertRootExprCtx { st, conv, blocks := [blkOk], remapLarge := false, indLvls := 0 } 0 sampleIdTy
       let r2 := convertRootExprCtx { st, conv, blocks := [], remapLarge := false, indLvls := 0 } 0 sampleIdTy
       let r3 := convertRootExprCtx { st, conv, blocks := [blkTrail], remapLarge := false, indLvls := 0 } 0 sampleIdTy
       let r4 := convertRootExprCtx { st, conv, blocks := [], remapLarge := false, indLvls := 0 } 0 (.sort 0)
       let r5 := convertRootExprCtx { st, conv, blocks := [{ shared := false, index := 0, variant := 0, nodes := [.never 0] }], remapLarge := false, indLvls := 0 } 0 (.all (.sort 99) (.var 0))
       r1.ok && r1.preAnnotated &&
       r1.expr == .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1) BinderMeta.leanAlways) BinderMeta.leanNever &&
       r2.ok && !r2.preAnnotated &&
       r3.ok && !r3.preAnnotated &&
       r4.ok && r4.preAnnotated &&
       !r5.ok

-- O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..107)
#guard Role.all.length == 108
#guard Role.all.zipIdx.all (fun p => roleIdx p.1 == p.2 && roleOfIdx? p.2 == some p.1)
#guard (roleOfIdx? 108).isNone

end IxCCAiur.IxVM.IxonWire
