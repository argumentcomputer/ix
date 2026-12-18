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

/-- First-order Ixon v5 expression term (compact 3-word ROM layout: every constructor carries
at most 2 fields; cold `.prj` and `.letE` chain their extra fields through `.prjTail` / `.letTail`,
cutting `WExpr` ROM width from 6 → 3 words across all expression nodes). -/
inductive WExpr where
  | sort (uIdx : Nat)
  | var (bvar : Nat)
  | ref (refIdx : Nat) (univIdxs : NatList)
  | recur (recIdx : Nat) (univIdxs : NatList)
  | prj (typeRefIdx : Nat) (tail : WExpr)
  | prjTail (fieldIdx : Nat) (val : WExpr)
  | str (blobRefIdx : Nat)
  | nat (blobRefIdx : Nat)
  | app (fn arg : WExpr)
  | lam (ty body : WExpr)
  | all (ty body : WExpr)
  | letE (hdr : Nat) (args : WExpr)
  | letTail (a b : WExpr)
  | share (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Extract the `nonDep` flag (bit 0) from a canonical `WExpr.letE` 4-bit header (`hdr < 16`). -/
def wLetHdrNonDep (hdr : Nat) : Bool :=
  match (splitQuad hdr).r with
  | .q1 | .q3 => true
  | .q0 | .q2 => false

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

/-- Map a 2-bit crumb (`0..3`) from `Ix.Kernel.byteCrumbs4` to a `Wire.Quad` digit. -/
def quadOfCrumb : Nat → Quad
  | 0 => .q0
  | 1 => .q1
  | 2 => .q2
  | _ => .q3

/-- 6-digit base-4 radix splitter (`4^6 = 4,096` buckets) lowered via `divmod_256_56`
(`bytes_le` device hint) and `Ix.Kernel.byteCrumbs4` (`ixvm.bytes.byte_crumbs4`, single
`UInt8::raw_bit_decomposition` lookup, ≤256 globally memoized rows). Matches `Wire.splitRadix6`
on `d0..d5` with zero `ixcc.guess.*` channels and compiled CUDA writers. -/
def splitRadix6Fast (w : Nat) : SplitRadix6 :=
  let c0 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat w)
  let c1 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat (Nat.div w 256))
  { d0 := quadOfCrumb c0.c0,
    d1 := quadOfCrumb c0.c1,
    d2 := quadOfCrumb c0.c2,
    d3 := quadOfCrumb c0.c3,
    d4 := quadOfCrumb c1.c0,
    d5 := quadOfCrumb c1.c1,
    hi := 0 }

/-- Boxed 2-constructor radix key handle (`TypedRep.dataIsPtr = true` → 1-word `&D` pointer
across recursive trie insert calls instead of 15 unboxed words for `DigestWords` + `SplitRadix6`).
Because `DigestWords` has width `8 > thresh(2) = 4`, `dataFieldNeedsPtr = true`, so the cell is
`[tag, &DigestWords, c0, c1, c2, c3, c4, c5, c6, c7]` = 10 words, and storing the raw
`0..3` crumb `Nat`s keeps `mkRadixKey` completely branch-free (zero lifted join points). -/
inductive RadixKey where
  | mk (k : DigestWords) (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
  | dummy
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pre-split the low 16 bits of `k.w0` into 8 base-4 crumb digits inside a 1-word boxed `RadixKey`. -/
def mkRadixKey (k : DigestWords) : RadixKey :=
  let b0 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)
  let b1 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat (Nat.div k.w0 256))
  .mk k b0.c0 b0.c1 b0.c2 b0.c3 b1.c0 b1.c1 b1.c2 b1.c3

/-- Extract the `Quad` digit at countdown step `rem'` (`7 → c0`, `6 → c1`, ..., `0 → c7`),
without dereferencing the boxed `&DigestWords` pointer. -/
def radixKeyQuadAtRem (rk : RadixKey) (rem' : Nat) : Quad :=
  match rk with
  | .mk _ c0 c1 c2 c3 c4 c5 c6 c7 =>
    let c := match rem' with
      | 7 => c0
      | 6 => c1
      | 5 => c2
      | 4 => c3
      | 3 => c4
      | 2 => c5
      | 1 => c6
      | _ => c7
    quadOfCrumb c
  | .dummy => .q0

/-- Collision bucket for `AddrNatTrie` (rare 16-bit `w0` collisions, verified via `digestWordsEq`). -/
inductive AddrNatBucket where
  | nil
  | cons (key : DigestWords) (val : Nat) (rest : AddrNatBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping `DigestWords → Nat` (`0` = absent, `v > 0` = present;
65,536 buckets on `w0` low 16 bits + exact collision bucket). Serves as both `AddrSet` (`v = 1`)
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

/-- Single 4-way radix step (2 input words `(c, t)` → 1 output word). -/
def addrNatPick (c : Nat) : AddrNatTrie → AddrNatTrie
  | .branch c0 c1 c2 c3 =>
    match c with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | _ => c3
  | t => t

/-- Descend up to 8 radix-4 levels in `AddrNatTrie` using only the 1-word `w0` key and 1-word
trie pointer (`2` input words vs `17`), computing byte-1 crumbs lazily only when depth > 4. -/
def addrNatLookupAux (w0 : Nat) (t : AddrNatTrie) : AddrNatTrie :=
  let c0 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat w0)
  let t4 := addrNatPick c0.c3 (addrNatPick c0.c2 (addrNatPick c0.c1 (addrNatPick c0.c0 t)))
  match t4 with
  | .branch .. =>
    let c1 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat (Nat.div w0 256))
    addrNatPick c1.c3 (addrNatPick c1.c2 (addrNatPick c1.c1 (addrNatPick c1.c0 t4)))
  | _ => t4

/-- Leaf/bucket terminal check for `addrNatLookup` (outlined so `addrNatLookup` has one `digestWordsEq`). -/
def addrNatLookupLeaf (t : AddrNatTrie) (k : DigestWords) : Nat :=
  match t with
  | .empty => 0
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => ev
    | false => 0
  | .bucket es => addrNatBucketLookup k es
  | .branch .. => 0

def addrNatLookup (t : AddrNatTrie) (k : DigestWords) : Nat :=
  match t with
  | .empty => 0
  | .branch .. => addrNatLookupLeaf (addrNatLookupAux k.w0 t) k
  | _ => addrNatLookupLeaf t k

/-- Split two distinct leaves along remaining countdown `rem` (`≤ 8`) using boxed `RadixKey`s. -/
def addrNatSplitLeaf (rk erk : RadixKey) (v ev : Nat) (leafNew leafOld : AddrNatTrie) :
    Nat → AddrNatTrie
  | 0 =>
    match rk with
    | .mk k .. =>
      match erk with
      | .mk ek .. => .bucket (.cons k v (.cons ek ev .nil))
      | .dummy => leafNew
    | .dummy => leafOld
  | rem + 1 =>
    let q := radixKeyQuadAtRem rk rem
    let eq := radixKeyQuadAtRem erk rem
    match q with
    | .q0 =>
      match eq with
      | .q0 => .branch (addrNatSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty .empty
      | .q1 => .branch leafNew leafOld .empty .empty
      | .q2 => .branch leafNew .empty leafOld .empty
      | .q3 => .branch leafNew .empty .empty leafOld
    | .q1 =>
      match eq with
      | .q0 => .branch leafOld leafNew .empty .empty
      | .q1 => .branch .empty (addrNatSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty
      | .q2 => .branch .empty leafNew leafOld .empty
      | .q3 => .branch .empty leafNew .empty leafOld
    | .q2 =>
      match eq with
      | .q0 => .branch leafOld .empty leafNew .empty
      | .q1 => .branch .empty leafOld leafNew .empty
      | .q2 => .branch .empty .empty (addrNatSplitLeaf rk erk v ev leafNew leafOld rem) .empty
      | .q3 => .branch .empty .empty leafNew leafOld
    | .q3 =>
      match eq with
      | .q0 => .branch leafOld .empty .empty leafNew
      | .q1 => .branch .empty leafOld .empty leafNew
      | .q2 => .branch .empty .empty leafOld leafNew
      | .q3 => .branch .empty .empty .empty (addrNatSplitLeaf rk erk v ev leafNew leafOld rem)

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `addrNatInsertAux`
so the hot `.branch` descent stays `4` input words wide with zero `DigestWords` columns. -/
def addrNatInsertLeaf (rk : RadixKey) (v : Nat) : Nat → AddrNatTrie → AddrNatTrie
  | 0, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => .bucket (.cons k v (.cons ek ev .nil))
      | .bucket es => .bucket (addrNatBucketInsert k v es)
      | .branch .. => t
    | .dummy => t
  | rem + 1, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => addrNatSplitLeaf rk (mkRadixKey ek) v ev (.leaf k v) t (rem + 1)
      | .bucket es => .bucket (addrNatBucketInsert k v es)
      | .branch .. => t
    | .dummy => t

def addrNatInsertAux (rk : RadixKey) (v : Nat) : Nat → AddrNatTrie → AddrNatTrie
  | 0, t => addrNatInsertLeaf rk v 0 t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => .branch (addrNatInsertAux rk v rem c0) c1 c2 c3
      | .q1 => .branch c0 (addrNatInsertAux rk v rem c1) c2 c3
      | .q2 => .branch c0 c1 (addrNatInsertAux rk v rem c2) c3
      | .q3 => .branch c0 c1 c2 (addrNatInsertAux rk v rem c3)
    | _ => addrNatInsertLeaf rk v (rem + 1) t

def addrNatInsert (t : AddrNatTrie) (k : DigestWords) (v : Nat) : AddrNatTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => addrNatInsertAux (mkRadixKey k) v 8 t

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

/-- Single 4-way radix step for `BlobTrie` (`2` input words `(c, t)` → `1` output word). -/
def blobTriePick (c : Nat) : BlobTrie → BlobTrie
  | .branch c0 c1 c2 c3 =>
    match c with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | _ => c3
  | t => t

/-- Descend up to 8 radix-4 levels in `BlobTrie` using only `(w0, t)` (`2` input words vs `17`). -/
def blobTrieLookupAux (w0 : Nat) (t : BlobTrie) : BlobTrie :=
  let c0 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat w0)
  let t4 := blobTriePick c0.c3 (blobTriePick c0.c2 (blobTriePick c0.c1 (blobTriePick c0.c0 t)))
  match t4 with
  | .branch .. =>
    let c1 := Ix.Kernel.byteCrumbs4 (UInt8.ofNat (Nat.div w0 256))
    blobTriePick c1.c3 (blobTriePick c1.c2 (blobTriePick c1.c1 (blobTriePick c1.c0 t4)))
  | _ => t4

/-- Leaf/bucket terminal check for `blobTrieLookup`. -/
def blobTrieLookupLeaf (t : BlobTrie) (k : DigestWords) : Option ByteList :=
  match t with
  | .empty => none
  | .leaf ek ev =>
    match digestWordsEq ek k with
    | true => some ev
    | false => none
  | .bucket es => blobBucketLookup k es
  | .branch .. => none

def blobTrieLookup (t : BlobTrie) (k : DigestWords) : Option ByteList :=
  match t with
  | .empty => none
  | .branch .. => blobTrieLookupLeaf (blobTrieLookupAux k.w0 t) k
  | _ => blobTrieLookupLeaf t k

/-- Split two distinct `BlobTrie` leaves along remaining countdown `rem` (`≤ 8`). -/
def blobTrieSplitLeaf (rk erk : RadixKey) (v ev : ByteList) (leafNew leafOld : BlobTrie) :
    Nat → BlobTrie
  | 0 =>
    match rk with
    | .mk k .. =>
      match erk with
      | .mk ek .. => .bucket (.cons k v (.cons ek ev .nil))
      | .dummy => leafNew
    | .dummy => leafOld
  | rem + 1 =>
    let q := radixKeyQuadAtRem rk rem
    let eq := radixKeyQuadAtRem erk rem
    match q with
    | .q0 =>
      match eq with
      | .q0 => .branch (blobTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty .empty
      | .q1 => .branch leafNew leafOld .empty .empty
      | .q2 => .branch leafNew .empty leafOld .empty
      | .q3 => .branch leafNew .empty .empty leafOld
    | .q1 =>
      match eq with
      | .q0 => .branch leafOld leafNew .empty .empty
      | .q1 => .branch .empty (blobTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty .empty
      | .q2 => .branch .empty leafNew leafOld .empty
      | .q3 => .branch .empty leafNew .empty leafOld
    | .q2 =>
      match eq with
      | .q0 => .branch leafOld .empty leafNew .empty
      | .q1 => .branch .empty leafOld leafNew .empty
      | .q2 => .branch .empty .empty (blobTrieSplitLeaf rk erk v ev leafNew leafOld rem) .empty
      | .q3 => .branch .empty .empty leafNew leafOld
    | .q3 =>
      match eq with
      | .q0 => .branch leafOld .empty .empty leafNew
      | .q1 => .branch .empty leafOld .empty leafNew
      | .q2 => .branch .empty .empty leafOld leafNew
      | .q3 => .branch .empty .empty .empty (blobTrieSplitLeaf rk erk v ev leafNew leafOld rem)

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `blobTrieInsertAux`. -/
def blobTrieInsertLeaf (rk : RadixKey) (v : ByteList) : Nat → BlobTrie → BlobTrie
  | 0, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => .bucket (.cons k v (.cons ek ev .nil))
      | .bucket es => .bucket (blobBucketInsert k v es)
      | .branch .. => t
    | .dummy => t
  | rem + 1, t =>
    match rk with
    | .mk k .. =>
      match t with
      | .empty => .leaf k v
      | .leaf ek ev =>
        match digestWordsEq ek k with
        | true => .leaf ek v
        | false => blobTrieSplitLeaf rk (mkRadixKey ek) v ev (.leaf k v) t (rem + 1)
      | .bucket es => .bucket (blobBucketInsert k v es)
      | .branch .. => t
    | .dummy => t

def blobTrieInsertAux (rk : RadixKey) (v : ByteList) : Nat → BlobTrie → BlobTrie
  | 0, t => blobTrieInsertLeaf rk v 0 t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => .branch (blobTrieInsertAux rk v rem c0) c1 c2 c3
      | .q1 => .branch c0 (blobTrieInsertAux rk v rem c1) c2 c3
      | .q2 => .branch c0 c1 (blobTrieInsertAux rk v rem c2) c3
      | .q3 => .branch c0 c1 c2 (blobTrieInsertAux rk v rem c3)
    | _ => blobTrieInsertLeaf rk v (rem + 1) t

def blobTrieInsert (t : BlobTrie) (k : DigestWords) (v : ByteList) : BlobTrie :=
  match t with
  | .empty => .leaf k v
  | .leaf .. | .branch .. | .bucket .. => blobTrieInsertAux (mkRadixKey k) v 8 t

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
  | .branch .. => addrModelLookupAux k (splitRadix6Fast k.w0) 0 t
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
        let eq := quadAt (splitRadix6Fast ek.w0) depth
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
  | .leaf .. | .branch .. | .bucket .. => addrModelInsertAux k v (splitRadix6Fast k.w0) 6 0 t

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
  | .branch .. => addrDigestLookupAux k (splitRadix6Fast k.w0) 0 t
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
        let eq := quadAt (splitRadix6Fast ek.w0) depth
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
  | .leaf .. | .branch .. | .bucket .. => addrDigestInsertAux k v (splitRadix6Fast k.w0) 6 0 t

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

/-- 4-slot block of `Option DigestWords` boxed behind 1 pointer word (`4` pointers on heap),
shrinking `IdxDigestTree.node` from 14 → 6 words, cutting `buildIdxDigestTree` inserts by 4×,
and enabling 2-arg global memoization on `(tree, idx / 4)` across 4 consecutive indices. -/
inductive Digest4 where
  | mk (v0 v1 v2 v3 : Option DigestWords)
  deriving BEq, DecidableEq, Repr, Inhabited

def emptyDigest4 : Digest4 := .mk none none none none

def digest4Get (b : Digest4) (r : Quad) : Option DigestWords :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => v0
    | .q1 => v1
    | .q2 => v2
    | .q3 => v3

def digest4Set (b : Digest4) (r : Quad) (v : DigestWords) : Digest4 :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => .mk (some v) v1 v2 v3
    | .q1 => .mk v0 (some v) v2 v3
    | .q2 => .mk v0 v1 (some v) v3
    | .q3 => .mk v0 v1 v2 (some v)

/-- 4-way radix 4-slot block index map `Nat → DigestWords` (`O(log_4 (N/4))` via `splitQuad`). -/
inductive IdxDigestTree where
  | empty
  | node (vals : Digest4) (c0 c1 c2 c3 : IdxDigestTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxDigestBlockLookup : IdxDigestTree → Nat → Digest4
  | .empty, _ => emptyDigest4
  | .node vals c0 c1 c2 c3, q =>
    match q with
    | 0 => vals
    | q' + 1 =>
      let sp := splitQuad q'
      match sp.r with
      | .q0 => idxDigestBlockLookup c0 sp.q
      | .q1 => idxDigestBlockLookup c1 sp.q
      | .q2 => idxDigestBlockLookup c2 sp.q
      | .q3 => idxDigestBlockLookup c3 sp.q

def idxDigestLookup (t : IdxDigestTree) (idx : Nat) : Option DigestWords :=
  let sp := splitQuad idx
  digest4Get (idxDigestBlockLookup t sp.q) sp.r

def idxDigestBlockInsertFuel : Nat → IdxDigestTree → Nat → Digest4 → IdxDigestTree
  | 0, t, _, _ => t
  | fuel + 1, t, q, b =>
    match t with
    | .empty =>
      match q with
      | 0 => .node b .empty .empty .empty .empty
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node emptyDigest4 (idxDigestBlockInsertFuel fuel .empty sp.q b) .empty .empty .empty
        | .q1 => .node emptyDigest4 .empty (idxDigestBlockInsertFuel fuel .empty sp.q b) .empty .empty
        | .q2 => .node emptyDigest4 .empty .empty (idxDigestBlockInsertFuel fuel .empty sp.q b) .empty
        | .q3 => .node emptyDigest4 .empty .empty .empty (idxDigestBlockInsertFuel fuel .empty sp.q b)
    | .node ev c0 c1 c2 c3 =>
      match q with
      | 0 => .node b c0 c1 c2 c3
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node ev (idxDigestBlockInsertFuel fuel c0 sp.q b) c1 c2 c3
        | .q1 => .node ev c0 (idxDigestBlockInsertFuel fuel c1 sp.q b) c2 c3
        | .q2 => .node ev c0 c1 (idxDigestBlockInsertFuel fuel c2 sp.q b) c3
        | .q3 => .node ev c0 c1 c2 (idxDigestBlockInsertFuel fuel c3 sp.q b)

def idxDigestInsert (t : IdxDigestTree) (idx : Nat) (v : DigestWords) : IdxDigestTree :=
  let sp := splitQuad idx
  idxDigestBlockInsertFuel 17 t sp.q (digest4Set (idxDigestBlockLookup t sp.q) sp.r v)

def buildIdxDigestTreeAux (q : Nat) (acc : IdxDigestTree) : List DigestWords → IdxDigestTree
  | [] => acc
  | [d0] => idxDigestBlockInsertFuel 17 acc q (.mk (some d0) none none none)
  | [d0, d1] => idxDigestBlockInsertFuel 17 acc q (.mk (some d0) (some d1) none none)
  | [d0, d1, d2] => idxDigestBlockInsertFuel 17 acc q (.mk (some d0) (some d1) (some d2) none)
  | d0 :: d1 :: d2 :: d3 :: rest =>
    buildIdxDigestTreeAux (Nat.succ q)
      (idxDigestBlockInsertFuel 17 acc q (.mk (some d0) (some d1) (some d2) (some d3))) rest

def buildIdxDigestTree (ds : List DigestWords) : IdxDigestTree :=
  buildIdxDigestTreeAux 0 .empty ds

/-- 4-slot block of `Option (Key .anon)` boxed behind 1 pointer word, shrinking `IdxKeyTree.node`
from 7 → 6 words, cutting `buildIdxKeyTree` / `buildRefKeysTree*` inserts by 4×, and enabling
2-arg global memoization on `(tree, idx / 4)` across 4 consecutive indices. -/
inductive Key4 where
  | mk (v0 v1 v2 v3 : Option (Key .anon))
  deriving BEq, DecidableEq, Repr, Inhabited

def emptyKey4 : Key4 := .mk none none none none

def key4Get (b : Key4) (r : Quad) : Option (Key .anon) :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => v0
    | .q1 => v1
    | .q2 => v2
    | .q3 => v3

def key4Set (b : Key4) (r : Quad) (v : Key .anon) : Key4 :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => .mk (some v) v1 v2 v3
    | .q1 => .mk v0 (some v) v2 v3
    | .q2 => .mk v0 v1 (some v) v3
    | .q3 => .mk v0 v1 v2 (some v)

/-- 4-way radix 4-slot block index map `Nat → Key .anon` (`O(log_4 (N/4))` via `splitQuad`). -/
inductive IdxKeyTree where
  | empty
  | node (vals : Key4) (c0 c1 c2 c3 : IdxKeyTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxKeyBlockLookup : IdxKeyTree → Nat → Key4
  | .empty, _ => emptyKey4
  | .node vals c0 c1 c2 c3, q =>
    match q with
    | 0 => vals
    | q' + 1 =>
      let sp := splitQuad q'
      match sp.r with
      | .q0 => idxKeyBlockLookup c0 sp.q
      | .q1 => idxKeyBlockLookup c1 sp.q
      | .q2 => idxKeyBlockLookup c2 sp.q
      | .q3 => idxKeyBlockLookup c3 sp.q

def idxKeyLookup (t : IdxKeyTree) (idx : Nat) : Option (Key .anon) :=
  let sp := splitQuad idx
  key4Get (idxKeyBlockLookup t sp.q) sp.r

def idxKeyBlockInsertFuel : Nat → IdxKeyTree → Nat → Key4 → IdxKeyTree
  | 0, t, _, _ => t
  | fuel + 1, t, q, b =>
    match t with
    | .empty =>
      match q with
      | 0 => .node b .empty .empty .empty .empty
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node emptyKey4 (idxKeyBlockInsertFuel fuel .empty sp.q b) .empty .empty .empty
        | .q1 => .node emptyKey4 .empty (idxKeyBlockInsertFuel fuel .empty sp.q b) .empty .empty
        | .q2 => .node emptyKey4 .empty .empty (idxKeyBlockInsertFuel fuel .empty sp.q b) .empty
        | .q3 => .node emptyKey4 .empty .empty .empty (idxKeyBlockInsertFuel fuel .empty sp.q b)
    | .node ev c0 c1 c2 c3 =>
      match q with
      | 0 => .node b c0 c1 c2 c3
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node ev (idxKeyBlockInsertFuel fuel c0 sp.q b) c1 c2 c3
        | .q1 => .node ev c0 (idxKeyBlockInsertFuel fuel c1 sp.q b) c2 c3
        | .q2 => .node ev c0 c1 (idxKeyBlockInsertFuel fuel c2 sp.q b) c3
        | .q3 => .node ev c0 c1 c2 (idxKeyBlockInsertFuel fuel c3 sp.q b)

def idxKeyInsert (t : IdxKeyTree) (idx : Nat) (v : Key .anon) : IdxKeyTree :=
  let sp := splitQuad idx
  idxKeyBlockInsertFuel 17 t sp.q (key4Set (idxKeyBlockLookup t sp.q) sp.r v)

def buildIdxKeyTreeAux (q : Nat) (acc : IdxKeyTree) : List (Key .anon) → IdxKeyTree
  | [] => acc
  | [k0] => idxKeyBlockInsertFuel 17 acc q (.mk (some k0) none none none)
  | [k0, k1] => idxKeyBlockInsertFuel 17 acc q (.mk (some k0) (some k1) none none)
  | [k0, k1, k2] => idxKeyBlockInsertFuel 17 acc q (.mk (some k0) (some k1) (some k2) none)
  | k0 :: k1 :: k2 :: k3 :: rest =>
    buildIdxKeyTreeAux (Nat.succ q)
      (idxKeyBlockInsertFuel 17 acc q (.mk (some k0) (some k1) (some k2) (some k3))) rest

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

/-- 4-slot block of `Option WExpr` boxed behind 1 pointer word, shrinking `IdxWExprTree.node`
from 7 → 6 words, cutting `buildRawWExprTree` inserts by 4×, and enabling 2-arg global
memoization on `(tree, idx / 4)` across 4 consecutive indices. -/
inductive WExpr4 where
  | mk (v0 v1 v2 v3 : Option WExpr)
  deriving BEq, DecidableEq, Inhabited

def emptyWExpr4 : WExpr4 := .mk none none none none

def wExpr4Get (b : WExpr4) (r : Quad) : Option WExpr :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => v0
    | .q1 => v1
    | .q2 => v2
    | .q3 => v3

def wExpr4Set (b : WExpr4) (r : Quad) (v : WExpr) : WExpr4 :=
  match b with
  | .mk v0 v1 v2 v3 =>
    match r with
    | .q0 => .mk (some v) v1 v2 v3
    | .q1 => .mk v0 (some v) v2 v3
    | .q2 => .mk v0 v1 (some v) v3
    | .q3 => .mk v0 v1 v2 (some v)

/-- 4-way radix 4-slot block index map `Nat → WExpr` (`O(log_4 (S/4))` lookup). -/
inductive IdxWExprTree where
  | empty
  | node (vals : WExpr4) (c0 c1 c2 c3 : IdxWExprTree)
  deriving BEq, DecidableEq, Inhabited

def idxWExprBlockLookup : IdxWExprTree → Nat → WExpr4
  | .empty, _ => emptyWExpr4
  | .node vals c0 c1 c2 c3, q =>
    match q with
    | 0 => vals
    | q' + 1 =>
      let sp := splitQuad q'
      match sp.r with
      | .q0 => idxWExprBlockLookup c0 sp.q
      | .q1 => idxWExprBlockLookup c1 sp.q
      | .q2 => idxWExprBlockLookup c2 sp.q
      | .q3 => idxWExprBlockLookup c3 sp.q

def idxWExprLookup (t : IdxWExprTree) (idx : Nat) : Option WExpr :=
  let sp := splitQuad idx
  wExpr4Get (idxWExprBlockLookup t sp.q) sp.r

def idxWExprBlockInsertFuel : Nat → IdxWExprTree → Nat → WExpr4 → IdxWExprTree
  | 0, t, _, _ => t
  | fuel + 1, t, q, b =>
    match t with
    | .empty =>
      match q with
      | 0 => .node b .empty .empty .empty .empty
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node emptyWExpr4 (idxWExprBlockInsertFuel fuel .empty sp.q b) .empty .empty .empty
        | .q1 => .node emptyWExpr4 .empty (idxWExprBlockInsertFuel fuel .empty sp.q b) .empty .empty
        | .q2 => .node emptyWExpr4 .empty .empty (idxWExprBlockInsertFuel fuel .empty sp.q b) .empty
        | .q3 => .node emptyWExpr4 .empty .empty .empty (idxWExprBlockInsertFuel fuel .empty sp.q b)
    | .node ev c0 c1 c2 c3 =>
      match q with
      | 0 => .node b c0 c1 c2 c3
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node ev (idxWExprBlockInsertFuel fuel c0 sp.q b) c1 c2 c3
        | .q1 => .node ev c0 (idxWExprBlockInsertFuel fuel c1 sp.q b) c2 c3
        | .q2 => .node ev c0 c1 (idxWExprBlockInsertFuel fuel c2 sp.q b) c3
        | .q3 => .node ev c0 c1 c2 (idxWExprBlockInsertFuel fuel c3 sp.q b)

def idxWExprInsert (t : IdxWExprTree) (idx : Nat) (v : WExpr) : IdxWExprTree :=
  let sp := splitQuad idx
  idxWExprBlockInsertFuel 17 t sp.q (wExpr4Set (idxWExprBlockLookup t sp.q) sp.r v)

/-- Cold blob-ref & literal-kind sub-record boxed behind 1 pointer word in `WConstRefs`,
shrinking `WConstRefs` from 10 → 5 words on the hot `.ref` path. -/
structure WBlobRefs where
  blobRefs : List Nat
  blobRefSet : IdxBoolTree
  hasNatLit : Bool
  hasStrLit : Bool
  deriving BEq, DecidableEq, Repr

def emptyWBlobRefs : WBlobRefs :=
  { blobRefs := [], blobRefSet := .empty, hasNatLit := false, hasStrLit := false }

/-- Accumulated constant-ref indices, blob-ref indices, and literal-kind flags collected
during 1-pass `WExpr` decoding (eliminates redundant post-parse `WExpr` ref-scan walks). -/
structure WConstRefs where
  constRefs : List Nat
  constRefSet : IdxBoolTree
  blobs : WBlobRefs
  deriving BEq, DecidableEq, Repr

def WConstRefs.blobRefs (r : WConstRefs) : List Nat := r.blobs.blobRefs
def WConstRefs.hasNatLit (r : WConstRefs) : Bool := r.blobs.hasNatLit
def WConstRefs.hasStrLit (r : WConstRefs) : Bool := r.blobs.hasStrLit

/-- Empty `WConstRefs` accumulator. -/
def emptyWConstRefs : WConstRefs :=
  { constRefs := [], constRefSet := .empty, blobs := emptyWBlobRefs }

/-- Record a constant-ref index in `acc : WConstRefs` (out-of-line helper keeping
`parseWRef` and `collectWExprRefsFollowShareFuel` minimal-width). -/
def recordConstRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs :=
  match idxBoolLookup acc.constRefSet idx with
  | true => acc
  | false =>
    { acc with constRefs := idx :: acc.constRefs,
               constRefSet := idxBoolInsert acc.constRefSet idx }

/-- Record a `.nat` blob-ref index in `acc : WConstRefs`. -/
def recordNatBlobRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs :=
  let b := acc.blobs
  match idxBoolLookup b.blobRefSet idx with
  | true => { acc with blobs := { b with hasNatLit := true } }
  | false =>
    { acc with blobs := { b with
        blobRefs := idx :: b.blobRefs,
        blobRefSet := idxBoolInsert b.blobRefSet idx,
        hasNatLit := true } }

/-- Record a `.str` blob-ref index in `acc : WConstRefs`. -/
def recordStrBlobRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs :=
  let b := acc.blobs
  match idxBoolLookup b.blobRefSet idx with
  | true => { acc with blobs := { b with hasStrLit := true } }
  | false =>
    { acc with blobs := { b with
        blobRefs := idx :: b.blobRefs,
        blobRefSet := idxBoolInsert b.blobRefSet idx,
        hasStrLit := true } }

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

/-- Parse a `TagN(0)` index/count `< 2^32` (nested match, zero `&&` join point). -/
def parseTagN0Small (s : ByteList) : ParseSmallNat :=
  let t := parseTagN0 s
  match t.ok with
  | false => { ok := false, val := 0, rest := s }
  | true =>
    match t.hi32 with
    | 0 => { ok := true, val := t.lo32, rest := t.rest }
    | _ + 1 => { ok := false, val := 0, rest := s }

/-- Parse `count` small `TagN(0)` values into a `NatList`. -/
structure ParseNatList where
  ok : Bool
  vals : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse `count` small `TagN(0)` values directly in forward order (zero `natListReverse`). -/
def parseTagN0List : Nat → ByteList → ParseNatList
  | 0, s => { ok := true, vals := .nil, rest := s }
  | n + 1, s =>
    let p := parseTagN0Small s
    match p.ok with
    | false => { ok := false, vals := .nil, rest := s }
    | true =>
      let pRest := parseTagN0List n p.rest
      match pRest.ok with
      | false => { ok := false, vals := .nil, rest := s }
      | true => { ok := true, vals := .cons p.val pRest.vals, rest := pRest.rest }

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

/-- First-order structurally recursive Ixon v5 universe decoder (`IxCK/Ixon/Codec.lean:473-498`,
zero `&&` join points, zero upfront `let fail`). -/
def parseWUnivFuel : Nat → ByteList → ParseWUniv
  | 0, s => { ok := false, val := .zero, rest := s }
  | fuel + 1, s =>
    let t := parseTagN2 s
    match t.ok with
    | false => { ok := false, val := .zero, rest := s }
    | true =>
      match t.hi32 with
      | _ + 1 => { ok := false, val := .zero, rest := s }
      | 0 =>
        match t.flag with
        | 0 =>
          match t.lo32 with
          | 0 => { ok := true, val := .zero, rest := t.rest }
          | k + 1 =>
            let base := parseWUnivFuel fuel t.rest
            match base.ok with
            | true => { ok := true, val := wUnivAddSucc (Nat.succ k) base.val, rest := base.rest }
            | false => { ok := false, val := .zero, rest := s }
        | 1 =>
          let a := parseWUnivFuel fuel t.rest
          match a.ok with
          | false => { ok := false, val := .zero, rest := s }
          | true =>
            let b := parseWUnivFuel fuel a.rest
            match b.ok with
            | true => { ok := true, val := .max a.val b.val, rest := b.rest }
            | false => { ok := false, val := .zero, rest := s }
        | 2 =>
          let a := parseWUnivFuel fuel t.rest
          match a.ok with
          | false => { ok := false, val := .zero, rest := s }
          | true =>
            let b := parseWUnivFuel fuel a.rest
            match b.ok with
            | true => { ok := true, val := .imax a.val b.val, rest := b.rest }
            | false => { ok := false, val := .zero, rest := s }
        | 3 => { ok := true, val := .var t.lo32, rest := t.rest }
        | _ => { ok := false, val := .zero, rest := s }

/-- Parse result for `WExpr` (with 1-pass accumulated `WConstRefs`). -/
structure ParseWExpr where
  ok : Bool
  val : WExpr
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse result for a list of `WExpr` (with 1-pass accumulated `WConstRefs`). -/
structure ParseWExprList where
  ok : Bool
  vals : List WExpr
  refs : WConstRefs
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

/-- Out-of-line universe-argument decoder for polymorphic `.ref` (`lo32 > 0`), keeping
7-word unboxed `ParseNatList` columns out of hot `parseWRef` and `parseWExprFuel`. -/
def parseWRefPoly (refIdx nUnivs : Nat) (acc : WConstRefs) (s : ByteList) : ParseWExpr :=
  let pUs := parseTagN0List nUnivs s
  match pUs.ok with
  | true => { ok := true, val := .ref refIdx pUs.vals, refs := acc, rest := pUs.rest }
  | false => { ok := false, val := .sort 0, refs := acc, rest := s }

/-- Out-of-line `.ref` decoder (`flag == 2`), keeping `parseTagN0` (7-word `ParseTag`) and
`recordConstRefIdx` out of hot `parseWExprFuel`. -/
def parseWRef (nUnivs : Nat) (acc : WConstRefs) (s : ByteList) : ParseWExpr :=
  let pRef := parseTagN0Small s
  match pRef.ok with
  | false => { ok := false, val := .sort 0, refs := acc, rest := s }
  | true =>
    let acc' := recordConstRefIdx acc pRef.val
    match nUnivs with
    | 0 => { ok := true, val := .ref pRef.val .nil, refs := acc', rest := pRef.rest }
    | n + 1 => parseWRefPoly pRef.val (Nat.succ n) acc' pRef.rest

mutual

/-- First-order structurally recursive Ixon v5 expression decoder (`IxCK/Ixon/Codec.lean:783-848`)
with fused 1-pass `WConstRefs` collection and a compact 4-call hot dispatch (`parseTagN4`,
`parseWRef`, `parseWAppHeadFuel`, `parseWExprWarmFuel`) keeping `parseWExprFuel` minimal-width
with zero `ParseWExpr`/`WExpr` loads on leaf arms (`0` `.sort`, `1` `.var`, `11` `.share`). -/
def parseWExprFuel : Nat → WConstRefs → ByteList → ParseWExpr
  | 0, acc, s => { ok := false, val := .sort 0, refs := acc, rest := s }
  | fuel + 1, acc, s =>
    let t := parseTagN4 s
    match t.ok with
    | false => { ok := false, val := .sort 0, refs := acc, rest := s }
    | true =>
      match t.hi32 with
      | _ + 1 => { ok := false, val := .sort 0, refs := acc, rest := s }
      | 0 =>
        match t.flag with
        | 0 => { ok := true, val := .sort t.lo32, refs := acc, rest := t.rest }
        | 1 => { ok := true, val := .var t.lo32, refs := acc, rest := t.rest }
        | 7 =>
          match t.lo32 with
          | 0 => { ok := false, val := .sort 0, refs := acc, rest := s }
          | n + 1 => parseWAppHeadFuel fuel (Nat.succ n) acc t.rest
        | 11 => { ok := true, val := .share t.lo32, refs := acc, rest := t.rest }
        | _ => parseWExprWarmFuel fuel t.flag t.lo32 acc t.rest

/-- Decode the canonical non-`.app` head of an application spine (`flag == 7`) and delegate
argument folding to `parseWAppFoldFuel` (shares the exact 2-call profile of `parseWAppFoldFuel`). -/
def parseWAppHeadFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr
  | 0, _, acc, s => { ok := false, val := .sort 0, refs := acc, rest := s }
  | fuel + 1, n, acc, s =>
    let pBase := parseWExprFuel fuel acc s
    match pBase.ok with
    | false => { ok := false, val := .sort 0, refs := acc, rest := s }
    | true =>
      match pBase.val with
      | .app _ _ => { ok := false, val := .sort 0, refs := acc, rest := s }
      | _ => parseWAppFoldFuel fuel n pBase.refs pBase.val pBase.rest

/-- Warm expression decoder handling `.ref` (`2`), `.lam` (`8`), and `.all` (`9`), delegating
ice-cold arms (`3` `.recur`, `4` `.prj`, `5` `.str`, `6` `.nat`, `10` `.letE`) to
`parseWExprColdFuel`. Keeping `.ref` out of `parseWExprFuel` shrinks the hottest decoder chip
and prevents `InlineFuse` from re-inlining `parseWRef`/`parseWExprWarmFuel` into `parseWExprFuel`. -/
def parseWExprWarmFuel : Nat → Nat → Nat → WConstRefs → ByteList → ParseWExpr
  | 0, _, _, acc, s => { ok := false, val := .sort 0, refs := acc, rest := s }
  | fuel + 1, flag, lo32, acc, s =>
    match flag with
    | 2 => parseWRef lo32 acc s
    | 8 =>
      match lo32 with
      | 0 => { ok := false, val := .sort 0, refs := acc, rest := s }
      | n + 1 => parseWLamFoldFuel fuel (Nat.succ n) acc s
    | 9 =>
      match lo32 with
      | 0 => { ok := false, val := .sort 0, refs := acc, rest := s }
      | n + 1 => parseWAllFoldFuel fuel (Nat.succ n) acc s
    | _ => parseWExprColdFuel fuel flag lo32 acc s

/-- Out-of-line cold expression decoder handling `.recur` (`3`), `.prj` (`4`), `.str` (`5`),
`.nat` (`6`), and `.letE` (`10`). -/
def parseWExprColdFuel : Nat → Nat → Nat → WConstRefs → ByteList → ParseWExpr
  | 0, _, _, acc, s => { ok := false, val := .sort 0, refs := acc, rest := s }
  | fuel + 1, flag, lo32, acc, s =>
    match flag with
    | 3 =>
      let pRec := parseTagN0Small s
      match pRec.ok with
      | false => { ok := false, val := .sort 0, refs := acc, rest := s }
      | true =>
        let pUs := parseTagN0List lo32 pRec.rest
        match pUs.ok with
        | true => { ok := true, val := .recur pRec.val pUs.vals, refs := acc, rest := pUs.rest }
        | false => { ok := false, val := .sort 0, refs := acc, rest := s }
    | 4 =>
      let pTy := parseTagN0Small s
      match pTy.ok with
      | false => { ok := false, val := .sort 0, refs := acc, rest := s }
      | true =>
        let pVal := parseWExprFuel fuel (recordConstRefIdx acc pTy.val) pTy.rest
        match pVal.ok with
        | true =>
          { ok := true, val := .prj pTy.val (.prjTail lo32 pVal.val),
            refs := pVal.refs, rest := pVal.rest }
        | false => { ok := false, val := .sort 0, refs := acc, rest := s }
    | 5 => { ok := true, val := .str lo32, refs := recordStrBlobRefIdx acc lo32, rest := s }
    | 6 => { ok := true, val := .nat lo32, refs := recordNatBlobRefIdx acc lo32, rest := s }
    | 10 =>
      match Nat.blt lo32 16 with
      | false => { ok := false, val := .sort 0, refs := acc, rest := s }
      | true =>
        let pTy := parseWExprFuel fuel acc s
        match pTy.ok with
        | false => { ok := false, val := .sort 0, refs := acc, rest := s }
        | true =>
          let pVal := parseWExprFuel fuel pTy.refs pTy.rest
          match pVal.ok with
          | false => { ok := false, val := .sort 0, refs := acc, rest := s }
          | true =>
            let pBody := parseWExprFuel fuel pVal.refs pVal.rest
            match pBody.ok with
            | true =>
              { ok := true,
                val := .letE lo32 (.letTail pTy.val (.letTail pVal.val pBody.val)),
                refs := pBody.refs, rest := pBody.rest }
            | false => { ok := false, val := .sort 0, refs := acc, rest := s }
    | _ => { ok := false, val := .sort 0, refs := acc, rest := s }

/-- Parse `n` application arguments sequentially and left-fold `.app` directly onto `baseAcc`
while threading 1-pass `WConstRefs`. -/
def parseWAppFoldFuel : Nat → Nat → WConstRefs → WExpr → ByteList → ParseWExpr
  | 0, _, rAcc, _, s => { ok := false, val := .sort 0, refs := rAcc, rest := s }
  | _ + 1, 0, rAcc, baseAcc, s => { ok := true, val := baseAcc, refs := rAcc, rest := s }
  | fuel + 1, n + 1, rAcc, baseAcc, s =>
    let pArg := parseWExprFuel fuel rAcc s
    match pArg.ok with
    | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
    | true =>
      let acc' : WExpr := .app baseAcc pArg.val
      match n with
      | 0 => { ok := true, val := acc', refs := pArg.refs, rest := pArg.rest }
      | m + 1 => parseWAppFoldFuel fuel (Nat.succ m) pArg.refs acc' pArg.rest

/-- Parse `n` lambda binder types followed by a canonical non-`.lam` body and right-fold `.lam`
directly while threading 1-pass `WConstRefs` (zero `&&` join points). -/
def parseWLamFoldFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr
  | 0, _, rAcc, s => { ok := false, val := .sort 0, refs := rAcc, rest := s }
  | fuel + 1, 0, rAcc, s =>
    let pBody := parseWExprFuel fuel rAcc s
    match pBody.ok with
    | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
    | true =>
      match pBody.val with
      | .lam _ _ => { ok := false, val := .sort 0, refs := rAcc, rest := s }
      | _ => pBody
  | fuel + 1, n + 1, rAcc, s =>
    let pTy := parseWExprFuel fuel rAcc s
    match pTy.ok with
    | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
    | true =>
      match n with
      | 0 =>
        let pBody := parseWExprFuel fuel pTy.refs pTy.rest
        match pBody.ok with
        | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
        | true =>
          match pBody.val with
          | .lam _ _ => { ok := false, val := .sort 0, refs := rAcc, rest := s }
          | _ => { ok := true, val := .lam pTy.val pBody.val, refs := pBody.refs, rest := pBody.rest }
      | m + 1 =>
        let pRest := parseWLamFoldFuel fuel (Nat.succ m) pTy.refs pTy.rest
        match pRest.ok with
        | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
        | true => { ok := true, val := .lam pTy.val pRest.val, refs := pRest.refs, rest := pRest.rest }

/-- Parse `n` forall binder types followed by a canonical non-`.all` body and right-fold `.all`
directly while threading 1-pass `WConstRefs` (zero `&&` join points). -/
def parseWAllFoldFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr
  | 0, _, rAcc, s => { ok := false, val := .sort 0, refs := rAcc, rest := s }
  | fuel + 1, 0, rAcc, s =>
    let pBody := parseWExprFuel fuel rAcc s
    match pBody.ok with
    | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
    | true =>
      match pBody.val with
      | .all _ _ => { ok := false, val := .sort 0, refs := rAcc, rest := s }
      | _ => pBody
  | fuel + 1, n + 1, rAcc, s =>
    let pTy := parseWExprFuel fuel rAcc s
    match pTy.ok with
    | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
    | true =>
      match n with
      | 0 =>
        let pBody := parseWExprFuel fuel pTy.refs pTy.rest
        match pBody.ok with
        | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
        | true =>
          match pBody.val with
          | .all _ _ => { ok := false, val := .sort 0, refs := rAcc, rest := s }
          | _ => { ok := true, val := .all pTy.val pBody.val, refs := pBody.refs, rest := pBody.rest }
      | m + 1 =>
        let pRest := parseWAllFoldFuel fuel (Nat.succ m) pTy.refs pTy.rest
        match pRest.ok with
        | false => { ok := false, val := .sort 0, refs := rAcc, rest := s }
        | true => { ok := true, val := .all pTy.val pRest.val, refs := pRest.refs, rest := pRest.rest }

/-- Parse `count` expressions sequentially under shared recursion fuel, threading 1-pass `WConstRefs`. -/
def parseWExprListFuel : Nat → Nat → WConstRefs → ByteList → ParseWExprList
  | 0, _, rAcc, s => { ok := false, vals := [], refs := rAcc, rest := s }
  | _ + 1, 0, rAcc, s => { ok := true, vals := [], refs := rAcc, rest := s }
  | fuel + 1, n + 1, rAcc, s =>
    let pHead := parseWExprFuel fuel rAcc s
    match pHead.ok with
    | false => { ok := false, vals := [], refs := rAcc, rest := s }
    | true =>
      let pTail := parseWExprListFuel fuel n pHead.refs pHead.rest
      match pTail.ok with
      | true => { ok := true, vals := pHead.val :: pTail.vals, refs := pTail.refs, rest := pTail.rest }
      | false => { ok := false, vals := [], refs := rAcc, rest := s }

end

/-- Valid `DefAsserts` 4-bit code (`IxCK/Ixon/Types/Modes.lean:354-365`): `{0, 1, 2, 4, 5, 6}`
(single `match`, zero `||` join points). -/
def validDefAssertsCode (c : Nat) : Bool :=
  match c with
  | 0 | 1 | 2 | 4 | 5 | 6 => true
  | _ => false

/-- Valid `AllMode` 5-bit code (`IxCK/Ixon/Types/Modes.lean:167-171`): `< 32` and `c % 8 != 7`
(direct pattern match, zero `splitByte8` guess call and zero `&&` join points). -/
def validAllModeCode (c : Nat) : Bool :=
  match Nat.blt c 32 with
  | false => false
  | true =>
    match c with
    | 7 | 15 | 23 | 31 => false
    | _ => true

/-- Parse result for `WDef` (with 1-pass accumulated `WConstRefs`). -/
structure ParseWDef where
  ok : Bool
  val : WDef
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWDef (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWDef :=
  let fail : ParseWDef := { ok := false, val := default, refs := acc, rest := s }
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
        let pTyp := parseWExprFuel fuel acc pLvls.rest
        match pTyp.ok with
        | false => fail
        | true =>
          let pVal := parseWExprFuel fuel pTyp.refs pTyp.rest
          match pVal.ok with
          | false => fail
          | true =>
            { ok := true
              val := { kind, safety, assertsCode, lvls := pLvls.val, typ := pTyp.val, value := pVal.val }
              refs := pVal.refs
              rest := pVal.rest }

structure ParseWRecRules where
  ok : Bool
  vals : List WRecRule
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRecRules (fuel : Nat) (acc : WConstRefs) : Nat → ByteList → ParseWRecRules
  | 0, s => { ok := true, vals := [], refs := acc, rest := s }
  | n + 1, s =>
    let fail : ParseWRecRules := { ok := false, vals := [], refs := acc, rest := s }
    let pFields := parseTagN0Small s
    match pFields.ok with
    | false => fail
    | true =>
      let pRhs := parseWExprFuel fuel acc pFields.rest
      match pRhs.ok with
      | false => fail
      | true =>
        let pRest := parseWRecRules fuel pRhs.refs n pRhs.rest
        match pRest.ok with
        | false => fail
        | true =>
          { ok := true, vals := { fields := pFields.val, rhs := pRhs.val } :: pRest.vals,
            refs := pRest.refs, rest := pRest.rest }

structure ParseWRec where
  ok : Bool
  val : WRec
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRec (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWRec :=
  let fail : ParseWRec := { ok := false, val := default, refs := acc, rest := s }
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
              let pTyp := parseWExprFuel fuel acc pMinors.rest
              match pTyp.ok with
              | false => fail
              | true =>
                let pNumRules := parseTagN0Small pTyp.rest
                match pNumRules.ok with
                | false => fail
                | true =>
                  let pRules := parseWRecRules fuel pTyp.refs pNumRules.val pNumRules.rest
                  match pRules.ok with
                  | false => fail
                  | true =>
                    { ok := true
                      val := {
                        k, isUnsafe, lvls := pLvls.val, params := pParams.val,
                        indices := pIndices.val, motives := pMotives.val,
                        minors := pMinors.val, typ := pTyp.val, rules := pRules.vals
                      }
                      refs := pRules.refs
                      rest := pRules.rest }

structure ParseWAxiom where
  ok : Bool
  val : WAxiom
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWAxiom (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWAxiom :=
  let fail : ParseWAxiom := { ok := false, val := default, refs := acc, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pTyp := parseWExprFuel fuel acc pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true
          val := { isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val, typ := pTyp.val }
          refs := pTyp.refs
          rest := pTyp.rest }

structure ParseWQuot where
  ok : Bool
  val : WQuot
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWQuot (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWQuot :=
  let fail : ParseWQuot := { ok := false, val := default, refs := acc, rest := s }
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
      let pTyp := parseWExprFuel fuel acc pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true, val := { kind, lvls := pLvls.val, typ := pTyp.val },
          refs := pTyp.refs, rest := pTyp.rest }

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
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtor (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWCtor :=
  let fail : ParseWCtor := { ok := false, val := default, refs := acc, rest := s }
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
              let pTyp := parseWExprFuel fuel acc pModes.rest
              match pTyp.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe, lvls := pLvls.val, cidx := pCidx.val,
                    params := pParams.val, fields := pFields.val,
                    listedModes, fieldModes := pModes.modes, typ := pTyp.val
                  }
                  refs := pTyp.refs
                  rest := pTyp.rest }

structure ParseWCtors where
  ok : Bool
  vals : List WCtor
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtors (fuel : Nat) (acc : WConstRefs) : Nat → ByteList → ParseWCtors
  | 0, s => { ok := true, vals := [], refs := acc, rest := s }
  | n + 1, s =>
    let fail : ParseWCtors := { ok := false, vals := [], refs := acc, rest := s }
    let pC := parseWCtor fuel acc s
    match pC.ok with
    | false => fail
    | true =>
      let pRest := parseWCtors fuel pC.refs n pC.rest
      match pRest.ok with
      | false => fail
      | true => { ok := true, vals := pC.val :: pRest.vals, refs := pRest.refs, rest := pRest.rest }

structure ParseWInd where
  ok : Bool
  val : WInd
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWInd (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWInd :=
  let fail : ParseWInd := { ok := false, val := default, refs := acc, rest := s }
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
          let pTyp := parseWExprFuel fuel acc pIndices.rest
          match pTyp.ok with
          | false => fail
          | true =>
            let pNumCtors := parseTagN0Small pTyp.rest
            match pNumCtors.ok with
            | false => fail
            | true =>
              let pCtors := parseWCtors fuel pTyp.refs pNumCtors.val pNumCtors.rest
              match pCtors.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val,
                    params := pParams.val, indices := pIndices.val,
                    typ := pTyp.val, ctors := pCtors.vals
                  }
                  refs := pCtors.refs
                  rest := pCtors.rest }

structure ParseWMutConsts where
  ok : Bool
  vals : List WMutConst
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- True iff every entry of `ms` is `.defn`. -/
def wMutConstsAllDefn : List WMutConst → Bool
  | [] => true
  | .defn _ :: rest => wMutConstsAllDefn rest
  | .indc _ :: _ | .recr _ :: _ => false

/-- True iff `ms` contains zero `.defn` entries (every entry is `.indc` or `.recr`). -/
def wMutConstsNoDefn : List WMutConst → Bool
  | [] => true
  | .defn _ :: _ => false
  | .indc _ :: rest | .recr _ :: rest => wMutConstsNoDefn rest

/-- True iff `ms` is homogeneous: either all `.defn` or all `.indc`/`.recr` (never mixed). -/
def wMutConstsHomogeneous (ms : List WMutConst) : Bool :=
  wMutConstsAllDefn ms || wMutConstsNoDefn ms

/-- Parse `n` `WMutConst` entries enforcing fail-closed block homogeneity:
`mode = 0` (undecided), `mode = 1` (all `.defn`), `mode = 2` (all `.indc`/`.recr`).
Any block mixing `.defn` (tag `0`) with `.indc`/`.recr` (tags `1`/`2`) is rejected. -/
def parseWMutConstsAux (fuel : Nat) (acc : WConstRefs) (mode : Nat) : Nat → ByteList → ParseWMutConsts
  | 0, s => { ok := true, vals := [], refs := acc, rest := s }
  | n + 1, s =>
    let fail : ParseWMutConsts := { ok := false, vals := [], refs := acc, rest := s }
    let pTag := parseU8 s
    match pTag.ok with
    | false => fail
    | true =>
      match pTag.val with
      | 0 =>
        match Nat.beq mode 2 with
        | true => fail
        | false =>
          let pD := parseWDef fuel acc pTag.rest
          match pD.ok with
          | false => fail
          | true =>
            let pRest := parseWMutConstsAux fuel pD.refs 1 n pD.rest
            match pRest.ok with
            | false => fail
            | true => { ok := true, vals := .defn pD.val :: pRest.vals, refs := pRest.refs, rest := pRest.rest }
      | 1 =>
        match Nat.beq mode 1 with
        | true => fail
        | false =>
          let pI := parseWInd fuel acc pTag.rest
          match pI.ok with
          | false => fail
          | true =>
            let pRest := parseWMutConstsAux fuel pI.refs 2 n pI.rest
            match pRest.ok with
            | false => fail
            | true => { ok := true, vals := .indc pI.val :: pRest.vals, refs := pRest.refs, rest := pRest.rest }
      | 2 =>
        match Nat.beq mode 1 with
        | true => fail
        | false =>
          let pR := parseWRec fuel acc pTag.rest
          match pR.ok with
          | false => fail
          | true =>
            let pRest := parseWMutConstsAux fuel pR.refs 2 n pR.rest
            match pRest.ok with
            | false => fail
            | true => { ok := true, vals := .recr pR.val :: pRest.vals, refs := pRest.refs, rest := pRest.rest }
      | _ => fail

def parseWMutConsts (fuel : Nat) (acc : WConstRefs) (n : Nat) (s : ByteList) : ParseWMutConsts :=
  parseWMutConstsAux fuel acc 0 n s

theorem parseWMutConstsAux_allDefn : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts},
    parseWMutConstsAux fuel acc 1 n s = res → res.ok = true →
    wMutConstsAllDefn res.vals = true
  | _, 0, _, _, _, h, _ => by
    simp only [parseWMutConstsAux] at h; subst h; rfl
  | fuel, n + 1, acc, s, res, h, ht => by
    unfold parseWMutConstsAux at h; dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      match htv : pTag.val with
      | 0 =>
        simp only [htv] at h
        generalize hpDDef : parseWDef fuel acc pTag.rest = pD at h
        cases hpDOk : pD.ok with
        | false => simp only [hpDOk] at h; subst h; cases ht
        | true =>
          simp only [hpDOk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pD.refs 1 n pD.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsAllDefn]
            exact parseWMutConstsAux_allDefn fuel n hpRestDef hpRestOk
      | 1 => simp only [htv] at h; subst h; cases ht
      | 2 => simp only [htv] at h; subst h; cases ht
      | _ + 3 => simp only [htv] at h; subst h; cases ht

theorem parseWMutConstsAux_noDefn : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts},
    parseWMutConstsAux fuel acc 2 n s = res → res.ok = true →
    wMutConstsNoDefn res.vals = true
  | _, 0, _, _, _, h, _ => by
    simp only [parseWMutConstsAux] at h; subst h; rfl
  | fuel, n + 1, acc, s, res, h, ht => by
    unfold parseWMutConstsAux at h; dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      match htv : pTag.val with
      | 0 => simp only [htv] at h; subst h; cases ht
      | 1 =>
        simp only [htv] at h
        generalize hpIDef : parseWInd fuel acc pTag.rest = pI at h
        cases hpIOk : pI.ok with
        | false => simp only [hpIOk] at h; subst h; cases ht
        | true =>
          simp only [hpIOk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pI.refs 2 n pI.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsNoDefn]
            exact parseWMutConstsAux_noDefn fuel n hpRestDef hpRestOk
      | 2 =>
        simp only [htv] at h
        generalize hpRDef : parseWRec fuel acc pTag.rest = pR at h
        cases hpROk : pR.ok with
        | false => simp only [hpROk] at h; subst h; cases ht
        | true =>
          simp only [hpROk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pR.refs 2 n pR.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsNoDefn]
            exact parseWMutConstsAux_noDefn fuel n hpRestDef hpRestOk
      | _ + 3 => simp only [htv] at h; subst h; cases ht

theorem parseWMutConsts_homogeneous {fuel n : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts}
    (h : parseWMutConsts fuel acc n s = res) (ht : res.ok = true) :
    wMutConstsHomogeneous res.vals = true := by
  unfold parseWMutConsts at h
  cases n with
  | zero =>
    simp only [parseWMutConstsAux] at h; subst h; rfl
  | succ n =>
    unfold parseWMutConstsAux at h; dsimp only at h
    generalize hpTagDef : parseU8 s = pTag at h
    cases hpTagOk : pTag.ok with
    | false => simp only [hpTagOk] at h; subst h; cases ht
    | true =>
      simp only [hpTagOk] at h
      match htv : pTag.val with
      | 0 =>
        simp only [htv] at h
        generalize hpDDef : parseWDef fuel acc pTag.rest = pD at h
        cases hpDOk : pD.ok with
        | false => simp only [hpDOk] at h; subst h; cases ht
        | true =>
          simp only [hpDOk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pD.refs 1 n pD.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsHomogeneous, wMutConstsAllDefn,
              parseWMutConstsAux_allDefn fuel n hpRestDef hpRestOk, Bool.true_or]
      | 1 =>
        simp only [htv] at h
        generalize hpIDef : parseWInd fuel acc pTag.rest = pI at h
        cases hpIOk : pI.ok with
        | false => simp only [hpIOk] at h; subst h; cases ht
        | true =>
          simp only [hpIOk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pI.refs 2 n pI.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsHomogeneous, wMutConstsNoDefn,
              parseWMutConstsAux_noDefn fuel n hpRestDef hpRestOk, Bool.or_true]
      | 2 =>
        simp only [htv] at h
        generalize hpRDef : parseWRec fuel acc pTag.rest = pR at h
        cases hpROk : pR.ok with
        | false => simp only [hpROk] at h; subst h; cases ht
        | true =>
          simp only [hpROk] at h
          generalize hpRestDef : parseWMutConstsAux fuel pR.refs 2 n pR.rest = pRest at h
          cases hpRestOk : pRest.ok with
          | false => simp only [hpRestOk] at h; subst h; cases ht
          | true =>
            simp only [hpRestOk] at h; subst h
            simp only [wMutConstsHomogeneous, wMutConstsNoDefn,
              parseWMutConstsAux_noDefn fuel n hpRestDef hpRestOk, Bool.or_true]
      | _ + 3 => simp only [htv] at h; subst h; cases ht

structure ParseWConstInfo where
  ok : Bool
  val : WConstInfo
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWConstFlag13 (fuel tag : Nat) (acc : WConstRefs) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, refs := acc, rest := s }
  match tag with
  | 0 =>
    let p := parseWDef fuel acc s
    match p.ok with
    | true => { ok := true, val := .defn p.val, refs := p.refs, rest := p.rest }
    | false => fail
  | 1 =>
    let p := parseWRec fuel acc s
    match p.ok with
    | true => { ok := true, val := .recr p.val, refs := p.refs, rest := p.rest }
    | false => fail
  | 2 =>
    let p := parseWAxiom fuel acc s
    match p.ok with
    | true => { ok := true, val := .axio p.val, refs := p.refs, rest := p.rest }
    | false => fail
  | 3 =>
    let p := parseWQuot fuel acc s
    match p.ok with
    | true => { ok := true, val := .quot p.val, refs := p.refs, rest := p.rest }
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
        | true => { ok := true, val := .cPrj pIdx.val pCidx.val pBlk.addr, refs := acc, rest := pBlk.rest }
        | false => fail
  | 5 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .rPrj pIdx.val pBlk.addr, refs := acc, rest := pBlk.rest }
      | false => fail
  | 6 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .iPrj pIdx.val pBlk.addr, refs := acc, rest := pBlk.rest }
      | false => fail
  | 7 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrWords pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .dPrj pIdx.val pBlk.addr, refs := acc, rest := pBlk.rest }
      | false => fail
  | _ => fail

def parseWConstInfo (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, refs := acc, rest := s }
  let t := parseTagN4 s
  match t.ok && Nat.beq t.hi32 0 with
  | false => fail
  | true =>
    match t.flag with
    | 12 =>
      -- FLAG_MUTS (0xC)
      let pMuts := parseWMutConsts fuel acc t.lo32 t.rest
      match pMuts.ok with
      | true => { ok := true, val := .muts pMuts.vals, refs := pMuts.refs, rest := pMuts.rest }
      | false => fail
    | 13 =>
      -- FLAG (0xD)
      parseWConstFlag13 fuel t.lo32 acc t.rest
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

/-- Cold `.ifAllZero` arm outlined out of `parseWBinderNode` so the hot
`never`/`zero`/`undecided`/`share` binder-node paths stay narrow in Aiur. -/
def parseWBinderNodeIfAllZero (modeCode : Nat) (rest : ByteList) : ParseWBinderNode :=
  let pCnt := parseTagN0Small rest
  match pCnt.ok with
  | false => { ok := false, val := .never 0, rest := rest }
  | true =>
    let pPs := parseTagN0List pCnt.val pCnt.rest
    match pPs.ok with
    | true => { ok := true, val := .ifAllZero pPs.vals modeCode, rest := pPs.rest }
    | false => { ok := false, val := .never 0, rest := rest }

/-- Out-of-line cold binder-node decoder (`b ∉ {0, 1, 3}`), keeping `splitByte8`,
`validAllModeCode`, and `.ifAllZero` out of the hot `parseWBinderNodeList` loop. -/
def parseWBinderNodeCold (b : Nat) (rest : ByteList) : ParseWBinderNode :=
  let sp := splitByte8 b
  let modeCode := sp.q
  let tag := sp.r
  match validAllModeCode modeCode with
  | false => { ok := false, val := .never 0, rest := rest }
  | true =>
    match tag with
    | 0 => { ok := true, val := .never modeCode, rest := rest }
    | 1 => { ok := true, val := .zero modeCode, rest := rest }
    | 2 => parseWBinderNodeIfAllZero modeCode rest
    | 4 => { ok := true, val := .undecided modeCode, rest := rest }
    | _ => { ok := false, val := .never 0, rest := rest }

def parseWBinderNode (s : ByteList) : ParseWBinderNode :=
  let pB := parseU8 s
  match pB.ok with
  | false => { ok := false, val := .never 0, rest := s }
  | true =>
    match Nat.beq pB.val 0 with
    | true => { ok := true, val := .never 0, rest := pB.rest }
    | false =>
      match Nat.beq pB.val 1 with
      | true => { ok := true, val := .zero 0, rest := pB.rest }
      | false =>
        match Nat.beq pB.val 3 with
        | true =>
          let pV := parseTagN0Small pB.rest
          match pV.ok with
          | true => { ok := true, val := .share pV.val, rest := pV.rest }
          | false => { ok := false, val := .never 0, rest := pB.rest }
        | false => parseWBinderNodeCold pB.val pB.rest

structure ParseWBinderNodeList where
  ok : Bool
  vals : List WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNodeList : Nat → ByteList → ParseWBinderNodeList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pN := parseWBinderNode s
    match pN.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pRest := parseWBinderNodeList n pN.rest
      match pRest.ok with
      | true => { ok := true, vals := pN.val :: pRest.vals, rest := pRest.rest }
      | false => { ok := false, vals := [], rest := s }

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

/-- Parsed canonical Ixon v5 `WConstant` paired with 1-pass accumulated `usedRefs`
(`refsExact = true` iff `usedRefs` already equals the exact constant/blob ref set needed). -/
structure ParsedWConst where
  c : WConstant
  usedRefs : WConstRefs
  refsExact : Bool
  deriving BEq, DecidableEq, Repr

/-- Parse one complete canonical Ixon v5 `WConstant` and accumulate its `WConstRefs` in 1 pass,
rejecting trailing bytes (zero post-parse `collectWExprRefsFuel` pass). -/
def parseWConstantWithRefs (bs : ByteList) : Option ParsedWConst :=
  let fuel := wireParseFuel
  let pInfo := parseWConstInfo fuel emptyWConstRefs bs
  match pInfo.ok with
  | false => none
  | true =>
    let pNumShare := parseTagN0Small pInfo.rest
    match pNumShare.ok with
    | false => none
    | true =>
      let pSharing := parseWExprListFuel fuel pNumShare.val pInfo.refs pNumShare.rest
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
                        c := {
                          info := pInfo.val
                          sharing := pSharing.vals
                          refs := pRefs.vals
                          univs := pUnivs.vals
                          binders := pBinders.vals
                        }
                        usedRefs := pSharing.refs
                        refsExact := true
                      }
                    | .cons _ _ => none

/-- Parse one complete canonical Ixon v5 `WConstant`, rejecting trailing bytes. -/
def parseWConstantExact (bs : ByteList) : Option WConstant :=
  match parseWConstantWithRefs bs with
  | some pc => some pc.c
  | none => none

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

/-- Zero-allocation, zero-byte-count `WExpr` fast skipper result (for assumed `.thm`/`.opaq` proof skipping). -/
structure SkipExprFastRes where
  ok : Bool
  flag : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Skip `n` small `TagN(0)` integers without computing byte lengths. -/
def skipTagN0ListFast : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, s =>
    let p := parseTagN0Small s
    match p.ok with
    | false => { ok := false, rest := s }
    | true => skipTagN0ListFast n p.rest

mutual

/-- Zero-allocation, zero-byte-count canonical `WExpr` validator (exact structural parity with
`parseWExprFuel`, zero `&&` join points, cold arms `.prj`/`.letE` out-of-lined below `autoSplitFunSize`). -/
def skipWExprFastFuel : Nat → ByteList → SkipExprFastRes
  | 0, s => { ok := false, flag := 0, rest := s }
  | fuel + 1, s =>
    let t := parseTagN4 s
    match t.ok with
    | false => { ok := false, flag := 0, rest := s }
    | true =>
      match t.hi32 with
      | _ + 1 => { ok := false, flag := 0, rest := s }
      | 0 =>
        match t.flag with
        | 0 | 1 | 5 | 6 | 11 => { ok := true, flag := t.flag, rest := t.rest }
        | 2 | 3 =>
          let pRef := parseTagN0Small t.rest
          match pRef.ok with
          | false => { ok := false, flag := 0, rest := s }
          | true =>
            match t.lo32 with
            | 0 => { ok := true, flag := t.flag, rest := pRef.rest }
            | n + 1 =>
              let pUs := skipTagN0ListFast (Nat.succ n) pRef.rest
              match pUs.ok with
              | true => { ok := true, flag := t.flag, rest := pUs.rest }
              | false => { ok := false, flag := 0, rest := s }
        | 7 =>
          match t.lo32 with
          | 0 => { ok := false, flag := 0, rest := s }
          | n + 1 =>
            let pBase := skipWExprFastFuel fuel t.rest
            match pBase.ok with
            | false => { ok := false, flag := 0, rest := s }
            | true =>
              match Nat.beq pBase.flag 7 with
              | true => { ok := false, flag := 0, rest := s }
              | false =>
                let pArgs := skipWExprListFastFuel fuel (Nat.succ n) pBase.rest
                match pArgs.ok with
                | true => { ok := true, flag := 7, rest := pArgs.rest }
                | false => { ok := false, flag := 0, rest := s }
        | 8 | 9 =>
          match t.lo32 with
          | 0 => { ok := false, flag := 0, rest := s }
          | n + 1 =>
            let pBinders := skipWExprListFastFuel fuel (Nat.succ n) t.rest
            match pBinders.ok with
            | false => { ok := false, flag := 0, rest := s }
            | true =>
              let pBody := skipWExprFastFuel fuel pBinders.rest
              match pBody.ok with
              | false => { ok := false, flag := 0, rest := s }
              | true =>
                match Nat.beq pBody.flag t.flag with
                | true => { ok := false, flag := 0, rest := s }
                | false => { ok := true, flag := t.flag, rest := pBody.rest }
        | _ => skipWExprColdFastFuel fuel t.flag t.lo32 t.rest

/-- Cold arms (`.prj` = `4`, `.letE` = `10`) for `skipWExprFastFuel`. -/
def skipWExprColdFastFuel : Nat → Nat → Nat → ByteList → SkipExprFastRes
  | 0, _, _, s => { ok := false, flag := 0, rest := s }
  | fuel + 1, flag, lo32, s =>
    match flag with
    | 4 =>
      let pTy := parseTagN0Small s
      match pTy.ok with
      | false => { ok := false, flag := 0, rest := s }
      | true =>
        let pVal := skipWExprFastFuel fuel pTy.rest
        match pVal.ok with
        | true => { ok := true, flag := 4, rest := pVal.rest }
        | false => { ok := false, flag := 0, rest := s }
    | 10 =>
      match Nat.blt lo32 16 with
      | false => { ok := false, flag := 0, rest := s }
      | true =>
        let pTy := skipWExprFastFuel fuel s
        match pTy.ok with
        | false => { ok := false, flag := 0, rest := s }
        | true =>
          let pVal := skipWExprFastFuel fuel pTy.rest
          match pVal.ok with
          | false => { ok := false, flag := 0, rest := s }
          | true =>
            let pBody := skipWExprFastFuel fuel pVal.rest
            match pBody.ok with
            | true => { ok := true, flag := 10, rest := pBody.rest }
            | false => { ok := false, flag := 0, rest := s }
    | _ => { ok := false, flag := 0, rest := s }

/-- Skip `n` consecutive canonical `WExpr`s without allocating or counting bytes. -/
def skipWExprListFastFuel : Nat → Nat → ByteList → SkipRes
  | 0, _, s => { ok := false, rest := s }
  | _ + 1, 0, s => { ok := true, rest := s }
  | fuel + 1, n + 1, s =>
    let pHead := skipWExprFastFuel fuel s
    match pHead.ok with
    | false => { ok := false, rest := s }
    | true => skipWExprListFastFuel fuel n pHead.rest

end

/-- True iff `e` contains at least one `.share _` node. -/
def wExprHasShareFuel : Nat → WExpr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e with
    | .share _ => true
    | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .nat _ => false
    | .prj _ tail => wExprHasShareFuel fuel tail
    | .prjTail _ val => wExprHasShareFuel fuel val
    | .app f a =>
      match wExprHasShareFuel fuel f with
      | true => true
      | false => wExprHasShareFuel fuel a
    | .lam ty body =>
      match wExprHasShareFuel fuel ty with
      | true => true
      | false => wExprHasShareFuel fuel body
    | .all ty body =>
      match wExprHasShareFuel fuel ty with
      | true => true
      | false => wExprHasShareFuel fuel body
    | .letE _ args => wExprHasShareFuel fuel args
    | .letTail a b =>
      match wExprHasShareFuel fuel a with
      | true => true
      | false => wExprHasShareFuel fuel b

/-- Parse binder blocks keeping only root-0 (`d.typ`) and (when `keepShared = true`) shared
blocks, skipping proof-body (`index ≠ 0`) binder blocks without allocating `WBinderNode` lists. -/
def parseWBinderBlockListTypOnly (keepShared : Bool) : Nat → ByteList → ParseWBinderBlockList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pShared := parseU8 s
    match pShared.ok && Nat.ble pShared.val 1 with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pIdx := parseTagN0Small pShared.rest
      match pIdx.ok with
      | false => { ok := false, vals := [], rest := s }
      | true =>
        let pVar := parseTagN0Small pIdx.rest
        match pVar.ok with
        | false => { ok := false, vals := [], rest := s }
        | true =>
          let pCnt := parseTagN0Small pVar.rest
          match pCnt.ok with
          | false => { ok := false, vals := [], rest := s }
          | true =>
            let isShared := Nat.beq pShared.val 1
            let keep := match isShared with
              | true => keepShared
              | false => Nat.beq pIdx.val 0
            match keep with
            | false =>
              let pSkip := skipWBinderNodeList pCnt.val pCnt.rest
              match pSkip.ok with
              | false => { ok := false, vals := [], rest := s }
              | true => parseWBinderBlockListTypOnly keepShared n pSkip.rest
            | true =>
              let pNodes := parseWBinderNodeList pCnt.val pCnt.rest
              match pNodes.ok with
              | false => { ok := false, vals := [], rest := s }
              | true =>
                let pRest := parseWBinderBlockListTypOnly keepShared n pNodes.rest
                match pRest.ok with
                | false => { ok := false, vals := [], rest := s }
                | true =>
                  let blk : WBinderBlock := {
                    shared := isShared, index := pIdx.val,
                    variant := pVar.val, nodes := pNodes.vals
                  }
                  { ok := true, vals := blk :: pRest.vals, rest := pRest.rest }

/-- Parse a behind-frontier **assumed** canonical Ixon v5 `WConstant` with 1-pass `WConstRefs`:
for singleton `.thm` / `.opaq` records (whose proof bodies `d.value` are never checked), validates
and skips `d.value` (and proof-only `c.sharing` when `d.typ` has no `.share` nodes, plus proof
binder blocks `index ≠ 0`) with zero `WExpr` / `WBinderNode` allocation! All other constant kinds
delegate to `parseWConstantWithRefs`. -/
def parseWConstantAssumedWithRefs (bs : ByteList) : Option ParsedWConst :=
  let fuel := wireParseFuel
  let t := parseTagN4 bs
  match t.ok && Nat.beq t.hi32 0 && Nat.beq t.flag 13 && Nat.beq t.lo32 0 with
  | false => parseWConstantWithRefs bs
  | true =>
    let pFlags := parseU8 t.rest
    match pFlags.ok with
    | false => none
    | true =>
      let sp4 := splitTag4 pFlags.val
      let spQ := splitQuad sp4.r
      let assertsCode := sp4.q
      let kindCode := spQ.q
      let safetyCode := quadVal spQ.r
      match Nat.ble kindCode 2 && Nat.ble safetyCode 2 && validDefAssertsCode assertsCode with
      | false => none
      | true =>
        match kindCode with
        | 0 => parseWConstantWithRefs bs
        | _ =>
          let kind : WDefKind := match kindCode with | 1 => .opaq | _ => .thm
          let safety : WDefSafety := match spQ.r with | .q0 => .unsaf | .q1 => .safe | _ => .part
          let pLvls := parseTagN0Small pFlags.rest
          match pLvls.ok with
          | false => none
          | true =>
            let pTyp := parseWExprFuel fuel emptyWConstRefs pLvls.rest
            match pTyp.ok with
            | false => none
            | true =>
              let pValSkip := skipWExprFastFuel fuel pTyp.rest
              match pValSkip.ok with
              | false => none
              | true =>
                let pNumShare := parseTagN0Small pValSkip.rest
                match pNumShare.ok with
                | false => none
                | true =>
                  let typHasShare := wExprHasShareFuel fuel pTyp.val
                  let shareOpt : Option (List WExpr × ByteList) :=
                    match typHasShare with
                    | false =>
                      let pSk := skipWExprListFastFuel fuel pNumShare.val pNumShare.rest
                      match pSk.ok with
                      | true => some ([], pSk.rest)
                      | false => none
                    | true =>
                      let pSh := parseWExprListFuel fuel pNumShare.val emptyWConstRefs pNumShare.rest
                      match pSh.ok with
                      | true => some (pSh.vals, pSh.rest)
                      | false => none
                  match shareOpt with
                  | none => none
                  | some (sharingVals, afterShare) =>
                    let pNumRefs := parseTagN0Small afterShare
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
                              let pBinders := parseWBinderBlockListTypOnly typHasShare pNumBinders.val pNumBinders.rest
                              match pBinders.ok with
                              | false => none
                              | true =>
                                match pBinders.rest with
                                | .nil =>
                                  some {
                                    c := {
                                      info := .defn {
                                        kind, safety, assertsCode, lvls := pLvls.val,
                                        typ := pTyp.val, value := .sort 0
                                      }
                                      sharing := sharingVals
                                      refs := pRefs.vals
                                      univs := pUnivs.vals
                                      binders := pBinders.vals
                                    }
                                    usedRefs := pTyp.refs
                                    refsExact := !typHasShare
                                  }
                                | .cons _ _ => none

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
    | .prj tyIdx tail =>
      match tail with
      | .prjTail fIdx val => prependTagN4 4 fIdx (prependTagN0 tyIdx (prependWExprFuel fuel val rest))
      | _ => rest
    | .prjTail _ _ => rest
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
    | .letE hdr args =>
      match args with
      | .letTail ty tail2 =>
        match tail2 with
        | .letTail val body =>
          prependTagN4 10 hdr
            (prependWExprFuel fuel ty (prependWExprFuel fuel val (prependWExprFuel fuel body rest)))
        | _ => rest
      | _ => rest
    | .letTail _ _ => rest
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
O(1) `byAddr`, `byRole`, & `evProofSet` lookups and O(R) duplicate-address check built in one pass). -/
structure WRoleTable where
  version : Nat
  bound : List WRoleBinding
  evidence : List WRoleEvEntry
  byAddr : AddrNatTrie := .empty
  byRole : IdxDigestTree := .empty
  hasDupAddr : Bool := false
  evProofSet : AddrNatTrie := .empty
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
  evSet : AddrNatTrie
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvItems (evSet : AddrNatTrie) : Nat → ByteList → ParseRoleEvItems
  | 0, s => { ok := true, vals := [], evSet := evSet, rest := s }
  | n + 1, s =>
    let pTag := parseU8 s
    match pTag.ok with
    | false => { ok := false, vals := [], evSet := evSet, rest := s }
    | true =>
      match pTag.val with
      | 0 =>
        let pRest := parseRoleEvItems evSet n pTag.rest
        match pRest.ok with
        | true => { ok := true, vals := .defeq :: pRest.vals, evSet := pRest.evSet, rest := pRest.rest }
        | false => { ok := false, vals := [], evSet := evSet, rest := s }
      | 1 =>
        let pA := parseAddrWords pTag.rest
        match pA.ok with
        | false => { ok := false, vals := [], evSet := evSet, rest := s }
        | true =>
          let pRest := parseRoleEvItems (addrSetInsert evSet pA.addr) n pA.rest
          match pRest.ok with
          | true => { ok := true, vals := .proof pA.addr :: pRest.vals, evSet := pRest.evSet, rest := pRest.rest }
          | false => { ok := false, vals := [], evSet := evSet, rest := s }
      | _ => { ok := false, vals := [], evSet := evSet, rest := s }

structure ParseRoleEvEntries where
  ok : Bool
  vals : List WRoleEvEntry
  evSet : AddrNatTrie
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvEntries (evSet : AddrNatTrie) : Nat → ByteList → ParseRoleEvEntries
  | 0, s => { ok := true, vals := [], evSet := evSet, rest := s }
  | n + 1, s =>
    let pR := parseU8 s
    match pR.ok && Nat.blt pR.val 108 with
    | false => { ok := false, vals := [], evSet := evSet, rest := s }
    | true =>
      let pK := parseU8 pR.rest
      match pK.ok with
      | false => { ok := false, vals := [], evSet := evSet, rest := s }
      | true =>
        let pItems := parseRoleEvItems evSet pK.val pK.rest
        match pItems.ok with
        | false => { ok := false, vals := [], evSet := evSet, rest := s }
        | true =>
          let pRest := parseRoleEvEntries pItems.evSet n pItems.rest
          match pRest.ok with
          | true =>
            { ok := true, vals := { roleIdx := pR.val, items := pItems.vals } :: pRest.vals,
              evSet := pRest.evSet, rest := pRest.rest }
          | false => { ok := false, vals := [], evSet := evSet, rest := s }

/-- Canonical first-order decoder of the `0xE8 0x03` role-table binding section
(`IxCK/Kernel/Ixon/RoleTable.lean:181-194`), rejecting trailing bytes and
non-ascending role indices while populating radix indices `byAddr`, `byRole`, & `evProofSet` in one pass. -/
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
          let pEv := parseRoleEvEntries .empty m rest1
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
                  hasDupAddr := pBound.hasDupAddr,
                  evProofSet := pEv.evSet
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

/-- True iff `t` binds all 108 roles (`0..107`) in strictly ascending order (`D5`):
a strictly ascending list of indices `< 108` of length `108` bijects onto `0..107`. -/
def allRolesBoundB (t : WRoleTable) : Bool :=
  Nat.beq t.bound.length 108 && strictAscBindings 0 t.bound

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

/-- Monomorphic 4-byte little-endian chunk result (`val < 2^32`, stays native 1-column `Field`). -/
structure NatChunk4 where
  val : Nat
  lastByte : Nat
  count : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Read up to 4 little-endian bytes (`val < 2^32`) with explicit 1-level matches
(zero Lean `match_1` closures, zero `ByteList` shape pollution). -/
def takeNatChunk4 (bs : ByteList) : NatChunk4 :=
  match bs with
  | .nil => { val := 0, lastByte := 0, count := 0, rest := .nil }
  | .cons b0 r0 =>
    match r0 with
    | .nil => { val := b0, lastByte := b0, count := 1, rest := .nil }
    | .cons b1 r1 =>
      let v1 := Nat.add b0 (Nat.mul 256 b1)
      match r1 with
      | .nil => { val := v1, lastByte := b1, count := 2, rest := .nil }
      | .cons b2 r2 =>
        let v2 := Nat.add v1 (Nat.mul 65536 b2)
        match r2 with
        | .nil => { val := v2, lastByte := b2, count := 3, rest := .nil }
        | .cons b3 r3 =>
          { val := Nat.add v2 (Nat.mul 16777216 b3), lastByte := b3, count := 4, rest := r3 }

/-- Read up to 3 little-endian bytes (`val < 2^24`, so `2^32 * val < 2^56` fits in a native
56-bit `Field` without overflowing `Prog::check_u24`). -/
def takeNatChunk3 (bs : ByteList) : NatChunk4 :=
  match bs with
  | .nil => { val := 0, lastByte := 0, count := 0, rest := .nil }
  | .cons b0 r0 =>
    match r0 with
    | .nil => { val := b0, lastByte := b0, count := 1, rest := .nil }
    | .cons b1 r1 =>
      let v1 := Nat.add b0 (Nat.mul 256 b1)
      match r1 with
      | .nil => { val := v1, lastByte := b1, count := 2, rest := .nil }
      | .cons b2 r2 =>
        { val := Nat.add v1 (Nat.mul 65536 b2), lastByte := b2, count := 3, rest := r2 }

/-- Decode a canonical little-endian natural-number literal blob (`Ix.Kernel.Reader.canonicalNatural`)
in O(N) 8-byte 64-bit limbs: bytes 0..6 pack into a single `< 2^56` native `Field` (`4+3` bytes,
satisfying `check_u24`), byte 7 shifts by `2^56` in BigNat, and remaining limbs shift by `2^64`
(O(1) limb cons in `KernelPrim::klimbs_mul`), avoiding O(N²) byte-by-byte BigNat accumulation.
`fuel` is erased in `.peel` mode by `FuelErase`. -/
def decodeNatBlobResFuel : Nat → Bool → ByteList → NatBlobRes
  | 0, _, _ => .fail
  | fuel + 1, isFirst, bs =>
    let pLo := takeNatChunk4 bs
    match pLo.count with
    | 0 => .fail
    | _ =>
      match pLo.rest with
      | .nil =>
        if Nat.beq pLo.lastByte 0 && !(isFirst && Nat.beq pLo.count 1) then .fail
        else .ok pLo.val
      | .cons _ _ =>
        let pMid := takeNatChunk3 pLo.rest
        let lo7 := Nat.add pLo.val (Nat.mul 4294967296 pMid.val)
        match pMid.rest with
        | .nil =>
          if Nat.beq pMid.lastByte 0 then .fail
          else .ok lo7
        | .cons b7 r7 =>
          let w := Nat.add lo7 (Nat.mul 72057594037927936 b7)
          match r7 with
          | .nil =>
            if Nat.beq b7 0 then .fail
            else .ok w
          | .cons _ _ =>
            match decodeNatBlobResFuel fuel false r7 with
            | .fail => .fail
            | .ok hi => .ok (Nat.add w (Nat.mul 18446744073709551616 hi))

/-- Decode a canonical natural-number literal blob to monomorphic `NatBlobRes`. -/
def canonicalNatBlobRes (bs : ByteList) : NatBlobRes :=
  decodeNatBlobResFuel wireParseFuel true bs

/-- Decode a canonical natural-number literal blob to `Option Nat` (host/guard helper). -/
def canonicalNatBlob? (bs : ByteList) : Option Nat :=
  match canonicalNatBlobRes bs with
  | .ok n => some n
  | .fail => none

/-- True iff `b` is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8Cont (b : Nat) : Bool :=
  match Nat.ble 128 b with
  | false => false
  | true => Nat.blt b 192

/-- Valid second byte `b1` for a 3-byte UTF-8 sequence with leading byte `b0 ∈ [0xE0, 0xEF]`. -/
def utf8Byte3SecondOk (b0 b1 : Nat) : Bool :=
  match Nat.beq b0 224 with
  | true =>
    match Nat.ble 160 b1 with
    | true => Nat.blt b1 192
    | false => false
  | false =>
    match Nat.beq b0 237 with
    | true =>
      match Nat.ble 128 b1 with
      | true => Nat.blt b1 160
      | false => false
    | false => isUtf8Cont b1

/-- Valid second byte `b1` for a 4-byte UTF-8 sequence with leading byte `b0 ∈ [0xF0, 0xF4]`. -/
def utf8Byte4SecondOk (b0 b1 : Nat) : Bool :=
  match Nat.beq b0 240 with
  | true =>
    match Nat.ble 144 b1 with
    | true => Nat.blt b1 192
    | false => false
  | false =>
    match Nat.beq b0 244 with
    | true =>
      match Nat.ble 128 b1 with
      | true => Nat.blt b1 144
      | false => false
    | false => isUtf8Cont b1

mutual

/-- Single-pass `O(N)` RFC 3629 UTF-8 validator directly over `ByteList`: 1-arg tail-recursive
ASCII fast-path (`b0 < 128`, automatically memoized in Aiur) with cold multi-byte sequences
outlined to `validateUtf8Multi`, eliminating Lean `String.fromUTF8?`'s `O(N²)`
`ByteArray.validateUTF8` `List.length`/`List.get` scan. -/
def validateUtf8ByteList : ByteList → Bool
  | .nil => true
  | .cons b0 rest =>
    match Nat.blt b0 128 with
    | true => validateUtf8ByteList rest
    | false => validateUtf8Multi b0 rest

/-- Cold multi-byte RFC 3629 UTF-8 validator (`b0 ≥ 128`, 2/3/4-byte sequences, exact
overlong/surrogate/`> U+10FFFF` rejection matching `ByteArray.validateUTF8`). -/
def validateUtf8Multi (b0 : Nat) : ByteList → Bool
  | .nil => false
  | .cons b1 rest1 =>
    match Nat.ble 194 b0 with
    | false => false
    | true =>
      match Nat.blt b0 224 with
      | true =>
        match isUtf8Cont b1 with
        | true => validateUtf8ByteList rest1
        | false => false
      | false =>
        match rest1 with
        | .nil => false
        | .cons b2 rest2 =>
          match Nat.blt b0 240 with
          | true =>
            match utf8Byte3SecondOk b0 b1 with
            | false => false
            | true =>
              match isUtf8Cont b2 with
              | true => validateUtf8ByteList rest2
              | false => false
          | false =>
            match Nat.blt b0 245 with
            | false => false
            | true =>
              match rest2 with
              | .nil => false
              | .cons b3 rest3 =>
                match utf8Byte4SecondOk b0 b1 with
                | false => false
                | true =>
                  match isUtf8Cont b2 with
                  | false => false
                  | true =>
                    match isUtf8Cont b3 with
                    | true => validateUtf8ByteList rest3
                    | false => false

end

private theorem utf8EncodeChar_eq (c : Char) : String.utf8EncodeChar c =
    if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
    else if c.toNat ≤ 2047 then
      [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
    else if c.toNat ≤ 65535 then
      [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
        UInt8.ofNat (c.toNat % 64 + 128)]
    else
      [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl

private theorem utf8Encode_one {b0 : Nat} (h0 : b0 < 128) :
    ∃ ch : Char, String.utf8EncodeChar ch = [UInt8.ofNat b0] := by
  refine ⟨Char.ofNatAux b0 (Or.inl (by omega)), ?_⟩
  rw [utf8EncodeChar_eq]
  change (if b0 ≤ 127 then [UInt8.ofNat b0] else _) = [UInt8.ofNat b0]
  rw [ite_eq_left (by omega)]

private theorem utf8Encode_two {b0 b1 : Nat} (h0 : 194 ≤ b0) (h0' : b0 < 224)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) :
    ∃ ch : Char, String.utf8EncodeChar ch = [UInt8.ofNat b0, UInt8.ofNat b1] := by
  generalize hn : (b0 - 192) * 64 + (b1 - 128) = n
  refine ⟨Char.ofNatAux n (Or.inl (by omega)), ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then
    [UInt8.ofNat (n / 64 % 32 + 192), UInt8.ofNat (n % 64 + 128)] else _) =
    [UInt8.ofNat b0, UInt8.ofNat b1]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show n / 64 % 32 + 192 = b0 by omega,
    show n % 64 + 128 = b1 by omega]

private theorem utf8Encode_three {b0 b1 b2 : Nat} (h0 : 224 ≤ b0) (h0' : b0 < 240)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) (h2 : 128 ≤ b2) (h2' : b2 < 192)
    (hlo : 2048 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128))
    (hs : (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) < 55296 ∨
      57344 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)) :
    ∃ ch : Char, String.utf8EncodeChar ch =
      [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2] := by
  generalize hn : (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) = n at hlo hs ⊢
  have hv : n.isValidChar := by
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨Char.ofNatAux n hv, ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then _ else if n ≤ 65535 then
    [UInt8.ofNat (n / 4096 % 16 + 224), UInt8.ofNat (n / 64 % 64 + 128),
     UInt8.ofNat (n % 64 + 128)] else _) =
    [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show n / 4096 % 16 + 224 = b0 by omega,
    show n / 64 % 64 + 128 = b1 by omega,
    show n % 64 + 128 = b2 by omega]

private theorem utf8Encode_four {b0 b1 b2 b3 : Nat} (h0 : 240 ≤ b0) (h0' : b0 < 245)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) (h2 : 128 ≤ b2) (h2' : b2 < 192)
    (h3 : 128 ≤ b3) (h3' : b3 < 192)
    (hlo : 65536 ≤ (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128))
    (hhi : (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128) < 1114112) :
    ∃ ch : Char, String.utf8EncodeChar ch =
      [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] := by
  generalize hn : (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128) = n
    at hlo hhi ⊢
  refine ⟨Char.ofNatAux n (Or.inr ⟨by omega, hhi⟩), ?_⟩
  rw [utf8EncodeChar_eq]
  change (if n ≤ 127 then _ else if n ≤ 2047 then _ else if n ≤ 65535 then _ else
    [UInt8.ofNat (n / 262144 % 8 + 240), UInt8.ofNat (n / 4096 % 64 + 128),
     UInt8.ofNat (n / 64 % 64 + 128), UInt8.ofNat (n % 64 + 128)]) =
    [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show n / 262144 % 8 + 240 = b0 by omega,
    show n / 4096 % 64 + 128 = b1 by omega,
    show n / 64 % 64 + 128 = b2 by omega,
    show n % 64 + 128 = b3 by omega]

private theorem utf8NatBlt_eq_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem utf8NatBlt_eq_false_iff (a b : Nat) : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, utf8NatBlt_eq_true_iff]

private theorem isUtf8Cont_eq_true {b : Nat} (h : isUtf8Cont b = true) :
    128 ≤ b ∧ b < 192 := by
  unfold isUtf8Cont at h
  cases h1 : Nat.ble 128 b with
  | false => simp only [h1, Bool.false_eq_true] at h
  | true =>
    simp only [h1] at h
    exact ⟨Nat.le_of_ble_eq_true h1, (utf8NatBlt_eq_true_iff b 192).mp h⟩

private theorem utf8Byte3SecondOk_eq_true {b0 b1 : Nat}
    (h : utf8Byte3SecondOk b0 b1 = true) :
    128 ≤ b1 ∧ b1 < 192 ∧
      (b0 = 224 → 160 ≤ b1) ∧ (b0 = 237 → b1 < 160) := by
  unfold utf8Byte3SecondOk at h
  cases heq224 : Nat.beq b0 224 with
  | true =>
    simp only [heq224] at h
    have hb0 : b0 = 224 := Nat.eq_of_beq_eq_true heq224
    cases hge : Nat.ble 160 b1 with
    | false => simp only [hge, Bool.false_eq_true] at h
    | true =>
      simp only [hge] at h
      have h1 := Nat.le_of_ble_eq_true hge
      have h2 := (utf8NatBlt_eq_true_iff b1 192).mp h
      exact ⟨by omega, h2, fun _ => h1, fun h237 => by omega⟩
  | false =>
    simp only [heq224] at h
    have hne224 : b0 ≠ 224 := Nat.ne_of_beq_eq_false heq224
    cases heq237 : Nat.beq b0 237 with
    | true =>
      simp only [heq237] at h
      have hb0 : b0 = 237 := Nat.eq_of_beq_eq_true heq237
      cases hge : Nat.ble 128 b1 with
      | false => simp only [hge, Bool.false_eq_true] at h
      | true =>
        simp only [hge] at h
        have h1 := Nat.le_of_ble_eq_true hge
        have h2 := (utf8NatBlt_eq_true_iff b1 160).mp h
        exact ⟨h1, by omega, fun h224 => by omega, fun _ => h2⟩
    | false =>
      simp only [heq237] at h
      have hne237 : b0 ≠ 237 := Nat.ne_of_beq_eq_false heq237
      obtain ⟨h1, h2⟩ := isUtf8Cont_eq_true h
      exact ⟨h1, h2, fun h224 => absurd h224 hne224, fun h237 => absurd h237 hne237⟩

private theorem utf8Byte4SecondOk_eq_true {b0 b1 : Nat}
    (h : utf8Byte4SecondOk b0 b1 = true) :
    128 ≤ b1 ∧ b1 < 192 ∧
      (b0 = 240 → 144 ≤ b1) ∧ (b0 = 244 → b1 < 144) := by
  unfold utf8Byte4SecondOk at h
  cases heq240 : Nat.beq b0 240 with
  | true =>
    simp only [heq240] at h
    have hb0 : b0 = 240 := Nat.eq_of_beq_eq_true heq240
    cases hge : Nat.ble 144 b1 with
    | false => simp only [hge, Bool.false_eq_true] at h
    | true =>
      simp only [hge] at h
      have h1 := Nat.le_of_ble_eq_true hge
      have h2 := (utf8NatBlt_eq_true_iff b1 192).mp h
      exact ⟨by omega, h2, fun _ => h1, fun h244 => by omega⟩
  | false =>
    simp only [heq240] at h
    have hne240 : b0 ≠ 240 := Nat.ne_of_beq_eq_false heq240
    cases heq244 : Nat.beq b0 244 with
    | true =>
      simp only [heq244] at h
      have hb0 : b0 = 244 := Nat.eq_of_beq_eq_true heq244
      cases hge : Nat.ble 128 b1 with
      | false => simp only [hge, Bool.false_eq_true] at h
      | true =>
        simp only [hge] at h
        have h1 := Nat.le_of_ble_eq_true hge
        have h2 := (utf8NatBlt_eq_true_iff b1 144).mp h
        exact ⟨h1, by omega, fun h240 => by omega, fun _ => h2⟩
    | false =>
      simp only [heq244] at h
      have hne244 : b0 ≠ 244 := Nat.ne_of_beq_eq_false heq244
      obtain ⟨h1, h2⟩ := isUtf8Cont_eq_true h
      exact ⟨h1, h2, fun h240 => absurd h240 hne240, fun h244 => absurd h244 hne244⟩

private def utf8ByteListLen : ByteList → Nat
  | .nil => 0
  | .cons _ r => utf8ByteListLen r + 1

private theorem validateUtf8ByteList_exists_chars :
    ∀ (n : Nat) (bs : ByteList), utf8ByteListLen bs ≤ n → validateUtf8ByteList bs = true →
      ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = byteListToUInt8List bs
  | 0, .nil, _, _ => ⟨[], rfl⟩
  | 0, .cons _ _, hlen, _ => False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, .nil, _, _ => ⟨[], rfl⟩
  | n + 1, .cons b0 rest, hlen, h => by
    unfold validateUtf8ByteList at h
    cases hlt128 : Nat.blt b0 128 with
    | true =>
      simp only [hlt128] at h
      have hb0 : b0 < 128 := (utf8NatBlt_eq_true_iff b0 128).mp hlt128
      obtain ⟨ch, hch⟩ := utf8Encode_one hb0
      obtain ⟨cs, hcs⟩ :=
        validateUtf8ByteList_exists_chars n rest (by simp only [utf8ByteListLen] at hlen; omega) h
      exact ⟨ch :: cs, by simp only [List.flatMap_cons, byteListToUInt8List, hch, hcs, List.cons_append, List.nil_append]⟩
    | false =>
      simp only [hlt128] at h
      cases rest with
      | nil => unfold validateUtf8Multi at h; cases h
      | cons b1 rest1 =>
        unfold validateUtf8Multi at h
        cases hge194 : Nat.ble 194 b0 with
        | false => simp only [hge194, Bool.false_eq_true] at h
        | true =>
          simp only [hge194] at h
          have hb0ge : 194 ≤ b0 := Nat.le_of_ble_eq_true hge194
          cases hlt224 : Nat.blt b0 224 with
          | true =>
            simp only [hlt224] at h
            have hb0lt : b0 < 224 := (utf8NatBlt_eq_true_iff b0 224).mp hlt224
            cases hc1 : isUtf8Cont b1 with
            | false => simp only [hc1, Bool.false_eq_true] at h
            | true =>
              simp only [hc1] at h
              obtain ⟨hb1lo, hb1hi⟩ := isUtf8Cont_eq_true hc1
              obtain ⟨ch, hch⟩ := utf8Encode_two hb0ge hb0lt hb1lo hb1hi
              obtain ⟨cs, hcs⟩ :=
                validateUtf8ByteList_exists_chars n rest1 (by simp only [utf8ByteListLen] at hlen; omega) h
              exact ⟨ch :: cs, by simp only [List.flatMap_cons, byteListToUInt8List, hch, hcs, List.cons_append, List.nil_append]⟩
          | false =>
            simp only [hlt224] at h
            have hb0ge224 : 224 ≤ b0 := Nat.not_lt.mp ((utf8NatBlt_eq_false_iff b0 224).mp hlt224)
            cases rest1 with
            | nil => cases h
            | cons b2 rest2 =>
              cases hlt240 : Nat.blt b0 240 with
              | true =>
                simp only [hlt240] at h
                have hb0lt240 : b0 < 240 := (utf8NatBlt_eq_true_iff b0 240).mp hlt240
                cases hb1ok : utf8Byte3SecondOk b0 b1 with
                | false => simp only [hb1ok, Bool.false_eq_true] at h
                | true =>
                  simp only [hb1ok] at h
                  cases hc2 : isUtf8Cont b2 with
                  | false => simp only [hc2, Bool.false_eq_true] at h
                  | true =>
                    simp only [hc2] at h
                    obtain ⟨hb1lo, hb1hi, h224, h237⟩ := utf8Byte3SecondOk_eq_true hb1ok
                    obtain ⟨hb2lo, hb2hi⟩ := isUtf8Cont_eq_true hc2
                    have hlo : 2048 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) := by
                      by_cases hbe : b0 = 224
                      · have := h224 hbe; omega
                      · omega
                    have hs : (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) < 55296 ∨
                        57344 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) := by
                      by_cases hbe : b0 = 237
                      · have := h237 hbe; exact Or.inl (by omega)
                      · by_cases hlt : b0 < 237
                        · exact Or.inl (by omega)
                        · exact Or.inr (by omega)
                    obtain ⟨ch, hch⟩ := utf8Encode_three hb0ge224 hb0lt240 hb1lo hb1hi hb2lo hb2hi hlo hs
                    obtain ⟨cs, hcs⟩ :=
                      validateUtf8ByteList_exists_chars n rest2 (by simp only [utf8ByteListLen] at hlen; omega) h
                    exact ⟨ch :: cs, by simp only [List.flatMap_cons, byteListToUInt8List, hch, hcs, List.cons_append, List.nil_append]⟩
              | false =>
                simp only [hlt240] at h
                have hb0ge240 : 240 ≤ b0 := Nat.not_lt.mp ((utf8NatBlt_eq_false_iff b0 240).mp hlt240)
                cases hlt245 : Nat.blt b0 245 with
                | false => simp only [hlt245, Bool.false_eq_true] at h
                | true =>
                  simp only [hlt245] at h
                  have hb0lt245 : b0 < 245 := (utf8NatBlt_eq_true_iff b0 245).mp hlt245
                  cases rest2 with
                  | nil => cases h
                  | cons b3 rest3 =>
                    cases hb1ok : utf8Byte4SecondOk b0 b1 with
                    | false => simp only [hb1ok, Bool.false_eq_true] at h
                    | true =>
                      simp only [hb1ok] at h
                      cases hc2 : isUtf8Cont b2 with
                      | false => simp only [hc2, Bool.false_eq_true] at h
                      | true =>
                        simp only [hc2] at h
                        cases hc3 : isUtf8Cont b3 with
                        | false => simp only [hc3, Bool.false_eq_true] at h
                        | true =>
                          simp only [hc3] at h
                          obtain ⟨hb1lo, hb1hi, h240, h244⟩ := utf8Byte4SecondOk_eq_true hb1ok
                          obtain ⟨hb2lo, hb2hi⟩ := isUtf8Cont_eq_true hc2
                          obtain ⟨hb3lo, hb3hi⟩ := isUtf8Cont_eq_true hc3
                          have hlo : 65536 ≤ (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128) := by
                            by_cases hbe : b0 = 240
                            · have := h240 hbe; omega
                            · omega
                          have hhi : (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128) < 1114112 := by
                            by_cases hbe : b0 = 244
                            · have := h244 hbe; omega
                            · omega
                          obtain ⟨ch, hch⟩ := utf8Encode_four hb0ge240 hb0lt245 hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi hlo hhi
                          obtain ⟨cs, hcs⟩ :=
                            validateUtf8ByteList_exists_chars n rest3 (by simp only [utf8ByteListLen] at hlen; omega) h
                          exact ⟨ch :: cs, by simp only [List.flatMap_cons, byteListToUInt8List, hch, hcs, List.cons_append, List.nil_append]⟩

private theorem validateUtf8ByteList_sound {bs : ByteList}
    (h : validateUtf8ByteList bs = true) :
    (byteArrayOfByteList bs).IsValidUTF8 := by
  obtain ⟨cs, hcs⟩ := validateUtf8ByteList_exists_chars (utf8ByteListLen bs) bs (Nat.le_refl _) h
  have e : (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) = List.utf8Encode cs :=
    (ByteArray.ext (by simp) :
      (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) =
        (cs.flatMap String.utf8EncodeChar).toByteArray).trans rfl
  refine ⟨cs, ?_⟩
  unfold byteArrayOfByteList
  rw [← hcs]
  exact e

/-- Decode a UTF-8 byte list into a `String` for `.lit (.strVal s)` via 1-pass `O(N)`
`validateUtf8ByteList` + `String.fromUTF8` (zero `O(N²)` `ByteArray.validateUTF8`). -/
def decodeStringBlob? (bs : ByteList) : Option String :=
  match h : validateUtf8ByteList bs with
  | false => none
  | true => some (String.fromUTF8 (byteArrayOfByteList bs) (validateUtf8ByteList_sound h))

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
  | none => .id (addressOfDigestWordsDirect addr)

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

/-- Build 4-slot block `IdxKeyTree` directly from `c.refs : List DigestWords` in one pass. -/
def buildRefKeysTreeAux (rt : WRoleTable) (q : Nat) (acc : IdxKeyTree) :
    List DigestWords → IdxKeyTree
  | [] => acc
  | [a0] =>
    idxKeyBlockInsertFuel 17 acc q (.mk (some (keyOfAddr rt a0)) none none none)
  | [a0, a1] =>
    idxKeyBlockInsertFuel 17 acc q
      (.mk (some (keyOfAddr rt a0)) (some (keyOfAddr rt a1)) none none)
  | [a0, a1, a2] =>
    idxKeyBlockInsertFuel 17 acc q
      (.mk (some (keyOfAddr rt a0)) (some (keyOfAddr rt a1)) (some (keyOfAddr rt a2)) none)
  | a0 :: a1 :: a2 :: a3 :: rest =>
    buildRefKeysTreeAux rt (Nat.succ q)
      (idxKeyBlockInsertFuel 17 acc q
        (.mk (some (keyOfAddr rt a0)) (some (keyOfAddr rt a1))
             (some (keyOfAddr rt a2)) (some (keyOfAddr rt a3))))
      rest

def buildRefKeysTree (rt : WRoleTable) (refs : List DigestWords) : IdxKeyTree :=
  buildRefKeysTreeAux rt 0 .empty refs

/-- Build 4-slot block `IdxKeyTree` from `c.refs` with optional channel-7 model key overrides. -/
def buildRefKeysTreeWithAux (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (q : Nat) (acc : IdxKeyTree) : List DigestWords → IdxKeyTree
  | [] => acc
  | [a0] =>
    idxKeyBlockInsertFuel 17 acc q (.mk (some (keyOfAddrWith rt modelKeys a0)) none none none)
  | [a0, a1] =>
    idxKeyBlockInsertFuel 17 acc q
      (.mk (some (keyOfAddrWith rt modelKeys a0)) (some (keyOfAddrWith rt modelKeys a1)) none none)
  | [a0, a1, a2] =>
    idxKeyBlockInsertFuel 17 acc q
      (.mk (some (keyOfAddrWith rt modelKeys a0)) (some (keyOfAddrWith rt modelKeys a1))
           (some (keyOfAddrWith rt modelKeys a2)) none)
  | a0 :: a1 :: a2 :: a3 :: rest =>
    buildRefKeysTreeWithAux rt modelKeys (Nat.succ q)
      (idxKeyBlockInsertFuel 17 acc q
        (.mk (some (keyOfAddrWith rt modelKeys a0)) (some (keyOfAddrWith rt modelKeys a1))
             (some (keyOfAddrWith rt modelKeys a2)) (some (keyOfAddrWith rt modelKeys a3))))
      rest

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

/-- Out-of-line helper converting a `.nat bIdx` literal node (unboxed 2-word `Option`,
isolates `NatBlobRes` / `BigNat` columns out of hot conversion/annotation chips). -/
def convNatLit? (ctx : ConvCtx) (bIdx : Nat) : Option (Ix.Kernel.Expr .anon) :=
  match idxDigestLookup ctx.refsTree bIdx with
  | none => none
  | some a =>
    match blobTrieLookup ctx.blobs a with
    | none => none
    | some bs =>
      match canonicalNatBlobRes bs with
      | .ok n => some (.lit (.natVal n))
      | .fail => none

/-- Out-of-line helper converting a `.str bIdx` literal node (unboxed 2-word `Option`,
isolates `decodeStringBlob?` columns out of hot conversion/annotation chips). -/
def convStrLit? (ctx : ConvCtx) (bIdx : Nat) : Option (Ix.Kernel.Expr .anon) :=
  match idxDigestLookup ctx.refsTree bIdx with
  | none => none
  | some a =>
    match blobTrieLookup ctx.blobs a with
    | none => none
    | some bs =>
      match decodeStringBlob? bs with
      | some s => some (.lit (.strVal s))
      | none => none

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
    | .prj tyIdx tail =>
      match tail with
      | .prjTail fIdx val =>
        match idxKeyLookup ctx.refKeysTree tyIdx with
        | none => none
        | some k =>
          match wExprToKernelExprTreeFuel shareTree ctx fuel val with
          | some v => some (.proj k fIdx v)
          | none => none
      | _ => none
    | .prjTail _ _ => none
    | .nat bIdx => convNatLit? ctx bIdx
    | .str bIdx => convStrLit? ctx bIdx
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
    | .letE hdr args =>
      match args with
      | .letTail ty tail2 =>
        match tail2 with
        | .letTail val body =>
          let nonDep := wLetHdrNonDep hdr
          match wExprToKernelExprTreeFuel shareTree ctx fuel ty with
          | none => none
          | some kt =>
            match wExprToKernelExprTreeFuel shareTree ctx fuel val with
            | none => none
            | some kv =>
              match wExprToKernelExprTreeFuel shareTree ctx fuel body with
              | some kb => some (.letE kt kv kb { nonDep })
              | none => none
        | _ => none
      | _ => none
    | .letTail _ _ => none
    | .share idx => idxExprLookup shareTree idx

/-- Syntactic depth fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`) for
`WExpr → Expr` conversion (enables exact `FuelErase` at `minFuel = 2^62 - 1`). -/
def wExprDepthFuel : Nat := 4611686018427387903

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

/-! ### Ixon v5 `BinderBlock` Pre-Annotation (`PropWhen` Attachment, Fused Bottom-Up `ShareSlot`) -/

/-- Per-index `(variant, annotated Expr)` association list for rare multi-variant or
non-zero-variant binder-bearing sharing entries. -/
inductive VariantExprs where
  | nil
  | cons (variant : Nat) (expr : Ix.Kernel.Expr .anon) (rest : VariantExprs)
  deriving BEq, DecidableEq, Inhabited

/-- Pre-converted sharing entry slot (4 constructors, max 1-word pointer payload ⇒ 2-word unboxed):
- `none`: entry not converted / invalid for annotated path (triggers cold unannotated fallback).
- `plain expr`: binder-free sharing entry, reused in O(1) with 0 binder nodes consumed.
- `v0 expr`: single-variant `0` pre-annotated binder-bearing sharing entry (O(1) fast path).
- `multi entries`: `variant > 0` or multi-variant pre-annotated binder-bearing sharing entry. -/
inductive ShareSlot where
  | none
  | plain (expr : Ix.Kernel.Expr .anon)
  | v0 (expr : Ix.Kernel.Expr .anon)
  | multi (entries : VariantExprs)
  deriving BEq, DecidableEq, Inhabited

/-- 4-slot block of `ShareSlot` boxed behind 1 pointer word (`8` words on heap), shrinking
`IdxShareSlotTree.node` from 7 → 6 words, cutting bottom-up flush inserts by 4×, and enabling
2-arg global memoization on `(base, idx / 4)` across 4 consecutive indices and tail updates. -/
inductive ShareSlot4 where
  | mk (s0 s1 s2 s3 : ShareSlot)
  deriving BEq, DecidableEq, Inhabited

def emptyShareSlot4 : ShareSlot4 := .mk .none .none .none .none

def shareSlot4Get (b : ShareSlot4) (r : Quad) : ShareSlot :=
  match b with
  | .mk s0 s1 s2 s3 =>
    match r with
    | .q0 => s0
    | .q1 => s1
    | .q2 => s2
    | .q3 => s3

def shareSlot4Set (b : ShareSlot4) (r : Quad) (v : ShareSlot) : ShareSlot4 :=
  match b with
  | .mk s0 s1 s2 s3 =>
    match r with
    | .q0 => .mk v s1 s2 s3
    | .q1 => .mk s0 v s2 s3
    | .q2 => .mk s0 s1 v s3
    | .q3 => .mk s0 s1 s2 v

def shareSlotIsNone : ShareSlot → Bool
  | .none => true
  | .plain _ | .v0 _ | .multi _ => false

/-- 4-way radix 4-slot block index map `Nat → ShareSlot` with O(1) `.withTail` write buffer,
cutting tree inserts by 4×, shrinking tree depth by 1 radix level, and hitting recent `.share`
entries in O(1) without descending `base`. -/
inductive IdxShareSlotTree where
  | empty
  | node (vals : ShareSlot4) (c0 c1 c2 c3 : IdxShareSlotTree)
  | withTail (tailQ : Nat) (tail : ShareSlot4) (base : IdxShareSlotTree)
  deriving BEq, DecidableEq, Inhabited

/-- Pure 2-arg radix-4 block lookup `(t, q) ↦ ShareSlot4`, globally memoized across 4 consecutive
sharing indices (`4q..4q+3`) and across all 4 write-buffer steps of `.withTail`. -/
def idxShareSlotBlockLookup : IdxShareSlotTree → Nat → ShareSlot4
  | .empty, _ => emptyShareSlot4
  | .node vals c0 c1 c2 c3, q =>
    match q with
    | 0 => vals
    | q' + 1 =>
      let sp := splitQuad q'
      match sp.r with
      | .q0 => idxShareSlotBlockLookup c0 sp.q
      | .q1 => idxShareSlotBlockLookup c1 sp.q
      | .q2 => idxShareSlotBlockLookup c2 sp.q
      | .q3 => idxShareSlotBlockLookup c3 sp.q
  | .withTail tailQ tail base, q =>
    match Nat.beq q tailQ with
    | true => tail
    | false => idxShareSlotBlockLookup base q

/-- 4-way radix block lookup `idx ↦ ShareSlot` with O(1) `.withTail` fast path. -/
def idxShareSlotLookup (t : IdxShareSlotTree) (idx : Nat) : ShareSlot :=
  let sp := splitQuad idx
  let blk :=
    match t with
    | .withTail tailQ tail base =>
      match Nat.beq sp.q tailQ with
      | true => tail
      | false => idxShareSlotBlockLookup base sp.q
    | .empty => emptyShareSlot4
    | .node .. => idxShareSlotBlockLookup t sp.q
  shareSlot4Get blk sp.r

/-- Fuel-bounded 4-way radix block insert (`fuel = 17` covers every `< 2^34` Ixon index). -/
def idxShareSlotBlockInsertFuel : Nat → IdxShareSlotTree → Nat → ShareSlot4 → IdxShareSlotTree
  | 0, t, _, _ => t
  | fuel + 1, t, q, b =>
    match t with
    | .empty =>
      match q with
      | 0 => .node b .empty .empty .empty .empty
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node emptyShareSlot4 (idxShareSlotBlockInsertFuel fuel .empty sp.q b) .empty .empty .empty
        | .q1 => .node emptyShareSlot4 .empty (idxShareSlotBlockInsertFuel fuel .empty sp.q b) .empty .empty
        | .q2 => .node emptyShareSlot4 .empty .empty (idxShareSlotBlockInsertFuel fuel .empty sp.q b) .empty
        | .q3 => .node emptyShareSlot4 .empty .empty .empty (idxShareSlotBlockInsertFuel fuel .empty sp.q b)
    | .node ev c0 c1 c2 c3 =>
      match q with
      | 0 => .node b c0 c1 c2 c3
      | q' + 1 =>
        let sp := splitQuad q'
        match sp.r with
        | .q0 => .node ev (idxShareSlotBlockInsertFuel fuel c0 sp.q b) c1 c2 c3
        | .q1 => .node ev c0 (idxShareSlotBlockInsertFuel fuel c1 sp.q b) c2 c3
        | .q2 => .node ev c0 c1 (idxShareSlotBlockInsertFuel fuel c2 sp.q b) c3
        | .q3 => .node ev c0 c1 c2 (idxShareSlotBlockInsertFuel fuel c3 sp.q b)
    | .withTail _ _ base => idxShareSlotBlockInsertFuel fuel base q b

/-- First-match lookup in `VariantExprs`. -/
def lookupVariantExprs (variant : Nat) : VariantExprs → Option (Ix.Kernel.Expr .anon)
  | .nil => none
  | .cons v e rest =>
    match Nat.beq v variant with
    | true => some e
    | false => lookupVariantExprs variant rest

/-- Per-index `(variant, nodes)` association list inside `IdxBinderTree` (almost always length 1
with `variant = 0`; preserves exact first-match order of `c.binders`). -/
inductive VariantNodes where
  | nil
  | cons (variant : Nat) (nodes : List WBinderNode) (rest : VariantNodes)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- 4-way radix index map `Nat → VariantNodes` (`O(log_4 N)` via Tier-2 `splitQuad`) for `O(log_4 B)`
Ixon v5 `BinderBlock` lookup instead of `O(B^2)` linear scans. -/
inductive IdxBinderTree where
  | empty
  | node (entries : VariantNodes) (c0 c1 c2 c3 : IdxBinderTree)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-match lookup in `VariantNodes` (zero `&&` join points). -/
def lookupVariantNodes (variant : Nat) : VariantNodes → Option (List WBinderNode)
  | .nil => none
  | .cons v ns rest =>
    match Nat.beq v variant with
    | true => some ns
    | false => lookupVariantNodes variant rest

/-- First-match insert into `VariantNodes` (keeps first block with matching `variant`). -/
def insertVariantNodesFirst (variant : Nat) (nodes : List WBinderNode) :
    VariantNodes → VariantNodes
  | .nil => .cons variant nodes .nil
  | .cons v ns rest =>
    match Nat.beq v variant with
    | true => .cons v ns rest
    | false => .cons v ns (insertVariantNodesFirst variant nodes rest)

/-- 4-way radix lookup `idx ↦ VariantNodes` (2-argument memoized chip, zero `&&` join points). -/
def idxBinderLookup : IdxBinderTree → Nat → VariantNodes
  | .empty, _ => .nil
  | .node es c0 c1 c2 c3, idx =>
    match idx with
    | 0 => es
    | idx' + 1 =>
      let sp := splitQuad idx'
      match sp.r with
      | .q0 => idxBinderLookup c0 sp.q
      | .q1 => idxBinderLookup c1 sp.q
      | .q2 => idxBinderLookup c2 sp.q
      | .q3 => idxBinderLookup c3 sp.q

/-- Fuel-bounded 4-way radix insert (`fuel = 17` covers every `< 2^32` Ixon `TagN0Small` index). -/
def idxBinderInsertFuel : Nat → IdxBinderTree → Nat → Nat → List WBinderNode → IdxBinderTree
  | 0, t, _, _, _ => t
  | fuel + 1, t, idx, variant, nodes =>
    match t with
    | .empty =>
      match idx with
      | 0 => .node (.cons variant nodes .nil) .empty .empty .empty .empty
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node .nil (idxBinderInsertFuel fuel .empty sp.q variant nodes) .empty .empty .empty
        | .q1 => .node .nil .empty (idxBinderInsertFuel fuel .empty sp.q variant nodes) .empty .empty
        | .q2 => .node .nil .empty .empty (idxBinderInsertFuel fuel .empty sp.q variant nodes) .empty
        | .q3 => .node .nil .empty .empty .empty (idxBinderInsertFuel fuel .empty sp.q variant nodes)
    | .node es c0 c1 c2 c3 =>
      match idx with
      | 0 => .node (insertVariantNodesFirst variant nodes es) c0 c1 c2 c3
      | idx' + 1 =>
        let sp := splitQuad idx'
        match sp.r with
        | .q0 => .node es (idxBinderInsertFuel fuel c0 sp.q variant nodes) c1 c2 c3
        | .q1 => .node es c0 (idxBinderInsertFuel fuel c1 sp.q variant nodes) c2 c3
        | .q2 => .node es c0 c1 (idxBinderInsertFuel fuel c2 sp.q variant nodes) c3
        | .q3 => .node es c0 c1 c2 (idxBinderInsertFuel fuel c3 sp.q variant nodes)

/-- Lookup `(idx, variant)` inside an `IdxBinderTree` (memoized on `(t, idx, variant)`,
zero `&&` join points). -/
def lookupBinderTree (t : IdxBinderTree) (idx variant : Nat) : Option (List WBinderNode) :=
  lookupVariantNodes variant (idxBinderLookup t idx)

/-- Indexed root + shared `WBinderBlock` tables built once per `WConstant` (1-argument
`buildBinderTables` is auto-memoized by Aiur across all roots of the same constant). -/
structure BinderTables where
  rootTree : IdxBinderTree
  sharedTree : IdxBinderTree
  deriving BEq, DecidableEq, Inhabited

def buildBinderTablesAux (rootT sharedT : IdxBinderTree) : List WBinderBlock → BinderTables
  | [] => { rootTree := rootT, sharedTree := sharedT }
  | b :: rest =>
    match b.shared with
    | true =>
      buildBinderTablesAux rootT (idxBinderInsertFuel 17 sharedT b.index b.variant b.nodes) rest
    | false =>
      buildBinderTablesAux (idxBinderInsertFuel 17 rootT b.index b.variant b.nodes) sharedT rest

def buildBinderTables (blocks : List WBinderBlock) : BinderTables :=
  match blocks with
  | [] => { rootTree := .empty, sharedTree := .empty }
  | _ :: _ => buildBinderTablesAux .empty .empty blocks

/-- Compact read-only binder-annotation context packed into one 4-field struct (no `binders`,
no `rawTree`, no `hasBinderTree` — all sharing entries are already pre-converted in `slots`). -/
structure AnnotSlotCtx where
  slots : IdxShareSlotTree
  conv : ConvCtx
  remapLarge : Bool
  indLvls : Nat
  deriving BEq, DecidableEq, Inhabited

mutual

/-- Convert a binder-free `WExpr` directly to `Ix.Kernel.Expr .anon` against `slots : IdxShareSlotTree`
(2-word unboxed `Option` return; stops immediately with `none` on any `.lam`/`.all` or non-`.plain`
`.share`, with cold arms out-of-lined into `convPlainSlotColdFuel`). -/
def convPlainSlotFuel
    (slots : IdxShareSlotTree)
    (conv : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .var i => some (.bvar i)
    | .ref rIdx us =>
      match idxKeyLookup conv.refKeysTree rIdx with
      | none => none
      | some k =>
        match resolveUnivIdxsTree conv.univsTree us with
        | some ls => some (.const k ls)
        | none => none
    | .app f a =>
      match convPlainSlotFuel slots conv fuel f with
      | none => none
      | some kf =>
        match convPlainSlotFuel slots conv fuel a with
        | some ka => some (.app kf ka)
        | none => none
    | .share idx =>
      match idxShareSlotLookup slots idx with
      | .plain ke => some ke
      | .none | .v0 _ | .multi _ => none
    | .lam _ _ | .all _ _ => none
    | _ => convPlainSlotColdFuel slots conv fuel e

/-- Out-of-line cold arms (`.sort`, `.recur`, `.prj`, `.nat`, `.str`, `.letE`) for `convPlainSlotFuel`. -/
def convPlainSlotColdFuel
    (slots : IdxShareSlotTree)
    (conv : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .sort uIdx =>
      match idxLevelLookup conv.univsTree uIdx with
      | some u => some (.sort u)
      | none => none
    | .recur rIdx us =>
      match idxKeyLookup conv.recurKeysTree rIdx with
      | none => none
      | some k =>
        match resolveUnivIdxsTree conv.univsTree us with
        | some ls => some (.const k ls)
        | none => none
    | .prj tyIdx tail =>
      match tail with
      | .prjTail fIdx val =>
        match idxKeyLookup conv.refKeysTree tyIdx with
        | none => none
        | some k =>
          match convPlainSlotFuel slots conv fuel val with
          | some kv => some (.proj k fIdx kv)
          | none => none
      | _ => none
    | .nat bIdx => convNatLit? conv bIdx
    | .str bIdx => convStrLit? conv bIdx
    | .letE hdr args =>
      match args with
      | .letTail ty tail2 =>
        match tail2 with
        | .letTail val body =>
          let nonDep := wLetHdrNonDep hdr
          match convPlainSlotFuel slots conv fuel ty with
          | none => none
          | some kt =>
            match convPlainSlotFuel slots conv fuel val with
            | none => none
            | some kv =>
              match convPlainSlotFuel slots conv fuel body with
              | some kb => some (.letE kt kv kb { nonDep })
              | none => none
        | _ => none
      | _ => none
    | _ => none

end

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

/-- Unboxed 3-word result of pre-order `BinderBlock` annotation (2 constructors, `w = 3 ≤ 3`,
zero ROM allocation per recursive call). -/
inductive AnnotRes where
  | fail
  | ok (expr : Ix.Kernel.Expr .anon) (restNodes : List WBinderNode)
  deriving BEq, DecidableEq

/-- Out-of-line variant-0 `.share` slot lookup for `annotateWExprSlotFuel`, keeping the
4-level binder-node match out of hot `annotateWExprSlotFuel` (`Q=2` instead of `Q=4`). -/
def annotShareV0Slot (ke : Ix.Kernel.Expr .anon) (nodes : List WBinderNode) : AnnotRes :=
  match nodes with
  | [] => .fail
  | nd :: n1 =>
    match nd with
    | .share v =>
      match v with
      | 0 => .ok ke n1
      | _ + 1 => .fail
    | .never _ | .zero _ | .ifAllZero .. | .undecided _ => .fail

/-- Out-of-line multi-variant `.share` slot lookup for `annotateWExprSlotFuel`. -/
def annotShareMultiSlot (ves : VariantExprs) (nodes : List WBinderNode) : AnnotRes :=
  match nodes with
  | [] => .fail
  | nd :: n1 =>
    match nd with
    | .share variant =>
      match lookupVariantExprs variant ves with
      | some ke => .ok ke n1
      | none => .fail
    | .never _ | .zero _ | .ifAllZero .. | .undecided _ => .fail

/-- Out-of-line `.ref` arm for `annotateWExprSlotFuel`, keeping `actx.conv` loads,
`idxKeyLookup`, and `resolveUnivIdxsTree` out of the hot `.var`/`.share`/`.app` dispatcher. -/
def annotateWExprSlotRef (actx : AnnotSlotCtx) (rIdx : Nat) (us : NatList)
    (nodes : List WBinderNode) : AnnotRes :=
  let conv := actx.conv
  match idxKeyLookup conv.refKeysTree rIdx with
  | none => .fail
  | some k =>
    match resolveUnivIdxsTree conv.univsTree us with
    | some ls => .ok (.const k ls) nodes
    | none => .fail

mutual

/-- Pre-order `BinderBlock` attachment against bottom-up pre-annotated `actx.slots`:
- 3-word unboxed `AnnotRes` (zero per-call ROM boxing),
- 1 single `idxShareSlotLookup` per `.share idx` with zero recursion and zero DAG re-walks
  (`.plain ke` reuses binder-free exprs inline; `.v0`/`.multi` delegate out-of-line),
- `.ref`, `.app`, `.lam`/`.all`, and cold arms all out-of-lined so `annotateWExprSlotFuel`
  stays minimal-width (`Q=2`). -/
def annotateWExprSlotFuel
    (actx : AnnotSlotCtx) :
    Nat → WExpr → List WBinderNode → AnnotRes
  | 0, _, _ => .fail
  | fuel + 1, e, nodes =>
    match e with
    | .var i => .ok (.bvar i) nodes
    | .ref rIdx us => annotateWExprSlotRef actx rIdx us nodes
    | .app f a => annotateWExprSlotAppFuel actx fuel f a nodes
    | .lam ty body => annotateWExprSlotBinderFuel actx true fuel ty body nodes
    | .all ty body => annotateWExprSlotBinderFuel actx false fuel ty body nodes
    | .share idx =>
      match idxShareSlotLookup actx.slots idx with
      | .plain ke => .ok ke nodes
      | .v0 ke => annotShareV0Slot ke nodes
      | .multi ves => annotShareMultiSlot ves nodes
      | .none => .fail
    | _ => annotateWExprSlotColdFuel actx fuel e nodes

/-- Out-of-line application arm (`.app`) for `annotateWExprSlotFuel`, keeping `annotateWExprSlotFuel`
strictly non-recursive on hot leaf/ref/share hits while `.app` runs in its own narrow 2-call chip. -/
def annotateWExprSlotAppFuel
    (actx : AnnotSlotCtx) :
    Nat → WExpr → WExpr → List WBinderNode → AnnotRes
  | 0, _, _, _ => .fail
  | fuel + 1, f, a, nodes =>
    match annotateWExprSlotFuel actx fuel f nodes with
    | .fail => .fail
    | .ok kf n1 =>
      match annotateWExprSlotFuel actx fuel a n1 with
      | .fail => .fail
      | .ok ka n2 => .ok (.app kf ka) n2

/-- Out-of-line binder arms (`.lam` / `.all`) for `annotateWExprSlotFuel`, keeping
`wBinderNodeToMetaWith?` and binder-node destructuring out of the hot `.app` fast path. -/
def annotateWExprSlotBinderFuel
    (actx : AnnotSlotCtx) (isLam : Bool) :
    Nat → WExpr → WExpr → List WBinderNode → AnnotRes
  | 0, _, _, _ => .fail
  | fuel + 1, ty, body, nodes =>
    match nodes with
    | [] => .fail
    | nd :: n0 =>
      match wBinderNodeToMetaWith? actx.remapLarge actx.indLvls nd with
      | none => .fail
      | some mb =>
        match annotateWExprSlotFuel actx fuel ty n0 with
        | .fail => .fail
        | .ok kt n1 =>
          match annotateWExprSlotFuel actx fuel body n1 with
          | .fail => .fail
          | .ok kb n2 =>
            match isLam with
            | true => .ok (.lam kt kb mb) n2
            | false => .ok (.forallE kt kb mb) n2

/-- Out-of-line cold arms (`.sort`, `.recur`, `.prj`, `.nat`, `.str`, `.letE`) for
`annotateWExprSlotFuel`. -/
def annotateWExprSlotColdFuel
    (actx : AnnotSlotCtx) :
    Nat → WExpr → List WBinderNode → AnnotRes
  | 0, _, _ => .fail
  | fuel + 1, e, nodes =>
    match e with
    | .sort uIdx =>
      match idxLevelLookup actx.conv.univsTree uIdx with
      | some u => .ok (.sort u) nodes
      | none => .fail
    | .recur rIdx us =>
      let conv := actx.conv
      match idxKeyLookup conv.recurKeysTree rIdx with
      | none => .fail
      | some k =>
        match resolveUnivIdxsTree conv.univsTree us with
        | some ls => .ok (.const k ls) nodes
        | none => .fail
    | .nat bIdx =>
      match convNatLit? actx.conv bIdx with
      | some ke => .ok ke nodes
      | none => .fail
    | .str bIdx =>
      match convStrLit? actx.conv bIdx with
      | some ke => .ok ke nodes
      | none => .fail
    | .prj tyIdx tail =>
      match tail with
      | .prjTail fIdx inner =>
        match idxKeyLookup actx.conv.refKeysTree tyIdx with
        | none => .fail
        | some k =>
          match annotateWExprSlotFuel actx fuel inner nodes with
          | .fail => .fail
          | .ok ki n1 => .ok (.proj k fIdx ki) n1
      | _ => .fail
    | .letE hdr args =>
      match args with
      | .letTail ty tail2 =>
        match tail2 with
        | .letTail val body =>
          let nonDep := wLetHdrNonDep hdr
          match annotateWExprSlotFuel actx fuel ty nodes with
          | .fail => .fail
          | .ok kt n1 =>
            match annotateWExprSlotFuel actx fuel val n1 with
            | .fail => .fail
            | .ok kv n2 =>
              match annotateWExprSlotFuel actx fuel body n2 with
              | .fail => .fail
              | .ok kb n3 => .ok (.letE kt kv kb { nonDep }) n3
        | _ => .fail
      | _ => .fail
    | _ => .fail

end

/-- Annotate every `(variant, nodes)` block for one multi-variant sharing entry `se` bottom-up. -/
def annotShareVariants (actx : AnnotSlotCtx) (se : WExpr) : VariantNodes → VariantExprs
  | .nil => .nil
  | .cons v ns rest =>
    let tail := annotShareVariants actx se rest
    match annotateWExprSlotFuel actx wExprDepthFuel se ns with
    | .ok ke [] => .cons v ke tail
    | .ok _ (_ :: _) | .fail => tail

/-- Convert one sharing entry `se` at `idx` into its `ShareSlot` against `acc`. -/
def evalShareSlot
    (acc : IdxShareSlotTree) (conv : ConvCtx) (sharedTree : IdxBinderTree)
    (remapLarge : Bool) (indLvls : Nat) (idx : Nat) (se : WExpr) : ShareSlot :=
  match idxBinderLookup sharedTree idx with
  | .nil =>
    match convPlainSlotFuel acc conv wExprDepthFuel se with
    | some ke => .plain ke
    | none => .none
  | .cons v0 ns0 tail =>
    match tail with
    | .nil =>
      match ns0 with
      | [] =>
        match convPlainSlotFuel acc conv wExprDepthFuel se with
        | some ke => .plain ke
        | none => .none
      | _ :: _ =>
        let actx : AnnotSlotCtx := { slots := acc, conv, remapLarge, indLvls }
        match annotateWExprSlotFuel actx wExprDepthFuel se ns0 with
        | .ok ke [] =>
          match v0 with
          | 0 => .v0 ke
          | _ + 1 => .multi (.cons v0 ke .nil)
        | .ok _ (_ :: _) | .fail => .none
    | .cons _ _ _ =>
      let actx : AnnotSlotCtx := { slots := acc, conv, remapLarge, indLvls }
      let ves := annotShareVariants actx se (.cons v0 ns0 tail)
      match ves with
      | .nil => .none
      | .cons _ _ _ => .multi ves

/-- Filtered `evalShareSlot`: skips sharing entries absent from `usedShare`. -/
def evalShareSlotFiltered
    (usedShare : IdxBoolTree) (acc : IdxShareSlotTree) (conv : ConvCtx) (sharedTree : IdxBinderTree)
    (remapLarge : Bool) (indLvls : Nat) (idx : Nat) (se : WExpr) : ShareSlot :=
  match idxBoolLookup usedShare idx with
  | false => .none
  | true => evalShareSlot acc conv sharedTree remapLarge indLvls idx se

/-- Build 4-slot block `IdxShareSlotTree` in ONE bottom-up pass over `sharing` (`0 .. S - 1`),
buffering up to 4 consecutive entries in `.withTail` and flushing ONE radix block every 4 entries. -/
def buildShareSlotTreeAux
    (conv : ConvCtx) (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls : Nat)
    (q idx : Nat) (rem : Quad) (tail : ShareSlot4) (base : IdxShareSlotTree) :
    List WExpr → IdxShareSlotTree
  | [] =>
    match rem with
    | .q0 => base
    | .q1 | .q2 | .q3 => .withTail q tail base
  | se :: rest =>
    let acc :=
      match rem with
      | .q0 => base
      | .q1 | .q2 | .q3 => .withTail q tail base
    let slot := evalShareSlot acc conv sharedTree remapLarge indLvls idx se
    match rem with
    | .q3 =>
      let tail' := shareSlot4Set tail .q3 slot
      let base' := idxShareSlotBlockInsertFuel 17 base q tail'
      buildShareSlotTreeAux conv sharedTree remapLarge indLvls
        (Nat.succ q) (Nat.succ idx) .q0 emptyShareSlot4 base' rest
    | .q0 | .q1 | .q2 =>
      let tail' := shareSlot4Set tail rem slot
      let rem' := match rem with | .q0 => .q1 | .q1 => .q2 | .q2 | .q3 => .q3
      buildShareSlotTreeAux conv sharedTree remapLarge indLvls
        q (Nat.succ idx) rem' tail' base rest

/-- Filtered bottom-up 4-slot block `IdxShareSlotTree` builder converting ONLY sharing entries
marked in `usedShare` (`O(|d.typ|)` for assumed `.thm`/`.opaq`/`.rPrj`/`.dPrj` constants). -/
def buildShareSlotTreeFilteredAux
    (usedShare : IdxBoolTree)
    (conv : ConvCtx) (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls : Nat)
    (q idx : Nat) (rem : Quad) (hasAny : Bool) (tail : ShareSlot4) (base : IdxShareSlotTree) :
    List WExpr → IdxShareSlotTree
  | [] =>
    match hasAny with
    | false => base
    | true => .withTail q tail base
  | se :: rest =>
    let acc :=
      match hasAny with
      | false => base
      | true => .withTail q tail base
    let slot := evalShareSlotFiltered usedShare acc conv sharedTree remapLarge indLvls idx se
    let isSome := !shareSlotIsNone slot
    let hasAny' := hasAny || isSome
    let tail' := match isSome with
      | true => shareSlot4Set tail rem slot
      | false => tail
    match rem with
    | .q3 =>
      let base' := match hasAny' with
        | false => base
        | true => idxShareSlotBlockInsertFuel 17 base q tail'
      buildShareSlotTreeFilteredAux usedShare conv sharedTree remapLarge indLvls
        (Nat.succ q) (Nat.succ idx) .q0 false emptyShareSlot4 base' rest
    | .q0 | .q1 | .q2 =>
      let rem' := match rem with | .q0 => .q1 | .q1 => .q2 | .q2 | .q3 => .q3
      buildShareSlotTreeFilteredAux usedShare conv sharedTree remapLarge indLvls
        q (Nat.succ idx) rem' hasAny' tail' base rest

/-- Unboxed 2-word result of converting one root expression `r` of a `WConstant` with optional
`BinderBlock` pre-annotation (3 constructors, `w = 2 ≤ 3`, zero ROM allocation):
- `.fail`: conversion failed
- `.okPre expr`: every binder carries its exact Ixon v5 `PropWhen`
- `.okUnannot expr`: converted without pre-annotation (`annotateFinal` required). -/
inductive RootConvRes where
  | fail
  | okPre (expr : Ix.Kernel.Expr .anon)
  | okUnannot (expr : Ix.Kernel.Expr .anon)
  deriving BEq, DecidableEq

def RootConvRes.toExpr? : RootConvRes → Option (Ix.Kernel.Expr .anon)
  | .fail => none
  | .okPre e => some e
  | .okUnannot e => some e

def RootConvRes.isPre : RootConvRes → Bool
  | .okPre _ => true
  | .fail | .okUnannot _ => false

/-- Pre-built root-conversion context for one `WConstant` (built ONCE per constant):
- `actx`: compact 4-field `AnnotSlotCtx` (`slots`, `conv`, `remapLarge`, `indLvls`)
- `rootTree`: indexed root `WBinderBlock` table (`binders.rootTree`)
- `sharing`: raw sharing list, only touched by cold `convertRootUnannotFallback`. -/
structure RootConvCtx where
  actx : AnnotSlotCtx
  rootTree : IdxBinderTree
  sharing : List WExpr
  deriving BEq, DecidableEq, Inhabited

/-- Build `RootConvCtx` once per constant (`buildBinderTables` + 1-pass bottom-up `IdxShareSlotTree`). -/
def mkRootConvCtx (conv : ConvCtx) (blocks : List WBinderBlock)
    (remapLarge : Bool) (indLvls : Nat) (sharing : List WExpr) : RootConvCtx :=
  let binders := buildBinderTables blocks
  let slots := match sharing with
    | [] => .empty
    | _ :: _ =>
      buildShareSlotTreeAux conv binders.sharedTree remapLarge indLvls
        0 0 .q0 emptyShareSlot4 .empty sharing
  { actx := { slots, conv, remapLarge, indLvls }, rootTree := binders.rootTree, sharing }

/-- Build filtered `RootConvCtx` once per assumed constant (`usedShare`-restricted bottom-up slots). -/
def mkRootConvCtxFiltered (usedShare : IdxBoolTree) (conv : ConvCtx) (blocks : List WBinderBlock)
    (remapLarge : Bool) (indLvls : Nat) (sharing : List WExpr) : RootConvCtx :=
  let binders := buildBinderTables blocks
  let slots := match sharing with
    | [] => .empty
    | _ :: _ =>
      buildShareSlotTreeFilteredAux usedShare conv binders.sharedTree remapLarge indLvls
        0 0 .q0 false emptyShareSlot4 .empty sharing
  { actx := { slots, conv, remapLarge, indLvls }, rootTree := binders.rootTree, sharing }

/-- Cold unannotated fallback (only reached when a binder-bearing root has no valid decided
`WBinderBlock`): builds plain `IdxExprTree` on `sharing` and converts `e` without pre-annotation. -/
def convertRootUnannotFallback (conv : ConvCtx) (sharing : List WExpr) (e : WExpr) : RootConvRes :=
  let shareTree := match sharing with
    | [] => .empty
    | _ :: _ => buildSharingTreeAux conv 0 .empty sharing
  match wExprToKernelExprTreeFuel shareTree conv wExprDepthFuel e with
  | some ke => .okUnannot ke
  | none => .fail

/-- Convert root expression `rootIdx` in 1 pass against `rctx : RootConvCtx`:
- With root binder block: runs `annotateWExprSlotFuel` directly against bottom-up `slots` (O(1) `.share`).
- Without root binder block: runs narrow `convPlainSlotFuel` (O(1) `.plain` `.share`, `.okPre`).
- Falls back to cold `convertRootUnannotFallback` only when a binder-bearing root lacks a valid block. -/
def convertRootSlotCtx (rctx : RootConvCtx) (rootIdx : Nat) (e : WExpr) : RootConvRes :=
  match lookupBinderTree rctx.rootTree rootIdx 0 with
  | some rootNodes =>
    match annotateWExprSlotFuel rctx.actx wExprDepthFuel e rootNodes with
    | .ok ke [] => .okPre ke
    | .ok _ (_ :: _) | .fail => convertRootUnannotFallback rctx.actx.conv rctx.sharing e
  | none =>
    match convPlainSlotFuel rctx.actx.slots rctx.actx.conv wExprDepthFuel e with
    | some ke => .okPre ke
    | none => convertRootUnannotFallback rctx.actx.conv rctx.sharing e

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
  let (hasModelKey, selfKey, remapLarge, indLvls) := match addrModelLookup modelKeys selfAddr with
    | some entry => (true, entry.key, entry.remapLarge, entry.indLvls)
    | none => (false, keyOfAddr roleTable selfAddr, false, 0)
  let conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTreeWith roleTable modelKeys c.refs
      recurKeysTree := idxKeyInsert .empty 0 selfKey
      univsTree := buildIdxLevelTree (match remapLarge with
        | true => mapWUnivsLargeIxon indLvls c.univs
        | false => mapWUnivs c.univs)
      blobs }
  match c.info with
  | .defn d =>
    match remapLarge && !Nat.beq d.lvls (Nat.succ indLvls) with
    | true => none
    | false =>
      let lps := match remapLarge with
        | true => indLvls :: levelParamsRange indLvls
        | false => levelParamsRange d.lvls
      match d.kind with
      | .defn =>
        match d.safety with
        | .safe =>
          let rctx := mkRootConvCtx conv c.binders remapLarge indLvls c.sharing
          let rt := convertRootSlotCtx rctx 0 d.typ
          match rt.toExpr? with
          | none => none
          | some tyE =>
            let rv := convertRootSlotCtx rctx 1 d.value
            match rv.toExpr? with
            | none => none
            | some valE => some (.defnDecl ⟨selfKey, lps, tyE⟩ valE hint, rt.isPre && rv.isPre)
        | .unsaf | .part => none
      | .thm =>
        let rctx := mkRootConvCtx conv c.binders remapLarge indLvls c.sharing
        let rt := convertRootSlotCtx rctx 0 d.typ
        match rt.toExpr? with
        | none => none
        | some tyE =>
          let rv := convertRootSlotCtx rctx 1 d.value
          match rv.toExpr? with
          | none => none
          | some valE => some (.thmDecl ⟨selfKey, lps, tyE⟩ valE, rt.isPre && rv.isPre)
      | .opaq =>
        match hasModelKey with
        | true => none
        | false =>
          match d.safety with
          | .unsaf => none
          | .safe | .part =>
            let rctx := mkRootConvCtx conv c.binders remapLarge indLvls c.sharing
            let rt := convertRootSlotCtx rctx 0 d.typ
            match rt.toExpr? with
            | none => none
            | some tyE =>
              let rv := convertRootSlotCtx rctx 1 d.value
              match rv.toExpr? with
              | none => none
              | some valE => some (.opaqueDecl ⟨selfKey, lps, tyE⟩ valE, rt.isPre && rv.isPre)
  | .axio a =>
    match hasModelKey with
    | true => none
    | false =>
      match a.isUnsafe with
      | true => none
      | false =>
        let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
        match convertRootSlotCtx rctx 0 a.typ with
        | .fail => none
        | .okPre tyE => some (.axiomDecl ⟨selfKey, levelParamsRange a.lvls, tyE⟩, true)
        | .okUnannot tyE => some (.axiomDecl ⟨selfKey, levelParamsRange a.lvls, tyE⟩, false)
  | .quot q =>
    match hasModelKey with
    | true => none
    | false =>
      let rctx := mkRootConvCtx conv c.binders false 0 c.sharing
      match convertRootSlotCtx rctx 0 q.typ with
      | .fail => none
      | .okPre tyE => some (.quotDecl q.kind ⟨selfKey, levelParamsRange q.lvls, tyE⟩, true)
      | .okUnannot tyE => some (.quotDecl q.kind ⟨selfKey, levelParamsRange q.lvls, tyE⟩, false)
  | .recr _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => none

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into `(Declaration .anon, preAnnotated)`
using bottom-up DAG `mkRootConvCtx` + `convertRootSlotCtx` (attaching exact Ixon v5 `BinderBlock`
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
#guard (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdTy)).ok == true
#guard (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdTy)).val == sampleIdTy
#guard (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdVal)).ok == true
#guard (parseWExprFuel 32 emptyWConstRefs (serWExpr sampleIdVal)).val == sampleIdVal
#guard let bs := serWExpr (.app (.ref 2 .nil) (.nat 1))
       let p := parseWExprFuel 32 emptyWConstRefs bs
       p.ok && p.refs.constRefs == [2] && p.refs.blobRefs == [1] && p.refs.hasNatLit && !p.refs.hasStrLit
#guard let bs := serWExpr sampleIdTy
       let sk := skipWExprFuel 32 bs
       let skf := skipWExprFastFuel 32 bs
       sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil && skf.ok && skf.rest == .nil
#guard let bs := serWExpr sampleIdVal
       let sk := skipWExprFuel 32 bs
       let skf := skipWExprFastFuel 32 bs
       sk.ok && sk.nBytes == byteListLen bs && sk.rest == .nil && skf.ok && skf.rest == .nil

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
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 1]) == some (2 ^ 16)
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 1]) == some (2 ^ 24)
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 1]) == some (2 ^ 32)
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255]) ==
  some (2 ^ 56 - 1)
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0, 1]) == some (2 ^ 56)
#guard canonicalNatBlob? (byteListOfNatList [0, 0, 0, 0, 0, 0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [1, 0, 0, 0, 0, 0, 0, 0, 1]) == some (1 + 2 ^ 64)
#guard canonicalNatBlob? (byteListOfNatList [1, 0, 0, 0, 0, 0, 0, 0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5]) ==
  some (2 + 3 * 2 ^ 64 + 5 * 2 ^ 128)
#guard canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255, 255]) ==
  some (2 ^ 64 - 1)
#guard canonicalNatBlob? (byteListOfNatList [255, 255, 255, 255, 255, 255, 255, 255, 255]) ==
  some (2 ^ 72 - 1)

-- 1-pass O(N) UTF-8 string literal decoding parity vs String.fromUTF8? across RFC 3629 boundaries
#guard
  let samples : List (List Nat) := [
    [], [0x00], [0x41, 0x7F],
    [0x80], [0xC0, 0x80], [0xC1, 0xBF], [0xC2], [0xC2, 0x7F], [0xC2, 0x80], [0xDF, 0xBF],
    [0xE0, 0x9F, 0x80], [0xE0, 0xA0, 0x80], [0xE1, 0x80, 0x80],
    [0xED, 0x9F, 0xBF], [0xED, 0xA0, 0x80], [0xEE, 0x80, 0x80], [0xEF, 0xBF, 0xBF],
    [0xF0, 0x8F, 0x80, 0x80], [0xF0, 0x90, 0x80, 0x80], [0xF3, 0xBF, 0xBF, 0xBF],
    [0xF4, 0x8F, 0xBF, 0xBF], [0xF4, 0x90, 0x80, 0x80], [0xF5, 0x80, 0x80, 0x80],
    [0x61, 0xE2, 0x86, 0x92, 0x20, 0xF0, 0x9F, 0x98, 0x80, 0x21]
  ]
  samples.all fun xs =>
    let bs := byteListOfNatList xs
    decodeStringBlob? bs == String.fromUTF8? (byteArrayOfByteList bs)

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

-- Assumed `.thm` fast parser skips proof body (`d.value`), proof-only `sharing`, and root-1 binder block
private def sampleAssumedThmBytes : ByteList :=
  -- TagN4(13, 0) = 0xD0 (DEFN), flags = 0x09 (kind=2=.thm, safety=1=.safe, asserts=0), lvls = 1
  -- typ = sampleIdTy (no .share), val = sampleIdVal (skipped!)
  -- sharing = 1 ([.var 0], skipped!), refs = 0, univs = 1 (.var 0 = 0xC0)
  -- binders = 2: root 0 (kept: 2 nodes) + root 1 (skipped: 2 nodes)
  .cons 0xD0 <| .cons 0x09 <| .cons 0x01 <|
  prependWExprFuel 16 sampleIdTy <|
  prependWExprFuel 16 sampleIdVal <|
  .cons 1 <| prependWExprFuel 16 (.var 0) <|
  byteListOfNatList [0, 1, 0xC0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0]

#guard match parseWConstantAssumedWithRefs sampleAssumedThmBytes with
  | none => false
  | some pc =>
    pc.refsExact && pc.c.sharing.isEmpty && pc.c.binders.length == 1 &&
    match pc.c.info with
    | .defn d => d.kind == .thm && d.typ == sampleIdTy && d.value == .sort 0
    | _ => false

-- 1-pass bottom-up ShareSlot & convertRootSlotCtx parity checks (valid block, missing block, trailing node, binder-free, invalid expr, chained multi-variant DAG)
#guard let conv : ConvCtx :=
         { refsTree := .empty, refKeysTree := .empty, recurKeysTree := .empty,
           univsTree := idxLevelInsert .empty 0 (.param 0), blobs := .empty }
       let blkOk : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0] }
       let blkTrail : WBinderBlock := { shared := false, index := 0, variant := 0, nodes := [.never 0, .zero 0, .never 0] }
       let r1 := convertRootSlotCtx (mkRootConvCtx conv [blkOk] false 0 []) 0 sampleIdTy
       let r2 := convertRootSlotCtx (mkRootConvCtx conv [] false 0 []) 0 sampleIdTy
       let r3 := convertRootSlotCtx (mkRootConvCtx conv [blkTrail] false 0 []) 0 sampleIdTy
       let r4 := convertRootSlotCtx (mkRootConvCtx conv [] false 0 []) 0 (.sort 0)
       let r5 := convertRootSlotCtx (mkRootConvCtx conv [{ shared := false, index := 0, variant := 0, nodes := [.never 0] }] false 0 []) 0 (.all (.sort 99) (.var 0))
       -- Chained multi-variant DAG: share[0] = plain (.sort 0), share[1] = .lam (.share 0) (.var 0) with v0=.never & v1=.zero,
       -- share[2] = .app (.share 1) (.share 1) with v0=[.share 0, .share 1], root 0 = .app (.share 2) (.share 0) with [.share 0]
       let dagSharing : List WExpr := [.sort 0, .lam (.share 0) (.var 0), .app (.share 1) (.share 1)]
       let dagBlks : List WBinderBlock := [
         { shared := true,  index := 1, variant := 0, nodes := [.never 0] },
         { shared := true,  index := 1, variant := 1, nodes := [.zero 0] },
         { shared := true,  index := 2, variant := 0, nodes := [.share 0, .share 1] },
         { shared := false, index := 0, variant := 0, nodes := [.share 0] }
       ]
       let r6 := convertRootSlotCtx (mkRootConvCtx conv dagBlks false 0 dagSharing) 0 (.app (.share 2) (.share 0))
       let ke0 : Ix.Kernel.Expr .anon := .lam (.sort (.param 0)) (.bvar 0) BinderMeta.leanNever
       let ke1 : Ix.Kernel.Expr .anon := .lam (.sort (.param 0)) (.bvar 0) BinderMeta.leanAlways
       r1 == .okPre (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1) BinderMeta.leanAlways) BinderMeta.leanNever) &&
       (match r2 with | .okUnannot _ => true | _ => false) &&
       (match r3 with | .okUnannot _ => true | _ => false) &&
       r4 == .okPre (.sort (.param 0)) &&
       r5 == .fail &&
       r6 == .okPre (.app (.app ke0 ke1) (.sort (.param 0)))

-- IdxBinderTree / buildBinderTables exact first-match parity with lookupBinderBlock (roots, shared, multi-variant, duplicates)
#guard let blks : List WBinderBlock := [
         { shared := false, index := 0, variant := 0, nodes := [.never 0] },
         { shared := false, index := 7, variant := 0, nodes := [.zero 0] },
         { shared := true,  index := 0, variant := 0, nodes := [.never 0] },
         { shared := true,  index := 5, variant := 0, nodes := [.zero 0] },
         { shared := true,  index := 5, variant := 2, nodes := [.never 0, .zero 0] },
         { shared := true,  index := 5, variant := 0, nodes := [.undecided 0] },
         { shared := true,  index := 19, variant := 1, nodes := [.share 0] }
       ]
       let bt := buildBinderTables blks
       lookupBinderTree bt.rootTree 0 0 == lookupBinderBlock false 0 0 blks &&
       lookupBinderTree bt.rootTree 7 0 == lookupBinderBlock false 7 0 blks &&
       lookupBinderTree bt.rootTree 3 0 == lookupBinderBlock false 3 0 blks &&
       lookupBinderTree bt.sharedTree 0 0 == lookupBinderBlock true 0 0 blks &&
       lookupBinderTree bt.sharedTree 5 0 == lookupBinderBlock true 5 0 blks &&
       lookupBinderTree bt.sharedTree 5 2 == lookupBinderBlock true 5 2 blks &&
       lookupBinderTree bt.sharedTree 5 1 == lookupBinderBlock true 5 1 blks &&
       lookupBinderTree bt.sharedTree 19 1 == lookupBinderBlock true 19 1 blks &&
       lookupBinderTree bt.sharedTree 19 0 == lookupBinderBlock true 19 0 blks &&
       lookupBinderTree bt.sharedTree 5 0 == some [.zero 0]

-- validAllModeCode / validDefAssertsCode exact parity checks across 0..63
#guard (List.range 64).all (fun c => validAllModeCode c == (c < 32 && c % 8 != 7))
#guard (List.range 64).all (fun c => validDefAssertsCode c == (c == 0 || c == 1 || c == 2 || c == 4 || c == 5 || c == 6))

-- O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..107)
#guard Role.all.length == 108
#guard Role.all.zipIdx.all (fun p => roleIdx p.1 == p.2 && roleOfIdx? p.2 == some p.1)
#guard (roleOfIdx? 108).isNone

-- splitRadix6Fast exact d0..d5 parity with Wire.splitRadix6 (zero ixcc.guess.*)
#guard
  let ws : List Nat :=
    [0, 1, 2, 3, 4, 15, 16, 63, 64, 255, 256, 1023, 1024, 4095, 4096, 65535,
     0x12345678, 0xCAFEBABE, 0xFFFFFFFF]
  ws.all fun w =>
    let a := splitRadix6Fast w
    let b := Wire.splitRadix6 w
    a.d0 == b.d0 && a.d1 == b.d1 && a.d2 == b.d2 &&
    a.d3 == b.d3 && a.d4 == b.d4 && a.d5 == b.d5

-- Compact 3-word WExpr + 4-call parseWExprFuel + 5-word WConstRefs round-trip checks
-- (covering .ref mono/poly, .prj/.prjTail, .letE/.letTail, .str, .nat, .app, .lam, .all, .share)
#guard
  let ePrj : WExpr := .prj 3 (.prjTail 2 (.var 0))
  let eLet0 : WExpr := .letE 0 (.letTail (.sort 0) (.letTail (.nat 4) (.var 0)))
  let eLet1 : WExpr := .letE 5 (.letTail (.sort 0) (.letTail (.str 7) (.app (.ref 1 (.cons 0 .nil)) (.var 0))))
  let eFull : WExpr := .all (.ref 2 .nil) (.lam (.var 0) (.app (.app ePrj eLet0) (.app eLet1 (.share 0))))
  let bs := serWExpr eFull
  let p := parseWExprFuel wireParseFuel emptyWConstRefs bs
  p.ok && p.rest == .nil && p.val == eFull &&
  wLetHdrNonDep 0 == false && wLetHdrNonDep 5 == true &&
  p.refs.hasNatLit && p.refs.hasStrLit &&
  p.refs.blobRefs.length == 2 && p.refs.constRefs.length == 3

-- Finding 23 Layer 1: parseWMutConsts rejects mixed .indc+.defn (B_EMPTY/B_PUNIT),
-- .defn+.indc, .defn+.recr, and .recr+.defn while accepting homogeneous blocks.
#guard
  let sort0 := serWExpr (.sort 0)
  let ref0 := serWExpr (.ref 0 .nil)
  let indBody : ByteList :=
    .cons 0 (.cons 0 (.cons 0 (.cons 0 (byteListAppend sort0 (.cons 0 .nil)))))
  let defBody : ByteList :=
    .cons 9 (.cons 0 (byteListAppend ref0 sort0))
  let recBody : ByteList :=
    .cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (byteListAppend sort0 (.cons 0 .nil)))))))
  let tagInd : ByteList := .cons 1 indBody
  let tagDef : ByteList := .cons 0 defBody
  let tagRec : ByteList := .cons 2 recBody
  -- Sanity: each individual entry parses cleanly
  (parseWInd 64 emptyWConstRefs indBody).ok &&
  (parseWDef 64 emptyWConstRefs defBody).ok &&
  (parseWRec 64 emptyWConstRefs recBody).ok &&
  -- Negative controls: ALL mixed blocks rejected fail-closed!
  !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagInd tagDef)).ok &&
  !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagInd)).ok &&
  !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagRec)).ok &&
  !(parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagRec tagDef)).ok &&
  -- Positive controls: homogeneous all-.defn and .indc+.recr blocks still parse cleanly!
  let pHomDef := parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagDef tagDef)
  let pHomInd := parseWMutConsts 64 emptyWConstRefs 2 (byteListAppend tagInd tagRec)
  pHomDef.ok && wMutConstsAllDefn pHomDef.vals && wMutConstsHomogeneous pHomDef.vals &&
  pHomInd.ok && wMutConstsNoDefn pHomInd.vals && wMutConstsHomogeneous pHomInd.vals

end IxCCAiur.IxVM.IxonWire
