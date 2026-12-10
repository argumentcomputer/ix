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
def wLetHdrNonDep (hdr : Nat) : Bool := sorry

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
def quadAt (r : SplitRadix6) : Nat → Quad := sorry

/-- Map a 2-bit crumb (`0..3`) from `Ix.Kernel.byteCrumbs4` to a `Wire.Quad` digit. -/
def quadOfCrumb : Nat → Quad := sorry

/-- 6-digit base-4 radix splitter (`4^6 = 4,096` buckets) lowered via `divmod_256_56`
(`bytes_le` device hint) and `Ix.Kernel.byteCrumbs4` (`ixvm.bytes.byte_crumbs4`, single
`UInt8::raw_bit_decomposition` lookup, ≤256 globally memoized rows). Matches `Wire.splitRadix6`
on `d0..d5` with zero `ixcc.guess.*` channels and compiled CUDA writers. -/
def splitRadix6Fast (w : Nat) : SplitRadix6 := sorry

/-- Boxed 2-constructor radix key handle (`TypedRep.dataIsPtr = true` → 1-word `&D` pointer
across recursive trie insert calls instead of 15 unboxed words for `DigestWords` + `SplitRadix6`).
Because `DigestWords` has width `8 > thresh(2) = 4`, `dataFieldNeedsPtr = true`, so the cell is
`[tag, &DigestWords, c0, c1, c2, c3, c4, c5]` = 8 words (reusing `<ROM:8>`), and storing the raw
`0..3` crumb `Nat`s keeps `mkRadixKey` completely branch-free (zero lifted join points). -/
inductive RadixKey where
  | mk (k : DigestWords) (c0 c1 c2 c3 c4 c5 : Nat)
  | dummy
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pre-split the low 12 bits of `k.w0` into 6 base-4 crumb digits inside a 1-word boxed `RadixKey`. -/
def mkRadixKey (k : DigestWords) : RadixKey := sorry

/-- Extract the `Quad` digit at countdown step `rem'` (`5 → c0`, `4 → c1`, ..., `0 → c5`),
without dereferencing the boxed `&DigestWords` pointer. -/
def radixKeyQuadAtRem (rk : RadixKey) (rem' : Nat) : Quad := sorry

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

def addrNatBucketLookup (k : DigestWords) : AddrNatBucket → Nat := sorry

def addrNatBucketInsert (k : DigestWords) (v : Nat) : AddrNatBucket → AddrNatBucket := sorry

/-- Single 4-way radix step (2 input words `(c, t)` → 1 output word). -/
def addrNatPick (c : Nat) : AddrNatTrie → AddrNatTrie := sorry

/-- Descend up to 6 radix-4 levels in `AddrNatTrie` using only the 1-word `w0` key and 1-word
trie pointer (`2` input words vs `17`), computing byte-1 crumbs lazily only when depth > 4. -/
def addrNatLookupAux (w0 : Nat) (t : AddrNatTrie) : AddrNatTrie := sorry

/-- Leaf/bucket terminal check for `addrNatLookup` (outlined so `addrNatLookup` has one `digestWordsEq`). -/
def addrNatLookupLeaf (t : AddrNatTrie) (k : DigestWords) : Nat := sorry

def addrNatLookup (t : AddrNatTrie) (k : DigestWords) : Nat := sorry

/-- Split two distinct leaves along remaining countdown `rem` (`≤ 6`) using boxed `RadixKey`s. -/
def addrNatSplitLeaf (rk erk : RadixKey) (v ev : Nat) (leafNew leafOld : AddrNatTrie) :
    Nat → AddrNatTrie := sorry

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `addrNatInsertAux`
so the hot `.branch` descent stays `4` input words wide with zero `DigestWords` columns. -/
def addrNatInsertLeaf (rk : RadixKey) (v : Nat) : Nat → AddrNatTrie → AddrNatTrie := sorry

def addrNatInsertAux (rk : RadixKey) (v : Nat) : Nat → AddrNatTrie → AddrNatTrie := sorry

def addrNatInsert (t : AddrNatTrie) (k : DigestWords) (v : Nat) : AddrNatTrie := sorry

/-- Membership check using `AddrNatTrie` as an address set (`0` = absent, `> 0` = present). -/
def addrSetContains (t : AddrNatTrie) (k : DigestWords) : Bool := sorry

/-- Insert `k` into an `AddrNatTrie`-backed address set. -/
def addrSetInsert (t : AddrNatTrie) (k : DigestWords) : AddrNatTrie := sorry

/-- Build an `AddrNatTrie` address set from a `DigestWordsList`. -/
def addrSetOfDigestWordsList (acc : AddrNatTrie) : DigestWordsList → AddrNatTrie := sorry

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

def blobBucketLookup (k : DigestWords) : BlobBucket → Option ByteList := sorry

def blobBucketInsert (k : DigestWords) (v : ByteList) : BlobBucket → BlobBucket := sorry

/-- Single 4-way radix step for `BlobTrie` (`2` input words `(c, t)` → `1` output word). -/
def blobTriePick (c : Nat) : BlobTrie → BlobTrie := sorry

/-- Descend up to 6 radix-4 levels in `BlobTrie` using only `(w0, t)` (`2` input words vs `17`). -/
def blobTrieLookupAux (w0 : Nat) (t : BlobTrie) : BlobTrie := sorry

/-- Leaf/bucket terminal check for `blobTrieLookup`. -/
def blobTrieLookupLeaf (t : BlobTrie) (k : DigestWords) : Option ByteList := sorry

def blobTrieLookup (t : BlobTrie) (k : DigestWords) : Option ByteList := sorry

/-- Split two distinct `BlobTrie` leaves along remaining countdown `rem` (`≤ 6`). -/
def blobTrieSplitLeaf (rk erk : RadixKey) (v ev : ByteList) (leafNew leafOld : BlobTrie) :
    Nat → BlobTrie := sorry

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `blobTrieInsertAux`. -/
def blobTrieInsertLeaf (rk : RadixKey) (v : ByteList) : Nat → BlobTrie → BlobTrie := sorry

def blobTrieInsertAux (rk : RadixKey) (v : ByteList) : Nat → BlobTrie → BlobTrie := sorry

def blobTrieInsert (t : BlobTrie) (k : DigestWords) (v : ByteList) : BlobTrie := sorry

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

def addrModelBucketLookup (k : DigestWords) : AddrModelBucket → Option ModelKeyEntry := sorry

def addrModelBucketInsert (k : DigestWords) (v : ModelKeyEntry) : AddrModelBucket → AddrModelBucket := sorry

def addrModelLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) :
    AddrModelTrie → Option ModelKeyEntry := sorry

def addrModelLookup (t : AddrModelTrie) (k : DigestWords) : Option ModelKeyEntry := sorry

def addrModelInsertAux (k : DigestWords) (v : ModelKeyEntry) (r : SplitRadix6) :
    Nat → Nat → AddrModelTrie → AddrModelTrie := sorry

def addrModelInsert (t : AddrModelTrie) (k : DigestWords) (v : ModelKeyEntry) : AddrModelTrie := sorry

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

def addrDigestBucketLookup (k : DigestWords) : AddrDigestBucket → Option DigestWords := sorry

def addrDigestBucketInsert (k : DigestWords) (v : DigestWords) : AddrDigestBucket → AddrDigestBucket := sorry

def addrDigestLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) :
    AddrDigestTrie → Option DigestWords := sorry

def addrDigestLookup (t : AddrDigestTrie) (k : DigestWords) : Option DigestWords := sorry

def addrDigestInsertAux (k : DigestWords) (v : DigestWords) (r : SplitRadix6) :
    Nat → Nat → AddrDigestTrie → AddrDigestTrie := sorry

def addrDigestInsert (t : AddrDigestTrie) (k : DigestWords) (v : DigestWords) : AddrDigestTrie := sorry

/-- 4-way radix index set `Nat → Bool` (`O(log_4 N)` via Tier-2 `splitQuad`). -/
inductive IdxBoolTree where
  | empty
  | node (present : Bool) (c0 c1 c2 c3 : IdxBoolTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxBoolLookup : IdxBoolTree → Nat → Bool := sorry

def idxBoolInsertFuel : Nat → IdxBoolTree → Nat → IdxBoolTree := sorry

def idxBoolInsert (t : IdxBoolTree) (idx : Nat) : IdxBoolTree := sorry

/-- 4-way radix index map `Nat → DigestWords` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxDigestTree where
  | empty
  | node (hasVal : Bool) (val : DigestWords) (c0 c1 c2 c3 : IdxDigestTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxDigestLookup : IdxDigestTree → Nat → Option DigestWords := sorry

def idxDigestInsertFuel : Nat → IdxDigestTree → Nat → DigestWords → IdxDigestTree := sorry

def idxDigestInsert (t : IdxDigestTree) (idx : Nat) (v : DigestWords) : IdxDigestTree := sorry

def buildIdxDigestTreeAux (idx : Nat) (acc : IdxDigestTree) : List DigestWords → IdxDigestTree := sorry

def buildIdxDigestTree (ds : List DigestWords) : IdxDigestTree := sorry

/-- 4-way radix index map `Nat → Key .anon` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxKeyTree where
  | empty
  | node (val : Option (Key .anon)) (c0 c1 c2 c3 : IdxKeyTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxKeyLookup : IdxKeyTree → Nat → Option (Key .anon) := sorry

def idxKeyInsertFuel : Nat → IdxKeyTree → Nat → Key .anon → IdxKeyTree := sorry

def idxKeyInsert (t : IdxKeyTree) (idx : Nat) (v : Key .anon) : IdxKeyTree := sorry

def buildIdxKeyTreeAux (idx : Nat) (acc : IdxKeyTree) : List (Key .anon) → IdxKeyTree := sorry

def buildIdxKeyTree (ks : List (Key .anon)) : IdxKeyTree := sorry

/-- 4-way radix index map `Nat → Ix.Kernel.Level` (`O(log_4 N)` via `splitQuad`). -/
inductive IdxLevelTree where
  | empty
  | node (val : Option Ix.Kernel.Level) (c0 c1 c2 c3 : IdxLevelTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxLevelLookup : IdxLevelTree → Nat → Option Ix.Kernel.Level := sorry

def idxLevelInsertFuel : Nat → IdxLevelTree → Nat → Ix.Kernel.Level → IdxLevelTree := sorry

def idxLevelInsert (t : IdxLevelTree) (idx : Nat) (v : Ix.Kernel.Level) : IdxLevelTree := sorry

def buildIdxLevelTreeAux (idx : Nat) (acc : IdxLevelTree) : List Ix.Kernel.Level → IdxLevelTree := sorry

def buildIdxLevelTree (us : List Ix.Kernel.Level) : IdxLevelTree := sorry

/-- 4-way radix index map `Nat → Ix.Kernel.Expr .anon` for bottom-up DAG-preserving `sharing`
conversion (`O(log_4 S)` lookup per `.share i`, eliminating exponential re-expansion). -/
inductive IdxExprTree where
  | empty
  | node (val : Option (Ix.Kernel.Expr .anon)) (c0 c1 c2 c3 : IdxExprTree)
  deriving BEq, DecidableEq, Repr, Inhabited

def idxExprLookup : IdxExprTree → Nat → Option (Ix.Kernel.Expr .anon) := sorry

def idxExprInsertFuel : Nat → IdxExprTree → Nat → Ix.Kernel.Expr .anon → IdxExprTree := sorry

def idxExprInsert (t : IdxExprTree) (idx : Nat) (v : Ix.Kernel.Expr .anon) : IdxExprTree := sorry

/-- 4-way radix index map `Nat → WExpr` storing binder-bearing raw sharing entries for
exact Ixon v5 `BinderBlock` pre-annotation (`O(log_4 S)` lookup). -/
inductive IdxWExprTree where
  | empty
  | node (val : Option WExpr) (c0 c1 c2 c3 : IdxWExprTree)
  deriving BEq, DecidableEq, Inhabited

def idxWExprLookup : IdxWExprTree → Nat → Option WExpr := sorry

def idxWExprInsertFuel : Nat → IdxWExprTree → Nat → WExpr → IdxWExprTree := sorry

def idxWExprInsert (t : IdxWExprTree) (idx : Nat) (v : WExpr) : IdxWExprTree := sorry

/-- Cold blob-ref & literal-kind sub-record boxed behind 1 pointer word in `WConstRefs`,
shrinking `WConstRefs` from 10 → 5 words on the hot `.ref` path. -/
structure WBlobRefs where
  blobRefs : List Nat
  blobRefSet : IdxBoolTree
  hasNatLit : Bool
  hasStrLit : Bool
  deriving BEq, DecidableEq, Repr

def emptyWBlobRefs : WBlobRefs := sorry

/-- Accumulated constant-ref indices, blob-ref indices, and literal-kind flags collected
during 1-pass `WExpr` decoding (eliminates redundant post-parse `WExpr` ref-scan walks). -/
structure WConstRefs where
  constRefs : List Nat
  constRefSet : IdxBoolTree
  blobs : WBlobRefs
  deriving BEq, DecidableEq, Repr

def WConstRefs.blobRefs (r : WConstRefs) : List Nat := sorry

def WConstRefs.hasNatLit (r : WConstRefs) : Bool := sorry

def WConstRefs.hasStrLit (r : WConstRefs) : Bool := sorry

/-- Empty `WConstRefs` accumulator. -/
def emptyWConstRefs : WConstRefs := sorry

/-- Record a constant-ref index in `acc : WConstRefs` (out-of-line helper keeping
`parseWRef` and `collectWExprRefsFollowShareFuel` minimal-width). -/
def recordConstRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs := sorry

/-- Record a `.nat` blob-ref index in `acc : WConstRefs`. -/
def recordNatBlobRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs := sorry

/-- Record a `.str` blob-ref index in `acc : WConstRefs`. -/
def recordStrBlobRefIdx (acc : WConstRefs) (idx : Nat) : WConstRefs := sorry

/-! ## Section 2: Small List & TagN Helpers -/

/-- Reverse-append for `NatList`. -/
def natListRevAppend : NatList → NatList → NatList := sorry

/-- Reverse a `NatList`. -/
def natListReverse (xs : NatList) : NatList := sorry

/-- Convert a `NatList` to a `List Nat`. -/
def natListToList : NatList → List Nat := sorry

/-- Length of a `NatList`. -/
def natListLen : NatList → Nat := sorry

/-- Direct structural equality on `NatList` (nested 1-arg `match`, zero `match_1` wildcard closures). -/
def natListEq (xs ys : NatList) : Bool := sorry

/-- Check membership in a `ByteListList`. -/
def byteListInList (target : ByteList) : ByteListList → Bool := sorry

/-- Append two `ByteListList`s. -/
def byteListListAppend : ByteListList → ByteListList → ByteListList := sorry

/-- Check membership of a `ByteList` in a `List ByteList`. -/
def memByteList (target : ByteList) : List ByteList → Bool := sorry

/-- Check that all `ByteList`s in a list are pairwise distinct. -/
def nodupByteLists : List ByteList → Bool := sorry

/-- Read a `TagN(0)` integer guaranteed to fit in 32 bits (`hi32 == 0`). -/
structure ParseSmallNat where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse a `TagN(0)` index/count `< 2^32` (nested match, zero `&&` join point). -/
def parseTagN0Small (s : ByteList) : ParseSmallNat := sorry

/-- Parse `count` small `TagN(0)` values into a `NatList`. -/
structure ParseNatList where
  ok : Bool
  vals : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse `count` small `TagN(0)` values directly in forward order (zero `natListReverse`). -/
def parseTagN0List : Nat → ByteList → ParseNatList := sorry

/-! ## Section 3: First-Order Ixon v5 Decoders -/

/-- Add `k` `.succ` layers outside `base`. -/
def wUnivAddSucc : Nat → WUniv → WUniv := sorry

/-- Parse result for `WUniv`. -/
structure ParseWUniv where
  ok : Bool
  val : WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- First-order structurally recursive Ixon v5 universe decoder (`IxCK/Ixon/Codec.lean:473-498`,
zero `&&` join points, zero upfront `let fail`). -/
def parseWUnivFuel : Nat → ByteList → ParseWUniv := sorry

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
def foldWLam : List WExpr → WExpr → WExpr := sorry

/-- Fold a forall telescope `binders` (outer-to-inner) around `body`. -/
def foldWAll : List WExpr → WExpr → WExpr := sorry

/-- Fold an application spine `args` (left-to-right) onto `base`. -/
def foldWApp : WExpr → List WExpr → WExpr := sorry

/-- True iff `e` is `.app`. -/
def wExprIsApp : WExpr → Bool := sorry

/-- True iff `e` is `.lam`. -/
def wExprIsLam : WExpr → Bool := sorry

/-- True iff `e` is `.all`. -/
def wExprIsAll : WExpr → Bool := sorry

/-- Out-of-line universe-argument decoder for polymorphic `.ref` (`lo32 > 0`), keeping
7-word unboxed `ParseNatList` columns out of hot `parseWRef` and `parseWExprFuel`. -/
def parseWRefPoly (refIdx nUnivs : Nat) (acc : WConstRefs) (s : ByteList) : ParseWExpr := sorry

/-- Out-of-line `.ref` decoder (`flag == 2`), keeping `parseTagN0` (7-word `ParseTag`) and
`recordConstRefIdx` out of hot `parseWExprFuel`. -/
def parseWRef (nUnivs : Nat) (acc : WConstRefs) (s : ByteList) : ParseWExpr := sorry

/-- First-order structurally recursive Ixon v5 expression decoder (`IxCK/Ixon/Codec.lean:783-848`)
with fused 1-pass `WConstRefs` collection and a compact 4-call hot dispatch (`parseTagN4`,
`parseWRef`, `parseWAppHeadFuel`, `parseWExprWarmFuel`) keeping `parseWExprFuel` minimal-width
with zero `ParseWExpr`/`WExpr` loads on leaf arms (`0` `.sort`, `1` `.var`, `11` `.share`). -/
def parseWExprFuel : Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Decode the canonical non-`.app` head of an application spine (`flag == 7`) and delegate
argument folding to `parseWAppFoldFuel` (shares the exact 2-call profile of `parseWAppFoldFuel`). -/
def parseWAppHeadFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Warm expression decoder handling `.lam` (`8`) and `.all` (`9`), delegating ice-cold
arms (`3` `.recur`, `4` `.prj`, `5` `.str`, `6` `.nat`, `10` `.letE`) to `parseWExprColdFuel`. -/
def parseWExprWarmFuel : Nat → Nat → Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Out-of-line cold expression decoder handling `.recur` (`3`), `.prj` (`4`), `.str` (`5`),
`.nat` (`6`), and `.letE` (`10`). -/
def parseWExprColdFuel : Nat → Nat → Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Parse `n` application arguments sequentially and left-fold `.app` directly onto `baseAcc`
while threading 1-pass `WConstRefs`. -/
def parseWAppFoldFuel : Nat → Nat → WConstRefs → WExpr → ByteList → ParseWExpr := sorry

/-- Parse `n` lambda binder types followed by a canonical non-`.lam` body and right-fold `.lam`
directly while threading 1-pass `WConstRefs` (zero `&&` join points). -/
def parseWLamFoldFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Parse `n` forall binder types followed by a canonical non-`.all` body and right-fold `.all`
directly while threading 1-pass `WConstRefs` (zero `&&` join points). -/
def parseWAllFoldFuel : Nat → Nat → WConstRefs → ByteList → ParseWExpr := sorry

/-- Parse `count` expressions sequentially under shared recursion fuel, threading 1-pass `WConstRefs`. -/
def parseWExprListFuel : Nat → Nat → WConstRefs → ByteList → ParseWExprList := sorry

/-- Valid `DefAsserts` 4-bit code (`IxCK/Ixon/Types/Modes.lean:354-365`): `{0, 1, 2, 4, 5, 6}`
(single `match`, zero `||` join points). -/
def validDefAssertsCode (c : Nat) : Bool := sorry

/-- Valid `AllMode` 5-bit code (`IxCK/Ixon/Types/Modes.lean:167-171`): `< 32` and `c % 8 != 7`
(direct pattern match, zero `splitByte8` guess call and zero `&&` join points). -/
def validAllModeCode (c : Nat) : Bool := sorry

/-- Parse result for `WDef` (with 1-pass accumulated `WConstRefs`). -/
structure ParseWDef where
  ok : Bool
  val : WDef
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWDef (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWDef := sorry

structure ParseWRecRules where
  ok : Bool
  vals : List WRecRule
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRecRules (fuel : Nat) (acc : WConstRefs) : Nat → ByteList → ParseWRecRules := sorry

structure ParseWRec where
  ok : Bool
  val : WRec
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRec (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWRec := sorry

structure ParseWAxiom where
  ok : Bool
  val : WAxiom
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWAxiom (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWAxiom := sorry

structure ParseWQuot where
  ok : Bool
  val : WQuot
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWQuot (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWQuot := sorry

structure ParseFieldModes where
  ok : Bool
  anyShared : Bool
  modes : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseFieldModesAux (acc : NatList) (anyShared : Bool) : Nat → ByteList → ParseFieldModes := sorry

structure ParseWCtor where
  ok : Bool
  val : WCtor
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtor (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWCtor := sorry

structure ParseWCtors where
  ok : Bool
  vals : List WCtor
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtors (fuel : Nat) (acc : WConstRefs) : Nat → ByteList → ParseWCtors := sorry

structure ParseWInd where
  ok : Bool
  val : WInd
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWInd (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWInd := sorry

structure ParseWMutConsts where
  ok : Bool
  vals : List WMutConst
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- True iff every entry of `ms` is `.defn`. -/
def wMutConstsAllDefn : List WMutConst → Bool := sorry

/-- True iff `ms` contains zero `.defn` entries (every entry is `.indc` or `.recr`). -/
def wMutConstsNoDefn : List WMutConst → Bool := sorry

/-- True iff `ms` is homogeneous: either all `.defn` or all `.indc`/`.recr` (never mixed). -/
def wMutConstsHomogeneous (ms : List WMutConst) : Bool := sorry

/-- Parse `n` `WMutConst` entries enforcing fail-closed block homogeneity:
`mode = 0` (undecided), `mode = 1` (all `.defn`), `mode = 2` (all `.indc`/`.recr`).
Any block mixing `.defn` (tag `0`) with `.indc`/`.recr` (tags `1`/`2`) is rejected. -/
def parseWMutConstsAux (fuel : Nat) (acc : WConstRefs) (mode : Nat) : Nat → ByteList → ParseWMutConsts := sorry

def parseWMutConsts (fuel : Nat) (acc : WConstRefs) (n : Nat) (s : ByteList) : ParseWMutConsts := sorry

theorem parseWMutConstsAux_allDefn : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts},
    parseWMutConstsAux fuel acc 1 n s = res → res.ok = true →
    wMutConstsAllDefn res.vals = true := sorry

theorem parseWMutConstsAux_noDefn : ∀ (fuel n : Nat) {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts},
    parseWMutConstsAux fuel acc 2 n s = res → res.ok = true →
    wMutConstsNoDefn res.vals = true := sorry

theorem parseWMutConsts_homogeneous {fuel n : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWMutConsts}
    (h : parseWMutConsts fuel acc n s = res) (ht : res.ok = true) :
    wMutConstsHomogeneous res.vals = true := sorry

structure ParseWConstInfo where
  ok : Bool
  val : WConstInfo
  refs : WConstRefs
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWConstFlag13 (fuel tag : Nat) (acc : WConstRefs) (s : ByteList) : ParseWConstInfo := sorry

def parseWConstInfo (fuel : Nat) (acc : WConstRefs) (s : ByteList) : ParseWConstInfo := sorry

structure ParseAddrWordsList where
  ok : Bool
  vals : List DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseAddrWordsList : Nat → ByteList → ParseAddrWordsList := sorry

structure ParseWUnivList where
  ok : Bool
  vals : List WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWUnivList (fuel : Nat) : Nat → ByteList → ParseWUnivList := sorry

structure ParseWBinderNode where
  ok : Bool
  val : WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Cold `.ifAllZero` arm outlined out of `parseWBinderNode` so the hot
`never`/`zero`/`undecided`/`share` binder-node paths stay narrow in Aiur. -/
def parseWBinderNodeIfAllZero (modeCode : Nat) (rest : ByteList) : ParseWBinderNode := sorry

def parseWBinderNode (s : ByteList) : ParseWBinderNode := sorry

structure ParseWBinderNodeList where
  ok : Bool
  vals : List WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNodeList : Nat → ByteList → ParseWBinderNodeList := sorry

structure ParseWBinderBlockList where
  ok : Bool
  vals : List WBinderBlock
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderBlockList : Nat → ByteList → ParseWBinderBlockList := sorry

/-- Parsed canonical Ixon v5 `WConstant` paired with 1-pass accumulated `usedRefs`
(`refsExact = true` iff `usedRefs` already equals the exact constant/blob ref set needed). -/
structure ParsedWConst where
  c : WConstant
  usedRefs : WConstRefs
  refsExact : Bool
  deriving BEq, DecidableEq, Repr

/-- Parse one complete canonical Ixon v5 `WConstant` and accumulate its `WConstRefs` in 1 pass,
rejecting trailing bytes (zero post-parse `collectWExprRefsFuel` pass). -/
def parseWConstantWithRefs (bs : ByteList) : Option ParsedWConst := sorry

/-- Parse one complete canonical Ixon v5 `WConstant`, rejecting trailing bytes. -/
def parseWConstantExact (bs : ByteList) : Option WConstant := sorry

/-! ## Section 3b: Zero-Allocation Ixon v5 Section Skippers (For `Reveal`) -/

/-- Exact canonical byte length of a `< 2^32` `TagN(0)` integer. -/
def tagN0ByteLen (v : Nat) : Nat := sorry

/-- Exact canonical byte length of a `< 2^32` `TagN(4)` integer. -/
def tagN4ByteLen (v : Nat) : Nat := sorry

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

def skipTagN0ListCountAux (acc : Nat) : Nat → ByteList → SkipCountRes := sorry

def skipTagN0ListCount (n : Nat) (s : ByteList) : SkipCountRes := sorry

/-- Zero-allocation canonical Ixon v5 universe validator (exact parity with `parseWUnivFuel`). -/
def skipWUnivFuel : Nat → ByteList → SkipRes := sorry

def skipWUnivList (fuel : Nat) : Nat → ByteList → SkipRes := sorry

/-- Zero-allocation canonical Ixon v5 `WExpr` validator (exact parity with `parseWExprFuel`). -/
def skipWExprFuel : Nat → ByteList → SkipExprRes := sorry

def skipWExprListFuel : Nat → Nat → ByteList → SkipCountRes := sorry

/-- Zero-allocation canonical Ixon v5 binder-node validator (exact parity with `parseWBinderNode`). -/
def skipWBinderNode (s : ByteList) : SkipRes := sorry

def skipWBinderNodeList : Nat → ByteList → SkipRes := sorry

def skipWBinderBlockList : Nat → ByteList → SkipRes := sorry

/-- Validate a complete binder section (`TagN0(numBinders) || blocks`) to exact EOF without
allocating `WBinderBlock`s. Because Ixon v5 binder encoding is strictly canonical, any accepted
`s` is bit-for-bit identical to `serWBinderBlocks c.binders`. -/
def skipWBinderSectionExact (s : ByteList) : Bool := sorry

/-- Zero-allocation, zero-byte-count `WExpr` fast skipper result (for assumed `.thm`/`.opaq` proof skipping). -/
structure SkipExprFastRes where
  ok : Bool
  flag : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Skip `n` small `TagN(0)` integers without computing byte lengths. -/
def skipTagN0ListFast : Nat → ByteList → SkipRes := sorry

/-- Zero-allocation, zero-byte-count canonical `WExpr` validator (exact structural parity with
`parseWExprFuel`, zero `&&` join points, cold arms `.prj`/`.letE` out-of-lined below `autoSplitFunSize`). -/
def skipWExprFastFuel : Nat → ByteList → SkipExprFastRes := sorry

/-- Cold arms (`.prj` = `4`, `.letE` = `10`) for `skipWExprFastFuel`. -/
def skipWExprColdFastFuel : Nat → Nat → Nat → ByteList → SkipExprFastRes := sorry

/-- Skip `n` consecutive canonical `WExpr`s without allocating or counting bytes. -/
def skipWExprListFastFuel : Nat → Nat → ByteList → SkipRes := sorry

/-- True iff `e` contains at least one `.share _` node. -/
def wExprHasShareFuel : Nat → WExpr → Bool := sorry

/-- Parse binder blocks keeping only root-0 (`d.typ`) and (when `keepShared = true`) shared
blocks, skipping proof-body (`index ≠ 0`) binder blocks without allocating `WBinderNode` lists. -/
def parseWBinderBlockListTypOnly (keepShared : Bool) : Nat → ByteList → ParseWBinderBlockList := sorry

/-- Parse a behind-frontier **assumed** canonical Ixon v5 `WConstant` with 1-pass `WConstRefs`:
for singleton `.thm` / `.opaq` records (whose proof bodies `d.value` are never checked), validates
and skips `d.value` (and proof-only `c.sharing` when `d.typ` has no `.share` nodes, plus proof
binder blocks `index ≠ 0`) with zero `WExpr` / `WBinderNode` allocation! All other constant kinds
delegate to `parseWConstantWithRefs`. -/
def parseWConstantAssumedWithRefs (bs : ByteList) : Option ParsedWConst := sorry

/-- Validate and skip the trailing sections of an Ixon v5 constant (`sharing || refs || univs || binders`)
starting right after `info`, returning `some rawBindersSlice` on valid EOF (0 AST allocations!). -/
def skipConstTailForReveal (fuel : Nat) (afterInfo : ByteList) : Option ByteList := sorry

/-! ## Section 4: First-Order Canonical Serializers (`TagN`, `WExpr`, `WBinderBlock`, Projections) -/

/-- Prepend `k` little-endian bytes of `v` onto `rest` (uses Tier-2 `splitByte256`). -/
def prependTrimmedLE : Nat → Nat → ByteList → ByteList := sorry

/-- Compute the header byte `(flag * shift + payload) % 256` (top-level, zero local closure). -/
def tagNHdr (flag shift payload : Nat) : Nat := sorry

/-- Encode a `< 2^32` TagN value for fixed `(f, flag, r1, r2, r3, r4)` into `rest`. -/
def prependTagNSmall (f flag v r1 r2 r3 r4 : Nat) (rest : ByteList) : ByteList := sorry

/-- Prepend a canonical `TagN(0)` integer (`< 2^32`) onto `rest`. -/
def prependTagN0 (v : Nat) (rest : ByteList) : ByteList := sorry

/-- Prepend a canonical `TagN(4)` integer (`< 2^32`) onto `rest`. -/
def prependTagN4 (flag v : Nat) (rest : ByteList) : ByteList := sorry

/-- Prepend a `NatList` as consecutive `TagN(0)` integers onto `rest`. -/
def prependTagN0List : NatList → ByteList → ByteList := sorry

/-- Collect a lambda telescope (`WExpr.lam` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectLamFuel : Nat → WExpr → List WExpr × WExpr := sorry

/-- Collect a forall telescope (`WExpr.all` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAllFuel : Nat → WExpr → List WExpr × WExpr := sorry

/-- Collect an application spine (`WExpr.app` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAppFuel : Nat → List WExpr → WExpr → List WExpr × WExpr := sorry

/-- Canonical Ixon v5 `WExpr` serializer (exact mirror of `IxCK/Ixon/Codec.lean:putExpr`,
strictly `Nat`-fuel recursive — zero `WExpr.rec`). -/
def prependWExprFuel : Nat → WExpr → ByteList → ByteList := sorry

def prependWExprListFuel : Nat → List WExpr → ByteList → ByteList := sorry

/-- Serialize a `WExpr` into canonical Ixon v5 bytes (`Reveal` `expr_addr` preimage,
zero `WExpr.rec`). -/
def serWExpr (e : WExpr) : ByteList := sorry

/-- Serialize one `WBinderNode` onto `rest`. -/
def prependWBinderNode : WBinderNode → ByteList → ByteList := sorry

def prependWBinderNodeList : List WBinderNode → ByteList → ByteList := sorry

def prependWBinderBlock (b : WBinderBlock) (rest : ByteList) : ByteList := sorry

def prependWBinderBlocks : List WBinderBlock → ByteList → ByteList := sorry

/-- Serialize a binder-data section (`Reveal` `section_addr` preimage). -/
def serWBinderBlocks (bs : List WBinderBlock) : ByteList := sorry

/-- Serialize an empty-table projection record (`cPrj`/`rPrj`/`iPrj`/`dPrj`)
matching `Ingress::projection_addr` for reconstructing omitted projection addresses
(uses `prependDigestWords`, zero `byteListAppend`). -/
def serWProjConstant (variant idx : Nat) (optCidx : Option Nat) (blockAddr : DigestWords) : ByteList := sorry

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
def roleOfIdx0 (i : Nat) : Role := sorry

def roleOfIdx1 (i : Nat) : Role := sorry

def roleOfIdx2 (i : Nat) : Role := sorry

def roleOfIdx3 (i : Nat) : Role := sorry

def roleOfIdx4 (i : Nat) : Role := sorry

def roleOfIdx5 (i : Nat) : Role := sorry

def roleOfIdx6 (i : Nat) : Role := sorry

def roleOfIdx7 (i : Nat) : Role := sorry

/-- O(log 108) = 7-comparison role lookup by index in `Ix.Kernel.Role.all` (`0 .. 107`). -/
def roleOfIdx? (i : Nat) : Option Role := sorry

/-- Direct O(1) index of `r` in `Ix.Kernel.Role.all` (`0 .. 107`, zero list scan). -/
def roleIdx : Role → Nat := sorry

/-- Check strictly ascending role indices `< 108` over `List WRoleBinding`. -/
def strictAscBindings (minNext : Nat) : List WRoleBinding → Bool := sorry

/-- Check strictly ascending role indices `< 108` over `List WRoleEvEntry`. -/
def strictAscEvEntries (minNext : Nat) : List WRoleEvEntry → Bool := sorry

/-- Structural membership in `List Nat` (zero `BEq` closures). -/
def natInList (x : Nat) : List Nat → Bool := sorry

def bindingAddrs : List WRoleBinding → List DigestWords := sorry

def buildBoundRoleSet (acc : IdxBoolTree) : List WRoleBinding → IdxBoolTree := sorry

def buildEvRoleSet (acc : IdxBoolTree) : List WRoleEvEntry → IdxBoolTree := sorry

def allRoleIdxsInTree (boundSet : IdxBoolTree) : List Role → Bool := sorry

structure ParseRoleBindings where
  ok : Bool
  vals : List WRoleBinding
  byAddr : AddrNatTrie
  byRole : IdxDigestTree
  hasDupAddr : Bool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def revRoleBindingsAux : List WRoleBinding → List WRoleBinding → List WRoleBinding := sorry

def parseRoleBindingsAux (accRev : List WRoleBinding) (byAddr : AddrNatTrie)
    (byRole : IdxDigestTree) (hasDup : Bool) : Nat → ByteList → ParseRoleBindings := sorry

def parseRoleBindings (n : Nat) (s : ByteList) : ParseRoleBindings := sorry

structure ParseRoleEvItems where
  ok : Bool
  vals : List WRoleEvidence
  evSet : AddrNatTrie
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvItems (evSet : AddrNatTrie) : Nat → ByteList → ParseRoleEvItems := sorry

structure ParseRoleEvEntries where
  ok : Bool
  vals : List WRoleEvEntry
  evSet : AddrNatTrie
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvEntries (evSet : AddrNatTrie) : Nat → ByteList → ParseRoleEvEntries := sorry

/-- Canonical first-order decoder of the `0xE8 0x03` role-table binding section
(`IxCK/Kernel/Ixon/RoleTable.lean:181-194`), rejecting trailing bytes and
non-ascending role indices while populating radix indices `byAddr`, `byRole`, & `evProofSet` in one pass. -/
def parseWRoleTableExact (bs : ByteList) : Option WRoleTable := sorry

/-- Look up the bound flat 8-word address for role index `rIdx` in `O(1)` (`≤ 4` steps). -/
def lookupBoundAddr (t : WRoleTable) (rIdx : Nat) : Option DigestWords := sorry

/-- Look up the `Role` bound to a flat 8-word address `a` in `O(1)` (`≤ 6` steps). -/
def lookupRoleByAddr (t : WRoleTable) (a : DigestWords) : Option Role := sorry

/-- Check whether one `WRoleEvidence` is allowed by `Spec.evidenceAllowed`'s entry. -/
def wEvidenceAllowedBy (ev : WRoleEvidence) (allowed : Option Bool) : Bool := sorry

def wEvidenceMatchesAllowed (evs : List WRoleEvidence) (ks : List (Option Bool)) : Bool := sorry

def checkBindingsClosure (boundSet : IdxBoolTree) : List WRoleBinding → Bool := sorry

def checkEvEntriesValid (boundSet : IdxBoolTree) : List WRoleEvEntry → Bool := sorry

def checkBindingsHaveEv (evSet : IdxBoolTree) : List WRoleBinding → Bool := sorry

/-- Pure radix-indexed `RoleTable.check` (zero `Std.HashSet`, zero $O(R^2)$ `nodupByteLists`,
exact mirror of `IxCK/Kernel/Ixon/RoleTable.lean:486-511`):
* `t.version == Ix.Kernel.specVersion` (`4`);
* strictly ascending distinct role indices `< 108`;
* injective addresses (`!t.hasDupAddr`, checked via `AddrNatTrie` in O(R));
* closure under `Role.block` and `Role.deps` (via `IdxBoolTree`);
* evidence entries exactly match the bound roles whose `Role.spec` has
  equations (`Spec.evidenceAllowed`). -/
def checkWRoleTable (t : WRoleTable) : Bool := sorry

/-- True iff `t` binds all 108 roles (`0..107`) in strictly ascending order (`D5`):
a strictly ascending list of indices `< 108` of length `108` bijects onto `0..107`. -/
def allRolesBoundB (t : WRoleTable) : Bool := sorry

/-- Exact 32-byte `IxVM` role-specification digest (`KernelRoleSpec.lean:25`). -/
def specDigestBytes : ByteList := sorry

/-! ## Section 6: Pure `AssumptionTree` Merkle Decoder & Verifier (`KernelClaim.lean:346-398`) -/

/-- Zero 32-byte digest for padding nodes in an `AssumptionTree`. -/
def zeroAddr32 : ByteList := sorry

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
def parseATreeBodyFuel (hashFn : ByteList → ByteList) : Nat → ByteList → ParseATree := sorry

/-- Verify an `AssumptionTree` blob (`0xE2` leading TagN byte, exact EOF,
recomputed Merkle root == `expectedRoot`), returning its leaf list. -/
def verifyAssumptionTreeWith (hashFn : ByteList → ByteList)
    (expectedRoot rawBytes : ByteList) : Option ByteListList := sorry

/-! ## Section 7: Pure First-Order `WConstant → Ix.Kernel` Lowering -/

/-- Convert a decoded `WUniv` directly to an `Ix.Kernel.Level`. -/
def wUnivToLevel : WUniv → Ix.Kernel.Level := sorry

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
def takeNatChunk4 (bs : ByteList) : NatChunk4 := sorry

/-- Read up to 3 little-endian bytes (`val < 2^24`, so `2^32 * val < 2^56` fits in a native
56-bit `Field` without overflowing `Prog::check_u24`). -/
def takeNatChunk3 (bs : ByteList) : NatChunk4 := sorry

/-- Decode a canonical little-endian natural-number literal blob (`Ix.Kernel.Reader.canonicalNatural`)
in O(N) 8-byte 64-bit limbs: bytes 0..6 pack into a single `< 2^56` native `Field` (`4+3` bytes,
satisfying `check_u24`), byte 7 shifts by `2^56` in BigNat, and remaining limbs shift by `2^64`
(O(1) limb cons in `KernelPrim::klimbs_mul`), avoiding O(N²) byte-by-byte BigNat accumulation.
`fuel` is erased in `.peel` mode by `FuelErase`. -/
def decodeNatBlobResFuel : Nat → Bool → ByteList → NatBlobRes := sorry

/-- Decode a canonical natural-number literal blob to monomorphic `NatBlobRes`. -/
def canonicalNatBlobRes (bs : ByteList) : NatBlobRes := sorry

/-- Decode a canonical natural-number literal blob to `Option Nat` (host/guard helper). -/
def canonicalNatBlob? (bs : ByteList) : Option Nat := sorry

/-- True iff `b` is a UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8Cont (b : Nat) : Bool := sorry

/-- Valid second byte `b1` for a 3-byte UTF-8 sequence with leading byte `b0 ∈ [0xE0, 0xEF]`. -/
def utf8Byte3SecondOk (b0 b1 : Nat) : Bool := sorry

/-- Valid second byte `b1` for a 4-byte UTF-8 sequence with leading byte `b0 ∈ [0xF0, 0xF4]`. -/
def utf8Byte4SecondOk (b0 b1 : Nat) : Bool := sorry

/-- Single-pass `O(N)` RFC 3629 UTF-8 validator directly over `ByteList`: 1-arg tail-recursive
ASCII fast-path (`b0 < 128`, automatically memoized in Aiur) with cold multi-byte sequences
outlined to `validateUtf8Multi`, eliminating Lean `String.fromUTF8?`'s `O(N²)`
`ByteArray.validateUTF8` `List.length`/`List.get` scan. -/
def validateUtf8ByteList : ByteList → Bool := sorry

/-- Cold multi-byte RFC 3629 UTF-8 validator (`b0 ≥ 128`, 2/3/4-byte sequences, exact
overlong/surrogate/`> U+10FFFF` rejection matching `ByteArray.validateUTF8`). -/
def validateUtf8Multi (b0 : Nat) : ByteList → Bool := sorry

private theorem utf8EncodeChar_eq (c : Char) : String.utf8EncodeChar c =
    if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
    else if c.toNat ≤ 2047 then
      [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
    else if c.toNat ≤ 65535 then
      [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
        UInt8.ofNat (c.toNat % 64 + 128)]
    else
      [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := sorry

private theorem utf8Encode_one {b0 : Nat} (h0 : b0 < 128) :
    ∃ ch : Char, String.utf8EncodeChar ch = [UInt8.ofNat b0] := sorry

private theorem utf8Encode_two {b0 b1 : Nat} (h0 : 194 ≤ b0) (h0' : b0 < 224)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) :
    ∃ ch : Char, String.utf8EncodeChar ch = [UInt8.ofNat b0, UInt8.ofNat b1] := sorry

private theorem utf8Encode_three {b0 b1 b2 : Nat} (h0 : 224 ≤ b0) (h0' : b0 < 240)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) (h2 : 128 ≤ b2) (h2' : b2 < 192)
    (hlo : 2048 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128))
    (hs : (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128) < 55296 ∨
      57344 ≤ (b0 - 224) * 4096 + (b1 - 128) * 64 + (b2 - 128)) :
    ∃ ch : Char, String.utf8EncodeChar ch =
      [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2] := sorry

private theorem utf8Encode_four {b0 b1 b2 b3 : Nat} (h0 : 240 ≤ b0) (h0' : b0 < 245)
    (h1 : 128 ≤ b1) (h1' : b1 < 192) (h2 : 128 ≤ b2) (h2' : b2 < 192)
    (h3 : 128 ≤ b3) (h3' : b3 < 192)
    (hlo : 65536 ≤ (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128))
    (hhi : (b0 - 240) * 262144 + (b1 - 128) * 4096 + (b2 - 128) * 64 + (b3 - 128) < 1114112) :
    ∃ ch : Char, String.utf8EncodeChar ch =
      [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] := sorry

private theorem utf8NatBlt_eq_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := sorry

private theorem utf8NatBlt_eq_false_iff (a b : Nat) : Nat.blt a b = false ↔ ¬ a < b := sorry

private theorem isUtf8Cont_eq_true {b : Nat} (h : isUtf8Cont b = true) :
    128 ≤ b ∧ b < 192 := sorry

private theorem utf8Byte3SecondOk_eq_true {b0 b1 : Nat}
    (h : utf8Byte3SecondOk b0 b1 = true) :
    128 ≤ b1 ∧ b1 < 192 ∧
      (b0 = 224 → 160 ≤ b1) ∧ (b0 = 237 → b1 < 160) := sorry

private theorem utf8Byte4SecondOk_eq_true {b0 b1 : Nat}
    (h : utf8Byte4SecondOk b0 b1 = true) :
    128 ≤ b1 ∧ b1 < 192 ∧
      (b0 = 240 → 144 ≤ b1) ∧ (b0 = 244 → b1 < 144) := sorry

private def utf8ByteListLen : ByteList → Nat := sorry

private theorem validateUtf8ByteList_exists_chars :
    ∀ (n : Nat) (bs : ByteList), utf8ByteListLen bs ≤ n → validateUtf8ByteList bs = true →
      ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = byteListToUInt8List bs := sorry

private theorem validateUtf8ByteList_sound {bs : ByteList}
    (h : validateUtf8ByteList bs = true) :
    (byteArrayOfByteList bs).IsValidUTF8 := sorry

/-- Decode a UTF-8 byte list into a `String` for `.lit (.strVal s)` via 1-pass `O(N)`
`validateUtf8ByteList` + `String.fromUTF8` (zero `O(N²)` `ByteArray.validateUTF8`). -/
def decodeStringBlob? (bs : ByteList) : Option String := sorry

/-- Positional level parameter list `[0, 1, ..., n - 1]`. -/
def levelParamsRangeAux (i : Nat) : Nat → List LevelParam := sorry

def levelParamsRange (n : Nat) : List LevelParam := sorry

/-- Authenticated literal blob entry shared between `IxonWire` and `ClaimVerify`. -/
structure BlobEntry where
  addr : DigestWords
  bytes : ByteList
  deriving BEq, DecidableEq, Repr

def nthWExpr? : List WExpr → Nat → Option WExpr := sorry

def nthDigestWords? : List DigestWords → Nat → Option DigestWords := sorry

def mapWUnivs : List WUniv → List Ix.Kernel.Level := sorry

/-- Resolve a `NatList` of universe-table indices via `IdxLevelTree` (`O(log_4 U)` per index). -/
def resolveUnivIdxsTree (univsTree : IdxLevelTree) : NatList → Option (List Ix.Kernel.Level) := sorry

/-- Convert a flat 8-word `DigestWords` into an `Ix.Kernel.Key .anon`, renaming any address
bound in `roleTable` to its `roleKey` (`O(1)` `AddrNatTrie` lookup). -/
def keyOfAddr (roleTable : WRoleTable) (addr : DigestWords) : Key .anon := sorry

def mapRefKeys (roleTable : WRoleTable) : List DigestWords → List (Key .anon) := sorry

/-- Convert a flat 8-word `DigestWords` into an `Ix.Kernel.Key .anon`, checking
channel-7 model overrides (`modelKeys`) first and then `roleTable`. -/
def keyOfAddrWith (roleTable : WRoleTable) (modelKeys : AddrModelTrie)
    (addr : DigestWords) : Key .anon := sorry

/-- Build `IdxKeyTree` directly from `c.refs : List DigestWords` in one pass. -/
def buildRefKeysTreeAux (rt : WRoleTable) (idx : Nat) (acc : IdxKeyTree) :
    List DigestWords → IdxKeyTree := sorry

def buildRefKeysTree (rt : WRoleTable) (refs : List DigestWords) : IdxKeyTree := sorry

/-- Build `IdxKeyTree` from `c.refs` with optional channel-7 model key overrides. -/
def buildRefKeysTreeWithAux (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (idx : Nat) (acc : IdxKeyTree) : List DigestWords → IdxKeyTree := sorry

def buildRefKeysTreeWith (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (refs : List DigestWords) : IdxKeyTree := sorry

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
def convNatLit? (ctx : ConvCtx) (bIdx : Nat) : Option (Ix.Kernel.Expr .anon) := sorry

/-- Out-of-line helper converting a `.str bIdx` literal node (unboxed 2-word `Option`,
isolates `decodeStringBlob?` columns out of hot conversion/annotation chips). -/
def convStrLit? (ctx : ConvCtx) (bIdx : Nat) : Option (Ix.Kernel.Expr .anon) := sorry

/-- Pure first-order conversion of a `WExpr` to `Ix.Kernel.Expr .anon` against
pre-converted bottom-up `shareTree : IdxExprTree` (`O(log_4 S)` lookup per `.share i` —
eliminates exponential DAG re-expansion!) and packed read-only `ctx : ConvCtx`
(zero closures, zero linear table scans). -/
def wExprToKernelExprTreeFuel
    (shareTree : IdxExprTree)
    (ctx : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon) := sorry

/-- Syntactic depth fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`) for
`WExpr → Expr` conversion (enables exact `FuelErase` at `minFuel = 2^62 - 1`). -/
def wExprDepthFuel : Nat := 4611686018427387903

/-- Convert `c.sharing` ONCE bottom-up in forward index order `0, 1, ..., S-1` into an
`IdxExprTree` (preserving DAG sharing and matching `IxCK/Kernel/Ixon/Reader.lean:724`:
a sharing entry that fails leaves its slot empty and fails only if referenced). -/
def buildSharingTreeAux
    (ctx : ConvCtx)
    (idx : Nat) (acc : IdxExprTree) : List WExpr → IdxExprTree := sorry

def buildSharingTree
    (refsTree : IdxDigestTree)
    (refKeysTree : IdxKeyTree)
    (recurKeysTree : IdxKeyTree)
    (univsTree : IdxLevelTree)
    (blobs : BlobTrie)
    (sharing : List WExpr) : IdxExprTree := sorry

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

/-- 4-way radix index map `Nat → ShareSlot` (`O(log_4 S)` via Tier-2 `splitQuad`), replacing
`exprTree` + `rawTree` + `hasBinderTree` with one 7-word radix tree and zero DAG re-walks. -/
inductive IdxShareSlotTree where
  | empty
  | node (slot : ShareSlot) (c0 c1 c2 c3 : IdxShareSlotTree)
  deriving BEq, DecidableEq, Inhabited

/-- 4-way radix lookup `idx ↦ ShareSlot` (2-word unboxed return, zero `Option` wrapper). -/
def idxShareSlotLookup : IdxShareSlotTree → Nat → ShareSlot := sorry

/-- Fuel-bounded 4-way radix insert (`fuel = 17` covers every `< 2^32` Ixon index). -/
def idxShareSlotInsertFuel : Nat → IdxShareSlotTree → Nat → ShareSlot → IdxShareSlotTree := sorry

def idxShareSlotInsert (t : IdxShareSlotTree) (idx : Nat) (v : ShareSlot) : IdxShareSlotTree := sorry

/-- First-match lookup in `VariantExprs`. -/
def lookupVariantExprs (variant : Nat) : VariantExprs → Option (Ix.Kernel.Expr .anon) := sorry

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
def lookupVariantNodes (variant : Nat) : VariantNodes → Option (List WBinderNode) := sorry

/-- First-match insert into `VariantNodes` (keeps first block with matching `variant`). -/
def insertVariantNodesFirst (variant : Nat) (nodes : List WBinderNode) :
    VariantNodes → VariantNodes := sorry

/-- 4-way radix lookup `idx ↦ VariantNodes` (2-argument memoized chip, zero `&&` join points). -/
def idxBinderLookup : IdxBinderTree → Nat → VariantNodes := sorry

/-- Fuel-bounded 4-way radix insert (`fuel = 17` covers every `< 2^32` Ixon `TagN0Small` index). -/
def idxBinderInsertFuel : Nat → IdxBinderTree → Nat → Nat → List WBinderNode → IdxBinderTree := sorry

/-- Lookup `(idx, variant)` inside an `IdxBinderTree` (memoized on `(t, idx, variant)`,
zero `&&` join points). -/
def lookupBinderTree (t : IdxBinderTree) (idx variant : Nat) : Option (List WBinderNode) := sorry

/-- Indexed root + shared `WBinderBlock` tables built once per `WConstant` (1-argument
`buildBinderTables` is auto-memoized by Aiur across all roots of the same constant). -/
structure BinderTables where
  rootTree : IdxBinderTree
  sharedTree : IdxBinderTree
  deriving BEq, DecidableEq, Inhabited

def buildBinderTablesAux (rootT sharedT : IdxBinderTree) : List WBinderBlock → BinderTables := sorry

def buildBinderTables (blocks : List WBinderBlock) : BinderTables := sorry

/-- Compact read-only binder-annotation context packed into one 4-field struct (no `binders`,
no `rawTree`, no `hasBinderTree` — all sharing entries are already pre-converted in `slots`). -/
structure AnnotSlotCtx where
  slots : IdxShareSlotTree
  conv : ConvCtx
  remapLarge : Bool
  indLvls : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Convert a binder-free `WExpr` directly to `Ix.Kernel.Expr .anon` against `slots : IdxShareSlotTree`
(2-word unboxed `Option` return; stops immediately with `none` on any `.lam`/`.all` or non-`.plain`
`.share`, with cold arms out-of-lined into `convPlainSlotColdFuel`). -/
def convPlainSlotFuel
    (slots : IdxShareSlotTree)
    (conv : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon) := sorry

/-- Out-of-line cold arms (`.sort`, `.recur`, `.prj`, `.nat`, `.str`, `.letE`) for `convPlainSlotFuel`. -/
def convPlainSlotColdFuel
    (slots : IdxShareSlotTree)
    (conv : ConvCtx) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon) := sorry

/-- Lookup a `WBinderBlock` by `(shared, index, variant)` (first-order, zero `BEq` dict or `.match_1`). -/
def lookupBinderBlock (shared : Bool) (index variant : Nat) :
    List WBinderBlock → Option (List WBinderNode) := sorry

/-- Remap positional Ixon universe variables of a large-eliminator recursor or model
(`0 ↦ indLvls`, `k + 1 ↦ k`). -/
def remapLargeElimLevelIxon (indLvls : Nat) : Ix.Kernel.Level → Ix.Kernel.Level := sorry

def mapWUnivsLargeIxon (indLvls : Nat) : List WUniv → List Ix.Kernel.Level := sorry

def remapLargeParamNatList (indLvls : Nat) : NatList → List LevelParam := sorry

/-- Decode one `WBinderNode` into a pre-annotated `Ix.Kernel.BinderMeta`
(`IxVM/IxVM/Source/Convert.lean:357-370`); returns `none` for `.undecided`/`.share`.
When `remapLarge = true`, remaps positional Ixon params `0 ↦ indLvls, k+1 ↦ k`. -/
def wBinderNodeToMetaWith? (remapLarge : Bool) (indLvls : Nat) : WBinderNode → Option BinderMeta := sorry

def wBinderNodeToMeta? (n : WBinderNode) : Option BinderMeta := sorry

/-- Unboxed 3-word result of pre-order `BinderBlock` annotation (2 constructors, `w = 3 ≤ 3`,
zero ROM allocation per recursive call). -/
inductive AnnotRes where
  | fail
  | ok (expr : Ix.Kernel.Expr .anon) (restNodes : List WBinderNode)
  deriving BEq, DecidableEq

/-- Out-of-line multi-variant `.share` slot lookup for `annotateWExprSlotFuel`. -/
def annotShareMultiSlot (ves : VariantExprs) (nodes : List WBinderNode) : AnnotRes := sorry

/-- Pre-order `BinderBlock` attachment against bottom-up pre-annotated `actx.slots`:
- 3-word unboxed `AnnotRes` (zero per-call ROM boxing),
- 1 single `idxShareSlotLookup` per `.share idx` with zero recursion and zero DAG re-walks
  (`.plain ke` reuses binder-free exprs, `.v0 ke` handles 99.9% of binder-bearing shares in O(1),
  `.multi ves` delegates to cold `annotShareMultiSlot`),
- cold arms (`.sort`, `.recur`, `.prj`, `.nat`, `.str`, `.letE`) out-of-lined. -/
def annotateWExprSlotFuel
    (actx : AnnotSlotCtx) :
    Nat → WExpr → List WBinderNode → AnnotRes := sorry

/-- Out-of-line cold arms (`.sort`, `.recur`, `.prj`, `.nat`, `.str`, `.letE`) for
`annotateWExprSlotFuel`. -/
def annotateWExprSlotColdFuel
    (actx : AnnotSlotCtx) :
    Nat → WExpr → List WBinderNode → AnnotRes := sorry

/-- Annotate every `(variant, nodes)` block for one multi-variant sharing entry `se` bottom-up. -/
def annotShareVariants (actx : AnnotSlotCtx) (se : WExpr) : VariantNodes → VariantExprs := sorry

/-- Build `IdxShareSlotTree` in ONE bottom-up pass over `sharing` (`0 .. S - 1`) against
`sharedTree` (`binders.sharedTree`):
- Binder-free entries (`vns = .nil`): converted ONCE via `convPlainSlotFuel` → `.plain ke`.
- Single-variant `v = 0` binder-bearing entries (99.9%): annotated ONCE via
  `annotateWExprSlotFuel` → `.v0 ke` (zero unannotated pass, zero `rawTree`, zero `hasBinderTree`).
- Multi-variant or `v > 0` entries: annotated ONCE per variant → `.multi ves`. -/
def buildShareSlotTreeAux
    (conv : ConvCtx) (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls : Nat)
    (idx : Nat) (acc : IdxShareSlotTree) : List WExpr → IdxShareSlotTree := sorry

/-- Filtered bottom-up `IdxShareSlotTree` builder converting ONLY sharing entries marked in
`usedShare` (`O(|d.typ|)` for assumed `.thm`/`.opaq`/`.rPrj`/`.dPrj` constants). -/
def buildShareSlotTreeFilteredAux
    (usedShare : IdxBoolTree)
    (conv : ConvCtx) (sharedTree : IdxBinderTree) (remapLarge : Bool) (indLvls : Nat)
    (idx : Nat) (acc : IdxShareSlotTree) : List WExpr → IdxShareSlotTree := sorry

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

def RootConvRes.toExpr? : RootConvRes → Option (Ix.Kernel.Expr .anon) := sorry

def RootConvRes.isPre : RootConvRes → Bool := sorry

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
    (remapLarge : Bool) (indLvls : Nat) (sharing : List WExpr) : RootConvCtx := sorry

/-- Build filtered `RootConvCtx` once per assumed constant (`usedShare`-restricted bottom-up slots). -/
def mkRootConvCtxFiltered (usedShare : IdxBoolTree) (conv : ConvCtx) (blocks : List WBinderBlock)
    (remapLarge : Bool) (indLvls : Nat) (sharing : List WExpr) : RootConvCtx := sorry

/-- Cold unannotated fallback (only reached when a binder-bearing root has no valid decided
`WBinderBlock`): builds plain `IdxExprTree` on `sharing` and converts `e` without pre-annotation. -/
def convertRootUnannotFallback (conv : ConvCtx) (sharing : List WExpr) (e : WExpr) : RootConvRes := sorry

/-- Convert root expression `rootIdx` in 1 pass against `rctx : RootConvCtx`:
- With root binder block: runs `annotateWExprSlotFuel` directly against bottom-up `slots` (O(1) `.share`).
- Without root binder block: runs narrow `convPlainSlotFuel` (O(1) `.plain` `.share`, `.okPre`).
- Falls back to cold `convertRootUnannotFallback` only when a binder-bearing root lacks a valid block. -/
def convertRootSlotCtx (rctx : RootConvCtx) (rootIdx : Nat) (e : WExpr) : RootConvRes := sorry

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
    Option (Declaration .anon × Bool) := sorry

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into `(Declaration .anon, preAnnotated)`
using bottom-up DAG `mkRootConvCtx` + `convertRootSlotCtx` (attaching exact Ixon v5 `BinderBlock`
`PropWhen` tags whenever present & decided). -/
def wSingletonToDeclPre
    (roleTable : WRoleTable)
    (selfAddr : DigestWords)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : BlobTrie) :
    Option (Declaration .anon × Bool) := sorry

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into one
`Ix.Kernel.Declaration .anon` (projection over `wSingletonToDeclPre`). -/
def wSingletonToDecl
    (roleTable : WRoleTable)
    (selfAddr : DigestWords)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : BlobTrie) :
    Option (Declaration .anon) := sorry

private def sampleIdTy : WExpr := sorry
private def sampleIdVal : WExpr := sorry
private def colA : DigestWords := sorry
private def colB : DigestWords := sorry
private def colC : DigestWords := sorry
private def mkDeepShareTableAux (idx : Nat) : Nat → List WExpr := sorry
private def deepShareTable40 : List WExpr := sorry
private def emptyRoleTableBytes : ByteList := sorry
private def badVerRoleTableBytes : ByteList := sorry
private def sampleIdBytes : ByteList := sorry
private def sampleAssumedThmBytes : ByteList := sorry

end IxCCAiur.IxVM.IxonWire
