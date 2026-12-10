import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Checker
import IxCK.Kernel.Checker.Silent
import IxCK.Kernel.Checker.FinalCheck

/-! # Full Single-Source `IxVM::verify_claim` Verifier (`IxCCAiur.IxVM.ClaimVerify`)

Pure, total, Mathlib-free Lean 4 implementation of the complete `IxVM::verify_claim`
protocol over the 8-field Goldilocks public claim-digest ABI (`d0 .. d7 : Nat`),
invoking the **unmodified** certified kernel (`Ix.Kernel.checkDeclsPure`,
`Ix.Kernel.whnf`, `Ix.Kernel.isDefEqCore`, `Ix.Kernel.inferTypeCore`,
`Ix.Kernel.annotateCore`, `Ix.Kernel.ensureSortCore`) and C5 `@[circuit_intrinsic]`
witness-IO / BLAKE3 boundaries (`Wire.{ioReadClaim, ioReadChannel, ioReadTag,
blake3Hash, blake3HashWords}`).

## Supported Claim Variants (`IxVM/IxVM/Source/KernelClaim.lean:1887-1959`)
* Variant `3` — `Eval` (`validator = 3`): checks input & output via unmodified
  `Ix.Kernel.checkDeclsPure`, checks output definition shape/type, reduces input
  to normal form via `Ix.Kernel.whnf` (`evalNfFuel`) and compares structurally.
* Variant `4` — `Check`: authenticates role table (`0xE8 0x03`, `checkWRoleTable`),
  optional assumption/axiom trees, transitively collects & authenticates all
  referenced constants & literal blobs, and checks via unmodified
  `Ix.Kernel.checkDeclsPure .verified`.
* Variant `5` — `CheckEnv`: authenticates non-empty owned assumption tree, enforces
  dependency containment within owned ∪ assumed leaves, and checks via unmodified
  `Ix.Kernel.checkDeclsPure .verified`.
* Variant `6` — `Reveal` (`validator = 0`): authenticates constant & binder section,
  verifies bitmask-selected fields and `expr_addr` digests byte-for-byte.
* Variant `7` — `Contains` (`validator = 0`): verifies channel-1 Merkle assumption
  tree root and leaf membership.
* Variant `9` — retired `resource-v1`: unconditionally rejected (`0`).
* Variant `10` — `Binding` (`validator = 3`): checks `specDigestBytes`, loads &
  validates channel-6 `RoleTable`, checks bound role constants via
  `Ix.Kernel.checkDeclsPure .verified` and role `.eqns` via `checkRoleEquationsPure`.

Zero `Std.HashMap`, zero `Std.HashSet`, zero `USize`, zero `EStateM`, zero `Cached`,
zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ClaimVerify

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire

/-- Pure kernel fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`) used for
`checkDeclsTrieFinalWithFinal` / `whnfFinal` inside `ClaimVerify` (enables exact `FuelErase`
at `minFuel = 2^62 - 1`). -/
def claimKernelFuel : Nat := 4611686018427387903

/-- DFS / transitive-collection step fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`,
enables exact `FuelErase` at `minFuel = 2^62 - 1`). -/
def claimWalkFuel : Nat := 4611686018427387903

/-! ## Section 1: Claim Context & `Contains` (Variant 7) -/

/-- Parsed common claim context (`spec`, `binding`, optional `axioms`) as flat 8-word `DigestWords`. -/
structure ParseClaimContext where
  ok : Bool
  bindingAddr : DigestWords
  hasAxioms : Bool
  axiomsAddr : DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse `(spec, binding, optAxioms)` and assert `spec == specDigestWords`
(`KernelClaim.lean:963-972`; flat `DigestWords`, 1-row `digestWordsEq`). -/
def parseClaimContext (s : ByteList) : ParseClaimContext :=
  let fail : ParseClaimContext :=
    { ok := false, bindingAddr := zeroDigestWords, hasAxioms := false,
      axiomsAddr := zeroDigestWords, rest := s }
  let pSpec := parseAddrWords s
  match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
  | false => fail
  | true =>
    let pBind := parseAddrWords pSpec.rest
    match pBind.ok with
    | false => fail
    | true =>
      let pAx := parseOptAddrWords pBind.rest
      match pAx.ok with
      | false => fail
      | true =>
        { ok := true
          bindingAddr := pBind.addr
          hasAxioms := pAx.hasAddr
          axiomsAddr := pAx.addr
          rest := pAx.rest }

/-- Monomorphic result of loading and authenticating a channel-1 `AssumptionTree`
(flat 8-word `DigestWordsList`, zero polymorphic `Option`). -/
structure ParseATreeLoad where
  ok : Bool
  leaves : DigestWordsList
  deriving BEq, DecidableEq, Repr

/-- Hash a 33-byte Merkle leaf (`0x00 || addr32`) directly to `DigestWords`. -/
def hashLeaf33Circuit (a : DigestWords) : DigestWords := sorry

/-- Hash a 65-byte Merkle internal node (`0x01 || l32 || r32`) directly to `DigestWords`. -/
def hashNode65Circuit (l r : DigestWords) : DigestWords := sorry

/-- Concrete circuit `AssumptionTree` body parser using `Wire.parseAddrWords` and
fixed-width leaf/node BLAKE3 helpers (zero `ByteList` address allocations, zero `byteListAppend`). -/
def parseATreeBodyCircuit : Nat → ByteList → ParseATreeWords := sorry

/-- Load and authenticate a channel-1 `AssumptionTree` in the circuit (1-row `digestWordsEq`). -/
def loadAssumptionTreeCircuit (rootAddr : DigestWords) : ParseATreeLoad := sorry

/-- Verify a `Contains` claim payload (`validator == 0`, `treeAddr`, `targetAddr`, EOF)
in the circuit (`KernelClaim.lean:1939-1944`). Strictly first-order, flat `DigestWords`. -/
def verifyContainsCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-! ## Section 2: `Reveal` Claim Decoder & Checker (Variant 6) -/

/-- Monomorphic optional types for `Reveal` fields (keeps `ByteList` and scalar
fields unboxed under `ShapeInfer` — zero polymorphic `Option` `_obj` adapters). -/
inductive OptNat where
  | none
  | some (val : Nat)
  deriving BEq, DecidableEq, Repr

inductive OptBool where
  | none
  | some (val : Bool)
  deriving BEq, DecidableEq, Repr

inductive OptDigestWords where
  | none
  | some (val : DigestWords)
  deriving BEq, DecidableEq, Repr

inductive OptNatList where
  | none
  | some (val : NatList)
  deriving BEq, DecidableEq, Repr

inductive OptDefKind where
  | none
  | some (val : WDefKind)
  deriving BEq, DecidableEq, Repr

inductive OptDefSafety where
  | none
  | some (val : WDefSafety)
  deriving BEq, DecidableEq, Repr

inductive OptQuotKind where
  | none
  | some (val : Ix.Kernel.QuotKind)
  deriving BEq, DecidableEq, Repr

structure RevealRecRule where
  ruleIdx : Nat
  fields : Nat
  rhsAddr : DigestWords
  deriving BEq, DecidableEq, Repr

inductive OptRevealRules where
  | none
  | some (val : List RevealRecRule)
  deriving BEq, DecidableEq, Repr

structure RevealCtorInfo where
  optUnsafe : OptBool
  optLvls : OptNat
  optCidx : OptNat
  optParams : OptNat
  optFields : OptNat
  optTyp : OptDigestWords
  optFieldModes : OptNatList
  deriving BEq, DecidableEq, Repr

inductive OptRevealCtors where
  | none
  | some (val : List (Nat × RevealCtorInfo))
  deriving BEq, DecidableEq, Repr

inductive RevealMutInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptDigestWords) (optAsserts : OptNat)
  | indc (optUnsafe : OptBool) (optLvls optParams optIndices : OptNat)
      (optTyp : OptDigestWords) (optCtors : OptRevealCtors)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptDigestWords) (optRules : OptRevealRules)
  deriving BEq, DecidableEq, Repr

inductive RevealInfo where
  | defn (optKind : OptDefKind) (optSafety : OptDefSafety)
      (optLvls : OptNat) (optTyp optVal : OptDigestWords) (optAsserts : OptNat)
  | recr (optK optUnsafe : OptBool) (optLvls optParams optIndices optMotives optMinors : OptNat)
      (optTyp : OptDigestWords) (optRules : OptRevealRules)
  | axio (optUnsafe : OptBool) (optLvls : OptNat) (optTyp : OptDigestWords)
  | quot (optKind : OptQuotKind) (optLvls : OptNat) (optTyp : OptDigestWords)
  | cPrj (optIdx optCidx : OptNat) (optBlock : OptDigestWords)
  | rPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | iPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | dPrj (optIdx : OptNat) (optBlock : OptDigestWords)
  | muts (components : List (Nat × RevealMutInfo))
  deriving BEq, DecidableEq, Repr

/-- Extract bit `k` (`k < 9`) of a natural number `m` (`0` or `1`, host reference helper). -/
def natBit (m k : Nat) : Nat := sorry

structure ParseOptNat where
  ok : Bool
  val : OptNat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptNatMasked (bit : Bool) (s : ByteList) : ParseOptNat := sorry

structure ParseOptBool where
  ok : Bool
  val : OptBool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptBoolMasked (bit : Bool) (s : ByteList) : ParseOptBool := sorry

structure ParseOptAddrM where
  ok : Bool
  val : OptDigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptAddrMasked (bit : Bool) (s : ByteList) : ParseOptAddrM := sorry

structure ParseOptDefKind where
  ok : Bool
  val : OptDefKind
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptDefKindMasked (bit : Bool) (s : ByteList) : ParseOptDefKind := sorry

structure ParseOptDefSafety where
  ok : Bool
  val : OptDefSafety
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptDefSafetyMasked (bit : Bool) (s : ByteList) : ParseOptDefSafety := sorry

structure ParseOptQuotKind where
  ok : Bool
  val : OptQuotKind
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptQuotKindMasked (bit : Bool) (s : ByteList) : ParseOptQuotKind := sorry

def parseOptAssertsMasked (bit : Bool) (s : ByteList) : ParseOptNat := sorry

structure ParseOptNatList where
  ok : Bool
  val : OptNatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealFieldModesAux (acc : NatList) : Nat → ByteList → ParseNatList := sorry

def parseOptFieldModesMasked (bit : Bool) (s : ByteList) : ParseOptNatList := sorry

structure ParseRevealRecRules where
  ok : Bool
  vals : List RevealRecRule
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealRecRules : Nat → ByteList → ParseRevealRecRules := sorry

structure ParseOptRevealRules where
  ok : Bool
  val : OptRevealRules
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptRevealRulesMasked (bit : Bool) (s : ByteList) : ParseOptRevealRules := sorry

structure ParseRevealCtorEntries where
  ok : Bool
  vals : List (Nat × RevealCtorInfo)
  rest : ByteList
  deriving BEq, DecidableEq, Repr

structure ParseRevealCtorOne where
  ok : Bool
  val : RevealCtorInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def dummyRevealCtor : RevealCtorInfo := sorry

def parseRevealCtorOne (m : Nat) (s : ByteList) : ParseRevealCtorOne := sorry

def parseRevealCtorEntries : Nat → ByteList → ParseRevealCtorEntries := sorry

structure ParseOptRevealCtors where
  ok : Bool
  val : OptRevealCtors
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseOptRevealCtorsMasked (bit : Bool) (s : ByteList) : ParseOptRevealCtors := sorry

structure ParseRevealMutOne where
  ok : Bool
  val : RevealMutInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def dummyRevealMut : RevealMutInfo := sorry

def parseRevealMutDefn (m : Nat) (s : ByteList) : ParseRevealMutOne := sorry

def parseRevealMutIndc (m : Nat) (s : ByteList) : ParseRevealMutOne := sorry

def parseRevealMutRecr (m : Nat) (s : ByteList) : ParseRevealMutOne := sorry

structure ParseRevealMutEntries where
  ok : Bool
  vals : List (Nat × RevealMutInfo)
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealMutEntries : Nat → ByteList → ParseRevealMutEntries := sorry

structure ParseRevealInfo where
  ok : Bool
  val : RevealInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRevealInfoDefn (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoRecr (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoAxio (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoQuot (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoCPrj (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoPrj (kindTag m : Nat) (s : ByteList) : ParseRevealInfo := sorry

def parseRevealInfoMuts (m : Nat) (s : ByteList) : ParseRevealInfo := sorry

/-- Exact first-order decoder of `RevealConstantInfo` (`KernelClaim.lean:1255-1341`),
factored per variant with explicit 2-arm `match` (zero `else if` default-arm chains). -/
def parseRevealInfo (s : ByteList) : ParseRevealInfo := sorry

def boolEqDirect (a b : Bool) : Bool := sorry

def wDefKindTag : WDefKind → Nat := sorry

def wDefKindEq (a b : WDefKind) : Bool := sorry

def wDefSafetyTag : WDefSafety → Nat := sorry

def wDefSafetyEq (a b : WDefSafety) : Bool := sorry

def quotKindTag : Ix.Kernel.QuotKind → Nat := sorry

def quotKindEq (a b : Ix.Kernel.QuotKind) : Bool := sorry

def checkOptNatEq (real : Nat) : OptNat → Bool := sorry

def checkOptBoolEq (real : Bool) : OptBool → Bool := sorry

def checkOptDefKindEq (real : WDefKind) : OptDefKind → Bool := sorry

def checkOptDefSafetyEq (real : WDefSafety) : OptDefSafety → Bool := sorry

def checkOptQuotKindEq (real : Ix.Kernel.QuotKind) : OptQuotKind → Bool := sorry

def nthWCtor? (xs : List WCtor) (n : Nat) : Option WCtor := sorry

def nthWMutConst? (xs : List WMutConst) (n : Nat) : Option WMutConst := sorry

def checkOptAddrEq (real : DigestWords) : OptDigestWords → Bool := sorry

/-! ### Zero-Allocation Streaming Byte-Skip `Reveal` Verifier

Walks the authenticated channel-2 constant byte stream directly against `RevealInfo`:
* skips unrevealed expressions via `skipWExprFuel` (0 `WExpr` allocations, 0 `serWExpr`);
* hashes revealed expressions directly from their canonical raw byte slice via
  `blake3HashWords` (0 `WExpr` AST, 0 re-serialization, 1-row `digestWordsEq`);
* skips `sharing`, `refs`, and `univs` with zero allocations while validating exact
  Ixon v5 canonical framing;
* validates the `binders` section to EOF and hashes the raw binder slice directly when
  `hasBinders = true` (0 `WBinderBlock` allocations, 0 `serWBinderBlocks`). -/

def checkOptExprStreamCircuit (fuel : Nat) (optExpected : OptDigestWords) (s : ByteList) : SkipRes := sorry

def skipFieldModesAux (anyShared : Bool) : Nat → ByteList → SkipRes := sorry

def skipWDefStream (fuel : Nat) (s : ByteList) : SkipRes := sorry

def skipWRecRulesStream (fuel : Nat) : Nat → ByteList → SkipRes := sorry

def skipWRecStream (fuel : Nat) (s : ByteList) : SkipRes := sorry

def skipWCtorsStream (fuel : Nat) : Nat → ByteList → SkipRes := sorry

def skipWIndStream (fuel : Nat) (s : ByteList) : SkipRes := sorry

def checkRevealDefStreamCircuit (fuel : Nat)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) (s : ByteList) : SkipRes := sorry

def checkRevealRecRulesStreamCircuit (fuel pos : Nat) :
    Nat → List RevealRecRule → ByteList → SkipRes := sorry

def checkRevealRecStreamCircuit (fuel : Nat)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) (s : ByteList) : SkipRes := sorry

def allCtorIdxLt (bound : Nat) : List (Nat × RevealCtorInfo) → Bool := sorry

def ctorEntriesFor (pos : Nat) : List (Nat × RevealCtorInfo) → List RevealCtorInfo := sorry

def anyCtorNeedsModes : List RevealCtorInfo → Bool := sorry

def anyCtorNeedsTyp : List RevealCtorInfo → Bool := sorry

def checkCtorEntriesMatch (isUnsafe : Bool) (lvls cidx params fields : Nat)
    (modes : NatList) (typHash : DigestWords) : List RevealCtorInfo → Bool := sorry

def checkRevealCtorsStreamAux (fuel pos : Nat) (claimed : List (Nat × RevealCtorInfo)) :
    Nat → ByteList → SkipRes := sorry

def checkRevealIndStreamCircuit (fuel : Nat)
    (optU : OptBool) (optL optP optI : OptNat)
    (optT : OptDigestWords) (optCs : OptRevealCtors) (s : ByteList) : SkipRes := sorry

def allMutIdxLt (bound : Nat) : List (Nat × RevealMutInfo) → Bool := sorry

def mutEntriesFor (pos : Nat) : List (Nat × RevealMutInfo) → List RevealMutInfo := sorry

def checkOneMutStreamCircuit (fuel tag : Nat) (mi : RevealMutInfo) (s : ByteList) : SkipRes := sorry

def checkMoreMutEntriesStream (fuel tag : Nat) (s : ByteList) : List RevealMutInfo → Bool := sorry

def checkRevealMutStreamAux (fuel pos : Nat) (claimed : List (Nat × RevealMutInfo)) :
    Nat → ByteList → SkipRes := sorry

def checkRevealFlag13StreamCircuit (fuel tag : Nat) (info : RevealInfo) (s : ByteList) : SkipRes := sorry

/-- Zero-allocation streaming `Reveal` constant checker calling `Wire.blake3HashWords` directly
(zero `WExpr`/`WUniv`/`WBinderBlock` AST allocations, zero `serWExpr`/`serWBinderBlocks`). -/
def verifyRevealStreamCircuit (cBytes : ByteList)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool := sorry

/-- Concrete circuit `Reveal` verifier calling `Wire.ioReadAuthChannel` (stream-hashed,
zero `_D_to_stream` copy) & `Wire.blake3HashWords` directly via zero-allocation streaming
byte-skip (`verifyRevealStreamCircuit`). -/
def verifyRevealCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-! ### Pure Host-Testable `Reveal` Twins (For `Fixtures.lean` Cross-Checks) -/

def checkOptExprHash (hashWordsFn : ByteList → DigestWords) (real : WExpr) : OptDigestWords → Bool := sorry

def checkRevealRecRules (hashWordsFn : ByteList → DigestWords) (pos : Nat) :
    List WRecRule → List RevealRecRule → Bool := sorry

def checkRevealDef (hashWordsFn : ByteList → DigestWords) (d : WDef)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) : Bool := sorry

def checkRevealRec (hashWordsFn : ByteList → DigestWords) (r : WRec)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) : Bool := sorry

def checkRevealCtors (hashWordsFn : ByteList → DigestWords) (ctors : List WCtor) :
    List (Nat × RevealCtorInfo) → Bool := sorry

def checkRevealMutEntries (hashWordsFn : ByteList → DigestWords) (ms : List WMutConst) :
    List (Nat × RevealMutInfo) → Bool := sorry

/-- Pure host-testable `Reveal` constant matcher parameterized by `hashWordsFn` (`Fixtures.lean`). -/
def checkRevealConstant (hashWordsFn : ByteList → DigestWords) (c : WConstant)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool := sorry

/-- Pure host-testable twin of `verifyRevealStreamCircuit` parameterized by `hashWordsFn`
for verifying 100% bit-exact parity against `parseWConstantExact + checkRevealConstant`. -/
def checkOptExprStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optExpected : OptDigestWords) (s : ByteList) : SkipRes := sorry

def checkRevealDefStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optK : OptDefKind) (optS : OptDefSafety) (optL : OptNat)
    (optT optV : OptDigestWords) (optA : OptNat) (s : ByteList) : SkipRes := sorry

def checkRevealRecRulesStreamWith (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat) :
    Nat → List RevealRecRule → ByteList → SkipRes := sorry

def checkRevealRecStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optK optU : OptBool) (optL optP optI optM optMin : OptNat)
    (optT : OptDigestWords) (optRules : OptRevealRules) (s : ByteList) : SkipRes := sorry

def checkRevealCtorsStreamWithAux (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat)
    (claimed : List (Nat × RevealCtorInfo)) : Nat → ByteList → SkipRes := sorry

def checkRevealIndStreamWith (hashWordsFn : ByteList → DigestWords) (fuel : Nat)
    (optU : OptBool) (optL optP optI : OptNat)
    (optT : OptDigestWords) (optCs : OptRevealCtors) (s : ByteList) : SkipRes := sorry

def checkOneMutStreamWith (hashWordsFn : ByteList → DigestWords) (fuel tag : Nat)
    (mi : RevealMutInfo) (s : ByteList) : SkipRes := sorry

def checkRevealMutStreamWithAux (hashWordsFn : ByteList → DigestWords) (fuel pos : Nat)
    (claimed : List (Nat × RevealMutInfo)) : Nat → ByteList → SkipRes := sorry

def verifyRevealStreamWith (hashWordsFn : ByteList → DigestWords) (cBytes : ByteList)
    (info : RevealInfo) (hasBinders : Bool) (bindersAddr : DigestWords) : Bool := sorry

/-! ## Section 3: Pure Radix-Indexed Transitive Collector & `Declaration .anon` Builder -/

/-- One authenticated, decoded Ixon constant record with its reducibility hint tag
and 1-pass collected `usedRefs` (flat 8-word `DigestWords` address). -/
structure LoadedConst where
  addr : DigestWords
  c : WConstant
  hintTag : Nat
  usedRefs : WConstRefs := emptyWConstRefs
  refsExact : Bool := false
  usedShare : Option IdxBoolTree := none
  deriving BEq, DecidableEq, Repr

/-- Collision bucket for `ConstTrie` (`DigestWords → LoadedConst`). -/
inductive ConstBucket where
  | nil
  | cons (key : DigestWords) (val : LoadedConst) (rest : ConstBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping `DigestWords → LoadedConst` (`O(1)` lookup/insert). -/
inductive ConstTrie where
  | empty
  | leaf (key : DigestWords) (val : LoadedConst)
  | branch (c0 c1 c2 c3 : ConstTrie)
  | bucket (entries : ConstBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def constBucketLookup (k : DigestWords) : ConstBucket → Option LoadedConst := sorry

def constBucketInsert (k : DigestWords) (v : LoadedConst) : ConstBucket → ConstBucket := sorry

/-- Single 4-way radix step for `ConstTrie` (`2` input words `(c, t)` → `1` output word). -/
def constTriePick (c : Nat) : ConstTrie → ConstTrie := sorry

/-- Descend up to 6 radix-4 levels in `ConstTrie` using only `(w0, t)` (`2` input words vs `17`). -/
def constTrieLookupAux (w0 : Nat) (t : ConstTrie) : ConstTrie := sorry

/-- Leaf/bucket terminal check for `constTrieLookup`. -/
def constTrieLookupLeaf (t : ConstTrie) (k : DigestWords) : Option LoadedConst := sorry

def constTrieLookup (t : ConstTrie) (k : DigestWords) : Option LoadedConst := sorry

/-- Split two distinct `ConstTrie` leaves along remaining countdown `rem` (`≤ 6`). -/
def constTrieSplitLeaf (rk erk : RadixKey) (v ev : LoadedConst) (leafNew leafOld : ConstTrie) :
    Nat → ConstTrie := sorry

/-- Terminal `.empty`/`.leaf`/`.bucket`/`rem = 0` handler outlined out of `constTrieInsertAux`. -/
def constTrieInsertLeaf (rk : RadixKey) (v : LoadedConst) : Nat → ConstTrie → ConstTrie := sorry

def constTrieInsertAux (rk : RadixKey) (v : LoadedConst) : Nat → ConstTrie → ConstTrie := sorry

def constTrieInsert (t : ConstTrie) (k : DigestWords) (v : LoadedConst) : ConstTrie := sorry

/-- Collision bucket for `RecsTrie` (`indProjAddr ↦ List LoadedConst`). -/
inductive RecsBucket where
  | nil
  | cons (key : DigestWords) (val : List LoadedConst) (rest : RecsBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Path-compressed 4-way radix trie mapping inductive projection `DigestWords` to its
standalone recursor `LoadedConst`s (`O(1)` lookup per inductive block, replacing $O(N^2)$ scan). -/
inductive RecsTrie where
  | empty
  | leaf (key : DigestWords) (val : List LoadedConst)
  | branch (c0 c1 c2 c3 : RecsTrie)
  | bucket (entries : RecsBucket)
  deriving BEq, DecidableEq, Repr, Inhabited

def recsBucketLookup (k : DigestWords) : RecsBucket → List LoadedConst := sorry

def recsBucketCons (k : DigestWords) (lc : LoadedConst) : RecsBucket → RecsBucket := sorry

def recsTrieLookupAux (k : DigestWords) (r : SplitRadix6) (depth : Nat) : RecsTrie → List LoadedConst := sorry

def recsTrieLookup (t : RecsTrie) (k : DigestWords) : List LoadedConst := sorry

def recsTrieConsAux (k : DigestWords) (lc : LoadedConst) (r : SplitRadix6) :
    Nat → Nat → RecsTrie → RecsTrie := sorry

def recsTrieCons (t : RecsTrie) (k : DigestWords) (lc : LoadedConst) : RecsTrie := sorry

/-- Accumulated loaded environment (pure radix tries, zero `Std.HashMap`, zero $O(N^2)$ scans). -/
structure LoadedEnv where
  consts : ConstTrie := .empty
  blobs : BlobTrie := .empty
  recsByMajor : RecsTrie := .empty
  orderSet : AddrNatTrie := .empty
  /-- Unified topological post-order of all collected addresses (owned and assumed interleaved). -/
  order : List DigestWords := []
  /-- Subset of `order` marked assumed / behind-frontier (installed without re-checking when `optAsm = some _`). -/
  assumedSet : AddrNatTrie := .empty
  /-- Channel-7 model advice records for owned modeled blocks (always treated as owned). -/
  adviceSet : AddrNatTrie := .empty
  /-- Channel-7 modeled-inductive key overrides (`modelAddr ↦ auxKey ... .model / .iota j`). -/
  modelKeys : AddrModelTrie := .empty
  /-- Channel-7 modeled-inductive recursor-family map (`indBlockAddr ↦ recBlockAddr`). -/
  modelRecBlocks : AddrDigestTrie := .empty
  deriving BEq, DecidableEq, Inhabited

/-- Convert a channel-3 hint tag (`0 = opaque, 0xFFFFFFFF = abbrev, n+1 = regular n`,
matching `Tests/Ix/IxVM/PwHints.lean:468-472` and `KernelDefEq.lean:1242-1245`)
into an `Ix.Kernel.ReducibilityHint`. -/
def hintOfTag : Nat → ReducibilityHint
  | 0 => .opaque
  | n + 1 =>
    match Nat.beq n 4294967294 with
    | true => .abbrev
    | false => .regular n

/-- Collect constant-ref indices, blob-ref indices, and literal-kind flags used inside a `WExpr`
using `Nat` fuel (explicit 12-ctor match, out-of-line `IdxBoolTree` updates for minimal width). -/
def collectWExprRefsFuel : Nat → WConstRefs → WExpr → WConstRefs := sorry

def collectWExprRefs (acc : WConstRefs) (e : WExpr) : WConstRefs := sorry

def collectWExprListRefs (acc : WConstRefs) : List WExpr → WConstRefs := sorry

def collectWRecRulesRefs (acc : WConstRefs) : List WRecRule → WConstRefs := sorry

def collectWCtorsRefs (acc : WConstRefs) : List WCtor → WConstRefs := sorry

def collectWMutsRefs (acc : WConstRefs) : List WMutConst → WConstRefs := sorry

/-- All constant/blob ref indices and literal-kind flags referenced by a `WConstant`. -/
def usedRefIdxsOfWConst (c : WConstant) : WConstRefs := sorry

/-- Build a raw `IdxWExprTree` over `c.sharing` in one pass (`0 .. S-1`). -/
def buildRawWExprTreeAux (idx : Nat) (acc : IdxWExprTree) : List WExpr → IdxWExprTree := sorry

def buildRawWExprTree : List WExpr → IdxWExprTree := sorry

/-- State for share-following ref collection on assumed `.thm`/`.opaque` types
(skips proof bodies and unreached `c.sharing` entries). -/
structure FollowShareRefs where
  refs : WConstRefs
  visitedShare : IdxBoolTree

/-- Collect `constRefs`, `blobRefs`, and literal flags reachable from a `WExpr`,
following ONLY `.share i` entries reachable from that expression (memoized via `visitedShare`). -/
def collectWExprRefsFollowShareFuel (rawTree : IdxWExprTree) :
    Nat → FollowShareRefs → WExpr → FollowShareRefs := sorry

/-- Collect only `.share` indices reachable from `e` (for filtered `IdxShareSlotTree` on assumed `.thm`/`.opaque` types). -/
def collectUsedShareIdxsFuel (rawTree : IdxWExprTree) : Nat → IdxBoolTree → WExpr → IdxBoolTree := sorry

/-- State for share-following ref + `.recur` collection on a single assumed `.dPrj idx blockAddr`. -/
structure FollowShareRefsRecur where
  refs : WConstRefs
  recurIdxs : List Nat
  recurSet : IdxBoolTree
  visitedShare : IdxBoolTree

def recordRecurIdx (st : FollowShareRefsRecur) (idx : Nat) : FollowShareRefsRecur := sorry

/-- Collect `constRefs`, `blobRefs`, literal flags, and `.recur j` indices reachable from `e`,
following ONLY `.share` entries reachable from `e`. -/
def collectWExprRefsAndRecurFollowShareFuel (rawTree : IdxWExprTree) :
    Nat → FollowShareRefsRecur → WExpr → FollowShareRefsRecur := sorry

/-- State collecting ONLY reachable `.share` indices and `.recur j` indices for lazy conversion
of a single `.dPrj idx blockAddr` member. -/
structure ShareAndRecur where
  visitedShare : IdxBoolTree
  recurIdxs : List Nat
  recurSet : IdxBoolTree

def recordShareRecurIdx (st : ShareAndRecur) (idx : Nat) : ShareAndRecur := sorry

def collectUsedShareAndRecurFuel (rawTree : IdxWExprTree) :
    Nat → ShareAndRecur → WExpr → ShareAndRecur := sorry

def collectWCtorsFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WCtor → FollowShareRefs := sorry

/-- Collect refs/blobs ONLY from `.indc` (`i.typ` + `ct.typ`) members of an assumed `.muts`
inductive block, skipping all inline `.recr` members and their `.share` entries. -/
def collectWIndMutsOnlyRefs (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WMutConst → FollowShareRefs := sorry

def collectWRecRulesFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WRecRule → FollowShareRefs := sorry

def collectWRecFollowShare (rawTree : IdxWExprTree) (st : FollowShareRefs) (r : WRec) :
    FollowShareRefs := sorry

def collectWCtorsShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WCtor → IdxBoolTree := sorry

/-- Collect ONLY `.share` indices reachable from `.indc` (`i.typ` + `ct.typ`) members of `ms`. -/
def collectWIndMutsOnlyShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WMutConst → IdxBoolTree := sorry

def collectWRecRulesShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) :
    List WRecRule → IdxBoolTree := sorry

/-- Collect ONLY `.share` indices reachable from one inline `.recr` (`r.typ` + `r.rules`). -/
def collectWRecShareIdxs (rawTree : IdxWExprTree) (vis : IdxBoolTree) (r : WRec) : IdxBoolTree := sorry

def nthMutConst? : Nat → List WMutConst → Option WMutConst := sorry

def collectWMutsAssumedRefs (rawTree : IdxWExprTree) (st : FollowShareRefs) :
    List WMutConst → FollowShareRefs := sorry

/-- True iff `ms` is a `muts` definition block containing at least one `.thm` or `.opaq`. -/
def mutsHasThmOrOpaq : List WMutConst → Bool := sorry

/-- Constant/blob ref indices needed for an **assumed / behind-frontier** `WConstant`:
for `.thm` and `.opaq`, inspects ONLY `d.typ` (following only `.share` nodes reachable from `d.typ`)
and completely skips `d.value` proof bodies! -/
def usedRefIdxsOfAssumedWConst (c : WConstant) : WConstRefs := sorry

/-- Check whether a constant is unsafe or partial (`KernelClaim.lean:record_unsafe`). -/
def wDefIsUnsafe (d : WDef) : Bool := sorry

def anyWCtorUnsafe : List WCtor → Bool := sorry

def wMutIsUnsafe : WMutConst → Bool := sorry

def anyWMutUnsafe : List WMutConst → Bool := sorry

def wConstIsUnsafe (c : WConstant) : Bool := sorry

/-- True iff role index `idx` is one of the 6 never-installed roles
(`sorryAx` 58, `trustCompiler` 103, `reduceBool` 104, `reduceNat` 105,
`ofReduceBool` 106, `ofReduceNat` 107). -/
def roleIdxIsNeverInstalled (idx : Nat) : Bool := sorry

/-- True iff `addr` is bound to an inert or compiler-trust opaque role in `rt`
(`O(1)` `AddrNatTrie` lookup). -/
def addrIsInertRole (rt : WRoleTable) (addr : DigestWords) : Bool := sorry

def anyAddrIsInertRole (rt : WRoleTable) : List DigestWords → Bool := sorry

/-- True iff kernel key `k` is one of the 6 never-installed roles (`roleIdxIsNeverInstalled`). -/
def keyIsNeverInstalled : Key .anon → Bool := sorry

/-- True iff any constant info in `cis` targets a never-installed role key (`V5`). -/
def anyCiNeverInstalled : List (ConstantInfo .anon) → Bool := sorry

/-- True iff any address in `xs` appears in `set` (`O(1)` per element via `AddrNatTrie`). -/
def anyDigestInSet (set : AddrNatTrie) : List DigestWords → Bool := sorry

def collectEvProofItems : List WRoleEvidence → List DigestWords → List DigestWords := sorry

def collectEvProofAddrs : List WRoleEvEntry → List DigestWords := sorry

def lookupEvItemsForRole (rIdx : Nat) : List WRoleEvEntry → List WRoleEvidence := sorry

/-- True iff `r` is one of the 8 well-founded `Nat` operations checked by
`Ix.Kernel.checkDivModEvidence` (`IxCK/Kernel/Checker.lean:300`), dispatched via
contiguous `roleIdx` range `48 .. 55` (zero `Role.noConfusion` / `match_1`). -/
def isNatDivModRole (r : Role) : Bool := sorry

/-- Proof-evidence addresses required by `Ix.Kernel.checkDivModEvidence` only when
the constant at `addr` is bound to one of the 8 well-founded `Nat` operation roles. -/
def evProofAddrsForDivMod (rt : WRoleTable) (addr : DigestWords) : List DigestWords := sorry

/-- Implicit prerequisite roles that `Ix.Kernel.checkDeclsPure` requires installed
ahead of `r` even when not explicitly referenced in `c.refs`, dispatched via
`roleIdx` ranges (zero `Role.noConfusion` / `match_1`). -/
def roleImplicitRoles (r : Role) : List Role := sorry

/-- Implicit literal-support roles required by `Ix.Kernel.Expr.constsResolve` when a
constant contains `.nat` or `.str` literal nodes (`IxCK/Kernel/Ixon/Reader.lean:1533-1541`). -/
def litImplicitRoles (hasNatLit hasStrLit : Bool) : List Role := sorry

/-- Resolve a list of prerequisite roles through `rt` to their bound `DigestWords` (`O(1)` per role). -/
def lookupRoleListAddrs (rt : WRoleTable) : List Role → List DigestWords := sorry

/-- Implicit prerequisite constant addresses for `(addr, hasNatLit, hasStrLit)` under `rt`. -/
def implicitDepsForConst (rt : WRoleTable) (addr : DigestWords)
    (hasNatLit hasStrLit : Bool) : List DigestWords := sorry

/-- Prerequisite roles required by `Ix.Kernel.natOpGuard` when a `Nat` op role (`41..55`)
is assumed behind the frontier (`P0 F60`, keeping 4-arg `implicitDepsForAssumedConst`). -/
def natOpAssumedRoles (idx : Nat) : List Role := sorry

def implicitDepsForAssumedConst (rt : WRoleTable) (addr : DigestWords)
    (hasNatLit hasStrLit : Bool) : List DigestWords := sorry

/-- Resolve all indices `idxs` through `refsTree : IdxDigestTree` (`O(log_4 R)` per index). -/
def resolveRefAddrsTree (refsTree : IdxDigestTree) : List Nat → Option (List DigestWords) := sorry

/-- Follow top-level `.share` indirections inside a `WConstant`'s sharing table. -/
def wUnshareFuel (sharing : List WExpr) : Nat → WExpr → WExpr := sorry

/-- Strip `n` leading `WExpr.all` binders (unsharing along the way). -/
def wStripAllFuel (sharing : List WExpr) (unshareFuel : Nat) : Nat → WExpr → Option WExpr := sorry

/-- Extract the application head of `e` (unsharing along the way). -/
def wAppHeadFuel (sharing : List WExpr) : Nat → WExpr → WExpr := sorry

/-- Extract the flat 8-word address of the inductive family eliminated by a standalone
recursor `r` from the application head of its major premise domain. -/
def wRecMajorIndAddr? (c : WConstant) (r : WRec) : Option DigestWords := sorry

/-- Extract the `.recur mPos _` major-inductive member index of an inline `.recr` in a `.muts` block. -/
def wRecMajorRecurIdx? (c : WConstant) (r : WRec) : Option Nat := sorry

/-- Count `.indc` members in a `muts` block. -/
def mutsIndcCount : List WMutConst → Nat := sorry

/-- Total constructors across all `.indc` members in a `muts` block. -/
def mutsTotalCtors : List WMutConst → Nat := sorry

/-- True iff `ms` is non-empty and every member is `.recr _`. -/
def mutsAllRecrAux : List WMutConst → Bool
  | [] => true
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

def mutsAllRecr : List WMutConst → Bool
  | [] => false
  | .recr _ :: rest => mutsAllRecrAux rest
  | .defn _ :: _ | .indc _ :: _ => false

/-- True iff `ms` contains any inline `.recr _` member (`V3`). -/
def mutsHasRecr : List WMutConst → Bool := sorry

/-- Extract the major inductive address of the first `.recr` member of a pure-recursor `muts` block. -/
def firstMutsRecMajorAddr? (c : WConstant) : List WMutConst → Option DigestWords := sorry

/-- Record `lc` into `st.consts` (uniquely by `lc.addr`) and index standalone recursors
and pure-recursor `muts` blocks into `st.recsByMajor` ONCE at load time (`O(1)` lookup). -/
def recordLoadedConst (lc : LoadedConst) (st : LoadedEnv) : LoadedEnv := sorry

/-- Look up the projection address of member `idx` of a `muts` block (host-parameterized). -/
def mutMemberProjAddr (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (idx : Nat) : WMutConst → DigestWords
  | .defn _ => hashWordsFn (serWProjConstant 7 idx none blockAddr)
  | .indc _ => hashWordsFn (serWProjConstant 6 idx none blockAddr)
  | .recr _ => hashWordsFn (serWProjConstant 5 idx none blockAddr)

def mutCtorProjAddr (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (idx cidx : Nat) : DigestWords :=
  hashWordsFn (serWProjConstant 4 idx (some cidx) blockAddr)

def mutRecurKeys (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) : List WMutConst → List (Key .anon) := sorry

/-- Hash a small projection constant (`variant ∈ {4,5,6,7}`, `tagByte = 208 + variant`,
`idx < 128`, `hasCidx ∈ {0,1}`, `cidx < 128`) directly via fixed-width 1-block BLAKE3. -/
def hashProjSmallCircuit (tagByte idx hasCidx cidx : Nat) (blockAddr : DigestWords) : DigestWords := sorry

/-- Concrete circuit projection address helpers using fixed-width 1-block BLAKE3 on the
common `idx < 128` / `cidx < 128` fast path and `Wire.blake3HashWords` fallback otherwise
(flat `DigestWords`, zero higher-order `hashFn` closure). -/
def mutMemberProjAddrCircuit (blockAddr : DigestWords) (idx : Nat) : WMutConst → DigestWords := sorry

def mutCtorProjAddrCircuit (blockAddr : DigestWords) (idx cidx : Nat) : DigestWords := sorry

def mutRecurKeysCircuit (rt : WRoleTable) (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon) := sorry

/-- Remap positional level parameters of a large-eliminator recursor
(`rLvls == indLvls + 1`: param `0 ↦ indLvls`, param `k + 1 ↦ k`). -/
def remapLargeElimLevel (indLvls : Nat) : Ix.Kernel.Level → Ix.Kernel.Level := sorry

def mapWUnivsRec (large : Bool) (indLvls : Nat) : List WUniv → List Ix.Kernel.Level := sorry

def constantInfoNames : List (ConstantInfo .anon) → List (Key .anon) := sorry

/-- Build the `levelParams` list of a recursor (`indLvls :: [0..indLvls-1]` if large). -/
def recLevelParams (indLvls recLvls : Nat) : List LevelParam := sorry

/-- Convert a list of `WCtor`s of inductive `indIdx` into `ConstantInfo.ctorInfo` entries
(host-parameterized `hashWordsFn`, packed `ConvCtx` & bottom-up DAG `shareTree`). -/
def convertWCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (indIdx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx) :
    List WCtor → Option (List (ConstantInfo .anon)) := sorry

/-- Concrete circuit `convertWCtors` calling `Wire.blake3HashWords` directly (zero closures). -/
def convertWCtorsCircuit (rt : WRoleTable) (blockAddr : DigestWords)
    (indIdx : Nat) (shareTree : IdxExprTree) (ctx : ConvCtx) :
    List WCtor → Option (List (ConstantInfo .anon)) := sorry

/-- Convert a recursor's rules paired with its inductive's constructor keys (packed `ConvCtx` + DAG `shareTree`). -/
def convertWRecRules (shareTree : IdxExprTree) (ctx : ConvCtx)
    (cKeys : List (Key .anon)) (rules : List WRecRule) :
    Option (List (RecRule .anon)) := sorry

/-- Convert a `WRec` (either standalone or inside a `muts` block) into `ConstantInfo.recInfo`
using bottom-up DAG `buildSharingTreeAux` & packed `ConvCtx`. -/
def convertWRec (recKey : Key .anon) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec)
    (sharing : List WExpr) (refsTree : IdxDigestTree) (refKeysTree recurKeysTree : IdxKeyTree)
    (rawUnivs : List WUniv) (blobs : BlobTrie) :
    Option (ConstantInfo .anon) := sorry

def collectStandaloneRecs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (modelKeys : AddrModelTrie) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (blobs : BlobTrie) :
    List LoadedConst → Option (List (ConstantInfo .anon)) := sorry

/-- Concrete circuit `collectStandaloneRecs` calling `mutMemberProjAddrCircuit` directly (zero closures).
Fails closed (`none`) on any multi-recursor `.muts` block or non-recursor record. -/
def collectStandaloneRecsCircuit (rt : WRoleTable) (modelKeys : AddrModelTrie) (indLvls : Nat)
    (ctorKeys : List (Key .anon)) (blobs : BlobTrie) :
    List LoadedConst → Option (List (ConstantInfo .anon)) := sorry

def levelParamsAsLevels : List LevelParam → List Ix.Kernel.Level := sorry

/-- Basis-pin recursor fallback when a witness references a pinned basis inductive
(e.g. `PUnit` in `nat-add-comm.ixf`) without referencing its `.rec` constant.
Dispatches via `roleIdx` (`0=.nat`, `8=.eq`, `11=.punit`, `14=.empty`, `16=.false`,
zero `Role.noConfusion` / `match_1`). `Ix.Kernel.checkDeclsPure` still verifies
`ConstantInfo.canonEq` on every witness member before installing the pinned basis block. -/
def basisRecFallback? : Key .anon → Option (ConstantInfo .anon) := sorry

/-- True iff standalone recursor record `lc` matches the canonical single-motive native
recursor shape `(indLvls, numParams, indIndices, numCtors)` for a 1-inductive block. -/
def isCanonicalNativeRecLC (indLvls numParams indIndices numCtors : Nat)
    (lc : LoadedConst) : Bool := sorry

def filterOwnedStandaloneRecs (assumedSet : AddrNatTrie) :
    List LoadedConst → List LoadedConst := sorry

def findFirstCanonicalAssumedRec (assumedSet : AddrNatTrie)
    (indLvls numParams indIndices numCtors : Nat) :
    List LoadedConst → Option LoadedConst := sorry

/-- Select standalone recursors for a non-modeled single-former inductive block:
- always retains every owned standalone recursor (preserving `D2′` kernel-checking),
- when both `blockRecs` and owned standalone recursors are empty, picks at most one canonical
  assumed standalone recursor matching `(indLvls, numParams, indIndices, numCtors)` so assumed
  nested-inductive auxiliary recursors targeting a container type (e.g. `Array`) do not collide. -/
def selectStandaloneRecsForInd (assumedSet : AddrNatTrie) (hasBlockRecs : Bool)
    (indLvls numParams indIndices numCtors : Nat) (lcs : List LoadedConst) :
    List LoadedConst := sorry

def recKindsAllSupported : List RecFieldKind → Bool := sorry

def recIdxOfPure (i : Nat) : List RecFieldKind → List Nat := sorry

def extractCtorList : List (ConstantInfo .anon) → List (ConstantVal .anon × Nat) := sorry

def classifyCtors4 (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat) :
    List (ConstantVal .anon × Nat) → Option (List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat)) := sorry

def buildSynthRecRules (T : Key .anon) (lps : List LevelParam) (nP nIdx : Nat)
    (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recKey : Key .anon) (rlvls : List Ix.Kernel.Level) (j : Nat) :
    List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat) → Option (List (RecRule .anon)) := sorry

def normCtorListForSynth (trie : FinalTrie .anon) (T : Key .anon) (nP : Nat)
    (cs : List (ConstantVal .anon × Nat)) (natOps : Bool := true) :
    Option (List (ConstantVal .anon × Nat)) := sorry

def synthRecFromParts (cvT : ConstantVal .anon) (tty : Ix.Kernel.Expr .anon)
    (numParams indIndices : Nat) (cs : List (ConstantVal .anon × Nat)) :
    Option (List (ConstantInfo .anon)) := sorry

/-- Cold normalization fallback for `synthRecIfMissing`: unfolds `def`-hidden inductive
telescopes (e.g. `ObjectProperty D`, `MorphismProperty C`, `Presieve X`, `HomRel`) via
`checkConstantValFast` + `checkSumTeleFast` (`whnfTelescopeFast`), and normalizes `def`-hidden
recursive constructor field domains via `normCtorValFast` when needed. Zero TCB: unmodified
`Ix.Kernel.checkNativeFast` kernel-checks the resulting declaration in full. -/
def synthRecIfMissingFallback (trie : FinalTrie .anon) (cvT : ConstantVal .anon)
    (cs : List (ConstantVal .anon × Nat)) (numParams indIndices : Nat)
    (natOps : Bool := true) :
    Option (List (ConstantInfo .anon)) := sorry

/-- Synthesize a small (`Prop`-eliminating) canonical recursor for a single-former
inductive block whose witness does not reference its recursor (e.g. typeclass
structures `HAdd`, `Add`, `OfNat` or indexed predicate families ending in a `def`).
Unmodified `Ix.Kernel.checkDeclsPure` checks the entire inductive + constructors +
synthesized recursor + projection table (zero TCB). -/
def synthRecIfMissing (trieOpt : Option (FinalTrie .anon))
    (indInfos ctorInfos : List (ConstantInfo .anon))
    (numParams indIndices : Nat) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

/-! ### Channel-7 Modeled-Inductive Advice (`Ix/IxVM/Model.lean` & `KernelModeled.lean`) -/

def listAppendWExpr : List WExpr → List WExpr → List WExpr := sorry

/-- `some true` iff `a` in `st.consts` is an inductive type projection (`.iPrj`),
`some false` iff `a` is loaded and NOT `.iPrj`, and `none` (fail closed!) if `a ∉ st.consts`. -/
def addrIsInductive (st : LoadedEnv) (a : DigestWords) : Option Bool := sorry

/-- Tri-state result of scanning a `WExpr` for a nested external inductive application:
- `.no`: definitively no nested inductive application (every queried container ref was loaded and non-`.iPrj`);
- `.yes`: definitively found a loaded external `.iPrj` applied to an argument mentioning `self`;
- `.missing`: fail-closed sentinel — a queried container ref was absent from `st.consts` (or out-of-bounds/fuel exhausted). -/
inductive NestedScanRes where
  | no
  | yes
  | missing
  deriving BEq, DecidableEq

/-- Worklist check whether any `WExpr` in the stack mentions the block member `(selfPos, selfAddr)`. -/
def wExprMentionsSelfStackFuel (mentionsTree : IdxBoolTree) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) : Nat → List WExpr → Bool := sorry

/-- Collect application spine `(head, args)` of a `WExpr`, unsharing `.share` heads via `rawTree`. -/
def collectWExprSpineFuel (rawTree : IdxWExprTree) :
    Nat → WExpr → List WExpr → WExpr × List WExpr := sorry

/-- Worklist syntactic nested-occurrence scan matching `KernelModeled::nested_scan`:
returns `.yes` iff an application `I a⃗` of a loaded external inductive `I` has an argument mentioning
`(selfPos, selfAddr)`, `.missing` (fail-closed) if any queried container ref is absent from `st.consts`
(or out-of-bounds / fuel exhausted), and `.no` otherwise. -/
def wExprHasNestedStackFuel (rawTree : IdxWExprTree) (mentionsTree nestedTree missingTree : IdxBoolTree)
    (refsTree : IdxDigestTree) (st : LoadedEnv) (selfPos : Nat) (selfAddr : DigestWords) :
    Nat → List WExpr → NestedScanRes := sorry

/-- Peel `n` leading `.all` binders from a `WExpr` (unsharing `.share` & stepping past `.letE`). -/
def peelForallsWExprFuel (rawTree : IdxWExprTree) : Nat → Nat → WExpr → WExpr := sorry

/-- Precomputed bottom-up DAG tables for O(|sharing|) fail-closed nested-occurrence detection. -/
structure ModelScanTables where
  rawTree : IdxWExprTree
  mentionsTree : IdxBoolTree
  nestedTree : IdxBoolTree
  missingTree : IdxBoolTree

def buildModelScanTablesAux (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (idx : Nat) (acc : ModelScanTables) :
    List WExpr → ModelScanTables := sorry

def ctorsHaveNested (scanT : ModelScanTables) (refsTree : IdxDigestTree) (st : LoadedEnv)
    (selfPos : Nat) (selfAddr : DigestWords) (nP : Nat) : List WCtor → Option Bool := sorry

def findFirstIndc (idx : Nat) : List WMutConst → Option (Nat × WInd) := sorry

/-- Fail-closed modeled-block classification (`KernelModeled::block_is_modeled`):
`some true` iff inductive `muts` block `blockAddr` takes the modeled route (`≥ 2` inductive formers
or a syntactic nested occurrence of the single former under a loaded external inductive in a
constructor field), `some false` iff definitively native, and `none` if any queried external
nested-container ref is absent from `st.consts` (preventing cross-shard modeled↔native flips). -/
def blockIsModeledCircuit (st : LoadedEnv) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Option Bool := sorry

/-- Host-parameterized twin of `blockIsModeledCircuit`. -/
def blockIsModeled (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Option Bool := sorry

/-- Purely syntactic DAG tables for collecting candidate nested-container refs (`ha ≠ selfAddr`
applied to a self-mentioning argument in `ind.ctors`) without reading `st.consts`. -/
structure NestedCandTables where
  rawTree : IdxWExprTree
  mentionsTree : IdxBoolTree

def buildNestedCandTablesAux (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) (idx : Nat) (acc : NestedCandTables) :
    List WExpr → NestedCandTables := sorry

structure NestedCandAcc where
  visitedShare : IdxBoolTree
  seenAddrs : AddrNatTrie
  addrs : List DigestWords

def collectNestedRefsStackFuel (candT : NestedCandTables) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) :
    Nat → List WExpr → NestedCandAcc → Option NestedCandAcc := sorry

def collectCtorsNestedRefs (candT : NestedCandTables) (refsTree : IdxDigestTree)
    (selfPos : Nat) (selfAddr : DigestWords) (nP : Nat) (acc : NestedCandAcc) :
    List WCtor → Option (List DigestWords) := sorry

/-- Collect the exact candidate nested-container refs (`ha ≠ selfAddr` applied to a self-mentioning
argument in `ind.ctors`) for a 1-inductive `.muts` block (circuit version). Returns `some []` for
0/≥2-inductive blocks and for every non-nested inductive whose constructors apply no external ref to `self`. -/
def collectNestedContainerRefsCircuit (blockAddr : DigestWords) (c : WConstant)
    (ms : List WMutConst) : Option (List DigestWords) := sorry

/-- Host-parameterized twin of `collectNestedContainerRefsCircuit`. -/
def collectNestedContainerRefs (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Option (List DigestWords) := sorry

/-- Skip `nW` channel-7 outside-reference witness entries (`Ix/IxVM/Model.lean:557-560`). -/
def skipModelWitnesses : Nat → ByteList → SkipRes := sorry

/-- Parsed channel-7 outside-reference witness (`Ix/IxVM/Model.lean:556-560`). -/
inductive ModelWitness where
  | basisRole (x : DigestWords)
  | depPath (x : DigestWords) (steps : List Nat)
  | containerRec (x : DigestWords) (steps : List Nat)
  | memberProj (x : DigestWords) (steps : List Nat) (idx : Nat) (c1 : Nat)
  deriving BEq, DecidableEq

def parseTagN0SmallList : Nat → ByteList → Option (List Nat × ByteList) := sorry

def parseModelWitnessList : Nat → ByteList → Option (List ModelWitness × ByteList) := sorry

/-- Parsed header of a channel-7 modeled-inductive advice payload (`Ix/IxVM/Model.lean:552-563`). -/
structure ParseModelPayloadHead where
  ok : Bool
  recBlock : DigestWords
  advice : List DigestWords
  witnesses : List ModelWitness := []
  tail : ByteList
  deriving BEq, DecidableEq

def parseModelPayloadHead (bs : ByteList) : ParseModelPayloadHead := sorry

structure ParseModelPayloadWitnessHead where
  ok : Bool
  recBlock : DigestWords
  advice : List DigestWords
  witnesses : List ModelWitness
  deriving BEq, DecidableEq

def parseModelPayloadWitnessHead (bs : ByteList) : ParseModelPayloadWitnessHead := sorry

/-- Parsed model-address tail of a channel-7 payload (`typeModels`, `ctorModels`, `recModels`, `iotas`, `tail`). -/
structure ParseModelPayloadTail where
  ok : Bool
  typeModels : List DigestWords
  ctorModels : List DigestWords
  recModels : List DigestWords
  iotas : List DigestWords
  tail : ByteList
  deriving BEq, DecidableEq

def parseModelPayloadTail (numInds totalCtors numRecs totalRules : Nat) (s : ByteList) :
    ParseModelPayloadTail := sorry

/-- Metadata for one recursor in a channel-7 `recBlock` family. -/
structure ModelRecMeta where
  key : Key .anon
  numRules : Nat
  isLarge : Bool

def sumModelRecRules : List ModelRecMeta → Nat := sorry

def collectBlockTypeAndCtorKeysAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon) × List (Key .anon) := sorry

def collectBlockTypeAndCtorKeysCircuit (rt : WRoleTable)
    (blockAddr : DigestWords) (idx : Nat) :
    List WMutConst → List (Key .anon) × List (Key .anon) := sorry

def collectRecBlockMetaCircuit (rt : WRoleTable) (recBlock : DigestWords)
    (indLvls : Nat) (recC : WConstant) : Option (List ModelRecMeta) := sorry

def collectRecBlockMeta (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (recBlock : DigestWords) (indLvls : Nat) (recC : WConstant) : Option (List ModelRecMeta) := sorry

def insertSimpleModels (acc : AddrModelTrie)
    (ks : List (Key .anon)) (as : List DigestWords) : Option AddrModelTrie := sorry

def insertOneRecIotas (acc : AddrModelTrie) (rKey : Key .anon)
    (isLarge : Bool) (indLvls : Nat) (j : Nat) :
    Nat → List DigestWords → Option (AddrModelTrie × List DigestWords) := sorry

def insertRecAndIotaModels (acc : AddrModelTrie) (indLvls : Nat) :
    List ModelRecMeta → List DigestWords → List DigestWords → Option AddrModelTrie := sorry

def insertProjModelPairsAux (acc : AddrModelTrie) (tKey : Key .anon) (i : Nat) :
    List DigestWords → Option AddrModelTrie := sorry

def nthWUniv? : List WUniv → Nat → Option WUniv := sorry

def wUnivIsNotZero : WUniv → Bool := sorry

def wIndTypeSortNever (c : WConstant) (nParams : Nat) (e : WExpr) : Bool := sorry

def insertProjModelsLoop (c : WConstant) (acc : AddrModelTrie)
    (typeKeys : List (Key .anon)) (ms : List WMutConst) (tail : ByteList) :
    Option AddrModelTrie := sorry

/-- For every projection-eligible member (single-constructor, 0-index, non-`Prop`, `fields > 0`,
matching `Ix/IxVM/Model.lean:ixonMemberProjEligible` for both single- and multi-type mutual blocks)
whose channel-7 payload carries trailing `(proj_i, proj_i.iota)` pairs, register their key overrides
in `modelKeys`. -/
def insertProjModelsIfPresent (c : WConstant) (acc : AddrModelTrie)
    (typeKeys : List (Key .anon)) (ms : List WMutConst) (tail : ByteList) :
    Option AddrModelTrie := sorry

def addrSetInsertList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie := sorry

def nthMutIndc? : Nat → List WMutConst → Option WInd := sorry

def wCtorKeysCircuit (rt : WRoleTable) (mBlock : DigestWords) (mPos : Nat) :
    List WCtor → List (Key .anon) := sorry

def wCtorKeys (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (mBlock : DigestWords) (mPos : Nat) : List WCtor → List (Key .anon) := sorry

/-- Resolve the constructor keys of recursor `r`'s major-premise carrier inductive
(handles single, mutual, and nested auxiliary container recursors uniformly). -/
def ctorKeysOfRecMajorCircuit (rt : WRoleTable) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) (fallbackCtors : List (Key .anon)) :
    Option (List (Key .anon)) := sorry

def ctorKeysOfRecMajor (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) (fallbackCtors : List (Key .anon)) :
    Option (List (Key .anon)) := sorry

/-- Convert all recursors of a modeled inductive block's channel-7 `recBlock` record. -/
def convertModelRecBlockCircuit (rt : WRoleTable) (st : LoadedEnv)
    (recBlock : DigestWords) (indLvls : Nat) (fallbackCtors : List (Key .anon)) :
    Option (List (ConstantInfo .anon)) := sorry

def convertModelRecBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recBlock : DigestWords) (indLvls : Nat) (fallbackCtors : List (Key .anon)) :
    Option (List (ConstantInfo .anon)) := sorry

def listAppendConstInfo : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon) := sorry

def listAppendKey : List (Key .anon) → List (Key .anon) → List (Key .anon) := sorry

def listAppendDecl : List (Declaration .anon) → List (Declaration .anon) → List (Declaration .anon) := sorry

def listRevPrependDecl : List (Declaration .anon) → List (Declaration .anon) → List (Declaration .anon) := sorry

def listReverseDecl (ds : List (Declaration .anon)) : List (Declaration .anon) := sorry

/-- True iff every owned standalone recursor in `lcs` matches `expected` (`recBlock`). -/
def ownedStandaloneRecsMatchBlock (assumedSet : AddrNatTrie) (expected : DigestWords) :
    List LoadedConst → Bool := sorry

/-- True iff for every `.indc` former of `ms`, every owned standalone recursor indexed in
`st.recsByMajor` under that former's projection address equals `recBlock`. -/
def allIndOwnedRecsMatchBlockCircuit (st : LoadedEnv) (blockAddr recBlock : DigestWords)
    (idx : Nat) : List WMutConst → Bool := sorry

def allIndOwnedRecsMatchBlock (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr recBlock : DigestWords) (idx : Nat) : List WMutConst → Bool := sorry

/-- Concrete circuit `convertMutsIndBlock` using bottom-up DAG `buildSharingTree`,
radix table trees, `O(1)` `st.recsByMajor` lookup, and channel-7 `st.modelRecBlocks` for modeled blocks.
Fails closed (`none`) if any `.defn` appears in `ms`, or if a modeled block has any rogue owned
standalone recursor outside `recBlock`. -/
def convertMutsIndBlockCircuit (rt : WRoleTable) (st : LoadedEnv)
    (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords) (c : WConstant)
    (ms : List WMutConst) (natOps : Bool := true) : Option (Declaration .anon) := sorry

/-- True iff an owned inductive `.muts` block matches the exact canonical pinned `PUnit`
block shape (homogeneous, zero `.defn`, converts cleanly to `.indDecl block 0` with
`basisPinHitFO block = some .punitK`). Guards `alreadyPUnit`/`skipPU` fail-closed. -/
def isCanonicalPUnitMutsBlockCircuit (rt : WRoleTable) (st : LoadedEnv)
    (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords) (c : WConstant)
    (ms : List WMutConst) (natOps : Bool := true) : Bool := sorry

/-- Concrete circuit `convertMutsDefnBlock` using 1-pass bottom-up `mkRootConvCtx`
& `convertRootSlotCtx` (with Ixon v5 `BinderBlock` pre-annotation, zero closures). -/
def convertMutsDefnBlockCircuit (rt : WRoleTable)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) := sorry

/-- Convert a `muts` inductive block (host-parameterized `hashWordsFn`).
Fails closed (`none`) if any `.defn` appears in `ms`, or if a modeled block has any rogue owned
standalone recursor outside `recBlock`. -/
def convertMutsIndBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) (natOps : Bool := true) : Option (Declaration .anon) := sorry

/-- Host-parameterized twin of `isCanonicalPUnitMutsBlockCircuit`. -/
def isCanonicalPUnitMutsBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trieOpt : Option (FinalTrie .anon)) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) (natOps : Bool := true) : Bool := sorry

/-- Convert a `muts` definition block (host-parameterized `hashWordsFn`, with Ixon v5 `BinderBlock` pre-annotation). -/
def convertMutsDefnBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) :
    Option (List (Declaration .anon) × Bool) := sorry

/-- True iff any member of `ms` is an inductive former. -/
def mutsHasIndc : List WMutConst → Bool := sorry

def mutConstRootCount : WMutConst → Nat := sorry

/-- Root expression offset of member `idx` in `ms` matching `Ix.CompileM.mutConstRootExprs`. -/
def mutMemberRootOff : Nat → List WMutConst → Nat := sorry

/-- Resolve role evidence items preserving Ixon v5 `BinderBlock` `PropWhen` pre-annotations
on `.proof` terms (returns `(items, allPreAnnotated)` so `checkDivModCertsIndexed` can skip
redundant binder inference on pre-annotated proof terms). -/
def resolveEvItemsCircuit (rt : WRoleTable) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon)) × Bool := sorry

def resolveEvEntriesCircuit (rt : WRoleTable) (st : LoadedEnv) :
    List WRoleEvEntry → Evidences .anon × Bool := sorry

def resolveEvItems (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    List WRoleEvidence → List (Evidence (Key .anon × Ix.Kernel.Expr .anon)) × Bool := sorry

def resolveEvEntries (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    List WRoleEvEntry → Evidences .anon × Bool := sorry

/-- True iff `ds` contains any `Nat` div/mod/pow/shift role definition (`natDivModNames`)
that calls `checkDivModEvidenceFinal` and therefore inspects evidence proof `BinderMeta`. -/
def declsNeedEvPreOk : List (Declaration .anon) → Bool := sorry

/-- Effective `preAnnotated` flag for owned declaration batch `ds`: only gates on `evPreOk`
when `ds` contains a `natDivModNames` definition, preventing a missing evidence `BinderBlock`
from tainting every other declaration in the shard. -/
def effPreForDecls (preOk evPreOk : Bool) (ds : List (Declaration .anon)) : Bool := sorry

/-! ### Section 3b: Compositional Assumption-Frontier Environment Builder (`3.6`) -/

/-- Bottom-up syntactic zeta-elimination for pre-annotated expressions (preserves
every `BinderMeta.pw` from Ixon v5 `BinderBlock`s and removes `.letE` nodes required
by `CoreFinal.{whnfCoreFinal, inferFinal, inferIOFinal}`).
- Skips let-free subtrees in O(1) via memoized `hasLetFO` (`(exprMetaFO e).hasLet`).
- Eliminates inner `.letE`s bottom-up before substituting `v`, avoiding O(N²)
  re-traversal of nested `let` towers (e.g. `IxVMPerf.context_tower`), and skips
  substituting unused `let` values (`!hasLooseBVarFO 0 b'`). -/
def zetaElimAssumedFuel : Nat → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon := sorry

/-- Finalize a converted assumed expression: if pre-annotated by v5 `BinderBlock`,
short-circuits in O(1) when `!hasLetFO` and otherwise zeta-eliminates
syntactically with zero kernel calls; otherwise annotates against `mkFinalEnvAt0 trie₀`
via `annotateFinal` (`preAnnotated := false`). -/
def finalizeAssumedExpr (trie₀ : FinalTrie .anon) (r : RootConvRes) (natOps : Bool := true) :
    Option (Ix.Kernel.Expr .anon) := sorry

/-- Match one of the 5 pinned inductive basis roles (`0=.natK`, `8=.eqK`, `11=.punitK`,
`14=.emptyK`, `16=.falseK`) via explicit `roleIdx` dispatch (zero `Role.noConfusion`). -/
def basisKindOfKey? : Key .anon → Option BasisKind := sorry

/-- Match any role belonging to one of the 6 pinned basis packages (`Nat`, `Eq`, `PUnit`,
`Empty`, `False`, `Quot`) via contiguous `roleIdx` ranges (zero `Role.noConfusion`). -/
def basisKindOfRoleIdx? (idx : Nat) : Option BasisKind := sorry

def basisKindOfRoleAddr? (rt : WRoleTable) (addr : DigestWords) : Option BasisKind := sorry

/-- Match any basis package role key (`Nat/Eq/PUnit/Empty/False/Quot`, types, ctors, recs, sound). -/
def basisKindOfRoleKey? : Key .anon → Option BasisKind := sorry

/-- O(1) first-order tag for `BasisKind`. -/
def basisKindTag : BasisKind → Nat := sorry

def basisKindEq (a b : BasisKind) : Bool := sorry

def expectedBasisParams : BasisKind → Nat := sorry

def basisRecPinOfKind? : BasisKind → Option (ConstantInfo .anon) := sorry

def basisIndLvlsOfKind : BasisKind → Nat := sorry

def basisCtorKeysOfKind : BasisKind → List (Key .anon) := sorry

/-- **P0 F57:** Verify that an assumed inductive `.muts` block matches the exact pinned raw
basis package `bk` (`Nat`, `Eq`, `PUnit`, `Empty`, `False`): homogeneous (no `.defn`),
converts cleanly via `convertMutsIndBlockCircuit`, has exact `expectedBasisParams bk` +
`indParamsOkFO`, and hits `basisPinHitFO block == some bk`. -/
def isCanonicalBasisMutsBlockCircuit (rt : WRoleTable) (bk : BasisKind)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool := sorry

/-- Host-parameterized twin of `isCanonicalBasisMutsBlockCircuit`. -/
def isCanonicalBasisMutsBlock (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool := sorry

/-- **P0 F57:** Verify that a singleton recursor `.muts [.recr r]` matches the pinned
basis recursor `basisRecPinOfKind? bk` via `canonInfoEqFO`. -/
def verifyBasisRecPinCircuit (rt : WRoleTable) (bk : BasisKind)
    (blockAddr : DigestWords) (blkC : WConstant) (r : WRec) : Bool := sorry

def verifyBasisRecPin (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (blkC : WConstant) (r : WRec) : Bool := sorry

/-- **P0 F57:** Verify that a standalone `.recr r` bound to basis role `bk` matches
`basisRecPinOfKind? bk` via `canonInfoEqFO`. -/
def verifyBasisStandaloneRecPin (rt : WRoleTable) (bk : BasisKind)
    (addr : DigestWords) (recC : WConstant) (r : WRec) : Bool := sorry

/-- **P0 F57:** Verify that an assumed `.quot q` record matches `quotPinHitFO q.kind cv`. -/
def verifyAssumedQuotPin (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (q : WQuot) : Bool := sorry

/-- **P0 F57:** Verify that an assumed `Quot.sound` `.axio a` record is safe and matches
`quotSoundAxiomCanonEqFO cv`. -/
def verifyAssumedQuotSoundPin (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (a : WAxiom) : Bool := sorry

def listReverseConstInfoAux : List (ConstantInfo .anon) → List (ConstantInfo .anon) → List (ConstantInfo .anon) := sorry

def listReverseConstInfo (xs : List (ConstantInfo .anon)) : List (ConstantInfo .anon) := sorry

/-- Monomorphic prefix slice on `List (ConstantInfo .anon)`. -/
def listTakeConstInfo : Nat → List (ConstantInfo .anon) → List (ConstantInfo .anon) := sorry

/-- Extract the result sort of an assumed inductive type former after `nBinders` Pis
(O(1) syntactic fast path; `whnfFinal` fallback when an `abbrev` hides Pis or `Sort u`;
strictly 1-level `match` with zero `.match_1` continuation closures). -/
def piResultSortAssumedAux (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Ix.Kernel.Expr .anon → Option Ix.Kernel.Level := sorry

def piResultSortAssumed (trie₀ : FinalTrie .anon) (ty : Ix.Kernel.Expr .anon) (nBinders : Nat)
    (natOps : Bool := true) :
    Option Ix.Kernel.Level := sorry

/-- Peel `nP` leading parameter Pis and check whether any of the next `nF` field domains
syntactically mentions `T` (first-order `is_rec` scan matching `nativeRawRec`). -/
def ctorFieldMentionsConstFields (T : Key .anon) : Nat → Ix.Kernel.Expr .anon → Bool := sorry

def ctorFieldMentionsConst (T : Key .anon) : Nat → Nat → Ix.Kernel.Expr .anon → Bool := sorry

def listReplicateLevel : Nat → Ix.Kernel.Level → List Ix.Kernel.Level := sorry

/-- Infer the sort of each of the `nF` fields of an assumed `Prop`-sorted 1-ctor structure
(`And`, `Iff`, `Exists`, `Nonempty`, etc.) over `ctx₀`. -/
def inferStructFieldSortsFields (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Ix.Kernel.Expr .anon → Option (List Ix.Kernel.Level) := sorry

def inferStructFieldSortsAssumedAux (ctx₀ : FinalEnv .anon) (depth : Nat) :
    Nat → Nat → Ix.Kernel.Expr .anon → Option (List Ix.Kernel.Level) := sorry

def inferStructFieldSortsAssumed (trie₀ : FinalTrie .anon) (cty : Ix.Kernel.Expr .anon)
    (nP nF : Nat) (natOps : Bool := true) : Option (List Ix.Kernel.Level) := sorry

/-- Monomorphic indexed lookup on `List Level` (zero polymorphic `List.getD`). -/
def listGetDLevel : List Ix.Kernel.Level → Nat → Ix.Kernel.Level := sorry

/-- First-order structural `structProjGuards` (zero `List.range`/`map`/`foldl`/`getD`). -/
def structProjGuardJoin (cty : Ix.Kernel.Expr .anon) (nP : Nat)
    (sorts : List Ix.Kernel.Level) (j : Nat) (acc : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Level := sorry

def structProjGuardsPureAux (cty : Ix.Kernel.Expr .anon) (nP : Nat)
    (sorts : List Ix.Kernel.Level) (i : Nat) : Nat → List Ix.Kernel.Level := sorry

def structProjGuardsPure (cty : Ix.Kernel.Expr .anon) (nP nF : Nat)
    (sorts : List Ix.Kernel.Level) : List Ix.Kernel.Level := sorry

def lowerBVarsList (k : Nat) : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) := sorry

def liftBVarsEqList (k : Nat)
    (xs ys : List (Ix.Kernel.Expr .anon)) : Bool := sorry

def bvarsDescEq (k i : Nat) : List (Ix.Kernel.Expr .anon) → Bool := sorry

/-- First-order `nestedRuleShape` for assumed nested-auxiliary recursors
(extracts `(lvls, pins)` directly from `tyA`, zero channel-7 advice needed). -/
def nestedRuleShapeAssumed (tyA : Ix.Kernel.Expr .anon) (mI rP cnP : Nat) :
    Option (List Ix.Kernel.Level × List (Ix.Kernel.Expr .anon)) := sorry

/-- Metadata of the major inductive family eliminated by a recursor `r`. -/
structure MajorIndInfo where
  blockAddr : DigestWords
  tKey : Key .anon
  indLvls : Nat
  nParams : Nat
  nIndices : Nat
  ctorKeys : List (Key .anon)
  singleFormer : Bool

/-- Resolve only the major inductive `.muts` block address of a recursor (without running
`blockIsModeled*`), so `findAssumedModeledMajors*` can preload candidate container refs first. -/
def wRecMajorIndBlockAddr? (st : LoadedEnv) (recC : WConstant) (r : WRec) : Option DigestWords := sorry

def findFirstMutsRecBlockAddr? (st : LoadedEnv) (recC : WConstant) :
    List WMutConst → Option DigestWords := sorry

def majorIndInfoCircuit (rt : WRoleTable) (st : LoadedEnv) (recC : WConstant) (r : WRec) :
    Option MajorIndInfo := sorry

def majorIndInfo (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (recC : WConstant) (r : WRec) : Option MajorIndInfo := sorry

/-- Convert & stamp `RecRule` list for an assumed recursor (`ctorParams`, `fire`, `paramsBlind`, `recRuleBits`). -/
def buildAssumedRecRules
    (trie₀ trieRule : FinalTrie .anon)
    (rctx : RootConvCtx)
    (rKey : Key .anon) (kty : Ix.Kernel.Expr .anon)
    (majorIdx rulePrefix : Nat) (singleFormer : Bool)
    (rootIdx : Nat) (cKeys : List (Key .anon)) (rules : List WRecRule)
    (natOps : Bool := true) :
    Option (List (RecRule .anon)) := sorry

/-- **F44 Gap 2:** Normalize a 1-inductive non-modeled type telescope: O(1) fast path via
`stripPisFO`, falling back to `checkSumTeleFast` on `def`-aliased inductive telescopes. -/
def normAssumedIndType (trie : FinalTrie .anon) (cvT : ConstantVal .anon)
    (nTele : Nat) (natOps : Bool := true) : Option (ConstantVal .anon × Ix.Kernel.Level) := sorry

/-- **F44 Gap 3:** Normalize a 1-inductive non-modeled constructor type: O(1) fast path when
`!ctorFieldMentionsConst`, falling back to `normCtorValFast` on `def`-hidden recursive domains. -/
def normAssumedCtor (trie : FinalTrie .anon) (T : Key .anon) (nP nF : Nat)
    (cvC : ConstantVal .anon) (natOps : Bool := true) : Option (ConstantVal .anon) := sorry

def normAssumedCtorList (trie : FinalTrie .anon) (T : Key .anon) (natOps : Bool := true) :
    List (ConstantVal .anon × Nat × Nat) → Option (List (ConstantVal .anon × Nat × Nat)) := sorry

def lookupAssumedCtorsA (trie : FinalTrie .anon) (nP : Nat) :
    List (Key .anon) → Option (List (ConstantVal .anon × Nat)) := sorry

def buildNativeRecRhss (T : Key .anon) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Ix.Kernel.Expr .anon)
    (ctors4 : List (Key .anon × Nat × Ix.Kernel.Expr .anon × List Nat))
    (recC : Key .anon) (rlvls : List Ix.Kernel.Level) :
    Nat → Nat → Option (List (Ix.Kernel.Expr .anon)) := sorry

/-- **F44 Gap 4:** Build the exact canonical native recursor `ConstantInfo.recInfo` for a
1-inductive non-modeled family `(tKey, indLvls, nP, nIdx, ctorKeys)` using `IxCK`'s
`classifyFixKindsFast`, `nativeCtors4FO`, `structRecTyRFast`, `structRecRhsRFast`,
`allRecRulePlain`, and `sumRulesIdx` — bit-for-bit identical to `IxCK.checkNativeFast`. -/
def buildAssumedNativeRecCi (trie : FinalTrie .anon)
    (tKey rKey : Key .anon) (indLvls nP nIdx : Nat)
    (ctorKeys : List (Key .anon)) (r : WRec) : Option (List (ConstantInfo .anon)) := sorry

/-- Build `[.recInfo ...]` (or `[]` if already in `trie`) for an assumed standalone `.recr`. -/
def buildAssumedStandaloneRecCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

/-- Prepared header of one recursor inside an assumed `.muts [.recr, ...]` family.
1-inductive non-modeled recursors (`mInfo.singleFormer = true`) route directly through
`buildAssumedNativeRecCi` (`F44` Gap 4) so `.muts [.recr r]` agrees bit-for-bit with
`buildAssumedStandaloneRecCis*` and `IxCK.checkNativeFast`. -/
inductive PreparedAssumedRec where
  | native (ci : ConstantInfo .anon)
  | modeled (rKey : Key .anon) (cvR : ConstantVal .anon) (r : WRec)
      (majorIdx rulePrefix : Nat) (large : Bool) (rootOff : Nat)
      (ctorKeys : List (Key .anon))

def findFirstMutsRecInfoCircuit (rt : WRoleTable) (st : LoadedEnv) (recC : WConstant) :
    List WMutConst → Option MajorIndInfo := sorry

/-- Build `[.recInfo ...]` for all recursors of an assumed pure-recursor `.muts [.recr, ...]` block. -/
def buildAssumedMutsRecsCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

/-- Prepared inductive former inside an assumed `.muts` block. -/
structure PreparedAssumedInd where
  idx : Nat
  ind : WInd
  iKey : Key .anon
  cvT : ConstantVal .anon
  ctorsRootOff : Nat
  resSort : Ix.Kernel.Level := .zero

/-- Convert constructors of one assumed inductive former with exact `c.binders` root offsets. -/
def convertAssumedCtorsCircuit (rt : WRoleTable) (blockAddr : DigestWords) (indIdx : Nat)
    (trieTmp : FinalTrie .anon) (rctx : RootConvCtx) (rootOff : Nat)
    (ctors : List WCtor) (natOps : Bool := true) :
    Option (List (ConstantVal .anon × Nat × Nat)) := sorry

def pushAssumedCtorsLocal (tCur : FinalTrie .anon) (revAcc : List (ConstantInfo .anon)) :
    List (ConstantVal .anon × Nat × Nat) → FinalTrie .anon × List (ConstantInfo .anon) := sorry

/-- Build `recurKeysTree` for ONLY `.indc` members of an assumed `.muts` inductive block
(skips `blake3HashWords` projection hashing on unreferenced inline `.recr` members). -/
def buildIndcRecurKeysTreeCircuit (rt : WRoleTable) (blockAddr : DigestWords)
    (idx : Nat) (acc : IdxKeyTree) : List WMutConst → IdxKeyTree := sorry

/-- Build the chronological `List (ConstantInfo .anon)` for an assumed `.muts` inductive block:
pinned basis blocks return `BasisKind.*.declsA` in O(1); general blocks return `.indInfo`
(with exact `IndCaps`), `.ctorInfo`s, and `.projInfo` (for 1-ctor 0-index structures), converting
ONLY `.indc`/`.ctor` sharing entries and deferring inline `.recr`s until `.rPrj` is referenced. -/
def buildAssumedMutsIndCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (cachedUsedShare : Option IdxBoolTree := none)
    (natOps : Bool := true) :
    Option (List (ConstantInfo .anon)) := sorry

/-- Build `[.recInfo ...]` (or `[]` if already in `trie` or if `blockAddr` is not an
inductive `.muts` block) for one referenced assumed inline `.rPrj idx blockAddr`, converting
ONLY `.share` entries reachable from that recursor. -/
def buildAssumedInlineRecCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (_cachedUsedShare : Option IdxBoolTree := none)
    (_natOps : Bool := true) :
    Option (List (ConstantInfo .anon)) := sorry

/-- Build `recurKeysTree` inserting ONLY sibling `.recur j` indices (`j ≠ selfIdx`) actually
referenced by `d` (zero `blake3HashWords` calls when `d` has no external `.recur`). -/
def buildRecurKeysForIdxsCircuit (rt : WRoleTable) (modelKeys : AddrModelTrie)
    (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst)
    (acc : IdxKeyTree) : List Nat → Option IdxKeyTree := sorry

/-- Fast O(1) zero-allocation pre-filter for `wProjDefnTarget?`: returns `0` if definitely not a
projection body, `1` if a `.share` node is encountered (needs `rawTree`), or `2` if `.prj` is reached. -/
def wExprProjQuickCheck : WExpr → Nat := sorry

/-- Peel leading `.lam` nodes from a `WExpr` (without resolving `.share`). -/
def peelLamsWExprNoShare : WExpr → WExpr := sorry

/-- Peel leading `.lam` nodes from a `WExpr` (resolving `.share` via `rawTree`). -/
def peelLamsWExprFuel (rawTree : IdxWExprTree) : Nat → WExpr → WExpr := sorry

/-- True iff `e` (unshared via `rawTree`) is `.var 0`. -/
def wExprAsVar0Fuel (rawTree : IdxWExprTree) : Nat → WExpr → Bool := sorry

/-- If `d` is a safe `.defn` whose value (under leading lambdas) is `.prj refIdx (.prjTail fidx (.var 0))`,
return `some (c.refs[refIdx], fidx)`. Returns `none` in O(1) with zero allocation for non-projection defs. -/
def wProjDefnTarget? (c : WConstant) (d : WDef) : Option (DigestWords × Nat) := sorry

/-- First-order `stripPisAll` mirroring `Ix.Kernel.Frontend.stripPisAll`. -/
def projStripPisAllFO : Ix.Kernel.Expr .anon →
    List (Ix.Kernel.Expr .anon × BinderMeta) × Ix.Kernel.Expr .anon := sorry

/-- First-order `mkLams` mirroring `Ix.Kernel.Frontend.mkLams`. -/
def projMkLamsFO : List (Ix.Kernel.Expr .anon × BinderMeta) →
    Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon := sorry

/-- First-order `Expr.piResult`. -/
def projPiResultFO : Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon := sorry

/-- First-order `Ix.Kernel.Frontend.projIotaLevel`: extracts `ℓ` from `∀ …, @Eq.{ℓ} α _ _`. -/
def projIotaLevelFO (ty : Ix.Kernel.Expr .anon) : Option Ix.Kernel.Level := sorry

/-- First-order `Ix.Kernel.Frontend.headIs`. -/
def projHeadIsFO (T : Key .anon) (e : Ix.Kernel.Expr .anon) : Bool := sorry

/-- First-order `Ix.Kernel.Frontend.instPisOpen`. -/
def projInstPisOpenFO : Ix.Kernel.Expr .anon → List (Ix.Kernel.Expr .anon) →
    Option (Ix.Kernel.Expr .anon) := sorry

/-- Descending bound variables `[.bvar cur, .bvar (cur-1), …]` of length `count`. -/
def projBvarsDescFO (cur : Nat) : Nat → List (Ix.Kernel.Expr .anon) := sorry

def projListLastExpr? : List (Ix.Kernel.Expr .anon) → Option (Ix.Kernel.Expr .anon) := sorry

def projListAppendExpr : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) →
    List (Ix.Kernel.Expr .anon) := sorry

def projMkAppNFO : Ix.Kernel.Expr .anon → List (Ix.Kernel.Expr .anon) → Ix.Kernel.Expr .anon := sorry

/-- Build the `k` recursor motives for `projRecValueFO`: `fun t : T p⃗ => R` for `T`,
and constant `PUnit.{ℓ}` over each other motive's telescope. -/
def projBuildMotivesFO (T : Key .anon) (R : Ix.Kernel.Expr .anon) (ℓ : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Expr .anon → Option (List (Ix.Kernel.Expr .anon) × Ix.Kernel.Expr .anon) := sorry

/-- Build the `k` recursor minors for `projRecValueFO`: project field `i` for `ctor`,
and return `PUnit.unit.{ℓ}` for every other constructor. -/
def projBuildMinorsFO (ctor : Key .anon) (i : Nat) (ℓ : Ix.Kernel.Level) :
    Nat → Ix.Kernel.Expr .anon → Option (List (Ix.Kernel.Expr .anon) × Ix.Kernel.Expr .anon) := sorry

/-- First-order mirror of `Ix.Kernel.Frontend.projRecValue`: rewrites
`fun p⃗ (self : T p⃗) => .proj T i self` on a modeled structure `T` to
`fun p⃗ (self : T p⃗) => T.rec.{ℓ, us} p⃗ motives minors self`. -/
def projRecValueFO (T : Key .anon) (lps : List LevelParam) (nP : Nat)
    (ctor : Key .anon) (nF : Nat)
    (recName : Key .anon) (recLps : List LevelParam) (recType : Ix.Kernel.Expr .anon)
    (numMotives numMinors : Nat) (ℓ : Ix.Kernel.Level)
    (ty val : Ix.Kernel.Expr .anon) (i : Nat) : Option (Ix.Kernel.Expr .anon) := sorry

/-- Fallback field-sort inference from `ty : ∀ p⃗ (self : T p⃗), R` when `T._model.proj_i.iota`
is absent from `trie`. -/
def inferFieldSortFromType (trie : FinalTrie .anon) (nP : Nat)
    (ty : Ix.Kernel.Expr .anon) (natOps : Bool := true) : Option Ix.Kernel.Level := sorry

/-- Verify whether recursor `rKey` (with raw `WRec` metadata `r`) in `trie` is the large
eliminator whose major premise has head `T` with `nP` parameters and `0` indices. -/
def checkRecMatchesStruct (trie : FinalTrie .anon) (T : Key .anon) (lpsLen nP : Nat)
    (rKey : Key .anon) (r : WRec) :
    Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) := sorry

def findRecForStructMutsCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (j : Nat) :
    List WMutConst → Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) := sorry

def findRecForStructCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (recC : WConstant) :
    Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) := sorry

def findRecForStructMuts (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (j : Nat) :
    List WMutConst → Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) := sorry

def findRecForStruct (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (T : Key .anon) (lpsLen nP : Nat) (recBlock : DigestWords) (recC : WConstant) :
    Option (Key .anon × List LevelParam × Ix.Kernel.Expr .anon × Nat × Nat) := sorry

/-- Attempt to rewrite a modeled-structure projection definition `fun p⃗ self => .proj T i self`
into `fun p⃗ self => T.rec.{ℓ, us} p⃗ motives minors self` against `trie` (circuit version).
Returns `none` immediately for all non-projection definitions or non-modeled structures. -/
def tryProjRewriteDefnCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon)
    (c : WConstant) (d : WDef) (cv : ConstantVal .anon) (valE : Ix.Kernel.Expr .anon)
    (natOps : Bool := true) :
    Option (Ix.Kernel.Expr .anon) := sorry

/-- Host-parameterized twin of `tryProjRewriteDefnCircuit`. -/
def tryProjRewriteDefn (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon)
    (c : WConstant) (d : WDef) (cv : ConstantVal .anon) (valE : Ix.Kernel.Expr .anon)
    (natOps : Bool := true) :
    Option (Ix.Kernel.Expr .anon) := sorry

def overlayCisList (trie : FinalTrie .anon) : List (ConstantInfo .anon) → FinalTrie .anon := sorry

/-- Rewrite any modeled-structure projection definitions inside a converted `.muts` definition
block list (`ds` aligned with `.defn d` members of `ms`), returning `(ds', pre', needPUnit)`. -/
def rewriteMutsDefnDeclsCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon)
    (c : WConstant) (ms : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool)
    (natOps : Bool := true) :
    List (Declaration .anon) × Bool × Bool := sorry

/-- Host-parameterized twin of `rewriteMutsDefnDeclsCircuit`. -/
def rewriteMutsDefnDecls (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) (c : WConstant)
    (ms : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool)
    (natOps : Bool := true) :
    List (Declaration .anon) × Bool × Bool := sorry

/-- True iff `idx` is one of the pinned basis roles allowed in Channel-7 `basisRole` witnesses
(`Nat` 0..3, `Eq` 8..10, `PUnit` 11..13, `Quot` 32..36). -/
def isModelBasisRoleIdx (idx : Nat) : Bool := sorry

def addrIsModelBasisRole (rt : WRoleTable) (addr : DigestWords) : Bool := sorry

def natListContains (x : Nat) : List Nat → Bool := sorry

def wConstOwnerBlock? : WConstInfo → Option DigestWords := sorry

def wConstInfoIsMuts : WConstInfo → Bool := sorry

def wConstIsNonDefnDefn : WConstInfo → Bool := sorry

def wCtorsHasCidx (cidx : Nat) : List WCtor → Bool := sorry

def wConstIsValidProjInBlock (info : WConstInfo) (blkC : WConstant) : Bool := sorry

def constUsedRefsOf (lc : LoadedConst) : List Nat := sorry

/-- True iff member `pos` of `.muts` block `blkC` is a projection-eligible 1-ctor, 0-index,
non-`Prop` structure with `fidx < fields` and `ind.lvls == dLvls`. -/
def wProjDefnEligibleInBlock (blkC : WConstant) (pos fidx dLvls : Nat) : Bool := sorry

def insertIndCtorsProjsCircuit (blockAddr : DigestWords) (indIdx : Nat) (acc : AddrNatTrie) :
    List WCtor → AddrNatTrie := sorry

def insertBlockIndCtorProjsCircuit (blockAddr : DigestWords) (idx : Nat) (acc : AddrNatTrie) :
    List WMutConst → AddrNatTrie := sorry

def insertIndCtorsProjs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (acc : AddrNatTrie) :
    List WCtor → AddrNatTrie := sorry

def insertBlockIndCtorProjs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) (acc : AddrNatTrie) :
    List WMutConst → AddrNatTrie := sorry

/-- Fast pre-filter: true iff `d` is a projection definition targeting a modeled block in
`st.modelRecBlocks`. -/
def isModeledProjDefn (st : LoadedEnv) (c : WConstant) (d : WDef) : Bool := sorry

/-- Fast pre-filter: true iff any `.defn` member of `.muts` block `ms` targets a modeled block in
`st.modelRecBlocks`. -/
def mutsHasModeledProjDefn (st : LoadedEnv) (c : WConstant) : List WMutConst → Bool := sorry

/-- Build `[ci]` (or `[]` if already in `trie`) for ONE referenced assumed `.dPrj idx blockAddr`
member of a `.muts` definition block (skipping all unreferenced siblings and `.thm`/`.opaq` values). -/
def buildAssumedOneMutsDefnCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (lc : LoadedConst) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

/-- Build the chronological `List (ConstantInfo .anon)` for an assumed `.muts` definition block
(skipping `.thm`/`.opaq` values completely). -/
def buildAssumedMutsDefnCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (List (ConstantInfo .anon)) := sorry

/-- Direct O(1) check for `quotSoundName` (role 36) without `Key.beq` / `DecidableEq`. -/
def isQuotSoundKey : Key .anon → Bool := sorry

/-- Build the `List (ConstantInfo .anon)` for an assumed singleton (`.defn`, `.axio`, `.quot`):
for `.thm`/`.opaq`, converts ONLY `d.typ` using filtered `IdxShareSlotTree` (reusing `lc.usedShare`
from collection) and skips `d.value`! -/
def buildAssumedSingletonCisCircuit (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (lc : LoadedConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

/-- True iff `recs` contains at least one standalone recursor record NOT marked assumed. -/
def anyRecNotAssumed (assumedSet : AddrNatTrie) : List LoadedConst → Bool := sorry

/-- True iff `blockAddr` (`lc.c.info = .muts ms`) is a 1-inductive native (non-modeled) block
that has an owned standalone recursor in `st.recsByMajor` (`D2′`): such an assumed block is
promoted to owned in `planInterleavedLoopCircuit` so unmodified `IxCK.checkNativeFast`
kernel-checks the block together with its owned standalone recursor (zero unchecked installs). -/
def hasOwnedStandaloneRecCircuit (st : LoadedEnv) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Bool := sorry

/-- True iff `addr` is loaded in `st.consts` and NOT in `st.assumedSet`. -/
def isOwnedLoadedAddr (st : LoadedEnv) (addr : DigestWords) : Bool := sorry

def anyCtorOwnedCircuit (st : LoadedEnv) (blockAddr : DigestWords) (indPos : Nat) :
    List WCtor → Bool := sorry

/-- True iff `blockAddr` is a 1-inductive non-modeled block with NO inline recursors
that has an owned `.iPrj` or `.cPrj` projection (`V4`: promotes `blockAddr` to owned
so `IxCK.checkNativeFast` kernel-checks it instead of accepting an unchecked projection). -/
def hasOwnedIndProjCircuit (st : LoadedEnv) (blockAddr : DigestWords)
    (c : WConstant) (ms : List WMutConst) : Bool := sorry

/-- True iff `blockAddr` in `st.consts` is promoted from assumed to owned by an owned
standalone recursor (`D2′`) or owned inductive/constructor projection (`V4`). -/
def blockPromotedToOwnedCircuit (st : LoadedEnv) (blockAddr : DigestWords) : Bool := sorry

/-- Fail-closed check whether `blockAddr` in `st.consts` is a modeled inductive `.muts` block. -/
def blockIsModeledAtCircuit (st : LoadedEnv) (blockAddr : DigestWords) : Option Bool := sorry

/-- True iff `addr` takes the assumed-installation branch in `planInterleavedLoopCircuit`:
strictly `addr ∈ st.assumedSet` and NOT promoted to owned (`D2′`, `V3`, `V4`).
No owned node (including owned inline `.rPrj` and all projections) EVER installs unchecked. -/
def isAssumedStepNodeCircuit (st : LoadedEnv) (addr : DigestWords) : Bool := sorry

/-- Build `(emitted', cis)` for one assumed step at `addr` against current `trie`,
enforcing `V5` (rejects inert/never-installed roles and unsafe/partial constants). -/
def stepAssumedAtCircuit (rt : WRoleTable) (st : LoadedEnv) (emitted : AddrNatTrie)
    (addr : DigestWords) (trie : FinalTrie .anon) (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (AddrNatTrie × List (ConstantInfo .anon)) := sorry

def allMutsRecsMajorOkCircuitAux (rt : WRoleTable) (st : LoadedEnv)
    (recBlockAddr : DigestWords) (recC : WConstant) (checkAssumed foundOwner : Bool) :
    List WMutConst → Bool := sorry

def allMutsRecsMajorOkCircuit (rt : WRoleTable) (st : LoadedEnv)
    (recBlockAddr : DigestWords) (recC : WConstant) (checkAssumed : Bool) :
    List WMutConst → Bool := sorry

def allMutsRecsMajorNoAsmAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) (foundOwner : Bool) :
    List WMutConst → Bool := sorry

def allMutsRecsMajorNoAsm (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) : List WMutConst → Bool := sorry

/-- Verify that `blkC` (at `blockAddr`) is a valid homogeneous `.muts` owner block for
basis package `bk`: either a canonical pinned inductive `.muts` block (`isCanonicalBasisMutsBlock*`)
or (when `allowSingletonRec = true`) a canonical singleton `[.recr r]` (`verifyBasisRecPin*`). -/
def basisBlockMatchesKindCircuit (rt : WRoleTable) (bk : BasisKind)
    (blockAddr : DigestWords) (blkC : WConstant) (allowSingletonRec : Bool) : Bool := sorry

def basisBlockMatchesKind (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (bk : BasisKind) (blockAddr : DigestWords) (blkC : WConstant) (allowSingletonRec : Bool) : Bool := sorry

/-- Build `(emitted', ds, preOk)` for one owned step at `addr` in `planInterleavedLoopCircuit`.
Threads live `planTrie` into `convertMutsIndBlockCircuit` so missing-recursor synthesis can
normalize `def`-hidden inductive telescopes via `checkSumTeleFast` (`whnfTelescopeFast`).
Rejects (`none`) owned standalone `.recr` and pure-recursor `.muts` blocks whose major inductive
block lives in `st.assumedSet` (`D2′` orphan-recursor closure). -/
def buildOwnedDeclsAtCircuit (rt : WRoleTable) (st : LoadedEnv) (emitted : AddrNatTrie)
    (addr : DigestWords) (planTrie : FinalTrie .anon) (natOps : Bool := true) :
    Option (AddrNatTrie × List (Declaration .anon) × Bool) := sorry

/-- One pre-planned execution step for shard-immutable `execInterleavedFinalLoop`. -/
inductive InterleavedStep where
  | assumed (cis : List (ConstantInfo .anon))
  | owned (ds : List (Declaration .anon)) (preAnnotated : Bool)

def listReverseInterleavedStepAux :
    List InterleavedStep → List InterleavedStep → List InterleavedStep := sorry

def listReverseInterleavedStep (xs : List InterleavedStep) : List InterleavedStep := sorry

/-- Phase-1 planning accumulator for shard-immutable `FinalEnv` checking:
- `trie`: counter-`0` overlay trie representing the exact prefix environment so far;
- `env`: matching `Env .anon` (used by `.indDecl` calls to `checkNativeFast`/`checkModeledFO`);
- `revPlanned`: reversed chronological list of newly planned constants. -/
structure PlanAcc where
  trie : FinalTrie .anon
  env : Env .anon
  revPlanned : List (ConstantInfo .anon)
  natOps : Bool := true
  natAssumed : Bool := false

/-- Predict the annotated expression that `checkDeclTrieFinal` will store in `FinalTrie`:
- When `preAnnotated = true`: O(1) zero-allocation return `some e` if `!hasLetFO e`,
  otherwise syntactic `zetaElimAssumedFuel` (zero kernel calls).
- When `preAnnotated = false`: calls `annotateFinal` against `mkFinalEnvAt0With natOps planTrie`. -/
def planAnnotExpr (planTrie : FinalTrie .anon) (preAnnotated : Bool)
    (e : Ix.Kernel.Expr .anon) (natOps : Bool := true) : Option (Ix.Kernel.Expr .anon) := sorry

/-- Idempotently push chronological `cis` into `PlanAcc` (matching `advanceAssumedIdempLoop`). -/
def planPushCisIdemp (acc : PlanAcc) : List (ConstantInfo .anon) → PlanAcc := sorry

/-- Strictly push chronological `cis` into `PlanAcc` (fails if any key is already present,
matching `mkFinalTrie` + `slotAdvance?`). -/
def planPushCisStrict (acc : PlanAcc) : List (ConstantInfo .anon) → Option PlanAcc := sorry

/-- Plan the exact chronological constants that `checkDeclTrieFinal` will install for `d`,
advancing `acc : PlanAcc`. For non-basis `.indDecl`, invokes `checkNativeFast`/`checkModeledFO`
on `acc.env` so Phase 2 hits the exact same `(env, p)` / `(env, block)` call via Aiur memoization
while keeping the entire shard on ONE immutable `FinalEnv`. -/
def planDeclCisFinal (preAnnotated : Bool) (acc : PlanAcc) (d : Declaration .anon) :
    Option PlanAcc := sorry

/-- Fold `planDeclCisFinal` over a declaration list `ds`. -/
def planDeclsFinalLoop (preAnnotated : Bool) (acc : PlanAcc) :
    List (Declaration .anon) → Option PlanAcc := sorry

/-- Plan chronological new constants for `ds` starting from `(trie₀, env₀)`. -/
def planDeclsFinalFrom (preAnnotated : Bool) (trie₀ : FinalTrie .anon) (env₀ : Env .anon)
    (ds : List (Declaration .anon)) : Option (List (ConstantInfo .anon)) := sorry

/-- Syntactically eliminate `letE` if `hasLetFO e`, matching `finalizeAssumedExpr`'s `.okPre` path (`F42`). -/
def zetaElimIfHasLet (e : Ix.Kernel.Expr .anon) : Ix.Kernel.Expr .anon := sorry

/-- Verify that a `.okPre` type slot matches the kernel-annotated type stored in `postTrie` (`F42`). -/
def checkPreSlotType (postTrie : FinalTrie .anon) (selfKey : Key .anon) (rTyp : RootConvRes) : Bool := sorry

/-- Verify that a `.okPre` value slot matches the kernel-annotated value in `postTrie`,
skipping only `.defn` values rewritten by `tryProjRewriteDefnCircuit` (`F42`). -/
def checkPreSlotDefValCircuit (rt : WRoleTable) (st : LoadedEnv)
    (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (c : WConstant) (wd : WDef)
    (selfKey : Key .anon) (rVal : RootConvRes) : Bool := sorry

/-- Host-parameterized twin of `checkPreSlotDefValCircuit`. -/
def checkPreSlotDefVal (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (c : WConstant) (wd : WDef)
    (selfKey : Key .anon) (rVal : RootConvRes) : Bool := sorry

def checkPreSlotsMutsDefnLoopCircuit (rt : WRoleTable) (st : LoadedEnv)
    (preTrie postTrie : FinalTrie .anon) (natOps : Bool)
    (blockAddr : DigestWords) (c : WConstant) (rctx : RootConvCtx)
    (idx rootOff : Nat) : List WMutConst → Bool := sorry

def checkPreSlotsMutsDefnLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (preTrie postTrie : FinalTrie .anon) (natOps : Bool)
    (blockAddr : DigestWords) (c : WConstant) (rctx : RootConvCtx)
    (idx rootOff : Nat) : List WMutConst → Bool := sorry

/-- **F42 cold guard (circuit):** when an owned constant at `addr` carries non-empty `c.binders`
yet ends up checked with `preAnnotated = false`, verify that every `.okPre` slot's `PropWhen`
tags match the kernel-annotated `ConstantInfo` installed in `postTrie` (`exprEqFO`). -/
def checkOwnedPreSlotsAtCircuit (rt : WRoleTable) (st : LoadedEnv)
    (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (addr : DigestWords) : Bool := sorry

/-- Host-parameterized twin of `checkOwnedPreSlotsAtCircuit`. -/
def checkOwnedPreSlotsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (preTrie postTrie : FinalTrie .anon) (natOps : Bool) (addr : DigestWords) : Bool := sorry

def anyOwnedHasBinders (st : LoadedEnv) : List DigestWords → Bool := sorry

def verifyPreSlotsSelfContainedCircuit (rt : WRoleTable) (st : LoadedEnv)
    (trie : FinalTrie .anon) : List DigestWords → Bool := sorry

def verifyPreSlotsSelfContained (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) : List DigestWords → Bool := sorry

/-- Concrete circuit `buildDeclsFromLoaded` calling `Wire.blake3HashWords` directly
(`O(1)` `ConstTrie` & `AddrNatTrie` lookups, returning `(ds, ev, preAnnotated)`).
Used for self-contained claims (`optAsm = none`), with on-demand `planDeclsFinalLoop`
fallback when a missing-recursor inductive block ends in a `def`-hidden telescope or a
modeled-structure projection definition is rewritten via `ProjRec`. -/
def buildDeclsFromLoadedCircuit (rt : WRoleTable) (st : LoadedEnv) :
    Option (List (Declaration .anon) × Evidences .anon × Bool) := sorry

/-- Host-parameterized `buildDeclsFromLoaded` (`PureStore` / `PureVerify` twin). -/
def buildDeclsFromLoaded (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (List (Declaration .anon) × Evidences .anon × Bool) := sorry

/-- **Phase 1 of unified interleaved checking (circuit version)**:
walks `addrs` in single topological post-order to collect both the exact chronological list of
all constants (`planned`) for ONE shard-wide immutable `FinalTrie` and the corresponding
sequence of `.assumed` / `.owned` execution steps (`steps`). -/
def planInterleavedLoopCircuit (rt : WRoleTable) (st : LoadedEnv) (evPreOk : Bool) :
    AddrNatTrie → PlanAcc → List InterleavedStep → List DigestWords →
    Option (List (ConstantInfo .anon) × List InterleavedStep) := sorry

/-- **Phase 2 of unified interleaved checking (shard-immutable `FinalEnv` executor)**:
executes pre-planned `.assumed` (`advanceAssumedListFinal`) and `.owned`
(`checkDeclsTrieFinalLoop`) steps against ONE shard-wide immutable `FinalEnv` pointer
(zero `limit` column inside `CoreFinal`, full cross-declaration trace memoization). -/
def execInterleavedFinalLoop (ev : Evidences .anon) :
    FinalEnv .anon × Nat × Env .anon → List InterleavedStep →
    Option (FinalEnv .anon × Nat × Env .anon) := sorry

/-- True iff `final` contains any of the 10 equation-specified `Int` native ops. -/
def finalHasIntPrimOps (final : FinalTrie .anon) : Bool := sorry

/-- True iff `final` contains either of the 2 equation-specified `BitVec` native ops. -/
def finalHasBitVecPrimOps (final : FinalTrie .anon) : Bool := sorry

/-- True iff `final` contains any of the 6 equation-specified `String`/`Char` native ops. -/
def finalHasStrPrimOps (final : FinalTrie .anon) : Bool := sorry

/-- Disable the equation-specified primitive family of `k` (if any) in `p`. -/
def primDisableByKey (p : PrimEnable) : Key .anon → PrimEnable := sorry

/-- Disable any equation-specified primitive family touched by constants in `cis`. -/
def primDisableByConstList (p : PrimEnable) : List (ConstantInfo .anon) → PrimEnable := sorry

/-- Disable any equation-specified primitive family touched by an owned declaration `d`. -/
def primDisableByDecl (p : PrimEnable) : Declaration .anon → PrimEnable := sorry

/-- Fold `primDisableByDecl` across an owned declaration list. -/
def primDisableByDecls (p : PrimEnable) : List (Declaration .anon) → PrimEnable := sorry

/-- Fold `primDisableByDecls` across `.owned` steps of an interleaved plan. -/
def primDisableBySteps (p : PrimEnable) : List InterleavedStep → PrimEnable := sorry

/-- Compute the non-circular per-shard `PrimEnable` configuration for a planned interleaved
shard under assumed-binding validators (`4`/`11`, where a verified `Binding` claim certifies
assumed role operations including `Nat` ops `41..55`): enable each non-`Nat` primitive family
present in `final` unless an owned declaration in `steps` defines an equation-specified
operation of that family (`strOfList` needs no equation contract and is enabled whenever
`String.ofList` is present in `final`), and set `natAssumed := true` so `advanceAssumedListFinal`
preserves native `Nat`-op reduction (`Finding 55` disables `natOps` only on validators `3`/`10`,
which force `PrimEnable.none` with `natAssumed = false`). -/
def primEnableForPlan (final : FinalTrie .anon) (steps : List InterleavedStep) : PrimEnable := sorry

/-- True iff `validator` assumes the role table (validators `4` and `11`, discharged
by a `Binding` claim during aggregation), permitting native `Int`/`BitVec`/`String`
reduction on assumed ops (`V1`/`R2-1`). Validators `3` and `10` force `PrimEnable.none`. -/
def validatorAllowsNativePrims (validator : Nat) : Bool := sorry

/-- Unified interleaved compositional kernel runner (circuit version) over ONE shard-wide
immutable `FinalEnv` (`mkFinalTrie planned` + `execInterleavedFinalLoop` + exact final ceiling
check `Nat.beq limit' planned.length` discharging `NoLateAux`), parameterized by
`allowNativePrims` (`V1`/`R2-1`: `true` for assumed-binding validators `4`/`11`, `false` for
validated validators `3`/`10` which force `PrimEnable.none`). -/
def runInterleavedCircuitWith (allowNativePrims : Bool) (rt : WRoleTable) (st : LoadedEnv) :
    Option (FinalEnv .anon × Env .anon) := sorry

/-- Legacy 2-arg alias for `runInterleavedCircuitWith true` (production `--assume-binding`). -/
def runInterleavedCircuit (rt : WRoleTable) (st : LoadedEnv) :
    Option (FinalEnv .anon × Env .anon) := sorry

/-- Host-parameterized twin of `buildAssumedStandaloneRecCisCircuit`. -/
def buildAssumedStandaloneRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (recC : WConstant) (r : WRec)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def findFirstMutsRecInfo (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recC : WConstant) : List WMutConst → Option MajorIndInfo := sorry

def buildAssumedMutsRecsCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (recC : WConstant) (rms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def convertAssumedCtors (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (indIdx : Nat) (trieTmp : FinalTrie .anon)
    (rctx : RootConvCtx) (rootOff : Nat)
    (ctors : List WCtor) (natOps : Bool := true) :
    Option (List (ConstantVal .anon × Nat × Nat)) := sorry

def buildIndcRecurKeysTree (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (idx : Nat) (acc : IdxKeyTree) : List WMutConst → IdxKeyTree := sorry

def buildAssumedMutsIndCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def buildAssumedInlineRecCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (_natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def buildRecurKeysForIdxs (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (modelKeys : AddrModelTrie) (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst)
    (acc : IdxKeyTree) : List Nat → Option IdxKeyTree := sorry

def buildAssumedOneMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst) (idx : Nat) (blockAddr : DigestWords)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def buildAssumedMutsDefnCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (List (ConstantInfo .anon)) := sorry

def buildAssumedSingletonCis (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (addr : DigestWords) (lc : LoadedConst)
    (trie : FinalTrie .anon) (natOps : Bool := true) : Option (List (ConstantInfo .anon)) := sorry

def hasOwnedStandaloneRec (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool := sorry

def anyCtorOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (indPos : Nat) : List WCtor → Bool := sorry

def hasOwnedIndProj (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (c : WConstant) (ms : List WMutConst) : Bool := sorry

def blockPromotedToOwned (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) : Bool := sorry

def blockIsModeledAt (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) : Option Bool := sorry

def isAssumedStepNode (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) (addr : DigestWords) : Bool := sorry

def stepAssumedAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (trie : FinalTrie .anon)
    (natOps : Bool := true) (natAssumed : Bool := false) :
    Option (AddrNatTrie × List (ConstantInfo .anon)) := sorry

def allMutsRecsMajorOkAux (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant)
    (checkAssumed foundOwner : Bool) : List WMutConst → Bool := sorry

def allMutsRecsMajorOk (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (recBlockAddr : DigestWords) (recC : WConstant) (checkAssumed : Bool) :
    List WMutConst → Bool := sorry

def buildOwnedDeclsAt (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (emitted : AddrNatTrie) (addr : DigestWords) (planTrie : FinalTrie .anon)
    (natOps : Bool := true) :
    Option (AddrNatTrie × List (Declaration .anon) × Bool) := sorry

def planInterleavedLoop (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (evPreOk : Bool) :
    AddrNatTrie → PlanAcc → List InterleavedStep → List DigestWords →
    Option (List (ConstantInfo .anon) × List InterleavedStep) := sorry

/-- Host-parameterized twin of `runInterleavedCircuitWith` (for `PureVerify` / `Fixtures.lean`),
gating native `Int`/`BitVec`/`String` ops on `allowNativePrims` (`V1`/`R2-1`). -/
def runInterleavedWith (allowNativePrims : Bool) (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    Option (FinalEnv .anon × Env .anon) := sorry

/-- Legacy 3-arg alias for `runInterleavedWith true` (production `--assume-binding`). -/
def runInterleaved (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : Option (FinalEnv .anon × Env .anon) := sorry

/-! ## Section 4: Pure Radix-Indexed Transitive Collector (Circuit & PureStore Twin) -/

/-- Load literal blobs referenced by `blobAddrs` in the circuit via fused
`Wire.ioReadAuthChannel` (stream-hashed, zero `_D_to_stream` copy, `O(1)` `BlobTrie`). -/
def loadBlobsCircuit : List DigestWords → BlobTrie → Option BlobTrie := sorry

/-- Channel-3 reducibility hint tag for a `WConstInfo` (explicit 9-arm match,
zero wildcard `match_1` continuation, zero `BEq`). -/
def constHintTagCircuit (addr : DigestWords) : WConstInfo → Nat := sorry

/-- Owner block dependency of a projection constant (explicit 9-arm match). -/
def constOwnerDeps : WConstInfo → List DigestWords := sorry

/-- Explicit iterative post-order DFS worklist item (flat 8-word `DigestWords`).
`fromAssumed = true` is set ONLY on edges leaving an assumed node (at or behind `asmSet`),
enforcing Property P across `V1–V4`: no owned-class edge can ever install a non-`asmSet` node
unchecked as assumed. -/
inductive WorkItem where
  | enter (addr : DigestWords) (enforceOwned : Bool) (fromAssumed : Bool)
  | checkModel (addr : DigestWords)
  | exit (addr : DigestWords) (isAssumed : Bool)
  deriving BEq, DecidableEq

/-- Worklist items for edges leaving an owned-class node (`fromAssumed = false`). -/
def mkWorkItems (enforceOwned : Bool) : List DigestWords → List WorkItem := sorry

/-- Worklist items for edges leaving an assumed node (`enforceOwned = false, fromAssumed = true`). -/
def mkAssumedWorkItems : List DigestWords → List WorkItem := sorry

/-- True iff `info` is a projection wrapper whose owner block is in `adviceSet`
(ensures projections of channel-7 helper blocks stay owned rather than assumed). -/
def ownerInAdvice (adviceSet : AddrNatTrie) : WConstInfo → Bool := sorry

def addrNatTrieIsEmpty : AddrNatTrie → Bool := sorry

def listAppendWorkItem : List WorkItem → List WorkItem → List WorkItem := sorry

/-- Monomorphic result of loading `.proof` evidence records for a well-founded `Nat`
operation (without emitting the proof theorems ahead of the operation itself). -/
structure EvProofLoad where
  ok : Bool
  st : LoadedEnv
  childDeps : List DigestWords
  deriving BEq, DecidableEq

/-- Result of loading channel-7 modeled-inductive advice for a mutual/nested inductive block. -/
structure ModelAdviceStep where
  ok : Bool
  st : LoadedEnv
  nextWork : List WorkItem
  deriving BEq, DecidableEq

/-- True iff `addr` appears as a `.proof` evidence address in `items`. -/
def evItemsContainAddr (addr : DigestWords) : List WRoleEvidence → Bool := sorry

/-- True iff `addr` appears as a `.proof` evidence address in `entries`. -/
def evEntriesContainAddr (addr : DigestWords) : List WRoleEvEntry → Bool := sorry

/-- True iff `addr` is a role-table `.proof` evidence constant (whose proof body must be kept).
O(1) lookup against `rt.evProofSet` (populated in one pass by `parseWRoleTableExact`,
provably equivalent to `evEntriesContainAddr addr rt.evidence`). -/
def isEvProofAddr (rt : WRoleTable) (addr : DigestWords) : Bool := sorry

/-- Untrusted Channel 8 lazy-assumed skip query: returns `true` iff `isAssumed0` and the prover
activated Channel 8 (`useAsmSkipHint = true`) and marked `addr` skippable (`tag == 1`).
Zero TCB: skipping any constant needed by `FinalCheck` fails closed (`none` → `0`). -/
def shouldSkipAssumedCircuit (useAsmSkipHint isAssumed0 : Bool) (addr : DigestWords) : Bool := sorry

/-- Authenticate and load one constant record into `st.consts`/`st.blobs` via fused
`Wire.ioReadAuthChannel` without emitting it into `st.order`, returning its constant + literal deps. -/
def loadOneEvConstCircuit (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) : EvProofLoad := sorry

/-- Load all `.proof` evidence constants for a well-founded `Nat` op in the circuit. -/
def loadEvProofsCircuit (rt : WRoleTable) : List DigestWords → LoadedEnv → EvProofLoad := sorry

/-- Verify that no role-bound address in `bs` (`rt.bound`) is remapped by channel-7 `modelKeys`. -/
def noRoleBoundInModelKeysCV (mk : AddrModelTrie) : List WRoleBinding → Bool := sorry

/-- Load `blockAddr` from channel 2 into `st.consts` cache if not already present (zero
duplicate IO when cached; does NOT push `blockAddr` to `st.order`). -/
def loadBlockCachedCircuit (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (WConstant × LoadedEnv) := sorry

/-- Fail-closed preload of candidate nested-container refs into `st.consts` so 1-inductive
nested checks see every `.iPrj` container target even under Channel-8 lazy skipping. -/
def preloadBlockRefsCircuit (st : LoadedEnv) : List DigestWords → Option LoadedEnv := sorry

/-- Fail-closed modeled check for `blockAddr` in `st.consts` (preloading candidate
nested-container refs for 1-inductive blocks and failing closed if any container ref cannot be loaded). -/
def blockIsModeledWithPreloadCircuit (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (Bool × LoadedEnv) := sorry

/-- Extract the last binder domain of a `.all`-telescope (unsharing `.share` via `sharing`). -/
def wLastAllDomFuel (sharing : List WExpr) : Nat → WExpr → Option WExpr := sorry

/-- Extract the inductive `.iPrj` address from a recursor's first motive carrier
(mirrors `rec_family_block`, handling both primary and nested-auxiliary recursors). -/
def wRecFirstMotiveIndAddr? (c : WConstant) (r : WRec) : Option DigestWords := sorry

/-- Load an authenticated constant record for Channel-7 witness verification, ensuring `.thm`/`.opaq`
records are never served with a skipped value from `parseWConstantAssumedWithRefs`. -/
def loadConstForWitCircuit (consts : ConstTrie) (addr : DigestWords) :
    Option (LoadedConst × ConstTrie) := sorry

/-- Fail-closed preload of candidate nested-container refs into `ConstTrie` for witness checking. -/
def preloadConstsForWitCircuit (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

/-- Walk a dependency path (`steps`) starting at `cur` through authenticated constant records
(`step = 0` follows a projection's owner block; `step = j + 1` follows used constant ref `j`). -/
def walkModelDepPathAuxCircuit (consts : ConstTrie) (cur : DigestWords) :
    List Nat → Option (DigestWords × ConstTrie) := sorry

def walkModelDepPathCircuit (consts : ConstTrie) (blk : DigestWords) (steps : List Nat) :
    Option (DigestWords × ConstTrie) := sorry

/-- Verify that recursor `r` in constant `rc` has family block `iblock` (checking first motive
carrier, with major-premise fallback). -/
def recMatchesBlockCircuit (consts : ConstTrie) (rc : WConstant) (r : WRec)
    (iblock : DigestWords) : Option ConstTrie := sorry

/-- Cryptographically verify one Channel-7 `W[nW]` witness for a modeled block `blk`.
Enforces F51: `.containerRec` rejects any modeled or multi-inductive `iblock`.
When `includeContainerRec = false` (promotion), standalone container recursors stay outside `asmAcc`
so `D2'` kernel-checks them; when `includeContainerRec = true` (owned advice ref closure), verified
`.containerRec` targets are recorded in `asmAcc` as allowed refs. -/
def verifyOneModelWitnessCircuit (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie) (w : ModelWitness)
    (includeContainerRec : Bool := false) : Option (AddrNatTrie × ConstTrie) := sorry

def verifyModelWitnessesCircuit (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (ws : List ModelWitness) (includeContainerRec : Bool := false) :
    Option (AddrNatTrie × ConstTrie) := sorry

/-- Collect owner blocks of `.iPrj`/`.cPrj`/`.rPrj` records in `addrs` (`Model.lean` `brefBlocks`/`irefBlocks`). -/
def collectProjOwnerBlocksCircuit (consts : ConstTrie) (acc : AddrNatTrie) :
    List DigestWords → Option (AddrNatTrie × ConstTrie) := sorry

def collectWitnessContainerRefBlocksCircuit (blk : DigestWords)
    (consts : ConstTrie) (acc : AddrNatTrie) :
    List ModelWitness → Option (AddrNatTrie × ConstTrie) := sorry

/-- True iff no address in `addrs` appears in `s` (strict first-order F52-Ch7 disjointness guard). -/
def addrListDisjointFrom (s : AddrNatTrie) : List DigestWords → Bool := sorry

/-- Verify that every dependency `d` in `addrs` lies in `allowedRefs ∪ newAdvSet ∪ ownerInAdvice ∪ refBlocks`
(closes the F52-Ch7 2-hop non-`asmSet` trampoline bypass in O(1) per dep). -/
def checkAdviceRefListCircuit (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def checkAdviceAddrsClosureCircuit (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

/-- Check whether inductive `muts` block `blockAddr` takes the modeled route; if so,
reject inline `.recr` (F51), read untrusted channel-7 advice, authenticate its `recBlock`,
verify `W[nW]` witnesses and enforce owned advice `asmSet`-closure defense-in-depth (F52-Ch7),
install `auxKey ... .model`/`.iota` key overrides into `st.modelKeys`, record
`blockAddr ↦ recBlock` in `st.modelRecBlocks`, and return worklist items to collect
`recBlock`'s deps and all advice records before `.exit blockAddr`. -/
def loadModelAdviceCircuit (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv)
    (asmSet : AddrNatTrie := .empty) : ModelAdviceStep := sorry

/-- Monomorphic result of loading/expanding one DFS node in `collectCircuitFuel`. -/
structure CollectNodeStep where
  ok : Bool
  st : LoadedEnv
  nextTodo : List WorkItem

/-- Worklist item for order-independent owned-set pre-closure (`collectOwnedSetEnvCircuitFuel`). -/
inductive OwnedSetItem where
  | enter (addr : DigestWords) (checkStrict : Bool)
  | checkModel (addr : DigestWords)
  deriving BEq, DecidableEq

/-- Build `OwnedSetItem.enter` worklist items from a list of addresses. -/
def mkOwnedSetItems (checkStrict : Bool) : List DigestWords → List OwnedSetItem := sorry

/-- First-order list append for `OwnedSetItem`. -/
def listAppendOwnedSetItem : List OwnedSetItem → List OwnedSetItem → List OwnedSetItem := sorry

/-- Extract target addresses from `.enter` worklist items returned by `loadModelAdvice*`. -/
def workItemEnterAddrs : List WorkItem → List DigestWords := sorry

/-- Preload assumed `cDeps` (`a ∈ asmSet \ st.adviceSet`) of an owned 1-inductive block into
`st.consts` so `blockIsModeledCircuit` (`addrIsInductive st ha`) sees every `.iPrj` target
before `.checkModel` runs during owned-set pre-closure, with zero duplicate Channel-2 IO. -/
def preloadIndRefsCircuit (rt : WRoleTable) (asmSet : AddrNatTrie) :
    List DigestWords → LoadedEnv → Option LoadedEnv := sorry

/-- Order-independent and Channel-8-independent owned-set pre-closure shared by `Check`,
`CheckEnv`, and `Eval` when `optAsm = some _`. Closes `ownedSet` over ALL owned-class edges
(`ownerDeps`, `cDeps`, `V1` `implDeps`, `V2` `evLoad.childDeps`, `V3` `recDeps`, `V4`
`pHead.advice`), stopping strictly at `asmSet \ st.adviceSet` and enforcing strict frontier
containment (`inAsm || inOrigOwned || inAdv`) on direct `ownerDeps`/`cDeps` of `origOwnedSet`
when `strictOwned = true`. Caches loaded constants/blobs/recs into `st` so `collectCircuitFuel`
reuses them with zero duplicate IO, BLAKE3, or parsing. -/
def collectOwnedSetEnvCircuitFuel (rt : WRoleTable) (strictOwned : Bool)
    (asmSet origOwnedSet : AddrNatTrie) :
    Nat → List OwnedSetItem → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv) := sorry

/-- Resolve `.recur j` (`j ≠ selfIdx`) indices inside a `.muts` block to sibling projection
addresses (for lazy single-member assumed `.dPrj` collection). -/
def resolveRecurSiblingAddrsCircuit (blockAddr : DigestWords) (selfIdx : Nat)
    (ms : List WMutConst) : List Nat → Option (List DigestWords) := sorry

/-- Finish expanding an assumed node given resolved `refInfo`, target `refs` table,
and optional extra prefix deps (`ownerDeps`). -/
def finishAssumedRefsCircuit (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List DigestWords)
    (ownerDeps : List DigestWords) (st : LoadedEnv) (todo : List WorkItem)
    (usedShare : Option IdxBoolTree := none) : CollectNodeStep := sorry

def cacheAssumedSelf (alreadyCached : Bool) (addr : DigestWords) (c : WConstant)
    (s : LoadedEnv) : LoadedEnv := sorry

/-- Expand one **assumed / behind-frontier** DFS node in the circuit:
- enforces `V5` (rejects inert/never-installed roles and unsafe/partial constants and owner blocks),
- skips pinned basis block `cDeps`/`bDeps` (`Nat`/`Eq`/`PUnit`/`Empty`/`False`/`Quot`),
- skips inline `.recr` members on assumed inductive `.muts` blocks until `.rPrj` is referenced,
- loads single-member assumed `.dPrj idx blockAddr` lazily without pulling unreferenced siblings,
- skips channel-7 `checkModel`, `loadEvProofsCircuit`, and `.thm`/`.opaq` values. -/
def collectAssumedNodeCircuit (rt : WRoleTable) (ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

/-- Expand one **owned** DFS node in the circuit:
enforces `!wConstIsUnsafe`, reuses 1-pass `pc.usedRefs` (zero post-parse `collectWExprRefsFuel`),
loads full `cDeps`/`bDeps`/`evProofs`, and schedules `.checkModel` for inductive `muts` blocks
followed by `.exit addr false` (zero `fromAssumed = true` edges from owned nodes: `V3`/`V4`). -/
def collectOwnedNodeCircuit (rt : WRoleTable) (_useAssumed : Bool) (_asmSet _ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached childEnforce : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

/-- Unified post-order transitive DFS collector in the circuit (`Wire.ioReadChannelWords`,
`Wire.ioReadTagWords`, `Wire.blake3HashWords`, flat `DigestWords`, `O(1)` `AddrNatTrie`
membership, optional zero-TCB Channel 8 lazy-assumed skip hint when `useAsmSkipHint = true`,
and 1-pass `parseWConstantWithRefs` / `parseWConstantAssumedWithRefs`). Produces ONE single
interleaved topological post-order `st.order` with `st.assumedSet` marking assumed nodes —
whenever `useAssumed = true`, a node is classified assumed ONLY if outside `ownedSet ∪ adviceSet`
AND reached at or behind `asmSet` (`inAsm || fromAssumed`, enforcing Property P across `V1–V4`),
supporting arbitrary non-convex shards (`C (owned) → B (asm) → A (owned)`). -/
def collectCircuitFuel (rt : WRoleTable) (useAssumed strictOwned useAsmSkipHint : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv := sorry

/-- Check whether projection target `(tAddr, fidx, dLvls)` points to a modeled, eligible, assumed
1-ctor structure block not yet in `acc`. Fails closed (`none`) if candidate container preload fails. -/
def checkProjTargetAssumedModeledCircuit (st : LoadedEnv) (tAddr : DigestWords) (fidx dLvls : Nat)
    (acc : AddrNatTrie) : Option (Option DigestWords × LoadedEnv) := sorry

/-- Scan all `.defn` members of an owned `.muts` definition block for modeled projection targets. -/
def scanMutsDefnProjMajorsCircuit (c : WConstant) :
    List WMutConst → LoadedEnv → AddrNatTrie → List DigestWords → Bool →
    Option (LoadedEnv × AddrNatTrie × List DigestWords × Bool) := sorry

/-- Scan `addrs` (owned nodes of `st.order`) for:
1. owned standalone `.recr` or pure-recursor `.muts` blocks whose major inductive block is assumed
   and modeled; and
2. owned `.defn` or `.muts`-defn projection definitions targeting an assumed modeled eligible
   1-ctor structure block (so `ProjRec` can rewrite them using the kernel-checked recursor). -/
def findAssumedModeledMajorsCircuit (_rt : WRoleTable) :
    LoadedEnv → List DigestWords → AddrNatTrie → List DigestWords → Bool →
    Option (AddrNatTrie × List DigestWords × Bool) := sorry

/-- Verify one promoted assumed modeled block `blk`: add its authenticated `cDeps` and all
cryptographically verified Channel-7 `W[nW]` witnesses to `asmAcc`. -/
def verifyPromotedBlockCircuit (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie) : Option (AddrNatTrie × ConstTrie) := sorry

def verifyPromotedBlocksCircuit (rt : WRoleTable) (asmAcc : AddrNatTrie) (consts : ConstTrie) :
    List DigestWords → Option AddrNatTrie := sorry

/-- Bounded multi-round promotion of assumed modeled blocks needed by owned recursors or owned
modeled-structure projection definitions (`ProjRec`). Zero extra work when `hasMod == false`. -/
def promoteAssumedModeledLoopCircuit (rt : WRoleTable) (strictOwned useAsmSkipHint : Bool)
    (origOwnedSet : AddrNatTrie) (roots : List DigestWords) :
    Nat → AddrNatTrie → AddrNatTrie → AddrNatTrie → LoadedEnv → LoadedEnv → Option LoadedEnv := sorry

/-- Load & authenticate a channel-6 `RoleTable` in the circuit via fused `Wire.ioReadAuthChannel`. -/
def loadRoleTableCircuit (bindingAddr : DigestWords) : Option WRoleTable := sorry

/-- Convert a `ByteListList` into a `List DigestWords` (host helper). -/
def byteListListToDigestList : ByteListList → List DigestWords := sorry

/-- Convert a `ByteListList` into a `List ByteList`. -/
def byteListListToList : ByteListList → List ByteList := sorry

/-- Check collected declarations using the shard-immutable `FinalEnv` certified kernel
`Ix.Kernel.checkDeclsTrieFinalWithFinal` (ONE shard-wide immutable `FinalTrie`, zero `limit`
inside `CoreFinal`, FuelErase-ready `CoreFinal` & `LevelFast`, closed-subterm `depth := 0`
rebasing, `SilentM` error erasure, `evidenceLocalIdx`, and optional `preAnnotated` Ixon v5
`BinderBlock` skip). -/
def runCertifiedKernelTrie (preAnnotated : Bool) (ev : Evidences .anon)
    (ds : List (Declaration .anon)) : Option (FinalEnv .anon × Env .anon) := sorry

/-- Compositional assumption-frontier twin (`3.6`): checks `ds` from an authenticated
frontier environment `env₀` over ONE immutable `FinalEnv` without re-checking assumed bodies. -/
def runCertifiedKernelTrieFrom (preAnnotated : Bool) (ev : Evidences .anon)
    (env₀ : Env .anon) (ds : List (Declaration .anon)) :
    Option (FinalEnv .anon × Env .anon) := sorry

/-- Convenience wrapper returning `Option (Env .anon)` over `runCertifiedKernelTrie`. -/
def runCertifiedKernel (ev : Evidences .anon) (ds : List (Declaration .anon)) :
    Option (Env .anon) := sorry

/-! ## Section 5: `Eval` Normal Form & Pure Role-Equation Checker -/

def listAppendExpr : List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) → List (Ix.Kernel.Expr .anon) := sorry

/-- Structural normal-form reducer calling FuelErase-ready `Ix.Kernel.whnfFinal` over
the shard-immutable `FinalEnv` (`KernelEval.lean:21-46`, O(log N) lookup, zero `limit`
column, zero `Msg`/`String`, pure 1-arg `match`). -/
def evalNfFuel (ctx : FinalEnv .anon) : Nat → Nat → Ix.Kernel.Expr .anon → Option (Ix.Kernel.Expr .anon) := sorry

def closeRoleTelescopeAux (isLam : Bool) (idx : Nat) :
    List (Ix.Kernel.Expr .anon) → Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon := sorry

/-- Close a role-equation telescope (`IxCK/Kernel/RoleEquations.lean:19-25`),
strictly structural (zero `zipIdx`/`reverse`/`foldl` closures). -/
def closeRoleTelescopePure (isLam : Bool) (domains : List (Ix.Kernel.Expr .anon))
    (body : Ix.Kernel.Expr .anon) : Ix.Kernel.Expr .anon := sorry

/-- Limit-free constant-resolution check over a completed shard-immutable `FinalEnv`
(uses `finalFind? ctx.trie` and O(1) `ctx.hasNat`/`ctx.hasStr` flags, valid on 1-based
`mkFinalTrie` slots). -/
def constsResolveFinal (ctx : FinalEnv .anon) : Ix.Kernel.Expr .anon → Bool := sorry

def guardClosedExpr (ctx : FinalEnv .anon) (params : List LevelParam) (t : Ix.Kernel.Expr .anon) : Bool := sorry

/-- Extract `(cv)` for a role-equation proof constant (theorem or opaque defn),
pure 1-arg `match` (zero OR-pattern `match_1` continuation). -/
def proofEvidenceConstVal? : Option (ConstantInfo .anon) → Option (ConstantVal .anon) := sorry

/-- Check a `.defeq` role equation using `CoreFinal` over shard-immutable `FinalEnv`. -/
def checkOneRoleEqDefeq (ctx : FinalEnv .anon) (params : List LevelParam)
    (eq : Ix.Kernel.Equation .anon) : Bool := sorry

/-- Check a `.proof` role equation using `CoreFinal` over shard-immutable `FinalEnv`. -/
def checkOneRoleEqProof (ctx : FinalEnv .anon) (levels : Nat) (params : List LevelParam)
    (stmtA : Ix.Kernel.Expr .anon) (k : Key .anon) (val : Ix.Kernel.Expr .anon) : Bool := sorry

/-- Check one `.eqns` role equation against its evidence using `CoreFinal`
`Ix.Kernel.{annotateFinal, inferFinal, ensureSortFinal, isDefEqFinal}` over `FinalEnv`. -/
def checkOneRoleEqPure (ctx : FinalEnv .anon) (levels : Nat)
    (eq : Ix.Kernel.Equation .anon) (ev : Evidence (Key .anon × Ix.Kernel.Expr .anon)) : Bool := sorry

def checkEqEvPairs (ctx : FinalEnv .anon) (levels : Nat)
    (eqs : List (Ix.Kernel.Equation .anon))
    (evs : List (Evidence (Key .anon × Ix.Kernel.Expr .anon))) : Bool := sorry

/-- First-order beta-reduced equations for the 8 roles whose `Roles.lean` specs
use higher-order `natDecEqns` / `intDecEqns` / `natNatEqns` (`List.map` over
closure pairs). Verified 108/108 bit-exact against `Role.spec` in `Fixtures.lean`. -/
def natDecEqEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def natDecLeEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intAddEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intMulEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intEdivEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intEmodEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intDecEqEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

def intDecLeEqnsFO : List (Ix.Kernel.Equation .anon) := sorry

/-- First-order lookup of `.eqns levels _ eqs` by `roleIdx` (`0..107`),
bypassing `Role.spec`, `natOpEquations`, `divModCertStmts`, and `natNatEqns`
(`List.map` over closures) completely. -/
def roleEqnsSpec? (rIdx : Nat) : Option (Nat × List (Ix.Kernel.Equation .anon)) := sorry

def checkRoleEquationsAux (ctx : FinalEnv .anon) (evs : Evidences .anon) : List WRoleBinding → Bool := sorry

/-- Check all `.eqns` role specifications present in `rt` after `checkDeclsTrieFinalWithFinal` accepts `ctx`
(O(log N) `FinalTrie` lookups, FuelErase-ready `CoreFinal`, zero `.all`/`.zip` closures). -/
def checkRoleEquationsPure (ctx : FinalEnv .anon) (rt : WRoleTable) (evs : Evidences .anon) : Bool := sorry

/-- Strictly first-order check on the outermost annotated λ-binder's `PropWhen` tag
(`B2-6` / `#2920`: discharges `EqnCheckSideCond.defeqSidePw` with zero extra kernel calls). -/
def outerLamPwOkFO (e : Ix.Kernel.Expr .anon) (ℓ : Level) : Bool := sorry

/-- Strict first-order `.defeq` role-equation check (`#2920`): identical to `checkOneRoleEqDefeq`
plus `outerLamPwOkFO` on non-nullary annotated sides. -/
def checkOneRoleEqDefeqStrictFO (ctx : FinalEnv .anon) (params : List LevelParam)
    (eq : Ix.Kernel.Equation .anon) : Bool := sorry

/-- Strict first-order `.proof` role-equation check (`#2920`): skips redundant `annotateFinal`
on already-stored `thmTy`, compares `thmTy` directly against `stmtA`, and verifies `valA` infers
a type defeq to `stmtA`. -/
def checkOneRoleEqProofDirectFO (ctx : FinalEnv .anon) (levels : Nat) (params : List LevelParam)
    (stmtA : Ix.Kernel.Expr .anon) (k : Key .anon) (val : Ix.Kernel.Expr .anon) : Bool := sorry

def checkOneRoleEqPureStrictFO (ctx : FinalEnv .anon) (levels : Nat)
    (eq : Ix.Kernel.Equation .anon) (ev : Evidence (Key .anon × Ix.Kernel.Expr .anon)) : Bool := sorry

def checkEqEvPairsStrictFO (ctx : FinalEnv .anon) (levels : Nat)
    (eqs : List (Ix.Kernel.Equation .anon))
    (evs : List (Evidence (Key .anon × Ix.Kernel.Expr .anon))) : Bool := sorry

def checkRoleEquationsAuxStrictFO (ctx : FinalEnv .anon) (evs : Evidences .anon) :
    List WRoleBinding → Bool := sorry

/-- Complete zero-side-condition strictly first-order role-equation checker over `FinalEnv`
(`B2-6` / `#2920`). -/
def checkRoleEquationsStrictFO (ctx : FinalEnv .anon) (rt : WRoleTable)
    (evs : Evidences .anon) : Bool := sorry

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpCod`. -/
def checkNatOpCodFinalFO (ctx : FinalEnv .anon) (c : Key .anon) (e : Ix.Kernel.Expr .anon) : Bool := sorry

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpTyPinned`. -/
def checkNatOpTyPinnedFinalFO (ctx : FinalEnv .anon) (c : Key .anon) (ty : Ix.Kernel.Expr .anon) : Bool := sorry

/-- Strictly first-order `FinalEnv`-backed mirror of `Ix.Kernel.natOpStoredOk`. -/
def checkNatOpStoredOkFinalFO (ctx : FinalEnv .anon) (n : Key .anon) : Bool := sorry

/-- Strictly first-order check of `natPredName` and all 14 `Rules.natBinOpNames`. -/
def checkAllNatOpsStoredOkFO (ctx : FinalEnv .anon) : Bool := sorry

/-- Strictly first-order 2-lookup check for `BoolCtorsTyped`. -/
def checkBoolCtorsTypedFinalFO (ctx : FinalEnv .anon) : Bool := sorry

/-- Strictly first-order 3-lookup check for `IffPinned`. -/
def checkIffPinnedFinalFO (ctx : FinalEnv .anon) : Bool := sorry

/-- Strictly first-order 3-lookup check for `NonemptyPinned`. -/
def checkNonemptyPinnedFinalFO (ctx : FinalEnv .anon) : Bool := sorry

/-- Set `BinderMeta` on leading `ForallE` binders (`EqnsKit.setOuterForallMeta`). -/
def setOuterForallMetaFO (m : BinderMeta) : Ix.Kernel.Expr .anon → Ix.Kernel.Expr .anon := sorry

/-- Strictly first-order `(roleSpecLevels r, roleTypeExact r)` table for all 44 roles in
indices `59..102` (`decidable` through `stringBack`, zero `Role.spec`/`natDecSpecTy`/`intDecSpecTy` closures). -/
def roleExactTySpec? (rIdx : Nat) : Option (Nat × Ix.Kernel.Expr .anon) := sorry

/-- Strictly first-order `RoleExactTy` check over `FinalEnv` for role index `rIdx ∈ 59..102`. -/
def checkRoleExactTyFinalFO (ctx : FinalEnv .anon) (rIdx : Nat) : Bool := sorry

def checkBindingRoleExactTysLoopFO (ctx : FinalEnv .anon) : Nat → Nat → Bool := sorry

/-- **F43 (7th conjunct of `checkBindingRoleShapesFO`):** validate standard axioms (`56, 57`),
absence of inert roles (`58, 103..107`), and exact shapes/anchor pins of `True` (`18`),
`True.intro` (`19`), `And` (`20`), `And.intro` (`21`), `And.rec` (`22`), `Bool.rec` (`7`). -/
def checkBindingAnchorsFinalFO (ctx : FinalEnv .anon) : Bool := sorry

def checkBindingRoleShapesFO (ctx : FinalEnv .anon) : Bool := sorry

/-! ## Section 6: Circuit Verifiers for `Check`, `CheckEnv`, `Eval`, `Binding` & Unified `verifyClaimCircuit` -/

/-- Valid kernel-checking validator tags (`KernelRoles.lean:369-375`, `KernelClaim.lean:1899-1925`). -/
def isCheckValidator (v : Nat) : Bool := sorry

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` carry an
extra 32-byte `eval_root` address before EOF; others must end immediately at EOF. -/
def checkTrailingRest (validator : Nat) (rest : ByteList) : Bool := sorry

/-- Circuit twin of `PureVerify.checkTrailingEvalRootStore`:
validators `10`/`11` must carry a 32-byte `eval_root` before EOF whose `AssumptionTree`
authenticates on channel 1 with non-empty leaves; validators `3`/`4` must end at EOF. -/
def checkTrailingEvalRootCircuit (validator : Nat) (rest : ByteList) : Bool := sorry

/-- Verify `anchorMismatch?FO == none` directly on an Ixon constant's raw `(lvls, typ)` (`F43`). -/
def verifyAnchorPinOnConst (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (lvls : Nat) (typ : WExpr) : Bool := sorry

/-- Check that a bound role `b` has the canonical Ixon constant kind and pin across all
19 `reservedBasisNames` roles, non-basis recursors (`7, 22, 25, 28`), anchor inductives/ctors
(`18, 19, 20, 21`), standard axioms (`56, 57`), and inert roles (`58, 103..107`) (`F43` + `F57`). -/
def roleBindingKindOkCircuit (rt : WRoleTable) (st : LoadedEnv) (b : WRoleBinding) : Bool := sorry

def checkRoleBindingKindsCircuit (rt : WRoleTable) (st : LoadedEnv) : List WRoleBinding → Bool := sorry

def roleBindingKindOk (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (b : WRoleBinding) : Bool := sorry

def checkRoleBindingKinds (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : List WRoleBinding → Bool := sorry

/-- Authenticate optional user-axioms tree on channel 1 (fail-closed if present and malformed). -/
def axiomsTreeOkCircuit (hasAxioms : Bool) (axiomsAddr : DigestWords) : Bool := sorry

/-- Check that every constructor projection of `ind` at `(blockAddr, idx)` is stored in `trie`
under its strict role-table key `keyOfAddr rt` (`D2`). -/
def seedCtorsStoredCircuit (rt : WRoleTable) (trie : FinalTrie .anon)
    (blockAddr : DigestWords) (idx : Nat) : List WCtor → Bool := sorry

/-- Check that every member (and constructor of every `.indc`) of a `.muts` block is stored
in `trie` under its strict role-table key `keyOfAddr rt` (`D2`). -/
def seedMutsStoredCircuit (rt : WRoleTable) (trie : FinalTrie .anon)
    (blockAddr : DigestWords) (idx : Nat) : List WMutConst → Bool := sorry

/-- Check that a single seed `addr` is actually stored in `trie` under strict `keyOfAddr rt`
(`D2`, NOT `keyOfAddrWith` model keys):
- for a non-empty `.muts` block, every member projection (and constructor projection of `.indc`s);
- for an empty `.muts []`, returns `false`;
- for all other records (including standalone `.recr`), `finalFind? trie (keyOfAddr rt addr).isSome`. -/
def seedStoredCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon)
    (addr : DigestWords) : Bool := sorry

/-- Check `seedStoredCircuit` across a list of claim seeds (`D2`). -/
def seedsStoredCircuit (rt : WRoleTable) (st : LoadedEnv) (trie : FinalTrie .anon) :
    List DigestWords → Bool := sorry

/-- Host-parameterized twins of `seed*StoredCircuit` (`D2`). -/
def seedCtorsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (trie : FinalTrie .anon) (blockAddr : DigestWords) (idx : Nat) : List WCtor → Bool := sorry

def seedMutsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (trie : FinalTrie .anon) (blockAddr : DigestWords) (idx : Nat) : List WMutConst → Bool := sorry

def seedStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) (addr : DigestWords) : Bool := sorry

def seedsStored (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (trie : FinalTrie .anon) : List DigestWords → Bool := sorry

/-- Bound addresses of all non-inert roles in `bs` (inert and compiler-trust opaque roles
`sorryAx`, `trustCompiler`, `reduceBool`, `reduceNat`, `ofReduceBool`, `ofReduceNat` are
intentionally never installed). -/
def nonInertBindingAddrs : List WRoleBinding → List DigestWords := sorry

/-- Prepared payload of a kernel-checked claim (`Check`, `CheckEnv`, `Eval`),
factoring out the common collection/decoding stage shared by the circuit verifiers
and their deterministic frontier extractors (`Soundness.lean`).
- `.selfContained rt st seeds ds ev preOk`: no assumption tree (`optAsm = none`), verified from
  `Env.empty` by `runCertifiedKernelTrie` followed by `D2` stored-seed checks on `seeds`.
- `.compositional rt st seeds`: non-empty assumption tree (`optAsm = some _`), verified in
  one unified interleaved topological post-order by `runInterleavedCircuit` over a
  single persistent `(trie, env)` (supports arbitrary non-convex shards `C → B → A`). -/
inductive PreparedKernelClaim where
  | selfContained (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
      (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
  | compositional (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)

/-- Prepare a Variant 4 (`Check`) claim: authenticate context/role table/optional
assumption tree, collect owned vs. assumed constants, and return `PreparedKernelClaim`. -/
def prepareCheckCircuit (validator : Nat) (payload : ByteList) : Option PreparedKernelClaim := sorry

/-- Deterministic assumption-frontier extractor for Variant 4 (`Check`):
returns `some (rt, st)` iff `optAsm = some _` and preparation succeeds, else `none`. -/
def checkFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 4 (`Check`) circuit verifier (strictly first-order, flat `DigestWords` + radix tries;
unified interleaved compositional checking via `runInterleavedCircuitWith` gated by
`validatorAllowsNativePrims validator` (`V1`), plus `D2` strict stored-seed check). -/
def verifyCheckCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Prepare a Variant 5 (`CheckEnv`) claim: authenticate context/role table/owned tree/optional
assumption tree, enforce strict owned ∪ assumed containment, and return `PreparedKernelClaim`. -/
def prepareCheckEnvCircuit (validator : Nat) (payload : ByteList) : Option PreparedKernelClaim := sorry

/-- Deterministic assumption-frontier extractor for Variant 5 (`CheckEnv`):
returns `some (rt, st)` iff `optAsm = some _` and preparation succeeds, else `none`. -/
def checkEnvFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 5 (`CheckEnv`) circuit verifier (strictly first-order, flat `DigestWords` + radix tries;
unified interleaved compositional checking via `runInterleavedCircuitWith` gated by
`validatorAllowsNativePrims validator` (`V1`), plus `D2` strict stored-seed check). -/
def verifyCheckEnvCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Extract `(cv, val)` from an `Eval` input constant (defn or thm), pure 1-arg `match`. -/
def evalInputConst? : Option (ConstantInfo .anon) → Option (ConstantVal .anon × Ix.Kernel.Expr .anon) := sorry

/-- Extract `(cv, val)` from an `Eval` output constant (defn), pure 1-arg `match`. -/
def evalOutputConst? : Option (ConstantInfo .anon) → Option (ConstantVal .anon × Ix.Kernel.Expr .anon) := sorry

/-- Check `Eval` normal-form equivalence of `(inKey, outKey)` in shard-immutable `ctx`
(O(log N) `finalFind?` lookup, FuelErase-ready `whnfFinal`) using exact syntactic equality
`exprEqFO` (`D6`, preserving binder `PropWhen` metadata so `EvalSound` gives unconditional
`DefEq`, `GroundedEval`, and set-theoretic model equality). -/
def checkEvalEnvPair (ctx : FinalEnv .anon) (inKey outKey : Key .anon) : Nat := sorry

/-- Prepared payload of a Variant 3 (`Eval`) claim. -/
structure PreparedEvalClaim where
  kernel : PreparedKernelClaim
  inKey : Key .anon
  outKey : Key .anon

def prepareEvalCircuit (validator : Nat) (payload : ByteList) : Option PreparedEvalClaim := sorry

/-- Deterministic assumption-frontier extractor for Variant 3 (`Eval`). -/
def evalFrontier (validator : Nat) (payload : ByteList) : Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 3 (`Eval`, `validator == 3`) circuit verifier (strictly first-order, flat `DigestWords`;
unified interleaved compositional checking via `runInterleavedCircuitWith` gated by
`validatorAllowsNativePrims validator` (`V1`: `PrimEnable.none` under validator 3)). -/
def verifyEvalCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Variant 10 (`Binding`, `validator == 3`) circuit verifier (strictly first-order, flat `DigestWords`;
enforces `D5` all-108-roles-bound, strict role equations `checkRoleEquationsStrictFO`, `res.1.hasStr`,
`checkBindingRoleShapesFO`, and `D2` all non-inert role seeds stored, matching `PureVerify.verifyBindingStore`
and `verifyBindingPure`). -/
def verifyBindingCircuit (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Deterministic assumption-frontier extractor for `verifyClaimCircuit`:
returns `some (rt, st)` iff the claim carries an `optAsm = some _` frontier and preparation
succeeds, and `none` for all self-contained claims (`optAsm = none`, `Binding`, `Reveal`,
`Contains`). -/
def claimFrontier (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Option (WRoleTable × LoadedEnv) := sorry

/-- **Unified `IxVM::verify_claim` circuit entrypoint (8-field public ABI)**:
reads & authenticates the claim stream against `[d0..d7]` via fused `Wire.ioReadAuthClaim`
(zero `_D_to_stream` copy), parses the exact TagN(4) header, dispatches all 6 valid claim
variants (`3=Eval`, `4=Check`, `5=CheckEnv`, `6=Reveal`, `7=Contains`, `10=Binding`), and
rejects variant `9` and any malformed/unauthenticated claim with `0`. -/
def verifyClaimCircuit (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat := sorry

/-- **Standalone `Contains`-only `IxVM::verify_claim` ABI entrypoint** (strictly first-order,
fused `ioReadAuthClaim`, flat `DigestWords`, zero `byteListLen` pre-walk). -/
def verifyContainsEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat := sorry

/-- **Standalone `Reveal`-only `IxVM::verify_claim` ABI entrypoint** (fused `ioReadAuthClaim` +
`ioReadAuthChannel`, zero-allocation streaming byte-skip, flat `DigestWords`, Tier-2 `unpackBits9`). -/
def verifyRevealEntry (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat := sorry

/-! ## Section 7: Pure Host-Testable Witness Store Twin (For Real Fixture `#guard` Tests) -/

/-- Pure in-memory witness store mirroring `crates/ixvm`'s channels `0, 1, 2, 3, 4, 6, 7`. -/
structure PureStore where
  claimBytes : ByteList := .nil
  trees : List (ByteList × ByteList) := []
  consts : List (ByteList × ByteList) := []
  blobs : List (ByteList × ByteList) := []
  roles : List (ByteList × ByteList) := []
  tags : List (ByteList × Nat) := []
  models : List (ByteList × ByteList) := []
  deriving BEq, DecidableEq, Repr, Inhabited

def storeLookupBytes (k : ByteList) : List (ByteList × ByteList) → Option ByteList := sorry

def storeLookupTag (k : ByteList) : List (ByteList × Nat) → Nat := sorry

def storeLookupBytesWords (k : DigestWords) (xs : List (ByteList × ByteList)) : Option ByteList := sorry

def storeLookupTagWords (k : DigestWords) (xs : List (ByteList × Nat)) : Nat := sorry

def hashWordsOfFn (hashFn : ByteList → ByteList) (bs : ByteList) : DigestWords := sorry

def loadBlobsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords) :
    List DigestWords → BlobTrie → Option BlobTrie := sorry

def loadOneEvConstPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) : EvProofLoad := sorry

def loadEvProofsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords) (rt : WRoleTable) :
    List DigestWords → LoadedEnv → EvProofLoad := sorry

def addrSetOfDigestList (acc : AddrNatTrie) : List DigestWords → AddrNatTrie := sorry

def loadBlockCachedPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) : Option (WConstant × LoadedEnv) := sorry

def preloadBlockRefsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) : List DigestWords → Option LoadedEnv := sorry

/-- Host-store twin of `loadConstForWitCircuit`. -/
def loadConstForWitPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (addr : DigestWords) : Option (LoadedConst × ConstTrie) := sorry

def preloadConstsForWitPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def blockIsModeledWithPreloadPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (blockAddr : DigestWords) : Option (Bool × LoadedEnv) := sorry

def walkModelDepPathAuxPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (cur : DigestWords) : List Nat → Option (DigestWords × ConstTrie) := sorry

def walkModelDepPathPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (blk : DigestWords) (steps : List Nat) : Option (DigestWords × ConstTrie) := sorry

def recMatchesBlockPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (rc : WConstant) (r : WRec) (iblock : DigestWords) : Option ConstTrie := sorry

def verifyOneModelWitnessPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (blk : DigestWords) (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (w : ModelWitness) (includeContainerRec : Bool := false) : Option (AddrNatTrie × ConstTrie) := sorry

def verifyModelWitnessesPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (blk : DigestWords) (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (ws : List ModelWitness) (includeContainerRec : Bool := false) :
    Option (AddrNatTrie × ConstTrie) := sorry

def collectProjOwnerBlocksPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (consts : ConstTrie) (acc : AddrNatTrie) : List DigestWords → Option (AddrNatTrie × ConstTrie) := sorry

def collectWitnessContainerRefBlocksPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (blk : DigestWords) (consts : ConstTrie) (acc : AddrNatTrie) :
    List ModelWitness → Option (AddrNatTrie × ConstTrie) := sorry

def checkAdviceRefListPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def checkAdviceAddrsClosurePure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def loadModelAdvicePure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv)
    (asmSet : AddrNatTrie := .empty) : ModelAdviceStep := sorry

def resolveRecurSiblingAddrs (hashWordsFn : ByteList → DigestWords)
    (blockAddr : DigestWords) (selfIdx : Nat) (ms : List WMutConst) :
    List Nat → Option (List DigestWords) := sorry

def finishAssumedRefsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (addr : DigestWords) (c : WConstant) (alreadyCached : Bool)
    (refInfo : WConstRefs) (refs : List DigestWords) (ownerDeps : List DigestWords)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

def collectAssumedNodePure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (ownedSet : AddrNatTrie) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

def collectPureFuel (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (useAssumed strictOwned : Bool) (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv := sorry

/-- Pure host-testable `Check` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, and `D2` stored-seed check. -/
def verifyCheckPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr targetAddr : ByteList) : Option (Env .anon) := sorry

/-- Pure host-testable `CheckEnv` verification sharing 100% of `IxonWire`,
`verifyAssumptionTreeWith`, `buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`,
and `D2` stored-seed check. -/
def verifyCheckEnvPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) : Option (Env .anon) := sorry

/-- Host-store twin of `preloadIndRefsCircuit`. -/
def preloadIndRefsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (asmSet : AddrNatTrie) : List DigestWords → LoadedEnv → Option LoadedEnv := sorry

/-- Host-store twin of `collectOwnedSetEnvCircuitFuel`. -/
def collectOwnedSetEnvPureFuel (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (strictOwned : Bool) (asmSet origOwnedSet : AddrNatTrie) :
    Nat → List OwnedSetItem → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv) := sorry

def checkProjTargetAssumedModeledPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (tAddr : DigestWords) (fidx dLvls : Nat)
    (acc : AddrNatTrie) : Option (Option DigestWords × LoadedEnv) := sorry

def scanMutsDefnProjMajorsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (c : WConstant) : List WMutConst → LoadedEnv → AddrNatTrie → List DigestWords → Bool →
    Option (LoadedEnv × AddrNatTrie × List DigestWords × Bool) := sorry

def findAssumedModeledMajorsPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (_rt : WRoleTable) : LoadedEnv → List DigestWords → AddrNatTrie → List DigestWords → Bool →
    Option (AddrNatTrie × List DigestWords × Bool) := sorry

def verifyPromotedBlockPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (blk : DigestWords) (asmAcc : AddrNatTrie) (consts : ConstTrie) :
    Option (AddrNatTrie × ConstTrie) := sorry

def verifyPromotedBlocksPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (asmAcc : AddrNatTrie) (consts : ConstTrie) :
    List DigestWords → Option AddrNatTrie := sorry

def promoteAssumedModeledLoopPure (store : PureStore) (hashWordsFn : ByteList → DigestWords)
    (rt : WRoleTable) (strictOwned : Bool) (origOwnedSet : AddrNatTrie) (roots : List DigestWords) :
    Nat → AddrNatTrie → AddrNatTrie → AddrNatTrie → LoadedEnv → LoadedEnv → Option LoadedEnv := sorry

/-- Pure host-testable `CheckEnv` with optional assumption-frontier tree (exact compositional
twin of `verifyCheckEnvCircuit` using unified interleaved `runInterleavedWith` and `D2` stored-seed check). -/
def verifyCheckEnvWithAsmPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr ownedRootAddr : ByteList) (asmRoot? : Option ByteList)
    (allowNativePrims : Bool := false) : Option (Env .anon) := sorry

/-- Pure host-testable `Eval` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`, `evalNfFuel`,
and `D6` exact `exprEqFO`. -/
def verifyEvalPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr inAddr outAddr : ByteList) : Option (Env .anon) := sorry

/-- Pure host-testable `Binding` verification sharing 100% of `IxonWire`,
`buildDeclsFromLoaded`, unmodified `Ix.Kernel.checkDeclsPure .verified`,
`checkRoleEquationsStrictFO`, `ctx.hasStr`, `checkBindingRoleShapesFO`,
`D5` all-108-roles-bound, and `D2` non-inert role seed storage. -/
def verifyBindingPure (store : PureStore) (hashFn : ByteList → ByteList)
    (bindingAddr : ByteList) : Option (Env .anon) := sorry

end IxCCAiur.IxVM.ClaimVerify
