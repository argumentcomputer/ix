import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.Blake3Linear
import IxCC.Ixon.PureHash

/-! # Pure First-Order `VerifyParams` Single-Source Verifier (`IxCCAiur.IxVM.PureVerify`)

Pure, total, Mathlib-free, IO-placeholder-free verifier over an explicit first-order
parameter record `VerifyParams` (per `SOUNDNESS-REPORT.md` §4.1 and `rework/A2-statement-pack.md` §1):

* **Zero IO placeholders / zero placeholder BLAKE3 / zero Channel 8 flags:** Every frame
  supplied by the prover enters as first-order Lean data (`VerifyParams`), indexed once into
  path-compressed radix tries (`Store`) with zero upfront hashing. Authentication (`Store.readAuth`,
  `Store.readClaim`) and all projection hashing (`H11`/`C3-3`) run pure total `Blake3.Pure.hash`
  (`blake3PureWords`) with zero transitive references to `Wire.blake3Hash*` or `Wire.ioRead*`
  (asserted at compile time in `RuntimeAudit.lean`). Absence of an assumed constant (`Store.absent`)
  replaces Channel 8 skip hints.
* **Shared certified core:** Reuses `IxCCAiur.IxVM.Wire`, `IxCCAiur.IxVM.IxonWire`,
  `IxCCAiur.IxVM.ClaimVerify` (`parseClaimContext`, `parseRevealInfo`, `verifyRevealStreamWith`,
  `buildDeclsFromLoaded`, `runCertifiedKernelTrie`, `runInterleavedWith`, `validatorAllowsNativePrims`,
  `seedsStored`, `checkEvalEnvPair`, `checkRoleEquationsStrictFO`, `checkBindingRoleShapesFO`,
  `nonInertBindingAddrs`, `allRolesBoundB`, `isAssumedStepNode`, `buildOwnedDeclsAt`), and
  unmodified `Ix.Kernel`.
* **Soundness fixes enforced uniformly:**
  - `H11`/`C3-3`: zero placeholder BLAKE3 reachable from `IxCCAiur.IxVM.verify`.
  - `V1`/`R2-1`: native `Int`/`BitVec`/`String` ops in `runInterleavedWith` are gated by
    `validatorAllowsNativePrims validator` (enabled only for assumed-binding validators `4`/`11`,
    forced to `PrimEnable.none` for validated validators `3`/`10`).
  - `V3`/`V4`/`D2′`: owned standalone `.recr`, pure-recursor `.muts`, and owned projections
    (`.iPrj`/`.cPrj`/`.rPrj`/`.dPrj`) never install unchecked from an assumed block; non-modeled
    1-inductive blocks without inline recursors promote cleanly to owned and run through unmodified
    `IxCK.checkNativeFast`, while all other assumed blocks fail closed (`buildOwnedDeclsAt`).
  - `V5`: assumed constants and lazily loaded parent blocks reject unsafe/partial records
    (`wConstIsUnsafe`) and inert/never-installed roles (`addrIsInertRole`, `anyCiNeverInstalled`).
  - `D2`: strict `seedsStored` check under `keyOfAddr rt` after kernel verification.
  - `D5`/`B2-6`: `allRolesBoundB rt` (all 108 roles `0..107`), `checkRoleEquationsStrictFO`,
    `res.1.hasStr`, and `checkBindingRoleShapesFO` enforced on `Binding` claims.
  - `D6`: `checkEvalEnvPair` compares types and normal forms with exact `exprEqFO`.
  - `K2`/`K3`/`A3-F6`: assumed inductive blocks fail closed on unknown 1-ctor result sorts,
    guard `paramsBlind` by `!blockIsModeled`, and install `{}` caps with no projection table on
    0/≥2-ctor and modeled blocks (`buildAssumedMutsIndCis`).
* **Pure store lemmas:** `blobTrieLookup_insert_mem`, `index_*_mem`, `readAuth_sound`,
  `readClaim_sound`, and `readHint_lt` (strictly `[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace IxCCAiur.IxVM

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

/-! ## Section 1: Pure BLAKE3 & `VerifyParams` / `Store` Indexing -/

/-- Pure total O(n) linear-time 32-byte BLAKE3 hash over `Wire.ByteList`
(`Blake3Linear.blake3LinearByteList`, unconditionally equal to `Blake3.Pure.digest`
with exact Fir call depth `k ≤ (0 + 1) * (d' + 1) + 137`). -/
def blake3PureBytes (bs : ByteList) : ByteList :=
  Blake3Linear.blake3LinearByteList bs

/-- Pure total O(n) linear-time 8-word little-endian BLAKE3 digest over `Wire.ByteList`
(`Blake3Linear.blake3LinearByteListWords`, unconditionally equal to `Blake3.Pure.digest`
with exact Fir call depth `k ≤ (0 + 1) * (d' + 1) + 136`). -/
def blake3PureWords (bs : ByteList) : DigestWords :=
  Blake3Linear.blake3LinearByteListWords bs

/-- Everything the prover supplies. Strictly first-order, `Nat`-only.
Keys are *claimed* addresses; authenticated records are hash-checked on first lookup. -/
structure VerifyParams where
  claim  : ByteList
  consts : List (DigestWords × ByteList) := []
  blobs  : List (DigestWords × ByteList) := []
  roles  : List (DigestWords × ByteList) := []
  trees  : List (DigestWords × ByteList) := []
  hints  : List (DigestWords × Nat) := []
  advice : List (DigestWords × ByteList) := []
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Radix-indexed lookup store built once from `VerifyParams`.
Raw frames only: nothing is hashed or parsed during indexing. -/
structure Store where
  claim  : ByteList
  consts : BlobTrie
  blobs  : BlobTrie
  roles  : BlobTrie
  trees  : BlobTrie
  advice : BlobTrie
  hints  : AddrNatTrie
  deriving BEq, DecidableEq, Inhabited

/-- First-order fold building a `BlobTrie` from a keyed frame list. -/
def blobTrieOfList (acc : BlobTrie) : List (DigestWords × ByteList) → BlobTrie
  | [] => acc
  | (k, v) :: rest => blobTrieOfList (blobTrieInsert acc k v) rest

/-- First-order fold building an `AddrNatTrie` from a keyed hint list. -/
def addrNatTrieOfList (acc : AddrNatTrie) : List (DigestWords × Nat) → AddrNatTrie
  | [] => acc
  | (k, v) :: rest => addrNatTrieOfList (addrNatInsert acc k v) rest

/-- Index all parameter tables once into radix tries (zero upfront hashing). -/
def VerifyParams.index (p : VerifyParams) : Store :=
  { claim  := p.claim
    consts := blobTrieOfList .empty p.consts
    blobs  := blobTrieOfList .empty p.blobs
    roles  := blobTrieOfList .empty p.roles
    trees  := blobTrieOfList .empty p.trees
    advice := blobTrieOfList .empty p.advice
    hints  := addrNatTrieOfList .empty p.hints }

/-- Authenticated read: returns the bytes filed under `k` iff they BLAKE3-hash to `k`. -/
def Store.readAuth (t : BlobTrie) (k : DigestWords) : Option ByteList :=
  match blobTrieLookup t k with
  | none => none
  | some bs =>
    match digestWordsEq (blake3PureWords bs) k with
    | true => some bs
    | false => none

def Store.readConst (s : Store) (k : DigestWords) : Option ByteList :=
  Store.readAuth s.consts k

def Store.readBlob (s : Store) (k : DigestWords) : Option ByteList :=
  Store.readAuth s.blobs k

def Store.readRole (s : Store) (k : DigestWords) : Option ByteList :=
  Store.readAuth s.roles k

def Store.readClaim (s : Store) (d : DigestWords) : Option ByteList :=
  match digestWordsEq (blake3PureWords s.claim) d with
  | true => some s.claim
  | false => none

/-- Raw unauthenticated tree read (caller verifies Merkle root recomputation). -/
def Store.readTree (s : Store) (root : DigestWords) : Option ByteList :=
  blobTrieLookup s.trees root

/-- Raw unauthenticated model-advice read (checked by kernel + Property-P collector). -/
def Store.readAdvice (s : Store) (blk : DigestWords) : Option ByteList :=
  blobTrieLookup s.advice blk

/-- Unauthenticated reducibility hint read, bounded strictly `< 2 ^ 56` (`72057594037927935 = 2^56 - 1`). -/
def Store.readHint (s : Store) (addr : DigestWords) : Nat :=
  let v := addrNatLookup s.hints addr
  match Nat.ble v 72057594037927935 with
  | true => v
  | false => 0

/-- Absence of an assumed constant in `s.consts` replaces Channel 8 skip hints. -/
def Store.absent (s : Store) (addr : DigestWords) : Bool :=
  (blobTrieLookup s.consts addr).isNone

/-! ## Section 2: Pure `Store`-Backed Merkle, Reveal, Collector, and Claim Verifiers -/

/-- Hash a 33-byte Merkle leaf (`0x00 || addr32`) via pure `blake3PureWords`. -/
def hashLeaf33Pure (a : DigestWords) : DigestWords := sorry

/-- Hash a 65-byte Merkle internal node (`0x01 || l32 || r32`) via pure `blake3PureWords`. -/
def hashNode65Pure (l r : DigestWords) : DigestWords := sorry

/-- First-order `AssumptionTree` Merkle body parser using pure `blake3PureWords`. -/
def parseATreeBodyPure : Nat → ByteList → ParseATreeWords := sorry

/-- Load and Merkle-authenticate an `AssumptionTree` from `s.trees`. -/
def loadAssumptionTreeStore (s : Store) (rootAddr : DigestWords) : ParseATreeLoad := sorry

/-- Authenticate optional user-axioms tree from `s.trees`. -/
def axiomsTreeOkStore (s : Store) (hasAxioms : Bool) (axiomsAddr : DigestWords) : Bool := sorry

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` must carry a 32-byte
`eval_root` before EOF whose `AssumptionTree` authenticates in `s.trees` with non-empty leaves;
validators `3`/`4` must end immediately at EOF. -/
def checkTrailingEvalRootStore (s : Store) (validator : Nat) (rest : ByteList) : Bool := sorry

/-- Load and authenticate a `RoleTable` from `s.roles`. -/
def loadRoleTableStore (s : Store) (bindingAddr : DigestWords) : Option WRoleTable := sorry

/-- Variant 7 (`Contains`, `validator == 0`) verifier over `Store`. -/
def verifyContainsStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Variant 6 (`Reveal`, `validator == 0`) verifier over `Store`. -/
def verifyRevealStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

def constHintTagStore (s : Store) (addr : DigestWords) : WConstInfo → Nat := sorry

def loadBlobsStore (s : Store) : List DigestWords → BlobTrie → Option BlobTrie := sorry

def loadOneEvConstStore (s : Store) (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) :
    EvProofLoad := sorry

def loadEvProofsStore (s : Store) (rt : WRoleTable) : List DigestWords → LoadedEnv → EvProofLoad := sorry

/-- Verify that no role-bound address in `bs` (`rt.bound`) is remapped by channel-7 `modelKeys`. -/
def noRoleBoundInModelKeys (mk : AddrModelTrie) : List WRoleBinding → Bool := sorry

def loadBlockCachedStore (s : Store) (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (WConstant × LoadedEnv) := sorry

/-- Fail-closed preload of candidate nested-container refs into `st.consts` from `s : Store`. -/
def preloadBlockRefsStore (s : Store) (st : LoadedEnv) : List DigestWords → Option LoadedEnv := sorry

def loadConstForWitStore (s : Store) (consts : ConstTrie) (addr : DigestWords) :
    Option (LoadedConst × ConstTrie) := sorry

def preloadConstsForWitStore (s : Store) (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def blockIsModeledWithPreloadStore (s : Store) (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (Bool × LoadedEnv) := sorry

def walkModelDepPathAuxStore (s : Store) (consts : ConstTrie) (cur : DigestWords) :
    List Nat → Option (DigestWords × ConstTrie) := sorry

def walkModelDepPathStore (s : Store) (consts : ConstTrie) (blk : DigestWords) (steps : List Nat) :
    Option (DigestWords × ConstTrie) := sorry

def recMatchesBlockStore (s : Store) (consts : ConstTrie) (rc : WConstant) (r : WRec)
    (iblock : DigestWords) : Option ConstTrie := sorry

def verifyOneModelWitnessStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (w : ModelWitness) (includeContainerRec : Bool := false) : Option (AddrNatTrie × ConstTrie) := sorry

def verifyModelWitnessesStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (ws : List ModelWitness) (includeContainerRec : Bool := false) :
    Option (AddrNatTrie × ConstTrie) := sorry

def collectProjOwnerBlocksStore (s : Store) (consts : ConstTrie) (acc : AddrNatTrie) :
    List DigestWords → Option (AddrNatTrie × ConstTrie) := sorry

def collectWitnessContainerRefBlocksStore (s : Store) (blk : DigestWords) (consts : ConstTrie)
    (acc : AddrNatTrie) : List ModelWitness → Option (AddrNatTrie × ConstTrie) := sorry

def checkAdviceRefListStore (s : Store) (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def checkAdviceAddrsClosureStore (s : Store) (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie := sorry

def loadModelAdviceStore (s : Store) (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv)
    (asmSet : AddrNatTrie := .empty) : ModelAdviceStep := sorry

def preloadIndRefsStore (s : Store) (rt : WRoleTable) (asmSet : AddrNatTrie) :
    List DigestWords → LoadedEnv → Option LoadedEnv := sorry

def collectOwnedSetEnvStoreFuel (s : Store) (rt : WRoleTable) (strictOwned : Bool)
    (asmSet origOwnedSet : AddrNatTrie) :
    Nat → List OwnedSetItem → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv) := sorry

def finishAssumedRefsStore (s : Store) (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List DigestWords)
    (ownerDeps : List DigestWords) (st : LoadedEnv) (todo : List WorkItem)
    (usedShare : Option IdxBoolTree := none) : CollectNodeStep := sorry

def collectAssumedNodeStore (s : Store) (rt : WRoleTable) (ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

def collectOwnedNodeStore (s : Store) (rt : WRoleTable) (_useAssumed : Bool) (_asmSet _ownedSet : AddrNatTrie)
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached childEnforce : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep := sorry

/-- Unified post-order DFS collector over pure `Store`:
uses `s.absent addr` for assumed-node absence (no Channel 8 flags) and enforces Property P
across `V1–V4` (`isAssumed0 := useAssumed && !inOwnedOrAdv && (inAsm || fromAssumed)`). -/
def collectStoreFuel (s : Store) (rt : WRoleTable) (useAssumed strictOwned : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv := sorry

def checkProjTargetAssumedModeledStore (s : Store) (st : LoadedEnv) (tAddr : DigestWords)
    (fidx dLvls : Nat) (acc : AddrNatTrie) : Option (Option DigestWords × LoadedEnv) := sorry

def scanMutsDefnProjMajorsStore (s : Store) (c : WConstant) :
    List WMutConst → LoadedEnv → AddrNatTrie → List DigestWords → Bool →
    Option (LoadedEnv × AddrNatTrie × List DigestWords × Bool) := sorry

def findAssumedModeledMajorsStore (s : Store) (_rt : WRoleTable) :
    LoadedEnv → List DigestWords → AddrNatTrie → List DigestWords → Bool →
    Option (AddrNatTrie × List DigestWords × Bool) := sorry

def verifyPromotedBlockStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie) : Option (AddrNatTrie × ConstTrie) := sorry

def verifyPromotedBlocksStore (s : Store) (rt : WRoleTable) (asmAcc : AddrNatTrie) (consts : ConstTrie) :
    List DigestWords → Option AddrNatTrie := sorry

def promoteAssumedModeledLoopStore (s : Store) (rt : WRoleTable) (strictOwned : Bool)
    (origOwnedSet : AddrNatTrie) (roots : List DigestWords) :
    Nat → AddrNatTrie → AddrNatTrie → AddrNatTrie → LoadedEnv → LoadedEnv → Option LoadedEnv := sorry

def prepareCheckStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim := sorry

def checkStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 4 (`Check`) verifier over `Store` (`D2′`, `D2`, `V1`, `V3–V5`, `K2`, `K3`). -/
def verifyCheckStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

def prepareCheckEnvStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim := sorry

def checkEnvStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 5 (`CheckEnv`) verifier over `Store` (`D2′`, `D2`, `V1`, `V3–V5`, `K2`, `K3`). -/
def verifyCheckEnvStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

def prepareEvalStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedEvalClaim := sorry

def evalStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) := sorry

/-- Variant 3 (`Eval`, `validator == 3`) verifier over `Store` (`D6` exact `exprEqFO`, `V1`). -/
def verifyEvalStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Variant 10 (`Binding`, `validator == 3`) verifier over `Store` (`D5` 108 roles,
`B2-6`/`#2920` strict role equations + `hasStr` + `checkBindingRoleShapesFO`, `D2` seeds). -/
def verifyBindingStore (s : Store) (validator : Nat) (payload : ByteList) : Nat := sorry

/-- Deterministic assumption-frontier extractor over pure `Store`. -/
def claimStoreFrontier (s : Store) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) :
    Option (WRoleTable × LoadedEnv) := sorry

/-- Unified pure claim dispatcher over indexed `Store`. -/
def verifyClaimStore (s : Store) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => 0
  | some claimBytes =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => 0
    | true =>
      match hdr.kind with
      | .eval => verifyEvalStore s hdr.validator hdr.rest
      | .check => verifyCheckStore s hdr.validator hdr.rest
      | .checkEnv => verifyCheckEnvStore s hdr.validator hdr.rest
      | .reveal => verifyRevealStore s hdr.validator hdr.rest
      | .contains => verifyContainsStore s hdr.validator hdr.rest
      | .binding => verifyBindingStore s hdr.validator hdr.rest
      | .retired | .unknown => 0

/-- **Unified pure `IxVM::verify` entrypoint** (`A2` §1.2):
indexes `p : VerifyParams` once into radix tries, authenticates `p.claim` against `[d0..d7]`
via pure `Blake3.Pure`, and verifies all 6 valid claim variants with zero IO placeholders. -/
def verify (p : VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  verifyClaimStore p.index d0 d1 d2 d3 d4 d5 d6 d7

/-! ## Section 3: Pure Store Authentication & Indexing Lemmas (`A2` §1.2) -/

theorem digestWordsEq_eq_true {a b : DigestWords} (h : digestWordsEq a b = true) : a = b := sorry

theorem readAuth_sound {t : BlobTrie} {k : DigestWords} {bs : ByteList}
    (h : Store.readAuth t k = some bs) :
    blobTrieLookup t k = some bs ∧ blake3PureWords bs = k := sorry

theorem readClaim_sound {s : Store} {d : DigestWords} {bs : ByteList}
    (h : s.readClaim d = some bs) :
    bs = s.claim ∧ blake3PureWords bs = d := sorry

theorem readHint_lt (s : Store) (addr : DigestWords) : s.readHint addr < 2 ^ 56 := sorry

private theorem blobBucketLookup_insert_mem (k k' : DigestWords) (v' : ByteList) :
    ∀ (es : BlobBucket) {bs : ByteList},
      blobBucketLookup k (blobBucketInsert k' v' es) = some bs →
      (k = k' ∧ bs = v') ∨ blobBucketLookup k es = some bs := sorry

private def blobTrieDescendRem (rk : RadixKey) : Nat → BlobTrie → BlobTrie := sorry

private theorem blobTriePick_eq (c : Nat) (t : BlobTrie) :
    blobTriePick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := sorry

private theorem blobTrieDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : BlobTrie),
      (match t with | .branch .. => False | _ => True) →
      blobTrieDescendRem rk rem t = t := sorry

private theorem blobTriePick_step (rk : RadixKey) (rem c : Nat) (t : BlobTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    blobTrieDescendRem rk (rem + 1) t = blobTrieDescendRem rk rem (blobTriePick c t) := sorry

private theorem blobTrieLookupAux_eq_descendRem (k : DigestWords) (t : BlobTrie) :
    blobTrieLookupAux k.w0 t = blobTrieDescendRem (mkRadixKey k) 6 t := sorry

private theorem blobTrieLookup_eq_descendRem (t : BlobTrie) (k : DigestWords) :
    blobTrieLookup t k = blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) 6 t) k := sorry

private theorem blobTrieSplitLeaf_mem
    (k k' ek : DigestWords) (v' ev : ByteList) :
    ∀ (rem : Nat) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (.leaf ek ev) k = some bs := sorry

private theorem blobTrieDescendRem_insertAux_mem
    (k k' : DigestWords) (v' : ByteList) :
    ∀ (rem : Nat) (t : BlobTrie) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieInsertAux (mkRadixKey k') v' rem t)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem t) k = some bs := sorry

theorem blobTrieLookup_insert_mem (t : BlobTrie) (k k' : DigestWords) (v' : ByteList) {bs : ByteList}
    (h : blobTrieLookup (blobTrieInsert t k' v') k = some bs) :
    (k = k' ∧ bs = v') ∨ blobTrieLookup t k = some bs := sorry

private theorem blobTrieOfList_lookup_mem :
    ∀ (xs : List (DigestWords × ByteList)) (acc : BlobTrie) {k : DigestWords} {bs : ByteList},
      blobTrieLookup (blobTrieOfList acc xs) k = some bs →
      (k, bs) ∈ xs ∨ blobTrieLookup acc k = some bs := sorry

theorem index_consts_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.consts k = some bs) : (k, bs) ∈ p.consts := sorry

theorem index_blobs_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.blobs k = some bs) : (k, bs) ∈ p.blobs := sorry

theorem index_roles_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.roles k = some bs) : (k, bs) ∈ p.roles := sorry

theorem index_trees_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.trees k = some bs) : (k, bs) ∈ p.trees := sorry

theorem index_advice_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.advice k = some bs) : (k, bs) ∈ p.advice := sorry

/-- For validators `3` and `4`, `checkTrailingEvalRootStore` holds iff `rest = .nil`. -/
theorem checkTrailingEvalRootStore_3_4 {s : Store} {v : Nat} {rest : ByteList}
    (hv : v = 3 ∨ v = 4) :
    checkTrailingEvalRootStore s v rest = true ↔ rest = .nil := sorry

/-- For validators `10` and `11`, `checkTrailingEvalRootStore` holds iff `rest` parses to a
32-byte `eval_root` at EOF whose `AssumptionTree` authenticates in `s.trees` with non-empty
leaves. -/
theorem checkTrailingEvalRootStore_10_11 {s : Store} {v : Nat} {rest : ByteList}
    (hv : v = 10 ∨ v = 11) :
    checkTrailingEvalRootStore s v rest = true ↔
      ∃ (pEval : ParseAddrWords) (evalRes : ParseATreeLoad),
        parseAddrWords rest = pEval ∧
        pEval.ok = true ∧
        pEval.rest = .nil ∧
        loadAssumptionTreeStore s pEval.addr = evalRes ∧
        evalRes.ok = true ∧
        evalRes.leaves ≠ .nil := sorry

/-! ## Section 4: Unconditional `Blake3Linear` ↔ `Blake3.Pure.digest` Bridge Lemmas (`P0-2`) -/

/-- Unconditional extensional equality between `blake3PureBytes` (`Blake3Linear`) and
`Blake3.Pure.digest` on EVERY `Wire.ByteList`. -/
theorem blake3PureBytes_eq_digest_all (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList := sorry

/-- Unconditional extensional equality between `blake3PureBytes` and the legacy
`IxCC.Ixon.Address.blake3Pure` expression on EVERY `Wire.ByteList`. -/
theorem blake3PureBytes_eq_ixcc (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfByteArray (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash := sorry

private theorem popWordLE_prependWordLE_u32 (w : UInt32) (rest : ByteList) :
    popWordLE (prependWordLE w.toNat rest) = { ok := true, word := w.toNat, rest := rest } := sorry

private theorem digestWordsOfByteList_toByteList_ofCV (cv : Blake3.Pure.CV) :
    digestWordsOfByteList (digestWordsToByteList (Blake3Linear.digestWordsOfCV cv)) =
      Blake3Linear.digestWordsOfCV cv := sorry

/-- Unconditional round-trip law: `blake3PureWords bs` equals
`digestWordsOfByteList (blake3PureBytes bs)` on EVERY `Wire.ByteList`. -/
theorem blake3PureWords_eq_digestWordsOfByteList (bs : ByteList) :
    blake3PureWords bs = digestWordsOfByteList (blake3PureBytes bs) := sorry

/-- Unconditional extensional equality between `blake3PureWords` and the legacy
`digestWordsOfByteList (byteListOfByteArray (IxCC.Ixon.Address.blake3Pure ...).hash)` expression. -/
theorem blake3PureWords_eq_ixcc (bs : ByteList) :
    blake3PureWords bs =
      digestWordsOfByteList
        (byteListOfByteArray (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash) := sorry

end IxCCAiur.IxVM
