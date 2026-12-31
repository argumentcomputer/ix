import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.Blake3Linear
import IxCCAiur.IxVM.B2M16Linear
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
    (`.iPrj`/`.cPrj`/`.rPrj`/`.dPrj`) never install unchecked from an assumed block; assumed
    inductive blocks without inline recursors promote cleanly to owned and run through unmodified
    `IxCK.checkBlockFast`, while all other assumed blocks fail closed (`buildOwnedDeclsAt`).
  - `V5`: assumed constants and lazily loaded parent blocks reject unsafe/partial records
    (`wConstIsUnsafe`) and inert/never-installed roles (`addrIsInertRole`, `anyCiNeverInstalled`).
  - `D2`: strict `seedsStored` check under `keyOfAddr rt` after kernel verification.
  - `D5`/`B2-6`: `allRolesBoundB rt` (all 108 roles `0..107`), `checkRoleEquationsStrictFO`,
    `res.1.hasStr`, and `checkBindingRoleShapesFO` enforced on `Binding` claims.
  - `D6`: `checkEvalEnvPair` compares types and normal forms with exact `exprEqFO`.
  - `K2`/`K3`/`A3-F6`: assumed inductive blocks fail closed on unknown 1-ctor result sorts,
    enforce Gate G1 wire pins (`isUnsafe`, `params`, `lvls`, `cidx`), and populate uniform
    `IndCaps` (`all`, `nparams`, `ctors`, `eta`, `unitlike`, `ruleK`, `sortZ`) + `ProjTable`
    matching unmodified `IxCK.checkBlockFast` bit-for-bit (`buildAssumedMutsIndCis`).
* **Pure store lemmas:** `blobTrieLookup_insert_mem`, `index_*_mem`, `readAuth_sound`,
  `readClaim_sound`, and `readHint_lt` (strictly `[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace IxCCAiur.IxVM

open Ix.Kernel
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

/-! ## Section 1: Pure `B2M16` (Native 64 B) & `VerifyParams` / `Store` Indexing -/

/-- Legacy v0.5 32-byte BLAKE3 hash (retained ONLY for legacy compiler-binding proofs;
strictly unreachable from `IxCCAiur.IxVM.verify`, enforced by `RuntimeAudit.lean`). -/
def blake3PureBytes (bs : ByteList) : ByteList :=
  Blake3Linear.blake3LinearByteList bs

/-- Legacy v0.5 8-word BLAKE3 digest (retained ONLY for legacy compiler-binding proofs;
strictly unreachable from `IxCCAiur.IxVM.verify`, enforced by `RuntimeAudit.lean`). -/
def blake3PureWords (bs : ByteList) : DigestWords :=
  Blake3Linear.blake3LinearByteListWords bs

/-- Legacy v0.5 33-byte Merkle leaf hash (retained ONLY for legacy compiler-binding proofs;
strictly unreachable from `IxCCAiur.IxVM.verify`, enforced by `RuntimeAudit.lean`). -/
def hashLeaf33Pure (a : DigestWords) : DigestWords :=
  blake3PureWords (.cons 0 (digestWordsToByteList a))

/-- Legacy v0.5 65-byte Merkle node hash (retained ONLY for legacy compiler-binding proofs;
strictly unreachable from `IxCCAiur.IxVM.verify`, enforced by `RuntimeAudit.lean`). -/
def hashNode65Pure (l r : DigestWords) : DigestWords :=
  blake3PureWords (.cons 1 (prependDigestWords l (digestWordsToByteList r)))

/-- Split a 64-byte `B2M16Linear.Digest64Words` (8 × `u64`) into `Wire.Addr64` (16 × `u32 < 2^32`).
Using explicit `Nat.mod _ two32` keeps every output word `< 2^32 < 2^56`, localizing `BigNat`
strictly inside `B2M16Linear`. -/
def addr64OfDigest64Words (d : B2M16Linear.Digest64Words) : Addr64 :=
  { lo := {
      w0 := Nat.mod d.w0 two32, w1 := Nat.mod (Nat.div d.w0 two32) two32,
      w2 := Nat.mod d.w1 two32, w3 := Nat.mod (Nat.div d.w1 two32) two32,
      w4 := Nat.mod d.w2 two32, w5 := Nat.mod (Nat.div d.w2 two32) two32,
      w6 := Nat.mod d.w3 two32, w7 := Nat.mod (Nat.div d.w3 two32) two32 }
    hi := {
      w0 := Nat.mod d.w4 two32, w1 := Nat.mod (Nat.div d.w4 two32) two32,
      w2 := Nat.mod d.w5 two32, w3 := Nat.mod (Nat.div d.w5 two32) two32,
      w4 := Nat.mod d.w6 two32, w5 := Nat.mod (Nat.div d.w6 two32) two32,
      w6 := Nat.mod d.w7 two32, w7 := Nat.mod (Nat.div d.w7 two32) two32 } }

/-- Pure total O(n) linear-time 64-byte `B2M16` hash over `Wire.ByteList`
(`B2M16Linear.b2m16LinearByteList`, unconditionally equal to `Address.b2m16Pure`). -/
def b2m16PureBytes (bs : ByteList) : ByteList :=
  B2M16Linear.b2m16LinearByteList bs

/-- Pure total O(n) linear-time 64-byte `B2M16` `Addr64` digest over `Wire.ByteList`
(`B2M16Linear.b2m16LinearByteListAddr64`, pure 32-bit `< 2^32 < 2^56` engine, unconditionally
equal to `Address.b2m16Pure` with zero `BigNat` vars/fields). -/
def b2m16PureAddr64 (bs : ByteList) : Addr64 :=
  B2M16Linear.b2m16LinearByteListAddr64 bs

theorem b2m16PureAddr64_eq_words (bs : ByteList) :
    b2m16PureAddr64 bs = addr64OfDigest64Words (B2M16Linear.b2m16LinearByteListWords bs) := by
  unfold b2m16PureAddr64 addr64OfDigest64Words two32
  exact B2M16Linear.b2m16LinearByteListAddr64_eq bs

/-- Everything the prover supplies. Strictly first-order, `Nat`-only.
Keys are *claimed* 8-word `B2M16[..32]` prefixes (`DigestWords`, matching `VerifyParams` ABI
and `crates/ixvm/src/params.rs:pack_digest_words`); authenticated records are full 64-byte
`B2M16` hash-checked on first lookup (`Store.readAuth`).
`advice` is a retired channel-7 ABI slot ignored unconditionally by `VerifyParams.index`. -/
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
  consts : KeyBlobTrie
  blobs  : KeyBlobTrie
  roles  : KeyBlobTrie
  trees  : KeyBlobTrie
  hints  : KeyNatTrie
  deriving BEq, DecidableEq, Inhabited

/-- First-order fold building a `KeyBlobTrie` from a keyed frame list. -/
def keyBlobTrieOfList (acc : KeyBlobTrie) : List (DigestWords × ByteList) → KeyBlobTrie
  | [] => acc
  | (k, v) :: rest => keyBlobTrieOfList (keyBlobTrieInsert acc k v) rest

/-- First-order fold building a `KeyNatTrie` from a keyed hint list. -/
def keyNatTrieOfList (acc : KeyNatTrie) : List (DigestWords × Nat) → KeyNatTrie
  | [] => acc
  | (k, v) :: rest => keyNatTrieOfList (keyNatInsert acc k v) rest

/-- Index all parameter tables once into radix tries (zero upfront hashing).
Retired channel-7 `p.advice` is ignored unconditionally. -/
def VerifyParams.index (p : VerifyParams) : Store :=
  { claim  := p.claim
    consts := keyBlobTrieOfList .empty p.consts
    blobs  := keyBlobTrieOfList .empty p.blobs
    roles  := keyBlobTrieOfList .empty p.roles
    trees  := keyBlobTrieOfList .empty p.trees
    hints  := keyNatTrieOfList .empty p.hints }

/-- Authenticated read: looks up `k.lo` (`B2M16[..32]`) and returns the bytes iff their full
64-byte `B2M16` digest equals `k`. -/
def Store.readAuth (t : KeyBlobTrie) (k : Addr64) : Option ByteList :=
  match keyBlobTrieLookup t k.lo with
  | none => none
  | some bs =>
    match addr64Eq (b2m16PureAddr64 bs) k with
    | true => some bs
    | false => none

def Store.readConst (s : Store) (k : Addr64) : Option ByteList :=
  Store.readAuth s.consts k

def Store.readBlob (s : Store) (k : Addr64) : Option ByteList :=
  Store.readAuth s.blobs k

def Store.readRole (s : Store) (k : Addr64) : Option ByteList :=
  Store.readAuth s.roles k

/-- Claim authentication against the full 16-word (64-byte) public `B2M16` claim digest `d`. -/
def Store.readClaim (s : Store) (d : Addr64) : Option ByteList :=
  match addr64Eq (b2m16PureAddr64 s.claim) d with
  | true => some s.claim
  | false => none

/-- Raw unauthenticated tree read (caller verifies full 64-byte `B2M16` Merkle root recomputation). -/
def Store.readTree (s : Store) (root : Addr64) : Option ByteList :=
  keyBlobTrieLookup s.trees root.lo

/-- Unauthenticated reducibility hint read, bounded strictly `< 2 ^ 56` (`72057594037927935 = 2^56 - 1`). -/
def Store.readHint (s : Store) (addr : Addr64) : Nat :=
  let v := keyNatLookup s.hints addr.lo
  match Nat.ble v 72057594037927935 with
  | true => v
  | false => 0

/-- Absence of an assumed constant in `s.consts` replaces Channel 8 skip hints. -/
def Store.absent (s : Store) (addr : Addr64) : Bool :=
  (keyBlobTrieLookup s.consts addr.lo).isNone

/-! ## Section 2: Pure `Store`-Backed 64-Byte `B2M16` Merkle, Reveal, Collector, and Claim Verifiers -/

/-- Hash a 65-byte Merkle leaf (`0x00 || addr64`) via pure 64-byte `b2m16PureAddr64`. -/
def hashLeaf65Pure (a : Addr64) : Addr64 :=
  b2m16PureAddr64 (.cons 0 (addr64ToByteList a))

/-- Hash a 129-byte Merkle internal node (`0x01 || l64 || r64`) via pure 64-byte `b2m16PureAddr64`. -/
def hashNode129Pure (l r : Addr64) : Addr64 :=
  b2m16PureAddr64 (.cons 1 (prependAddr64 l (addr64ToByteList r)))

/-- First-order `AssumptionTree` Merkle body parser using pure 64-byte `b2m16PureAddr64`. -/
def parseATreeBodyPure : Nat → ByteList → ParseATreeWords
  | 0, s => { ok := false, rootHash := zeroAddr64, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let fail : ParseATreeWords := { ok := false, rootHash := zeroAddr64, leaves := .nil, rest := s }
    match s with
    | .nil => fail
    | .cons tag rest =>
      match Nat.beq tag 0 with
      | true =>
        let pA := parseAddr64 rest
        match pA.ok with
        | false => fail
        | true =>
          let h := hashLeaf65Pure pA.addr
          { ok := true, rootHash := h, leaves := .cons pA.addr .nil, rest := pA.rest }
      | false =>
        match Nat.beq tag 1 with
        | true => { ok := true, rootHash := zeroAddr64, leaves := .nil, rest := rest }
        | false =>
          match Nat.beq tag 2 with
          | false => fail
          | true =>
            let pL := parseATreeBodyPure fuel rest
            match pL.ok with
            | false => fail
            | true =>
              let pR := parseATreeBodyPure fuel pL.rest
              match pR.ok with
              | false => fail
              | true =>
                let h := hashNode129Pure pL.rootHash pR.rootHash
                { ok := true, rootHash := h,
                  leaves := addr64ListAppend pL.leaves pR.leaves, rest := pR.rest }

/-- Load and Merkle-authenticate an `AssumptionTree` from `s.trees` (full 64-byte `B2M16` root). -/
def loadAssumptionTreeStore (s : Store) (rootAddr : Addr64) : ParseATreeLoad :=
  match s.readTree rootAddr with
  | none => { ok := false, leaves := .nil }
  | some rawBytes =>
    match rawBytes with
    | .nil => { ok := false, leaves := .nil }
    | .cons tag rest =>
      match Nat.beq tag 226 with
      | false => { ok := false, leaves := .nil }
      | true =>
        let p := parseATreeBodyPure wireParseFuel rest
        match p.ok with
        | false => { ok := false, leaves := .nil }
        | true =>
          match p.rest with
          | .cons _ _ => { ok := false, leaves := .nil }
          | .nil =>
            match addr64Eq p.rootHash rootAddr with
            | true => { ok := true, leaves := p.leaves }
            | false => { ok := false, leaves := .nil }

/-- Authenticate optional user-axioms tree from `s.trees`. -/
def axiomsTreeOkStore (s : Store) (hasAxioms : Bool) (axiomsAddr : Addr64) : Bool :=
  match hasAxioms with
  | false => true
  | true => (loadAssumptionTreeStore s axiomsAddr).ok

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` must carry a 64-byte
`eval_root` before EOF whose `AssumptionTree` authenticates in `s.trees` with non-empty leaves;
validators `3`/`4` must end immediately at EOF. -/
def checkTrailingEvalRootStore (s : Store) (validator : Nat) (rest : ByteList) : Bool :=
  match Nat.beq validator 10 || Nat.beq validator 11 with
  | true =>
    let pEval := parseAddr64 rest
    match pEval.ok with
    | false => false
    | true =>
      match pEval.rest with
      | .cons _ _ => false
      | .nil =>
        let evalRes := loadAssumptionTreeStore s pEval.addr
        match evalRes.ok with
        | false => false
        | true =>
          match evalRes.leaves with
          | .nil => false
          | .cons _ _ => true
  | false =>
    match rest with
    | .nil => true
    | .cons _ _ => false

/-- Load and authenticate a `RoleTable` from `s.roles`. -/
def loadRoleTableStore (s : Store) (bindingAddr : Addr64) : Option WRoleTable :=
  match s.readRole bindingAddr with
  | none => none
  | some bs =>
    match parseWRoleTableExact bs with
    | none => none
    | some rt =>
      match checkWRoleTable rt with
      | true => some rt
      | false => none

/-- Variant 7 (`Contains`, `validator == 0`) verifier over `Store`. -/
def verifyContainsStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pTree := parseAddr64 payload
    match pTree.ok with
    | false => 0
    | true =>
      let pTarget := parseAddr64 pTree.rest
      match pTarget.ok with
      | false => 0
      | true =>
        match pTarget.rest with
        | .cons _ _ => 0
        | .nil =>
          let tRes := loadAssumptionTreeStore s pTree.addr
          match tRes.ok with
          | false => 0
          | true =>
            match addr64InList pTarget.addr tRes.leaves with
            | true => 1
            | false => 0

/-- Variant 6 (`Reveal`, `validator == 0`) verifier over `Store`. -/
def verifyRevealStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pComm := parseAddr64 payload
    match pComm.ok with
    | false => 0
    | true =>
      let pInfo := parseRevealInfo pComm.rest
      match pInfo.ok with
      | false => 0
      | true =>
        let pBind := parseOptAddr64 pInfo.rest
        match pBind.ok with
        | false => 0
        | true =>
          match pBind.rest with
          | .cons _ _ => 0
          | .nil =>
            match s.readConst pComm.addr with
            | none => 0
            | some cBytes =>
              match verifyRevealStreamWith b2m16PureAddr64 cBytes pInfo.val pBind.hasAddr pBind.addr with
              | true => 1
              | false => 0

def constHintTagStore (s : Store) (addr : Addr64) : WConstInfo → Nat
  | .defn d =>
    match d.kind with
    | .defn => s.readHint addr
    | .opaq => 0
    | .thm => 0
  | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => 0

def loadBlobsStore (s : Store) : List Addr64 → BlobTrie → Option BlobTrie
  | [], acc => some acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsStore s rest acc
    | none =>
      match s.readBlob a with
      | none => none
      | some bs => loadBlobsStore s rest (blobTrieInsert acc a bs)

def loadOneEvConstStore (s : Store) (rt : WRoleTable) (addr : Addr64) (st : LoadedEnv) :
    EvProofLoad :=
  let loadedOpt : Option (ParsedWConst × Bool) :=
    match constTrieLookup st.consts addr with
    | some existing =>
      some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
    | none =>
      match s.readConst addr with
      | none => none
      | some cBytes =>
        match parseWConstantWithRefs cBytes with
        | none => none
        | some pc => some (pc, false)
  match loadedOpt with
  | none => { ok := false, st := st, childDeps := [] }
  | some (pc, alreadyCached) =>
    let c := pc.c
    match wConstIsUnsafe c with
    | true => { ok := false, st := st, childDeps := [] }
    | false =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfWConst c
      let refsTree := buildIdxDigestTree c.refs
      match resolveRefAddrsTree refsTree refInfo.constRefs with
      | none => { ok := false, st := st, childDeps := [] }
      | some cDeps =>
        match resolveRefAddrsTree refsTree refInfo.blobRefs with
        | none => { ok := false, st := st, childDeps := [] }
        | some bDeps =>
          match loadBlobsStore s bDeps st.blobs with
          | none => { ok := false, st := st, childDeps := [] }
          | some blobs' =>
            let st1 : LoadedEnv :=
              match alreadyCached with
              | true => { st with blobs := blobs' }
              | false =>
                let hintTag := constHintTagStore s addr c.info
                recordLoadedConst
                  { addr, c, hintTag, usedRefs := refInfo, refsExact := true }
                  { st with blobs := blobs' }
            let litDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let baseDeps := listAppendAddr64 cDeps litDeps
            match c.info with
            | .dPrj _ blk =>
              let blkOpt : Option (ParsedWConst × Bool) :=
                match constTrieLookup st1.consts blk with
                | some existing =>
                  some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
                | none =>
                  match s.readConst blk with
                  | none => none
                  | some blkBytes =>
                    match parseWConstantWithRefs blkBytes with
                    | none => none
                    | some bpc => some (bpc, false)
              match blkOpt with
              | none => { ok := false, st := st1, childDeps := [] }
              | some (bpc, blkCached) =>
                let bc := bpc.c
                match wConstIsUnsafe bc with
                | true => { ok := false, st := st1, childDeps := [] }
                | false =>
                  let bRefInfo := match bpc.refsExact with
                    | true => bpc.usedRefs
                    | false => usedRefIdxsOfWConst bc
                  let bRefsTree := buildIdxDigestTree bc.refs
                  match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
                  | none => { ok := false, st := st1, childDeps := [] }
                  | some bcDeps =>
                    match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                    | none => { ok := false, st := st1, childDeps := [] }
                    | some bbDeps =>
                      match loadBlobsStore s bbDeps st1.blobs with
                      | none => { ok := false, st := st1, childDeps := [] }
                      | some blobs2 =>
                        let st2 : LoadedEnv :=
                          match blkCached with
                          | true => { st1 with blobs := blobs2 }
                          | false =>
                            recordLoadedConst
                              { addr := blk, c := bc, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                              { st1 with blobs := blobs2 }
                        let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                        { ok := true, st := st2,
                          childDeps := listAppendAddr64 baseDeps (listAppendAddr64 bcDeps bLitDeps) }
            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
              { ok := true, st := st1, childDeps := baseDeps }

def loadEvProofsStore (s : Store) (rt : WRoleTable) : List Addr64 → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstStore s rt pAddr st
    match r1.ok with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      let r2 := loadEvProofsStore s rt rest r1.st
      match r2.ok with
      | false => { ok := false, st := st, childDeps := [] }
      | true => { ok := true, st := r2.st, childDeps := listAppendAddr64 r1.childDeps r2.childDeps }

def loadBlockCachedStore (s : Store) (st : LoadedEnv) (blockAddr : Addr64) :
    Option (WConstant × LoadedEnv) :=
  match constTrieLookup st.consts blockAddr with
  | some existing => some (existing.c, st)
  | none =>
    match s.readConst blockAddr with
    | none => none
    | some blkBytes =>
      match parseWConstantWithRefs blkBytes with
      | none => none
      | some pc =>
        some (pc.c,
          recordLoadedConst
            { addr := blockAddr, c := pc.c, hintTag := 0, usedRefs := pc.usedRefs, refsExact := pc.refsExact } st)

def collectOwnedSetEnvStoreFuel (s : Store) (rt : WRoleTable) (strictOwned : Bool)
    (asmSet origOwnedSet : AddrNatTrie) :
    Nat → List OwnedSetItem → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv)
  | 0, _, _, _ => none
  | _, [], ownedSet, st => some (ownedSet, st)
  | fuel + 1, item :: todo, ownedSet, st =>
    match item with
    | .enter addr checkStrict =>
      let inAsm := addrSetContains asmSet addr
      let inOrigOwned := addrSetContains origOwnedSet addr
      let strictOk :=
        match checkStrict with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOrigOwned
      match strictOk with
      | false => none
      | true =>
        match addrSetContains ownedSet addr || inAsm with
        | true =>
          collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel todo ownedSet st
        | false =>
          let loadedOpt : Option (ParsedWConst × Bool) :=
            match constTrieLookup st.consts addr with
            | some existing =>
              some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
            | none =>
              match s.readConst addr with
              | none => none
              | some cBytes =>
                match parseWConstantWithRefs cBytes with
                | none => none
                | some pc => some (pc, false)
          match loadedOpt with
          | none => none
          | some (pc, alreadyCached) =>
            let c := pc.c
            match wConstIsUnsafe c with
            | true => none
            | false =>
              let refInfo := match pc.refsExact with
                | true => pc.usedRefs
                | false => usedRefIdxsOfWConst c
              let refsTree := buildIdxDigestTree c.refs
              match resolveRefAddrsTree refsTree refInfo.constRefs with
              | none => none
              | some cDeps =>
                match resolveRefAddrsTree refsTree refInfo.blobRefs with
                | none => none
                | some bDeps =>
                  match loadBlobsStore s bDeps st.blobs with
                  | none => none
                  | some blobs' =>
                    let st1 : LoadedEnv :=
                      match alreadyCached with
                      | true => { st with blobs := blobs' }
                      | false =>
                        let hintTag := constHintTagStore s addr c.info
                        recordLoadedConst
                          { addr, c, hintTag, usedRefs := refInfo, refsExact := true }
                          { st with blobs := blobs' }
                    let evLoad := loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1
                    match evLoad.ok with
                    | false => none
                    | true =>
                      let ownerDeps := constOwnerDeps c.info
                      let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
                      let childStrict := strictOwned && inOrigOwned
                      let nextTodo :=
                        listAppendOwnedSetItem (mkOwnedSetItems childStrict ownerDeps)
                          (listAppendOwnedSetItem (mkOwnedSetItems childStrict cDeps)
                            (listAppendOwnedSetItem (mkOwnedSetItems false implDeps)
                              (listAppendOwnedSetItem (mkOwnedSetItems false evLoad.childDeps) todo)))
                      collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel
                        nextTodo (addrSetInsert ownedSet addr) evLoad.st

def finishAssumedRefsStore (s : Store) (rt : WRoleTable) (addr : Addr64) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List Addr64)
    (ownerDeps : List Addr64) (st : LoadedEnv) (todo : List WorkItem)
    (usedShare : Option IdxBoolTree := none) : CollectNodeStep :=
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  let refsTree := buildIdxDigestTree refs
  match resolveRefAddrsTree refsTree refInfo.constRefs with
  | none => fail
  | some cDeps =>
    match resolveRefAddrsTree refsTree refInfo.blobRefs with
    | none => fail
    | some bDeps =>
      match loadBlobsStore s bDeps st.blobs with
      | none => fail
      | some blobs' =>
        let st1 : LoadedEnv :=
          match alreadyCached with
          | true =>
            match usedShare with
            | none => { st with blobs := blobs' }
            | some _ =>
              recordLoadedConst { addr, c, hintTag := 0, usedShare } { st with blobs := blobs' }
          | false =>
            let hintTag := constHintTagStore s addr c.info
            recordLoadedConst { addr, c, hintTag, usedShare } { st with blobs := blobs' }
        let implDeps := implicitDepsForAssumedConst rt addr refInfo.hasNatLit refInfo.hasStrLit
        let nextTodo :=
          listAppendWorkItem (mkAssumedWorkItems ownerDeps)
            (listAppendWorkItem (mkAssumedWorkItems cDeps)
              (listAppendWorkItem (mkAssumedWorkItems implDeps)
                (.exit addr true :: todo)))
        { ok := true, st := st1, nextTodo := nextTodo }

def collectAssumedNodeStore (s : Store) (rt : WRoleTable) (ownedSet : AddrNatTrie)
    (addr : Addr64) (pc : ParsedWConst) (alreadyCached : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let c := pc.c
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  match addrIsInertRole rt addr || wConstIsUnsafe c with
  | true => fail
  | false =>
  match c.info with
  | .quot q =>
    match verifyAssumedQuotPin rt addr c q with
    | false => fail
    | true =>
      let eqDeps := lookupRoleListAddrs rt [.eq]
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := listAppendWorkItem (mkAssumedWorkItems eqDeps) (.exit addr true :: todo) }
  | .axio a =>
    match isQuotSoundKey (keyOfAddr rt addr) with
    | true =>
      match verifyAssumedQuotSoundPin rt addr c a with
      | false => fail
      | true =>
        let eqDeps := lookupRoleListAddrs rt [.eq]
        { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
          nextTodo := listAppendWorkItem (mkAssumedWorkItems eqDeps) (.exit addr true :: todo) }
    | false =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfAssumedWConst c
      finishAssumedRefsStore s rt addr c alreadyCached refInfo c.refs [] st todo
  | .iPrj _ blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some bk =>
      match loadBlockCachedStore s st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt b2m16PureAddr64 bk blockAddr blkC false then fail
        else
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
    | none =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
  | .cPrj _ _ blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some bk =>
      match loadBlockCachedStore s st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt b2m16PureAddr64 bk blockAddr blkC false then fail
        else
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
    | none =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
  | .rPrj idx blockAddr =>
    match basisKindOfRoleAddr? rt addr with
    | some bk =>
      match loadBlockCachedStore s st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt b2m16PureAddr64 bk blockAddr blkC true then fail
        else
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
    | none =>
      match loadBlockCachedStore s st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match wConstIsUnsafe blkC with
        | true => fail
        | false =>
        match blkC.info with
        | .muts ms =>
          if !wMutConstsNoDefn ms then fail else
          match mutsHasIndc ms with
          | false =>
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
              nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
          | true =>
            match nthMutConst? idx ms with
            | some (.recr r) =>
              let rawTree := buildRawWExprTree blkC.sharing
              let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
              let fs := collectWRecFollowShare rawTree fs0 r
              finishAssumedRefsStore s rt addr c alreadyCached fs.refs blkC.refs [blockAddr] st0 todo
                (some fs.visitedShare)
            | some (.indc _) | some (.defn _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
  | .dPrj idx blockAddr =>
    if (basisKindOfRoleAddr? rt addr).isSome || keyListContainsFO reservedBasisNames (keyOfAddr rt addr) then
      fail
    else
    match addrSetContains ownedSet blockAddr with
    | true =>
      { ok := true, st := cacheAssumedSelf alreadyCached addr c st,
        nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
    | false =>
      match loadBlockCachedStore s st blockAddr with
      | none => fail
      | some (blkC, st0) =>
        match wConstIsUnsafe blkC with
        | true => fail
        | false =>
        match blkC.info with
        | .muts ms =>
          if mutsHasIndc ms || !wMutConstsAllDefn ms then fail else
          match nthMutConst? idx ms with
          | some (.defn d) =>
            let rawTree := buildRawWExprTree blkC.sharing
            let fs0 : FollowShareRefsRecur :=
              { refs := emptyWConstRefs, recurIdxs := [], recurSet := .empty, visitedShare := .empty }
            let fs1 := collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
            let fs := match d.kind with
              | .defn => collectWExprRefsAndRecurFollowShareFuel rawTree wExprDepthFuel fs1 d.value
              | .thm | .opaq => fs1
            let refsTree := buildIdxDigestTree blkC.refs
            match resolveRefAddrsTree refsTree fs.refs.constRefs with
            | none => fail
            | some cDeps =>
              match resolveRefAddrsTree refsTree fs.refs.blobRefs with
              | none => fail
              | some bDeps =>
                match loadBlobsStore s bDeps st0.blobs with
                | none => fail
                | some blobs' =>
                  match resolveRecurSiblingAddrs b2m16PureAddr64 blockAddr idx ms fs.recurIdxs with
                  | none => fail
                  | some recurDeps =>
                    let st1 : LoadedEnv :=
                      match d.kind with
                      | .defn =>
                        let hintTag := s.readHint addr
                        recordLoadedConst { addr, c, hintTag } { st0 with blobs := blobs' }
                      | .thm | .opaq =>
                        match alreadyCached with
                        | true => { st0 with blobs := blobs' }
                        | false => recordLoadedConst { addr, c, hintTag := 0 } { st0 with blobs := blobs' }
                    let implDeps := implicitDepsForAssumedConst rt addr fs.refs.hasNatLit fs.refs.hasStrLit
                    let nextTodo :=
                      listAppendWorkItem (mkAssumedWorkItems cDeps)
                        (listAppendWorkItem (mkAssumedWorkItems recurDeps)
                          (listAppendWorkItem (mkAssumedWorkItems implDeps)
                            (.exit addr true :: todo)))
                    { ok := true, st := st1, nextTodo := nextTodo }
          | some (.indc _) | some (.recr _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => fail
  | .muts ms =>
    match mutsHasIndc ms with
    | false =>
      let refInfo := match mutsHasThmOrOpaq ms with
        | true => usedRefIdxsOfAssumedWConst c
        | false =>
          match pc.refsExact with
          | true => pc.usedRefs
          | false => usedRefIdxsOfWConst c
      finishAssumedRefsStore s rt addr c alreadyCached refInfo c.refs [] st todo
    | true =>
      if !wMutConstsNoDefn ms then fail else
      match findFirstIndc 0 ms with
      | none => fail
      | some (firstPos, firstInd) =>
        let firstKey := keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 addr firstPos (.indc firstInd))
        match basisKindOfKey? firstKey with
        | some bk =>
          match isCanonicalBasisMutsBlock rt b2m16PureAddr64 bk addr c ms with
          | false => fail
          | true =>
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st, nextTodo := .exit addr true :: todo }
        | none =>
          let rawTree := buildRawWExprTree c.sharing
          let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
          let fs := collectWIndMutsOnlyRefs rawTree fs0 ms
          finishAssumedRefsStore s rt addr c alreadyCached fs.refs c.refs [] st todo (some fs.visitedShare)
  | .defn d =>
    match d.kind with
    | .thm | .opaq =>
      match pc.refsExact with
      | true =>
        finishAssumedRefsStore s rt addr c alreadyCached pc.usedRefs c.refs [] st todo (some .empty)
      | false =>
        let rawTree := buildRawWExprTree c.sharing
        let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
        let fs := collectWExprRefsFollowShareFuel rawTree wExprDepthFuel fs0 d.typ
        finishAssumedRefsStore s rt addr c alreadyCached fs.refs c.refs [] st todo (some fs.visitedShare)
    | .defn =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfWConst c
      finishAssumedRefsStore s rt addr c alreadyCached refInfo c.refs [] st todo
  | .recr r =>
    let basisOk := match basisKindOfRoleAddr? rt addr with
      | some bk => verifyBasisStandaloneRecPin rt bk addr c r
      | none => true
    match basisOk with
    | false => fail
    | true =>
      let refInfo := match pc.refsExact with
        | true => pc.usedRefs
        | false => usedRefIdxsOfWConst c
      finishAssumedRefsStore s rt addr c alreadyCached refInfo c.refs [] st todo

def collectOwnedNodeStore (s : Store) (rt : WRoleTable) (_useAssumed : Bool) (_asmSet _ownedSet : AddrNatTrie)
    (addr : Addr64) (pc : ParsedWConst) (alreadyCached childEnforce : Bool)
    (st : LoadedEnv) (todo : List WorkItem) : CollectNodeStep :=
  let c := pc.c
  let fail : CollectNodeStep := { ok := false, st := st, nextTodo := todo }
  match wConstIsUnsafe c with
  | true => fail
  | false =>
    let refInfo := match pc.refsExact with
      | true => pc.usedRefs
      | false => usedRefIdxsOfWConst c
    let refsTree := buildIdxDigestTree c.refs
    match resolveRefAddrsTree refsTree refInfo.constRefs with
    | none => fail
    | some cDeps =>
      match resolveRefAddrsTree refsTree refInfo.blobRefs with
      | none => fail
      | some bDeps =>
        match loadBlobsStore s bDeps st.blobs with
        | none => fail
        | some blobs' =>
          let st1 : LoadedEnv :=
            match alreadyCached with
            | true => { st with blobs := blobs' }
            | false =>
              let hintTag := constHintTagStore s addr c.info
              recordLoadedConst
                { addr, c, hintTag, usedRefs := refInfo, refsExact := true }
                { st with blobs := blobs' }
          let evLoad := loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1
          match evLoad.ok with
          | false => fail
          | true =>
            let ownerDeps := constOwnerDeps c.info
            let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
            let tailTodo := .exit addr false :: todo
            let nextTodo :=
              listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                  (listAppendWorkItem (mkWorkItems false implDeps)
                    (listAppendWorkItem (mkWorkItems false evLoad.childDeps) tailTodo)))
            { ok := true, st := evLoad.st, nextTodo := nextTodo }

/-- Unified post-order DFS collector over pure `Store`:
uses `s.absent addr` for assumed-node absence (no Channel 8 flags) and enforces Property P
across `V1–V4` (`isAssumed := useAssumed && !inOwned && (inAsm || fromAssumed)`). -/
def collectStoreFuel (s : Store) (rt : WRoleTable) (useAssumed strictOwned : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseAddr64 st.order }
  | fuel + 1, item :: todo, visiting, st =>
    match item with
    | .exit addr isAssumed =>
      match addrSetContains st.orderSet addr with
      | true => collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
      | false =>
        let assumed' := match isAssumed with
          | true => addrSetInsert st.assumedSet addr
          | false => st.assumedSet
        collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel todo visiting
          { st with orderSet := addrSetInsert st.orderSet addr,
                    order := addr :: st.order,
                    assumedSet := assumed' }
    | .enter addr enforceOwned fromAssumed =>
      let inAsm := addrSetContains asmSet addr
      let inOwned := addrSetContains ownedSet addr
      let ownedOk :=
        match enforceOwned with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOwned
      match ownedOk with
      | false => none
      | true =>
        match addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
        | false =>
          let isAssumed :=
            match useAssumed with
            | false => false
            | true =>
              match inOwned with
              | true => false
              | false => inAsm || fromAssumed
          match isAssumed && s.absent addr with
          | true =>
            collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
              todo (addrSetInsert visiting addr) st
          | false =>
            let loadedOpt : Option (ParsedWConst × Bool) :=
              match constTrieLookup st.consts addr with
              | some existing =>
                some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
              | none =>
                match s.readConst addr with
                | none => none
                | some cBytes =>
                  let parsed := match isAssumed with
                    | true =>
                      match isEvProofAddr rt addr with
                      | true => parseWConstantWithRefs cBytes
                      | false => parseWConstantAssumedWithRefs cBytes
                    | false => parseWConstantWithRefs cBytes
                  match parsed with
                  | none => none
                  | some pc => some (pc, false)
            match loadedOpt with
            | none => none
            | some (pc, alreadyCached) =>
              let visiting' := addrSetInsert visiting addr
              match isAssumed with
              | true =>
                let step := collectAssumedNodeStore s rt ownedSet addr pc alreadyCached st todo
                match step.ok with
                | false => none
                | true =>
                  collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
                    step.nextTodo visiting' step.st
              | false =>
                let childEnforce := strictOwned && inOwned
                let step := collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc alreadyCached childEnforce st todo
                match step.ok with
                | false => none
                | true =>
                  collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
                    step.nextTodo visiting' step.st

def prepareCheckStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pTarget := parseAddr64 pCtx.rest
      match pTarget.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddr64 pTarget.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingEvalRootStore s validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkStore s pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableStore s pCtx.bindingAddr with
              | none => none
              | some rt =>
                match addrIsInertRole rt pTarget.addr with
                | true => none
                | false =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeStore s pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfAddr64List .empty asmRes.leaves
                    match addrSetContains asmSet pTarget.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetEnvStoreFuel s rt false asmSet .empty claimWalkFuel
                            [.enter pTarget.addr false] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, stPre) =>
                        let stInit : LoadedEnv :=
                          { (default : LoadedEnv) with
                            consts := stPre.consts
                            blobs := stPre.blobs
                            recsByMajor := stPre.recsByMajor }
                        match collectStoreFuel s rt pAsm.hasAddr false asmSet ownedSet claimWalkFuel
                                [.enter pTarget.addr false false] .empty stInit with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pTarget.addr with
                          | true => none
                          | false =>
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoaded rt b2m16PureAddr64 st with
                              | none => none
                              | some (ds, ev, preOk) =>
                                some (.selfContained rt st [pTarget.addr] ds ev preOk)
                            | true => some (.compositional rt st [pTarget.addr])

def checkStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareCheckStore s validator payload with
  | some (.compositional rt st _) => some (rt, st)
  | some (.selfContained ..) | none => none

/-- Variant 4 (`Check`) verifier over `Store` (`D2′`, `D2`, `V1`, `V3–V5`, `K2`, `K3`). -/
def verifyCheckStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckStore s validator payload with
  | none => 0
  | some (.selfContained rt st seeds ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some res =>
      match seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0
  | some (.compositional rt st seeds) =>
    match runInterleavedWith (validatorAllowsNativePrims validator) rt b2m16PureAddr64 st with
    | some res =>
      match seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0

def prepareCheckEnvStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pRoot := parseAddr64 pCtx.rest
      match pRoot.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddr64 pRoot.rest
        match pAsm.ok with
        | false => none
        | true =>
          match checkTrailingEvalRootStore s validator pAsm.rest with
          | false => none
          | true =>
            match axiomsTreeOkStore s pCtx.hasAxioms pCtx.axiomsAddr with
            | false => none
            | true =>
              match loadRoleTableStore s pCtx.bindingAddr with
              | none => none
              | some rt =>
                let rootRes := loadAssumptionTreeStore s pRoot.addr
                match rootRes.ok with
                | false => none
                | true =>
                  match rootRes.leaves with
                  | .nil => none
                  | ownedLeaves =>
                    let ownedList := addr64ListToList ownedLeaves
                    match anyAddrIsInertRole rt ownedList with
                    | true => none
                    | false =>
                      let asmRes : ParseATreeLoad :=
                        match pAsm.hasAddr with
                        | true => loadAssumptionTreeStore s pAsm.addr
                        | false => { ok := true, leaves := .nil }
                      match asmRes.ok with
                      | false => none
                      | true =>
                        let asmSet := addrSetOfAddr64List .empty asmRes.leaves
                        match anyDigestInSet asmSet ownedList with
                        | true => none
                        | false =>
                          let origOwnedSet := addrSetOfAddr64List .empty ownedLeaves
                          let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                            match pAsm.hasAddr with
                            | false => some (origOwnedSet, default)
                            | true =>
                              collectOwnedSetEnvStoreFuel s rt true asmSet origOwnedSet claimWalkFuel
                                (mkOwnedSetItems true ownedList) .empty default
                          match prepOwned with
                          | none => none
                          | some (ownedSet, stPre) =>
                            let stInit : LoadedEnv :=
                              { (default : LoadedEnv) with
                                consts := stPre.consts
                                blobs := stPre.blobs
                                recsByMajor := stPre.recsByMajor }
                            -- `W1 S9`: enforce strict owned-set containment unconditionally for
                            -- `CheckEnv` (both self-contained and compositional).
                            match collectStoreFuel s rt pAsm.hasAddr true asmSet ownedSet claimWalkFuel
                                    (mkWorkItems pAsm.hasAddr ownedList) .empty stInit with
                            | none => none
                            | some st =>
                              match anyDigestInSet st.assumedSet ownedList with
                              | true => none
                              | false =>
                                match pAsm.hasAddr with
                                | false =>
                                  match buildDeclsFromLoaded rt b2m16PureAddr64 st with
                                  | none => none
                                  | some (ds, ev, preOk) =>
                                    some (.selfContained rt st ownedList ds ev preOk)
                                | true => some (.compositional rt st ownedList)

def checkEnvStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareCheckEnvStore s validator payload with
  | some (.compositional rt st _) => some (rt, st)
  | some (.selfContained ..) | none => none

/-- Variant 5 (`CheckEnv`) verifier over `Store` (`D2′`, `D2`, `V1`, `V3–V5`, `K2`, `K3`). -/
def verifyCheckEnvStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareCheckEnvStore s validator payload with
  | none => 0
  | some (.selfContained rt st seeds ds ev preOk) =>
    match runCertifiedKernelTrie preOk ev ds with
    | some res =>
      match seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0
  | some (.compositional rt st seeds) =>
    match runInterleavedWith (validatorAllowsNativePrims validator) rt b2m16PureAddr64 st with
    | some res =>
      match seedsStored rt b2m16PureAddr64 st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0

def prepareEvalStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedEvalClaim :=
  match Nat.beq validator 3 with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pIn := parseAddr64 pCtx.rest
      match pIn.ok with
      | false => none
      | true =>
        let pOut := parseAddr64 pIn.rest
        match pOut.ok with
        | false => none
        | true =>
          let pAsm := parseOptAddr64 pOut.rest
          match pAsm.ok with
          | false => none
          | true =>
            match pAsm.rest with
            | .cons _ _ => none
            | .nil =>
              match axiomsTreeOkStore s pCtx.hasAxioms pCtx.axiomsAddr with
              | false => none
              | true =>
                match loadRoleTableStore s pCtx.bindingAddr with
                | none => none
                | some rt =>
                  let asmRes : ParseATreeLoad :=
                    match pAsm.hasAddr with
                    | true => loadAssumptionTreeStore s pAsm.addr
                    | false => { ok := true, leaves := .nil }
                  match asmRes.ok with
                  | false => none
                  | true =>
                    let asmSet := addrSetOfAddr64List .empty asmRes.leaves
                    match addrSetContains asmSet pIn.addr || addrSetContains asmSet pOut.addr with
                    | true => none
                    | false =>
                      let prepOwned : Option (AddrNatTrie × LoadedEnv) :=
                        match pAsm.hasAddr with
                        | false => some (.empty, default)
                        | true =>
                          collectOwnedSetEnvStoreFuel s rt false asmSet .empty claimWalkFuel
                            [.enter pIn.addr false, .enter pOut.addr false] .empty default
                      match prepOwned with
                      | none => none
                      | some (ownedSet, stPre) =>
                        let stInit : LoadedEnv :=
                          { (default : LoadedEnv) with
                            consts := stPre.consts
                            blobs := stPre.blobs
                            recsByMajor := stPre.recsByMajor }
                        match collectStoreFuel s rt pAsm.hasAddr false asmSet ownedSet claimWalkFuel
                                [.enter pIn.addr false false, .enter pOut.addr false false] .empty stInit with
                        | none => none
                        | some st =>
                          match addrSetContains st.assumedSet pIn.addr ||
                                addrSetContains st.assumedSet pOut.addr with
                          | true => none
                          | false =>
                            let inKey := keyOfAddr rt pIn.addr
                            let outKey := keyOfAddr rt pOut.addr
                            match pAsm.hasAddr with
                            | false =>
                              match buildDeclsFromLoaded rt b2m16PureAddr64 st with
                              | none => none
                              | some (ds, ev, preOk) =>
                                some { kernel := .selfContained rt st [pIn.addr, pOut.addr] ds ev preOk,
                                       inKey, outKey }
                            | true =>
                              some { kernel := .compositional rt st [pIn.addr, pOut.addr],
                                     inKey, outKey }

def evalStoreFrontier (s : Store) (validator : Nat) (payload : ByteList) :
    Option (WRoleTable × LoadedEnv) :=
  match prepareEvalStore s validator payload with
  | some p =>
    match p.kernel with
    | .compositional rt st _ => some (rt, st)
    | .selfContained .. => none
  | none => none

/-- Variant 3 (`Eval`, `validator == 3`) verifier over `Store` (`D6` exact `exprEqFO`, `V1`). -/
def verifyEvalStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match prepareEvalStore s validator payload with
  | none => 0
  | some p =>
    match p.kernel with
    | .selfContained _ _ _ ds ev preOk =>
      match runCertifiedKernelTrie preOk ev ds with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey
    | .compositional rt st _ =>
      match runInterleavedWith (validatorAllowsNativePrims validator) rt b2m16PureAddr64 st with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey

/-- Variant 10 (`Binding`, `validator == 3`) verifier over `Store` (`D5` 108 roles,
`B2-6`/`#2920` strict role equations + `hasStr` + `checkBindingRoleShapesFO`, `D2` seeds). -/
def verifyBindingStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pSpec := parseAddr64 payload
    match pSpec.ok && addr64Eq pSpec.addr specDigest64 with
    | false => 0
    | true =>
      let pBind := parseAddr64 pSpec.rest
      match pBind.ok with
      | false => 0
      | true =>
        match pBind.rest with
        | .cons _ _ => 0
        | .nil =>
          match loadRoleTableStore s pBind.addr with
          | none => 0
          | some rt =>
            match allRolesBoundB rt with
            | false => 0
            | true =>
              let roleAddrs := bindingAddrs rt.bound
              let evAddrs := collectEvProofAddrs rt.evidence
              match collectStoreFuel s rt false false .empty .empty claimWalkFuel
                      (listAppendWorkItem (mkWorkItems false roleAddrs) (mkWorkItems false evAddrs))
                      .empty default with
              | none => 0
              | some st =>
                match buildDeclsFromLoaded rt b2m16PureAddr64 st with
                | none => 0
                | some (ds, ev, preOk) =>
                  match runCertifiedKernelTrie preOk ev ds with
                  | none => 0
                  | some res =>
                    match checkRoleEquationsStrictFO res.1 rt ev with
                    | false => 0
                    | true =>
                      match res.1.hasStr with
                      | false => 0
                      | true =>
                        match checkBindingRoleShapesFO res.1 with
                        | false => 0
                        | true =>
                          match seedsStored rt b2m16PureAddr64 st res.1.trie (nonInertBindingAddrs rt.bound) with
                          | false => 0
                          | true =>
                            match checkRoleBindingKinds rt b2m16PureAddr64 st rt.bound with
                            | true => 1
                            | false => 0

/-- Deterministic assumption-frontier extractor over pure `Store`. -/
def claimStoreFrontier (s : Store)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) :
    Option (WRoleTable × LoadedEnv) :=
  match s.readClaim (addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
  | none => none
  | some claimBytes =>
    let hdr := parseClaimHeader claimBytes
    match hdr.ok with
    | false => none
    | true =>
      match hdr.kind with
      | .eval => evalStoreFrontier s hdr.validator hdr.rest
      | .check => checkStoreFrontier s hdr.validator hdr.rest
      | .checkEnv => checkEnvStoreFrontier s hdr.validator hdr.rest
      | .reveal | .contains | .binding | .retired | .unknown => none

/-- Unified pure claim dispatcher over indexed `Store`. -/
def verifyClaimStore (s : Store)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  match s.readClaim (addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) with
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
indexes `p : VerifyParams` once into radix tries, authenticates `p.claim` against the full
512-bit `[d0..d15]` `B2M16` digest, and verifies all 6 valid claim variants with zero IO placeholders. -/
def verify (p : VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  verifyClaimStore p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15

/-! ## Section 3: Pure Store Authentication & Indexing Lemmas (`A2` §1.2) -/

theorem digestWordsEq_eq_true {a b : DigestWords} (h : digestWordsEq a b = true) : a = b := by
  cases a; cases b
  unfold digestWordsEq at h
  simp only [Bool.and_eq_true] at h
  have h7 := h.2
  have h6 := h.1.2
  have h5 := h.1.1.2
  have h4 := h.1.1.1.2
  have h3 := h.1.1.1.1.2
  have h2 := h.1.1.1.1.1.2
  have h1 := h.1.1.1.1.1.1.2
  have h0 := h.1.1.1.1.1.1.1
  rw [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
      Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5,
      Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7]

theorem addr64Eq_eq_true {a b : Addr64} (h : addr64Eq a b = true) : a = b := by
  cases a; cases b
  unfold addr64Eq at h
  simp only [Bool.and_eq_true] at h
  rw [digestWordsEq_eq_true h.1, digestWordsEq_eq_true h.2]

theorem readAuth_sound {t : KeyBlobTrie} {k : Addr64} {bs : ByteList}
    (h : Store.readAuth t k = some bs) :
    keyBlobTrieLookup t k.lo = some bs ∧ b2m16PureAddr64 bs = k := by
  unfold Store.readAuth at h
  cases hlk : keyBlobTrieLookup t k.lo with
  | none => rw [hlk] at h; exact nomatch h
  | some raw =>
    rw [hlk] at h
    dsimp only at h
    cases heq : addr64Eq (b2m16PureAddr64 raw) k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact ⟨rfl, addr64Eq_eq_true heq⟩

theorem readClaim_sound {s : Store} {d : Addr64} {bs : ByteList}
    (h : s.readClaim d = some bs) :
    bs = s.claim ∧ b2m16PureAddr64 bs = d := by
  unfold Store.readClaim at h
  cases heq : addr64Eq (b2m16PureAddr64 s.claim) d with
  | false => rw [heq] at h; exact nomatch h
  | true =>
    rw [heq] at h
    cases h
    exact ⟨rfl, addr64Eq_eq_true heq⟩

theorem readHint_lt (s : Store) (addr : Addr64) : s.readHint addr < 2 ^ 56 := by
  unfold Store.readHint
  dsimp only
  cases hle : Nat.ble (keyNatLookup s.hints addr.lo) 72057594037927935 with
  | false =>
    dsimp only
    decide
  | true =>
    dsimp only
    have h1 : keyNatLookup s.hints addr.lo ≤ 72057594037927935 := Nat.le_of_ble_eq_true hle
    exact Nat.lt_of_le_of_lt h1 (by decide)

private theorem keyBlobBucketLookup_insert_mem (k k' : DigestWords) (v' : ByteList) :
    ∀ (es : KeyBlobBucket) {bs : ByteList},
      keyBlobBucketLookup k (keyBlobBucketInsert k' v' es) = some bs →
      (k = k' ∧ bs = v') ∨ keyBlobBucketLookup k es = some bs
  | .nil, _, h => by
    unfold keyBlobBucketInsert keyBlobBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold keyBlobBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold keyBlobBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold keyBlobBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact keyBlobBucketLookup_insert_mem k k' v' rest h

private def keyBlobTrieDescendRem (rk : KeyRadixKey) : Nat → KeyBlobTrie → KeyBlobTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match keyRadixQuadAtRem rk rem with
      | .q0 => keyBlobTrieDescendRem rk rem c0
      | .q1 => keyBlobTrieDescendRem rk rem c1
      | .q2 => keyBlobTrieDescendRem rk rem c2
      | .q3 => keyBlobTrieDescendRem rk rem c3
    | _ => t

private theorem keyBlobTriePick_eq (c : Nat) (t : KeyBlobTrie) :
    keyBlobTriePick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem keyBlobTrieDescendRem_nonBranch (rk : KeyRadixKey) :
    ∀ (rem : Nat) (t : KeyBlobTrie),
      (match t with | .branch .. => False | _ => True) →
      keyBlobTrieDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem keyBlobTriePick_step (rk : KeyRadixKey) (rem c : Nat) (t : KeyBlobTrie)
    (hc : keyRadixQuadAtRem rk rem = quadOfCrumb c) :
    keyBlobTrieDescendRem rk (rem + 1) t = keyBlobTrieDescendRem rk rem (keyBlobTriePick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [keyBlobTriePick, keyBlobTrieDescendRem]
    exact (keyBlobTrieDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [keyBlobTrieDescendRem, hc, keyBlobTriePick_eq]
    cases quadOfCrumb c <;> rfl

private theorem keyBlobTrieLookupAux_eq_descendRem (k : DigestWords) (t : KeyBlobTrie) :
    keyBlobTrieLookupAux k.w0 t = keyBlobTrieDescendRem (mkKeyRadixKey k) 6 t := by
  rw [keyBlobTriePick_step _ 5 _ _ rfl,
      keyBlobTriePick_step _ 4 _ _ rfl,
      keyBlobTriePick_step _ 3 _ _ rfl,
      keyBlobTriePick_step _ 2 _ _ rfl]
  unfold keyBlobTrieLookupAux
  dsimp only
  cases ht4 : keyBlobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c3
      (keyBlobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c2
        (keyBlobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c1
          (keyBlobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (keyBlobTrieDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [keyBlobTriePick_step _ 1 _ _ rfl, keyBlobTriePick_step _ 0 _ _ rfl]
    rfl

private theorem keyBlobTrieLookup_eq_descendRem (t : KeyBlobTrie) (k : DigestWords) :
    keyBlobTrieLookup t k = keyBlobTrieLookupLeaf (keyBlobTrieDescendRem (mkKeyRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold keyBlobTrieLookup
    rw [keyBlobTrieLookupAux_eq_descendRem]

private theorem keyBlobTrieSplitLeaf_mem
    (k k' ek : DigestWords) (v' ev : ByteList) :
    ∀ (rem : Nat) {bs : ByteList},
      keyBlobTrieLookupLeaf (keyBlobTrieDescendRem (mkKeyRadixKey k) rem
        (keyBlobTrieSplitLeaf (mkKeyRadixKey k') (mkKeyRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some bs →
      (k = k' ∧ bs = v') ∨ keyBlobTrieLookupLeaf (.leaf ek ev) k = some bs
  | 0, _, h => by
    simp only [keyBlobTrieSplitLeaf, mkKeyRadixKey, keyBlobTrieDescendRem, keyBlobTrieLookupLeaf, keyBlobBucketLookup] at h
    cases h1 : digestWordsEq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true => rw [h2] at h; cases h; exact Or.inr (by simp only [keyBlobTrieLookupLeaf, h2])
  | rem + 1, _, h => by
    unfold keyBlobTrieSplitLeaf at h; dsimp only at h
    cases hq' : keyRadixQuadAtRem (mkKeyRadixKey k') rem <;>
      cases heq : keyRadixQuadAtRem (mkKeyRadixKey ek) rem <;>
      cases hq : keyRadixQuadAtRem (mkKeyRadixKey k) rem <;>
      simp only [hq', heq, keyBlobTrieDescendRem, hq] at h
    all_goals
      first
      | exact keyBlobTrieSplitLeaf_mem k k' ek v' ev rem h
      | (rw [keyBlobTrieDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [keyBlobTrieDescendRem_nonBranch _ rem .empty trivial] at h; exact nomatch h)
      | (rw [keyBlobTrieDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h;
         simp only [keyBlobTrieLookupLeaf] at h;
         cases h1 : digestWordsEq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩)

private theorem keyBlobTrieDescendRem_insertAux_mem
    (k k' : DigestWords) (v' : ByteList) :
    ∀ (rem : Nat) (t : KeyBlobTrie) {bs : ByteList},
      keyBlobTrieLookupLeaf (keyBlobTrieDescendRem (mkKeyRadixKey k) rem
        (keyBlobTrieInsertAux (mkKeyRadixKey k') v' rem t)) k = some bs →
      (k = k' ∧ bs = v') ∨ keyBlobTrieLookupLeaf (keyBlobTrieDescendRem (mkKeyRadixKey k) rem t) k = some bs
  | 0, .empty, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey, keyBlobTrieDescendRem, keyBlobTrieLookupLeaf] at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey, keyBlobTrieDescendRem] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; simp only [keyBlobTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; simp only [keyBlobTrieLookupLeaf, keyBlobBucketLookup] at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true =>
          rw [h3] at h; cases h
          exact Or.inr (by simp only [keyBlobTrieDescendRem, keyBlobTrieLookupLeaf, h3])
  | 0, .bucket es, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey, keyBlobTrieDescendRem, keyBlobTrieLookupLeaf] at h
    simp only [keyBlobTrieDescendRem, keyBlobTrieLookupLeaf]
    exact keyBlobBucketLookup_insert_mem k k' v' es h
  | 0, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, .empty, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey] at h
    rw [keyBlobTrieDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [keyBlobTrieLookupLeaf] at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [keyBlobTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [keyBlobTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      rw [keyBlobTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact keyBlobTrieSplitLeaf_mem k k' ek v' ev (rem + 1) h
  | rem + 1, .bucket es, _, h => by
    simp only [keyBlobTrieInsertAux, keyBlobTrieInsertLeaf, mkKeyRadixKey] at h
    rw [keyBlobTrieDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [keyBlobTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [keyBlobTrieLookupLeaf] at h ⊢
    exact keyBlobBucketLookup_insert_mem k k' v' es h
  | rem + 1, .branch c0 c1 c2 c3, _, h => by
    unfold keyBlobTrieInsertAux at h; dsimp only at h
    cases hq' : keyRadixQuadAtRem (mkKeyRadixKey k') rem <;>
      cases hq : keyRadixQuadAtRem (mkKeyRadixKey k) rem <;>
      simp only [hq', keyBlobTrieDescendRem, hq] at h ⊢
    all_goals
      first
      | exact keyBlobTrieDescendRem_insertAux_mem k k' v' rem _ h
      | exact Or.inr h

theorem keyBlobTrieLookup_insert_mem (t : KeyBlobTrie) (k k' : DigestWords) (v' : ByteList) {bs : ByteList}
    (h : keyBlobTrieLookup (keyBlobTrieInsert t k' v') k = some bs) :
    (k = k' ∧ bs = v') ∨ keyBlobTrieLookup t k = some bs := by
  cases t with
  | empty =>
    unfold keyBlobTrieInsert keyBlobTrieLookup keyBlobTrieLookupLeaf at h
    dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [keyBlobTrieLookup_eq_descendRem] at h ⊢
    exact keyBlobTrieDescendRem_insertAux_mem k k' v' 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [keyBlobTrieLookup_eq_descendRem] at h ⊢
    exact keyBlobTrieDescendRem_insertAux_mem k k' v' 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [keyBlobTrieLookup_eq_descendRem] at h ⊢
    exact keyBlobTrieDescendRem_insertAux_mem k k' v' 6 (.bucket es) h

private theorem keyBlobTrieOfList_lookup_mem :
    ∀ (xs : List (DigestWords × ByteList)) (acc : KeyBlobTrie) {k : DigestWords} {bs : ByteList},
      keyBlobTrieLookup (keyBlobTrieOfList acc xs) k = some bs →
      (k, bs) ∈ xs ∨ keyBlobTrieLookup acc k = some bs
  | [], _, _, _, h => Or.inr h
  | (k', v') :: rest, acc, k, _, h => by
    unfold keyBlobTrieOfList at h
    rcases keyBlobTrieOfList_lookup_mem rest (keyBlobTrieInsert acc k' v') h with hIn | hAcc
    · exact Or.inl (List.mem_cons_of_mem _ hIn)
    · rcases keyBlobTrieLookup_insert_mem acc k k' v' hAcc with ⟨rfl, rfl⟩ | hOld
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hOld

theorem index_consts_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : keyBlobTrieLookup p.index.consts k = some bs) : (k, bs) ∈ p.consts := by
  rcases keyBlobTrieOfList_lookup_mem p.consts .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_blobs_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : keyBlobTrieLookup p.index.blobs k = some bs) : (k, bs) ∈ p.blobs := by
  rcases keyBlobTrieOfList_lookup_mem p.blobs .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_roles_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : keyBlobTrieLookup p.index.roles k = some bs) : (k, bs) ∈ p.roles := by
  rcases keyBlobTrieOfList_lookup_mem p.roles .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_trees_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : keyBlobTrieLookup p.index.trees k = some bs) : (k, bs) ∈ p.trees := by
  rcases keyBlobTrieOfList_lookup_mem p.trees .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

private theorem blobBucketLookup_insert_mem (k k' : Addr64) (v' : ByteList) :
    ∀ (es : BlobBucket) {bs : ByteList},
      blobBucketLookup k (blobBucketInsert k' v' es) = some bs →
      (k = k' ∧ bs = v') ∨ blobBucketLookup k es = some bs
  | .nil, _, h => by
    unfold blobBucketInsert blobBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold blobBucketInsert at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold blobBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold blobBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact blobBucketLookup_insert_mem k k' v' rest h

private def blobTrieDescendRem (rk : RadixKey) : Nat → BlobTrie → BlobTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => blobTrieDescendRem rk rem c0
      | .q1 => blobTrieDescendRem rk rem c1
      | .q2 => blobTrieDescendRem rk rem c2
      | .q3 => blobTrieDescendRem rk rem c3
    | _ => t

private theorem blobTriePick_eq (c : Nat) (t : BlobTrie) :
    blobTriePick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem blobTrieDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : BlobTrie),
      (match t with | .branch .. => False | _ => True) →
      blobTrieDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem blobTriePick_step (rk : RadixKey) (rem c : Nat) (t : BlobTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    blobTrieDescendRem rk (rem + 1) t = blobTrieDescendRem rk rem (blobTriePick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [blobTriePick, blobTrieDescendRem]
    exact (blobTrieDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [blobTrieDescendRem, hc, blobTriePick_eq]
    cases quadOfCrumb c <;> rfl

private theorem blobTrieLookupAux_eq_descendRem (k : Addr64) (t : BlobTrie) :
    blobTrieLookupAux k.lo.w0 t = blobTrieDescendRem (mkRadixKey k) 6 t := by
  rw [blobTriePick_step _ 5 _ _ rfl,
      blobTriePick_step _ 4 _ _ rfl,
      blobTriePick_step _ 3 _ _ rfl,
      blobTriePick_step _ 2 _ _ rfl]
  unfold blobTrieLookupAux
  dsimp only
  cases ht4 : blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c3
      (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c2
        (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c1
          (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (blobTrieDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [blobTriePick_step _ 1 _ _ rfl, blobTriePick_step _ 0 _ _ rfl]
    rfl

private theorem blobTrieLookup_eq_descendRem (t : BlobTrie) (k : Addr64) :
    blobTrieLookup t k = blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold blobTrieLookup
    rw [blobTrieLookupAux_eq_descendRem]

private theorem blobTrieSplitLeaf_mem
    (k k' ek : Addr64) (v' ev : ByteList) :
    ∀ (rem : Nat) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (.leaf ek ev) k = some bs
  | 0, _, h => by
    simp only [blobTrieSplitLeaf, mkRadixKey, blobTrieDescendRem, blobTrieLookupLeaf, blobBucketLookup] at h
    cases h1 : addr64Eq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true => rw [h2] at h; cases h; exact Or.inr (by simp only [blobTrieLookupLeaf, h2])
  | rem + 1, _, h => by
    unfold blobTrieSplitLeaf at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', heq, blobTrieDescendRem, hq] at h
    all_goals
      first
      | exact blobTrieSplitLeaf_mem k k' ek v' ev rem h
      | (rw [blobTrieDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [blobTrieDescendRem_nonBranch _ rem .empty trivial] at h; exact nomatch h)
      | (rw [blobTrieDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h;
         simp only [blobTrieLookupLeaf] at h;
         cases h1 : addr64Eq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩)

private theorem blobTrieDescendRem_insertAux_mem
    (k k' : Addr64) (v' : ByteList) :
    ∀ (rem : Nat) (t : BlobTrie) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieInsertAux (mkRadixKey k') v' rem t)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem t) k = some bs
  | 0, .empty, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey, blobTrieDescendRem, blobTrieLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey, blobTrieDescendRem] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; simp only [blobTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; simp only [blobTrieLookupLeaf, blobBucketLookup] at h
      cases h2 : addr64Eq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : addr64Eq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true =>
          rw [h3] at h; cases h
          exact Or.inr (by simp only [blobTrieDescendRem, blobTrieLookupLeaf, h3])
  | 0, .bucket es, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey, blobTrieDescendRem, blobTrieLookupLeaf] at h
    simp only [blobTrieDescendRem, blobTrieLookupLeaf]
    exact blobBucketLookup_insert_mem k k' v' es h
  | 0, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, .empty, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey] at h
    rw [blobTrieDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [blobTrieLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [blobTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [blobTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      rw [blobTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact blobTrieSplitLeaf_mem k k' ek v' ev (rem + 1) h
  | rem + 1, .bucket es, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey] at h
    rw [blobTrieDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [blobTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [blobTrieLookupLeaf] at h ⊢
    exact blobBucketLookup_insert_mem k k' v' es h
  | rem + 1, .branch c0 c1 c2 c3, _, h => by
    unfold blobTrieInsertAux at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', blobTrieDescendRem, hq] at h ⊢
    all_goals
      first
      | exact blobTrieDescendRem_insertAux_mem k k' v' rem _ h
      | exact Or.inr h

theorem blobTrieLookup_insert_mem (t : BlobTrie) (k k' : Addr64) (v' : ByteList) {bs : ByteList}
    (h : blobTrieLookup (blobTrieInsert t k' v') k = some bs) :
    (k = k' ∧ bs = v') ∨ blobTrieLookup t k = some bs := by
  cases t with
  | empty =>
    unfold blobTrieInsert blobTrieLookup blobTrieLookupLeaf at h
    dsimp only at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.bucket es) h

/-- Retired channel-7 `p.advice` is completely ignored by `VerifyParams.index` and `verify`. -/
theorem index_with_advice (p : VerifyParams) (adv : List (DigestWords × ByteList)) :
    ({ p with advice := adv }).index = p.index := rfl

theorem verify_with_advice (p : VerifyParams) (adv : List (DigestWords × ByteList))
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) :
    verify { p with advice := adv } d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =
      verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 := rfl

/-- For validators `3` and `4`, `checkTrailingEvalRootStore` holds iff `rest = .nil`. -/
theorem checkTrailingEvalRootStore_3_4 {s : Store} {v : Nat} {rest : ByteList}
    (hv : v = 3 ∨ v = 4) :
    checkTrailingEvalRootStore s v rest = true ↔ rest = .nil := by
  rcases hv with rfl | rfl <;> (unfold checkTrailingEvalRootStore; cases rest <;> simp [Nat.beq])

/-- For validators `10` and `11`, `checkTrailingEvalRootStore` holds iff `rest` parses to a
64-byte `eval_root` at EOF whose `AssumptionTree` authenticates in `s.trees` with non-empty
leaves. -/
theorem checkTrailingEvalRootStore_10_11 {s : Store} {v : Nat} {rest : ByteList}
    (hv : v = 10 ∨ v = 11) :
    checkTrailingEvalRootStore s v rest = true ↔
      ∃ (pEval : ParseAddr64) (evalRes : ParseATreeLoad),
        parseAddr64 rest = pEval ∧
        pEval.ok = true ∧
        pEval.rest = .nil ∧
        loadAssumptionTreeStore s pEval.addr = evalRes ∧
        evalRes.ok = true ∧
        evalRes.leaves ≠ .nil := by
  rcases hv with rfl | rfl <;>
  · unfold checkTrailingEvalRootStore
    dsimp only
    constructor
    · intro h
      cases hp : parseAddr64 rest with
      | mk ok addr r =>
        rw [hp] at h; dsimp only at h
        cases ok with
        | false => exact nomatch h
        | true =>
          cases r with
          | cons _ _ => exact nomatch h
          | nil =>
            dsimp only at h
            cases he : loadAssumptionTreeStore s addr with
            | mk eok leaves =>
              rw [he] at h; dsimp only at h
              cases eok with
              | false => exact nomatch h
              | true =>
                cases leaves with
                | nil => exact nomatch h
                | cons a as =>
                  exact ⟨⟨true, addr, .nil⟩, ⟨true, .cons a as⟩, rfl, rfl, rfl, he, rfl,
                    by intro hc; cases hc⟩
    · rintro ⟨pEval, evalRes, hp, hok, hr, he, heok, hne⟩
      rw [hp, hok, hr]
      dsimp only
      rw [he, heok]
      cases hl : evalRes.leaves with
      | nil => exact absurd hl hne
      | cons _ _ => rfl

-- Negative control: validator 10 rejects an unauthenticated eval_root in an empty store.
#guard checkTrailingEvalRootStore default 10 (addr64ToByteList { lo := { w0 := 1, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }) == false

-- Negative control: validator 10 rejects an authenticated empty AssumptionTree (0xE2 0x01).
#guard
  let emptyTree : ByteList := .cons 226 (.cons 1 .nil)
  let root := zeroAddr64
  let p : VerifyParams := { claim := .nil, trees := [(root.lo, emptyTree)] }
  checkTrailingEvalRootStore p.index 10 (addr64ToByteList root) == false

-- Positive control: validator 10 accepts an authenticated 1-leaf eval_root tree.
#guard
  let leaf : Addr64 := { lo := { w0 := 42, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let treeBytes : ByteList := .cons 226 (.cons 0 (addr64ToByteList leaf))
  let root := hashLeaf65Pure leaf
  let p : VerifyParams := { claim := .nil, trees := [(root.lo, treeBytes)] }
  checkTrailingEvalRootStore p.index 10 (addr64ToByteList root) == true

-- Finding 23 (Beta-12) & Finding 24 (Beta-13) Layer 3 Store regression controls:
-- collectAssumedNodeStore rejects assumed .dPrj into B_EMPTY (both basis-role & non-basis)
-- AND rejects assumed .rPrj 0 MR bound to basis role 15 (.emptyRec).
#guard
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let falseAddr : Addr64 := { lo := { w0 := 101, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let bEmptyAddr : Addr64 := { lo := { w0 := 201, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let punitAddr : Addr64 := { lo := { w0 := 202, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let mrAddr : Addr64 := { lo := { w0 := 203, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let emptyInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let evilThm : WDef := { kind := .thm, safety := .safe, assertsCode := 0, lvls := 0, typ := .ref 0 .nil, value := .sort 0 }
  let bEmptyC : WConstant := { info := .muts [.indc emptyInd, .defn evilThm], sharing := [], refs := [falseAddr], univs := [.succ .zero], binders := [] }
  let evilDPrjAddr := mutMemberProjAddr b2m16PureAddr64 bEmptyAddr 1 (.defn evilThm)
  let evilDPrjPC : ParsedWConst := { c := mkProjWC (.dPrj 1 bEmptyAddr), usedRefs := emptyWConstRefs, refsExact := false }
  let rEvil : WRec := {
    k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
    typ := .all (.ref 0 (.cons 0 .nil)) (.ref 1 .nil),
    rules := [{ fields := 0, rhs := .sort 0 }]
  }
  let mrC : WConstant := { info := .muts [.recr rEvil, .recr rEvil], sharing := [], refs := [punitAddr, falseAddr], univs := [.zero], binders := [] }
  let mrEvilAddr := mutMemberProjAddr b2m16PureAddr64 mrAddr 0 (.recr rEvil)
  let mrEvilPC : ParsedWConst := { c := mkProjWC (.rPrj 0 mrAddr), usedRefs := emptyWConstRefs, refsExact := false }
  let rtF23 : WRoleTable := { version := 4, bound := [], evidence := [], byAddr := addrNatInsert .empty evilDPrjAddr 16 }
  let rtF24 : WRoleTable := { version := 4, bound := [], evidence := [], byAddr := addrNatInsert (addrNatInsert .empty punitAddr 12) mrEvilAddr 16 }
  let stSeed : LoadedEnv :=
    recordLoadedConst { addr := bEmptyAddr, c := bEmptyC, hintTag := 0 }
      (recordLoadedConst { addr := mrAddr, c := mrC, hintTag := 0 } default)
  lookupRoleByAddr rtF23 evilDPrjAddr == some .emptyRec &&
  lookupRoleByAddr rtF24 mrEvilAddr == some .emptyRec &&
  !(collectAssumedNodeStore default rtF23 .empty evilDPrjAddr evilDPrjPC false stSeed []).ok &&
  !(collectAssumedNodeStore default default .empty evilDPrjAddr evilDPrjPC false stSeed []).ok &&
  !(collectAssumedNodeStore default rtF24 .empty mrEvilAddr mrEvilPC false stSeed []).ok

-- Retired channel-7 & uniform assumed-inductive Store regression controls:
-- 1. `VerifyParams.index` is strictly invariant to arbitrary `p.advice`.
-- 2. `collectAssumedNodeStore` & `buildAssumedMutsIndCis` install uniform `IndCaps` (`all`/`nparams`/`ctors`)
--    on assumed inductive blocks without channel-7 advice or container preloading.
#guard
  let fakeAddr : Addr64 := { lo := { w0 := 313, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }, hi := zeroDigestWords }
  let fakeCtor : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := .recur 0 .nil }
  let fakeInd : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [fakeCtor] }
  let bFakeMs : List WMutConst := [.indc fakeInd]
  let bFakeC : WConstant :=
    { info := .muts bFakeMs, sharing := [], refs := [], univs := [.zero, .succ .zero], binders := [] }
  let bFakePC : ParsedWConst := { c := bFakeC, usedRefs := emptyWConstRefs, refsExact := false }
  let stEmpty : LoadedEnv := recordLoadedConst { addr := fakeAddr, c := bFakeC, hintTag := 0 } default
  let p0 : VerifyParams := { claim := .cons 1 .nil }
  let pAdv : VerifyParams := { p0 with advice := [(fakeAddr.lo, .cons 99 .nil)] }
  pAdv.index == p0.index &&
  (collectAssumedNodeStore default default .empty fakeAddr bFakePC false default []).ok &&
  (match buildAssumedMutsIndCis default b2m16PureAddr64 stEmpty fakeAddr bFakeC bFakeMs .empty with
   | some [.indInfo _ caps, .ctorInfo _ _ _, .projInfo ..] =>
     !caps.all.isEmpty && !caps.ctors.isEmpty && caps.eta && caps.unitlike
   | _ => false)

/-! ## Section 4: Unconditional `B2M16Linear` ↔ `Address.b2m16Pure` & Legacy `Blake3Linear` Bridges -/

/-- Unconditional extensional equality between `b2m16PureBytes` (`B2M16Linear`) and
`Address.b2m16Pure` on EVERY `Wire.ByteList`. -/
theorem b2m16PureBytes_eq_root (bs : ByteList) :
    byteArrayOfByteList (b2m16PureBytes bs) =
      (Address.b2m16Pure (byteArrayOfByteList bs)).hash :=
  B2M16Linear.b2m16LinearByteList_eq_root bs

private theorem popWordLE_prependWordLE_lt32 {w : Nat} (hw : w < 4294967296) (rest : ByteList) :
    popWordLE (prependWordLE w rest) = { ok := true, word := w, rest := rest } := by
  unfold popWordLE prependWordLE packWordLE splitWord4
  dsimp only
  have hrecon :
      Nat.mod w 256 +
        256 * (Nat.mod (Nat.div w 256) 256 +
          256 * (Nat.mod (Nat.div (Nat.div w 256) 256) 256 +
            256 * Nat.mod (Nat.div (Nat.div (Nat.div w 256) 256) 256) 256)) = w := by
    change w % 256 + 256 * ((w / 256) % 256 + 256 * (((w / 256) / 256) % 256 +
      256 * ((((w / 256) / 256) / 256) % 256))) = w
    omega
  rw [hrecon]

private theorem u64_div_mod32_lt (w : UInt64) : Nat.div w.toNat two32 < 4294967296 := by
  have hw := w.toNat_lt
  unfold two32
  change w.toNat / 4294967296 < 4294967296
  omega

private theorem u64_mod_mod32_lt (w : UInt64) : Nat.mod w.toNat two32 < 4294967296 := by
  unfold two32
  exact Nat.mod_lt w.toNat (by decide)

private theorem u64_div_mod32_mod_eq (w : UInt64) :
    Nat.mod (Nat.div w.toNat two32) two32 = Nat.div w.toNat two32 :=
  Nat.mod_eq_of_lt (u64_div_mod32_lt w)

/-- Unconditional byte-list equality between `addr64ToByteList (addr64OfDigest64Words ...)` and
`B2M16Linear.digest64WordsToByteList` on every `Cryptix.CertiBlake2b.Digest64`. -/
theorem addr64ToByteList_ofDigest (d : Cryptix.CertiBlake2b.Digest64) :
    addr64ToByteList (addr64OfDigest64Words (B2M16Linear.digest64WordsOfDigest d)) =
      B2M16Linear.digest64WordsToByteList (B2M16Linear.digest64WordsOfDigest d) := by
  unfold addr64ToByteList prependAddr64 prependDigestWords addr64OfDigest64Words
    B2M16Linear.digest64WordsToByteList B2M16Linear.prependDigest64Words
    B2M16Linear.prependWord64LE B2M16Linear.digest64WordsOfDigest B2M16Linear.mod32
  simp only [u64_div_mod32_mod_eq]
  rfl

/-- Unconditional round-trip law: `addr64OfByteList (addr64ToByteList (addr64OfDigest64Words ...))`
recovers the exact `Addr64`. -/
theorem addr64OfByteList_toByteList_ofDigest (d : Cryptix.CertiBlake2b.Digest64) :
    addr64OfByteList (addr64ToByteList (addr64OfDigest64Words (B2M16Linear.digest64WordsOfDigest d))) =
      addr64OfDigest64Words (B2M16Linear.digest64WordsOfDigest d) := by
  unfold addr64OfByteList parseAddr64 parseAddrWords addr64ToByteList prependAddr64
    prependDigestWords addr64OfDigest64Words B2M16Linear.digest64WordsOfDigest
  simp only [u64_div_mod32_mod_eq, popWordLE_prependWordLE_lt32 (u64_mod_mod32_lt _),
    popWordLE_prependWordLE_lt32 (u64_div_mod32_lt _)]

/-- Unconditional round-trip law: `b2m16PureAddr64 bs` equals `addr64OfByteList (b2m16PureBytes bs)`. -/
theorem b2m16PureAddr64_eq_addr64OfByteList (bs : ByteList) :
    b2m16PureAddr64 bs = addr64OfByteList (b2m16PureBytes bs) := by
  rw [b2m16PureAddr64_eq_words]
  unfold b2m16PureBytes B2M16Linear.b2m16LinearByteList
  rw [B2M16Linear.b2m16LinearByteListWords_eq_root, ← addr64ToByteList_ofDigest,
      addr64OfByteList_toByteList_ofDigest]

/-- Unconditional 64-byte `Address` identity: `addressOfAddr64 (b2m16PureAddr64 bs)` equals
live `Address.b2m16Pure (byteArrayOfByteList bs)` (and `Address.blake3Pure`) on EVERY `ByteList`. -/
theorem addressOfAddr64_b2m16PureAddr64 (bs : ByteList) :
    addressOfAddr64 (b2m16PureAddr64 bs) = Address.b2m16Pure (byteArrayOfByteList bs) := by
  rw [b2m16PureAddr64_eq_words]
  unfold addressOfAddr64 addressOfByteList
  rw [B2M16Linear.b2m16LinearByteListWords_eq_root, addr64ToByteList_ofDigest,
      B2M16Linear.digest64WordsToByteList_ofDigest]
  show Address.mk (byteArrayOfByteList (byteListOfByteArray
      (Cryptix.B2M16.root (byteArrayOfByteList bs)).toBytes)) =
    Address.b2m16Pure (byteArrayOfByteList bs)
  have hrt : ∀ ba : ByteArray, byteArrayOfByteList (byteListOfByteArray ba) = ba := by
    intro ⟨⟨xs⟩⟩
    have h1 : ∀ l : List UInt8, byteListToUInt8List (byteListOfUInt8List l) = l := by
      intro l; induction l with
      | nil => rfl
      | cons b rest ih => simp [byteListOfUInt8List, byteListToUInt8List, UInt8.ofNat_toNat, ih]
    simp [byteListOfByteArray, byteArrayOfByteList, h1]
  rw [hrt]
  rfl

/-- First 32-byte half `(b2m16PureAddr64 bs).lo` matches `digestWordsOfByteList (b2m16PureBytes bs)`. -/
theorem b2m16PureAddr64_lo_eq (bs : ByteList) :
    (b2m16PureAddr64 bs).lo = digestWordsOfByteList (b2m16PureBytes bs) := by
  rw [b2m16PureAddr64_eq_words]
  unfold b2m16PureBytes B2M16Linear.b2m16LinearByteList
  rw [B2M16Linear.b2m16LinearByteListWords_eq_root, ← addr64ToByteList_ofDigest]
  unfold digestWordsOfByteList parseAddrWords addr64ToByteList prependAddr64 prependDigestWords
    addr64OfDigest64Words B2M16Linear.digest64WordsOfDigest
  simp only [u64_div_mod32_mod_eq, popWordLE_prependWordLE_lt32 (u64_mod_mod32_lt _),
    popWordLE_prependWordLE_lt32 (u64_div_mod32_lt _)]

/-- info: 'IxCCAiur.IxVM.b2m16PureBytes_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms b2m16PureBytes_eq_root

/-- info: 'IxCCAiur.IxVM.b2m16PureAddr64_eq_addr64OfByteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms b2m16PureAddr64_eq_addr64OfByteList

/-- info: 'IxCCAiur.IxVM.addressOfAddr64_b2m16PureAddr64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addressOfAddr64_b2m16PureAddr64

/-- info: 'IxCCAiur.IxVM.b2m16PureAddr64_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms b2m16PureAddr64_lo_eq

/-- Legacy unconditional extensional equality between `blake3PureBytes` (`Blake3Linear`) and
`Blake3.Pure.digest` on EVERY `Wire.ByteList`. -/
theorem blake3PureBytes_eq_digest_all (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList :=
  Blake3Linear.blake3LinearByteList_eq_digest_all bs

/-- Unconditional extensional equality between `blake3PureBytes` and pure 32-byte
`Blake3.Pure.hash` on EVERY `Wire.ByteList` (v0.5 32-byte BLAKE3 boundary). -/
theorem blake3PureBytes_eq_ixcc (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfByteArray (Blake3.Pure.hash (byteArrayOfByteList bs)).val := by
  rw [blake3PureBytes_eq_digest_all]
  rfl

private theorem popWordLE_prependWordLE_u32 (w : UInt32) (rest : ByteList) :
    popWordLE (prependWordLE w.toNat rest) = { ok := true, word := w.toNat, rest := rest } := by
  unfold popWordLE prependWordLE packWordLE splitWord4
  dsimp only
  have hlt : w.toNat < 4294967296 := w.toNat_lt
  have hrecon :
      Nat.mod w.toNat 256 +
        256 * (Nat.mod (Nat.div w.toNat 256) 256 +
          256 * (Nat.mod (Nat.div (Nat.div w.toNat 256) 256) 256 +
            256 * Nat.mod (Nat.div (Nat.div (Nat.div w.toNat 256) 256) 256) 256)) = w.toNat := by
    change w.toNat % 256 +
        256 * ((w.toNat / 256) % 256 +
          256 * (((w.toNat / 256) / 256) % 256 +
            256 * ((((w.toNat / 256) / 256) / 256) % 256))) = w.toNat
    omega
  rw [hrecon]

private theorem digestWordsOfByteList_toByteList_ofCV (cv : Blake3.Pure.CV) :
    digestWordsOfByteList (digestWordsToByteList (Blake3Linear.digestWordsOfCV cv)) =
      Blake3Linear.digestWordsOfCV cv := by
  unfold digestWordsOfByteList parseAddrWords digestWordsToByteList prependDigestWords
    Blake3Linear.digestWordsOfCV
  simp only [popWordLE_prependWordLE_u32]

/-- Unconditional round-trip law: `blake3PureWords bs` equals
`digestWordsOfByteList (blake3PureBytes bs)` on EVERY `Wire.ByteList`. -/
theorem blake3PureWords_eq_digestWordsOfByteList (bs : ByteList) :
    blake3PureWords bs = digestWordsOfByteList (blake3PureBytes bs) := by
  unfold blake3PureWords blake3PureBytes Blake3Linear.blake3LinearByteList
  rw [Blake3Linear.blake3LinearByteListWords_eq_U8, Blake3Linear.blake3LinearWords_eq_rootCV]
  exact (digestWordsOfByteList_toByteList_ofCV _).symm

/-- Unconditional extensional equality between `blake3PureWords` and the 32-byte
`digestWordsOfByteList (byteListOfByteArray (Blake3.Pure.hash ...).val)` expression. -/
theorem blake3PureWords_eq_ixcc (bs : ByteList) :
    blake3PureWords bs =
      digestWordsOfByteList
        (byteListOfByteArray (Blake3.Pure.hash (byteArrayOfByteList bs)).val) := by
  rw [blake3PureWords_eq_digestWordsOfByteList, blake3PureBytes_eq_ixcc]

/-- info: 'IxCCAiur.IxVM.blake3PureBytes_eq_digest_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3PureBytes_eq_digest_all

/-- info: 'IxCCAiur.IxVM.blake3PureBytes_eq_ixcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3PureBytes_eq_ixcc

/-- info: 'IxCCAiur.IxVM.blake3PureWords_eq_digestWordsOfByteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3PureWords_eq_digestWordsOfByteList

/-- info: 'IxCCAiur.IxVM.blake3PureWords_eq_ixcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3PureWords_eq_ixcc

end IxCCAiur.IxVM
