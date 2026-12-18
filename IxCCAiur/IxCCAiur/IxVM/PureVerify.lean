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
def hashLeaf33Pure (a : DigestWords) : DigestWords :=
  blake3PureWords (.cons 0 (digestWordsToByteList a))

/-- Hash a 65-byte Merkle internal node (`0x01 || l32 || r32`) via pure `blake3PureWords`. -/
def hashNode65Pure (l r : DigestWords) : DigestWords :=
  blake3PureWords (.cons 1 (prependDigestWords l (digestWordsToByteList r)))

/-- First-order `AssumptionTree` Merkle body parser using pure `blake3PureWords`. -/
def parseATreeBodyPure : Nat → ByteList → ParseATreeWords
  | 0, s => { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let fail : ParseATreeWords := { ok := false, rootHash := zeroDigestWords, leaves := .nil, rest := s }
    match s with
    | .nil => fail
    | .cons tag rest =>
      match Nat.beq tag 0 with
      | true =>
        let pA := parseAddrWords rest
        match pA.ok with
        | false => fail
        | true =>
          let h := hashLeaf33Pure pA.addr
          { ok := true, rootHash := h, leaves := .cons pA.addr .nil, rest := pA.rest }
      | false =>
        match Nat.beq tag 1 with
        | true => { ok := true, rootHash := zeroDigestWords, leaves := .nil, rest := rest }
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
                let h := hashNode65Pure pL.rootHash pR.rootHash
                { ok := true, rootHash := h,
                  leaves := digestWordsListAppend pL.leaves pR.leaves, rest := pR.rest }

/-- Load and Merkle-authenticate an `AssumptionTree` from `s.trees`. -/
def loadAssumptionTreeStore (s : Store) (rootAddr : DigestWords) : ParseATreeLoad :=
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
            match digestWordsEq p.rootHash rootAddr with
            | true => { ok := true, leaves := p.leaves }
            | false => { ok := false, leaves := .nil }

/-- Authenticate optional user-axioms tree from `s.trees`. -/
def axiomsTreeOkStore (s : Store) (hasAxioms : Bool) (axiomsAddr : DigestWords) : Bool :=
  match hasAxioms with
  | false => true
  | true => (loadAssumptionTreeStore s axiomsAddr).ok

/-- Check trailing claim bytes after `optAsm`: validators `10`/`11` must carry a 32-byte
`eval_root` before EOF whose `AssumptionTree` authenticates in `s.trees` with non-empty leaves;
validators `3`/`4` must end immediately at EOF. -/
def checkTrailingEvalRootStore (s : Store) (validator : Nat) (rest : ByteList) : Bool :=
  match Nat.beq validator 10 || Nat.beq validator 11 with
  | true =>
    let pEval := parseAddrWords rest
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
def loadRoleTableStore (s : Store) (bindingAddr : DigestWords) : Option WRoleTable :=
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
    let pTree := parseAddrWords payload
    match pTree.ok with
    | false => 0
    | true =>
      let pTarget := parseAddrWords pTree.rest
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
            match digestWordsInList pTarget.addr tRes.leaves with
            | true => 1
            | false => 0

/-- Variant 6 (`Reveal`, `validator == 0`) verifier over `Store`. -/
def verifyRevealStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 0 with
  | false => 0
  | true =>
    let pComm := parseAddrWords payload
    match pComm.ok with
    | false => 0
    | true =>
      let pInfo := parseRevealInfo pComm.rest
      match pInfo.ok with
      | false => 0
      | true =>
        let pBind := parseOptAddrWords pInfo.rest
        match pBind.ok with
        | false => 0
        | true =>
          match pBind.rest with
          | .cons _ _ => 0
          | .nil =>
            match s.readConst pComm.addr with
            | none => 0
            | some cBytes =>
              match verifyRevealStreamWith blake3PureWords cBytes pInfo.val pBind.hasAddr pBind.addr with
              | true => 1
              | false => 0

def constHintTagStore (s : Store) (addr : DigestWords) : WConstInfo → Nat
  | .defn d =>
    match d.kind with
    | .defn => s.readHint addr
    | .opaq => 0
    | .thm => 0
  | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. | .muts _ => 0

def loadBlobsStore (s : Store) : List DigestWords → BlobTrie → Option BlobTrie
  | [], acc => some acc
  | a :: rest, acc =>
    match blobTrieLookup acc a with
    | some _ => loadBlobsStore s rest acc
    | none =>
      match s.readBlob a with
      | none => none
      | some bs => loadBlobsStore s rest (blobTrieInsert acc a bs)

def loadOneEvConstStore (s : Store) (rt : WRoleTable) (addr : DigestWords) (st : LoadedEnv) :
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
            let baseDeps := listAppendDigestWords cDeps litDeps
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
                          childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) }
            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .muts _ =>
              { ok := true, st := st1, childDeps := baseDeps }

def loadEvProofsStore (s : Store) (rt : WRoleTable) : List DigestWords → LoadedEnv → EvProofLoad
  | [], st => { ok := true, st := st, childDeps := [] }
  | pAddr :: rest, st =>
    let r1 := loadOneEvConstStore s rt pAddr st
    match r1.ok with
    | false => { ok := false, st := st, childDeps := [] }
    | true =>
      let r2 := loadEvProofsStore s rt rest r1.st
      match r2.ok with
      | false => { ok := false, st := st, childDeps := [] }
      | true => { ok := true, st := r2.st, childDeps := listAppendDigestWords r1.childDeps r2.childDeps }

/-- Verify that no role-bound address in `bs` (`rt.bound`) is remapped by channel-7 `modelKeys`. -/
def noRoleBoundInModelKeys (mk : AddrModelTrie) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match addrModelLookup mk b.addr with
    | some _ => false
    | none => noRoleBoundInModelKeys mk rest

def loadBlockCachedStore (s : Store) (st : LoadedEnv) (blockAddr : DigestWords) :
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

/-- Fail-closed preload of candidate nested-container refs into `st.consts` from `s : Store`. -/
def preloadBlockRefsStore (s : Store) (st : LoadedEnv) : List DigestWords → Option LoadedEnv
  | [] => some st
  | a :: rest =>
    match constTrieLookup st.consts a with
    | some _ => preloadBlockRefsStore s st rest
    | none =>
      match loadBlockCachedStore s st a with
      | some p => preloadBlockRefsStore s p.2 rest
      | none => none

def loadConstForWitStore (s : Store) (consts : ConstTrie) (addr : DigestWords) :
    Option (LoadedConst × ConstTrie) :=
  match constTrieLookup consts addr with
  | some lc =>
    match wConstIsNonDefnDefn lc.c.info with
    | false => some (lc, consts)
    | true =>
      match s.readConst addr with
      | none => none
      | some bs =>
        match parseWConstantWithRefs bs with
        | none => none
        | some pc =>
          let lcFull : LoadedConst :=
            { addr, c := pc.c, hintTag := lc.hintTag, usedRefs := pc.usedRefs, refsExact := pc.refsExact }
          some (lcFull, constTrieInsert consts addr lcFull)
  | none =>
    match s.readConst addr with
    | none => none
    | some bs =>
      match parseWConstantWithRefs bs with
      | none => none
      | some pc =>
        let lc : LoadedConst :=
          { addr, c := pc.c, hintTag := 0, usedRefs := pc.usedRefs, refsExact := pc.refsExact }
        some (lc, constTrieInsert consts addr lc)

def preloadConstsForWitStore (s : Store) (consts : ConstTrie) : List DigestWords → Option ConstTrie
  | [] => some consts
  | a :: rest =>
    match constTrieLookup consts a with
    | some _ => preloadConstsForWitStore s consts rest
    | none =>
      match loadConstForWitStore s consts a with
      | none => none
      | some p => preloadConstsForWitStore s p.2 rest

def blockIsModeledWithPreloadStore (s : Store) (st : LoadedEnv) (blockAddr : DigestWords) :
    Option (Bool × LoadedEnv) :=
  match constTrieLookup st.consts blockAddr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match mutsHasIndc ms with
      | false => some (false, st)
      | true =>
        match Nat.ble 2 (mutsIndcCount ms) with
        | true => some (true, st)
        | false =>
          match Nat.beq (mutsIndcCount ms) 1 with
          | false => some (false, st)
          | true =>
            match collectNestedContainerRefs blake3PureWords blockAddr lc.c ms with
            | none => none
            | some candRefs =>
              match preloadBlockRefsStore s st candRefs with
              | none => none
              | some st1 =>
                match blockIsModeled blake3PureWords st1 blockAddr lc.c ms with
                | none => none
                | some b => some (b, st1)
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
      some (false, st)

def walkModelDepPathAuxStore (s : Store) (consts : ConstTrie) (cur : DigestWords) :
    List Nat → Option (DigestWords × ConstTrie)
  | [] => some (cur, consts)
  | step :: rest =>
    match loadConstForWitStore s consts cur with
    | none => none
    | some pLC =>
      let lc := pLC.1
      let consts1 := pLC.2
      match Nat.beq step 0 with
      | true =>
        match wConstOwnerBlock? lc.c.info with
        | none => none
        | some b => walkModelDepPathAuxStore s consts1 b rest
      | false =>
        let refIdx := Nat.sub step 1
        match natListContains refIdx (constUsedRefsOf lc) with
        | false => none
        | true =>
          match nthDigestWords? lc.c.refs refIdx with
          | none => none
          | some next => walkModelDepPathAuxStore s consts1 next rest

def walkModelDepPathStore (s : Store) (consts : ConstTrie) (blk : DigestWords) (steps : List Nat) :
    Option (DigestWords × ConstTrie) :=
  match steps with
  | [] => none
  | _ :: _ => walkModelDepPathAuxStore s consts blk steps

def recMatchesBlockStore (s : Store) (consts : ConstTrie) (rc : WConstant) (r : WRec)
    (iblock : DigestWords) : Option ConstTrie :=
  let candOpt := match wRecFirstMotiveIndAddr? rc r with
    | some a => some a
    | none => wRecMajorIndAddr? rc r
  match candOpt with
  | none => none
  | some iPrjAddr =>
    match loadConstForWitStore s consts iPrjAddr with
    | none => none
    | some pM =>
      match pM.1.c.info with
      | .iPrj _ mBlk =>
        match digestWordsEq mBlk iblock with
        | true => some pM.2
        | false => none
      | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => none

def verifyOneModelWitnessStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (w : ModelWitness) (includeContainerRec : Bool := false) : Option (AddrNatTrie × ConstTrie) :=
  match w with
  | .basisRole x =>
    match addrIsModelBasisRole rt x with
    | false => none
    | true =>
      match loadConstForWitStore s consts x with
      | none => none
      | some pX =>
        let asm1 := addrSetInsert asmAcc x
        match wConstOwnerBlock? pX.1.c.info with
        | some b => some (addrSetInsert asm1 b, pX.2)
        | none => some (asm1, pX.2)
  | .depPath x steps =>
    match walkModelDepPathStore s consts blk steps with
    | none => none
    | some pWalk =>
      match digestWordsEq pWalk.1 x with
      | false => none
      | true =>
        match loadConstForWitStore s pWalk.2 x with
        | none => none
        | some pX =>
          let info := pX.1.c.info
          match wConstInfoIsMuts info with
          | true => none
          | false =>
            match wConstOwnerBlock? info with
            | none => some (addrSetInsert asmAcc x, pX.2)
            | some b =>
              match loadConstForWitStore s pX.2 b with
              | none => none
              | some pB =>
                match wConstIsValidProjInBlock info pB.1.c with
                | false => none
                | true => some (addrSetInsert (addrSetInsert asmAcc x) b, pB.2)
  | .containerRec x steps =>
    match walkModelDepPathStore s consts blk steps with
    | none => none
    | some pWalk =>
      let iblock := pWalk.1
      match loadConstForWitStore s pWalk.2 iblock with
      | none => none
      | some pIB =>
        let ibLC := pIB.1
        match ibLC.c.info with
        | .muts ms =>
          match mutsHasIndc ms && wMutConstsNoDefn ms with
          | false => none
          | true =>
            match loadConstForWitStore s pIB.2 x with
            | none => none
            | some pX =>
              let xLC := pX.1
              match wConstIsUnsafe xLC.c with
              | true => none
              | false =>
                let ibRefsTree := buildIdxDigestTree ibLC.c.refs
                match resolveRefAddrsTree ibRefsTree (constUsedRefsOf ibLC) with
                | none => none
                | some ibDeps =>
                  let asmBase := addrSetInsertList (addrSetInsert asmAcc iblock) ibDeps
                  let asmWithProjs := insertBlockIndCtorProjs blake3PureWords iblock 0 asmBase ms
                  match xLC.c.info with
                  | .rPrj idx rBlk =>
                    match digestWordsEq rBlk iblock with
                    | true =>
                      -- Inline `.recr` in `iblock`: enforce F51 (1-inductive non-modeled only).
                      match Nat.beq (mutsIndcCount ms) 1 with
                      | false => none
                      | true =>
                        match collectNestedContainerRefs blake3PureWords iblock ibLC.c ms with
                        | none => none
                        | some candRefs =>
                          match preloadConstsForWitStore s pX.2 candRefs with
                          | none => none
                          | some constsPre =>
                            match blockIsModeled blake3PureWords { (default : LoadedEnv) with consts := constsPre } iblock ibLC.c ms with
                            | none => none
                            | some true => none
                            | some false =>
                              match nthMutConst? idx ms with
                              | some (.recr _) => some (addrSetInsert asmWithProjs x, constsPre)
                              | some (.indc _) | some (.defn _) | none => none
                    | false =>
                      -- Separate pure-recursor block: `iblock` may be modeled (provided `!mutsHasRecr ms`).
                      match mutsHasRecr ms with
                      | true => none
                      | false =>
                        match loadConstForWitStore s pX.2 rBlk with
                        | none => none
                        | some pRB =>
                          match wConstIsUnsafe pRB.1.c with
                          | true => none
                          | false =>
                            match pRB.1.c.info with
                            | .muts rms =>
                              match !mutsHasIndc rms && wMutConstsNoDefn rms with
                              | false => none
                              | true =>
                                match nthMutConst? idx rms with
                                | some (.recr r) =>
                                  match recMatchesBlockStore s pRB.2 pRB.1.c r iblock with
                                  | some consts' =>
                                    let asmOut := match includeContainerRec with
                                      | true => addrSetInsert (addrSetInsert asmWithProjs x) rBlk
                                      | false => asmWithProjs
                                    some (asmOut, consts')
                                  | none => none
                                | some (.indc _) | some (.defn _) | none => none
                            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
                              none
                  | .recr r =>
                    match mutsHasRecr ms with
                    | true => none
                    | false =>
                      match recMatchesBlockStore s pX.2 xLC.c r iblock with
                      | some consts' =>
                        let asmOut := match includeContainerRec with
                          | true => addrSetInsert asmWithProjs x
                          | false => asmWithProjs
                        some (asmOut, consts')
                      | none => none
                  | .defn _ | .axio _ | .quot _ | .cPrj .. | .iPrj .. | .dPrj .. | .muts _ => none
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none
  | .memberProj x steps idx c1 =>
    match walkModelDepPathStore s consts blk steps with
    | none => none
    | some pWalk =>
      let iblock := pWalk.1
      match loadConstForWitStore s pWalk.2 iblock with
      | none => none
      | some pIB =>
        match pIB.1.c.info with
        | .muts ms =>
          match nthMutIndc? idx ms with
          | none => none
          | some ind =>
            let expectedOpt : Option DigestWords :=
              match Nat.beq c1 0 with
              | true => some (mutMemberProjAddr blake3PureWords iblock idx (.indc ind))
              | false =>
                let cidx := Nat.sub c1 1
                match wCtorsHasCidx cidx ind.ctors with
                | true => some (mutCtorProjAddr blake3PureWords iblock idx cidx)
                | false => none
            match expectedOpt with
            | none => none
            | some expected =>
              match digestWordsEq expected x with
              | false => none
              | true => some (addrSetInsert (addrSetInsert asmAcc x) iblock, pIB.2)
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

def verifyModelWitnessesStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie)
    (ws : List ModelWitness) (includeContainerRec : Bool := false) :
    Option (AddrNatTrie × ConstTrie) :=
  match ws with
  | [] => some (asmAcc, consts)
  | w :: rest =>
    match verifyOneModelWitnessStore s rt blk asmAcc consts w includeContainerRec with
    | none => none
    | some p => verifyModelWitnessesStore s rt blk p.1 p.2 rest includeContainerRec

def collectProjOwnerBlocksStore (s : Store) (consts : ConstTrie) (acc : AddrNatTrie) :
    List DigestWords → Option (AddrNatTrie × ConstTrie)
  | [] => some (acc, consts)
  | a :: rest =>
    match loadConstForWitStore s consts a with
    | none => none
    | some pLC =>
      let acc' := match pLC.1.c.info with
        | .iPrj _ pb => addrSetInsert acc pb
        | .cPrj _ _ pb => addrSetInsert acc pb
        | .rPrj _ pb => addrSetInsert acc pb
        | .dPrj _ _ | .defn _ | .recr _ | .axio _ | .quot _ | .muts _ => acc
      collectProjOwnerBlocksStore s pLC.2 acc' rest

def collectWitnessContainerRefBlocksStore (s : Store) (blk : DigestWords) (consts : ConstTrie)
    (acc : AddrNatTrie) : List ModelWitness → Option (AddrNatTrie × ConstTrie)
  | [] => some (acc, consts)
  | w :: rest =>
    match w with
    | .containerRec _ steps =>
      match walkModelDepPathStore s consts blk steps with
      | none => none
      | some pWalk =>
        match loadConstForWitStore s pWalk.2 pWalk.1 with
        | none => none
        | some pIB =>
          let ibRefsTree := buildIdxDigestTree pIB.1.c.refs
          match resolveRefAddrsTree ibRefsTree (constUsedRefsOf pIB.1) with
          | none => none
          | some ibDeps =>
            match collectProjOwnerBlocksStore s pIB.2 acc ibDeps with
            | none => none
            | some pRB => collectWitnessContainerRefBlocksStore s blk pRB.2 pRB.1 rest
    | .basisRole _ | .depPath _ _ | .memberProj .. =>
      collectWitnessContainerRefBlocksStore s blk consts acc rest

def checkAdviceRefListStore (s : Store) (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie
  | [] => some consts
  | d :: rest =>
    match addrSetContains allowedRefs d || addrSetContains newAdvSet d with
    | true => checkAdviceRefListStore s allowedRefs refBlocks newAdvSet consts rest
    | false =>
      match loadConstForWitStore s consts d with
      | none => none
      | some pD =>
        match ownerInAdvice newAdvSet pD.1.c.info with
        | true => checkAdviceRefListStore s allowedRefs refBlocks newAdvSet pD.2 rest
        | false =>
          let inRefBlk : Bool := match pD.1.c.info with
            | .iPrj _ pb => addrSetContains refBlocks pb
            | .cPrj _ _ pb => addrSetContains refBlocks pb
            | .rPrj _ _ | .dPrj _ _ | .defn _ | .recr _ | .axio _ | .quot _ | .muts _ => false
          match inRefBlk with
          | true => checkAdviceRefListStore s allowedRefs refBlocks newAdvSet pD.2 rest
          | false => none

def checkAdviceAddrsClosureStore (s : Store) (allowedRefs refBlocks newAdvSet : AddrNatTrie)
    (consts : ConstTrie) : List DigestWords → Option ConstTrie
  | [] => some consts
  | a :: rest =>
    match loadConstForWitStore s consts a with
    | none => none
    | some pA =>
      let aLC := pA.1
      let isAxOrQuot : Bool := match aLC.c.info with
        | .axio _ | .quot _ => true
        | .defn _ | .recr _ | .iPrj .. | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ => false
      match wConstIsUnsafe aLC.c || isAxOrQuot with
      | true => none
      | false =>
        let refsTree := buildIdxDigestTree aLC.c.refs
        match resolveRefAddrsTree refsTree (constUsedRefsOf aLC) with
        | none => none
        | some cDeps =>
          let allDeps := match wConstOwnerBlock? aLC.c.info with
            | some ob => ob :: cDeps
            | none => cDeps
          match checkAdviceRefListStore s allowedRefs refBlocks newAdvSet pA.2 allDeps with
          | none => none
          | some consts1 =>
            checkAdviceAddrsClosureStore s allowedRefs refBlocks newAdvSet consts1 rest

def loadModelAdviceStore (s : Store) (rt : WRoleTable) (blockAddr : DigestWords) (st : LoadedEnv)
    (asmSet : AddrNatTrie := .empty) : ModelAdviceStep :=
  let fail : ModelAdviceStep := { ok := false, st := st, nextWork := [] }
  match constTrieLookup st.consts blockAddr with
  | none => fail
  | some lc =>
    match lc.c.info with
    | .muts ms =>
      match blockIsModeled blake3PureWords st blockAddr lc.c ms with
      | none => fail
      | some false => { ok := true, st := st, nextWork := [] }
      | some true =>
        match wMutConstsNoDefn ms && !mutsHasRecr ms with
        | false => fail
        | true =>
        match s.readAdvice blockAddr with
        | none => fail
        | some .nil => fail
        | some payloadBytes =>
          let pHead := parseModelPayloadHead payloadBytes
          match pHead.ok with
          | false => fail
          | true =>
            let recBlock := pHead.recBlock
            let recLoad : Option (WConstant × LoadedEnv × List DigestWords) :=
              match constTrieLookup st.consts recBlock with
              | some existing =>
                let rRefInfo := match existing.refsExact with
                  | true => existing.usedRefs
                  | false => usedRefIdxsOfWConst existing.c
                let rRefsTree := buildIdxDigestTree existing.c.refs
                match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                | none => none
                | some rcDeps =>
                  let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                  some (existing.c, st, listAppendDigestWords rcDeps rImpl)
              | none =>
                match s.readConst recBlock with
                | none => none
                | some recBytes =>
                  match parseWConstantWithRefs recBytes with
                  | none => none
                  | some recPC =>
                    let recC := recPC.c
                    match wConstIsUnsafe recC with
                    | true => none
                    | false =>
                      let rRefInfo := recPC.usedRefs
                      let rRefsTree := buildIdxDigestTree recC.refs
                      match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                      | none => none
                      | some rcDeps =>
                        match resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
                        | none => none
                        | some rbDeps =>
                          match loadBlobsStore s rbDeps st.blobs with
                          | none => none
                          | some blobs' =>
                            let recLC : LoadedConst :=
                              { addr := recBlock, c := recC, hintTag := 0,
                                usedRefs := rRefInfo, refsExact := true }
                            let st1 := recordLoadedConst recLC { st with blobs := blobs' }
                            let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                            some (recC, st1, listAppendDigestWords rcDeps rImpl)
            match recLoad with
            | none => fail
            | some (recC, st1, recDeps) =>
              let blkRefsTree := buildIdxDigestTree lc.c.refs
              match resolveRefAddrsTree blkRefsTree (constUsedRefsOf lc) with
              | none => fail
              | some blkDeps =>
                let advDisjoint : Bool :=
                  match addrNatTrieIsEmpty asmSet with
                  | true => true
                  | false => !addrSetContains asmSet recBlock
                match advDisjoint with
                | false => fail
                | true =>
                let allowed0 :=
                  addrSetInsertList
                    (addrSetInsert
                      (insertBlockIndCtorProjs blake3PureWords blockAddr 0
                        (addrSetInsertList (addrSetInsert .empty blockAddr) blkDeps) ms)
                      recBlock)
                    pHead.advice
                match verifyModelWitnessesStore s rt blockAddr allowed0 st1.consts pHead.witnesses true with
                | none => fail
                | some pWit =>
                  let closureOk : Bool :=
                    match addrNatTrieIsEmpty asmSet with
                    | true => true
                    | false =>
                      let newAdvSet := addrSetInsertList st1.adviceSet pHead.advice
                      match collectProjOwnerBlocksStore s pWit.2 .empty blkDeps with
                      | none => false
                      | some pRB0 =>
                        match collectWitnessContainerRefBlocksStore s blockAddr pRB0.2 pRB0.1 pHead.witnesses with
                        | none => false
                        | some pRB1 =>
                          (checkAdviceAddrsClosureStore s pWit.1 pRB1.1 newAdvSet pRB1.2
                            (recBlock :: pHead.advice)).isSome
                  match closureOk with
                  | false => fail
                  | true =>
                  match findFirstIndc 0 ms with
                  | none => fail
                  | some (_, firstInd) =>
                    let indLvls := firstInd.lvls
                    match collectRecBlockMeta rt blake3PureWords recBlock indLvls recC with
                    | none => fail
                    | some recMetas =>
                      let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                      let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                        recMetas.length (sumModelRecRules recMetas) pHead.tail
                      match pTail.ok with
                      | false => fail
                      | true =>
                        let curAdvSet := addrSetInsertList .empty pHead.advice
                        match insertSimpleModels curAdvSet asmSet blockAddr recBlock st1.modelKeys typeKeys pTail.typeModels with
                        | none => fail
                        | some mk1 =>
                          match insertSimpleModels curAdvSet asmSet blockAddr recBlock mk1 ctorKeys pTail.ctorModels with
                          | none => fail
                          | some mk2 =>
                            match insertRecAndIotaModels curAdvSet asmSet blockAddr recBlock mk2 indLvls recMetas pTail.recModels pTail.iotas with
                            | none => fail
                            | some mk3 =>
                              match insertProjModelsIfPresent curAdvSet asmSet blockAddr recBlock lc.c mk3 typeKeys ms pTail.tail with
                              | none => fail
                              | some mk4 =>
                                let roleSafe := noRoleBoundInModelKeys mk4 rt.bound
                                let st2 : LoadedEnv :=
                                  { st1 with
                                    adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                    modelKeys := match roleSafe with
                                      | true => mk4
                                      | false => st1.modelKeys
                                    modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr recBlock }
                                let nextW := listAppendWorkItem (mkWorkItems false recDeps)
                                  (mkWorkItems false pHead.advice)
                                { ok := roleSafe, st := st2, nextWork := nextW }
    | _ => { ok := true, st := st, nextWork := [] }

def preloadIndRefsStore (s : Store) (rt : WRoleTable) (asmSet : AddrNatTrie) :
    List DigestWords → LoadedEnv → Option LoadedEnv
  | [], st => some st
  | a :: rest, st =>
    match addrSetContains asmSet a && !addrSetContains st.adviceSet a with
    | false => preloadIndRefsStore s rt asmSet rest st
    | true =>
      match constTrieLookup st.consts a with
      | some _ => preloadIndRefsStore s rt asmSet rest st
      | none =>
        match s.readConst a with
        | none => none
        | some cBytes =>
          let parsed := match isEvProofAddr rt a with
            | true => parseWConstantWithRefs cBytes
            | false => parseWConstantAssumedWithRefs cBytes
          match parsed with
          | none => none
          | some pc =>
            let hintTag := constHintTagStore s a pc.c.info
            let st1 := recordLoadedConst
              { addr := a, c := pc.c, hintTag, usedRefs := pc.usedRefs, refsExact := pc.refsExact } st
            preloadIndRefsStore s rt asmSet rest st1

def collectOwnedSetEnvStoreFuel (s : Store) (rt : WRoleTable) (strictOwned : Bool)
    (asmSet origOwnedSet : AddrNatTrie) :
    Nat → List OwnedSetItem → AddrNatTrie → LoadedEnv → Option (AddrNatTrie × LoadedEnv)
  | 0, _, _, _ => none
  | _, [], ownedSet, st => some (ownedSet, st)
  | fuel + 1, item :: todo, ownedSet, st =>
    match item with
    | .checkModel addr =>
      let mStep := loadModelAdviceStore s rt addr st asmSet
      match mStep.ok with
      | false => none
      | true =>
        let nextTodo := listAppendOwnedSetItem
          (mkOwnedSetItems false (workItemEnterAddrs mStep.nextWork)) todo
        collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel
          nextTodo ownedSet mStep.st
    | .enter addr checkStrict =>
      let inAsm := addrSetContains asmSet addr
      let inAdv := addrSetContains st.adviceSet addr
      let inOrigOwned := addrSetContains origOwnedSet addr
      let strictOk :=
        match checkStrict with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOrigOwned || inAdv
      match strictOk with
      | false => none
      | true =>
        match addrSetContains ownedSet addr || (inAsm && !inAdv) with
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
                      let isIndMuts := match c.info with
                        | .muts ms => mutsHasIndc ms
                        | _ => false
                      let needPreload := match c.info with
                        | .muts ms => mutsHasIndc ms && Nat.beq (mutsIndcCount ms) 1
                        | _ => false
                      let st2Opt : Option LoadedEnv :=
                        match needPreload with
                        | false => some evLoad.st
                        | true => preloadIndRefsStore s rt asmSet cDeps evLoad.st
                      match st2Opt with
                      | none => none
                      | some st2 =>
                        let ownerDeps := constOwnerDeps c.info
                        let implDeps := implicitDepsForConst rt addr refInfo.hasNatLit refInfo.hasStrLit
                        let childStrict := strictOwned && inOrigOwned
                        let tailTodo := match isIndMuts with
                          | true => .checkModel addr :: todo
                          | false => todo
                        let nextTodo :=
                          listAppendOwnedSetItem (mkOwnedSetItems childStrict ownerDeps)
                            (listAppendOwnedSetItem (mkOwnedSetItems childStrict cDeps)
                              (listAppendOwnedSetItem (mkOwnedSetItems false implDeps)
                                (listAppendOwnedSetItem (mkOwnedSetItems false evLoad.childDeps) tailTodo)))
                        collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel
                          nextTodo (addrSetInsert ownedSet addr) st2

def finishAssumedRefsStore (s : Store) (rt : WRoleTable) (addr : DigestWords) (c : WConstant)
    (alreadyCached : Bool) (refInfo : WConstRefs) (refs : List DigestWords)
    (ownerDeps : List DigestWords) (st : LoadedEnv) (todo : List WorkItem)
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
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached : Bool)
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
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt blake3PureWords bk blockAddr blkC false then fail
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
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt blake3PureWords bk blockAddr blkC false then fail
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
        if wConstIsUnsafe blkC || !basisBlockMatchesKind rt blake3PureWords bk blockAddr blkC true then fail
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
            if !Nat.beq (mutsIndcCount ms) 1 then fail else
            match blockIsModeledWithPreloadStore s st0 blockAddr with
            | some (false, st1) =>
              match nthMutConst? idx ms with
              | some (.recr r) =>
                let rawTree := buildRawWExprTree blkC.sharing
                let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
                let fs := collectWRecFollowShare rawTree fs0 r
                finishAssumedRefsStore s rt addr c alreadyCached fs.refs blkC.refs [blockAddr] st1 todo
                  (some fs.visitedShare)
              | some (.indc _) | some (.defn _) | none => fail
            | some (true, _) | none => fail
        | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
          { ok := true, st := cacheAssumedSelf alreadyCached addr c st0,
            nextTodo := .enter blockAddr false true :: .exit addr true :: todo }
  | .dPrj idx blockAddr =>
    if (basisKindOfRoleAddr? rt addr).isSome || keyListContainsFO reservedBasisNames (keyOfAddr rt addr) then
      fail
    else
    match addrSetContains ownedSet blockAddr || addrSetContains st.adviceSet blockAddr with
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
                  match resolveRecurSiblingAddrs blake3PureWords blockAddr idx ms fs.recurIdxs with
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
        let firstKey := keyOfAddr rt (mutMemberProjAddr blake3PureWords addr firstPos (.indc firstInd))
        match basisKindOfKey? firstKey with
        | some bk =>
          match isCanonicalBasisMutsBlock rt blake3PureWords bk addr c ms with
          | false => fail
          | true =>
            { ok := true, st := cacheAssumedSelf alreadyCached addr c st, nextTodo := .exit addr true :: todo }
        | none =>
          let stPreOpt : Option LoadedEnv :=
            match Nat.beq (mutsIndcCount ms) 1 with
            | false => some st
            | true =>
              match collectNestedContainerRefs blake3PureWords addr c ms with
              | none => none
              | some candRefs => preloadBlockRefsStore s st candRefs
          match stPreOpt with
          | none => fail
          | some stPre =>
            let rawTree := buildRawWExprTree c.sharing
            let fs0 : FollowShareRefs := { refs := emptyWConstRefs, visitedShare := .empty }
            let fs := collectWIndMutsOnlyRefs rawTree fs0 ms
            finishAssumedRefsStore s rt addr c alreadyCached fs.refs c.refs [] stPre todo (some fs.visitedShare)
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
    (addr : DigestWords) (pc : ParsedWConst) (alreadyCached childEnforce : Bool)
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
            let isIndMuts := match c.info with
              | .muts ms => mutsHasIndc ms
              | _ => false
            let tailTodo := match isIndMuts with
              | true => .checkModel addr :: .exit addr false :: todo
              | false => .exit addr false :: todo
            let nextTodo :=
              listAppendWorkItem (mkWorkItems childEnforce ownerDeps)
                (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                  (listAppendWorkItem (mkWorkItems false implDeps)
                    (listAppendWorkItem (mkWorkItems false evLoad.childDeps) tailTodo)))
            { ok := true, st := evLoad.st, nextTodo := nextTodo }

/-- Unified post-order DFS collector over pure `Store`:
uses `s.absent addr` for assumed-node absence (no Channel 8 flags) and enforces Property P
across `V1–V4` (`isAssumed0 := useAssumed && !inOwnedOrAdv && (inAsm || fromAssumed)`). -/
def collectStoreFuel (s : Store) (rt : WRoleTable) (useAssumed strictOwned : Bool)
    (asmSet ownedSet : AddrNatTrie) :
    Nat → List WorkItem → AddrNatTrie → LoadedEnv → Option LoadedEnv
  | 0, _, _, _ => none
  | _, [], _, st => some { st with order := listReverseDigestWords st.order }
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
    | .checkModel addr =>
      let mStep := loadModelAdviceStore s rt addr st asmSet
      match mStep.ok with
      | false => none
      | true =>
        collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
          (listAppendWorkItem mStep.nextWork todo) visiting mStep.st
    | .enter addr enforceOwned fromAssumed =>
      let inAsm := addrSetContains asmSet addr
      let inOwned := addrSetContains ownedSet addr
      let inOwnedOrAdv := inOwned || addrSetContains st.adviceSet addr
      let ownedOk :=
        match enforceOwned with
        | false => true
        | true =>
          match inAsm with
          | true => true
          | false => inOwnedOrAdv
      match ownedOk with
      | false => none
      | true =>
        match addrSetContains st.orderSet addr || addrSetContains visiting addr with
        | true =>
          collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st
        | false =>
          let isAssumed0 :=
            match useAssumed with
            | false => false
            | true =>
              match inOwnedOrAdv with
              | true => false
              | false => inAsm || fromAssumed
          match isAssumed0 && s.absent addr with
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
                  let parsed := match isAssumed0 with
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
              let isAssumed :=
                match isAssumed0 with
                | false => false
                | true =>
                  match ownerInAdvice st.adviceSet pc.c.info with
                  | true => false
                  | false => true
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

def checkProjTargetAssumedModeledStore (s : Store) (st : LoadedEnv) (tAddr : DigestWords)
    (fidx dLvls : Nat) (acc : AddrNatTrie) : Option (Option DigestWords × LoadedEnv) :=
  match loadBlockCachedStore s st tAddr with
  | none => some (none, st)
  | some pT =>
    let st1 := pT.2
    match pT.1.info with
    | .iPrj pos blk =>
      match addrSetContains st1.assumedSet blk && !addrSetContains acc blk with
      | false => some (none, st1)
      | true =>
        match constTrieLookup st1.consts blk with
        | none => some (none, st1)
        | some blkLC =>
          match wProjDefnEligibleInBlock blkLC.c pos fidx dLvls with
          | false => some (none, st1)
          | true =>
            match blockIsModeledWithPreloadStore s st1 blk with
            | none => none
            | some bm =>
              match bm.1 with
              | true => some (some blk, bm.2)
              | false => some (none, bm.2)
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .dPrj .. | .muts _ =>
      some (none, st1)

def scanMutsDefnProjMajorsStore (s : Store) (c : WConstant) :
    List WMutConst → LoadedEnv → AddrNatTrie → List DigestWords → Bool →
    Option (LoadedEnv × AddrNatTrie × List DigestWords × Bool)
  | [], st, acc, accList, found => some (st, acc, accList, found)
  | m :: rest, st, acc, accList, found =>
    match m with
    | .defn d =>
      match wProjDefnTarget? c d with
      | none => scanMutsDefnProjMajorsStore s c rest st acc accList found
      | some pTgt =>
        match checkProjTargetAssumedModeledStore s st pTgt.1 pTgt.2 d.lvls acc with
        | none => none
        | some r =>
          match r.1 with
          | some blk =>
            scanMutsDefnProjMajorsStore s c rest r.2 (addrSetInsert acc blk) (blk :: accList) true
          | none =>
            scanMutsDefnProjMajorsStore s c rest r.2 acc accList found
    | .indc _ | .recr _ => scanMutsDefnProjMajorsStore s c rest st acc accList found

def findAssumedModeledMajorsStore (s : Store) (_rt : WRoleTable) :
    LoadedEnv → List DigestWords → AddrNatTrie → List DigestWords → Bool →
    Option (AddrNatTrie × List DigestWords × Bool)
  | _, [], acc, accList, found => some (acc, accList, found)
  | st, addr :: rest, acc, accList, found =>
    match constTrieLookup st.consts addr with
    | none => findAssumedModeledMajorsStore s _rt st rest acc accList found
    | some lc =>
      let isAsm := addrSetContains st.assumedSet addr
      match lc.c.info with
      | .recr r =>
        match isAsm with
        | true => findAssumedModeledMajorsStore s _rt st rest acc accList found
        | false =>
          match wRecMajorIndBlockAddr? st lc.c r with
          | none => findAssumedModeledMajorsStore s _rt st rest acc accList found
          | some blk =>
            match addrSetContains st.assumedSet blk && !addrSetContains acc blk with
            | false => findAssumedModeledMajorsStore s _rt st rest acc accList found
            | true =>
              match blockIsModeledWithPreloadStore s st blk with
              | none => none
              | some bm =>
                match bm.1 with
                | true =>
                  findAssumedModeledMajorsStore s _rt bm.2 rest (addrSetInsert acc blk) (blk :: accList) true
                | false =>
                  findAssumedModeledMajorsStore s _rt bm.2 rest acc accList found
      | .defn d =>
        match wProjDefnTarget? lc.c d with
        | none => findAssumedModeledMajorsStore s _rt st rest acc accList found
        | some pTgt =>
          match checkProjTargetAssumedModeledStore s st pTgt.1 pTgt.2 d.lvls acc with
          | none => none
          | some r =>
            match r.1 with
            | some blk =>
              findAssumedModeledMajorsStore s _rt r.2 rest (addrSetInsert acc blk) (blk :: accList) true
            | none =>
              findAssumedModeledMajorsStore s _rt r.2 rest acc accList found
      | .dPrj idx blkAddr =>
        match isAsm with
        | false => findAssumedModeledMajorsStore s _rt st rest acc accList found
        | true =>
          match loadBlockCachedStore s st blkAddr with
          | none => findAssumedModeledMajorsStore s _rt st rest acc accList found
          | some pBlk =>
            match pBlk.1.info with
            | .muts ms =>
              match nthMutConst? idx ms with
              | some (.defn d) =>
                match wProjDefnTarget? pBlk.1 d with
                | none => findAssumedModeledMajorsStore s _rt pBlk.2 rest acc accList found
                | some pTgt =>
                  match checkProjTargetAssumedModeledStore s pBlk.2 pTgt.1 pTgt.2 d.lvls acc with
                  | none => none
                  | some r =>
                    match r.1 with
                    | some blk =>
                      findAssumedModeledMajorsStore s _rt r.2 rest (addrSetInsert acc blk) (blk :: accList) true
                    | none =>
                      findAssumedModeledMajorsStore s _rt r.2 rest acc accList found
              | some (.indc _) | some (.recr _) | none =>
                findAssumedModeledMajorsStore s _rt pBlk.2 rest acc accList found
            | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. =>
              findAssumedModeledMajorsStore s _rt pBlk.2 rest acc accList found
      | .muts ms =>
        match mutsAllRecr ms with
        | true =>
          match isAsm with
          | true => findAssumedModeledMajorsStore s _rt st rest acc accList found
          | false =>
            match findFirstMutsRecBlockAddr? st lc.c ms with
            | none => findAssumedModeledMajorsStore s _rt st rest acc accList found
            | some blk =>
              match addrSetContains st.assumedSet blk && !addrSetContains acc blk with
              | false => findAssumedModeledMajorsStore s _rt st rest acc accList found
              | true =>
                match blockIsModeledWithPreloadStore s st blk with
                | none => none
                | some bm =>
                  match bm.1 with
                  | true =>
                    findAssumedModeledMajorsStore s _rt bm.2 rest (addrSetInsert acc blk) (blk :: accList) true
                  | false =>
                    findAssumedModeledMajorsStore s _rt bm.2 rest acc accList found
        | false =>
          match mutsHasIndc ms with
          | true => findAssumedModeledMajorsStore s _rt st rest acc accList found
          | false =>
            match scanMutsDefnProjMajorsStore s lc.c ms st acc accList found with
            | none => none
            | some sr =>
              findAssumedModeledMajorsStore s _rt sr.1 rest sr.2.1 sr.2.2.1 sr.2.2.2
      | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. =>
        findAssumedModeledMajorsStore s _rt st rest acc accList found

def verifyPromotedBlockStore (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (asmAcc : AddrNatTrie) (consts : ConstTrie) : Option (AddrNatTrie × ConstTrie) :=
  match loadConstForWitStore s consts blk with
  | none => none
  | some pBlk =>
    let blkLC := pBlk.1
    match blkLC.c.info with
    | .muts ms =>
      match mutsHasIndc ms with
      | false => none
      | true =>
        let refsTree := buildIdxDigestTree blkLC.c.refs
        match resolveRefAddrsTree refsTree (constUsedRefsOf blkLC) with
        | none => none
        | some blkDeps =>
          let asm1 := addrSetInsertList asmAcc blkDeps
          match s.readAdvice blk with
          | none => none
          | some .nil => none
          | some payloadBytes =>
            let pW := parseModelPayloadWitnessHead payloadBytes
            match pW.ok with
            | false => none
            | true => verifyModelWitnessesStore s rt blk asm1 pBlk.2 pW.witnesses
    | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj .. | .rPrj .. | .iPrj .. | .dPrj .. => none

def verifyPromotedBlocksStore (s : Store) (rt : WRoleTable) (asmAcc : AddrNatTrie) (consts : ConstTrie) :
    List DigestWords → Option AddrNatTrie
  | [] => some asmAcc
  | blk :: rest =>
    match verifyPromotedBlockStore s rt blk asmAcc consts with
    | none => none
    | some p => verifyPromotedBlocksStore s rt p.1 p.2 rest

def promoteAssumedModeledLoopStore (s : Store) (rt : WRoleTable) (strictOwned : Bool)
    (origOwnedSet : AddrNatTrie) (roots : List DigestWords) :
    Nat → AddrNatTrie → AddrNatTrie → AddrNatTrie → LoadedEnv → LoadedEnv → Option LoadedEnv
  | 0, _, _, extraAdvCur, _, stCur =>
    match findAssumedModeledMajorsStore s rt stCur stCur.order extraAdvCur [] false with
    | none => none
    | some scan =>
      match scan.2.2 with
      | false => some stCur
      | true => none
  | rem + 1, asmCur, ownedCur, extraAdvCur, stPreCur, stCur =>
    match findAssumedModeledMajorsStore s rt stCur stCur.order extraAdvCur [] false with
    | none => none
    | some scan =>
      match scan.2.2 with
      | false => some stCur
      | true =>
        let newAdv := scan.1
        let newList := scan.2.1
        match verifyPromotedBlocksStore s rt asmCur stPreCur.consts newList with
        | none => none
        | some asmNext =>
          let stPreAdv0 : LoadedEnv :=
            { (default : LoadedEnv) with
              consts := stPreCur.consts
              blobs := stPreCur.blobs
              recsByMajor := stPreCur.recsByMajor
              adviceSet := addrSetInsertList stPreCur.adviceSet newList }
          match collectOwnedSetEnvStoreFuel s rt false asmNext origOwnedSet claimWalkFuel
                  (mkOwnedSetItems false newList) ownedCur stPreAdv0 with
          | none => none
          | some pOwned =>
            let ownedNext := pOwned.1
            let stPreNext := pOwned.2
            let stInitNext : LoadedEnv :=
              { (default : LoadedEnv) with
                consts := stPreNext.consts
                blobs := stPreNext.blobs
                recsByMajor := stPreNext.recsByMajor
                adviceSet := stPreNext.adviceSet }
            match collectStoreFuel s rt true strictOwned asmNext ownedNext claimWalkFuel
                    (mkWorkItems strictOwned roots) .empty stInitNext with
            | none => none
            | some stNext =>
              promoteAssumedModeledLoopStore s rt strictOwned origOwnedSet roots
                rem asmNext ownedNext newAdv stPreNext stNext

def prepareCheckStore (s : Store) (validator : Nat) (payload : ByteList) :
    Option PreparedKernelClaim :=
  match isCheckValidator validator with
  | false => none
  | true =>
    let pCtx := parseClaimContext payload
    match pCtx.ok with
    | false => none
    | true =>
      let pTarget := parseAddrWords pCtx.rest
      match pTarget.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pTarget.rest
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
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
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
                        | some st1 =>
                          let stOpt : Option LoadedEnv :=
                            match pAsm.hasAddr with
                            | false => some st1
                            | true =>
                              promoteAssumedModeledLoopStore s rt false .empty
                                [pTarget.addr] 8 asmSet ownedSet .empty stPre st1
                          match stOpt with
                          | none => none
                          | some st =>
                            match addrSetContains st.assumedSet pTarget.addr with
                            | true => none
                            | false =>
                              match pAsm.hasAddr with
                              | false =>
                                match buildDeclsFromLoaded rt blake3PureWords st with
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
      match seedsStored rt blake3PureWords st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0
  | some (.compositional rt st seeds) =>
    match runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
    | some res =>
      match seedsStored rt blake3PureWords st res.1.trie seeds with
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
      let pRoot := parseAddrWords pCtx.rest
      match pRoot.ok with
      | false => none
      | true =>
        let pAsm := parseOptAddrWords pRoot.rest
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
                    let ownedList := digestWordsListToList ownedLeaves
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
                        let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                        match anyDigestInSet asmSet ownedList with
                        | true => none
                        | false =>
                          let origOwnedSet := addrSetOfDigestWordsList .empty ownedLeaves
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
                            | some st1 =>
                              let stOpt : Option LoadedEnv :=
                                match pAsm.hasAddr with
                                | false => some st1
                                | true =>
                                  promoteAssumedModeledLoopStore s rt true origOwnedSet
                                    ownedList 8 asmSet ownedSet .empty stPre st1
                              match stOpt with
                              | none => none
                              | some st =>
                                match anyDigestInSet st.assumedSet ownedList with
                                | true => none
                                | false =>
                                  match pAsm.hasAddr with
                                  | false =>
                                    match buildDeclsFromLoaded rt blake3PureWords st with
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
      match seedsStored rt blake3PureWords st res.1.trie seeds with
      | true => 1
      | false => 0
    | none => 0
  | some (.compositional rt st seeds) =>
    match runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
    | some res =>
      match seedsStored rt blake3PureWords st res.1.trie seeds with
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
      let pIn := parseAddrWords pCtx.rest
      match pIn.ok with
      | false => none
      | true =>
        let pOut := parseAddrWords pIn.rest
        match pOut.ok with
        | false => none
        | true =>
          let pAsm := parseOptAddrWords pOut.rest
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
                    let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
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
                        | some st1 =>
                          let stOpt : Option LoadedEnv :=
                            match pAsm.hasAddr with
                            | false => some st1
                            | true =>
                              promoteAssumedModeledLoopStore s rt false .empty
                                [pIn.addr, pOut.addr] 8 asmSet ownedSet .empty stPre st1
                          match stOpt with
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
                                match buildDeclsFromLoaded rt blake3PureWords st with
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
      match runInterleavedWith (validatorAllowsNativePrims validator) rt blake3PureWords st with
      | none => 0
      | some res => checkEvalEnvPair res.1 p.inKey p.outKey

/-- Variant 10 (`Binding`, `validator == 3`) verifier over `Store` (`D5` 108 roles,
`B2-6`/`#2920` strict role equations + `hasStr` + `checkBindingRoleShapesFO`, `D2` seeds). -/
def verifyBindingStore (s : Store) (validator : Nat) (payload : ByteList) : Nat :=
  match Nat.beq validator 3 with
  | false => 0
  | true =>
    let pSpec := parseAddrWords payload
    match pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => 0
    | true =>
      let pBind := parseAddrWords pSpec.rest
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
                match buildDeclsFromLoaded rt blake3PureWords st with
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
                          match seedsStored rt blake3PureWords st res.1.trie (nonInertBindingAddrs rt.bound) with
                          | false => 0
                          | true =>
                            match checkRoleBindingKinds rt blake3PureWords st rt.bound with
                            | true => 1
                            | false => 0

/-- Deterministic assumption-frontier extractor over pure `Store`. -/
def claimStoreFrontier (s : Store) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) :
    Option (WRoleTable × LoadedEnv) :=
  match s.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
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

theorem readAuth_sound {t : BlobTrie} {k : DigestWords} {bs : ByteList}
    (h : Store.readAuth t k = some bs) :
    blobTrieLookup t k = some bs ∧ blake3PureWords bs = k := by
  unfold Store.readAuth at h
  cases hlk : blobTrieLookup t k with
  | none => rw [hlk] at h; exact nomatch h
  | some raw =>
    rw [hlk] at h
    dsimp only at h
    cases heq : digestWordsEq (blake3PureWords raw) k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact ⟨rfl, digestWordsEq_eq_true heq⟩

theorem readClaim_sound {s : Store} {d : DigestWords} {bs : ByteList}
    (h : s.readClaim d = some bs) :
    bs = s.claim ∧ blake3PureWords bs = d := by
  unfold Store.readClaim at h
  cases heq : digestWordsEq (blake3PureWords s.claim) d with
  | false => rw [heq] at h; exact nomatch h
  | true =>
    rw [heq] at h
    cases h
    exact ⟨rfl, digestWordsEq_eq_true heq⟩

theorem readHint_lt (s : Store) (addr : DigestWords) : s.readHint addr < 2 ^ 56 := by
  unfold Store.readHint
  dsimp only
  cases hle : Nat.ble (addrNatLookup s.hints addr) 72057594037927935 with
  | false =>
    dsimp only
    decide
  | true =>
    dsimp only
    have h1 : addrNatLookup s.hints addr ≤ 72057594037927935 := Nat.le_of_ble_eq_true hle
    exact Nat.lt_of_le_of_lt h1 (by decide)

private theorem blobBucketLookup_insert_mem (k k' : DigestWords) (v' : ByteList) :
    ∀ (es : BlobBucket) {bs : ByteList},
      blobBucketLookup k (blobBucketInsert k' v' es) = some bs →
      (k = k' ∧ bs = v') ∨ blobBucketLookup k es = some bs
  | .nil, _, h => by
    unfold blobBucketInsert blobBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold blobBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold blobBucketLookup at h ⊢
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
      unfold blobBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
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

private theorem blobTrieLookupAux_eq_descendRem (k : DigestWords) (t : BlobTrie) :
    blobTrieLookupAux k.w0 t = blobTrieDescendRem (mkRadixKey k) 6 t := by
  rw [blobTriePick_step _ 5 _ _ rfl,
      blobTriePick_step _ 4 _ _ rfl,
      blobTriePick_step _ 3 _ _ rfl,
      blobTriePick_step _ 2 _ _ rfl]
  unfold blobTrieLookupAux
  dsimp only
  cases ht4 : blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c3
      (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c2
        (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c1
          (blobTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (blobTrieDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [blobTriePick_step _ 1 _ _ rfl, blobTriePick_step _ 0 _ _ rfl]
    rfl

private theorem blobTrieLookup_eq_descendRem (t : BlobTrie) (k : DigestWords) :
    blobTrieLookup t k = blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold blobTrieLookup
    rw [blobTrieLookupAux_eq_descendRem]

private theorem blobTrieSplitLeaf_mem
    (k k' ek : DigestWords) (v' ev : ByteList) :
    ∀ (rem : Nat) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (.leaf ek ev) k = some bs
  | 0, _, h => by
    simp only [blobTrieSplitLeaf, mkRadixKey, blobTrieDescendRem, blobTrieLookupLeaf, blobBucketLookup] at h
    cases h1 : digestWordsEq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : digestWordsEq ek k with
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
         cases h1 : digestWordsEq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩)

private theorem blobTrieDescendRem_insertAux_mem
    (k k' : DigestWords) (v' : ByteList) :
    ∀ (rem : Nat) (t : BlobTrie) {bs : ByteList},
      blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem
        (blobTrieInsertAux (mkRadixKey k') v' rem t)) k = some bs →
      (k = k' ∧ bs = v') ∨ blobTrieLookupLeaf (blobTrieDescendRem (mkRadixKey k) rem t) k = some bs
  | 0, .empty, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey, blobTrieDescendRem, blobTrieLookupLeaf] at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey, blobTrieDescendRem] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; simp only [blobTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; simp only [blobTrieLookupLeaf, blobBucketLookup] at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : digestWordsEq ek k with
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
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [blobTrieInsertAux, blobTrieInsertLeaf, mkRadixKey] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [blobTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [blobTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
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

theorem blobTrieLookup_insert_mem (t : BlobTrie) (k k' : DigestWords) (v' : ByteList) {bs : ByteList}
    (h : blobTrieLookup (blobTrieInsert t k' v') k = some bs) :
    (k = k' ∧ bs = v') ∨ blobTrieLookup t k = some bs := by
  cases t with
  | empty =>
    unfold blobTrieInsert blobTrieLookup blobTrieLookupLeaf at h
    dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [blobTrieLookup_eq_descendRem] at h ⊢
    exact blobTrieDescendRem_insertAux_mem k k' v' 6 (.bucket es) h

private theorem blobTrieOfList_lookup_mem :
    ∀ (xs : List (DigestWords × ByteList)) (acc : BlobTrie) {k : DigestWords} {bs : ByteList},
      blobTrieLookup (blobTrieOfList acc xs) k = some bs →
      (k, bs) ∈ xs ∨ blobTrieLookup acc k = some bs
  | [], _, _, _, h => Or.inr h
  | (k', v') :: rest, acc, k, _, h => by
    unfold blobTrieOfList at h
    rcases blobTrieOfList_lookup_mem rest (blobTrieInsert acc k' v') h with hIn | hAcc
    · exact Or.inl (List.mem_cons_of_mem _ hIn)
    · rcases blobTrieLookup_insert_mem acc k k' v' hAcc with ⟨rfl, rfl⟩ | hOld
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hOld

theorem index_consts_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.consts k = some bs) : (k, bs) ∈ p.consts := by
  rcases blobTrieOfList_lookup_mem p.consts .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_blobs_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.blobs k = some bs) : (k, bs) ∈ p.blobs := by
  rcases blobTrieOfList_lookup_mem p.blobs .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_roles_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.roles k = some bs) : (k, bs) ∈ p.roles := by
  rcases blobTrieOfList_lookup_mem p.roles .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_trees_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.trees k = some bs) : (k, bs) ∈ p.trees := by
  rcases blobTrieOfList_lookup_mem p.trees .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

theorem index_advice_mem {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : blobTrieLookup p.index.advice k = some bs) : (k, bs) ∈ p.advice := by
  rcases blobTrieOfList_lookup_mem p.advice .empty h with hIn | hEmpty
  · exact hIn
  · exact nomatch hEmpty

/-- For validators `3` and `4`, `checkTrailingEvalRootStore` holds iff `rest = .nil`. -/
theorem checkTrailingEvalRootStore_3_4 {s : Store} {v : Nat} {rest : ByteList}
    (hv : v = 3 ∨ v = 4) :
    checkTrailingEvalRootStore s v rest = true ↔ rest = .nil := by
  rcases hv with rfl | rfl <;> (unfold checkTrailingEvalRootStore; cases rest <;> simp [Nat.beq])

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
        evalRes.leaves ≠ .nil := by
  rcases hv with rfl | rfl <;>
  · unfold checkTrailingEvalRootStore
    dsimp only
    constructor
    · intro h
      cases hp : parseAddrWords rest with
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
#guard checkTrailingEvalRootStore default 10 (digestWordsToByteList { w0 := 1, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }) == false

-- Negative control: validator 10 rejects an authenticated empty AssumptionTree (0xE2 0x01).
#guard
  let emptyTree : ByteList := .cons 226 (.cons 1 .nil)
  let root := zeroDigestWords
  let p : VerifyParams := { claim := .nil, trees := [(root, emptyTree)] }
  checkTrailingEvalRootStore p.index 10 (digestWordsToByteList root) == false

-- Positive control: validator 10 accepts an authenticated 1-leaf eval_root tree.
#guard
  let leaf : DigestWords := { w0 := 42, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let treeBytes : ByteList := .cons 226 (.cons 0 (digestWordsToByteList leaf))
  let root := hashLeaf33Pure leaf
  let p : VerifyParams := { claim := .nil, trees := [(root, treeBytes)] }
  checkTrailingEvalRootStore p.index 10 (digestWordsToByteList root) == true

-- Finding 23 (Beta-12) & Finding 24 (Beta-13) Layer 3 Store regression controls:
-- collectAssumedNodeStore rejects assumed .dPrj into B_EMPTY (both basis-role & non-basis)
-- AND rejects assumed .rPrj 0 MR bound to basis role 15 (.emptyRec).
#guard
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let falseAddr : DigestWords := { w0 := 101, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bEmptyAddr : DigestWords := { w0 := 201, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let punitAddr : DigestWords := { w0 := 202, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let mrAddr : DigestWords := { w0 := 203, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let emptyInd : WInd := { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors := [] }
  let evilThm : WDef := { kind := .thm, safety := .safe, assertsCode := 0, lvls := 0, typ := .ref 0 .nil, value := .sort 0 }
  let bEmptyC : WConstant := { info := .muts [.indc emptyInd, .defn evilThm], sharing := [], refs := [falseAddr], univs := [.succ .zero], binders := [] }
  let evilDPrjAddr := mutMemberProjAddr blake3PureWords bEmptyAddr 1 (.defn evilThm)
  let evilDPrjPC : ParsedWConst := { c := mkProjWC (.dPrj 1 bEmptyAddr), usedRefs := emptyWConstRefs, refsExact := false }
  let rEvil : WRec := {
    k := false, isUnsafe := false, lvls := 0, params := 0, indices := 0, motives := 0, minors := 0,
    typ := .all (.ref 0 (.cons 0 .nil)) (.ref 1 .nil),
    rules := [{ fields := 0, rhs := .sort 0 }]
  }
  let mrC : WConstant := { info := .muts [.recr rEvil, .recr rEvil], sharing := [], refs := [punitAddr, falseAddr], univs := [.zero], binders := [] }
  let mrEvilAddr := mutMemberProjAddr blake3PureWords mrAddr 0 (.recr rEvil)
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

-- Finding 39 (Alpha-20, P0) Store regression controls:
-- `collectAssumedNodeStore`, `preloadBlockRefsStore`, and `blockIsModeledWithPreloadStore` MUST fail closed
-- when `listAddr` (nested container in `B_FAKE` ctor `let _ : Type 0 := List.{0} Fake in Fake`) is omitted
-- from `Store` (`VerifyParams.consts`), and MUST succeed with `blockIsModeled = some true` & `{}` caps
-- when `listAddr` is present in `st.consts` as `.iPrj`!
#guard
  let listBlkAddr : DigestWords := { w0 := 311, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let listAddr : DigestWords := { w0 := 312, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let bFakeAddr : DigestWords := { w0 := 313, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  let fakeCtorTyp : WExpr :=
    .letE 0 (.letTail (.sort 1) (.letTail (.app (.ref 0 (.cons 0 .nil)) (.recur 0 .nil)) (.recur 0 .nil)))
  let fakeCtor : WCtor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0,
      listedModes := false, fieldModes := .nil, typ := fakeCtorTyp }
  let fakeInd : WInd :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 1, ctors := [fakeCtor] }
  let bFakeMs : List WMutConst := [.indc fakeInd]
  let bFakeC : WConstant :=
    { info := .muts bFakeMs, sharing := [], refs := [listAddr], univs := [.zero, .succ .zero], binders := [] }
  let bFakePC : ParsedWConst := { c := bFakeC, usedRefs := emptyWConstRefs, refsExact := false }
  let stEmpty : LoadedEnv := recordLoadedConst { addr := bFakeAddr, c := bFakeC, hintTag := 0 } default
  let mkProjWC (info : WConstInfo) : WConstant :=
    { info, sharing := [], refs := [], univs := [], binders := [] }
  let stWithList : LoadedEnv :=
    recordLoadedConst { addr := listAddr, c := mkProjWC (.iPrj 0 listBlkAddr), hintTag := 0 } stEmpty
  -- 1. Empty store (`listAddr` omitted from `VerifyParams.consts`): ALL Store helpers fail closed!
  !(collectAssumedNodeStore default default .empty bFakeAddr bFakePC false default []).ok &&
  (preloadBlockRefsStore default stEmpty [listAddr]).isNone &&
  (blockIsModeledWithPreloadStore default stEmpty bFakeAddr).isNone &&
  (buildAssumedMutsIndCis default blake3PureWords stEmpty bFakeAddr bFakeC bFakeMs .empty).isNone &&
  -- 2. Cached `.iPrj` `listAddr`: `collectAssumedNodeStore` & `blockIsModeledWithPreloadStore` classify modeled (`true`) with `{}` caps!
  (collectAssumedNodeStore default default .empty bFakeAddr bFakePC false stWithList []).ok &&
  (match blockIsModeledWithPreloadStore default stWithList bFakeAddr with
   | some (true, _) => true
   | _ => false) &&
  (match buildAssumedMutsIndCis default blake3PureWords stWithList bFakeAddr bFakeC bFakeMs .empty with
   | some (.indInfo _ caps :: [.ctorInfo ..]) => Ix.Kernel.indCapsEqFO caps {} && !caps.unitlike && !caps.eta
   | _ => false)

/-! ## Section 4: Unconditional `Blake3Linear` ↔ `Blake3.Pure.digest` Bridge Lemmas (`P0-2`) -/

/-- Unconditional extensional equality between `blake3PureBytes` (`Blake3Linear`) and
`Blake3.Pure.digest` on EVERY `Wire.ByteList`. -/
theorem blake3PureBytes_eq_digest_all (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfUInt8List (Blake3.Pure.digest (byteListToUInt8List bs)).toList :=
  Blake3Linear.blake3LinearByteList_eq_digest_all bs

/-- Unconditional extensional equality between `blake3PureBytes` and the legacy
`IxCC.Ixon.Address.blake3Pure` expression on EVERY `Wire.ByteList`. -/
theorem blake3PureBytes_eq_ixcc (bs : ByteList) :
    blake3PureBytes bs =
      byteListOfByteArray (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash := by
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

/-- Unconditional extensional equality between `blake3PureWords` and the legacy
`digestWordsOfByteList (byteListOfByteArray (IxCC.Ixon.Address.blake3Pure ...).hash)` expression. -/
theorem blake3PureWords_eq_ixcc (bs : ByteList) :
    blake3PureWords bs =
      digestWordsOfByteList
        (byteListOfByteArray (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash) := by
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
