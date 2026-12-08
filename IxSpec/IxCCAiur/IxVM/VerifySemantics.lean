import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Denotes
import IxCK.Kernel.Rules.Annot

/-!
# What an accept of the IxVM verifier means

Definitions only: the predicates the soundness theorem of `IxCCAiur.IxVM.verify`
is stated with.

`verify` is handed a claim and the data backing it (`VerifyParams`: records,
blobs, role tables, each under its BLAKE3 address). The predicates say that what
it loaded really is that data (`AuthRoleTableIn`, `LoadedEnvInv`,
`BlobTrieAuthIn`), where each checked constant came from (`ConstOriginInLoaded`),
and that every constant the claim names is in the checked environment with an
inhabited type (`SeedAllInhabited`).
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.VerifySemantics

open Ix.Kernel
open Ix.Kernel.SetModel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

universe w

/-- Every key override stored in `modelKeys` is an auxiliary key (`Key.isAux = true`),
so channel-7 model advice can NEVER shadow any non-auxiliary `keyOfAddr rt a`. -/
def ModelKeysOnlyAux (t : AddrModelTrie) : Prop :=
  ∀ a entry, addrModelLookup t a = some entry → entry.key.isAux = true

/-- Count `(numTypes, numCtors)` of `.indc` members in a `.muts` block (matches
`collectBlockTypeAndCtorKeysAux` lengths, independent of the role table). -/
def mutsTypeAndCtorCounts : List WMutConst → Nat × Nat
  | [] => (0, 0)
  | .indc ind :: rest =>
    let (nt, nc) := mutsTypeAndCtorCounts rest
    (Nat.succ nt, Nat.add ind.ctors.length nc)
  | _ :: rest => mutsTypeAndCtorCounts rest

/-- Count `(numRecs, totalRules)` of a recursor block `recC` (matches `collectRecBlockMeta` +
`sumModelRecRules`, independent of the role table). -/
def recBlockCounts? (recC : WConstant) : Option (Nat × Nat) :=
  match recC.info with
  | .recr r => some (1, r.rules.length)
  | .muts rms =>
    let rec go : List WMutConst → Option (Nat × Nat)
      | [] => some (0, 0)
      | .recr r :: rest =>
        match go rest with
        | some (nr, nru) => some (Nat.succ nr, Nat.add r.rules.length nru)
        | none => none
      | _ :: _ => none
    go rms
  | _ => none

/-- Trailing `(proj_i, proj_i.iota)` model addresses parsed from a channel-7 advice payload
(matches `insertProjModelsLoop`, independent of the role table). -/
def projModelAddrs (c : WConstant) : List WMutConst → ByteList → List DigestWords
  | _, .nil => []
  | [], .cons _ _ => []
  | m :: restMs, .cons b rest =>
    let tail := ByteList.cons b rest
    match m with
    | .indc ind =>
      let eligFields : Option Nat :=
        match Nat.beq ind.indices 0 && wIndTypeSortNever c ind.params ind.typ with
        | false => none
        | true =>
          match ind.ctors with
          | [] => none
          | ct :: moreCtors =>
            match moreCtors with
            | _ :: _ => none
            | [] =>
              match Nat.beq ct.lvls ind.lvls && Nat.beq ct.params ind.params && Nat.blt 0 ct.fields with
              | true => some ct.fields
              | false => none
      match eligFields with
      | none => projModelAddrs c restMs tail
      | some nF =>
        let pProjs := parseAddrWordsList (Nat.add nF nF) tail
        match pProjs.ok with
        | false => []
        | true => pProjs.vals ++ projModelAddrs c restMs pProjs.rest
    | .defn _ => projModelAddrs c restMs tail
    | .recr _ => projModelAddrs c restMs tail

/-- **Run-authenticated channel-7 model-advice remap predicate on `Store`:**
`targetAddr` is explicitly listed as a model override address inside a valid channel-7 advice
payload `(blockAddr, payloadBytes)` in `s.advice` (`payloadBytes ≠ .nil`) for an authenticated
`.muts ms` block `blockAddr` in `s.consts` (with authenticated `pHead.recBlock` in `s.consts`). -/
def AdviceRemapsAddrStore (s : Store) (targetAddr : DigestWords) : Prop :=
  ∃ (blockAddr : DigestWords) (blkRaw payloadBytes : ByteList)
    (blkPC : ParsedWConst) (ms : List WMutConst)
    (recRaw : ByteList) (recPC : ParsedWConst) (numRecs numRules : Nat),
    s.readConst blockAddr = some blkRaw ∧
    parseWConstantWithRefs blkRaw = some blkPC ∧
    blkPC.c.info = .muts ms ∧
    s.readAdvice blockAddr = some payloadBytes ∧
    payloadBytes ≠ .nil ∧
    let pHead := parseModelPayloadHead payloadBytes
    pHead.ok = true ∧
    s.readConst pHead.recBlock = some recRaw ∧
    parseWConstantWithRefs recRaw = some recPC ∧
    recBlockCounts? recPC.c = some (numRecs, numRules) ∧
    let pTail := parseModelPayloadTail (mutsTypeAndCtorCounts ms).1 (mutsTypeAndCtorCounts ms).2 numRecs numRules pHead.tail
    pTail.ok = true ∧
    (targetAddr ∈ pTail.typeModels ∨
     targetAddr ∈ pTail.ctorModels ∨
     targetAddr ∈ pTail.recModels ∨
     targetAddr ∈ pTail.iotas ∨
     targetAddr ∈ projModelAddrs blkPC.c ms pTail.tail)

/-- Every address present in `t` (`st.modelKeys`) was explicitly named by an authenticated
channel-7 model-advice payload in `s`. -/
def ModelKeysFromAdviceStore (s : Store) (t : AddrModelTrie) : Prop :=
  ∀ a entry, addrModelLookup t a = some entry → AdviceRemapsAddrStore s a

/-- A role table at `addr` is present in `p.roles`, BLAKE3-authenticated against `addr`,
parsed exactly by `parseWRoleTableExact`, and passes `checkWRoleTable`. -/
def AuthRoleTableIn (p : VerifyParams) (addr : DigestWords) (rt : WRoleTable) : Prop :=
  ∃ raw : ByteList,
    (addr, raw) ∈ p.roles ∧
    blake3PureWords raw = addr ∧
    parseWRoleTableExact raw = some rt ∧
    checkWRoleTable rt = true

def AuthConstStore (s : Store) (addr : DigestWords) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc

def AuthConstStoreEq (s : Store) (addr : DigestWords) (c : WConstant) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc ∧ pc.c = c

def ConstTrieAuthStrict (s : Store) (t : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup t addr = some lc → AuthConstStoreEq s addr lc.c

def BlobTrieAuthStrict (s : Store) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → s.readBlob addr = some bs

/-- Every literal blob loaded in `t` is present in `p.blobs` and BLAKE3-authenticated against
its lookup key. -/
def BlobTrieAuthIn (p : VerifyParams) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → (addr, bs) ∈ p.blobs ∧ blake3PureWords bs = addr

def RecsTrieAuthStrict (s : Store) (t : RecsTrie) : Prop :=
  ∀ k lc, lc ∈ recsTrieLookup t k →
    AuthConstStoreEq s lc.addr lc.c ∧
    ((∃ r, lc.c.info = .recr r) ∨ ∃ ms, lc.c.info = .muts ms ∧ mutsAllRecr ms = true)

/-- Complete collector authentication and isolation invariant for a self-contained `LoadedEnv`. -/
structure LoadedEnvInv (s : Store) (st : LoadedEnv) : Prop where
  consts : ConstTrieAuthStrict s st.consts
  blobs : BlobTrieAuthStrict s st.blobs
  recs : RecsTrieAuthStrict s st.recsByMajor
  modelKeysAux : ModelKeysOnlyAux st.modelKeys
  modelKeysNoAdv : s.advice = .empty → st.modelKeys = .empty
  modelKeysFromAdvice : ModelKeysFromAdviceStore s st.modelKeys
  assumedEmpty : st.assumedSet = .empty

/-- `ci` is one of the 19 pinned kernel basis constants (`Nat`, `Eq`, `PUnit`, `Empty`, `False`, `Quot`). -/
def PinnedBasis (ci : ConstantInfo .anon) : Prop :=
  ∃ kind : BasisKind, ci ∈ kind.declsA

/-- Exact kernel backward-provenance relation linking a constant `ci` stored in the checked
environment back to the input `Declaration .anon` that installed it. -/
def StoredFromDecl (d : Declaration .anon) (ci : ConstantInfo .anon) : Prop :=
  match d with
  | .defnDecl cv val hint =>
    ∃ type' val',
      ci = .defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .thmDecl cv val =>
    ∃ type' val',
      ci = .thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .opaqueDecl cv _ =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type'
  | .axiomDecl cv =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type' ∧
      (cv.name = propextName ∨ cv.name = choiceName)
  | .basisDecl kind => ci ∈ kind.declsA
  | .quotDecl _ _ => ci ∈ BasisKind.quotK.declsA
  | .indDecl block _ =>
    PinnedBasis ci ∨
    ci.name.isAux = true ∨
    (∃ c₀ ∈ block, ci.name = c₀.name ∧
      ((∃ cv caps, ci = .indInfo cv caps) ∨
       (∃ cv nP nF, ci = .ctorInfo cv nP nF) ∨
       (∃ cv mI rP rs, ci = .recInfo cv mI rP rs)))

/-- Concrete provenance of a `.muts` block projection image `serWProjConstant v idx optCidx blk`:
`blk` is a `.muts ms` block loaded in `st.consts` (or `st.recsByMajor`), and `(v, idx, optCidx)`
identifies an actual member `ms[idx]?` (or constructor `ct ∈ ind.ctors`) of that block. -/
def LoadedBlockProjOrigin (st : LoadedEnv) (v idx : Nat) (optCidx : Option Nat) (blk : DigestWords) : Prop :=
  ∃ (blkLC : LoadedConst) (ms : List WMutConst),
    (constTrieLookup st.consts blk = some blkLC ∨
     ∃ k, blkLC ∈ recsTrieLookup st.recsByMajor k ∧ blkLC.addr = blk) ∧
    blkLC.c.info = .muts ms ∧
    ((v = 4 ∧ ∃ (ind : WInd) (ct : WCtor), ms[idx]? = some (.indc ind) ∧ ct ∈ ind.ctors ∧ optCidx = some ct.cidx) ∨
     (v = 5 ∧ (∃ r, ms[idx]? = some (.recr r)) ∧ optCidx = none) ∨
     (v = 6 ∧ (∃ ind, ms[idx]? = some (.indc ind)) ∧ optCidx = none) ∨
     (v = 7 ∧ (∃ wd, ms[idx]? = some (.defn wd)) ∧ optCidx = none))

/-- Exact provenance of every `ConstantInfo` member placed inside an `.indDecl block _` built
by `convertMutsIndBlock rt blake3PureWords st`. -/
def IndBlockMemberOrigin (rt : WRoleTable) (st : LoadedEnv) (c₀ : ConstantInfo .anon) : Prop :=
  c₀.name.isAux = true ∨
  reservedBasisNames.contains c₀.name = true ∨
  (∃ v idx optCidx blk, (v = 4 ∨ v = 5 ∨ v = 6) ∧
    LoadedBlockProjOrigin st v idx optCidx blk ∧
    (c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant v idx optCidx blk)) ∨
     c₀.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant v idx optCidx blk)))) ∨
  (∃ recAddr recLC r, constTrieLookup st.consts recAddr = some recLC ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddrWith rt st.modelKeys recAddr) ∨
  (∃ k recLC r, recLC ∈ recsTrieLookup st.recsByMajor k ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddrWith rt st.modelKeys recLC.addr)

/-- Exact provenance of every `Declaration .anon` emitted by `buildDeclsFromLoaded rt blake3PureWords st`. -/
def DeclFromLoaded (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  d = .basisDecl .punitK ∨
  (∃ (srcAddr : DigestWords) (lc : LoadedConst) (d₀ : Declaration .anon) (pre1 : Bool),
    constTrieLookup st.consts srcAddr = some lc ∧
    (match lc.c.info with | .defn _ | .axio _ | .quot _ => True | _ => False) ∧
    wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs = some (d₀, pre1) ∧
    (d = d₀ ∨
      ∃ wd pTgt cv valE valR hint,
        lc.c.info = .defn wd ∧ wProjDefnTarget? lc.c wd = some pTgt ∧
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint)) ∨
  (∃ (block : List (ConstantInfo .anon)) (nP : Nat),
    d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberOrigin rt st c₀) ∨
  (∃ (idx : Nat) (blk : DigestWords) (cv : ConstantVal .anon),
    LoadedBlockProjOrigin st 7 idx none blk ∧
    cv.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
    ((∃ val hint, d = .defnDecl cv val hint) ∨
     (∃ val, d = .thmDecl cv val) ∨
     (∃ val, d = .opaqueDecl cv val)))

/-- Combined builder + kernel provenance of a constant `ci` stored in an accepted environment `env`. -/
def ConstOriginInLoaded (rt : WRoleTable) (st : LoadedEnv) (ci : ConstantInfo .anon) : Prop :=
  ∃ d : Declaration .anon, DeclFromLoaded rt st d ∧ StoredFromDecl d ci

/-- Purely syntactic claim-byte predicate asserting that a claim carries no assumption tree
(`optAsm = none` for `Check`/`CheckEnv`/`Eval`, or `Binding`/`Reveal`/`Contains`).
Inspects ONLY `claim` bytes, never `p.index`. -/
def ClaimBytesSelfContained (claim : ByteList) : Prop :=
  let hdr := parseClaimHeader claim
  match hdr.kind with
  | .check | .checkEnv =>
    let pCtx := parseClaimContext hdr.rest
    let pA := parseAddrWords pCtx.rest
    (parseOptAddrWords pA.rest).hasAddr = false
  | .eval =>
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddrWords pCtx.rest
    let pOut := parseAddrWords pIn.rest
    (parseOptAddrWords pOut.rest).hasAddr = false
  | .binding | .reveal | .contains | .retired | .unknown => True

/-- Every constant covered by seed `addr` is stored in `env`, carries full byte-tied builder +
kernel provenance `ConstOriginInLoaded rt st ci`, and in EVERY `Model V env` at every level/bvar
assignment its type denotes a set inhabited by `M.cval ci.name φ`. -/
def SeedAllInhabited (V : Type w) [SetTheory V]
    (rt : WRoleTable) (p : VerifyParams) (st : LoadedEnv) (env : Env .anon)
    (addr : DigestWords) : Prop :=
  ∃ raw pc,
    (addr, raw) ∈ p.consts ∧
    blake3PureWords raw = addr ∧
    parseWConstantWithRefs raw = some pc ∧
    match pc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords addr idx m)) = some ci ∧
          ConstOriginInLoaded rt st ci ∧
          ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
            ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
              SetTheory.Mem (M.cval ci.name φ) T) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords addr idx ct.cidx)) = some ci ∧
              ConstOriginInLoaded rt st ci ∧
              ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
                ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
                  SetTheory.Mem (M.cval ci.name φ) T
        | .defn _ | .recr _ => True)
    | _ =>
      ∃ ci, env.find? (keyOfAddr rt addr) = some ci ∧
        ConstOriginInLoaded rt st ci ∧
        ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
            SetTheory.Mem (M.cval ci.name φ) T

end IxCCAiur.IxVM.VerifySemantics
