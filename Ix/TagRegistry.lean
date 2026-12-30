/-
  Ix 0.6.0 ("Bourbaki") Single 4-Bank `TagN(4)` Registry (`Ix.TagRegistry`).

  Single source of truth for top-level `Ix 0.6.0` object tags, outer `IxVersion`
  (`[0x00, 0x06]`) framing, validator IDs, and derived `SecurityLevel`:
  - `0x0..0xB` (Expr) and `0xC..0xD` (Constant `Muts`/`ConstantInfo 0..7`)
    remain frozen and untouched (zero Gratzer `Sig`/`Body` split, zero
    `unfolded_bodies` slots).
  - `0xE` Rung 1 (`E0..E7`): core claims & commitments (eliminating legacy
    `.ixe` `E4`/`E5` collision).
  - `0xE8 xx` (Bank 0): extended claims & preimages (`00..11` incl. live drift
    fix `E8 0D..10`, `0C` `RoleTableV6` superseding deprecated migration-only
    `03`, `11` versioned `AccFfiClaim` `[0xE8, 0x11, 0x00, 0x06]`, plus `20..25`
    `IxNS` claims).
  - `0xE9 xx` (Bank 1): storage, file, container, report, manifest & pin headers
    (`00..17` incl. `17` `.ixffi` `AccFfiArtifact`, plus `18..23` IxDE 0.7 & Infra
    control-plane objects, plus `24..25` WHIR ACC `.ix.cert` / `.ixffi` trailers,
    wire `[0xE9, kind, major, minor]`,
    replacing ASCII magics and JSON-first formats).
  - `0xEA xx` (Bank 2): identity, network, RPC & sealed envelopes (`00..0A`,
    `10..14`, wire `[0xEA, kind, major, minor]`).
  - `0xEB xx` (Bank 3): reserved / experimental / local dev.
  - `0xF` Rung 1 (`F0..F7`): core proofs (`F6` retired).
  - `0xF8 xx` (Bank 0): extended proofs (`00..03`, `20..22`, `24`) and
    `H-CBPT` Merkle proofs (`40..42`).
  - `0xF9 xx` (Bank 1): proof-system & signature payloads (`00..02`, `04..05`
    `CertiWHIR` Option D2 `WHIR-in-WHIR` `WhirEnvelopeHeaderV2`, `10..11`,
    `20..22`, wire `[0xF9, alg, major, minor]`). `securityLevelOf` is a pure
    total function of `0xF9 xx`. Zero slots exist for `SLH-DSA-128s/192s`,
    KZG (`BLS12-381`, or retired `BN254` / `IXL3BN1\0`), or `Ed25519CompatV05`.
-/

module

public import Ix.Version

set_option autoImplicit false

@[expose] public section

namespace Ix.TagRegistry

/-- Pure derived security level of a `0xF9 xx` proof-system or signature tag. -/
inductive SecurityLevel where
  | qrom128HashOnly
  | qrom100HashOnly
  | conjecturedQrom128Lattice
  | cat5LatticeSig
  | legacyAkitaCat1
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace SecurityLevel

/-- Canonical 1-byte code matching the `Ix 1.0` specification. -/
def code : SecurityLevel → UInt8
  | .qrom128HashOnly => 0x80
  | .qrom100HashOnly => 0x64
  | .conjecturedQrom128Lattice => 0x70
  | .cat5LatticeSig => 0x71
  | .legacyAkitaCat1 => 0x21

/-- True iff the tag is allowed in production verification. -/
def isProductionAllowed : SecurityLevel → Bool
  | .legacyAkitaCat1 => false
  | _ => true

end SecurityLevel

/-- Object classification for a `TagRegistry` entry. -/
inductive TagBank where
  | eRung1
  | e8
  | e9
  | ea
  | fRung1
  | f8
  | f9
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Every allocated `Ix 1.0` top-level `TagN(4)` slot (flags `0xE` and `0xF`).
Note `0xC`–`0xD` (`ConstantInfo`) and `0x0`–`0xB` (`Expr`) are intentionally
excluded and frozen. -/
inductive ObjectTag where
  -- 0xE Rung 1 (E0 reserved; E1..E7 active)
  | comm                      -- E1
  | assumptionTree            -- E2
  | evalClaim                 -- E3
  | checkClaim                -- E4
  | checkEnvClaim             -- E5
  | revealClaim               -- E6
  | containsClaim             -- E7
  -- 0xE8 xx (Bank 0): Extended Claims & Preimages (E8 01 retired; 03 deprecated migration-only; 06..0A legacy)
  | catalogClaim              -- E8 00
  | bindingClaim              -- E8 02
  | roleTable                 -- E8 03 (deprecated v0.5 migration-only; use roleTableV6)
  | literalClass              -- E8 04
  | compileClaim              -- E8 05
  | elabClaim                 -- E8 0B
  | roleTableV6               -- E8 0C (112-slot sparse union RoleTableV6)
  | dynamicLinkStatement      -- E8 0D (drift fix vs proof.rs)
  | evalAssumption            -- E8 0E (drift fix vs proof.rs)
  | linkedCircuitEntry        -- E8 0F (drift fix vs proof.rs)
  | circuitMeta               -- E8 10 (unhashed §7 trailer; drift fix vs Claim.lean/proof.rs)
  | accFfiClaim               -- E8 11 (Argument-Carrying FFI AccFfiClaim; 4-byte versioned header [0xE8, 0x11, 0x00, 0x06])
  | ixnsAuthClaim             -- E8 20
  | ixnsDelegationClaim       -- E8 21
  | ixnsRootClaim             -- E8 22
  | ixnsUpdateEnvelope        -- E8 23
  | ixnsRevealPredicateClaim  -- E8 24
  | fsBlob                    -- E8 25
  -- 0xE9 xx (Bank 1): Storage, File, Container, Report, Manifest & Pin Headers
  | ixeEnv                    -- E9 00
  | ixsSlab                   -- E9 01
  | ixspSlabIndex             -- E9 02
  | gitPointer                -- E9 03 (IXPT)
  | ixcCatalog                -- E9 04
  | ixesShard                 -- E9 05
  | ixprofProfile             -- E9 06
  | modelAdvice               -- E9 07 (IXVMMDL)
  | b2m16Outboard             -- E9 08
  | binaryCert                -- E9 09 (IxCC .ix.cert)
  | workspaceRevision         -- E9 0A (IXRV/IXSM)
  | eventsLog                 -- E9 0B (events.ixonlog)
  | proxyTranscript           -- E9 0C (AMPT)
  | storedPlan                -- E9 0D (AgentM)
  | workerFrame               -- E9 0E (IxDE AMX0/IXW1)
  | toolReport                -- E9 0F (typed CLI diagnostic/report union)
  | benchReport               -- E9 10 (replaces JSON bench schema)
  | migrationManifest         -- E9 11 (v0.5 [u8;32] -> v1.0 B2M16 [u8;64])
  | artifactPin               -- E9 12 (replaces *.pin.json / outer-meta.json)
  | compileEquations          -- E9 13 (replaces compile-equations JSON)
  | tensorBlob                -- E9 14 (64B-aligned TensorBlobV1 weights/tensors)
  | ixhBinderHints            -- E9 15 (.ixh untrusted RLE PropWhen/waveRank sidecar)
  | ixsplitPlan               -- E9 16 (.ixsplit untrusted sub-declaration sharding plan)
  | accFfiArtifact            -- E9 17 (.ixffi Argument-Carrying FFI artifact bundle [0xE9, 0x17, 0x00, 0x06])
  | wikiPageOp                -- E9 18 (IxDE 0.7 Verso wiki causal op / snapshot)
  | issueOp                   -- E9 19 (IxDE 0.7 proof-gated issue causal op / spec)
  | reviewRecord              -- E9 1A (IxDE 0.7 merge proposal & PQ review record)
  | convNode                  -- E9 1B (IxDE 0.7 MCT ConvNode envelope; inner 1-byte subtype 0..8)
  | importEnvSnapshot         -- E9 1C (IxDE 0.7 pre-indexed LoadedImportEnv snapshot)
  | preIxon                   -- E9 1D (IxDE 0.7 PreIxon .ixp pre-elab IR on 64 B B2M16)
  | ixccIncEntry              -- E9 1E (IxDE 0.7 IxCC.Incremental per-fn cache entry)
  | infraFleetSpec            -- E9 1F (IxDE 0.7 Infra EC2/GPU/Xeon fleet spec)
  | infraStorageSpec          -- E9 20 (IxDE 0.7 Infra S3 CAS + Forgejo storage spec)
  | infraCostPolicy           -- E9 21 (IxDE 0.7 Infra pinned SkuSnapshot & u64 spend cap policy)
  | infraReceipt              -- E9 22 (IxDE 0.7 Infra live-inventory / CostExplorer reconcile receipt)
  | infraWalEntry             -- E9 23 (IxDE 0.7 Infra E0 PendingBoundary WAL record)
  | ixCertWhirAcc             -- E9 24 (Ix 0.7 WHIR ACC .ix.cert trailer [0xE9, 0x24, 0x00, 0x06])
  | ixFfiWhirAcc              -- E9 25 (Ix 0.7 WHIR ACC .ixffi trailer [0xE9, 0x25, 0x00, 0x06])
  -- 0xEA xx (Bank 2): Identity, Network, RPC & Sealed Envelopes
  | deviceCertV1              -- EA 00
  | deviceRevocationList      -- EA 01
  | swarmTicketV1             -- EA 02
  | nodeCapsV1                -- EA 03
  | jobDescriptorV1           -- EA 04
  | endpointRecord            -- EA 05
  | softReceipt               -- EA 06
  | epochBundle               -- EA 07
  | hsmRootDelegationCert     -- EA 08
  | sealedEnvelope            -- EA 09
  | teeQuote                  -- EA 0A
  | rpcBlob                   -- EA 10
  | rpcGitPack                -- EA 11
  | rpcCluster                -- EA 12
  | rpcSwarm                  -- EA 13
  | rpcIxnsResolve            -- EA 14
  -- 0xF Rung 1 (F6 retired; F0..F5, F7 active)
  | evalProof                 -- F0
  | checkProof                -- F1
  | checkEnvProof             -- F2
  | revealProof               -- F3
  | containsProof             -- F4
  | catalogProof              -- F5
  | bindingProof              -- F7
  -- 0xF8 xx (Bank 0): Extended Proofs & H-CBPT Merkle Proofs
  | compileProof              -- F8 00
  | dynamicLinkProof          -- F8 01
  | elabProof                 -- F8 02
  | hostAdmissionReceipt      -- F8 03 (replaces IXHC)
  | ixnsAuthProof             -- F8 20
  | ixnsDelegationProof       -- F8 21
  | ixnsRootProof             -- F8 22
  | ixnsRevealPredicateProof  -- F8 24
  | hcbptInclusionProof       -- F8 40
  | hcbptNonInclusionProof    -- F8 41
  | hcbptPrefixListingProof   -- F8 42
  -- 0xF9 xx (Bank 1): Proof-System & Signature Payloads
  | certifriV7_128            -- F9 00
  | certifriV7_100            -- F9 01
  | certifriV7_128Zk          -- F9 02
  | certiWhirV7_128           -- F9 04 (CertiWHIR Option D2 transparent, WhirEnvelopeHeaderV2)
  | certiWhirV7_128Zk         -- F9 05 (CertiWHIR Option D2 ZOOK ZK < 500 KiB, WhirEnvelopeHeaderV2)
  | hachiko256                -- F9 10
  | legacyAkitaCat1           -- F9 11 (test-only; banned in production)
  | slhDsaBlake2b256s         -- F9 20
  | slhDsaShake256s           -- F9 21
  | mlDsa87CoSig              -- F9 22
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace ObjectTag

/-- Exact `TagN(4)` wire bytes (1 byte for Rung 1, 2 bytes for Bank 0..2). -/
def wireBytes : ObjectTag → List UInt8
  | .comm                     => [0xE1]
  | .assumptionTree           => [0xE2]
  | .evalClaim                => [0xE3]
  | .checkClaim               => [0xE4]
  | .checkEnvClaim            => [0xE5]
  | .revealClaim              => [0xE6]
  | .containsClaim            => [0xE7]
  | .catalogClaim             => [0xE8, 0x00]
  | .bindingClaim             => [0xE8, 0x02]
  | .roleTable                => [0xE8, 0x03]
  | .literalClass             => [0xE8, 0x04]
  | .compileClaim             => [0xE8, 0x05]
  | .elabClaim                => [0xE8, 0x0B]
  | .roleTableV6              => [0xE8, 0x0C]
  | .dynamicLinkStatement     => [0xE8, 0x0D]
  | .evalAssumption           => [0xE8, 0x0E]
  | .linkedCircuitEntry       => [0xE8, 0x0F]
  | .circuitMeta              => [0xE8, 0x10]
  | .accFfiClaim              => [0xE8, 0x11]
  | .ixnsAuthClaim            => [0xE8, 0x20]
  | .ixnsDelegationClaim      => [0xE8, 0x21]
  | .ixnsRootClaim            => [0xE8, 0x22]
  | .ixnsUpdateEnvelope       => [0xE8, 0x23]
  | .ixnsRevealPredicateClaim => [0xE8, 0x24]
  | .fsBlob                   => [0xE8, 0x25]
  | .ixeEnv                   => [0xE9, 0x00]
  | .ixsSlab                  => [0xE9, 0x01]
  | .ixspSlabIndex            => [0xE9, 0x02]
  | .gitPointer               => [0xE9, 0x03]
  | .ixcCatalog               => [0xE9, 0x04]
  | .ixesShard                => [0xE9, 0x05]
  | .ixprofProfile            => [0xE9, 0x06]
  | .modelAdvice              => [0xE9, 0x07]
  | .b2m16Outboard            => [0xE9, 0x08]
  | .binaryCert               => [0xE9, 0x09]
  | .workspaceRevision        => [0xE9, 0x0A]
  | .eventsLog                => [0xE9, 0x0B]
  | .proxyTranscript          => [0xE9, 0x0C]
  | .storedPlan               => [0xE9, 0x0D]
  | .workerFrame              => [0xE9, 0x0E]
  | .toolReport               => [0xE9, 0x0F]
  | .benchReport              => [0xE9, 0x10]
  | .migrationManifest        => [0xE9, 0x11]
  | .artifactPin              => [0xE9, 0x12]
  | .compileEquations         => [0xE9, 0x13]
  | .tensorBlob               => [0xE9, 0x14]
  | .ixhBinderHints           => [0xE9, 0x15]
  | .ixsplitPlan              => [0xE9, 0x16]
  | .accFfiArtifact           => [0xE9, 0x17]
  | .wikiPageOp               => [0xE9, 0x18]
  | .issueOp                  => [0xE9, 0x19]
  | .reviewRecord             => [0xE9, 0x1A]
  | .convNode                 => [0xE9, 0x1B]
  | .importEnvSnapshot        => [0xE9, 0x1C]
  | .preIxon                  => [0xE9, 0x1D]
  | .ixccIncEntry             => [0xE9, 0x1E]
  | .infraFleetSpec           => [0xE9, 0x1F]
  | .infraStorageSpec         => [0xE9, 0x20]
  | .infraCostPolicy          => [0xE9, 0x21]
  | .infraReceipt             => [0xE9, 0x22]
  | .infraWalEntry            => [0xE9, 0x23]
  | .ixCertWhirAcc            => [0xE9, 0x24]
  | .ixFfiWhirAcc             => [0xE9, 0x25]
  | .deviceCertV1             => [0xEA, 0x00]
  | .deviceRevocationList     => [0xEA, 0x01]
  | .swarmTicketV1            => [0xEA, 0x02]
  | .nodeCapsV1               => [0xEA, 0x03]
  | .jobDescriptorV1          => [0xEA, 0x04]
  | .endpointRecord           => [0xEA, 0x05]
  | .softReceipt              => [0xEA, 0x06]
  | .epochBundle              => [0xEA, 0x07]
  | .hsmRootDelegationCert    => [0xEA, 0x08]
  | .sealedEnvelope           => [0xEA, 0x09]
  | .teeQuote                 => [0xEA, 0x0A]
  | .rpcBlob                  => [0xEA, 0x10]
  | .rpcGitPack               => [0xEA, 0x11]
  | .rpcCluster               => [0xEA, 0x12]
  | .rpcSwarm                 => [0xEA, 0x13]
  | .rpcIxnsResolve           => [0xEA, 0x14]
  | .evalProof                => [0xF0]
  | .checkProof               => [0xF1]
  | .checkEnvProof            => [0xF2]
  | .revealProof              => [0xF3]
  | .containsProof            => [0xF4]
  | .catalogProof             => [0xF5]
  | .bindingProof             => [0xF7]
  | .compileProof             => [0xF8, 0x00]
  | .dynamicLinkProof         => [0xF8, 0x01]
  | .elabProof                => [0xF8, 0x02]
  | .hostAdmissionReceipt     => [0xF8, 0x03]
  | .ixnsAuthProof            => [0xF8, 0x20]
  | .ixnsDelegationProof      => [0xF8, 0x21]
  | .ixnsRootProof            => [0xF8, 0x22]
  | .ixnsRevealPredicateProof => [0xF8, 0x24]
  | .hcbptInclusionProof      => [0xF8, 0x40]
  | .hcbptNonInclusionProof   => [0xF8, 0x41]
  | .hcbptPrefixListingProof  => [0xF8, 0x42]
  | .certifriV7_128           => [0xF9, 0x00]
  | .certifriV7_100           => [0xF9, 0x01]
  | .certifriV7_128Zk         => [0xF9, 0x02]
  | .certiWhirV7_128          => [0xF9, 0x04]
  | .certiWhirV7_128Zk        => [0xF9, 0x05]
  | .hachiko256               => [0xF9, 0x10]
  | .legacyAkitaCat1          => [0xF9, 0x11]
  | .slhDsaBlake2b256s        => [0xF9, 0x20]
  | .slhDsaShake256s          => [0xF9, 0x21]
  | .mlDsa87CoSig             => [0xF9, 0x22]

/-- Wire bytes as a `ByteArray`. -/
def toByteArray (t : ObjectTag) : ByteArray :=
  ByteArray.mk t.wireBytes.toArray

/-- Exact `TagN(4)` flag (`0xE` or `0xF`) and decoded integer value. -/
def tagN4 (t : ObjectTag) : UInt8 × Nat :=
  match t.wireBytes with
  | [b] => (b >>> 4, (b &&& 0x07).toNat)
  | [b0, b1] => (b0 >>> 4, 8 + (b0 &&& 0x03).toNat * 256 + b1.toNat)
  | _ => (0, 0)

/-- Bank classification for `t`. -/
def bank : ObjectTag → TagBank
  | .comm | .assumptionTree | .evalClaim | .checkClaim | .checkEnvClaim
  | .revealClaim | .containsClaim => .eRung1
  | .catalogClaim | .bindingClaim | .roleTable | .literalClass | .compileClaim
  | .elabClaim | .roleTableV6 | .dynamicLinkStatement | .evalAssumption | .linkedCircuitEntry
  | .circuitMeta | .accFfiClaim | .ixnsAuthClaim | .ixnsDelegationClaim | .ixnsRootClaim
  | .ixnsUpdateEnvelope | .ixnsRevealPredicateClaim | .fsBlob => .e8
  | .ixeEnv | .ixsSlab | .ixspSlabIndex | .gitPointer | .ixcCatalog | .ixesShard
  | .ixprofProfile | .modelAdvice | .b2m16Outboard | .binaryCert
  | .workspaceRevision | .eventsLog | .proxyTranscript | .storedPlan
  | .workerFrame | .toolReport | .benchReport | .migrationManifest
  | .artifactPin | .compileEquations | .tensorBlob | .ixhBinderHints | .ixsplitPlan
  | .accFfiArtifact | .wikiPageOp | .issueOp | .reviewRecord | .convNode
  | .importEnvSnapshot | .preIxon | .ixccIncEntry | .infraFleetSpec
  | .infraStorageSpec | .infraCostPolicy | .infraReceipt | .infraWalEntry
  | .ixCertWhirAcc | .ixFfiWhirAcc => .e9
  | .deviceCertV1 | .deviceRevocationList | .swarmTicketV1 | .nodeCapsV1
  | .jobDescriptorV1 | .endpointRecord | .softReceipt | .epochBundle
  | .hsmRootDelegationCert | .sealedEnvelope | .teeQuote | .rpcBlob
  | .rpcGitPack | .rpcCluster | .rpcSwarm | .rpcIxnsResolve => .ea
  | .evalProof | .checkProof | .checkEnvProof | .revealProof | .containsProof
  | .catalogProof | .bindingProof => .fRung1
  | .compileProof | .dynamicLinkProof | .elabProof | .hostAdmissionReceipt
  | .ixnsAuthProof | .ixnsDelegationProof | .ixnsRootProof
  | .ixnsRevealPredicateProof | .hcbptInclusionProof
  | .hcbptNonInclusionProof | .hcbptPrefixListingProof => .f8
  | .certifriV7_128 | .certifriV7_100 | .certifriV7_128Zk
  | .certiWhirV7_128 | .certiWhirV7_128Zk | .hachiko256
  | .legacyAkitaCat1 | .slhDsaBlake2b256s | .slhDsaShake256s
  | .mlDsa87CoSig => .f9

/-- True iff the wire header carries an outer 2-byte `IxVersion` immediately
after the 2-byte `TagN(4)` tag (`0xE9`, `0xEA`, `0xF9`, plus versioned `0xE8 0x11`
`AccFfiClaim` = 4-byte header). -/
def carriesIxVersion (t : ObjectTag) : Bool :=
  match t with
  | .accFfiClaim => true
  | _ =>
    match t.bank with
    | .e9 | .ea | .f9 => true
    | _ => false

/-- True iff `t` is banned from production acceptance (currently `F9 11`). -/
def isTestOnly (t : ObjectTag) : Bool :=
  match t with
  | .legacyAkitaCat1 => true
  | _ => false

/-- True iff `t` is deprecated and kept strictly for `v0.5 -> v1.0` migration
(currently legacy `E8 03` `roleTable`, superseded by `E8 0C` `roleTableV6`). -/
def isDeprecatedMigrationOnly (t : ObjectTag) : Bool :=
  match t with
  | .roleTable => true
  | _ => false

/-- True iff `t` is allowed in fresh `Ix 1.0` production emission/acceptance
(excludes test-only `F9 11` and deprecated migration-only `E8 03`). -/
def isProductionAllowed (t : ObjectTag) : Bool :=
  !t.isTestOnly && !t.isDeprecatedMigrationOnly

/-- Complete ordered enumeration of all 107 allocated `Ix 0.7` / `Ix 1.0` enum entries
(106 non-test-only slots; 106 non-deprecated slots; 105 strict production slots
excluding test-only `F9 11` and deprecated migration-only `E8 03`). -/
def all : List ObjectTag := [
  .comm, .assumptionTree, .evalClaim, .checkClaim, .checkEnvClaim,
  .revealClaim, .containsClaim,
  .catalogClaim, .bindingClaim, .roleTable, .literalClass, .compileClaim,
  .elabClaim, .roleTableV6, .dynamicLinkStatement, .evalAssumption, .linkedCircuitEntry,
  .circuitMeta, .accFfiClaim, .ixnsAuthClaim, .ixnsDelegationClaim, .ixnsRootClaim,
  .ixnsUpdateEnvelope, .ixnsRevealPredicateClaim, .fsBlob,
  .ixeEnv, .ixsSlab, .ixspSlabIndex, .gitPointer, .ixcCatalog, .ixesShard,
  .ixprofProfile, .modelAdvice, .b2m16Outboard, .binaryCert,
  .workspaceRevision, .eventsLog, .proxyTranscript, .storedPlan,
  .workerFrame, .toolReport, .benchReport, .migrationManifest,
  .artifactPin, .compileEquations, .tensorBlob, .ixhBinderHints, .ixsplitPlan,
  .accFfiArtifact,
  .wikiPageOp, .issueOp, .reviewRecord, .convNode, .importEnvSnapshot,
  .preIxon, .ixccIncEntry, .infraFleetSpec, .infraStorageSpec,
  .infraCostPolicy, .infraReceipt, .infraWalEntry,
  .ixCertWhirAcc, .ixFfiWhirAcc,
  .deviceCertV1, .deviceRevocationList, .swarmTicketV1, .nodeCapsV1,
  .jobDescriptorV1, .endpointRecord, .softReceipt, .epochBundle,
  .hsmRootDelegationCert, .sealedEnvelope, .teeQuote, .rpcBlob,
  .rpcGitPack, .rpcCluster, .rpcSwarm, .rpcIxnsResolve,
  .evalProof, .checkProof, .checkEnvProof, .revealProof, .containsProof,
  .catalogProof, .bindingProof,
  .compileProof, .dynamicLinkProof, .elabProof, .hostAdmissionReceipt,
  .ixnsAuthProof, .ixnsDelegationProof, .ixnsRootProof,
  .ixnsRevealPredicateProof, .hcbptInclusionProof,
  .hcbptNonInclusionProof, .hcbptPrefixListingProof,
  .certifriV7_128, .certifriV7_100, .certifriV7_128Zk,
  .certiWhirV7_128, .certiWhirV7_128Zk, .hachiko256,
  .legacyAkitaCat1, .slhDsaBlake2b256s, .slhDsaShake256s, .mlDsa87CoSig
]

end ObjectTag

/-- Closed subtype of `0xF9 xx` proof-system & signature tags so
`securityLevelOf` is a pure total function with no fallback arm. -/
inductive CryptoPayloadTag where
  | certifriV7_128      -- F9 00
  | certifriV7_100      -- F9 01
  | certifriV7_128Zk    -- F9 02
  | certiWhirV7_128     -- F9 04
  | certiWhirV7_128Zk   -- F9 05
  | hachiko256          -- F9 10
  | legacyAkitaCat1     -- F9 11 (test-only)
  | slhDsaBlake2b256s   -- F9 20
  | slhDsaShake256s     -- F9 21
  | mlDsa87CoSig        -- F9 22
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure total `securityLevelOf` for every `0xF9 xx` tag. -/
def securityLevelOf : CryptoPayloadTag → SecurityLevel
  | .certifriV7_128    => .qrom128HashOnly
  | .certifriV7_100    => .qrom100HashOnly
  | .certifriV7_128Zk  => .qrom128HashOnly
  | .certiWhirV7_128   => .qrom128HashOnly
  | .certiWhirV7_128Zk => .qrom128HashOnly
  | .hachiko256        => .conjecturedQrom128Lattice
  | .legacyAkitaCat1   => .legacyAkitaCat1
  | .slhDsaBlake2b256s => .qrom128HashOnly
  | .slhDsaShake256s   => .qrom128HashOnly
  | .mlDsa87CoSig      => .cat5LatticeSig

/-- Extract `CryptoPayloadTag` from `ObjectTag` when in bank `0xF9`. -/
def ObjectTag.toCryptoPayloadTag? : ObjectTag → Option CryptoPayloadTag
  | .certifriV7_128    => some .certifriV7_128
  | .certifriV7_100    => some .certifriV7_100
  | .certifriV7_128Zk  => some .certifriV7_128Zk
  | .certiWhirV7_128   => some .certiWhirV7_128
  | .certiWhirV7_128Zk => some .certiWhirV7_128Zk
  | .hachiko256        => some .hachiko256
  | .legacyAkitaCat1   => some .legacyAkitaCat1
  | .slhDsaBlake2b256s => some .slhDsaBlake2b256s
  | .slhDsaShake256s   => some .slhDsaShake256s
  | .mlDsa87CoSig      => some .mlDsa87CoSig
  | _                  => none

/-- Pure derived `SecurityLevel` for an `ObjectTag`, if it is a `0xF9 xx` payload. -/
def ObjectTag.securityLevel? (t : ObjectTag) : Option SecurityLevel :=
  t.toCryptoPayloadTag?.map securityLevelOf

/-- Map a single Rung-1 `0xE` byte (`0xE0..0xE7`) to its `ObjectTag`. -/
def decodeERung1? : UInt8 → Option ObjectTag
  | 0xE1 => some .comm
  | 0xE2 => some .assumptionTree
  | 0xE3 => some .evalClaim
  | 0xE4 => some .checkClaim
  | 0xE5 => some .checkEnvClaim
  | 0xE6 => some .revealClaim
  | 0xE7 => some .containsClaim
  | _    => none

/-- Map a single Rung-1 `0xF` byte (`0xF0..0xF7`) to its `ObjectTag`. -/
def decodeFRung1? : UInt8 → Option ObjectTag
  | 0xF0 => some .evalProof
  | 0xF1 => some .checkProof
  | 0xF2 => some .checkEnvProof
  | 0xF3 => some .revealProof
  | 0xF4 => some .containsProof
  | 0xF5 => some .catalogProof
  | 0xF7 => some .bindingProof
  | _    => none

/-- Map a `0xE8 sub` byte to its `ObjectTag`. -/
def decodeE8? : UInt8 → Option ObjectTag
  | 0x00 => some .catalogClaim
  | 0x02 => some .bindingClaim
  | 0x03 => some .roleTable
  | 0x04 => some .literalClass
  | 0x05 => some .compileClaim
  | 0x0B => some .elabClaim
  | 0x0C => some .roleTableV6
  | 0x0D => some .dynamicLinkStatement
  | 0x0E => some .evalAssumption
  | 0x0F => some .linkedCircuitEntry
  | 0x10 => some .circuitMeta
  | 0x11 => some .accFfiClaim
  | 0x20 => some .ixnsAuthClaim
  | 0x21 => some .ixnsDelegationClaim
  | 0x22 => some .ixnsRootClaim
  | 0x23 => some .ixnsUpdateEnvelope
  | 0x24 => some .ixnsRevealPredicateClaim
  | 0x25 => some .fsBlob
  | _    => none

/-- Map a `0xE9 sub` byte to its `ObjectTag`. -/
def decodeE9? : UInt8 → Option ObjectTag
  | 0x00 => some .ixeEnv
  | 0x01 => some .ixsSlab
  | 0x02 => some .ixspSlabIndex
  | 0x03 => some .gitPointer
  | 0x04 => some .ixcCatalog
  | 0x05 => some .ixesShard
  | 0x06 => some .ixprofProfile
  | 0x07 => some .modelAdvice
  | 0x08 => some .b2m16Outboard
  | 0x09 => some .binaryCert
  | 0x0A => some .workspaceRevision
  | 0x0B => some .eventsLog
  | 0x0C => some .proxyTranscript
  | 0x0D => some .storedPlan
  | 0x0E => some .workerFrame
  | 0x0F => some .toolReport
  | 0x10 => some .benchReport
  | 0x11 => some .migrationManifest
  | 0x12 => some .artifactPin
  | 0x13 => some .compileEquations
  | 0x14 => some .tensorBlob
  | 0x15 => some .ixhBinderHints
  | 0x16 => some .ixsplitPlan
  | 0x17 => some .accFfiArtifact
  | 0x18 => some .wikiPageOp
  | 0x19 => some .issueOp
  | 0x1A => some .reviewRecord
  | 0x1B => some .convNode
  | 0x1C => some .importEnvSnapshot
  | 0x1D => some .preIxon
  | 0x1E => some .ixccIncEntry
  | 0x1F => some .infraFleetSpec
  | 0x20 => some .infraStorageSpec
  | 0x21 => some .infraCostPolicy
  | 0x22 => some .infraReceipt
  | 0x23 => some .infraWalEntry
  | 0x24 => some .ixCertWhirAcc
  | 0x25 => some .ixFfiWhirAcc
  | _    => none

/-- Map a `0xEA sub` byte to its `ObjectTag`. -/
def decodeEA? : UInt8 → Option ObjectTag
  | 0x00 => some .deviceCertV1
  | 0x01 => some .deviceRevocationList
  | 0x02 => some .swarmTicketV1
  | 0x03 => some .nodeCapsV1
  | 0x04 => some .jobDescriptorV1
  | 0x05 => some .endpointRecord
  | 0x06 => some .softReceipt
  | 0x07 => some .epochBundle
  | 0x08 => some .hsmRootDelegationCert
  | 0x09 => some .sealedEnvelope
  | 0x0A => some .teeQuote
  | 0x10 => some .rpcBlob
  | 0x11 => some .rpcGitPack
  | 0x12 => some .rpcCluster
  | 0x13 => some .rpcSwarm
  | 0x14 => some .rpcIxnsResolve
  | _    => none

/-- Map a `0xF8 sub` byte to its `ObjectTag`. -/
def decodeF8? : UInt8 → Option ObjectTag
  | 0x00 => some .compileProof
  | 0x01 => some .dynamicLinkProof
  | 0x02 => some .elabProof
  | 0x03 => some .hostAdmissionReceipt
  | 0x20 => some .ixnsAuthProof
  | 0x21 => some .ixnsDelegationProof
  | 0x22 => some .ixnsRootProof
  | 0x24 => some .ixnsRevealPredicateProof
  | 0x40 => some .hcbptInclusionProof
  | 0x41 => some .hcbptNonInclusionProof
  | 0x42 => some .hcbptPrefixListingProof
  | _    => none

/-- Map a `0xF9 sub` byte to its `ObjectTag`. -/
def decodeF9? : UInt8 → Option ObjectTag
  | 0x00 => some .certifriV7_128
  | 0x01 => some .certifriV7_100
  | 0x02 => some .certifriV7_128Zk
  | 0x04 => some .certiWhirV7_128
  | 0x05 => some .certiWhirV7_128Zk
  | 0x10 => some .hachiko256
  | 0x11 => some .legacyAkitaCat1
  | 0x20 => some .slhDsaBlake2b256s
  | 0x21 => some .slhDsaShake256s
  | 0x22 => some .mlDsa87CoSig
  | _    => none

/-- Structured fail-closed rejection reasons for `peekHeader` and validator checks. -/
inductive HeaderError where
  | emptyInput
  | truncated (needed available : Nat)
  | notTopLevelTag (lead : UInt8)
  | retiredTag (b0 : UInt8) (b1? : Option UInt8)
  | legacyContainerSlot (sub : UInt8)
  | testOnlyTagRejected (tag : ObjectTag)
  | deprecatedMigrationOnlyTag (tag : ObjectTag)
  | unallocatedTag (b0 : UInt8) (b1? : Option UInt8)
  | versionError (err : IxVersion.VersionError)
  | invalidValidator (id : UInt8)
  deriving BEq, DecidableEq, Repr

/-- Decoded top-level header produced by `peekHeader`. -/
structure Header where
  tag : ObjectTag
  version? : Option IxVersion
  payloadOffset : Nat
  securityLevel? : Option SecurityLevel
  deriving BEq, DecidableEq, Repr

/-- True iff `b0` is in the frozen `Expr` (`0x0..0xB`) or `Constant` (`0xC..0xD`)
nibble space, never a top-level claim/container/proof header. -/
@[inline] def isFrozenCoreNibble (b0 : UInt8) : Bool :=
  (b0 >>> 4) ≤ 0x0D

/-- Encode a versioned `ObjectTag` header (`[0xE9|0xEA|0xF9, sub, major, minor]`
or `[0xE8, 0x11, major, minor]`) or unversioned tag header (`[tag...]`). -/
def encodeHeader (tag : ObjectTag) (ver : IxVersion := IxVersion.current) : ByteArray :=
  if tag.carriesIxVersion then
    tag.toByteArray ++ ver.toBytes
  else
    tag.toByteArray

/-- Decode and validate a top-level `Ix 1.0` `TagN(4)` header fail-closed.
When `allowTestOnly = false` (default), `F9 11` (`LegacyAkitaCat1`) is rejected.
When `maxMinor? = some m`, versioned headers with `minor > m` are rejected. -/
def peekHeader (bytes : ByteArray) (allowTestOnly : Bool := false)
    (maxMinor? : Option UInt8 := none) : Except HeaderError Header :=
  if h0 : 0 < bytes.size then
    let b0 := bytes[0]'h0
    if isFrozenCoreNibble b0 then
      .error (.notTopLevelTag b0)
    else if 0xE0 ≤ b0 && b0 ≤ 0xE7 then
      match decodeERung1? b0 with
      | some tag => .ok ⟨tag, none, 1, none⟩
      | none => .error (.unallocatedTag b0 none)
    else if 0xF0 ≤ b0 && b0 ≤ 0xF7 then
      if b0 == 0xF6 then
        .error (.retiredTag 0xF6 none)
      else
        match decodeFRung1? b0 with
        | some tag => .ok ⟨tag, none, 1, none⟩
        | none => .error (.unallocatedTag b0 none)
    else if b0 == 0xE8 || b0 == 0xE9 || b0 == 0xEA || b0 == 0xEB ||
            b0 == 0xF8 || b0 == 0xF9 || b0 == 0xFA || b0 == 0xFB then
      if h1 : 1 < bytes.size then
        let b1 := bytes[1]'h1
        let tag? : Except HeaderError ObjectTag :=
          if b0 == 0xE8 then
            if b1 == 0x01 then .error (.retiredTag 0xE8 (some 0x01))
            else if 0x06 ≤ b1 && b1 ≤ 0x0A then .error (.legacyContainerSlot b1)
            else match decodeE8? b1 with
              | some t => .ok t
              | none => .error (.unallocatedTag b0 (some b1))
          else if b0 == 0xE9 then
            match decodeE9? b1 with
            | some t => .ok t
            | none => .error (.unallocatedTag b0 (some b1))
          else if b0 == 0xEA then
            match decodeEA? b1 with
            | some t => .ok t
            | none => .error (.unallocatedTag b0 (some b1))
          else if b0 == 0xF8 then
            if b1 == 0x00 && bytes.size ≥ 4 && bytes[2]! == 0x00 && bytes[3]! == 0x06 then
              .error (.retiredTag 0xF8 (some 0x00))
            else
              match decodeF8? b1 with
              | some t => .ok t
              | none => .error (.unallocatedTag b0 (some b1))
          else if b0 == 0xF9 then
            match decodeF9? b1 with
            | some t => .ok t
            | none => .error (.unallocatedTag b0 (some b1))
          else
            .error (.unallocatedTag b0 (some b1))
        match tag? with
        | .error e => .error e
        | .ok tag =>
          if tag.isTestOnly && !allowTestOnly then
            .error (.testOnlyTagRejected tag)
          else if tag.carriesIxVersion then
            match IxVersion.ofBytesAt? bytes 2 with
            | .error ve => .error (.versionError ve)
            | .ok ver =>
              let vcheck := match maxMinor? with
                | some mm => IxVersion.validateSupported ver mm
                | none => IxVersion.validateProduction ver
              match vcheck with
              | .error ve => .error (.versionError ve)
              | .ok v => .ok ⟨tag, some v, 4, tag.securityLevel?⟩
          else
            .ok ⟨tag, none, 2, tag.securityLevel?⟩
      else
        .error (.truncated 2 bytes.size)
    else
      -- Rung 3+ (`EC..EF`, `FC..FF`) reserved for future extensions.
      .error (.unallocatedTag b0 none)
  else
    .error .emptyInput

/-- Strict fresh-`Ix 1.0` production header decoder: rejects both test-only
tags (`F9 11`) and deprecated `v0.5` migration-only tags (`E8 03`).
Use `peekHeader` when reading legacy `v0.5` migration inputs. -/
def peekHeaderProduction (bytes : ByteArray)
    (maxMinor? : Option UInt8 := none) : Except HeaderError Header :=
  match peekHeader bytes (allowTestOnly := false) (maxMinor? := maxMinor?) with
  | .error e => .error e
  | .ok h =>
    if h.tag.isDeprecatedMigrationOnly then
      .error (.deprecatedMigrationOnlyTag h.tag)
    else
      .ok h

/-- Validate a claim scope validator byte (`0..17`).
Retired/reserved validators (`1, 2, 6, 7, 8, 9`) and `>= 18` fail closed here.
Note: `7` (`VALIDATOR_COMPILE_V2`) is admitted solely on `VARIANT_COMPILE_CLAIM`
(`E8 05`) by `Ix.ClaimV1.getScopeV1` (mirroring `crates/ixon/src/claim_v1.rs`). -/
def validateValidatorId (id : UInt8) : Except HeaderError UInt8 :=
  match id with
  | 0 | 3 | 4 | 5 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => .ok id
  | _ => .error (.invalidValidator id)

/-- Check that `ObjectTag.all` has strictly distinct `wireBytes`. -/
def allWireBytesDistinct : Bool :=
  let ws := ObjectTag.all.map ObjectTag.wireBytes
  ws.length == ws.eraseDups.length

/-- Kernel-checked: all 107 allocated `ObjectTag` wire encodings are pairwise disjoint. -/
theorem all_wireBytes_distinct : allWireBytesDistinct = true := by
  decide

/-- Kernel-checked: Ix 0.7 WHIR ACC trailer slots `E9 24` (`ixCertWhirAcc`, `.ix.cert` ACC)
and `E9 25` (`ixFfiWhirAcc`, `.ixffi` ACC) carry 4-byte `IxVersion.current` (`[0x00, 0x06]`)
headers, decode cleanly in production mode, and fail closed on truncation, dev `0xFF.*`,
and non-`0.6` versions while `E9 26` remains unallocated. -/
theorem whirAcc_slots_ok :
    ObjectTag.ixCertWhirAcc.carriesIxVersion = true ∧
    ObjectTag.ixFfiWhirAcc.carriesIxVersion = true ∧
    encodeHeader .ixCertWhirAcc IxVersion.current = ByteArray.mk #[0xE9, 0x24, 0x00, 0x06] ∧
    encodeHeader .ixFfiWhirAcc IxVersion.current = ByteArray.mk #[0xE9, 0x25, 0x00, 0x06] ∧
    peekHeaderProduction (ByteArray.mk #[0xE9, 0x24, 0x00, 0x06]) =
      .ok ⟨.ixCertWhirAcc, some IxVersion.current, 4, none⟩ ∧
    peekHeaderProduction (ByteArray.mk #[0xE9, 0x25, 0x00, 0x06]) =
      .ok ⟨.ixFfiWhirAcc, some IxVersion.current, 4, none⟩ ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x24])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x24, 0x00, 0x05])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x24, 0xFF, 0x00])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x25])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x25, 0x00, 0x07])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x25, 0xFF, 0x00])).isOk = false ∧
    peekHeader (ByteArray.mk #[0xE9, 0x26, 0x00, 0x06]) =
      .error (.unallocatedTag 0xE9 (some 0x26)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: Argument-Carrying FFI slots `E8 11` (`accFfiClaim`) and
`E9 17` (`accFfiArtifact`, `.ixffi`) carry 4-byte `IxVersion.current` (`[0x00, 0x06]`)
headers, decode cleanly in production mode, and fail closed on truncation, dev
`0xFF.*`, and non-`0.6` versions. -/
theorem accFfi_slots_ok :
    ObjectTag.accFfiClaim.carriesIxVersion = true ∧
    ObjectTag.accFfiArtifact.carriesIxVersion = true ∧
    encodeHeader .accFfiClaim IxVersion.current = ByteArray.mk #[0xE8, 0x11, 0x00, 0x06] ∧
    encodeHeader .accFfiArtifact IxVersion.current = ByteArray.mk #[0xE9, 0x17, 0x00, 0x06] ∧
    peekHeaderProduction (ByteArray.mk #[0xE8, 0x11, 0x00, 0x06]) =
      .ok ⟨.accFfiClaim, some IxVersion.current, 4, none⟩ ∧
    peekHeaderProduction (ByteArray.mk #[0xE9, 0x17, 0x00, 0x06]) =
      .ok ⟨.accFfiArtifact, some IxVersion.current, 4, none⟩ ∧
    (peekHeader (ByteArray.mk #[0xE8, 0x11])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE8, 0x11, 0x00])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE8, 0x11, 0x00, 0x05])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE8, 0x11, 0x00, 0x07])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE8, 0x11, 0xFF, 0x00])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x17])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x17, 0x00, 0x05])).isOk = false ∧
    (peekHeader (ByteArray.mk #[0xE9, 0x17, 0xFF, 0x00])).isOk = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: IxDE 0.7 + Infra slots `E9 18..23` decode cleanly, while
`E9 26` remains unallocated. -/
theorem ixde07_new_slots_ok :
    peekHeader (ByteArray.mk #[0xE9, 0x18, 0x00, 0x06]) =
      .ok ⟨.wikiPageOp, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x19, 0x00, 0x06]) =
      .ok ⟨.issueOp, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1A, 0x00, 0x06]) =
      .ok ⟨.reviewRecord, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1B, 0x00, 0x06]) =
      .ok ⟨.convNode, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1C, 0x00, 0x06]) =
      .ok ⟨.importEnvSnapshot, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1D, 0x00, 0x06]) =
      .ok ⟨.preIxon, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1E, 0x00, 0x06]) =
      .ok ⟨.ixccIncEntry, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x1F, 0x00, 0x06]) =
      .ok ⟨.infraFleetSpec, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x20, 0x00, 0x06]) =
      .ok ⟨.infraStorageSpec, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x21, 0x00, 0x06]) =
      .ok ⟨.infraCostPolicy, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x22, 0x00, 0x06]) =
      .ok ⟨.infraReceipt, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x23, 0x00, 0x06]) =
      .ok ⟨.infraWalEntry, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x26, 0x00, 0x06]) =
      .error (.unallocatedTag 0xE9 (some 0x26)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: legacy `E8 03` (`roleTable`) is deprecated migration-only,
still accepted by `peekHeader` for `v0.5` migration, and rejected by
`peekHeaderProduction`. -/
theorem roleTable_deprecated_migration_only :
    ObjectTag.roleTable.isDeprecatedMigrationOnly = true ∧
    ObjectTag.roleTable.isProductionAllowed = false ∧
    ObjectTag.roleTableV6.isDeprecatedMigrationOnly = false ∧
    ObjectTag.roleTableV6.isProductionAllowed = true ∧
    peekHeader (ByteArray.mk #[0xE8, 0x03]) = .ok ⟨.roleTable, none, 2, none⟩ ∧
    peekHeaderProduction (ByteArray.mk #[0xE8, 0x03]) =
      .error (.deprecatedMigrationOnlyTag .roleTable) ∧
    peekHeaderProduction (ByteArray.mk #[0xE8, 0x0C]) =
      .ok ⟨.roleTableV6, none, 2, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: Wave 5A slots `E8 0C` and `E9 14..16` decode cleanly. -/
theorem wave5a_new_slots_ok :
    peekHeader (ByteArray.mk #[0xE8, 0x0C]) = .ok ⟨.roleTableV6, none, 2, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x14, 0x00, 0x06]) =
      .ok ⟨.tensorBlob, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x15, 0x00, 0x06]) =
      .ok ⟨.ixhBinderHints, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x16, 0x00, 0x06]) =
      .ok ⟨.ixsplitPlan, some IxVersion.current, 4, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: every allocated `ObjectTag` round-trips through `encodeHeader` / `peekHeader`. -/
theorem all_roundtrip_peekHeader :
    ObjectTag.all.all (fun t =>
      match peekHeader (encodeHeader t IxVersion.current) (allowTestOnly := true) with
      | .ok h =>
        h.tag == t &&
        h.payloadOffset == (if t.carriesIxVersion then 4 else t.wireBytes.length) &&
        h.version? == (if t.carriesIxVersion then some IxVersion.current else none) &&
        h.securityLevel? == t.securityLevel?
      | .error _ => false) = true := by
  decide

/-- Kernel-checked: retired tags `E8 01` and `F6` fail closed. -/
theorem retired_e8_01_rejected :
    peekHeader (ByteArray.mk #[0xE8, 0x01]) = .error (.retiredTag 0xE8 (some 0x01)) := by
  rfl

theorem retired_f6_rejected :
    peekHeader (ByteArray.mk #[0xF6]) = .error (.retiredTag 0xF6 none) := by
  rfl

/-- Kernel-checked: retired/reserved validators `1, 2, 6, 7, 8, 9` fail closed. -/
theorem retired_validators_rejected :
    ([1, 2, 6, 7, 8, 9] : List UInt8).all (fun v => (validateValidatorId v).isOk == false) = true := by
  decide

/-- Kernel-checked: `0xC`–`0xD` (`ConstantInfo`) and `0x0`–`0xB` (`Expr`) are rejected by `peekHeader`. -/
theorem core_nibbles_frozen :
    ([0x00, 0x73, 0xB5, 0xC0, 0xC3, 0xD0, 0xD7] : List UInt8).all (fun b =>
      match peekHeader (ByteArray.mk #[b]) with
      | .error (.notTopLevelTag _) => true
      | _ => false) = true := by
  decide

/-- Kernel-checked: `F9 11` (`LegacyAkitaCat1`) is rejected in production mode. -/
theorem legacy_akita_rejected_in_prod :
    peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) =
      .error (.testOnlyTagRejected .legacyAkitaCat1) := by
  rfl

/-- Kernel-checked: `0xF9 00` / `F9 02` / `F9 04` / `F9 05` map to `Qrom128HashOnly`,
`F9 10` maps to `ConjecturedQrom128Lattice`, and `F9 01` maps to `Qrom100HashOnly`. -/
theorem securityLevelOf_exact :
    securityLevelOf .certifriV7_128 = .qrom128HashOnly ∧
    securityLevelOf .certifriV7_100 = .qrom100HashOnly ∧
    securityLevelOf .certifriV7_128Zk = .qrom128HashOnly ∧
    securityLevelOf .certiWhirV7_128 = .qrom128HashOnly ∧
    securityLevelOf .certiWhirV7_128Zk = .qrom128HashOnly ∧
    securityLevelOf .hachiko256 = .conjecturedQrom128Lattice ∧
    securityLevelOf .legacyAkitaCat1 = .legacyAkitaCat1 ∧
    securityLevelOf .slhDsaBlake2b256s = .qrom128HashOnly ∧
    securityLevelOf .slhDsaShake256s = .qrom128HashOnly ∧
    securityLevelOf .mlDsa87CoSig = .cat5LatticeSig := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked: `E8 0D..10` live drift tags and `E9 0F..13` typed report/pin tags
decode cleanly, and `0xE4`/`0xE5` are exclusively `CheckClaim`/`CheckEnvClaim` (`.ixe` is `E9 00`). -/
theorem drift_and_report_slots_ok :
    peekHeader (ByteArray.mk #[0xE4]) = .ok ⟨.checkClaim, none, 1, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE5]) = .ok ⟨.checkEnvClaim, none, 1, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x00, 0x00, 0x06]) =
      .ok ⟨.ixeEnv, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE8, 0x0D]) = .ok ⟨.dynamicLinkStatement, none, 2, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE8, 0x0E]) = .ok ⟨.evalAssumption, none, 2, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE8, 0x0F]) = .ok ⟨.linkedCircuitEntry, none, 2, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE8, 0x10]) = .ok ⟨.circuitMeta, none, 2, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x0F, 0x00, 0x06]) =
      .ok ⟨.toolReport, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x10, 0x00, 0x06]) =
      .ok ⟨.benchReport, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x11, 0x00, 0x06]) =
      .ok ⟨.migrationManifest, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x12, 0x00, 0x06]) =
      .ok ⟨.artifactPin, some IxVersion.current, 4, none⟩ ∧
    peekHeader (ByteArray.mk #[0xE9, 0x13, 0x00, 0x06]) =
      .ok ⟨.compileEquations, some IxVersion.current, 4, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reserved/retired 8-byte ASCII payload prefix (`IXL3BN1\0`) formerly used for
legacy BN254 Aiur L3 PLONK proofs. Retired and removed in Ix 0.6.0; these bytes
are permanently reserved (never reused) and rejected fail-closed. -/
def retiredL3Bn254Bytes : List UInt8 :=
  [0x49, 0x58, 0x4C, 0x33, 0x42, 0x4E, 0x31, 0x00]

/-- `retiredL3Bn254Bytes` as a `ByteArray`. -/
def retiredL3Bn254Tag : ByteArray :=
  ByteArray.mk retiredL3Bn254Bytes.toArray

/-- True iff `bytes` begins with the retired `IXL3BN1\0` payload prefix. -/
def isRetiredL3Bn254Tag (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 8 == retiredL3Bn254Bytes

/-- Kernel-checked: `retiredL3Bn254Tag` is reserved/detected fail-closed, does not
match the BLS12-381 `IXL3BL1\0` tag, and is rejected by `peekHeader` (disjoint
from `0xE*` / `0xF*` top-level `TagN(4)` headers). -/
theorem retired_l3_bn254_tag_reserved :
    isRetiredL3Bn254Tag retiredL3Bn254Tag = true ∧
    isRetiredL3Bn254Tag (ByteArray.mk #[0x49, 0x58, 0x4C, 0x33, 0x42, 0x4C, 0x31, 0x00]) = false ∧
    peekHeader retiredL3Bn254Tag = .error (.notTopLevelTag 0x49) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Reserved/retired 9-byte ASCII payload prefix (`IXSTARK6\0`) formerly used for
legacy Protocol `v6` (`Fp^3` + BLAKE3) Endpoint 1 shrunk STARK proofs. Retired and
removed in Ix 0.6.0; permanently reserved (never reused) and rejected fail-closed. -/
def retiredIxStark6Bytes : List UInt8 :=
  [0x49, 0x58, 0x53, 0x54, 0x41, 0x52, 0x4B, 0x36, 0x00]

/-- Reserved/retired 8-byte ASCII payload prefix (`IXAIUR2\0`) formerly used for
legacy Protocol `v6` direct IxVM proofs. Retired in Ix 0.6.0. -/
def retiredIxAiur2Bytes : List UInt8 :=
  [0x49, 0x58, 0x41, 0x49, 0x55, 0x52, 0x32, 0x00]

/-- Reserved/retired 8-byte ASCII payload prefix (`IXAGGR2\0`) formerly used for
legacy Protocol `v6` recursive aggregate proofs. Retired in Ix 0.6.0. -/
def retiredIxAggr2Bytes : List UInt8 :=
  [0x49, 0x58, 0x41, 0x47, 0x47, 0x52, 0x32, 0x00]

/-- Reserved/retired 4-byte framing prefix (`F8 00 00 06`) formerly used for legacy
Protocol `v6` STARK envelopes. Retired in Ix 0.6.0. -/
def retiredF8StarkBytes : List UInt8 :=
  [0xF8, 0x00, 0x00, 0x06]

def retiredIxStark6Tag : ByteArray := ByteArray.mk retiredIxStark6Bytes.toArray
def retiredIxAiur2Tag : ByteArray := ByteArray.mk retiredIxAiur2Bytes.toArray
def retiredIxAggr2Tag : ByteArray := ByteArray.mk retiredIxAggr2Bytes.toArray
def retiredF8StarkTag : ByteArray := ByteArray.mk retiredF8StarkBytes.toArray

/-- True iff `bytes` begins with any retired Protocol `v6` wire prefix
(`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, or `F8 00 00 06`). -/
def isRetiredV6ProofTag (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 9 == retiredIxStark6Bytes ||
  bytes.data.toList.take 8 == retiredIxAiur2Bytes ||
  bytes.data.toList.take 8 == retiredIxAggr2Bytes ||
  bytes.data.toList.take 4 == retiredF8StarkBytes

/-- Kernel-checked: all retired Protocol `v6` proof tags (`IXSTARK6\0`, `IXAIUR2\0`,
`IXAGGR2\0`, `F8 00 00 06`) are detected fail-closed, disjoint from active Pure `v7`
(`F9 00` / `F9 02`) and `CertiWHIR` (`F9 04` / `F9 05`) headers, and rejected by
`peekHeader` (while plain 2-byte `F8 00` `.compileProof` remains valid). -/
theorem retired_v6_tags_reserved :
    isRetiredV6ProofTag retiredIxStark6Tag = true ∧
    isRetiredV6ProofTag retiredIxAiur2Tag = true ∧
    isRetiredV6ProofTag retiredIxAggr2Tag = true ∧
    isRetiredV6ProofTag retiredF8StarkTag = true ∧
    isRetiredV6ProofTag (encodeHeader .certifriV7_128 IxVersion.current) = false ∧
    isRetiredV6ProofTag (encodeHeader .certifriV7_128Zk IxVersion.current) = false ∧
    isRetiredV6ProofTag (encodeHeader .certiWhirV7_128 IxVersion.current) = false ∧
    isRetiredV6ProofTag (encodeHeader .certiWhirV7_128Zk IxVersion.current) = false ∧
    peekHeader retiredIxStark6Tag = .error (.notTopLevelTag 0x49) ∧
    peekHeader retiredIxAiur2Tag = .error (.notTopLevelTag 0x49) ∧
    peekHeader retiredIxAggr2Tag = .error (.notTopLevelTag 0x49) ∧
    peekHeader retiredF8StarkTag = .error (.retiredTag 0xF8 (some 0x00)) ∧
    peekHeader (encodeHeader .compileProof) = .ok ⟨.compileProof, none, 2, none⟩ ∧
    peekHeader (encodeHeader .certiWhirV7_128 IxVersion.current) =
      .ok ⟨.certiWhirV7_128, some IxVersion.current, 4, some .qrom128HashOnly⟩ ∧
    peekHeader (encodeHeader .certiWhirV7_128Zk IxVersion.current) =
      .ok ⟨.certiWhirV7_128Zk, some IxVersion.current, 4, some .qrom128HashOnly⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Ix.TagRegistry
