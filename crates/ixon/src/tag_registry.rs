//! Single 4-bank `TagN(4)` registry for `Ix 0.6.0` ("Bourbaki").
//!
//! Mirrors `Ix/TagRegistry.lean` bijectively:
//! - `0x0..0xB` (`Expr`) and `0xC..0xD` (`ConstantInfo`) are frozen and rejected
//!   by [`peek_header`] (zero Gratzer `Sig`/`Body` split, zero `unfolded_bodies`).
//! - `E0..E7` core claims & commitments (`.ixe` moved to `E9 00`).
//! - `E8 00..25` extended claims & preimages (fixing `E8 0D..10` drift; `E8 0C`
//!   `RoleTableV6` superseding deprecated migration-only `E8 03`; `E8 11`
//!   versioned 4-byte `AccFfiClaim`).
//! - `E9 00..25` containers, manifests, typed reports, pins, tensor blobs,
//!   sidecars, `.ixffi` (`E9 17` `AccFfiArtifact`), IxDE 0.7 / Infra objects
//!   (`E9 18..23` `WikiPageOp`..`InfraWalEntry`), and WHIR ACC trailers
//!   (`E9 24` `IxCertWhirAcc`, `E9 25` `IxFfiWhirAcc`).
//! - `EA 00..14` identity, network, RPC & sealed envelopes.
//! - `F0..F5`/`F7` core proofs (`F6` retired).
//! - `F8 00..42` extended proofs & `H-CBPT` Merkle proofs.
//! - `F9 00..02, 04..05, 10..11, 20..22` proof-system & signature payloads (incl. `F9 04`
//!   `CertiWhirV7_128` & `F9 05` `CertiWhirV7_128Zk`) with pure total
//!   [`security_level_of`].

use core::fmt;

use ix_common::version::{IxVersion, VersionError};

/// Pure derived security level of a `0xF9 xx` proof-system or signature tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SecurityLevel {
  Qrom128HashOnly = 0x80,
  Qrom100HashOnly = 0x64,
  ConjecturedQrom128Lattice = 0x70,
  Cat5LatticeSig = 0x71,
  LegacyAkitaCat1 = 0x21,
}

impl SecurityLevel {
  /// Canonical 1-byte code matching `Ix.TagRegistry.SecurityLevel.code`.
  #[inline]
  pub const fn code(self) -> u8 {
    self as u8
  }

  /// True iff allowed in production verification.
  #[inline]
  pub const fn is_production_allowed(self) -> bool {
    !matches!(self, Self::LegacyAkitaCat1)
  }
}

/// Tag bank classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TagBank {
  ERung1,
  E8,
  E9,
  Ea,
  FRung1,
  F8,
  F9,
}

/// Every allocated `Ix 1.0` top-level `TagN(4)` slot (`0xE` and `0xF` flags).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObjectTag {
  // 0xE Rung 1 (E0 reserved; E1..E7 active)
  Comm,
  AssumptionTree,
  EvalClaim,
  CheckClaim,
  CheckEnvClaim,
  RevealClaim,
  ContainsClaim,
  // 0xE8 xx (Bank 0)
  CatalogClaim,
  BindingClaim,
  /// Deprecated `v0.5` migration-only slot (`E8 03`); use [`ObjectTag::RoleTableV6`].
  RoleTable,
  LiteralClass,
  CompileClaim,
  ElabClaim,
  RoleTableV6,
  DynamicLinkStatement,
  EvalAssumption,
  LinkedCircuitEntry,
  CircuitMeta,
  /// Argument-Carrying FFI claim (`E8 11`, carries 2-byte `IxVersion` → 4-byte header).
  AccFfiClaim,
  IxnsAuthClaim,
  IxnsDelegationClaim,
  IxnsRootClaim,
  IxnsUpdateEnvelope,
  IxnsRevealPredicateClaim,
  FsBlob,
  // 0xE9 xx (Bank 1)
  IxeEnv,
  IxsSlab,
  IxspSlabIndex,
  GitPointer,
  IxcCatalog,
  IxesShard,
  IxprofProfile,
  ModelAdvice,
  B2m16Outboard,
  BinaryCert,
  WorkspaceRevision,
  EventsLog,
  ProxyTranscript,
  StoredPlan,
  WorkerFrame,
  ToolReport,
  BenchReport,
  MigrationManifest,
  ArtifactPin,
  CompileEquations,
  TensorBlob,
  IxhBinderHints,
  IxsplitPlan,
  /// Argument-Carrying FFI artifact (`.ixffi`, `E9 17`, 4-byte versioned header).
  AccFfiArtifact,
  WikiPageOp,
  IssueOp,
  ReviewRecord,
  ConvNode,
  ImportEnvSnapshot,
  PreIxon,
  IxccIncEntry,
  InfraFleetSpec,
  InfraStorageSpec,
  InfraCostPolicy,
  InfraReceipt,
  InfraWalEntry,
  /// Ix 0.7 WHIR ACC `.ix.cert` trailer (`E9 24`, 4-byte versioned header).
  IxCertWhirAcc,
  /// Ix 0.7 WHIR ACC `.ixffi` trailer (`E9 25`, 4-byte versioned header).
  IxFfiWhirAcc,
  // 0xEA xx (Bank 2)
  DeviceCertV1,
  DeviceRevocationList,
  SwarmTicketV1,
  NodeCapsV1,
  JobDescriptorV1,
  EndpointRecord,
  SoftReceipt,
  EpochBundle,
  HsmRootDelegationCert,
  SealedEnvelope,
  TeeQuote,
  RpcBlob,
  RpcGitPack,
  RpcCluster,
  RpcSwarm,
  RpcIxnsResolve,
  // 0xF Rung 1 (F6 retired)
  EvalProof,
  CheckProof,
  CheckEnvProof,
  RevealProof,
  ContainsProof,
  CatalogProof,
  BindingProof,
  // 0xF8 xx (Bank 0)
  CompileProof,
  DynamicLinkProof,
  ElabProof,
  HostAdmissionReceipt,
  IxnsAuthProof,
  IxnsDelegationProof,
  IxnsRootProof,
  IxnsRevealPredicateProof,
  HcbptInclusionProof,
  HcbptNonInclusionProof,
  HcbptPrefixListingProof,
  // 0xF9 xx (Bank 1)
  CertiFriV7_128,
  CertiFriV7_100,
  CertiFriV7_128Zk,
  CertiWhirV7_128,
  CertiWhirV7_128Zk,
  Hachiko256,
  LegacyAkitaCat1,
  SlhDsaBlake2b256s,
  SlhDsaShake256s,
  MlDsa87CoSig,
}

/// Closed subtype of `0xF9 xx` tags so [`security_level_of`] is total.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CryptoPayloadTag {
  CertiFriV7_128,
  CertiFriV7_100,
  CertiFriV7_128Zk,
  CertiWhirV7_128,
  CertiWhirV7_128Zk,
  Hachiko256,
  LegacyAkitaCat1,
  SlhDsaBlake2b256s,
  SlhDsaShake256s,
  MlDsa87CoSig,
}

/// Pure total `security_level_of` matching `Ix.TagRegistry.securityLevelOf`.
#[inline]
pub const fn security_level_of(tag: CryptoPayloadTag) -> SecurityLevel {
  match tag {
    CryptoPayloadTag::CertiFriV7_128
    | CryptoPayloadTag::CertiFriV7_128Zk
    | CryptoPayloadTag::CertiWhirV7_128
    | CryptoPayloadTag::CertiWhirV7_128Zk
    | CryptoPayloadTag::SlhDsaBlake2b256s
    | CryptoPayloadTag::SlhDsaShake256s => SecurityLevel::Qrom128HashOnly,
    CryptoPayloadTag::CertiFriV7_100 => SecurityLevel::Qrom100HashOnly,
    CryptoPayloadTag::Hachiko256 => SecurityLevel::ConjecturedQrom128Lattice,
    CryptoPayloadTag::LegacyAkitaCat1 => SecurityLevel::LegacyAkitaCat1,
    CryptoPayloadTag::MlDsa87CoSig => SecurityLevel::Cat5LatticeSig,
  }
}

impl ObjectTag {
  /// Ordered slice of all 107 allocated `Ix 0.7` / `Ix 1.0` enum entries
  /// (106 non-test-only slots; 106 non-deprecated slots; 105 strict production slots
  /// excluding test-only `F9 11` and deprecated migration-only `E8 03`).
  pub const ALL: [Self; 107] = [
    Self::Comm,
    Self::AssumptionTree,
    Self::EvalClaim,
    Self::CheckClaim,
    Self::CheckEnvClaim,
    Self::RevealClaim,
    Self::ContainsClaim,
    Self::CatalogClaim,
    Self::BindingClaim,
    Self::RoleTable,
    Self::LiteralClass,
    Self::CompileClaim,
    Self::ElabClaim,
    Self::RoleTableV6,
    Self::DynamicLinkStatement,
    Self::EvalAssumption,
    Self::LinkedCircuitEntry,
    Self::CircuitMeta,
    Self::AccFfiClaim,
    Self::IxnsAuthClaim,
    Self::IxnsDelegationClaim,
    Self::IxnsRootClaim,
    Self::IxnsUpdateEnvelope,
    Self::IxnsRevealPredicateClaim,
    Self::FsBlob,
    Self::IxeEnv,
    Self::IxsSlab,
    Self::IxspSlabIndex,
    Self::GitPointer,
    Self::IxcCatalog,
    Self::IxesShard,
    Self::IxprofProfile,
    Self::ModelAdvice,
    Self::B2m16Outboard,
    Self::BinaryCert,
    Self::WorkspaceRevision,
    Self::EventsLog,
    Self::ProxyTranscript,
    Self::StoredPlan,
    Self::WorkerFrame,
    Self::ToolReport,
    Self::BenchReport,
    Self::MigrationManifest,
    Self::ArtifactPin,
    Self::CompileEquations,
    Self::TensorBlob,
    Self::IxhBinderHints,
    Self::IxsplitPlan,
    Self::AccFfiArtifact,
    Self::WikiPageOp,
    Self::IssueOp,
    Self::ReviewRecord,
    Self::ConvNode,
    Self::ImportEnvSnapshot,
    Self::PreIxon,
    Self::IxccIncEntry,
    Self::InfraFleetSpec,
    Self::InfraStorageSpec,
    Self::InfraCostPolicy,
    Self::InfraReceipt,
    Self::InfraWalEntry,
    Self::IxCertWhirAcc,
    Self::IxFfiWhirAcc,
    Self::DeviceCertV1,
    Self::DeviceRevocationList,
    Self::SwarmTicketV1,
    Self::NodeCapsV1,
    Self::JobDescriptorV1,
    Self::EndpointRecord,
    Self::SoftReceipt,
    Self::EpochBundle,
    Self::HsmRootDelegationCert,
    Self::SealedEnvelope,
    Self::TeeQuote,
    Self::RpcBlob,
    Self::RpcGitPack,
    Self::RpcCluster,
    Self::RpcSwarm,
    Self::RpcIxnsResolve,
    Self::EvalProof,
    Self::CheckProof,
    Self::CheckEnvProof,
    Self::RevealProof,
    Self::ContainsProof,
    Self::CatalogProof,
    Self::BindingProof,
    Self::CompileProof,
    Self::DynamicLinkProof,
    Self::ElabProof,
    Self::HostAdmissionReceipt,
    Self::IxnsAuthProof,
    Self::IxnsDelegationProof,
    Self::IxnsRootProof,
    Self::IxnsRevealPredicateProof,
    Self::HcbptInclusionProof,
    Self::HcbptNonInclusionProof,
    Self::HcbptPrefixListingProof,
    Self::CertiFriV7_128,
    Self::CertiFriV7_100,
    Self::CertiFriV7_128Zk,
    Self::CertiWhirV7_128,
    Self::CertiWhirV7_128Zk,
    Self::Hachiko256,
    Self::LegacyAkitaCat1,
    Self::SlhDsaBlake2b256s,
    Self::SlhDsaShake256s,
    Self::MlDsa87CoSig,
  ];

  /// Exact `TagN(4)` wire bytes (1 byte for Rung 1, 2 bytes for Bank 0..2).
  #[inline]
  pub const fn wire_bytes(self) -> &'static [u8] {
    match self {
      Self::Comm => &[0xE1],
      Self::AssumptionTree => &[0xE2],
      Self::EvalClaim => &[0xE3],
      Self::CheckClaim => &[0xE4],
      Self::CheckEnvClaim => &[0xE5],
      Self::RevealClaim => &[0xE6],
      Self::ContainsClaim => &[0xE7],
      Self::CatalogClaim => &[0xE8, 0x00],
      Self::BindingClaim => &[0xE8, 0x02],
      Self::RoleTable => &[0xE8, 0x03],
      Self::LiteralClass => &[0xE8, 0x04],
      Self::CompileClaim => &[0xE8, 0x05],
      Self::ElabClaim => &[0xE8, 0x0B],
      Self::RoleTableV6 => &[0xE8, 0x0C],
      Self::DynamicLinkStatement => &[0xE8, 0x0D],
      Self::EvalAssumption => &[0xE8, 0x0E],
      Self::LinkedCircuitEntry => &[0xE8, 0x0F],
      Self::CircuitMeta => &[0xE8, 0x10],
      Self::AccFfiClaim => &[0xE8, 0x11],
      Self::IxnsAuthClaim => &[0xE8, 0x20],
      Self::IxnsDelegationClaim => &[0xE8, 0x21],
      Self::IxnsRootClaim => &[0xE8, 0x22],
      Self::IxnsUpdateEnvelope => &[0xE8, 0x23],
      Self::IxnsRevealPredicateClaim => &[0xE8, 0x24],
      Self::FsBlob => &[0xE8, 0x25],
      Self::IxeEnv => &[0xE9, 0x00],
      Self::IxsSlab => &[0xE9, 0x01],
      Self::IxspSlabIndex => &[0xE9, 0x02],
      Self::GitPointer => &[0xE9, 0x03],
      Self::IxcCatalog => &[0xE9, 0x04],
      Self::IxesShard => &[0xE9, 0x05],
      Self::IxprofProfile => &[0xE9, 0x06],
      Self::ModelAdvice => &[0xE9, 0x07],
      Self::B2m16Outboard => &[0xE9, 0x08],
      Self::BinaryCert => &[0xE9, 0x09],
      Self::WorkspaceRevision => &[0xE9, 0x0A],
      Self::EventsLog => &[0xE9, 0x0B],
      Self::ProxyTranscript => &[0xE9, 0x0C],
      Self::StoredPlan => &[0xE9, 0x0D],
      Self::WorkerFrame => &[0xE9, 0x0E],
      Self::ToolReport => &[0xE9, 0x0F],
      Self::BenchReport => &[0xE9, 0x10],
      Self::MigrationManifest => &[0xE9, 0x11],
      Self::ArtifactPin => &[0xE9, 0x12],
      Self::CompileEquations => &[0xE9, 0x13],
      Self::TensorBlob => &[0xE9, 0x14],
      Self::IxhBinderHints => &[0xE9, 0x15],
      Self::IxsplitPlan => &[0xE9, 0x16],
      Self::AccFfiArtifact => &[0xE9, 0x17],
      Self::WikiPageOp => &[0xE9, 0x18],
      Self::IssueOp => &[0xE9, 0x19],
      Self::ReviewRecord => &[0xE9, 0x1A],
      Self::ConvNode => &[0xE9, 0x1B],
      Self::ImportEnvSnapshot => &[0xE9, 0x1C],
      Self::PreIxon => &[0xE9, 0x1D],
      Self::IxccIncEntry => &[0xE9, 0x1E],
      Self::InfraFleetSpec => &[0xE9, 0x1F],
      Self::InfraStorageSpec => &[0xE9, 0x20],
      Self::InfraCostPolicy => &[0xE9, 0x21],
      Self::InfraReceipt => &[0xE9, 0x22],
      Self::InfraWalEntry => &[0xE9, 0x23],
      Self::IxCertWhirAcc => &[0xE9, 0x24],
      Self::IxFfiWhirAcc => &[0xE9, 0x25],
      Self::DeviceCertV1 => &[0xEA, 0x00],
      Self::DeviceRevocationList => &[0xEA, 0x01],
      Self::SwarmTicketV1 => &[0xEA, 0x02],
      Self::NodeCapsV1 => &[0xEA, 0x03],
      Self::JobDescriptorV1 => &[0xEA, 0x04],
      Self::EndpointRecord => &[0xEA, 0x05],
      Self::SoftReceipt => &[0xEA, 0x06],
      Self::EpochBundle => &[0xEA, 0x07],
      Self::HsmRootDelegationCert => &[0xEA, 0x08],
      Self::SealedEnvelope => &[0xEA, 0x09],
      Self::TeeQuote => &[0xEA, 0x0A],
      Self::RpcBlob => &[0xEA, 0x10],
      Self::RpcGitPack => &[0xEA, 0x11],
      Self::RpcCluster => &[0xEA, 0x12],
      Self::RpcSwarm => &[0xEA, 0x13],
      Self::RpcIxnsResolve => &[0xEA, 0x14],
      Self::EvalProof => &[0xF0],
      Self::CheckProof => &[0xF1],
      Self::CheckEnvProof => &[0xF2],
      Self::RevealProof => &[0xF3],
      Self::ContainsProof => &[0xF4],
      Self::CatalogProof => &[0xF5],
      Self::BindingProof => &[0xF7],
      Self::CompileProof => &[0xF8, 0x00],
      Self::DynamicLinkProof => &[0xF8, 0x01],
      Self::ElabProof => &[0xF8, 0x02],
      Self::HostAdmissionReceipt => &[0xF8, 0x03],
      Self::IxnsAuthProof => &[0xF8, 0x20],
      Self::IxnsDelegationProof => &[0xF8, 0x21],
      Self::IxnsRootProof => &[0xF8, 0x22],
      Self::IxnsRevealPredicateProof => &[0xF8, 0x24],
      Self::HcbptInclusionProof => &[0xF8, 0x40],
      Self::HcbptNonInclusionProof => &[0xF8, 0x41],
      Self::HcbptPrefixListingProof => &[0xF8, 0x42],
      Self::CertiFriV7_128 => &[0xF9, 0x00],
      Self::CertiFriV7_100 => &[0xF9, 0x01],
      Self::CertiFriV7_128Zk => &[0xF9, 0x02],
      Self::CertiWhirV7_128 => &[0xF9, 0x04],
      Self::CertiWhirV7_128Zk => &[0xF9, 0x05],
      Self::Hachiko256 => &[0xF9, 0x10],
      Self::LegacyAkitaCat1 => &[0xF9, 0x11],
      Self::SlhDsaBlake2b256s => &[0xF9, 0x20],
      Self::SlhDsaShake256s => &[0xF9, 0x21],
      Self::MlDsa87CoSig => &[0xF9, 0x22],
    }
  }

  /// Bank classification matching `Ix.TagRegistry.ObjectTag.bank`.
  #[inline]
  pub const fn bank(self) -> TagBank {
    match self.wire_bytes()[0] {
      0xE8 => TagBank::E8,
      0xE9 => TagBank::E9,
      0xEA => TagBank::Ea,
      0xF8 => TagBank::F8,
      0xF9 => TagBank::F9,
      b if b >= 0xF0 => TagBank::FRung1,
      _ => TagBank::ERung1,
    }
  }

  /// True iff the header carries an outer 2-byte [`IxVersion`]
  /// (banks `E9`, `EA`, `F9`, plus versioned `E8 11` [`ObjectTag::AccFfiClaim`]).
  #[inline]
  pub const fn carries_ix_version(self) -> bool {
    matches!(self, Self::AccFfiClaim)
      || matches!(self.bank(), TagBank::E9 | TagBank::Ea | TagBank::F9)
  }

  /// True iff banned in production verification.
  #[inline]
  pub const fn is_test_only(self) -> bool {
    matches!(self, Self::LegacyAkitaCat1)
  }

  /// True iff deprecated and retained solely for `v0.5 -> v1.0` migration
  /// (currently legacy `E8 03` `RoleTable`, superseded by `E8 0C` `RoleTableV6`).
  #[inline]
  pub const fn is_deprecated_migration_only(self) -> bool {
    matches!(self, Self::RoleTable)
  }

  /// True iff allowed in fresh `Ix 1.0` production emission/acceptance
  /// (excludes test-only `F9 11` and deprecated migration-only `E8 03`).
  #[inline]
  pub const fn is_production_allowed(self) -> bool {
    !self.is_test_only() && !self.is_deprecated_migration_only()
  }

  /// Extract [`CryptoPayloadTag`] when in bank `0xF9`.
  #[inline]
  pub const fn to_crypto_payload_tag(self) -> Option<CryptoPayloadTag> {
    match self {
      Self::CertiFriV7_128 => Some(CryptoPayloadTag::CertiFriV7_128),
      Self::CertiFriV7_100 => Some(CryptoPayloadTag::CertiFriV7_100),
      Self::CertiFriV7_128Zk => Some(CryptoPayloadTag::CertiFriV7_128Zk),
      Self::CertiWhirV7_128 => Some(CryptoPayloadTag::CertiWhirV7_128),
      Self::CertiWhirV7_128Zk => Some(CryptoPayloadTag::CertiWhirV7_128Zk),
      Self::Hachiko256 => Some(CryptoPayloadTag::Hachiko256),
      Self::LegacyAkitaCat1 => Some(CryptoPayloadTag::LegacyAkitaCat1),
      Self::SlhDsaBlake2b256s => Some(CryptoPayloadTag::SlhDsaBlake2b256s),
      Self::SlhDsaShake256s => Some(CryptoPayloadTag::SlhDsaShake256s),
      Self::MlDsa87CoSig => Some(CryptoPayloadTag::MlDsa87CoSig),
      _ => None,
    }
  }

  /// Pure derived [`SecurityLevel`] if `self` is a `0xF9 xx` payload tag.
  #[inline]
  pub const fn security_level(self) -> Option<SecurityLevel> {
    match self.to_crypto_payload_tag() {
      Some(cp) => Some(security_level_of(cp)),
      None => None,
    }
  }
}

/// Structured fail-closed rejection reasons for [`peek_header`] and validators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderError {
  EmptyInput,
  Truncated { needed: usize, available: usize },
  NotTopLevelTag(u8),
  RetiredTag { b0: u8, b1: Option<u8> },
  LegacyContainerSlot(u8),
  TestOnlyTagRejected(ObjectTag),
  DeprecatedMigrationOnlyTag(ObjectTag),
  UnallocatedTag { b0: u8, b1: Option<u8> },
  Version(VersionError),
  InvalidValidator(u8),
}

impl fmt::Display for HeaderError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *self {
      Self::EmptyInput => f.write_str("TagRegistry: empty input"),
      Self::Truncated { needed, available } => {
        write!(f, "TagRegistry: truncated (need {needed}, got {available})")
      },
      Self::NotTopLevelTag(b0) => {
        write!(f, "TagRegistry: core Expr/Constant nibble {b0:#04x} rejected")
      },
      Self::RetiredTag { b0, b1 } => {
        write!(f, "TagRegistry: retired tag {b0:#04x} {b1:?}")
      },
      Self::LegacyContainerSlot(sub) => {
        write!(f, "TagRegistry: legacy 0.5 container slot E8 {sub:#04x}")
      },
      Self::TestOnlyTagRejected(t) => {
        write!(f, "TagRegistry: test-only tag {t:?} rejected in production")
      },
      Self::DeprecatedMigrationOnlyTag(t) => {
        write!(f, "TagRegistry: deprecated migration-only tag {t:?} rejected in production")
      },
      Self::UnallocatedTag { b0, b1 } => {
        write!(f, "TagRegistry: unallocated tag {b0:#04x} {b1:?}")
      },
      Self::Version(e) => write!(f, "TagRegistry: {e}"),
      Self::InvalidValidator(id) => {
        write!(f, "TagRegistry: invalid/retired validator id {id}")
      },
    }
  }
}

impl std::error::Error for HeaderError {}

/// Decoded top-level header returned by [`peek_header`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
  pub tag: ObjectTag,
  pub version: Option<IxVersion>,
  pub payload_offset: usize,
  pub security_level: Option<SecurityLevel>,
}

/// Encode a top-level header (`[0xE9|0xEA|0xF9, sub, major, minor]` or tag bytes).
pub fn encode_header(tag: ObjectTag, ver: IxVersion) -> Vec<u8> {
  let mut out = tag.wire_bytes().to_vec();
  if tag.carries_ix_version() {
    out.extend_from_slice(&ver.to_bytes());
  }
  out
}

const fn decode_e_rung1(b0: u8) -> Option<ObjectTag> {
  match b0 {
    0xE1 => Some(ObjectTag::Comm),
    0xE2 => Some(ObjectTag::AssumptionTree),
    0xE3 => Some(ObjectTag::EvalClaim),
    0xE4 => Some(ObjectTag::CheckClaim),
    0xE5 => Some(ObjectTag::CheckEnvClaim),
    0xE6 => Some(ObjectTag::RevealClaim),
    0xE7 => Some(ObjectTag::ContainsClaim),
    _ => None,
  }
}

const fn decode_f_rung1(b0: u8) -> Option<ObjectTag> {
  match b0 {
    0xF0 => Some(ObjectTag::EvalProof),
    0xF1 => Some(ObjectTag::CheckProof),
    0xF2 => Some(ObjectTag::CheckEnvProof),
    0xF3 => Some(ObjectTag::RevealProof),
    0xF4 => Some(ObjectTag::ContainsProof),
    0xF5 => Some(ObjectTag::CatalogProof),
    0xF7 => Some(ObjectTag::BindingProof),
    _ => None,
  }
}

const fn decode_e8(sub: u8) -> Result<ObjectTag, HeaderError> {
  match sub {
    0x00 => Ok(ObjectTag::CatalogClaim),
    0x01 => Err(HeaderError::RetiredTag { b0: 0xE8, b1: Some(0x01) }),
    0x02 => Ok(ObjectTag::BindingClaim),
    0x03 => Ok(ObjectTag::RoleTable),
    0x04 => Ok(ObjectTag::LiteralClass),
    0x05 => Ok(ObjectTag::CompileClaim),
    0x06..=0x0A => Err(HeaderError::LegacyContainerSlot(sub)),
    0x0B => Ok(ObjectTag::ElabClaim),
    0x0C => Ok(ObjectTag::RoleTableV6),
    0x0D => Ok(ObjectTag::DynamicLinkStatement),
    0x0E => Ok(ObjectTag::EvalAssumption),
    0x0F => Ok(ObjectTag::LinkedCircuitEntry),
    0x10 => Ok(ObjectTag::CircuitMeta),
    0x11 => Ok(ObjectTag::AccFfiClaim),
    0x20 => Ok(ObjectTag::IxnsAuthClaim),
    0x21 => Ok(ObjectTag::IxnsDelegationClaim),
    0x22 => Ok(ObjectTag::IxnsRootClaim),
    0x23 => Ok(ObjectTag::IxnsUpdateEnvelope),
    0x24 => Ok(ObjectTag::IxnsRevealPredicateClaim),
    0x25 => Ok(ObjectTag::FsBlob),
    _ => Err(HeaderError::UnallocatedTag { b0: 0xE8, b1: Some(sub) }),
  }
}

const fn decode_e9(sub: u8) -> Result<ObjectTag, HeaderError> {
  match sub {
    0x00 => Ok(ObjectTag::IxeEnv),
    0x01 => Ok(ObjectTag::IxsSlab),
    0x02 => Ok(ObjectTag::IxspSlabIndex),
    0x03 => Ok(ObjectTag::GitPointer),
    0x04 => Ok(ObjectTag::IxcCatalog),
    0x05 => Ok(ObjectTag::IxesShard),
    0x06 => Ok(ObjectTag::IxprofProfile),
    0x07 => Ok(ObjectTag::ModelAdvice),
    0x08 => Ok(ObjectTag::B2m16Outboard),
    0x09 => Ok(ObjectTag::BinaryCert),
    0x0A => Ok(ObjectTag::WorkspaceRevision),
    0x0B => Ok(ObjectTag::EventsLog),
    0x0C => Ok(ObjectTag::ProxyTranscript),
    0x0D => Ok(ObjectTag::StoredPlan),
    0x0E => Ok(ObjectTag::WorkerFrame),
    0x0F => Ok(ObjectTag::ToolReport),
    0x10 => Ok(ObjectTag::BenchReport),
    0x11 => Ok(ObjectTag::MigrationManifest),
    0x12 => Ok(ObjectTag::ArtifactPin),
    0x13 => Ok(ObjectTag::CompileEquations),
    0x14 => Ok(ObjectTag::TensorBlob),
    0x15 => Ok(ObjectTag::IxhBinderHints),
    0x16 => Ok(ObjectTag::IxsplitPlan),
    0x17 => Ok(ObjectTag::AccFfiArtifact),
    0x18 => Ok(ObjectTag::WikiPageOp),
    0x19 => Ok(ObjectTag::IssueOp),
    0x1A => Ok(ObjectTag::ReviewRecord),
    0x1B => Ok(ObjectTag::ConvNode),
    0x1C => Ok(ObjectTag::ImportEnvSnapshot),
    0x1D => Ok(ObjectTag::PreIxon),
    0x1E => Ok(ObjectTag::IxccIncEntry),
    0x1F => Ok(ObjectTag::InfraFleetSpec),
    0x20 => Ok(ObjectTag::InfraStorageSpec),
    0x21 => Ok(ObjectTag::InfraCostPolicy),
    0x22 => Ok(ObjectTag::InfraReceipt),
    0x23 => Ok(ObjectTag::InfraWalEntry),
    0x24 => Ok(ObjectTag::IxCertWhirAcc),
    0x25 => Ok(ObjectTag::IxFfiWhirAcc),
    _ => Err(HeaderError::UnallocatedTag { b0: 0xE9, b1: Some(sub) }),
  }
}

const fn decode_ea(sub: u8) -> Result<ObjectTag, HeaderError> {
  match sub {
    0x00 => Ok(ObjectTag::DeviceCertV1),
    0x01 => Ok(ObjectTag::DeviceRevocationList),
    0x02 => Ok(ObjectTag::SwarmTicketV1),
    0x03 => Ok(ObjectTag::NodeCapsV1),
    0x04 => Ok(ObjectTag::JobDescriptorV1),
    0x05 => Ok(ObjectTag::EndpointRecord),
    0x06 => Ok(ObjectTag::SoftReceipt),
    0x07 => Ok(ObjectTag::EpochBundle),
    0x08 => Ok(ObjectTag::HsmRootDelegationCert),
    0x09 => Ok(ObjectTag::SealedEnvelope),
    0x0A => Ok(ObjectTag::TeeQuote),
    0x10 => Ok(ObjectTag::RpcBlob),
    0x11 => Ok(ObjectTag::RpcGitPack),
    0x12 => Ok(ObjectTag::RpcCluster),
    0x13 => Ok(ObjectTag::RpcSwarm),
    0x14 => Ok(ObjectTag::RpcIxnsResolve),
    _ => Err(HeaderError::UnallocatedTag { b0: 0xEA, b1: Some(sub) }),
  }
}

const fn decode_f8(sub: u8) -> Result<ObjectTag, HeaderError> {
  match sub {
    0x00 => Ok(ObjectTag::CompileProof),
    0x01 => Ok(ObjectTag::DynamicLinkProof),
    0x02 => Ok(ObjectTag::ElabProof),
    0x03 => Ok(ObjectTag::HostAdmissionReceipt),
    0x20 => Ok(ObjectTag::IxnsAuthProof),
    0x21 => Ok(ObjectTag::IxnsDelegationProof),
    0x22 => Ok(ObjectTag::IxnsRootProof),
    0x24 => Ok(ObjectTag::IxnsRevealPredicateProof),
    0x40 => Ok(ObjectTag::HcbptInclusionProof),
    0x41 => Ok(ObjectTag::HcbptNonInclusionProof),
    0x42 => Ok(ObjectTag::HcbptPrefixListingProof),
    _ => Err(HeaderError::UnallocatedTag { b0: 0xF8, b1: Some(sub) }),
  }
}

const fn decode_f9(sub: u8) -> Result<ObjectTag, HeaderError> {
  match sub {
    0x00 => Ok(ObjectTag::CertiFriV7_128),
    0x01 => Ok(ObjectTag::CertiFriV7_100),
    0x02 => Ok(ObjectTag::CertiFriV7_128Zk),
    0x04 => Ok(ObjectTag::CertiWhirV7_128),
    0x05 => Ok(ObjectTag::CertiWhirV7_128Zk),
    0x10 => Ok(ObjectTag::Hachiko256),
    0x11 => Ok(ObjectTag::LegacyAkitaCat1),
    0x20 => Ok(ObjectTag::SlhDsaBlake2b256s),
    0x21 => Ok(ObjectTag::SlhDsaShake256s),
    0x22 => Ok(ObjectTag::MlDsa87CoSig),
    _ => Err(HeaderError::UnallocatedTag { b0: 0xF9, b1: Some(sub) }),
  }
}

/// Decode and validate a top-level `Ix 0.6.0` `TagN(4)` header fail-closed.
pub fn peek_header(
  bytes: &[u8],
  allow_test_only: bool,
  max_minor: Option<u8>,
) -> Result<Header, HeaderError> {
  let Some(&b0) = bytes.first() else {
    return Err(HeaderError::EmptyInput);
  };
  if (b0 >> 4) <= 0x0D {
    return Err(HeaderError::NotTopLevelTag(b0));
  }
  if (0xE0..=0xE7).contains(&b0) {
    let tag = decode_e_rung1(b0)
      .ok_or(HeaderError::UnallocatedTag { b0, b1: None })?;
    return Ok(Header {
      tag,
      version: None,
      payload_offset: 1,
      security_level: None,
    });
  }
  if (0xF0..=0xF7).contains(&b0) {
    if b0 == 0xF6 {
      return Err(HeaderError::RetiredTag { b0: 0xF6, b1: None });
    }
    let tag = decode_f_rung1(b0)
      .ok_or(HeaderError::UnallocatedTag { b0, b1: None })?;
    return Ok(Header {
      tag,
      version: None,
      payload_offset: 1,
      security_level: None,
    });
  }
  if matches!(b0, 0xE8..=0xEB | 0xF8..=0xFB) {
    if bytes.len() < 2 {
      return Err(HeaderError::Truncated { needed: 2, available: bytes.len() });
    }
    let b1 = bytes[1];
    let tag = match b0 {
      0xE8 => decode_e8(b1)?,
      0xE9 => decode_e9(b1)?,
      0xEA => decode_ea(b1)?,
      0xF8 => {
        if b1 == 0x00 && bytes.len() >= 4 && bytes[2] == 0x00 && bytes[3] == 0x06 {
          return Err(HeaderError::RetiredTag { b0: 0xF8, b1: Some(0x00) });
        }
        decode_f8(b1)?
      },
      0xF9 => decode_f9(b1)?,
      _ => return Err(HeaderError::UnallocatedTag { b0, b1: Some(b1) }),
    };
    if tag.is_test_only() && !allow_test_only {
      return Err(HeaderError::TestOnlyTagRejected(tag));
    }
    if tag.carries_ix_version() {
      let ver = IxVersion::read_at(bytes, 2).map_err(HeaderError::Version)?;
      let ver = match max_minor {
        Some(m) => ver.validate_supported(m),
        None => ver.validate_production(),
      }
      .map_err(HeaderError::Version)?;
      return Ok(Header {
        tag,
        version: Some(ver),
        payload_offset: 4,
        security_level: tag.security_level(),
      });
    }
    return Ok(Header {
      tag,
      version: None,
      payload_offset: 2,
      security_level: tag.security_level(),
    });
  }
  Err(HeaderError::UnallocatedTag { b0, b1: None })
}

/// Strict fresh-`Ix 0.6.0` production header decoder: rejects both test-only
/// tags (`F9 11`) and deprecated `v0.5` migration-only tags (`E8 03`).
/// Use [`peek_header`] when reading legacy `v0.5` migration inputs.
pub fn peek_header_production(
  bytes: &[u8],
  max_minor: Option<u8>,
) -> Result<Header, HeaderError> {
  let hdr = peek_header(bytes, false, max_minor)?;
  if hdr.tag.is_deprecated_migration_only() {
    return Err(HeaderError::DeprecatedMigrationOnlyTag(hdr.tag));
  }
  Ok(hdr)
}

/// Validate a claim scope validator byte (`0..=17`).
///
/// Retired/reserved IDs (`1, 2, 6, 7, 8, 9`) and `>= 18` fail closed here.
/// Note: `7` (`VALIDATOR_COMPILE_V2`) is admitted solely on
/// `VARIANT_COMPILE_CLAIM` (`E8 05`) by `claim_v1::get_scope_v1`.
#[inline]
pub const fn validate_validator_id(id: u8) -> Result<u8, HeaderError> {
  match id {
    0 | 3..=5 | 10..=17 => Ok(id),
    _ => Err(HeaderError::InvalidValidator(id)),
  }
}

const fn all_wire_bytes_disjoint() -> bool {
  let mut i = 0;
  while i < ObjectTag::ALL.len() {
    let a = ObjectTag::ALL[i].wire_bytes();
    let mut j = i + 1;
    while j < ObjectTag::ALL.len() {
      let b = ObjectTag::ALL[j].wire_bytes();
      let same = if a.len() == b.len() {
        let mut k = 0;
        let mut eq = true;
        while k < a.len() {
          if a[k] != b[k] {
            eq = false;
            break;
          }
          k += 1;
        }
        eq
      } else {
        false
      };
      if same {
        return false;
      }
      j += 1;
    }
    i += 1;
  }
  true
}

// Compile-time check: all 107 allocated tags have distinct wire bytes.
const _: () = assert!(all_wire_bytes_disjoint());
