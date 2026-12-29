//! Hybrid Class-Based 3B Git bridge (`refs/ix/*`) for **`IxDE 0.7` ("Gauss")**.
//!
//! - Universal **`64 B` `B2M16`** (`BLAKE2b-512` `16 KiB` streaming Merkle +
//!   `E9 08` outboard verification) and **`152 B` `E9 03` `IXPT v1.0`** pointers
//!   to `IxStore v10` (`DualStore`).
//! - **Class-Based 3B Git-Diet (`--inline-proofs=anchored|all|none`, default `anchored`)**:
//!   inlines metadata/op-logs/`PreIxon` decls/small receipts `<= 64 KiB` (incl. `513 B`
//!   `Ix.Margin`) + durable milestone `CertiWHIR` proofs (`F9 04`/`F9 05`, `<= 600 KiB`)
//!   on PR reviews, proof-gated issue `Close`, and `refs/ix/ns/epochs`; stores ephemeral
//!   agent-turn proofs, heavy blobs `> 600 KiB`, and all build/elab caches strictly as
//!   `152 B` `E9 03` `IXPT v1.0` pointers to `IxStore v10`.
//! - **`init_repo`** defaults new repositories to **SHA-256 + `reftable`**, while
//!   `IxGitRepo::open` stays format-agnostic across both SHA-256 and existing SHA-1 repos.
//! - **ZERO JSON (`serde_json`)**: all `refs/ix/*` records use canonical binary `IxON v6` /
//!   `Ix.TagRegistry` wire bytes (`E9 03`, `E9 08`, `E9 0A`, `E9 0B`, `E9 18..1B`, `EA 07`).

pub mod agents;
pub mod b2m16_stream;
pub mod error;
pub mod issues;
pub mod ns;
pub mod object_store;
pub mod oid;
pub mod refs;
pub mod repo;
pub mod reviews;
pub mod revs;
pub mod wiki;
pub mod wire;

pub use agents::{
  AGENTS_CERTS_SUFFIX, AGENTS_PRIVATE_SUFFIX, AGENTS_REF_PREFIX,
  AGENTS_STATE_SUFFIX, AgentSessionState, HumanReviewDecision, MeterSnapshot,
  SessionManifest, TurnRecord, agent_certs_ref, agent_private_ref,
  agent_session_ref, default_push_refspecs, is_private_agent_ref,
  validate_session_id,
};
pub use b2m16_stream::{
  B2M16_CHUNK_SIZE, B2M16_CHUNK_SIZE_U32, B2m16StreamVerifier,
  GeneratedOutboard, VerifiedB2m16Outboard, generate_outboard, slice_chunk,
  verify_whole,
};
pub use error::{IxGitError, Result};
pub use issues::{
  AcceptanceSpec, FoldedIssue, ISSUES_OPS_SUFFIX, ISSUES_REF_PREFIX,
  IssueComment, IssueOp, IssueOpKind, IssueStatus, IssueWitnessVerifier,
  StoreWitnessVerifier, WitnessAttachment, WitnessKind, fold_issue_ops,
  issue_ops_ref,
};
pub use ns::{
  EpochCheckpoint, MARGIN_MAX_DEPTH, MARGIN_MAX_EMBEDDED_DEPTH,
  MARGIN_MAX_WIRE_BYTES, NS_EPOCHS_REF, build_margin_proof, merkle_leaf_hash,
  merkle_node_hash, merkle_root_canonical, verify_margin_proof,
};
pub use object_store::{
  ClosureStore, DualStoreHydrator, INLINE_METADATA_MAX_BYTES,
  INLINE_MILESTONE_PROOF_MAX_BYTES, IXPT_V10_BASE_LEN, InlineProofsPolicy,
  IxPtrV10, MAX_OBJECT_PUT_ATTEMPTS, OBJECTS_REF, ObjectClass, ObjectHydrator,
  ObjectKind, ObjectPutItem, PutObjectOutcome, StoredObject,
  hydrate_pointer_verified, should_inline_object,
};
pub use oid::{GitObjectFormat, GitOid};
pub use refs::{
  FilesRefStore, RefFormat, RefStore, RefUpdate, ReftableRefStore,
  validate_ref_name,
};
pub use repo::{
  CommitInfo, IXDE_GITATTRIBUTES_LINES, IxGitRepo, RepositoryMaintenanceGuard,
  TreeMap, ensure_gitattributes, init_repo,
};
pub use reviews::{
  FoldedReview, REVIEWS_OPS_SUFFIX, REVIEWS_REF_PREFIX, ReviewRecord,
  ReviewVerdict, fold_review_records, review_ops_ref,
};
pub use revs::{
  EVIDENCE_IXON_FILE, REVISION_IXON_FILE, REVS_REF_PREFIX, RevisionTreePayload,
  SOURCE_SUBTREE_DIR, StoredRevisionCommit, lane_ref_name, validate_lane_name,
};
pub use wiki::{
  MaterializedWikiPage, WIKI_HEAD_REF, WIKI_INDEX_FILE, WIKI_OPS_SUFFIX,
  WIKI_REF_PREFIX, WikiHeadSnapshot, WikiIndexEntry, WikiOpAction, WikiPageOp,
  decode_wiki_index, encode_wiki_index, fold_wiki_ops, validate_page_id,
  validate_wiki_slug, wiki_page_ops_ref,
};
pub use wire::{
  TAG_B2M16_OUTBOARD, TAG_CERTIFRI_128, TAG_CERTIFRI_128_ZK, TAG_CERTIWHIR_128,
  TAG_CERTIWHIR_128_ZK, TAG_CONV_NODE, TAG_EPOCH_BUNDLE, TAG_EVENTS_LOG,
  TAG_GIT_POINTER, TAG_HOST_ADMISSION_RECEIPT, TAG_ISSUE_OP, TAG_ML_DSA_87,
  TAG_PRE_IXON, TAG_REVIEW_RECORD, TAG_SLH_DSA_BLAKE2B, TAG_SLH_DSA_SHAKE,
  TAG_WIKI_PAGE_OP, TAG_WORKSPACE_REVISION, WireReader, WireWriter,
  is_certiwhir_proof, is_pq_signature_tag,
};
