//! Comprehensive Gate G1 integration tests for `crates/ixde-git` (`Ix 0.7`):
//! - `ixde_git::init_repo` defaults to SHA-256 + `reftable` + `git fsck --full --strict`
//! - Format-agnostic support on existing SHA-1 repos + `git fsck --full --strict`
//! - Atomic multi-ref CAS updates, rollback, and 8-thread stress on both `Files` & `Reftable`
//! - Class-Based 3B Git-Diet (`anchored` | `all` | `none`) inline vs. `152 B` `E9 03` `IXPT v1.0`
//! - 1-bit tamper rejection across `IXPT v1.0` pointers, `E9 08` `B2M16` outboards, and chunks
//! - End-to-end `DualStoreHydrator` (`IxStore v10`) hydration
//! - All 7 `refs/ix/*` namespaces (`revs`, `wiki`, `issues`, `reviews`, `agents`, `ns/epochs`,
//!   `store/v1.0/objects`) in canonical binary wire bytes (ZERO JSON!) + `513 B` `Ix.Margin`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::thread;

use ix_common::address::Address;
use ix_common::store::DualStore;
use ix_common::version::IxVersion;
use ixde_git::{
  AcceptanceSpec, B2M16_CHUNK_SIZE, DualStoreHydrator, EpochCheckpoint,
  GitObjectFormat, GitOid, HumanReviewDecision, INLINE_METADATA_MAX_BYTES,
  INLINE_MILESTONE_PROOF_MAX_BYTES, IXDE_GITATTRIBUTES_LINES,
  IXPT_V10_BASE_LEN, InlineProofsPolicy, IssueOp, IssueOpKind, IssueStatus,
  IxGitError, IxGitRepo, IxPtrV10, MeterSnapshot, OBJECTS_REF, ObjectClass,
  ObjectHydrator, ObjectKind, ObjectPutItem, PutObjectOutcome, RefFormat,
  RefUpdate, ReviewRecord, ReviewVerdict, RevisionTreePayload, SessionManifest,
  StoreWitnessVerifier, StoredObject, TAG_CERTIWHIR_128, TAG_CERTIWHIR_128_ZK,
  TAG_GIT_POINTER, TAG_HOST_ADMISSION_RECEIPT, TAG_SLH_DSA_BLAKE2B, TreeMap,
  TurnRecord, WIKI_INDEX_FILE, WikiOpAction, WikiPageOp, WitnessAttachment,
  WitnessKind, build_margin_proof, default_push_refspecs, generate_outboard,
  init_repo, is_private_agent_ref, slice_chunk, validate_lane_name,
  verify_margin_proof,
};
use tempfile::TempDir;

fn run_git_fsck_strict(repo_path: &Path) {
  let out = Command::new("git")
    .arg("-C")
    .arg(repo_path)
    .arg("fsck")
    .arg("--full")
    .arg("--strict")
    .output()
    .expect("spawn git fsck");
  assert!(
    out.status.success(),
    "git fsck --full --strict failed at {}:\nstdout: {}\nstderr: {}",
    repo_path.display(),
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

fn deterministic_payload(len: usize, seed: u8) -> Vec<u8> {
  let mut out = Vec::with_capacity(len);
  let mut state: u64 = 0x9e37_79b9_7f4a_7c15 ^ u64::from(seed);
  for _ in 0..len {
    state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    out.push((state >> 56) as u8);
  }
  out
}

fn make_certiwhir_proof(total_len: usize, zk: bool, seed: u8) -> Vec<u8> {
  assert!(total_len >= 4);
  let mut buf = deterministic_payload(total_len, seed);
  let tag = if zk { TAG_CERTIWHIR_128_ZK } else { TAG_CERTIWHIR_128 };
  buf[0..2].copy_from_slice(&tag);
  buf[2..4].copy_from_slice(&IxVersion::CURRENT.to_bytes());
  buf
}

// ============================================================================
// 1. Default `init_repo` (SHA-256 + reftable) & Format-Agnostic SHA-1 Repos
// ============================================================================

#[test]
fn init_repo_defaults_to_sha256_reftable_and_fsck_clean() {
  let dir = TempDir::new().expect("tempdir");
  let repo = init_repo(dir.path()).expect("init_repo");
  assert_eq!(repo.object_format(), GitObjectFormat::Sha256);
  assert_eq!(repo.ref_format(), RefFormat::Reftable);
  assert_eq!(repo.inline_proofs_policy(), InlineProofsPolicy::Anchored);

  let attrs = std::fs::read_to_string(dir.path().join(".gitattributes"))
    .expect("read .gitattributes");
  for rule in IXDE_GITATTRIBUTES_LINES {
    assert!(attrs.lines().any(|l| l.trim() == *rule));
  }

  let out = repo
    .object_put(
      b"hello-b2m16-reftable",
      ObjectKind::PreIxon,
      ObjectClass::Metadata,
      Vec::new(),
    )
    .expect("put metadata");
  assert!(!out.is_pointer());
  assert_eq!(
    repo.object_get_inline(&out.address()).expect("get inline"),
    b"hello-b2m16-reftable"
  );
  run_git_fsck_strict(dir.path());
}

#[test]
fn existing_sha1_repo_opens_format_agnostically_and_fsck_clean() {
  let dir = TempDir::new().expect("tempdir");
  let st = Command::new("git")
    .arg("init")
    .arg("--quiet")
    .arg("--object-format=sha1")
    .arg("--ref-format=files")
    .arg(dir.path())
    .status()
    .expect("git init sha1");
  assert!(st.success());

  let repo = IxGitRepo::open(dir.path()).expect("open existing sha1 repo");
  assert_eq!(repo.object_format(), GitObjectFormat::Sha1);
  assert_eq!(repo.ref_format(), RefFormat::Files);

  // Exercise atomic CAS, refs/ix/store/v1.0/objects, and refs/ix/revs on SHA-1 repo!
  let rev0 = repo
    .cas_lane_revision(
      "work",
      None,
      &[],
      &RevisionTreePayload {
        revision_ixon: vec![0xE9, 0x0A, 0x00, 0x06, 0x00],
        evidence_ixon: None,
        source_projection: BTreeMap::new(),
      },
      "sha1 genesis rev",
    )
    .expect("cas_lane_revision on sha1");
  assert_eq!(rev0.format(), GitObjectFormat::Sha1);
  assert_eq!(repo.read_lane_tip("work").expect("tip"), Some(rev0));

  let payload = b"sha1-hosted-b2m16-object";
  let put = repo
    .object_put(payload, ObjectKind::PreIxon, ObjectClass::Metadata, Vec::new())
    .expect("put on sha1");
  assert_eq!(repo.object_get_inline(&put.address()).expect("get"), payload);
  run_git_fsck_strict(dir.path());
}

// ============================================================================
// 2. Atomic Multi-Ref CAS & 8-Thread Contention Stress (Files + Reftable, SHA-256 + SHA-1)
// ============================================================================

fn run_basic_cas_and_atomic_batch(
  obj_fmt: GitObjectFormat,
  ref_fmt: RefFormat,
) {
  let dir = TempDir::new().expect("tempdir");
  let repo = IxGitRepo::init_with_format(dir.path(), obj_fmt, ref_fmt)
    .expect("init repo");
  assert_eq!(repo.object_format(), obj_fmt);
  assert_eq!(repo.ref_format(), ref_fmt);

  let b1 = repo.write_blob(b"one").expect("blob 1");
  let b2 = repo.write_blob(b"two").expect("blob 2");
  let b3 = repo.write_blob(b"three").expect("blob 3");

  let ref_a = "refs/ix/test/a";
  let ref_b = "refs/ix/test/b";
  assert_eq!(repo.read_ref(ref_a).expect("read absent"), None);

  repo.cas_ref(ref_a, None, b1).expect("create ref_a");
  assert_eq!(repo.read_ref(ref_a).expect("read ref_a"), Some(b1));

  // Duplicate create must fail closed with RefConflict
  let conflict = repo.cas_ref(ref_a, None, b2).expect_err("must conflict");
  assert!(matches!(
    conflict,
    IxGitError::RefConflict { expected: None, actual: Some(a), .. } if a == b1
  ));

  // Atomic multi-ref batch rolls back ALL updates if any single expectation fails
  let batch_err = repo
    .cas_batch(&[
      RefUpdate::update(ref_a, Some(b1), b2),
      RefUpdate::update(ref_b, Some(b3), b2),
    ])
    .expect_err("partial batch must fail atomically");
  assert!(matches!(batch_err, IxGitError::RefConflict { .. }));
  assert_eq!(repo.read_ref(ref_a).expect("a unchanged"), Some(b1));
  assert_eq!(repo.read_ref(ref_b).expect("b unchanged"), None);

  // Valid multi-ref atomic batch commits both
  repo
    .cas_batch(&[
      RefUpdate::update(ref_a, Some(b1), b2),
      RefUpdate::create(ref_b, b3),
    ])
    .expect("atomic batch commit");
  assert_eq!(repo.read_ref(ref_a).expect("a"), Some(b2));
  assert_eq!(repo.read_ref(ref_b).expect("b"), Some(b3));

  let listed = repo.list_refs("refs/ix/test/").expect("list");
  assert_eq!(listed, vec![(ref_a.to_owned(), b2), (ref_b.to_owned(), b3)]);

  repo.cas_batch(&[RefUpdate::delete(ref_b, b3)]).expect("delete b");
  assert_eq!(repo.read_ref(ref_b).expect("b deleted"), None);
  run_git_fsck_strict(dir.path());
}

#[test]
fn atomic_cas_sha256_reftable() {
  run_basic_cas_and_atomic_batch(GitObjectFormat::Sha256, RefFormat::Reftable);
}

#[test]
fn atomic_cas_sha256_files() {
  run_basic_cas_and_atomic_batch(GitObjectFormat::Sha256, RefFormat::Files);
}

#[test]
fn atomic_cas_sha1_files() {
  run_basic_cas_and_atomic_batch(GitObjectFormat::Sha1, RefFormat::Files);
}

#[test]
fn atomic_cas_sha1_reftable() {
  run_basic_cas_and_atomic_batch(GitObjectFormat::Sha1, RefFormat::Reftable);
}

#[test]
fn concurrent_8_thread_cas_stress_sha256_reftable() {
  let dir = TempDir::new().expect("tempdir");
  let _init = init_repo(dir.path()).expect("init_repo");

  const THREADS: usize = 8;
  const UPDATES_PER_THREAD: usize = 10;
  let shared_ref = "refs/ix/stress/shared";
  let repo_path = dir.path().to_path_buf();
  let barrier = Arc::new(Barrier::new(THREADS));
  let total_commits = Arc::new(AtomicUsize::new(0));

  let mut handles = Vec::with_capacity(THREADS);
  for tid in 0..THREADS {
    let path = repo_path.clone();
    let barrier = Arc::clone(&barrier);
    let total_commits = Arc::clone(&total_commits);
    handles.push(thread::spawn(move || {
      let repo = IxGitRepo::open(&path).expect("open worker");
      barrier.wait();
      for step in 0..UPDATES_PER_THREAD {
        let blob = repo
          .write_blob(format!("t{tid}-s{step}").as_bytes())
          .expect("blob");
        let mut tree = TreeMap::new();
        tree.insert(
          b"entry".to_vec(),
          (gix::objs::tree::EntryKind::Blob.into(), blob),
        );
        let tree_oid = repo.write_tree(&tree).expect("tree");

        let mut ok = false;
        for _ in 0..512 {
          let tip = repo.read_ref(shared_ref).expect("tip");
          let parents: Vec<GitOid> = tip.into_iter().collect();
          let next = repo
            .write_commit(tree_oid, &parents, &format!("t{tid}-s{step}"))
            .expect("commit");
          match repo.cas_ref(shared_ref, tip, next) {
            Ok(()) => {
              total_commits.fetch_add(1, Ordering::SeqCst);
              ok = true;
              break;
            },
            Err(IxGitError::RefConflict { .. }) => thread::yield_now(),
            Err(e) => panic!("unexpected CAS error: {e:?}"),
          }
        }
        assert!(ok, "exhausted CAS retries");
      }
    }));
  }
  for h in handles {
    h.join().expect("join");
  }
  assert_eq!(
    total_commits.load(Ordering::SeqCst),
    THREADS * UPDATES_PER_THREAD
  );
  let repo = IxGitRepo::open(dir.path()).expect("reopen");
  let mut cur = repo.read_ref(shared_ref).expect("final tip");
  let mut len = 0usize;
  while let Some(oid) = cur {
    let info = repo.read_commit(oid).expect("read");
    len += 1;
    cur = info.parents.first().copied();
  }
  assert_eq!(len, THREADS * UPDATES_PER_THREAD, "0 lost updates");
  run_git_fsck_strict(dir.path());
}

// ============================================================================
// 3. Class-Based 3B Git-Diet (`anchored` | `all` | `none`) & Exact `152 B` `IXPT v1.0`
// ============================================================================

#[test]
fn class_based_3b_git_diet_policies_and_exact_152b_ixpt_v10() {
  let meta_64k = deterministic_payload(INLINE_METADATA_MAX_BYTES, 0x11);
  let meta_64k_plus_1 =
    deterministic_payload(INLINE_METADATA_MAX_BYTES + 1, 0x12);
  let margin_513 = deterministic_payload(513, 0x13);
  let milestone_whir_500k = make_certiwhir_proof(500 * 1024, false, 0x21);
  let milestone_whir_zk_600k =
    make_certiwhir_proof(INLINE_MILESTONE_PROOF_MAX_BYTES, true, 0x22);
  let milestone_whir_600k_plus_1 =
    make_certiwhir_proof(INLINE_MILESTONE_PROOF_MAX_BYTES + 1, false, 0x23);
  let ephemeral_whir_300k = make_certiwhir_proof(300 * 1024, true, 0x31);
  let cache_4k = deterministic_payload(4096, 0x41);
  let heavy_700k = deterministic_payload(700 * 1024, 0x51);

  // --- Policy: Anchored (DEFAULT) ---
  {
    let dir = TempDir::new().expect("tempdir");
    let store_dir = TempDir::new().expect("store_dir");
    let hydrator = DualStoreHydrator::new(DualStore::new(store_dir.path()));
    let repo = init_repo(dir.path()).expect("init_repo");
    assert_eq!(repo.inline_proofs_policy(), InlineProofsPolicy::Anchored);

    // 1. Metadata <= 64 KiB & 513 B margin receipt -> INLINE
    assert!(!repo
      .object_put_with_store(
        &meta_64k,
        ObjectKind::PreIxon,
        ObjectClass::Metadata,
        Vec::new(),
        &hydrator
      )
      .expect("meta 64k")
      .is_pointer());
    assert!(!repo
      .object_put_with_store(
        &margin_513,
        ObjectKind::Proof,
        ObjectClass::SmallReceipt,
        Vec::new(),
        &hydrator
      )
      .expect("margin 513")
      .is_pointer());

    // 2. Metadata 64 KiB + 1 -> EXACT 152 B E9 03 IXPT v1.0 pointer!
    let meta_ptr = repo
      .object_put_with_store(
        &meta_64k_plus_1,
        ObjectKind::PreIxon,
        ObjectClass::Metadata,
        Vec::new(),
        &hydrator,
      )
      .expect("meta 64k+1");
    let PutObjectOutcome::Pointer { pointer_blob_oid, address, .. } = meta_ptr
    else {
      panic!("meta > 64 KiB must emit 152 B IXPT v1.0 pointer");
    };
    assert_eq!(
      repo.blob_size(pointer_blob_oid).expect("size"),
      IXPT_V10_BASE_LEN as u64,
      "IXPT v1.0 without hints MUST be exact 152 B"
    );
    assert_eq!(
      repo.object_get_verified(&address, Some(&hydrator)).expect("hydrate"),
      meta_64k_plus_1
    );

    // 3. Durable milestone CertiWHIR F9 04 (500 KiB) & F9 05 (600 KiB) -> INLINE!
    assert!(!repo
      .object_put_with_store(
        &milestone_whir_500k,
        ObjectKind::Proof,
        ObjectClass::AnchoredMilestoneProof,
        Vec::new(),
        &hydrator
      )
      .expect("whir 500k")
      .is_pointer());
    assert!(!repo
      .object_put_with_store(
        &milestone_whir_zk_600k,
        ObjectKind::Proof,
        ObjectClass::AnchoredMilestoneProof,
        Vec::new(),
        &hydrator
      )
      .expect("whir zk 600k")
      .is_pointer());

    // 4. Milestone CertiWHIR > 600 KiB -> 152 B IXPT v1.0 pointer!
    let big_whir = repo
      .object_put_with_store(
        &milestone_whir_600k_plus_1,
        ObjectKind::Proof,
        ObjectClass::AnchoredMilestoneProof,
        Vec::new(),
        &hydrator,
      )
      .expect("whir 600k+1");
    assert!(big_whir.is_pointer());

    // 5. Ephemeral agent-turn proof (300 KiB) -> 152 B IXPT v1.0 pointer under Anchored!
    let eph = repo
      .object_put_with_store(
        &ephemeral_whir_300k,
        ObjectKind::Proof,
        ObjectClass::EphemeralProof,
        Vec::new(),
        &hydrator,
      )
      .expect("ephemeral");
    let PutObjectOutcome::Pointer {
      pointer_blob_oid: eph_oid,
      address: eph_addr,
      ..
    } = eph
    else {
      panic!("ephemeral proof must be 152 B pointer under Anchored");
    };
    assert_eq!(repo.blob_size(eph_oid).expect("sz"), 152);
    assert_eq!(
      repo.object_get_verified(&eph_addr, Some(&hydrator)).expect("hydrate eph"),
      ephemeral_whir_300k
    );

    // 6. Build/elab cache (even 4 KiB!) & Heavy blob (700 KiB) -> 152 B IXPT v1.0 pointers!
    let cache_out = repo
      .object_put_with_store(
        &cache_4k,
        ObjectKind::Cache,
        ObjectClass::BuildCache,
        Vec::new(),
        &hydrator,
      )
      .expect("cache");
    assert!(cache_out.is_pointer());
    let heavy_out = repo
      .object_put_with_store(
        &heavy_700k,
        ObjectKind::Env,
        ObjectClass::HeavyBlob,
        Vec::new(),
        &hydrator,
      )
      .expect("heavy");
    assert!(heavy_out.is_pointer());
    assert_eq!(
      repo
        .object_get_verified(&heavy_out.address(), Some(&hydrator))
        .expect("hydrate heavy"),
      heavy_700k
    );

    run_git_fsck_strict(dir.path());
  }

  // --- Policy: All (--inline-proofs=all) ---
  {
    let dir = TempDir::new().expect("tempdir");
    let repo = init_repo(dir.path())
      .expect("init_repo")
      .with_inline_proofs_policy(InlineProofsPolicy::All);
    // Ephemeral proof <= 600 KiB now inlines under `All`
    assert!(!repo
      .object_put(
        &ephemeral_whir_300k,
        ObjectKind::Proof,
        ObjectClass::EphemeralProof,
        Vec::new()
      )
      .expect("ephemeral all")
      .is_pointer());
    // Build cache STILL emits 152 B pointer even under `All`!
    assert!(repo
      .object_put(
        &cache_4k,
        ObjectKind::Cache,
        ObjectClass::BuildCache,
        Vec::new()
      )
      .expect("cache all")
      .is_pointer());
  }

  // --- Policy: None (--inline-proofs=none) ---
  {
    let dir = TempDir::new().expect("tempdir");
    let repo = init_repo(dir.path())
      .expect("init_repo")
      .with_inline_proofs_policy(InlineProofsPolicy::None);
    // Even anchored milestone CertiWHIR emits 152 B pointer under `None`
    assert!(repo
      .object_put(
        &milestone_whir_500k,
        ObjectKind::Proof,
        ObjectClass::AnchoredMilestoneProof,
        Vec::new()
      )
      .expect("milestone none")
      .is_pointer());
    // Small metadata <= 64 KiB still inlines
    assert!(!repo
      .object_put(
        &margin_513,
        ObjectKind::Proof,
        ObjectClass::SmallReceipt,
        Vec::new()
      )
      .expect("small receipt none")
      .is_pointer());
  }
}

// ============================================================================
// 4. 1-Bit Tamper Rejection on `152 B` `IXPT v1.0` Pointers & `E9 08` `B2M16` Outboards
// ============================================================================

struct TamperHydrator {
  payload: Vec<u8>,
  outboard: Vec<u8>,
  corrupt_chunk: Option<u64>,
  corrupt_outboard_byte: Option<usize>,
}

impl ObjectHydrator for TamperHydrator {
  fn fetch_outboard(&self, _ptr: &IxPtrV10) -> ixde_git::Result<Vec<u8>> {
    let mut ob = self.outboard.clone();
    if let Some(pos) = self.corrupt_outboard_byte {
      ob[pos] ^= 0x01;
    }
    Ok(ob)
  }

  fn fetch_chunk(
    &self,
    _ptr: &IxPtrV10,
    chunk_index: u64,
  ) -> ixde_git::Result<Vec<u8>> {
    let mut chunk = slice_chunk(&self.payload, chunk_index)
      .expect("chunk in range")
      .to_vec();
    if self.corrupt_chunk == Some(chunk_index) {
      chunk[77] ^= 0x01;
    }
    Ok(chunk)
  }
}

#[test]
fn one_bit_tamper_rejected_on_ixpt_v10_and_b2m16_outboard_and_chunk() {
  let payload = deterministic_payload(80 * 1024 + 13, 0xAB); // 6 chunks of 16 KiB
  assert!(payload.len() > 4 * B2M16_CHUNK_SIZE);
  let ob = generate_outboard(&payload);
  let ptr = IxPtrV10::from_outboard(
    &ob,
    ObjectKind::Env,
    ObjectClass::HeavyBlob,
    Vec::new(),
  )
  .expect("build ptr");
  let raw = ptr.encode().expect("encode");
  assert_eq!(raw.len(), IXPT_V10_BASE_LEN);
  assert_eq!(&raw[0..2], &TAG_GIT_POINTER);
  assert_eq!(IxPtrV10::decode(&raw).expect("decode"), ptr);

  // 1-bit flips in IXPT v1.0 header / reserved / chunk_size / hint_count fail decode immediately:
  for pos in [0usize, 1, 2, 3, 6, 7, 144, 145, 148, 151] {
    let mut bad = raw.clone();
    bad[pos] ^= 0x01;
    assert!(
      IxPtrV10::decode(&bad).is_err(),
      "IXPT v1.0 accepted 1-bit flip at byte {pos}"
    );
  }

  // 1-bit flip in `b2m16_root` (byte 20) fails address binding against Git shard:
  let mut bad_root_ptr = ptr.clone();
  let mut bad_root_bytes = *ptr.b2m16_root.as_bytes();
  bad_root_bytes[12] ^= 0x01;
  bad_root_ptr.b2m16_root = Address::from_bytes(bad_root_bytes);
  let good_hydrator = TamperHydrator {
    payload: payload.clone(),
    outboard: ob.outboard_bytes.clone(),
    corrupt_chunk: None,
    corrupt_outboard_byte: None,
  };
  assert!(
    good_hydrator.hydrate_verified(&bad_root_ptr).is_err(),
    "1-bit flip in IXPT b2m16_root must fail verification"
  );

  // 1-bit flip in `outboard_addr` fails immediately before chunk #0:
  let mut bad_ob_addr_ptr = ptr.clone();
  let mut bad_ob_bytes = *ptr.outboard_addr.as_bytes();
  bad_ob_bytes[5] ^= 0x80;
  bad_ob_addr_ptr.outboard_addr = Address::from_bytes(bad_ob_bytes);
  assert!(matches!(
    good_hydrator.hydrate_verified(&bad_ob_addr_ptr),
    Err(IxGitError::IntegrityMismatch { .. })
  ));

  // 1-bit flip in `byte_len` fails immediately against E9 08 outboard header:
  let mut bad_len_ptr = ptr.clone();
  bad_len_ptr.byte_len ^= 1;
  assert!(matches!(
    good_hydrator.hydrate_verified(&bad_len_ptr),
    Err(IxGitError::B2m16VerificationFailed { chunk_index: 0, .. })
  ));

  // 1-bit flip in E9 08 outboard bytes fails immediately before chunk #0:
  let bad_ob_hydrator = TamperHydrator {
    payload: payload.clone(),
    outboard: ob.outboard_bytes.clone(),
    corrupt_chunk: None,
    corrupt_outboard_byte: Some(ob.outboard_bytes.len() - 1),
  };
  assert!(matches!(
    bad_ob_hydrator.hydrate_verified(&ptr),
    Err(IxGitError::IntegrityMismatch { .. })
  ));

  // 1-bit flip in chunk #3 fails immediately at chunk #3 without passing chunk #3 downstream!
  let bad_chunk_hydrator = TamperHydrator {
    payload: payload.clone(),
    outboard: ob.outboard_bytes.clone(),
    corrupt_chunk: Some(3),
    corrupt_outboard_byte: None,
  };
  let seen = Mutex::new(Vec::<u64>::new());
  let err = bad_chunk_hydrator
    .hydrate_stream(&ptr, |idx, _| {
      seen.lock().expect("lock").push(idx);
      Ok(())
    })
    .expect_err("chunk #3 flip must fail closed");
  assert!(matches!(
    err,
    IxGitError::B2m16VerificationFailed { chunk_index: 3, .. }
  ));
  assert_eq!(*seen.lock().expect("lock"), vec![0, 1, 2]);

  // Clean hydration succeeds byte-for-byte
  assert_eq!(
    good_hydrator.hydrate_verified(&ptr).expect("clean hydrate"),
    payload
  );
}

// ============================================================================
// 5. All 7 `refs/ix/*` Namespaces (Binary Wire, ZERO JSON!) + `513 B` `Ix.Margin`
// ============================================================================

#[test]
fn all_seven_namespaces_binary_wire_zero_json_and_margin_513() {
  let dir = TempDir::new().expect("tempdir");
  let repo = init_repo(dir.path()).expect("init_repo");

  // 1. refs/ix/revs/<lane>
  for bad in ["", "Upper", "/lead", "trail/", "a..b", "a//b", "foo.lock"] {
    assert!(matches!(
      validate_lane_name(bad),
      Err(IxGitError::InvalidLaneName { .. })
    ));
  }
  let rev0 = repo
    .cas_lane_revision(
      "work",
      None,
      &[],
      &RevisionTreePayload {
        revision_ixon: vec![0xE9, 0x0A, 0x00, 0x06, 0x00],
        evidence_ixon: None,
        source_projection: BTreeMap::new(),
      },
      "genesis",
    )
    .expect("rev0");
  let fork_oid = repo.fork_lane("work", "feat/g1").expect("fork");
  assert_eq!(fork_oid, rev0);
  let cand = repo
    .cas_lane_revision(
      "feat/g1",
      Some(fork_oid),
      &[fork_oid],
      &RevisionTreePayload {
        revision_ixon: vec![0xE9, 0x0A, 0x00, 0x06, 0x00, 0x01],
        evidence_ixon: None,
        source_projection: BTreeMap::new(),
      },
      "cand",
    )
    .expect("cand");

  // 2. refs/ix/store/v1.0/objects — store F8 03 HostAdmissionReceipt + F9 04 CertiWHIR milestone proof
  let env_root = Address::hash(b"ixde-0.7-env-root");
  let mut host_receipt = Vec::with_capacity(194);
  host_receipt.extend_from_slice(&TAG_HOST_ADMISSION_RECEIPT);
  host_receipt.extend_from_slice(Address::hash(b"spec").as_bytes());
  host_receipt.extend_from_slice(Address::hash(b"binding").as_bytes());
  host_receipt.extend_from_slice(env_root.as_bytes());
  let receipt_addr = repo
    .object_put(
      &host_receipt,
      ObjectKind::Claim,
      ObjectClass::SmallReceipt,
      Vec::new(),
    )
    .expect("put F8 03 receipt")
    .address();

  let whir_proof = make_certiwhir_proof(128 * 1024, false, 0x7E);
  let whir_outcome = repo
    .store_anchored_milestone_proof(&whir_proof, Vec::new())
    .expect("store anchored whir");
  assert!(!whir_outcome.is_pointer(), "128 KiB anchored CertiWHIR inlines");
  let whir_addr = whir_outcome.address();

  // 3. refs/ix/wiki/<page-id>/ops + refs/ix/wiki/head (binary E9 18 index.ixon, ZERO JSON!)
  repo
    .append_wiki_op(
      "arch",
      &WikiPageOp {
        page_id: "arch".to_owned(),
        slug: "docs/arch".to_owned(),
        lamport_ts: 1,
        author: "alice".to_owned(),
        parents: Vec::new(),
        action: WikiOpAction::Create {
          title: "IxDE 0.7 Architecture".to_owned(),
          verso_source: format!("# Arch\nixon://{}\n", env_root.hex()),
          citations: vec![env_root],
          labels: vec!["0.7".to_owned()],
        },
      },
    )
    .expect("append wiki op");
  let wiki_head_oid = repo.rebuild_wiki_head().expect("rebuild wiki head");
  let wiki_snap = repo.read_wiki_head().expect("read wiki").expect("present");
  assert_eq!(wiki_snap.commit_oid, wiki_head_oid);
  assert_eq!(wiki_snap.index.len(), 1);
  assert_eq!(wiki_snap.index[0].title, "IxDE 0.7 Architecture");
  // Confirm zero JSON file (`index.json`) in wiki/head tree; binary `index.ixon` is used!
  let wiki_commit = repo.read_commit(wiki_head_oid).expect("wiki commit");
  let wiki_tree = repo.read_tree(wiki_commit.tree).expect("wiki tree");
  assert!(wiki_tree.contains_key(WIKI_INDEX_FILE.as_bytes()));
  assert!(!wiki_tree.contains_key(b"index.json".as_slice()));

  // 4. refs/ix/issues/<128-hex>/ops — proof-gated Close requiring HostAdmission + CertiWHIR
  let mut req_kinds = BTreeSet::new();
  req_kinds.insert(WitnessKind::HostAdmission);
  req_kinds.insert(WitnessKind::CertiWhir);
  let (issue_id, _) = repo
    .create_issue(&IssueOp {
      lamport_ts: 1,
      author: "alice".to_owned(),
      parents: Vec::new(),
      kind: IssueOpKind::Create {
        title: "Verify G1".to_owned(),
        body: "Requires F8 03 + F9 04".to_owned(),
        labels: vec!["gate-g1".to_owned()],
        acceptance_spec: AcceptanceSpec::RequireWitness {
          required_kinds: req_kinds,
          target_env_root: Some(env_root),
        },
      },
    })
    .expect("create issue");

  // Closing without witnesses MUST fail closed!
  assert!(matches!(
    repo.append_issue_op(
      &issue_id,
      &IssueOp {
        lamport_ts: 2,
        author: "bob".to_owned(),
        parents: Vec::new(),
        kind: IssueOpKind::Close {
          resolution: "premature".to_owned(),
          witness_addr: None
        },
      },
      &StoreWitnessVerifier
    ),
    Err(IxGitError::ProofWitnessRequired { .. })
  ));

  // Attach both verified witnesses -> Close succeeds!
  for (ts, kind, addr) in [
    (2, WitnessKind::HostAdmission, receipt_addr),
    (3, WitnessKind::CertiWhir, whir_addr),
  ] {
    repo
      .append_issue_op(
        &issue_id,
        &IssueOp {
          lamport_ts: ts,
          author: "prover".to_owned(),
          parents: Vec::new(),
          kind: IssueOpKind::AttachWitness {
            witness: WitnessAttachment {
              kind,
              receipt_addr: addr,
              target_env_root: env_root,
            },
          },
        },
        &StoreWitnessVerifier,
      )
      .expect("attach witness");
  }
  repo
    .append_issue_op(
      &issue_id,
      &IssueOp {
        lamport_ts: 4,
        author: "bob".to_owned(),
        parents: Vec::new(),
        kind: IssueOpKind::Close {
          resolution: "certified".to_owned(),
          witness_addr: Some(whir_addr),
        },
      },
      &StoreWitnessVerifier,
    )
    .expect("proof-gated close");
  let folded_issue = repo
    .fold_issue(&issue_id, &StoreWitnessVerifier)
    .expect("fold")
    .expect("exists");
  assert_eq!(folded_issue.status, IssueStatus::Closed);

  // 5. refs/ix/reviews/<128-hex>/ops (E9 1A) with PQ sig (F9 20) + anchored CertiWHIR proof
  let mut pq_sig = Vec::with_capacity(68);
  pq_sig.extend_from_slice(&TAG_SLH_DSA_BLAKE2B);
  pq_sig.extend_from_slice(&IxVersion::CURRENT.to_bytes());
  pq_sig.extend_from_slice(&[0x55u8; 64]);
  let (review_id, _) = repo
    .create_review(&ReviewRecord {
      lamport_ts: 1,
      reviewer: "alice".to_owned(),
      target_lane: "work".to_owned(),
      base_rev: rev0,
      candidate_rev: cand,
      verdict: ReviewVerdict::Approved,
      summary: "LGTM with CertiWHIR".to_owned(),
      milestone_proof_addr: Some(whir_addr),
      pq_signature: Some(pq_sig),
    })
    .expect("create review");
  let folded_rev = repo.fold_review(&review_id).expect("fold").expect("exists");
  assert_eq!(folded_rev.verdict, ReviewVerdict::Approved);
  assert!(folded_rev.anchored_proofs.contains(&whir_addr));

  // 6. refs/ix/agents/<session>/state (E9 0B binary) + private-by-default push policy
  let default_specs = default_push_refspecs(false);
  assert!(default_specs.iter().all(|s| !is_private_agent_ref(s)));
  assert!(default_specs.iter().any(|s| s.contains("refs/ix/store/v1.0/objects")));
  assert!(default_specs.iter().any(|s| s.contains("refs/ix/reviews/")));
  assert!(default_specs.iter().any(|s| s.contains("refs/ix/ns/epochs")));

  let sess_tip0 = repo
    .create_agent_session(&SessionManifest {
      session_id: "sess-01".to_owned(),
      lane: "feat/g1".to_owned(),
      base_rev: Some(rev0),
      created_by: "alice".to_owned(),
      model_id: "ix-agent-0.7".to_owned(),
    })
    .expect("create session");
  let eph_turn_proof = make_certiwhir_proof(96 * 1024, true, 0x91);
  let eph_out = repo
    .store_ephemeral_turn_proof(&eph_turn_proof, Vec::new())
    .expect("ephemeral turn proof");
  assert!(eph_out.is_pointer(), "ephemeral turn proof MUST be 152 B IXPT pointer");
  let _sess_tip1 = repo
    .append_agent_turn(
      "sess-01",
      sess_tip0,
      &TurnRecord {
        turn_seq: 1,
        prompt_hash: Address::hash(b"prompt-1"),
        response_hash: Address::hash(b"resp-1"),
        meter: MeterSnapshot { local_ops: 7, input_tokens: 1200, ..Default::default() },
        candidate_rev: Some(cand),
        ephemeral_proof_addr: Some(eph_out.address()),
        review_decision: Some(HumanReviewDecision::Accepted {
          reviewer: "alice".to_owned(),
          rev_oid: cand,
        }),
      },
    )
    .expect("append turn");
  let sess_state =
    repo.read_agent_session("sess-01").expect("read").expect("exists");
  assert_eq!(sess_state.turns.len(), 1);
  assert_eq!(sess_state.turns[0].ephemeral_proof_addr, Some(eph_out.address()));

  // 7. refs/ix/ns/epochs (EA 07 binary) + exact 513 B B2M16 Ix.Margin proof verification!
  let leaves: Vec<Address> = (0u32..256)
    .map(|i| Address::hash(format!("curated-leaf-{i}").as_bytes()))
    .collect();
  let (margin_root, proof_513) =
    build_margin_proof(&leaves, &leaves[173]).expect("build 513 B margin proof");
  assert_eq!(proof_513.len(), 513, "256-leaf margin proof MUST be exact 513 B");
  assert!(verify_margin_proof(&margin_root, &leaves[173], &proof_513));
  let mut bad_margin = proof_513.clone();
  bad_margin[100] ^= 0x01;
  assert!(!verify_margin_proof(&margin_root, &leaves[173], &bad_margin));

  let margin_out =
    repo.store_margin_proof(&proof_513).expect("store 513 B margin");
  assert!(!margin_out.is_pointer(), "513 B margin MUST inline");

  let ep0 = repo
    .append_epoch_checkpoint(
      None,
      &EpochCheckpoint {
        epoch_seq: 1,
        ixns_root: Address::hash(b"ixns-root-1"),
        env_root,
        margin_root: Some(margin_root),
        milestone_proof_addr: Some(whir_addr),
        margin_proof_513: Some(proof_513.clone()),
      },
    )
    .expect("epoch 1");
  let (got_oid, got_ep) =
    repo.read_latest_epoch().expect("read epoch").expect("exists");
  assert_eq!(got_oid, ep0);
  assert_eq!(got_ep.epoch_seq, 1);
  assert_eq!(got_ep.margin_root, Some(margin_root));
  assert!(verify_margin_proof(
    &margin_root,
    &leaves[173],
    got_ep.margin_proof_513.as_deref().expect("margin present")
  ));

  // Confirm refs/heads/* is completely untouched (zero orphan branches!)
  assert!(repo.list_refs("refs/heads/").expect("heads").is_empty());
  run_git_fsck_strict(dir.path());
}

// ============================================================================
// 6. 1-Bit Inline Blob Tamper Rejection in `refs/ix/store/v1.0/objects`
// ============================================================================

#[test]
fn inline_blob_1bit_tamper_rejected_fail_closed() {
  let dir = TempDir::new().expect("tempdir");
  let repo = init_repo(dir.path()).expect("init_repo");

  let original = b"canonical-preixon-inline-object".to_vec();
  let put = repo
    .object_put(&original, ObjectKind::PreIxon, ObjectClass::Metadata, Vec::new())
    .expect("put inline");
  let addr = put.address();
  assert!(matches!(
    repo.object_get_entry(&addr).expect("entry"),
    Some(StoredObject::Inline(ref b)) if b == &original
  ));

  // Forge a tree under `refs/ix/store/v1.0/objects` where the exact shard path
  // `<b0>/<b1>/<124-hex>` points to a 1-bit-flipped blob!
  let mut tampered = original.clone();
  tampered[5] ^= 0x01;
  let bad_blob = repo.write_blob(&tampered).expect("write tampered blob");

  let hex = addr.hex();
  let mut leaf = TreeMap::new();
  leaf.insert(
    hex.as_bytes()[4..].to_vec(),
    (gix::objs::tree::EntryKind::Blob.into(), bad_blob),
  );
  let leaf_oid = repo.write_tree(&leaf).expect("leaf tree");
  let mut mid = TreeMap::new();
  mid.insert(
    hex.as_bytes()[2..4].to_vec(),
    (gix::objs::tree::EntryKind::Tree.into(), leaf_oid),
  );
  let mid_oid = repo.write_tree(&mid).expect("mid tree");
  let mut root = TreeMap::new();
  root.insert(
    hex.as_bytes()[0..2].to_vec(),
    (gix::objs::tree::EntryKind::Tree.into(), mid_oid),
  );
  let root_oid = repo.write_tree(&root).expect("root tree");

  let old_tip = repo.read_ref(OBJECTS_REF).expect("read tip");
  let forged_commit = repo
    .write_commit(root_oid, &old_tip.into_iter().collect::<Vec<_>>(), "tamper")
    .expect("forged commit");
  repo.cas_ref(OBJECTS_REF, old_tip, forged_commit).expect("swap ref");

  // Reading MUST fail closed with IntegrityMismatch!
  let err = repo
    .object_get_inline(&addr)
    .expect_err("tampered inline blob must fail closed");
  assert!(matches!(err, IxGitError::IntegrityMismatch { address, .. } if address == addr));
  assert!(matches!(
    repo.object_get_entry(&addr),
    Err(IxGitError::IntegrityMismatch { .. })
  ));
  run_git_fsck_strict(dir.path());
}

// ============================================================================
// 7. CRDT Convergence (Order-Independent Merge on Binary `E9 18` Wiki & `E9 19` Issues)
// ============================================================================

#[test]
fn wiki_and_issues_crdt_convergence_order_independent() {
  // Build two independent SHA-256+reftable repos and merge divergent wiki & issue
  // tips in opposite orders ([A then B] vs [B then A]) -> bit-identical state & head!
  let dir_ab = TempDir::new().expect("dir_ab");
  let dir_ba = TempDir::new().expect("dir_ba");
  let repo_ab = init_repo(dir_ab.path()).expect("init ab");
  let repo_ba = init_repo(dir_ba.path()).expect("init ba");

  let cite_a = Address::hash(b"cite-a");
  let cite_b = Address::hash(b"cite-b");
  let base_wiki = WikiPageOp {
    page_id: "crdt".to_owned(),
    slug: "notes/crdt".to_owned(),
    lamport_ts: 1,
    author: "alice".to_owned(),
    parents: Vec::new(),
    action: WikiOpAction::Create {
      title: "Init".to_owned(),
      verso_source: "# Init\n".to_owned(),
      citations: Vec::new(),
      labels: vec!["seed".to_owned()],
    },
  };
  let op_a = WikiPageOp {
    page_id: "crdt".to_owned(),
    slug: "notes/crdt".to_owned(),
    lamport_ts: 2,
    author: "alice".to_owned(),
    parents: vec![base_wiki.op_hash().expect("h")],
    action: WikiOpAction::Edit {
      title: Some("Title-A".to_owned()),
      verso_source: Some("# From A\n".to_owned()),
      add_citations: vec![cite_a],
      add_labels: vec!["from-a".to_owned()],
      remove_labels: Vec::new(),
    },
  };
  let op_b = WikiPageOp {
    page_id: "crdt".to_owned(),
    slug: "notes/crdt".to_owned(),
    lamport_ts: 2,
    author: "bob".to_owned(),
    parents: vec![base_wiki.op_hash().expect("h")],
    action: WikiOpAction::Edit {
      title: Some("Title-B".to_owned()),
      verso_source: Some("# From B\n".to_owned()),
      add_citations: vec![cite_b],
      add_labels: vec!["from-b".to_owned()],
      remove_labels: Vec::new(),
    },
  };

  let run_wiki = |repo: &IxGitRepo, first: &WikiPageOp, second: &WikiPageOp| {
    let (base_oid, _) =
      repo.append_wiki_op("crdt", &base_wiki).expect("base wiki");
    let (tip1, _) =
      repo.write_wiki_op_commit("crdt", &[base_oid], first).expect("w1");
    let (tip2, _) =
      repo.write_wiki_op_commit("crdt", &[base_oid], second).expect("w2");
    repo.merge_wiki_page_tip("crdt", tip1).expect("m1");
    repo.merge_wiki_page_tip("crdt", tip2).expect("m2");
    let head = repo.rebuild_wiki_head().expect("rebuild");
    let folded = repo.fold_wiki_page("crdt").expect("fold").expect("present");
    (head, folded)
  };

  let (head_ab, wiki_ab) = run_wiki(&repo_ab, &op_a, &op_b);
  let (head_ba, wiki_ba) = run_wiki(&repo_ba, &op_b, &op_a);
  assert_eq!(wiki_ab, wiki_ba, "folded wiki CRDT must be order-independent");
  assert_eq!(
    head_ab, head_ba,
    "deterministic refs/ix/wiki/head commit OID must be bit-identical"
  );
  assert!(wiki_ab.citations.contains(&cite_a) && wiki_ab.citations.contains(&cite_b));

  // Same convergence test on `refs/ix/issues/<128-hex>/ops`
  let create_issue = IssueOp {
    lamport_ts: 1,
    author: "alice".to_owned(),
    parents: Vec::new(),
    kind: IssueOpKind::Create {
      title: "Concurrent Issue".to_owned(),
      body: "Body".to_owned(),
      labels: vec!["open".to_owned()],
      acceptance_spec: AcceptanceSpec::Open,
    },
  };
  let issue_a = IssueOp {
    lamport_ts: 2,
    author: "alice".to_owned(),
    parents: Vec::new(),
    kind: IssueOpKind::Comment { body: "Comment A".to_owned() },
  };
  let issue_b = IssueOp {
    lamport_ts: 2,
    author: "bob".to_owned(),
    parents: Vec::new(),
    kind: IssueOpKind::AddLabels { labels: vec!["triaged".to_owned()] },
  };

  let run_issue = |repo: &IxGitRepo, first: &IssueOp, second: &IssueOp| {
    let (id, base_oid) = repo.create_issue(&create_issue).expect("create");
    let (t1, _) =
      repo.write_issue_op_commit(&id, &[base_oid], first).expect("i1");
    let (t2, _) =
      repo.write_issue_op_commit(&id, &[base_oid], second).expect("i2");
    repo.merge_issue_tip(&id, t1).expect("mi1");
    repo.merge_issue_tip(&id, t2).expect("mi2");
    repo
      .fold_issue(&id, &StoreWitnessVerifier)
      .expect("fold")
      .expect("present")
  };

  let folded_i_ab = run_issue(&repo_ab, &issue_a, &issue_b);
  let folded_i_ba = run_issue(&repo_ba, &issue_b, &issue_a);
  assert_eq!(folded_i_ab, folded_i_ba, "folded issue CRDT must converge");
  assert_eq!(folded_i_ab.comments.len(), 1);
  assert!(folded_i_ab.labels.contains("triaged"));

  run_git_fsck_strict(dir_ab.path());
  run_git_fsck_strict(dir_ba.path());
}

// ============================================================================
// 8. 8-Thread Concurrent `object_put_batch` Union Convergence (Inline + 152 B IXPT)
// ============================================================================

#[test]
fn concurrent_8_thread_object_put_batch_union_convergence() {
  let dir = TempDir::new().expect("tempdir");
  let _init = init_repo(dir.path()).expect("init_repo");

  const THREADS: usize = 8;
  const ITEMS_PER_THREAD: usize = 4;
  let repo_path = dir.path().to_path_buf();
  let barrier = Arc::new(Barrier::new(THREADS));
  let expected_inline = Arc::new(Mutex::new(Vec::<(Address, Vec<u8>)>::new()));
  let expected_ptrs = Arc::new(Mutex::new(Vec::<Address>::new()));

  let mut handles = Vec::with_capacity(THREADS);
  for tid in 0..THREADS {
    let path = repo_path.clone();
    let barrier = Arc::clone(&barrier);
    let expected_inline = Arc::clone(&expected_inline);
    let expected_ptrs = Arc::clone(&expected_ptrs);
    handles.push(thread::spawn(move || {
      let repo = IxGitRepo::open(&path).expect("open");
      let mut batch = Vec::with_capacity(ITEMS_PER_THREAD);
      for k in 0..ITEMS_PER_THREAD {
        if k % 2 == 0 {
          let bytes = format!("inline-t{tid}-k{k}").into_bytes();
          batch.push(ObjectPutItem::raw(bytes));
        } else {
          // BuildCache ALWAYS emits a 152 B IXPT v1.0 pointer!
          let bytes = deterministic_payload(8192, (tid * 17 + k) as u8);
          batch.push(ObjectPutItem::classified(
            bytes,
            ObjectKind::Cache,
            ObjectClass::BuildCache,
            Vec::new(),
          ));
        }
      }
      barrier.wait();
      let outcomes = repo.object_put_batch(&batch).expect("put batch");
      for (item, out) in batch.into_iter().zip(outcomes) {
        match out {
          PutObjectOutcome::Inline { address, .. } => {
            expected_inline.lock().expect("lock").push((address, item.bytes));
          },
          PutObjectOutcome::Pointer { address, .. } => {
            expected_ptrs.lock().expect("lock").push(address);
          },
        }
      }
    }));
  }
  for h in handles {
    h.join().expect("join");
  }

  let repo = IxGitRepo::open(dir.path()).expect("reopen");
  let inlines = expected_inline.lock().expect("lock");
  let ptrs = expected_ptrs.lock().expect("lock");
  assert_eq!(inlines.len(), THREADS * (ITEMS_PER_THREAD / 2));
  assert_eq!(ptrs.len(), THREADS * (ITEMS_PER_THREAD / 2));

  for (addr, bytes) in inlines.iter() {
    assert_eq!(repo.object_get_inline(addr).expect("inline present"), *bytes);
  }
  for addr in ptrs.iter() {
    assert!(matches!(
      repo.object_get_entry(addr).expect("ptr entry"),
      Some(StoredObject::Pointer(ref p)) if p.b2m16_root == *addr
    ));
  }
  run_git_fsck_strict(dir.path());
}

// ============================================================================
// 9. `FilesRefStore` `packed-refs` Update & Delete (SHA-256 + SHA-1)
// ============================================================================

fn run_packed_refs_update_and_delete(obj_fmt: GitObjectFormat) {
  let dir = TempDir::new().expect("tempdir");
  let repo = IxGitRepo::init_with_format(dir.path(), obj_fmt, RefFormat::Files)
    .expect("init files repo");
  let b1 = repo.write_blob(b"packed-1").expect("b1");
  let b2 = repo.write_blob(b"packed-2").expect("b2");

  let r_upd = "refs/ix/packed/upd";
  let r_del = "refs/ix/packed/del";
  repo
    .cas_batch(&[RefUpdate::create(r_upd, b1), RefUpdate::create(r_del, b1)])
    .expect("create loose");

  // Pack all refs into `.git/packed-refs` and delete loose copies
  let st = Command::new("git")
    .arg("-C")
    .arg(dir.path())
    .arg("pack-refs")
    .arg("--all")
    .status()
    .expect("git pack-refs");
  assert!(st.success());
  assert_eq!(repo.read_ref(r_upd).expect("read packed upd"), Some(b1));
  assert_eq!(repo.read_ref(r_del).expect("read packed del"), Some(b1));

  // Atomically update one packed ref and delete the other!
  repo
    .cas_batch(&[
      RefUpdate::update(r_upd, Some(b1), b2),
      RefUpdate::delete(r_del, b1),
    ])
    .expect("atomic packed-refs batch");
  assert_eq!(repo.read_ref(r_upd).expect("updated"), Some(b2));
  assert_eq!(repo.read_ref(r_del).expect("deleted"), None);
  run_git_fsck_strict(dir.path());
}

#[test]
fn files_ref_store_packed_refs_sha256() {
  run_packed_refs_update_and_delete(GitObjectFormat::Sha256);
}

#[test]
fn files_ref_store_packed_refs_sha1() {
  run_packed_refs_update_and_delete(GitObjectFormat::Sha1);
}

// ============================================================================
// 10. Cross-Language Lean <-> Rust `B2M16` + `513 B` `Ix.Margin` Bit-Exact Parity
// ============================================================================

#[test]
fn cross_language_b2m16_and_513b_margin_parity_with_lean() {
  // Exact same 256 leaves as `IxDE/IxDETests/StoreTest.lean`:
  //   `Address.b2m16Pure s!"curated-constant-{i}".toUTF8` for i in 0..256, target i = 173.
  let leaves: Vec<Address> = (0u32..256)
    .map(|i| Address::hash(format!("curated-constant-{i}").as_bytes()))
    .collect();
  let target = leaves[173];
  let (root, proof513) =
    build_margin_proof(&leaves, &target).expect("build 513 B proof");
  assert_eq!(proof513.len(), 513);
  assert!(verify_margin_proof(&root, &target, &proof513));
  let proof_digest = Address::hash(&proof513);
  assert_eq!(
    root.hex(),
    "8d0cd653cfe839f531af1871efdc2cd41e1b1ac19b02c6f19726beac6827c3d789691f0224666fe512aa6371ec30d45c1792390b5e186ee9660c4858e028def6",
    "Rust B2M16 256-leaf Margin root must match Lean StoreTest bit-for-bit"
  );
  assert_eq!(
    proof_digest.hex(),
    "5a15cfbbc51b5672ed883a03118e7a2be8e08e955f64e384f783542b95f541e8fbed6a5185bcfc20f1d62086e432c6fd17a4808c4f49bcf3b2c2a56e8375a064",
    "Rust 513 B Ix.Margin proof bytes must match Lean StoreTest bit-for-bit"
  );
}
