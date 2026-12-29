//! Format-agnostic `IxGitRepo` handle combining pure-Rust `gix` ODB I/O with
//! the backend-neutral [`RefStore`] (`files` or `reftable`) across both
//! SHA-256 (default for new repos via [`init_repo`]) and SHA-1 repositories.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering as AtomicOrdering};

use crate::error::{IxGitError, Result};
use crate::object_store::InlineProofsPolicy;
use crate::oid::{GitObjectFormat, GitOid};
use crate::refs::{
  RefFormat, RefStore, RefUpdate, inspect_repo_config, make_ref_store,
};

/// Advisory lock file coordinating `IxGitRepo` access with compaction / GC.
const MAINTENANCE_LOCK: &str = "ix-maintenance.lock";

/// Canonical `.gitattributes` rules written by [`init_repo`] / `IxGitRepo::init`.
pub const IXDE_GITATTRIBUTES_LINES: &[&str] = &[
  "*.ix merge=ixvcs",
  "*.ixp -delta",
  "*.ixs -delta",
  "*.ixsp -delta",
  "*.ixe -delta",
];

/// Map of tree entry names to `(EntryMode, GitOid)`.
pub type TreeMap = BTreeMap<Vec<u8>, (gix::objs::tree::EntryMode, GitOid)>;

/// Decoded metadata of a Git commit read from the ODB.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitInfo {
  /// Commit's own OID (SHA-256 or SHA-1).
  pub oid: GitOid,
  /// Root tree OID.
  pub tree: GitOid,
  /// Parent commit OIDs in order.
  pub parents: Vec<GitOid>,
  /// Commit message string.
  pub message: String,
  /// Committer Unix timestamp in seconds.
  pub commit_time_seconds: i64,
}

/// Advisory repository-maintenance lock guard (`ix-maintenance.lock`).
pub struct RepositoryMaintenanceGuard {
  _file: File,
}

/// Monotonic or host clock stamped into commits written by an [`IxGitRepo`].
#[derive(Debug)]
enum CommitClock {
  Host,
  Fixed { next_seconds: AtomicI64, step_seconds: i64 },
}

impl CommitClock {
  fn next(&self) -> gix::date::Time {
    match self {
      Self::Host => gix::date::Time::now_utc(),
      Self::Fixed { next_seconds, step_seconds } => gix::date::Time {
        seconds: next_seconds.fetch_add(*step_seconds, AtomicOrdering::SeqCst),
        offset: 0,
      },
    }
  }
}

/// Initializes a new IxDE 0.7 repository at `path` defaulting to **SHA-256 + `reftable`**
/// (`git init --object-format=sha256 --ref-format=reftable`) and canonical `.gitattributes`.
pub fn init_repo(path: &Path) -> Result<IxGitRepo> {
  IxGitRepo::init_with_format(
    path,
    GitObjectFormat::Sha256,
    RefFormat::Reftable,
  )
}

/// Format-agnostic Git repository supporting both SHA-256 (default for new
/// IxDE 0.7 repos) and SHA-1 (for existing repos like `ix`), over both `files`
/// and `reftable` ref storage backends, with Class-Based 3B Git-Diet policy.
pub struct IxGitRepo {
  thread_safe: gix::ThreadSafeRepository,
  common_dir: PathBuf,
  worktree_dir: Option<PathBuf>,
  object_format: GitObjectFormat,
  ref_format: RefFormat,
  refs: Arc<dyn RefStore>,
  inline_proofs_policy: InlineProofsPolicy,
  commit_clock: CommitClock,
}

impl std::fmt::Debug for IxGitRepo {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("IxGitRepo")
      .field("common_dir", &self.common_dir)
      .field("worktree_dir", &self.worktree_dir)
      .field("object_format", &self.object_format)
      .field("ref_format", &self.ref_format)
      .field("inline_proofs_policy", &self.inline_proofs_policy)
      .finish_non_exhaustive()
  }
}

impl IxGitRepo {
  /// Initializes a new non-bare SHA-256 + `reftable` repository at `path`.
  pub fn init_default(path: &Path) -> Result<Self> {
    init_repo(path)
  }

  /// Initializes a new non-bare SHA-256 Git repository at `path` using `format`
  /// (`Files` or `Reftable`) and writes `.gitattributes`.
  pub fn init(path: &Path, format: RefFormat) -> Result<Self> {
    Self::init_with_format(path, GitObjectFormat::Sha256, format)
  }

  /// Initializes a new non-bare Git repository with explicit `object_format`
  /// (`Sha256` or `Sha1`) and `ref_format` (`Reftable` or `Files`).
  pub fn init_with_format(
    path: &Path,
    object_format: GitObjectFormat,
    ref_format: RefFormat,
  ) -> Result<Self> {
    fs::create_dir_all(path)?;
    run_git_init(path, object_format, ref_format, false)?;
    ensure_gitattributes(path)?;
    Self::open(path)
  }

  /// Initializes a new bare SHA-256 Git repository at `path`.
  pub fn init_bare(path: &Path, format: RefFormat) -> Result<Self> {
    Self::init_bare_with_format(path, GitObjectFormat::Sha256, format)
  }

  /// Initializes a new bare Git repository with explicit `object_format` and `ref_format`.
  pub fn init_bare_with_format(
    path: &Path,
    object_format: GitObjectFormat,
    ref_format: RefFormat,
  ) -> Result<Self> {
    fs::create_dir_all(path)?;
    run_git_init(path, object_format, ref_format, true)?;
    Self::open(path)
  }

  /// Opens an existing Git repository at `path` format-agnostically (supports
  /// both SHA-256 and SHA-1 repos, and both `reftable` and `files` ref backends).
  pub fn open(path: &Path) -> Result<Self> {
    let (git_dir, common_dir, worktree_dir) = resolve_git_dirs(path)?;
    let (object_format, ref_format) = inspect_repo_config(&common_dir)?;

    let thread_safe =
      gix::ThreadSafeRepository::open(&git_dir).map_err(|e| {
        IxGitError::Git(format!(
          "opening Git repository at {}: {e}",
          path.display()
        ))
      })?;

    let local = thread_safe.to_thread_local();
    let expected_gix = match object_format {
      GitObjectFormat::Sha1 => gix::hash::Kind::Sha1,
      GitObjectFormat::Sha256 => gix::hash::Kind::Sha256,
    };
    if local.object_hash() != expected_gix {
      return Err(IxGitError::CorruptRepository {
        reason: format!(
          "config objectFormat={object_format:?} disagrees with gix hash {:?}",
          local.object_hash()
        ),
      });
    }

    let refs = make_ref_store(common_dir.clone(), object_format, ref_format);
    Ok(Self {
      thread_safe,
      common_dir,
      worktree_dir,
      object_format,
      ref_format,
      refs,
      inline_proofs_policy: InlineProofsPolicy::Anchored,
      commit_clock: CommitClock::Host,
    })
  }

  /// Configures the Class-Based 3B Git-Diet inlining policy (`anchored` | `all` | `none`).
  #[must_use]
  pub const fn with_inline_proofs_policy(
    mut self,
    policy: InlineProofsPolicy,
  ) -> Self {
    self.inline_proofs_policy = policy;
    self
  }

  /// Returns the active Class-Based 3B Git-Diet inlining policy.
  #[must_use]
  pub const fn inline_proofs_policy(&self) -> InlineProofsPolicy {
    self.inline_proofs_policy
  }

  /// Configures a fixed monotonic commit clock for deterministic tests.
  pub fn with_fixed_commit_clock(
    mut self,
    start_seconds: i64,
    step_seconds: i64,
  ) -> Result<Self> {
    if step_seconds < 0 {
      return Err(IxGitError::Git(
        "fixed commit clock step_seconds must not be negative".to_owned(),
      ));
    }
    self.commit_clock = CommitClock::Fixed {
      next_seconds: AtomicI64::new(start_seconds),
      step_seconds,
    };
    Ok(self)
  }

  /// Returns the Git common directory path (`.git` or bare repo root).
  #[must_use]
  pub fn common_dir(&self) -> &Path {
    &self.common_dir
  }

  /// Returns the worktree root if this is a non-bare repository.
  #[must_use]
  pub fn worktree_dir(&self) -> Option<&Path> {
    self.worktree_dir.as_deref()
  }

  /// Returns the active [`GitObjectFormat`] (`Sha256` or `Sha1`).
  #[must_use]
  pub const fn object_format(&self) -> GitObjectFormat {
    self.object_format
  }

  /// Returns the active [`RefFormat`] (`Reftable` or `Files`).
  #[must_use]
  pub const fn ref_format(&self) -> RefFormat {
    self.ref_format
  }

  /// Returns the backend-neutral [`RefStore`] handle.
  #[must_use]
  pub fn ref_store(&self) -> &dyn RefStore {
    self.refs.as_ref()
  }

  /// Acquires a shared advisory maintenance lock (`ix-maintenance.lock`).
  pub fn lock_maintenance_shared(&self) -> Result<RepositoryMaintenanceGuard> {
    let file = self.open_maintenance_lock_shared()?;
    file.lock_shared()?;
    Ok(RepositoryMaintenanceGuard { _file: file })
  }

  /// Non-blocking shared advisory maintenance lock attempt.
  pub fn try_lock_maintenance_shared(
    &self,
  ) -> Result<Option<RepositoryMaintenanceGuard>> {
    let file = self.open_maintenance_lock_shared()?;
    match file.try_lock_shared() {
      Ok(()) => Ok(Some(RepositoryMaintenanceGuard { _file: file })),
      Err(fs::TryLockError::WouldBlock) => Ok(None),
      Err(fs::TryLockError::Error(e)) => Err(e.into()),
    }
  }

  /// Acquires an exclusive advisory maintenance lock (`ix-maintenance.lock`).
  pub fn lock_maintenance_exclusive(
    &self,
  ) -> Result<RepositoryMaintenanceGuard> {
    let file = OpenOptions::new()
      .create(true)
      .truncate(false)
      .read(true)
      .write(true)
      .open(self.common_dir.join(MAINTENANCE_LOCK))?;
    file.lock()?;
    Ok(RepositoryMaintenanceGuard { _file: file })
  }

  fn open_maintenance_lock_shared(&self) -> Result<File> {
    let path = self.common_dir.join(MAINTENANCE_LOCK);
    match OpenOptions::new().read(true).open(&path) {
      Ok(file) => Ok(file),
      Err(e) if e.kind() == std::io::ErrorKind::NotFound => OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(&path)
        .map_err(Into::into),
      Err(e) => Err(e.into()),
    }
  }

  pub(crate) fn gix_repo(&self) -> gix::Repository {
    self.thread_safe.to_thread_local()
  }

  /// Reads a direct ref target via the active [`RefStore`].
  pub fn read_ref(&self, name: &str) -> Result<Option<GitOid>> {
    self.refs.read_ref(name)
  }

  /// Lists refs matching `prefix` via the active [`RefStore`].
  pub fn list_refs(&self, prefix: &str) -> Result<Vec<(String, GitOid)>> {
    self.refs.list_refs(prefix)
  }

  /// Atomically compares-and-swaps a single ref via the active [`RefStore`].
  pub fn cas_ref(
    &self,
    name: &str,
    expected: Option<GitOid>,
    new_oid: GitOid,
  ) -> Result<()> {
    self.refs.cas_ref(name, expected, new_oid)
  }

  /// Atomically compares-and-swaps a batch of refs via the active [`RefStore`].
  pub fn cas_batch(&self, updates: &[RefUpdate]) -> Result<()> {
    self.refs.cas_batch(updates)
  }

  /// Writes a Git blob directly into the ODB via pure-Rust `gix`.
  pub fn write_blob(&self, data: &[u8]) -> Result<GitOid> {
    let repo = self.gix_repo();
    let id = repo
      .write_blob(data)
      .map_err(|e| IxGitError::Git(format!("writing blob: {e}")))?
      .detach();
    GitOid::from_gix(id)
  }

  /// Reads the uncompressed size of a blob from its Git ODB header.
  pub fn blob_size(&self, oid: GitOid) -> Result<u64> {
    let repo = self.gix_repo();
    let header = repo
      .find_header(oid.to_gix())
      .map_err(|e| IxGitError::Git(format!("reading header {oid}: {e}")))?;
    if header.kind() != gix::object::Kind::Blob {
      return Err(IxGitError::CorruptRepository {
        reason: format!("expected blob for {oid}, found {:?}", header.kind()),
      });
    }
    Ok(header.size())
  }

  /// Reads raw blob bytes from the ODB via pure-Rust `gix`.
  pub fn read_blob(&self, oid: GitOid) -> Result<Vec<u8>> {
    let repo = self.gix_repo();
    let obj = repo
      .find_object(oid.to_gix())
      .map_err(|e| IxGitError::Git(format!("reading blob {oid}: {e}")))?;
    if obj.kind != gix::object::Kind::Blob {
      return Err(IxGitError::CorruptRepository {
        reason: format!("expected blob for {oid}, found {:?}", obj.kind),
      });
    }
    Ok(obj.detach().data)
  }

  /// Reads a Git tree into a [`TreeMap`].
  pub fn read_tree(&self, oid: GitOid) -> Result<TreeMap> {
    let repo = self.gix_repo();
    let tree = repo
      .find_tree(oid.to_gix())
      .map_err(|e| IxGitError::Git(format!("reading tree {oid}: {e}")))?;
    let mut out = TreeMap::new();
    for entry in tree.iter() {
      let entry =
        entry.map_err(|e| IxGitError::Git(format!("iterating tree: {e}")))?;
      let child_oid = GitOid::from_gix(entry.object_id())?;
      out.insert(entry.filename().to_vec(), (entry.mode(), child_oid));
    }
    Ok(out)
  }

  /// Writes a [`TreeMap`] as a canonically sorted Git tree object.
  pub fn write_tree(&self, map: &TreeMap) -> Result<GitOid> {
    let mut entries: Vec<gix::objs::tree::Entry> = map
      .iter()
      .map(|(name, (mode, oid))| gix::objs::tree::Entry {
        mode: *mode,
        filename: name.clone().into(),
        oid: oid.to_gix(),
      })
      .collect();
    entries.sort_by(cmp_git_tree_entry);
    let repo = self.gix_repo();
    let id = repo
      .write_object(&gix::objs::Tree { entries })
      .map_err(|e| IxGitError::Git(format!("writing tree: {e}")))?
      .detach();
    GitOid::from_gix(id)
  }

  /// Writes a Git commit object using this repository handle's [`CommitClock`].
  pub fn write_commit(
    &self,
    tree: GitOid,
    parents: &[GitOid],
    message: &str,
  ) -> Result<GitOid> {
    let sig = gix::actor::Signature {
      name: "ixde".into(),
      email: "ixde@local".into(),
      time: self.commit_clock.next(),
    };
    self.write_commit_with_sig(tree, parents, message, sig)
  }

  /// Writes a fully deterministic Git commit with fixed epoch timestamp `0`.
  pub fn write_deterministic_commit(
    &self,
    tree: GitOid,
    parents: &[GitOid],
    message: &str,
  ) -> Result<GitOid> {
    let sig = gix::actor::Signature {
      name: "ixde".into(),
      email: "ixde@local".into(),
      time: gix::date::Time { seconds: 0, offset: 0 },
    };
    self.write_commit_with_sig(tree, parents, message, sig)
  }

  fn write_commit_with_sig(
    &self,
    tree: GitOid,
    parents: &[GitOid],
    message: &str,
    sig: gix::actor::Signature,
  ) -> Result<GitOid> {
    let commit = gix::objs::Commit {
      tree: tree.to_gix(),
      parents: parents.iter().map(|p| p.to_gix()).collect(),
      author: sig.clone(),
      committer: sig,
      encoding: None,
      message: message.into(),
      extra_headers: Vec::new(),
    };
    let repo = self.gix_repo();
    let id = repo
      .write_object(&commit)
      .map_err(|e| IxGitError::Git(format!("writing commit: {e}")))?
      .detach();
    GitOid::from_gix(id)
  }

  /// Reads and decodes a Git commit from the ODB.
  pub fn read_commit(&self, oid: GitOid) -> Result<CommitInfo> {
    let repo = self.gix_repo();
    let commit = repo
      .find_commit(oid.to_gix())
      .map_err(|e| IxGitError::Git(format!("reading commit {oid}: {e}")))?;
    let decoded = commit
      .decode()
      .map_err(|e| IxGitError::Git(format!("decoding commit {oid}: {e}")))?;
    let tree = GitOid::from_gix(decoded.tree())?;
    let mut parents = Vec::new();
    for p in decoded.parents() {
      parents.push(GitOid::from_gix(p)?);
    }
    let commit_time_seconds = decoded
      .committer()
      .map_err(|e| IxGitError::Git(format!("decoding committer {oid}: {e}")))?
      .time()
      .map_err(|e| {
        IxGitError::Git(format!("decoding committer time {oid}: {e}"))
      })?
      .seconds;
    let message =
      String::from_utf8_lossy(decoded.message.as_ref()).into_owned();
    Ok(CommitInfo { oid, tree, parents, message, commit_time_seconds })
  }

  pub(crate) fn read_tree_path_blob(
    &self,
    root_tree: GitOid,
    parts: &[&[u8]],
  ) -> Result<Option<Vec<u8>>> {
    if parts.is_empty() {
      return Ok(None);
    }
    let mut cur_tree = root_tree;
    for (idx, part) in parts.iter().enumerate() {
      let map = self.read_tree(cur_tree)?;
      let Some((mode, oid)) = map.get(*part) else {
        return Ok(None);
      };
      let is_last = idx + 1 == parts.len();
      if is_last {
        if *mode != gix::objs::tree::EntryKind::Blob.into()
          && *mode != gix::objs::tree::EntryKind::BlobExecutable.into()
        {
          return Err(IxGitError::CorruptRepository {
            reason: format!(
              "expected blob at `{}`",
              String::from_utf8_lossy(part)
            ),
          });
        }
        return Ok(Some(self.read_blob(*oid)?));
      }
      if *mode != gix::objs::tree::EntryKind::Tree.into() {
        return Err(IxGitError::CorruptRepository {
          reason: format!(
            "expected subtree at `{}`",
            String::from_utf8_lossy(part)
          ),
        });
      }
      cur_tree = *oid;
    }
    Ok(None)
  }

  pub(crate) fn write_nested_files_tree(
    &self,
    files: &BTreeMap<String, Vec<u8>>,
  ) -> Result<GitOid> {
    #[derive(Default)]
    struct Node {
      files: BTreeMap<String, Vec<u8>>,
      dirs: BTreeMap<String, Node>,
    }

    fn insert_path(
      node: &mut Node,
      rel_path: &str,
      data: Vec<u8>,
    ) -> Result<()> {
      let parts: Vec<&str> = rel_path.split('/').collect();
      if parts.is_empty()
        || parts.iter().any(|p| p.is_empty() || *p == "." || *p == "..")
      {
        return Err(IxGitError::InvalidIdentifier {
          kind: "tree path",
          value: rel_path.to_owned(),
          reason: "path must be relative without empty, `.`, or `..` segments"
            .to_owned(),
        });
      }
      let mut cur = node;
      for dir in &parts[..parts.len() - 1] {
        cur = cur.dirs.entry((*dir).to_owned()).or_default();
      }
      let leaf = parts[parts.len() - 1].to_owned();
      if cur.dirs.contains_key(&leaf) {
        return Err(IxGitError::InvalidIdentifier {
          kind: "tree path",
          value: rel_path.to_owned(),
          reason: "file path collides with directory".to_owned(),
        });
      }
      cur.files.insert(leaf, data);
      Ok(())
    }

    fn write_node(repo: &IxGitRepo, node: &Node) -> Result<GitOid> {
      let mut map = TreeMap::new();
      for (name, data) in &node.files {
        let blob_oid = repo.write_blob(data)?;
        map.insert(
          name.as_bytes().to_vec(),
          (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
        );
      }
      for (name, child) in &node.dirs {
        let child_oid = write_node(repo, child)?;
        map.insert(
          name.as_bytes().to_vec(),
          (gix::objs::tree::EntryKind::Tree.into(), child_oid),
        );
      }
      repo.write_tree(&map)
    }

    let mut root = Node::default();
    for (path, data) in files {
      insert_path(&mut root, path, data.clone())?;
    }
    write_node(self, &root)
  }

  pub(crate) fn read_nested_files_tree(
    &self,
    tree_oid: GitOid,
  ) -> Result<BTreeMap<String, Vec<u8>>> {
    fn walk(
      repo: &IxGitRepo,
      tree_oid: GitOid,
      prefix: &str,
      out: &mut BTreeMap<String, Vec<u8>>,
    ) -> Result<()> {
      let map = repo.read_tree(tree_oid)?;
      for (name_bytes, (mode, oid)) in map {
        let name = String::from_utf8(name_bytes).map_err(|e| {
          IxGitError::CorruptRepository {
            reason: format!("non-UTF-8 tree entry name: {e}"),
          }
        })?;
        let full =
          if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
        if mode == gix::objs::tree::EntryKind::Tree.into() {
          walk(repo, oid, &full, out)?;
        } else if mode == gix::objs::tree::EntryKind::Blob.into()
          || mode == gix::objs::tree::EntryKind::BlobExecutable.into()
        {
          let bytes = repo.read_blob(oid)?;
          out.insert(full, bytes);
        }
      }
      Ok(())
    }

    let mut out = BTreeMap::new();
    walk(self, tree_oid, "", &mut out)?;
    Ok(out)
  }
}

/// Ensures `.gitattributes` in `worktree_root` contains all canonical IxDE
/// merge-driver and `-delta` rules without clobbering existing entries.
pub fn ensure_gitattributes(worktree_root: &Path) -> Result<()> {
  let path = worktree_root.join(".gitattributes");
  let existing = match fs::read_to_string(&path) {
    Ok(s) => s,
    Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
    Err(e) => return Err(e.into()),
  };
  let existing_lines: Vec<String> =
    existing.lines().map(|l| l.trim().to_owned()).collect();
  let mut updated = existing;
  if !updated.is_empty() && !updated.ends_with('\n') {
    updated.push('\n');
  }
  for &rule in IXDE_GITATTRIBUTES_LINES {
    if !existing_lines.iter().any(|l| l == rule) {
      updated.push_str(rule);
      updated.push('\n');
    }
  }
  fs::write(&path, updated)?;
  Ok(())
}

/// Git canonical tree-entry sort comparator matching `git fsck --full --strict`.
fn cmp_git_tree_entry(
  a: &gix::objs::tree::Entry,
  b: &gix::objs::tree::Entry,
) -> Ordering {
  let a_bytes: &[u8] = a.filename.as_ref();
  let b_bytes: &[u8] = b.filename.as_ref();
  let min_len = a_bytes.len().min(b_bytes.len());
  match a_bytes[..min_len].cmp(&b_bytes[..min_len]) {
    Ordering::Equal => {
      let a_next = a_bytes.get(min_len).copied().or_else(|| {
        (a.mode == gix::objs::tree::EntryKind::Tree.into()).then_some(b'/')
      });
      let b_next = b_bytes.get(min_len).copied().or_else(|| {
        (b.mode == gix::objs::tree::EntryKind::Tree.into()).then_some(b'/')
      });
      a_next.cmp(&b_next)
    },
    ord => ord,
  }
}

fn run_git_init(
  path: &Path,
  object_format: GitObjectFormat,
  ref_format: RefFormat,
  bare: bool,
) -> Result<()> {
  let mut cmd = Command::new("git");
  cmd
    .arg("init")
    .arg("--quiet")
    .arg(format!("--object-format={}", object_format.as_git_arg()))
    .arg(format!("--ref-format={}", ref_format.as_git_arg()));
  if bare {
    cmd.arg("--bare");
  }
  cmd.arg(path);
  let output = cmd.output().map_err(|e| {
    IxGitError::Git(format!(
      "executing `git init --object-format={}`: {e}",
      object_format.as_git_arg()
    ))
  })?;
  if !output.status.success() {
    let stderr = String::from_utf8_lossy(&output.stderr);
    return Err(IxGitError::Git(format!(
      "`git init` failed at {}: {}",
      path.display(),
      stderr.trim()
    )));
  }
  Ok(())
}

fn resolve_git_dirs(
  path: &Path,
) -> Result<(PathBuf, PathBuf, Option<PathBuf>)> {
  let dot_git = path.join(".git");
  if dot_git.is_dir() {
    let common_dir = resolve_common_dir(&dot_git)?;
    return Ok((dot_git, common_dir, Some(path.to_path_buf())));
  }
  if dot_git.is_file() {
    let content = fs::read_to_string(&dot_git)?;
    let target =
      content.trim().strip_prefix("gitdir:").map(str::trim).ok_or_else(
        || IxGitError::CorruptRepository {
          reason: format!("malformed `.git` file at {}", dot_git.display()),
        },
      )?;
    let target_path = Path::new(target);
    let git_dir = if target_path.is_absolute() {
      target_path.to_path_buf()
    } else {
      path.join(target_path)
    };
    let common_dir = resolve_common_dir(&git_dir)?;
    return Ok((git_dir, common_dir, Some(path.to_path_buf())));
  }
  if path.join("HEAD").is_file() && path.join("config").is_file() {
    let common_dir = resolve_common_dir(path)?;
    return Ok((path.to_path_buf(), common_dir, None));
  }

  let (discovered, _trust) = gix::discover::upwards(path).map_err(|e| {
    IxGitError::Git(format!(
      "discovering Git repository from {}: {e}",
      path.display()
    ))
  })?;
  let (git_dir, worktree_dir) =
    discovered.into_repository_and_work_tree_directories();
  let common_dir = resolve_common_dir(&git_dir)?;
  Ok((git_dir, common_dir, worktree_dir))
}

fn resolve_common_dir(git_dir: &Path) -> Result<PathBuf> {
  let commondir_file = git_dir.join("commondir");
  if commondir_file.is_file() {
    let rel = fs::read_to_string(&commondir_file)?;
    let rel = rel.trim();
    let p = Path::new(rel);
    return Ok(if p.is_absolute() { p.to_path_buf() } else { git_dir.join(p) });
  }
  Ok(git_dir.to_path_buf())
}
