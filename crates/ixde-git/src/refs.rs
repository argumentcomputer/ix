//! Format-agnostic `RefStore` abstraction (`FilesRefStore` + `ReftableRefStore`)
//! supporting atomic multi-ref CAS on both SHA-256 and SHA-1 Git repositories.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{
  Child, ChildStderr, ChildStdin, ChildStdout, Command, Stdio,
};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use crate::error::{IxGitError, Result};
use crate::oid::{GitObjectFormat, GitOid};

/// Wait timeout when acquiring `gix::lock::File` on loose refs under contention.
const FILES_REF_LOCK_WAIT: Duration = Duration::from_millis(2_500);

/// Maximum retries if an external Git process holds `tables.list.lock` in a
/// `reftable` repository without changing expected ref targets.
const REFTABLE_LOCK_RETRIES: usize = 16;

/// Lock file in `.git/` serializing `ReftableRefStore` write transactions
/// across threads and `IxGitRepo` handles.
const REFTABLE_TX_LOCK: &str = "ix-reftable.lock";

/// Git reference storage backend format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefFormat {
  /// Traditional loose-file + `packed-refs` backend (`--ref-format=files`).
  Files,
  /// Git `reftable` backend (`--ref-format=reftable`, default for new IxDE 0.7 repos).
  Reftable,
}

impl RefFormat {
  /// CLI argument accepted by `git init --ref-format=<value>`.
  #[must_use]
  pub const fn as_git_arg(self) -> &'static str {
    match self {
      Self::Files => "files",
      Self::Reftable => "reftable",
    }
  }
}

/// A single compare-and-swap update inside an atomic [`RefStore::cas_batch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefUpdate {
  /// Full Git ref name (must start with `refs/`).
  pub ref_name: String,
  /// Expected current Git OID (`None` asserts the ref does not exist).
  pub expected_old: Option<GitOid>,
  /// New Git OID (`None` deletes the ref).
  pub new_oid: Option<GitOid>,
}

impl RefUpdate {
  /// Constructs a create-only update (`expected_old = None`).
  #[must_use]
  pub fn create(ref_name: impl Into<String>, new_oid: GitOid) -> Self {
    Self {
      ref_name: ref_name.into(),
      expected_old: None,
      new_oid: Some(new_oid),
    }
  }

  /// Constructs a compare-and-swap update (`expected_old -> new_oid`).
  #[must_use]
  pub fn update(
    ref_name: impl Into<String>,
    expected_old: Option<GitOid>,
    new_oid: GitOid,
  ) -> Self {
    Self { ref_name: ref_name.into(), expected_old, new_oid: Some(new_oid) }
  }

  /// Constructs a compare-and-delete update (`expected_old -> absent`).
  #[must_use]
  pub fn delete(ref_name: impl Into<String>, expected_old: GitOid) -> Self {
    Self {
      ref_name: ref_name.into(),
      expected_old: Some(expected_old),
      new_oid: None,
    }
  }
}

/// Validates a full Git ref name under `refs/`.
pub fn validate_ref_name(name: &str) -> Result<()> {
  let err = |reason: &str| IxGitError::InvalidRefName {
    ref_name: name.to_owned(),
    reason: reason.to_owned(),
  };
  if !name.starts_with("refs/") || name.len() <= "refs/".len() {
    return Err(err("ref name must start with `refs/` and be non-empty"));
  }
  if name.ends_with('/') || name.ends_with('.') || name.ends_with(".lock") {
    return Err(err("ref name cannot end with `/`, `.`, or `.lock`"));
  }
  if name.contains("//") || name.contains("..") || name.contains("@{") {
    return Err(err("ref name contains forbidden sequence (`//`, `..`, `@{`)"));
  }
  for comp in name.split('/') {
    if comp.is_empty()
      || comp.starts_with('.')
      || comp.ends_with('.')
      || comp.ends_with(".lock")
    {
      return Err(err("invalid ref path component"));
    }
  }
  for b in name.bytes() {
    if b <= 0x20
      || b == 0x7f
      || matches!(b, b'~' | b'^' | b':' | b'?' | b'*' | b'[' | b'\\')
    {
      return Err(err("ref name contains forbidden character"));
    }
  }
  Ok(())
}

/// Backend-neutral atomic CAS reference store for SHA-256 and SHA-1 Git repositories.
pub trait RefStore: Send + Sync {
  /// Returns the storage format of this backend.
  fn format(&self) -> RefFormat;

  /// Returns the repository's Git object hash format (`Sha256` or `Sha1`).
  fn object_format(&self) -> GitObjectFormat;

  /// Reads the direct OID target of `name`, or `None` if absent.
  fn read_ref(&self, name: &str) -> Result<Option<GitOid>>;

  /// Lists all refs whose full name starts with `prefix`, sorted lexically.
  fn list_refs(&self, prefix: &str) -> Result<Vec<(String, GitOid)>>;

  /// Atomically compares-and-swaps a single ref.
  fn cas_ref(
    &self,
    name: &str,
    expected: Option<GitOid>,
    new_oid: GitOid,
  ) -> Result<()> {
    self.cas_batch(&[RefUpdate::update(name, expected, new_oid)])
  }

  /// Atomically compares-and-swaps a batch of refs (all-or-nothing).
  fn cas_batch(&self, updates: &[RefUpdate]) -> Result<()>;
}

/// Pure-Rust `files` backend using `gix::lock::File` for lock-before-observe
/// atomic CAS updates across both SHA-256 and SHA-1 repositories.
#[derive(Debug)]
pub struct FilesRefStore {
  common_dir: PathBuf,
  object_format: GitObjectFormat,
}

impl FilesRefStore {
  #[must_use]
  pub fn new(common_dir: PathBuf, object_format: GitObjectFormat) -> Self {
    Self { common_dir, object_format }
  }

  fn check_oid_format(&self, oid: GitOid) -> Result<()> {
    if oid.format() != self.object_format {
      return Err(IxGitError::UnsupportedObjectFormat {
        found: oid.format().as_git_arg().to_owned(),
        hint: format!(
          "repository uses `{}` object format",
          self.object_format.as_git_arg()
        ),
      });
    }
    Ok(())
  }

  fn read_packed_refs(&self) -> Result<BTreeMap<String, GitOid>> {
    let packed_path = self.common_dir.join("packed-refs");
    let content = match fs::read_to_string(&packed_path) {
      Ok(s) => s,
      Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
        return Ok(BTreeMap::new());
      },
      Err(e) => return Err(e.into()),
    };
    let mut out = BTreeMap::new();
    for line in content.lines() {
      let trimmed = line.trim();
      if trimmed.is_empty()
        || trimmed.starts_with('#')
        || trimmed.starts_with('^')
      {
        continue;
      }
      if let Some((hex, ref_name)) = trimmed.split_once(' ')
        && let Ok(oid) = GitOid::from_hex_for_format(hex, self.object_format)
      {
        out.insert(ref_name.to_owned(), oid);
      }
    }
    Ok(out)
  }

  fn read_loose_ref_file(&self, name: &str) -> Result<Option<GitOid>> {
    let path = self.common_dir.join(name);
    let raw = match fs::read_to_string(&path) {
      Ok(s) => s,
      Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
      Err(e) if e.kind() == std::io::ErrorKind::IsADirectory => {
        return Ok(None);
      },
      Err(e) => return Err(e.into()),
    };
    let trimmed = raw.trim();
    if trimmed.starts_with("ref:") {
      return Err(IxGitError::CorruptRepository {
        reason: format!("expected direct ref at `{name}`, found symbolic ref"),
      });
    }
    let oid =
      GitOid::from_hex_for_format(trimmed, self.object_format).map_err(|e| {
        IxGitError::CorruptRepository {
          reason: format!("malformed ref content in `{name}`: {e}"),
        }
      })?;
    Ok(Some(oid))
  }

  fn collect_loose_refs(
    &self,
    dir: &Path,
    rel_prefix: &str,
    filter_prefix: &str,
    out: &mut BTreeMap<String, GitOid>,
  ) -> Result<()> {
    let entries = match fs::read_dir(dir) {
      Ok(rd) => rd,
      Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
      Err(e) => return Err(e.into()),
    };
    for entry in entries {
      let entry = entry?;
      let file_name = entry.file_name();
      let Some(name_str) = file_name.to_str() else {
        continue;
      };
      if name_str.ends_with(".lock") {
        continue;
      }
      let full_ref = if rel_prefix.is_empty() {
        name_str.to_owned()
      } else {
        format!("{rel_prefix}/{name_str}")
      };
      let file_type = entry.file_type()?;
      if file_type.is_dir() {
        let dir_prefix = format!("{full_ref}/");
        if filter_prefix.starts_with(&dir_prefix)
          || dir_prefix.starts_with(filter_prefix)
          || filter_prefix == full_ref
        {
          self.collect_loose_refs(
            &entry.path(),
            &full_ref,
            filter_prefix,
            out,
          )?;
        }
      } else if file_type.is_file() && full_ref.starts_with(filter_prefix) {
        let raw = match fs::read_to_string(entry.path()) {
          Ok(s) => s,
          Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
          Err(e) => return Err(e.into()),
        };
        let trimmed = raw.trim();
        if !trimmed.starts_with("ref:")
          && let Ok(oid) =
            GitOid::from_hex_for_format(trimmed, self.object_format)
        {
          out.insert(full_ref, oid);
        }
      }
    }
    Ok(())
  }
}

impl RefStore for FilesRefStore {
  fn format(&self) -> RefFormat {
    RefFormat::Files
  }

  fn object_format(&self) -> GitObjectFormat {
    self.object_format
  }

  fn read_ref(&self, name: &str) -> Result<Option<GitOid>> {
    validate_ref_name(name)?;
    if let Some(oid) = self.read_loose_ref_file(name)? {
      return Ok(Some(oid));
    }
    let packed = self.read_packed_refs()?;
    Ok(packed.get(name).copied())
  }

  fn list_refs(&self, prefix: &str) -> Result<Vec<(String, GitOid)>> {
    let mut map = BTreeMap::new();
    for (k, v) in self.read_packed_refs()? {
      if k.starts_with(prefix) {
        map.insert(k, v);
      }
    }
    let refs_root = self.common_dir.join("refs");
    self.collect_loose_refs(&refs_root, "refs", prefix, &mut map)?;
    Ok(map.into_iter().collect())
  }

  fn cas_batch(&self, updates: &[RefUpdate]) -> Result<()> {
    if updates.is_empty() {
      return Ok(());
    }
    let mut seen = BTreeSet::new();
    let mut sorted: Vec<&RefUpdate> = Vec::with_capacity(updates.len());
    for upd in updates {
      validate_ref_name(&upd.ref_name)?;
      if let Some(old) = upd.expected_old {
        self.check_oid_format(old)?;
      }
      if let Some(new_oid) = upd.new_oid {
        self.check_oid_format(new_oid)?;
      }
      if !seen.insert(upd.ref_name.as_str()) {
        return Err(IxGitError::InvalidRefName {
          ref_name: upd.ref_name.clone(),
          reason: "duplicate ref in atomic CAS batch".to_owned(),
        });
      }
      sorted.push(upd);
    }
    sorted.sort_by(|a, b| a.ref_name.cmp(&b.ref_name));

    let mut locks: Vec<(&RefUpdate, PathBuf, gix::lock::File)> =
      Vec::with_capacity(sorted.len());
    let mut has_delete = false;
    for upd in sorted {
      if upd.new_oid.is_none() {
        has_delete = true;
      }
      let ref_path = self.common_dir.join(&upd.ref_name);
      if let Some(parent) = ref_path.parent() {
        fs::create_dir_all(parent)?;
      }
      let lock = gix::lock::File::acquire_to_update_resource(
        &ref_path,
        gix::lock::acquire::Fail::AfterDurationWithBackoff(FILES_REF_LOCK_WAIT),
        Some(self.common_dir.clone()),
      )
      .map_err(|e| {
        IxGitError::Git(format!("failed to lock ref `{}`: {e}", upd.ref_name))
      })?;
      locks.push((upd, ref_path, lock));
    }

    let packed_lock = if has_delete {
      let packed_path = self.common_dir.join("packed-refs");
      if packed_path.exists() {
        Some(
          gix::lock::File::acquire_to_update_resource(
            &packed_path,
            gix::lock::acquire::Fail::AfterDurationWithBackoff(
              FILES_REF_LOCK_WAIT,
            ),
            Some(self.common_dir.clone()),
          )
          .map_err(|e| {
            IxGitError::Git(format!("failed to lock packed-refs: {e}"))
          })?,
        )
      } else {
        None
      }
    } else {
      None
    };

    let packed = self.read_packed_refs()?;
    for (upd, _, _) in &locks {
      let actual = match self.read_loose_ref_file(&upd.ref_name)? {
        Some(oid) => Some(oid),
        None => packed.get(&upd.ref_name).copied(),
      };
      if actual != upd.expected_old {
        return Err(IxGitError::RefConflict {
          ref_name: upd.ref_name.clone(),
          expected: upd.expected_old,
          actual,
        });
      }
    }

    if let Some(mut plock) = packed_lock {
      let deleted_names: BTreeSet<&str> = locks
        .iter()
        .filter(|(u, _, _)| u.new_oid.is_none())
        .map(|(u, _, _)| u.ref_name.as_str())
        .collect();
      if deleted_names.iter().any(|n| packed.contains_key(*n)) {
        let mut content =
          String::from("# pack-refs with: peeled fully-peeled sorted \n");
        for (name, oid) in &packed {
          if !deleted_names.contains(name.as_str()) {
            content.push_str(&oid.to_hex());
            content.push(' ');
            content.push_str(name);
            content.push('\n');
          }
        }
        plock.write_all(content.as_bytes())?;
        plock
          .commit()
          .map_err(|e| IxGitError::Git(format!("commit packed-refs: {e}")))?;
      }
    }

    for (upd, ref_path, mut lock) in locks {
      if let Some(new_oid) = upd.new_oid {
        writeln!(lock, "{new_oid}")?;
        lock.commit().map_err(|e| {
          IxGitError::Git(format!(
            "failed to commit ref `{}`: {e}",
            upd.ref_name
          ))
        })?;
      } else {
        match fs::remove_file(&ref_path) {
          Ok(()) => {},
          Err(e) if e.kind() == std::io::ErrorKind::NotFound => {},
          Err(e) => return Err(e.into()),
        }
        drop(lock);
      }
    }
    Ok(())
  }
}

/// Persistent `git update-ref --stdin` subprocess driving atomic multi-ref CAS
/// transactions on `reftable` repositories.
struct UpdateRefWorker {
  child: Child,
  stdin: Option<BufWriter<ChildStdin>>,
  stdout: BufReader<ChildStdout>,
  stderr: ChildStderr,
  object_format: GitObjectFormat,
}

impl UpdateRefWorker {
  fn spawn(common_dir: &Path, object_format: GitObjectFormat) -> Result<Self> {
    let mut child = Command::new("git")
      .arg("--git-dir")
      .arg(common_dir)
      .arg("-c")
      .arg("core.filesRefLockTimeout=5000")
      .arg("update-ref")
      .arg("--stdin")
      .stdin(Stdio::piped())
      .stdout(Stdio::piped())
      .stderr(Stdio::piped())
      .spawn()
      .map_err(|e| {
        IxGitError::Git(format!("spawning `git update-ref --stdin`: {e}"))
      })?;
    let stdin = child.stdin.take().ok_or_else(|| {
      IxGitError::Git("`git update-ref --stdin` missing stdin pipe".to_owned())
    })?;
    let stdout = child.stdout.take().ok_or_else(|| {
      IxGitError::Git("`git update-ref --stdin` missing stdout pipe".to_owned())
    })?;
    let stderr = child.stderr.take().ok_or_else(|| {
      IxGitError::Git("`git update-ref --stdin` missing stderr pipe".to_owned())
    })?;
    Ok(Self {
      child,
      stdin: Some(BufWriter::new(stdin)),
      stdout: BufReader::new(stdout),
      stderr,
      object_format,
    })
  }

  fn expect_ack(&mut self, expected: &str) -> std::result::Result<(), String> {
    let mut line = String::new();
    match self.stdout.read_line(&mut line) {
      Ok(0) => Err("unexpected EOF from `git update-ref --stdin`".to_owned()),
      Ok(_) => {
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed == expected {
          Ok(())
        } else {
          Err(format!(
            "expected `{expected}` from `git update-ref --stdin`, got `{trimmed}`"
          ))
        }
      },
      Err(e) => {
        Err(format!("reading stdout from `git update-ref --stdin`: {e}"))
      },
    }
  }

  fn run_tx(
    &mut self,
    updates: &[RefUpdate],
  ) -> std::result::Result<(), String> {
    let zero_oid = GitOid::zero(self.object_format);
    {
      let stdin = self.stdin.as_mut().ok_or("worker stdin closed")?;
      writeln!(stdin, "start").map_err(|e| e.to_string())?;
      stdin.flush().map_err(|e| e.to_string())?;
    }
    self.expect_ack("start: ok")?;

    {
      let stdin = self.stdin.as_mut().ok_or("worker stdin closed")?;
      for upd in updates {
        let old_hex = upd.expected_old.unwrap_or(zero_oid).to_hex();
        match upd.new_oid {
          Some(new_oid) => {
            writeln!(
              stdin,
              "update {} {} {}",
              upd.ref_name,
              new_oid.to_hex(),
              old_hex
            )
            .map_err(|e| e.to_string())?;
          },
          None => {
            if upd.expected_old.is_some() {
              writeln!(stdin, "delete {} {}", upd.ref_name, old_hex)
                .map_err(|e| e.to_string())?;
            } else {
              writeln!(stdin, "verify {} {}", upd.ref_name, old_hex)
                .map_err(|e| e.to_string())?;
            }
          },
        }
      }
      writeln!(stdin, "prepare").map_err(|e| e.to_string())?;
      stdin.flush().map_err(|e| e.to_string())?;
    }
    self.expect_ack("prepare: ok")?;

    {
      let stdin = self.stdin.as_mut().ok_or("worker stdin closed")?;
      writeln!(stdin, "commit").map_err(|e| e.to_string())?;
      stdin.flush().map_err(|e| e.to_string())?;
    }
    self.expect_ack("commit: ok")?;
    Ok(())
  }

  fn finish_and_read_stderr(mut self) -> String {
    drop(self.stdin.take());
    let mut err_buf = String::new();
    let _ = self.stderr.read_to_string(&mut err_buf);
    let _ = self.child.wait();
    err_buf.trim().to_owned()
  }
}

impl Drop for UpdateRefWorker {
  fn drop(&mut self) {
    if let Some(mut stdin) = self.stdin.take() {
      let _ = stdin.flush();
    }
    let _ = self.child.kill();
    let _ = self.child.wait();
  }
}

/// `ReftableRefStore` routing ref lookups and atomic multi-ref CAS through a
/// persistent `git update-ref --stdin` (`start`/`update`/`prepare`/`commit`)
/// handle while keeping all ODB I/O pure-Rust `gix`.
pub struct ReftableRefStore {
  common_dir: PathBuf,
  object_format: GitObjectFormat,
  worker: Mutex<Option<UpdateRefWorker>>,
}

impl std::fmt::Debug for ReftableRefStore {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("ReftableRefStore")
      .field("common_dir", &self.common_dir)
      .field("object_format", &self.object_format)
      .finish_non_exhaustive()
  }
}

impl ReftableRefStore {
  #[must_use]
  pub fn new(common_dir: PathBuf, object_format: GitObjectFormat) -> Self {
    Self { common_dir, object_format, worker: Mutex::new(None) }
  }

  fn acquire_tx_lock(&self) -> Result<File> {
    let lock_path = self.common_dir.join(REFTABLE_TX_LOCK);
    let file = OpenOptions::new()
      .create(true)
      .truncate(false)
      .read(true)
      .write(true)
      .open(&lock_path)?;
    file.lock()?;
    Ok(file)
  }

  fn run_for_each_ref(&self, prefix: &str) -> Result<Vec<(String, GitOid)>> {
    let mut cmd = Command::new("git");
    cmd
      .arg("--git-dir")
      .arg(&self.common_dir)
      .arg("for-each-ref")
      .arg("--format=%(refname) %(objectname)");
    if !prefix.is_empty() {
      let pattern = prefix.trim_end_matches('/');
      if !pattern.is_empty() {
        cmd.arg(pattern);
      }
    }
    let output = cmd.output().map_err(|e| {
      IxGitError::Git(format!("executing `git for-each-ref`: {e}"))
    })?;
    if !output.status.success() {
      let stderr = String::from_utf8_lossy(&output.stderr);
      return Err(IxGitError::Git(format!(
        "`git for-each-ref` failed: {}",
        stderr.trim()
      )));
    }
    let stdout = String::from_utf8(output.stdout).map_err(|e| {
      IxGitError::CorruptRepository {
        reason: format!("non-UTF-8 ref name in `git for-each-ref`: {e}"),
      }
    })?;
    let mut out = Vec::new();
    for line in stdout.lines() {
      if line.is_empty() {
        continue;
      }
      let Some((ref_name, hex)) = line.split_once(' ') else {
        continue;
      };
      if ref_name.starts_with(prefix) {
        let oid = GitOid::from_hex_for_format(hex, self.object_format)?;
        out.push((ref_name.to_owned(), oid));
      }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
  }
}

impl RefStore for ReftableRefStore {
  fn format(&self) -> RefFormat {
    RefFormat::Reftable
  }

  fn object_format(&self) -> GitObjectFormat {
    self.object_format
  }

  fn read_ref(&self, name: &str) -> Result<Option<GitOid>> {
    validate_ref_name(name)?;
    let refs = self.run_for_each_ref(name)?;
    Ok(refs.into_iter().find(|(r, _)| r == name).map(|(_, oid)| oid))
  }

  fn list_refs(&self, prefix: &str) -> Result<Vec<(String, GitOid)>> {
    self.run_for_each_ref(prefix)
  }

  fn cas_batch(&self, updates: &[RefUpdate]) -> Result<()> {
    if updates.is_empty() {
      return Ok(());
    }
    let mut seen = BTreeSet::new();
    for upd in updates {
      validate_ref_name(&upd.ref_name)?;
      if let Some(old) = upd.expected_old
        && old.format() != self.object_format
      {
        return Err(IxGitError::UnsupportedObjectFormat {
          found: old.format().as_git_arg().to_owned(),
          hint: format!(
            "repository uses `{}` object format",
            self.object_format.as_git_arg()
          ),
        });
      }
      if let Some(new_oid) = upd.new_oid
        && new_oid.format() != self.object_format
      {
        return Err(IxGitError::UnsupportedObjectFormat {
          found: new_oid.format().as_git_arg().to_owned(),
          hint: format!(
            "repository uses `{}` object format",
            self.object_format.as_git_arg()
          ),
        });
      }
      if !seen.insert(upd.ref_name.as_str()) {
        return Err(IxGitError::InvalidRefName {
          ref_name: upd.ref_name.clone(),
          reason: "duplicate ref in atomic CAS batch".to_owned(),
        });
      }
    }

    for attempt in 0..REFTABLE_LOCK_RETRIES {
      let _tx_lock = self.acquire_tx_lock()?;
      let mut guard = self.worker.lock().map_err(|e| {
        IxGitError::Git(format!("reftable worker lock poisoned: {e}"))
      })?;
      if guard.is_none() {
        *guard =
          Some(UpdateRefWorker::spawn(&self.common_dir, self.object_format)?);
      }
      let result = guard.as_mut().expect("worker initialized").run_tx(updates);
      match result {
        Ok(()) => return Ok(()),
        Err(proto_err) => {
          let stderr = guard
            .take()
            .map(UpdateRefWorker::finish_and_read_stderr)
            .unwrap_or_default();
          drop(guard);
          drop(_tx_lock);

          for upd in updates {
            let actual = self.read_ref(&upd.ref_name)?;
            if actual != upd.expected_old {
              return Err(IxGitError::RefConflict {
                ref_name: upd.ref_name.clone(),
                expected: upd.expected_old,
                actual,
              });
            }
          }

          let transient_lock = stderr.contains("Unable to create")
            || stderr.contains(".lock")
            || stderr.contains("tables.list");
          if transient_lock && attempt + 1 < REFTABLE_LOCK_RETRIES {
            std::thread::sleep(Duration::from_millis(5 * (attempt as u64 + 1)));
            continue;
          }

          let detail = if stderr.is_empty() { proto_err } else { stderr };
          return Err(IxGitError::Git(format!(
            "`git update-ref --stdin` transaction failed: {detail}"
          )));
        },
      }
    }
    Err(IxGitError::Contention { attempts: REFTABLE_LOCK_RETRIES })
  }
}

/// Detects both `(GitObjectFormat, RefFormat)` directly from `<common_dir>/config`.
/// Accepts BOTH `sha256` (default for new IxDE 0.7 repos) and `sha1` (existing repos).
pub(crate) fn inspect_repo_config(
  common_dir: &Path,
) -> Result<(GitObjectFormat, RefFormat)> {
  let config_path = common_dir.join("config");
  let raw = fs::read_to_string(&config_path)?;

  let mut section = String::new();
  let mut format_version: u32 = 0;
  let mut object_format: Option<String> = None;
  let mut ref_storage: Option<String> = None;

  for line in raw.lines() {
    let trimmed = line.trim();
    if trimmed.is_empty()
      || trimmed.starts_with('#')
      || trimmed.starts_with(';')
    {
      continue;
    }
    if trimmed.starts_with('[')
      && let Some(end) = trimmed.find(']')
    {
      section = trimmed[1..end].trim().to_ascii_lowercase();
      continue;
    }
    if let Some((k, v)) = trimmed.split_once('=') {
      let key = k.trim().to_ascii_lowercase();
      let val = v
        .split(['#', ';'])
        .next()
        .unwrap_or("")
        .trim()
        .trim_matches('"')
        .to_ascii_lowercase();
      if section == "core" && key == "repositoryformatversion" {
        if let Ok(parsed) = val.parse::<u32>() {
          format_version = parsed;
        }
      } else if section == "extensions" && key == "objectformat" {
        object_format = Some(val);
      } else if section == "extensions" && key == "refstorage" {
        ref_storage = Some(val);
      }
    }
  }

  let effective_obj_fmt = if format_version >= 1 {
    object_format.as_deref().unwrap_or("sha1")
  } else {
    "sha1"
  };

  let obj_fmt = match effective_obj_fmt {
    "sha256" => GitObjectFormat::Sha256,
    "sha1" => GitObjectFormat::Sha1,
    other => {
      return Err(IxGitError::UnsupportedObjectFormat {
        found: other.to_owned(),
        hint: "expected Git object format `sha256` or `sha1`".to_owned(),
      });
    },
  };

  let ref_fmt = match ref_storage.as_deref() {
    Some("reftable") => RefFormat::Reftable,
    None | Some("files") => RefFormat::Files,
    Some(other) => {
      return Err(IxGitError::Git(format!(
        "unsupported Git refStorage extension `{other}`"
      )));
    },
  };

  Ok((obj_fmt, ref_fmt))
}

/// Builds the appropriate [`RefStore`] implementation for detected `(object_format, ref_format)`.
#[must_use]
pub(crate) fn make_ref_store(
  common_dir: PathBuf,
  object_format: GitObjectFormat,
  ref_format: RefFormat,
) -> Arc<dyn RefStore> {
  match ref_format {
    RefFormat::Files => Arc::new(FilesRefStore::new(common_dir, object_format)),
    RefFormat::Reftable => {
      Arc::new(ReftableRefStore::new(common_dir, object_format))
    },
  }
}
