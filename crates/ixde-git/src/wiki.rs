//! Headless Verso wiki per-page causal op logs (`refs/ix/wiki/<page-id>/ops`)
//! and deterministically materialized `refs/ix/wiki/head` snapshots encoded
//! strictly in canonical binary `E9 18` (`wikiPageOp`) wire bytes (**ZERO JSON**).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{TAG_WIKI_PAGE_OP, WireReader, WireWriter};

/// Prefix for all headless wiki refs.
pub const WIKI_REF_PREFIX: &str = "refs/ix/wiki/";
/// Suffix for per-page op-log refs.
pub const WIKI_OPS_SUFFIX: &str = "/ops";
/// Deterministically derived materialized wiki snapshot ref.
pub const WIKI_HEAD_REF: &str = "refs/ix/wiki/head";
/// Blob filename inside each wiki op commit (`E9 18` sub-kind `0x00`).
const WIKI_OP_BLOB: &str = "op.ixon";
/// Binary index filename inside `refs/ix/wiki/head` (`E9 18` sub-kind `0x01`, ZERO JSON!).
pub const WIKI_INDEX_FILE: &str = "index.ixon";

const WIKI_SUBKIND_OP: u8 = 0x00;
const WIKI_SUBKIND_INDEX: u8 = 0x01;

/// Validates a wiki page ID (`[a-z0-9][a-z0-9._-]*`, cannot equal `"head"`).
pub fn validate_page_id(page_id: &str) -> Result<()> {
  let err = |reason: &str| IxGitError::InvalidIdentifier {
    kind: "wiki page_id",
    value: page_id.to_owned(),
    reason: reason.to_owned(),
  };
  let mut bytes = page_id.bytes();
  let Some(first) = bytes.next() else {
    return Err(err("page_id cannot be empty"));
  };
  if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
    return Err(err("page_id must start with `[a-z0-9]`"));
  }
  for b in bytes {
    if !(b.is_ascii_lowercase()
      || b.is_ascii_digit()
      || matches!(b, b'.' | b'_' | b'-'))
    {
      return Err(err("page_id must match `[a-z0-9][a-z0-9._-]*`"));
    }
  }
  if page_id == "head" || page_id.ends_with(".lock") || page_id.contains("..") {
    return Err(err("reserved or unsafe page_id"));
  }
  Ok(())
}

/// Validates a relative wiki slug path (e.g., `"overview"` or `"design/retry"`).
pub fn validate_wiki_slug(slug: &str) -> Result<()> {
  let err = |reason: &str| IxGitError::InvalidIdentifier {
    kind: "wiki slug",
    value: slug.to_owned(),
    reason: reason.to_owned(),
  };
  if slug.is_empty() || slug.starts_with('/') || slug.ends_with('/') {
    return Err(err("slug must be a non-empty relative path"));
  }
  for seg in slug.split('/') {
    if seg.is_empty()
      || seg == "."
      || seg == ".."
      || !seg.bytes().all(|b| {
        b.is_ascii_lowercase()
          || b.is_ascii_digit()
          || matches!(b, b'-' | b'_' | b'.')
      })
    {
      return Err(err("invalid slug segment"));
    }
  }
  Ok(())
}

/// Full ref path `refs/ix/wiki/<page-id>/ops`.
pub fn wiki_page_ops_ref(page_id: &str) -> Result<String> {
  validate_page_id(page_id)?;
  Ok(format!("{WIKI_REF_PREFIX}{page_id}{WIKI_OPS_SUFFIX}"))
}

/// Action payload inside a [`WikiPageOp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WikiOpAction {
  /// Creates a page with initial title, Verso `.lean` source, and `ixon://`
  /// `64 B` `B2M16` citations.
  Create {
    title: String,
    verso_source: String,
    citations: Vec<Address>,
    labels: Vec<String>,
  },
  /// Updates scalar fields (LWW) and citations/labels.
  Edit {
    title: Option<String>,
    verso_source: Option<String>,
    add_citations: Vec<Address>,
    add_labels: Vec<String>,
    remove_labels: Vec<String>,
  },
  /// Marks the page archived (LWW).
  Archive,
}

/// One causal operation in `refs/ix/wiki/<page-id>/ops` (`E9 18`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WikiPageOp {
  pub page_id: String,
  pub slug: String,
  pub lamport_ts: u64,
  pub author: String,
  /// Causal parent op `64 B` `B2M16` addresses.
  pub parents: Vec<Address>,
  pub action: WikiOpAction,
}

impl WikiPageOp {
  /// Encodes this operation into canonical binary `E9 18` (`wikiPageOp`) bytes (ZERO JSON).
  pub fn encode_canonical(&self) -> Result<Vec<u8>> {
    validate_page_id(&self.page_id)?;
    validate_wiki_slug(&self.slug)?;
    let mut w = WireWriter::with_capacity(128);
    w.write_tag_header(TAG_WIKI_PAGE_OP, IxVersion::CURRENT);
    w.write_u8(WIKI_SUBKIND_OP);
    w.write_str(&self.page_id)?;
    w.write_str(&self.slug)?;
    w.write_u64_le(self.lamport_ts);
    w.write_str(&self.author)?;
    w.write_slice(&self.parents, |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    match &self.action {
      WikiOpAction::Create { title, verso_source, citations, labels } => {
        w.write_u8(0);
        w.write_str(title)?;
        w.write_str(verso_source)?;
        w.write_slice(citations, |w, a| {
          w.write_addr(a);
          Ok(())
        })?;
        w.write_slice(labels, |w, s| w.write_str(s))?;
      },
      WikiOpAction::Edit {
        title,
        verso_source,
        add_citations,
        add_labels,
        remove_labels,
      } => {
        w.write_u8(1);
        w.write_opt(title.as_ref(), |w, s| w.write_str(s))?;
        w.write_opt(verso_source.as_ref(), |w, s| w.write_str(s))?;
        w.write_slice(add_citations, |w, a| {
          w.write_addr(a);
          Ok(())
        })?;
        w.write_slice(add_labels, |w, s| w.write_str(s))?;
        w.write_slice(remove_labels, |w, s| w.write_str(s))?;
      },
      WikiOpAction::Archive => {
        w.write_u8(2);
      },
    }
    Ok(w.into_bytes())
  }

  /// Decodes a canonical binary `E9 18` `WikiPageOp` from `op.ixon` bytes.
  pub fn decode_canonical(bytes: &[u8]) -> Result<Self> {
    let mut r = WireReader::new(bytes);
    r.read_tag_header(TAG_WIKI_PAGE_OP)?;
    let sk = r.read_u8()?;
    if sk != WIKI_SUBKIND_OP {
      return Err(IxGitError::WireFormat {
        reason: format!("expected wiki op sub-kind 0x00, got {sk:#04x}"),
      });
    }
    let page_id = r.read_str()?;
    let slug = r.read_str()?;
    let lamport_ts = r.read_u64_le()?;
    let author = r.read_str()?;
    let parents = r.read_vec(WireReader::read_addr)?;
    let action = match r.read_u8()? {
      0 => WikiOpAction::Create {
        title: r.read_str()?,
        verso_source: r.read_str()?,
        citations: r.read_vec(WireReader::read_addr)?,
        labels: r.read_vec(WireReader::read_str)?,
      },
      1 => WikiOpAction::Edit {
        title: r.read_opt(WireReader::read_str)?,
        verso_source: r.read_opt(WireReader::read_str)?,
        add_citations: r.read_vec(WireReader::read_addr)?,
        add_labels: r.read_vec(WireReader::read_str)?,
        remove_labels: r.read_vec(WireReader::read_str)?,
      },
      2 => WikiOpAction::Archive,
      other => {
        return Err(IxGitError::WireFormat {
          reason: format!("unknown WikiOpAction discriminant {other}"),
        });
      },
    };
    r.finish()?;
    validate_page_id(&page_id)?;
    validate_wiki_slug(&slug)?;
    Ok(Self { page_id, slug, lamport_ts, author, parents, action })
  }

  /// Computes the `64 B` `B2M16` content address of this operation.
  pub fn op_hash(&self) -> Result<Address> {
    Ok(Address::hash(&self.encode_canonical()?))
  }
}

/// Deterministically folded state of a single Verso wiki page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedWikiPage {
  pub page_id: String,
  pub slug: String,
  pub title: String,
  pub verso_source: String,
  pub archived: bool,
  pub citations: BTreeSet<Address>,
  pub labels: BTreeSet<String>,
  pub op_count: usize,
}

/// Entry stored inside binary `index.ixon` at `refs/ix/wiki/head` (ZERO JSON).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WikiIndexEntry {
  pub page_id: String,
  pub slug: String,
  pub title: String,
  pub archived: bool,
  pub citations: BTreeSet<Address>,
  pub labels: BTreeSet<String>,
  pub op_count: usize,
}

/// Encodes a sorted `WikiIndexEntry` list into canonical binary `E9 18` (`sub-kind 0x01`) bytes.
pub fn encode_wiki_index(entries: &[WikiIndexEntry]) -> Result<Vec<u8>> {
  let mut w = WireWriter::with_capacity(entries.len() * 128 + 16);
  w.write_tag_header(TAG_WIKI_PAGE_OP, IxVersion::CURRENT);
  w.write_u8(WIKI_SUBKIND_INDEX);
  w.write_slice(entries, |w, e| {
    w.write_str(&e.page_id)?;
    w.write_str(&e.slug)?;
    w.write_str(&e.title)?;
    w.write_bool(e.archived);
    let cits: Vec<Address> = e.citations.iter().copied().collect();
    w.write_slice(&cits, |w, a| {
      w.write_addr(a);
      Ok(())
    })?;
    let lbls: Vec<&String> = e.labels.iter().collect();
    w.write_slice(&lbls, |w, s| w.write_str(s))?;
    w.write_u64_le(e.op_count as u64);
    Ok(())
  })?;
  Ok(w.into_bytes())
}

/// Decodes canonical binary `E9 18` (`sub-kind 0x01`) `index.ixon` bytes.
pub fn decode_wiki_index(bytes: &[u8]) -> Result<Vec<WikiIndexEntry>> {
  let mut r = WireReader::new(bytes);
  r.read_tag_header(TAG_WIKI_PAGE_OP)?;
  let sk = r.read_u8()?;
  if sk != WIKI_SUBKIND_INDEX {
    return Err(IxGitError::WireFormat {
      reason: format!("expected wiki index sub-kind 0x01, got {sk:#04x}"),
    });
  }
  let entries = r.read_vec(|r| {
    let page_id = r.read_str()?;
    let slug = r.read_str()?;
    let title = r.read_str()?;
    let archived = r.read_bool()?;
    let citations: BTreeSet<Address> =
      r.read_vec(WireReader::read_addr)?.into_iter().collect();
    let labels: BTreeSet<String> =
      r.read_vec(WireReader::read_str)?.into_iter().collect();
    let op_count =
      usize::try_from(r.read_u64_le()?).map_err(|_| IxGitError::WireFormat {
        reason: "wiki op_count exceeds usize".to_owned(),
      })?;
    Ok(WikiIndexEntry {
      page_id,
      slug,
      title,
      archived,
      citations,
      labels,
      op_count,
    })
  })?;
  r.finish()?;
  Ok(entries)
}

/// Materialized wiki snapshot read directly from `refs/ix/wiki/head` in Git ODB.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WikiHeadSnapshot {
  pub commit_oid: GitOid,
  pub tree_oid: GitOid,
  pub index: Vec<WikiIndexEntry>,
  pub pages: BTreeMap<String, String>,
}

/// Deterministically folds `(op_hash, WikiPageOp)` records independent of DAG merge order.
pub fn fold_wiki_ops(
  page_id: &str,
  ops: &BTreeMap<Address, WikiPageOp>,
) -> Result<MaterializedWikiPage> {
  if ops.is_empty() {
    return Err(IxGitError::CorruptRepository {
      reason: format!("wiki page `{page_id}` has zero operations"),
    });
  }
  let mut ordered: Vec<(&Address, &WikiPageOp)> = ops.iter().collect();
  ordered.sort_by(|(ha, oa), (hb, ob)| {
    (oa.lamport_ts, ha.as_bytes()).cmp(&(ob.lamport_ts, hb.as_bytes()))
  });

  let mut slug = String::new();
  let mut title = String::new();
  let mut verso_source = String::new();
  let mut archived = false;
  let mut citations = BTreeSet::new();
  let mut labels = BTreeSet::new();

  for (_hash, op) in &ordered {
    slug = op.slug.clone();
    match &op.action {
      WikiOpAction::Create {
        title: t,
        verso_source: src,
        citations: cits,
        labels: lbls,
      } => {
        title = t.clone();
        verso_source = src.clone();
        archived = false;
        for &c in cits {
          citations.insert(c);
        }
        for l in lbls {
          labels.insert(l.clone());
        }
      },
      WikiOpAction::Edit {
        title: t,
        verso_source: src,
        add_citations,
        add_labels,
        remove_labels,
      } => {
        if let Some(t) = t {
          title = t.clone();
        }
        if let Some(src) = src {
          verso_source = src.clone();
        }
        for &c in add_citations {
          citations.insert(c);
        }
        for l in add_labels {
          labels.insert(l.clone());
        }
        for l in remove_labels {
          labels.remove(l);
        }
      },
      WikiOpAction::Archive => {
        archived = true;
      },
    }
  }

  Ok(MaterializedWikiPage {
    page_id: page_id.to_owned(),
    slug,
    title,
    verso_source,
    archived,
    citations,
    labels,
    op_count: ordered.len(),
  })
}

impl IxGitRepo {
  /// Appends a binary `E9 18` [`WikiPageOp`] to `refs/ix/wiki/<page-id>/ops` via CAS.
  pub fn append_wiki_op(
    &self,
    page_id: &str,
    op: &WikiPageOp,
  ) -> Result<(GitOid, Address)> {
    let _guard = self.lock_maintenance_shared()?;
    if op.page_id != page_id {
      return Err(IxGitError::InvalidIdentifier {
        kind: "wiki page_id",
        value: op.page_id.clone(),
        reason: format!("op page_id does not match target `{page_id}`"),
      });
    }
    let ref_name = wiki_page_ops_ref(page_id)?;
    let encoded = op.encode_canonical()?;
    let op_hash = Address::hash(&encoded);

    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      WIKI_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;

    let tip = self.read_ref(&ref_name)?;
    let parents: Vec<GitOid> = tip.into_iter().collect();
    let commit_oid = self.write_commit(
      tree_oid,
      &parents,
      &format!("wiki({page_id}): op {}", op_hash.hex()),
    )?;
    self.cas_ref(&ref_name, tip, commit_oid)?;
    Ok((commit_oid, op_hash))
  }

  /// Writes a detached wiki op commit without advancing the ref.
  pub fn write_wiki_op_commit(
    &self,
    page_id: &str,
    parents: &[GitOid],
    op: &WikiPageOp,
  ) -> Result<(GitOid, Address)> {
    let _guard = self.lock_maintenance_shared()?;
    if op.page_id != page_id {
      return Err(IxGitError::InvalidIdentifier {
        kind: "wiki page_id",
        value: op.page_id.clone(),
        reason: format!("op page_id does not match target `{page_id}`"),
      });
    }
    validate_page_id(page_id)?;
    let encoded = op.encode_canonical()?;
    let op_hash = Address::hash(&encoded);
    let blob_oid = self.write_blob(&encoded)?;
    let mut tree = TreeMap::new();
    tree.insert(
      WIKI_OP_BLOB.as_bytes().to_vec(),
      (gix::objs::tree::EntryKind::Blob.into(), blob_oid),
    );
    let tree_oid = self.write_tree(&tree)?;
    let commit_oid = self.write_commit(
      tree_oid,
      parents,
      &format!("wiki({page_id}): op {}", op_hash.hex()),
    )?;
    Ok((commit_oid, op_hash))
  }

  /// Merges a divergent remote op tip into `refs/ix/wiki/<page-id>/ops`.
  pub fn merge_wiki_page_tip(
    &self,
    page_id: &str,
    remote_tip: GitOid,
  ) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = wiki_page_ops_ref(page_id)?;
    let local_tip = self.read_ref(&ref_name)?;
    match local_tip {
      None => {
        self.cas_ref(&ref_name, None, remote_tip)?;
        Ok(remote_tip)
      },
      Some(local) if local == remote_tip => Ok(local),
      Some(local) => {
        let empty_tree = self.write_tree(&TreeMap::new())?;
        let mut parents = vec![local, remote_tip];
        parents.sort();
        let merge_oid = self.write_deterministic_commit(
          empty_tree,
          &parents,
          &format!("wiki({page_id}): merge causal op DAG"),
        )?;
        self.cas_ref(&ref_name, Some(local), merge_oid)?;
        Ok(merge_oid)
      },
    }
  }

  /// Collects all unique [`WikiPageOp`] records reachable from `tip`.
  pub fn collect_wiki_ops_from(
    &self,
    tip: GitOid,
  ) -> Result<BTreeMap<Address, WikiPageOp>> {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut ops = BTreeMap::new();
    queue.push_back(tip);
    while let Some(oid) = queue.pop_front() {
      if !visited.insert(oid) {
        continue;
      }
      let commit = self.read_commit(oid)?;
      if let Some(bytes) =
        self.read_tree_path_blob(commit.tree, &[WIKI_OP_BLOB.as_bytes()])?
      {
        let hash = Address::hash(&bytes);
        let op = WikiPageOp::decode_canonical(&bytes)?;
        ops.insert(hash, op);
      }
      for parent in commit.parents {
        if !visited.contains(&parent) {
          queue.push_back(parent);
        }
      }
    }
    Ok(ops)
  }

  /// Deterministically folds `refs/ix/wiki/<page-id>/ops`.
  pub fn fold_wiki_page(
    &self,
    page_id: &str,
  ) -> Result<Option<MaterializedWikiPage>> {
    let _guard = self.lock_maintenance_shared()?;
    let ref_name = wiki_page_ops_ref(page_id)?;
    let Some(tip) = self.read_ref(&ref_name)? else {
      return Ok(None);
    };
    let ops = self.collect_wiki_ops_from(tip)?;
    fold_wiki_ops(page_id, &ops).map(Some)
  }

  /// Deterministically rebuilds `refs/ix/wiki/head` (`pages/<slug>.lean` + binary
  /// `index.ixon`, ZERO JSON!).
  pub fn rebuild_wiki_head(&self) -> Result<GitOid> {
    let _guard = self.lock_maintenance_shared()?;
    let refs = self.list_refs(WIKI_REF_PREFIX)?;
    let mut page_ids = Vec::new();
    for (ref_name, _oid) in refs {
      if let Some(rest) = ref_name.strip_prefix(WIKI_REF_PREFIX)
        && let Some(page_id) = rest.strip_suffix(WIKI_OPS_SUFFIX)
        && !page_id.contains('/')
      {
        page_ids.push(page_id.to_owned());
      }
    }
    page_ids.sort();

    let mut files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut index: Vec<WikiIndexEntry> = Vec::with_capacity(page_ids.len());

    for page_id in page_ids {
      let ref_name = wiki_page_ops_ref(&page_id)?;
      let Some(tip) = self.read_ref(&ref_name)? else {
        continue;
      };
      let ops = self.collect_wiki_ops_from(tip)?;
      let page = fold_wiki_ops(&page_id, &ops)?;
      let page_path = format!("pages/{}.lean", page.slug);
      if files.contains_key(&page_path) {
        return Err(IxGitError::CorruptRepository {
          reason: format!("duplicate wiki slug `{}` across pages", page.slug),
        });
      }
      files.insert(page_path, page.verso_source.into_bytes());
      index.push(WikiIndexEntry {
        page_id: page.page_id,
        slug: page.slug,
        title: page.title,
        archived: page.archived,
        citations: page.citations,
        labels: page.labels,
        op_count: page.op_count,
      });
    }

    index.sort_by(|a, b| a.page_id.cmp(&b.page_id));
    let index_bytes = encode_wiki_index(&index)?;
    files.insert(WIKI_INDEX_FILE.to_owned(), index_bytes);

    let root_tree = self.write_nested_files_tree(&files)?;
    let commit_oid = self.write_deterministic_commit(
      root_tree,
      &[],
      "wiki: deterministic materialized head snapshot",
    )?;
    let current = self.read_ref(WIKI_HEAD_REF)?;
    if current != Some(commit_oid) {
      self.cas_ref(WIKI_HEAD_REF, current, commit_oid)?;
    }
    Ok(commit_oid)
  }

  /// Reads the materialized wiki snapshot directly from `refs/ix/wiki/head`.
  pub fn read_wiki_head(&self) -> Result<Option<WikiHeadSnapshot>> {
    let _guard = self.lock_maintenance_shared()?;
    let Some(commit_oid) = self.read_ref(WIKI_HEAD_REF)? else {
      return Ok(None);
    };
    let commit = self.read_commit(commit_oid)?;
    let files = self.read_nested_files_tree(commit.tree)?;
    let index_bytes = files.get(WIKI_INDEX_FILE).ok_or_else(|| {
      IxGitError::CorruptRepository {
        reason: format!("refs/ix/wiki/head missing `{WIKI_INDEX_FILE}`"),
      }
    })?;
    let index = decode_wiki_index(index_bytes)?;

    let mut pages = BTreeMap::new();
    for (path, bytes) in files {
      if let Some(rest) = path.strip_prefix("pages/")
        && let Some(slug) = rest.strip_suffix(".lean")
      {
        let src = String::from_utf8(bytes).map_err(|e| {
          IxGitError::CorruptRepository {
            reason: format!("non-UTF-8 wiki page `{path}`: {e}"),
          }
        })?;
        pages.insert(slug.to_owned(), src);
      }
    }

    Ok(Some(WikiHeadSnapshot {
      commit_oid,
      tree_oid: commit.tree,
      index,
      pages,
    }))
  }
}
