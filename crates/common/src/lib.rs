//! Shared foundation types for the Ix toolkit.
//!
//! Provides content-addressed identifiers ([`Address`](address::Address)),
//! interned hierarchical names and scalar binder/constant metadata ([`env`]),
//! primitive constant addresses ([`prim_addrs::PrimAddrs`]), and shared host
//! allocator purging ([`release_host_memory`]).

pub mod address;
pub mod b2m16;
pub mod domain;
pub mod prim_addrs;
pub mod store;
pub mod version;

/// Best-effort host allocator purge at stage, shard, and partition boundaries
/// so released multi-gigabyte arenas return to the OS promptly instead of
/// ratcheting RSS across long runs.
///
/// On Linux glibc, serializes calls via a mutex, asks mimalloc (if linked in
/// the process and exposing `mi_collect`) to purge abandoned arenas via
/// `mi_collect(true)`, and calls `malloc_trim(0)` to return free glibc heap
/// pages. No-op on other targets.
pub fn release_host_memory() {
  #[cfg(all(target_os = "linux", target_env = "gnu"))]
  {
    use std::ffi::{c_char, c_void};
    use std::sync::{Mutex, PoisonError};

    unsafe extern "C" {
      fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
      fn malloc_trim(pad: usize) -> i32;
    }

    static TRIM_LOCK: Mutex<()> = Mutex::new(());
    let _guard = TRIM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);

    // RTLD_DEFAULT is NULL on glibc Linux. If the embedding binary links
    // mimalloc, ask it to purge abandoned arenas before trimming glibc heaps.
    let mi_collect =
      unsafe { dlsym(std::ptr::null_mut(), c"mi_collect".as_ptr()) };
    if !mi_collect.is_null() {
      // SAFETY: `mi_collect` has C signature `void mi_collect(bool force)`.
      let collect: unsafe extern "C" fn(bool) =
        unsafe { std::mem::transmute(mi_collect) };
      unsafe { collect(true) };
    }
    let _ = unsafe { malloc_trim(0) };
  }
}

/// Hierarchical names and scalar metadata shared across crates.
pub mod env {
  use std::hash::{Hash as StdHash, Hasher};
  use std::sync::Arc;

  use bignat::Nat;

  use crate::address::Address;

  /// Tag byte for [`NameData::Anonymous`].
  pub const NANON: u8 = 0x00;
  /// Tag byte for [`NameData::Str`].
  pub const NSTR: u8 = 0x01;
  /// Tag byte for [`NameData::Num`].
  pub const NNUM: u8 = 0x02;

  #[derive(PartialEq, Eq, Debug, Clone)]
  pub struct Name(pub Arc<NameData>);

  impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
      Some(self.cmp(other))
    }
  }

  impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
      self.get_hash().as_bytes().cmp(other.get_hash().as_bytes())
    }
  }

  /// A single component of a hierarchical name.
  #[derive(Debug, Clone, PartialEq, Eq)]
  pub enum NameComponent {
    Str(String),
    Num(Nat),
  }

  /// The underlying data for a [`Name`].
  ///
  /// Each variant carries its precomputed 64-byte `B2M16` [`Address`] as the last field.
  #[derive(PartialEq, Eq, Debug)]
  pub enum NameData {
    /// The root (empty) name.
    Anonymous(Address),
    /// A string component appended to a prefix name.
    Str(Name, String, Address),
    /// A numeric component appended to a prefix name.
    Num(Name, Nat, Address),
  }

  impl Name {
    /// Returns a reference to the inner [`NameData`].
    pub fn as_data(&self) -> &NameData {
      &self.0
    }

    /// Returns the precomputed 64-byte `B2M16` content address of this name.
    pub fn get_hash(&self) -> &Address {
      match self.0.as_ref() {
        NameData::Anonymous(h)
        | NameData::Str(.., h)
        | NameData::Num(.., h) => h,
      }
    }
    /// Constructs the anonymous (root) name.
    pub fn anon() -> Self {
      let hash = Address::hash(&[NANON]);
      Name(Arc::new(NameData::Anonymous(hash)))
    }

    /// Constructs a name by appending a string component to `pre`.
    pub fn str(pre: Name, s: String) -> Self {
      let mut buf = Vec::with_capacity(1 + Address::SIZE + s.len());
      buf.push(NSTR);
      buf.extend_from_slice(pre.get_hash().as_bytes());
      buf.extend_from_slice(s.as_bytes());
      let hash = Address::hash(&buf);
      Name(Arc::new(NameData::Str(pre, s, hash)))
    }

    /// Constructs a name by appending a numeric component to `pre`.
    pub fn num(pre: Name, n: Nat) -> Name {
      let le = n.to_le_bytes();
      let mut buf = Vec::with_capacity(1 + Address::SIZE + le.len());
      buf.push(NNUM);
      buf.extend_from_slice(pre.get_hash().as_bytes());
      buf.extend_from_slice(&le);
      let hash = Address::hash(&buf);
      Name(Arc::new(NameData::Num(pre, n, hash)))
    }

    /// Returns a dot-separated human-readable representation of this name.
    pub fn pretty(&self) -> String {
      let mut components = Vec::new();
      let mut current = self;

      loop {
        match current.as_data() {
          NameData::Anonymous(_) => break,
          NameData::Str(pre, s, _) => {
            components.push(s.as_str().to_owned());
            current = pre;
          },
          NameData::Num(pre, n, _) => {
            components.push(n.0.to_string());
            current = pre;
          },
        }
      }

      components.reverse();
      components.join(".")
    }
  }

  impl StdHash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
      self.get_hash().hash(state);
    }
  }

  impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      f.write_str(&self.pretty())
    }
  }

  /// Canonical key for cross-kernel displayed-name matching: Lean's
  /// `Name.toString` wraps non-identifier components in `«»`
  /// (`_private.….«0».…`, `Lean.Order.«term_⊑_»`) while [`Name::pretty`]
  /// renders them bare, so a fail-out file written by one side misses a
  /// string-keyed lookup on the other. Stripping the guillemets from BOTH
  /// the request and the candidate collapses the two renderings onto one
  /// key, at the cost of the same flattening ambiguity `pretty` already
  /// has. Mirrors `Ix.Cli.ConstsFile.normalizeName` on the Lean side.
  pub fn normalize_displayed_name(s: &str) -> String {
    if s.contains(['«', '»']) {
      s.chars().filter(|c| !matches!(c, '«' | '»')).collect()
    } else {
      s.to_string()
    }
  }

  /// How a binder parameter is supplied at call sites.
  #[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, StdHash, Default,
  )]
  pub enum BinderInfo {
    /// Explicit `(x : α)`.
    #[default]
    Default,
    /// Implicit `{x : α}`.
    Implicit,
    /// Strict-implicit `⦃x : α⦄`.
    StrictImplicit,
    /// Typeclass instance `[x : α]`.
    InstImplicit,
  }

  /// Hints that control how aggressively the kernel unfolds a definition.
  #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
  pub enum ReducibilityHints {
    /// Never unfold.
    #[default]
    Opaque,
    /// Always unfold (abbreviation).
    Abbrev,
    /// Unfold with the given priority height.
    Regular(u32),
  }

  /// Safety classification of a definition.
  #[derive(Debug, Clone, Copy, PartialEq, Eq, StdHash)]
  pub enum DefinitionSafety {
    /// Marked `unsafe`; no termination or totality guarantees.
    Unsafe,
    /// Fully safe and total.
    Safe,
    /// Partial definition; may not terminate on all inputs.
    Partial,
  }

  #[derive(Debug, Clone, Copy, PartialEq, Eq, StdHash)]
  pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
  }

  /// QuickCheck `Arbitrary` implementations for scalar environment types.
  #[cfg(any(test, feature = "quickcheck"))]
  pub mod arbitrary {
    use quickcheck::{Arbitrary, Gen};

    use super::*;

    const SHORT_ASCII: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_";

    pub(crate) fn arbitrary_ident(g: &mut Gen) -> String {
      let len = (usize::arbitrary(g) % 8) + 1;
      (0..len)
        .map(|_| {
          let idx = usize::arbitrary(g) % SHORT_ASCII.len();
          SHORT_ASCII[idx] as char
        })
        .collect()
    }

    impl Arbitrary for Name {
      fn arbitrary(g: &mut Gen) -> Self {
        let depth = usize::arbitrary(g) % 4;
        let mut name = Name::anon();
        for _ in 0..depth {
          if bool::arbitrary(g) {
            name = Name::str(name, arbitrary_ident(g));
          } else {
            name = Name::num(name, Nat::from(u64::arbitrary(g) % 100));
          }
        }
        name
      }
    }

    impl Arbitrary for BinderInfo {
      fn arbitrary(g: &mut Gen) -> Self {
        match u8::arbitrary(g) % 4 {
          0 => BinderInfo::Default,
          1 => BinderInfo::Implicit,
          2 => BinderInfo::StrictImplicit,
          _ => BinderInfo::InstImplicit,
        }
      }
    }

    impl Arbitrary for ReducibilityHints {
      fn arbitrary(g: &mut Gen) -> Self {
        match u8::arbitrary(g) % 3 {
          0 => ReducibilityHints::Opaque,
          1 => ReducibilityHints::Abbrev,
          _ => ReducibilityHints::Regular(u32::arbitrary(g) % 100),
        }
      }
    }

    impl Arbitrary for DefinitionSafety {
      fn arbitrary(g: &mut Gen) -> Self {
        match u8::arbitrary(g) % 3 {
          0 => DefinitionSafety::Unsafe,
          1 => DefinitionSafety::Safe,
          _ => DefinitionSafety::Partial,
        }
      }
    }

    impl Arbitrary for QuotKind {
      fn arbitrary(g: &mut Gen) -> Self {
        match u8::arbitrary(g) % 4 {
          0 => QuotKind::Type,
          1 => QuotKind::Ctor,
          2 => QuotKind::Lift,
          _ => QuotKind::Ind,
        }
      }
    }
  }

  #[cfg(test)]
  mod scalar_structure_tests {
    use rustc_hash::FxHashMap;

    use super::*;

    /// Name tables hash a name by its digest and confirm a hit with the
    /// derived `==`, which compares the components: two names that share a
    /// digest are two keys. The Lean compiler's tables are keyed the same way
    /// (`Ix.Compile.ExactKey.ExactName`, `Ix.nameCompareExact`).
    #[test]
    fn name_tables_keep_names_with_one_digest_apart() {
      let x = Name::str(Name::anon(), "x".into());
      let forged =
        Name(Arc::new(NameData::Str(Name::anon(), "y".into(), *x.get_hash())));
      assert_eq!(x.get_hash(), forged.get_hash());
      assert_ne!(x, forged);
      let mut table: FxHashMap<Name, u64> = FxHashMap::default();
      table.insert(x.clone(), 1);
      table.insert(forged.clone(), 2);
      assert_eq!(table.len(), 2);
      assert_eq!(table.get(&x), Some(&1));
      assert_eq!(table.get(&forged), Some(&2));
      let absent =
        Name(Arc::new(NameData::Str(Name::anon(), "z".into(), *x.get_hash())));
      assert!(!table.contains_key(&absent));
      // Valid neighbour: an equal name built separately is found.
      assert_eq!(table.get(&Name::str(Name::anon(), "x".into())), Some(&1));
    }

    #[test]
    fn release_host_memory_is_safe_under_concurrency() {
      std::thread::scope(|scope| {
        for _ in 0..4 {
          scope.spawn(|| {
            let scratch = vec![0u8; 64 * 1024];
            let _ = std::hint::black_box(&scratch);
            drop(scratch);
            crate::release_host_memory();
          });
        }
      });
    }
  }
}
