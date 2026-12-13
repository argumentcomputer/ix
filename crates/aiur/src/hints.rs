//! Host advice has a static channel and constant input/output types. Preparation
//! resolves channel names once; execution calls the bound closure at each site.
use crate::bytecode::{CheckedProgram, Instruction, Layout, Program, Type};
use crate::field::{FieldBackend, PrimeField};
use crate::host::{self, DirectHintKind, HintBinder, RegisterHint};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;

/// Data-only advice with `u64` field values. `HintChannels` accepts the native
/// element type when keys or answers require a larger field representation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HintEntry {
  #[serde(default)]
  pub channel: String,
  pub r#type: Type,
  pub key_type: Type,
  pub key: Vec<u64>,
  pub output: Vec<u64>,
}

/// Flat encodings of constants, with their nominal types fixed at registration.
/// The output buffer has the declared width and starts zeroed. The runtime
/// validates every returned word, enum tag and padding slot before consuming it.
/// Closures may capture configuration; no addresses or VM internals are exposed.
/// Providers must return the same answer for the same key throughout execution
/// and trace generation, independently of call order and concurrent invocations.
/// Trace generation calls the provider again instead of retaining its answers.
/// Rust's `Fn + Send + Sync` bounds do not enforce this repeatability contract.
pub type HintFunction<F = u64> =
  dyn Fn(&[F], &mut [F]) -> Result<(), String> + Send + Sync;

/// Backing immutable arena slices for unobserved stream read hints
/// (`ixvm.io.read`, `stark.io.read{1,8,64}`, `kzg.io.read{1,4}`), enabling
/// direct inline slice reads inside the native executor runtime without
/// copying payload storage.
#[cfg_attr(not(feature = "native"), allow(dead_code))]
pub(crate) enum DirectReadArenas<F> {
  Advice(Arc<[crate::library::advice::Arena<F>]>),
  Values(Arc<Vec<Vec<F>>>),
}

impl<F> Clone for DirectReadArenas<F> {
  fn clone(&self) -> Self {
    match self {
      Self::Advice(arenas) => Self::Advice(Arc::clone(arenas)),
      Self::Values(values) => Self::Values(Arc::clone(values)),
    }
  }
}

#[cfg(feature = "native")]
impl<F: Copy> DirectReadArenas<F> {
  pub(crate) fn ptr_eq(&self, other: &Self) -> bool {
    match (self, other) {
      (Self::Advice(a), Self::Advice(b)) => Arc::ptr_eq(a, b),
      (Self::Values(a), Self::Values(b)) => Arc::ptr_eq(a, b),
      _ => false,
    }
  }

  #[inline(always)]
  pub(crate) fn read<B: FieldBackend<Element = F>, const N: usize>(
    &self,
    field: B,
    channel: usize,
    offset: usize,
  ) -> Option<[F; N]> {
    match self {
      Self::Advice(arenas) => arenas.get(channel)?.read(field, offset),
      Self::Values(values) => {
        let end = offset.checked_add(N)?;
        let row = values.get(channel)?.get(offset..end)?;
        Some(std::array::from_fn(|i| row[i]))
      },
    }
  }
}

struct Channel<F> {
  key_type: Type,
  output_type: Type,
  function: Arc<HintFunction<F>>,
  fixed: Option<(usize, usize, Arc<HintBinder<F>>)>,
  direct: Option<DirectHintKind>,
  arenas: Option<Arc<dyn DeviceArenas>>,
  direct_read: Option<DirectReadArenas<F>>,
}

/// One arena of [`DeviceArenas`], as canonical words or as bytes (each the
/// word of its value).
pub enum ArenaData<'a> {
  Bytes(&'a [u8]),
  Words(std::borrow::Cow<'a, [u64]>),
}

impl ArenaData<'_> {
  pub fn len(&self) -> usize {
    match self {
      Self::Bytes(bytes) => bytes.len(),
      Self::Words(words) => words.len(),
    }
  }

  pub fn is_empty(&self) -> bool {
    self.len() == 0
  }

  /// Bytes a copy of this arena occupies.
  pub fn bytes(&self) -> usize {
    match self {
      Self::Bytes(bytes) => bytes.len(),
      Self::Words(words) => words.len() * 8,
    }
  }
}

/// The data of a read channel in a form a device can evaluate it from:
/// numbered arenas of values. Binding it to a channel asserts that the
/// channel's provider answers key `[arena, offset]` with output width `n` by
/// the `n` values of that arena from `offset`, and fails exactly when they
/// are not all present (an arena past [`Self::arenas`]'s end is empty).
pub trait DeviceArenas: Send + Sync {
  /// The arenas, by number.
  fn arenas(&self) -> Vec<ArenaData<'_>>;
  /// Identifies the data: channels bound to one source report the same
  /// address.
  fn identity(&self) -> *const ();
}

/// Host-defined code providers. Names are resolved only by `prepare_hint_channels`.
/// Data-only channels remain available through `HintEntry`.
pub struct HintChannels<F = u64> {
  channels: HashMap<String, Channel<F>>,
}
impl<F> Default for HintChannels<F> {
  fn default() -> Self {
    Self { channels: HashMap::new() }
  }
}
impl<F> HintChannels<F> {
  pub fn new() -> Self {
    Self::default()
  }

  #[cfg(test)]
  pub(crate) fn function(&self, name: &str) -> Option<Arc<HintFunction<F>>> {
    self.channels.get(name).map(|c| c.function.clone())
  }

  pub fn insert(
    &mut self,
    name: impl Into<String>,
    key_type: Type,
    output_type: Type,
    function: impl Fn(&[F], &mut [F]) -> Result<(), String> + Send + Sync + 'static,
  ) -> Result<(), String> {
    let name = name.into();
    if self.channels.contains_key(&name) {
      return Err(format!("duplicate hint channel {name:?}"));
    }
    self.channels.insert(
      name,
      Channel {
        key_type,
        output_type,
        function: Arc::new(function),
        fixed: None,
        direct: None,
        arenas: None,
        direct_read: None,
      },
    );
    Ok(())
  }

  /// Declares that channel `name`, already inserted, reads `arenas` as
  /// [`DeviceArenas`] describes, so a device can evaluate it.
  pub fn set_device_arenas(
    &mut self,
    name: &str,
    arenas: Arc<dyn DeviceArenas>,
  ) -> Result<(), String> {
    let channel = self
      .channels
      .get_mut(name)
      .ok_or_else(|| format!("unknown hint channel {name:?}"))?;
    channel.arenas = Some(arenas);
    Ok(())
  }

  /// Attaches backing immutable arenas for an unobserved host stream-read
  /// channel so generated native executors can inline reads directly.
  pub(crate) fn set_direct_read_arenas(
    &mut self,
    name: &str,
    arenas: DirectReadArenas<F>,
  ) -> Result<(), String> {
    let channel = self
      .channels
      .get_mut(name)
      .ok_or_else(|| format!("unknown hint channel {name:?}"))?;
    channel.direct_read = Some(arenas);
    Ok(())
  }

  /// Fixed-width counterpart of `insert`. The complete register handler is
  /// specialized around this concrete closure before its type is erased.
  /// The nominal types are still checked, and output canonicality/tag checks
  /// are retained. All outputs must be returned, rather than partially filled.
  pub fn insert_fixed<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    key_type: Type,
    output_type: Type,
    function: impl Fn([F; INPUTS]) -> Result<[F; OUTPUTS], String>
    + Send
    + Sync
    + 'static,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    self.insert_fixed_inner(name, key_type, output_type, function, None)
  }

  pub(crate) fn insert_direct_fixed<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    key_type: Type,
    output_type: Type,
    direct: DirectHintKind,
    function: impl Fn([F; INPUTS]) -> Result<[F; OUTPUTS], String>
    + Send
    + Sync
    + 'static,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    self.insert_fixed_inner(name, key_type, output_type, function, Some(direct))
  }

  fn insert_fixed_inner<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    key_type: Type,
    output_type: Type,
    function: impl Fn([F; INPUTS]) -> Result<[F; OUTPUTS], String>
    + Send
    + Sync
    + 'static,
    direct: Option<DirectHintKind>,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    let name = name.into();
    if self.channels.contains_key(&name) {
      return Err(format!("duplicate hint channel {name:?}"));
    }
    let function = Arc::new(function);
    let binder = host::hint_binder(function.clone());
    self.channels.insert(
      name,
      Channel {
        key_type,
        output_type,
        function: Arc::new(move |key, output| {
          let input = key.try_into().ok().ok_or("hint input width mismatch")?;
          output.copy_from_slice(&function(input)?);
          Ok(())
        }),
        fixed: Some((INPUTS, OUTPUTS, binder)),
        direct,
        arenas: None,
        direct_read: None,
      },
    );
    Ok(())
  }
}

pub(crate) struct HintSite<F = u64> {
  pub(crate) function: Arc<HintFunction<F>>,
  // Data answers have already passed validation; code answers have not.
  pub(crate) output_layout: Option<Layout>,
  pub(crate) registers: Option<Arc<RegisterHint<F>>>,
  pub(crate) direct: Option<DirectHintKind>,
  /// The provider's data, when a device can evaluate it.
  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  pub(crate) arenas: Option<Arc<dyn DeviceArenas>>,
  /// Backing arenas for unobserved direct stream reads in native execution.
  #[cfg_attr(not(feature = "native"), allow(dead_code))]
  pub(crate) direct_read: Option<DirectReadArenas<F>>,
}

impl<F: Copy> HintSite<F> {
  #[inline]
  pub(crate) fn evaluate<B: FieldBackend<Element = F>>(
    &self,
    key: &[F],
    output: &mut [F],
    field: B,
  ) -> Result<(), String> {
    if let Some(direct) = self.direct {
      return direct.eval_slice(field, key, output);
    }
    output.fill(field.zero());
    (self.function)(key, output)?;
    if let Some(layout) = &self.output_layout {
      layout.validate(output, field)?;
    }
    Ok(())
  }
}

/// Shared once per prepared session, including the immutable data captured by
/// data-backed providers. Records keep this alive for later or parallel replay.
pub(crate) struct BoundHints<F, W = u64> {
  pub(crate) program: Arc<Program<W>>,
  pub(crate) sites: Vec<Vec<Option<HintSite<F>>>>,
}

impl<F, W> std::fmt::Debug for BoundHints<F, W> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("BoundHints")
      .field("functions", &self.sites.len())
      .finish_non_exhaustive()
  }
}

/// Providers bound to bytecode sites. Reusing this object does not reuse query
/// caches or ROM pointers. It owns the closures and their captured environment.
pub struct PreparedHints<'a, B: FieldBackend = PrimeField> {
  pub(crate) program: &'a CheckedProgram<B>,
  pub(crate) bindings: Arc<BoundHints<B::Element, B::Word>>,
  pub(crate) maps: Vec<Arc<crate::maps::PreparedMap<B>>>,
  map_overrides: Option<crate::maps::MapOverrides<B::Element>>,
  dispatch: std::sync::OnceLock<
    Arc<crate::execute::dispatch::DispatchProgram<B::Element>>,
  >,
}

/// Owned counterpart of [`PreparedHints`] holding an [`Arc<CheckedProgram>`],
/// so host advice providers (such as `ixcc.guess.*`) can prepare their hint
/// bindings, map overrides, and dispatch table once and reuse them across every
/// invocation without rebuilding on cache misses.
pub(crate) struct OwnedPreparedHints<B: FieldBackend = PrimeField> {
  program: Arc<CheckedProgram<B>>,
  bindings: Arc<BoundHints<B::Element, B::Word>>,
  maps: Vec<Arc<crate::maps::PreparedMap<B>>>,
  dispatch: Arc<crate::execute::dispatch::DispatchProgram<B::Element>>,
}

impl<B: FieldBackend> OwnedPreparedHints<B> {
  pub(crate) fn prepare(
    program: Arc<CheckedProgram<B>>,
    entries: &[HintEntry],
    channels: &HintChannels<B::Element>,
    overrides: Option<&crate::maps::MapOverrides<B::Element>>,
  ) -> Result<Self, String> {
    let mut prepared = program.prepare_hint_channels(entries, channels)?;
    if let Some(overrides) = overrides {
      prepared = prepared.with_map_overrides(overrides)?;
    }
    let dispatch = Arc::clone(prepared.dispatch());
    let PreparedHints { bindings, maps, .. } = prepared;
    Ok(Self { program, bindings, maps, dispatch })
  }

  pub(crate) fn execute_advice_only(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Vec<B::Element>, crate::execute::ExecutionError> {
    let dispatch = std::sync::OnceLock::new();
    let _ = dispatch.set(Arc::clone(&self.dispatch));
    let prepared = PreparedHints {
      program: &self.program,
      bindings: Arc::clone(&self.bindings),
      maps: self.maps.clone(),
      map_overrides: None,
      dispatch,
    };
    prepared.execute_advice_only(entry, args)
  }
}

impl<B: FieldBackend> PreparedHints<'_, B> {
  pub fn program(&self) -> &CheckedProgram<B> {
    self.program
  }

  /// Lazily build and cache the interpreter dispatch program on first
  /// interpreter invocation. Native executors never call this and avoid paying
  /// the dispatch compilation cost entirely.
  pub(crate) fn dispatch(
    &self,
  ) -> &Arc<crate::execute::dispatch::DispatchProgram<B::Element>> {
    self.dispatch.get_or_init(|| {
      let regs = self
        .map_overrides
        .as_ref()
        .map(|overrides| overrides.bind_registers(self.program));
      Arc::new(crate::execute::dispatch::prepare(
        self.program,
        &self.bindings.sites,
        regs.as_deref(),
      ))
    })
  }

  /// Bind optional static-map implementations once. The resulting execution
  /// records retain these same closures for witness population. No source
  /// syntax, function implementation, or certifying table is replaced.
  pub fn with_map_overrides(
    mut self,
    overrides: &crate::maps::MapOverrides<B::Element>,
  ) -> Result<Self, String> {
    self.maps = overrides.bind(self.program)?;
    self.map_overrides = Some(overrides.clone());
    self.dispatch = std::sync::OnceLock::new();
    Ok(self)
  }
}

type DataIndex<F> =
  HashMap<(String, Type), Arc<FxHashMap<Vec<F>, (Type, Vec<F>)>>>;

impl<B: FieldBackend> CheckedProgram<B> {
  pub fn prepare_hints(
    &self,
    entries: &[HintEntry],
  ) -> Result<PreparedHints<'_, B>, String> {
    self.prepare_hint_channels(entries, &HintChannels::new())
  }

  /// Code providers override data for their channel. All supplied data is
  /// still checked, including unused rows. Unbound channels fail only when
  /// executed, so an inactive hint requires no provider.
  pub fn prepare_hint_channels(
    &self,
    entries: &[HintEntry],
    channels: &HintChannels<B::Element>,
  ) -> Result<PreparedHints<'_, B>, String> {
    let data = prepare_data(self, entries)?;
    // Validate registrations even when there are no sites for them.
    for (name, channel) in &channels.channels {
      let key = channel.key_type.layout(&self.program.enums, &mut vec![])?;
      let output =
        channel.output_type.layout(&self.program.enums, &mut vec![])?;
      if !key.pointer_free() || !output.pointer_free() {
        return Err(format!("hint channel {name:?} cannot contain pointers"));
      }
      if let Some((inputs, outputs, _)) = &channel.fixed
        && (key.width() != *inputs || output.width() != *outputs)
      {
        return Err(format!("hint channel {name:?} fixed arity mismatch"));
      }
    }
    let sites = self
      .program
      .functions
      .iter()
      .enumerate()
      .map(|(function_id, function)| {
        function
          .code
          .iter()
          .enumerate()
          .map(|(pc, op)| {
            let Instruction::Hint { channel, key_type, r#type, .. } = op else {
              return Ok(None);
            };
            let site = if let Some(provider) = channels.channels.get(channel) {
              if &provider.key_type != key_type
                || &provider.output_type != r#type
              {
                return Err(format!(
                  "hint channel {channel:?} signature mismatch"
                ));
              }
              let layout = r#type.layout(&self.program.enums, &mut vec![])?;
              let check = host::output_check(&layout, self.field);
              let direct_ok = check.is_none();
              let registers =
                provider.fixed.as_ref().and_then(|(_, _, binder)| {
                  let Instruction::Hint { key, dest, .. } =
                    &self.execution_functions[function_id].code[pc]
                  else {
                    return None;
                  };
                  binder(key, dest, check)
                });
              let direct = (direct_ok && registers.is_some())
                .then_some(provider.direct)
                .flatten();
              let direct_read = if direct_ok && registers.is_some() {
                provider.direct_read.clone()
              } else {
                None
              };
              HintSite {
                function: provider.function.clone(),
                output_layout: Some(layout),
                registers,
                direct,
                arenas: provider.arenas.clone(),
                direct_read,
              }
            } else if let Some(rows) =
              data.get(&(channel.clone(), key_type.clone()))
            {
              let rows = rows.clone();
              let expected = r#type.clone();
              HintSite {
                function: Arc::new(move |key, output| {
                  let (actual, answer) =
                    rows.get(key).ok_or("missing hint data")?;
                  if actual != &expected {
                    return Err("hint output type mismatch".into());
                  }
                  output.copy_from_slice(answer);
                  Ok(())
                }),
                output_layout: None,
                registers: None,
                direct: None,
                arenas: None,
                direct_read: None,
              }
            } else {
              HintSite {
                function: Arc::new(|_, _| Err("missing hint provider".into())),
                output_layout: None,
                registers: None,
                direct: None,
                arenas: None,
                direct_read: None,
              }
            };
            Ok(Some(site))
          })
          .collect::<Result<Vec<_>, String>>()
      })
      .collect::<Result<Vec<_>, String>>()?;
    Ok(PreparedHints {
      program: self,
      bindings: Arc::new(BoundHints { program: self.program.clone(), sites }),
      maps: crate::maps::MapOverrides::new().bind(self)?,
      map_overrides: None,
      dispatch: std::sync::OnceLock::new(),
    })
  }
}

fn prepare_data<B: FieldBackend>(
  program: &CheckedProgram<B>,
  entries: &[HintEntry],
) -> Result<DataIndex<B::Element>, String> {
  let mut layouts = HashMap::new();
  let mut index: DataIndex<B::Element> = HashMap::new();
  for (row, entry) in entries.iter().enumerate() {
    let check = |ty: &Type, words: &[u64], layouts: &mut HashMap<_, _>| {
      if !layouts.contains_key(ty) {
        let layout = ty.layout(&program.program.enums, &mut vec![])?;
        if !layout.pointer_free() {
          return Err("supplied hint data cannot contain pointers".to_owned());
        }
        layouts.insert(ty.clone(), layout);
      }
      let words = program.field.decode(words)?;
      layouts[ty].validate(&words, program.field)?;
      Ok::<_, String>(words)
    };
    let key = check(&entry.key_type, &entry.key, &mut layouts)
      .map_err(|e| format!("hint entry {row} key: {e}"))?;
    let output = check(&entry.r#type, &entry.output, &mut layouts)
      .map_err(|e| format!("hint entry {row} output: {e}"))?;
    let rows =
      index.entry((entry.channel.clone(), entry.key_type.clone())).or_default();
    let rows = Arc::get_mut(rows).unwrap();
    match rows.entry(key) {
      std::collections::hash_map::Entry::Vacant(slot) => {
        slot.insert((entry.r#type.clone(), output));
      },
      std::collections::hash_map::Entry::Occupied(slot) => {
        let (ty, existing) = slot.get();
        if ty != &entry.r#type || existing != &output {
          return Err(format!("conflicting hint entries at row {row}"));
        }
      },
    }
  }
  Ok(index)
}

#[cfg(test)]
mod hash_hint_tests {
  use super::HintChannels;
  use crate::artifact::Package;
  use crate::library::{u32, u64};
  use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
  };

  // Replace the provider only on this test's channels, including the direct
  // and fixed dispatch shortcuts. Flip one bit of the low byte, so even an
  // answer ending in 255 stays byte-valued and reaches the arithmetic check.
  fn corrupt_byte(
    channels: &mut HintChannels,
    target: &str,
  ) -> Arc<AtomicUsize> {
    let channel = channels.channels.get_mut(target).unwrap();
    let honest = channel.function.clone();
    let hits = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&hits);
    channel.fixed = None;
    channel.direct = None;
    channel.function = Arc::new(move |key, output| {
      honest(key, output)?;
      count.fetch_add(1, Ordering::Relaxed);
      output[0] ^= 1;
      Ok(())
    });
    hits
  }

  #[test]
  #[ignore = "requires the exported Aiur library from Scripts/ExportHintFixture.lean"]
  fn hash_rejects_corrupt_word_hints() {
    let path = std::env::var_os("IX_AIUR_HINT_FIXTURE").unwrap();
    let mut program =
      Package::decode(&std::fs::read(path).unwrap()).unwrap().program;
    // Same circuit-verdict setting used on the execution copy by ix-prover.
    assert!(program.enforce_deferred_assertions() > 0);
    let checked = program.check().unwrap();
    let providers = || {
      let mut channels = HintChannels::new();
      u32::register(&mut channels, checked.field()).unwrap();
      u64::register(&mut channels, checked.field()).unwrap();
      channels
    };
    let hash = |channels: &HintChannels| {
      checked
        .prepare_hint_channels(&[], channels)
        .unwrap()
        .execute("HashTest::hash", vec![42])
    };
    assert_eq!(
      hash(&providers()).unwrap().output,
      blake3::hash(&[42]).as_bytes().map(u64::from)
    );
    for (target, constraint) in [
      ("bytes_le", "u64 bytes do not recompose"),
      ("u32.bytes", "u32 decomposition"),
      ("u32.add", "u32 add carry"),
      ("u32.add3", "u32 add3 carry"),
    ] {
      let mut channels = providers();
      let hits = corrupt_byte(&mut channels, target);
      let error = hash(&channels).err().expect("corrupted hint accepted");
      assert!(hits.load(Ordering::Relaxed) > 0, "{target}");
      assert!(error.message.contains(constraint), "{target}: {error}");
    }
  }
}
