//! Optional host implementations of static maps. Bindings affect candidate
//! execution/witness generation only; the original tables certify every result.
use crate::bytecode::{CheckedProgram, Instruction, Layout, Program};
use crate::field::{FieldBackend, PrimeField};
use crate::host::{self, BoundMap, DirectMapKind, MapBinder, MapCalls};
use crate::table::TableIndex;
use std::{collections::HashMap, fmt, sync::Arc};

/// Flat inputs and a zeroed, fixed-width output buffer. Returns the row index
/// in the map's original tables. Providers must reject inputs outside their
/// domain, be deterministic, and may capture configuration. They never define
/// table data. Inputs and outputs use the executor's field elements directly.
pub type MapFunction<F = u64> =
  dyn Fn(&[F], &mut [F]) -> Result<usize, String> + Send + Sync;

struct Override<F> {
  inputs: usize,
  outputs: usize,
  function: Arc<MapFunction<F>>,
  bind_registers: Option<Arc<MapBinder<F>>>,
  direct: Option<DirectMapKind>,
}

impl<F> Clone for Override<F> {
  fn clone(&self) -> Self {
    Self {
      inputs: self.inputs,
      outputs: self.outputs,
      function: Arc::clone(&self.function),
      bind_registers: self.bind_registers.clone(),
      direct: self.direct,
    }
  }
}

/// Names, flat arities, and row numbering are checked once when preparing an
/// executor. Maps without an override use their immutable input/output tables.
pub struct MapOverrides<F = u64> {
  entries: HashMap<String, Override<F>>,
}

impl<F> Clone for MapOverrides<F> {
  fn clone(&self) -> Self {
    Self { entries: self.entries.clone() }
  }
}

impl<F> Default for MapOverrides<F> {
  fn default() -> Self {
    Self { entries: HashMap::new() }
  }
}
impl<F> MapOverrides<F> {
  pub fn new() -> Self {
    Self::default()
  }

  pub fn insert(
    &mut self,
    name: impl Into<String>,
    inputs: usize,
    outputs: usize,
    function: impl Fn(&[F], &mut [F]) -> Result<usize, String>
    + Send
    + Sync
    + 'static,
  ) -> Result<(), String> {
    let name = name.into();
    if self.entries.contains_key(&name) {
      return Err(format!("duplicate map override {name:?}"));
    }
    self.entries.insert(
      name,
      Override {
        inputs,
        outputs,
        function: Arc::new(function),
        bind_registers: None,
        direct: None,
      },
    );
    Ok(())
  }

  /// Register a fixed-arity provider returning every output by value. The
  /// executor specializes a complete register/counter handler around C,
  /// retaining one indirect call per invocation. Trace replay uses the same C.
  /// This has the same domain, row-index and determinism contract as `insert`.
  pub fn insert_fixed<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    function: impl Fn([F; INPUTS]) -> Result<(usize, [F; OUTPUTS]), String>
    + Send
    + Sync
    + 'static,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    self.insert_fixed_inner(name, function, None)
  }

  pub(crate) fn insert_direct_fixed<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    direct: DirectMapKind,
    function: impl Fn([F; INPUTS]) -> Result<(usize, [F; OUTPUTS]), String>
    + Send
    + Sync
    + 'static,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    self.insert_fixed_inner(name, function, Some(direct))
  }

  fn insert_fixed_inner<const INPUTS: usize, const OUTPUTS: usize>(
    &mut self,
    name: impl Into<String>,
    function: impl Fn([F; INPUTS]) -> Result<(usize, [F; OUTPUTS]), String>
    + Send
    + Sync
    + 'static,
    direct: Option<DirectMapKind>,
  ) -> Result<(), String>
  where
    F: Copy + Send + Sync + 'static,
  {
    let name = name.into();
    if self.entries.contains_key(&name) {
      return Err(format!("duplicate map override {name:?}"));
    }
    let function = Arc::new(function);
    let bind_registers = host::map_binder(function.clone());
    self.entries.insert(
      name,
      Override {
        inputs: INPUTS,
        outputs: OUTPUTS,
        function: Arc::new(move |args, output| {
          let input = args.try_into().ok().ok_or("map input width mismatch")?;
          let (row, answer) = function(input)?;
          output.copy_from_slice(&answer);
          Ok(row)
        }),
        bind_registers: Some(bind_registers),
        direct,
      },
    );
    Ok(())
  }

  pub(crate) fn bind_registers<B: FieldBackend<Element = F>>(
    &self,
    checked: &CheckedProgram<B>,
  ) -> Vec<MapCalls<F>> {
    checked
      .execution_functions
      .iter()
      .map(|f| {
        f.code
          .iter()
          .map(|instruction| {
            let Instruction::Call { function, args, dest } = instruction else {
              return None;
            };
            let id = function.checked_sub(checked.program.functions.len())?;
            let map = checked.program.maps.get(id)?;
            let entry = self.entries.get(&map.name)?;
            let binder = entry.bind_registers.as_ref()?;
            let check =
              host::output_check(&checked.outputs[*function], checked.field);
            let direct = check.is_none().then_some(entry.direct).flatten();
            let dynamic = binder(args, dest, check)?;
            Some(BoundMap { direct, dynamic })
          })
          .collect()
      })
      .collect()
  }

  pub(crate) fn bind<B: FieldBackend<Element = F>>(
    &self,
    checked: &CheckedProgram<B>,
  ) -> Result<Vec<Arc<PreparedMap<B>>>, String>
  where
    F: Copy + PartialEq,
  {
    for name in self.entries.keys() {
      if !checked.program.maps.iter().any(|map| &map.name == name) {
        return Err(format!("unknown map override {name:?}"));
      }
    }
    checked
            .program
            .maps
            .iter()
            .enumerate()
            .map(|(i, map)| {
                let callable = checked.program.functions.len() + i;
                let provider = self.entries.get(&map.name);
                if provider.is_some_and(|p| {
                    p.inputs != checked.inputs[callable].width()
                        || p.outputs != checked.outputs[callable].width()
                }) {
                    return Err(format!("map override {:?} signature mismatch", map.name));
                }
                #[cfg(feature = "native")]
                let mut override_mismatch = None;
                if let Some(provider) = provider {
                    // Verify the numbering once, outside execution/population.
                    // Answers remain untrusted witnesses certified by the tables.
                    let mut output = vec![checked.field.zero(); provider.outputs];
                    for (row, args) in checked.tables[map.input].iter().enumerate() {
                        output.fill(checked.field.zero());
                        let actual = (provider.function)(args, &mut output).map_err(|e| {
                            format!("map override {:?} at row {row}: {e}", map.name)
                        })?;
                        if actual != row {
                            return Err(format!(
                                "map override {:?} row index mismatch: expected {row}, got {actual}",
                                map.name
                            ));
                        }
                        #[cfg(feature = "native")]
                        if override_mismatch.is_none()
                            && output != checked.tables[map.output][row]
                        {
                            override_mismatch = Some(row);
                        }
                    }
                }
                let direct =
                  host::output_check(&checked.outputs[callable], checked.field)
                    .is_none()
                    .then_some(provider.and_then(|p| p.direct))
                    .flatten();
                Ok(Arc::new(PreparedMap {
                    program: checked.program.clone(),
                    tables: checked.tables.clone(),
                    id: i,
                    input_width: checked.inputs[callable].width(),
                    input: map.input,
                    output: map.output,
                    index: checked.map_indexes[map.input].as_ref().unwrap().clone(),
                    output_layout: checked.outputs[callable].clone(),
                    field: checked.field,
                    function: provider.map(|p| p.function.clone()),
                    direct,
                    #[cfg(feature = "native")]
                    override_mismatch,
                }))
            })
            .collect()
  }
}

pub(crate) struct PreparedMap<B: FieldBackend = PrimeField> {
  pub(crate) program: Arc<Program<B::Word>>,
  tables: Arc<Vec<Vec<Vec<B::Element>>>>,
  pub(crate) id: usize,
  input_width: usize,
  input: usize,
  output: usize,
  index: Arc<TableIndex<B>>,
  output_layout: Layout,
  field: B,
  function: Option<Arc<MapFunction<B::Element>>>,
  pub(crate) direct: Option<DirectMapKind>,
  /// First row where an override's output differed from its certifying table,
  /// recorded once during [`MapOverrides::bind`] so `bind_native` checks it in
  /// O(1) without re-scanning every table row.
  #[cfg(feature = "native")]
  override_mismatch: Option<usize>,
}

impl<B: FieldBackend> fmt::Debug for PreparedMap<B> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("PreparedMap")
      .field("input", &self.input)
      .field("output", &self.output)
      .field("overridden", &self.function.is_some())
      .finish()
  }
}

impl<B: FieldBackend> PreparedMap<B> {
  pub(crate) fn rows(&self) -> usize {
    self.tables[self.input].len()
  }
  pub(crate) fn input(&self, row: usize) -> &[B::Element] {
    &self.tables[self.input][row]
  }
  pub(crate) fn output(&self, row: usize) -> &[B::Element] {
    &self.tables[self.output][row]
  }
  /// For an overridden map, require the override to return every table row's
  /// own index and output. Binding already verified row indices and checked
  /// each row's output once against the table.
  #[cfg(feature = "native")]
  pub(crate) fn override_matches_table(&self) -> Result<(), String> {
    if let Some(row) = self.override_mismatch {
      return Err(format!(
        "override of map {} disagrees with its table at row {row}",
        self.id
      ));
    }
    Ok(())
  }
  pub(crate) fn row(&self, args: &[B::Element]) -> Result<usize, String> {
    self.index.get(args).ok_or_else(|| "no table entry for map input".into())
  }
  pub(crate) fn evaluate(
    &self,
    args: &[B::Element],
    output: &mut [B::Element],
  ) -> Result<usize, String> {
    if args.len() != self.input_width
      || output.len() != self.output_layout.width()
    {
      return Err("map argument/output width mismatch".into());
    }
    if let Some(function) = &self.function {
      output.fill(self.field.zero());
      let row = function(args, output)?;
      // Representation checks are not table membership checks. In
      // particular, a canonical field word need not be a valid byte. As in
      // `host::output_check`, a native field with no tags or padding to check
      // cannot produce an invalid output.
      if !B::ALL_ELEMENTS_VALID || self.output_layout.has_shape_checks() {
        self.output_layout.validate(output, self.field)?;
      }
      Ok(row)
    } else {
      let row = self.row(args)?;
      output.copy_from_slice(self.output(row));
      Ok(row)
    }
  }
}

/// Fixed-size multiplicities are the only per-execution table state. Inputs,
/// outputs, indexes, and closures are shared with the prepared executor.
#[derive(Clone, Debug)]
pub(crate) struct MapRecord<B: FieldBackend = PrimeField> {
  pub(crate) binding: Arc<PreparedMap<B>>,
  pub(crate) counts: Box<[u64]>,
  pub(crate) track_counts: bool,
}

impl<B: FieldBackend> MapRecord<B> {
  pub(crate) fn new(binding: Arc<PreparedMap<B>>) -> Self {
    Self {
      counts: vec![0; binding.rows()].into_boxed_slice(),
      binding,
      track_counts: true,
    }
  }
  /// Uncounted map record for pure advice evaluation: evaluates map rows with
  /// zero multiplicity-buffer allocation (`0` bytes instead of `rows * 8`).
  pub(crate) fn new_uncounted(binding: Arc<PreparedMap<B>>) -> Self {
    Self { counts: Box::new([]), binding, track_counts: false }
  }
  #[inline(always)]
  pub(crate) fn counts_mut(&mut self) -> Option<&mut [u64]> {
    self.track_counts.then_some(&mut self.counts)
  }
  pub(crate) fn call(
    &mut self,
    args: &[B::Element],
    output: &mut [B::Element],
  ) -> Result<(), String> {
    let row = self.binding.evaluate(args, output)?;
    if self.track_counts {
      host::bump(&mut self.counts, row)?;
    }
    Ok(())
  }
}
