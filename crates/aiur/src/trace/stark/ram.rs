//! Real Multi-STARK Sorted-RAM backend for mutable Aiur functions and
//! mutable pointers (`MutPtr<T>`).
//!
//! Compiles a validated [`CheckedProgram`] (containing mutable functions,
//! pure memoized functions, immutable ROM `Ptr<T>`, fixed tables, and mutable
//! RAM `MutPtr<T>`) directly into a `multi_stark::system::System` over
//! [`GoldilocksBlake3V6Config`]:
//! - **Pure function chips**: memoized receive lookup with free multiplicity
//!   `Lookup::pull(mult_col, [CALL, fn_id, args..., output...])` and
//!   `(1 - active) * mult_col = 0` (or fixed `active` under `no_memoize`).
//! - **Mutable function chips**: fixed receive multiplicity `active` (NO free
//!   multiplicity column!) `Lookup::pull(active, [CALL, fn_id, t_in, args...,
//!   t_out, output...])` with `active * (active - 1) = 0`, mandatory entry
//!   clock bump `t_0 = t_in + 1`, chronological timestamp threading across
//!   branches/joins and mutable subcalls, and a single unified `RAM` push
//!   `[RAM, w, addr, ts, op, val_0..val_{w-1}]` (`op ∈ {0=Alloc, 1=Read, 2=Write}`)
//!   per memory instruction.
//! - **`<MEM_TRACE:w>` sorted memory-trace chip** (`[active, addr, ts, is_read,
//!   is_write, d0, d1, val_0..val_{w-1}]`): pulls every `RAM` event of width
//!   `w` sorted by `(addr, ts)`, enforces zero-based contiguous fresh addresses
//!   on `Alloc`, strict 32-bit chronological ordering (`ts' - ts - 1 = d0 +
//!   65536*d1`) via `<RANGE16>`, and read-after-write consistency (`next_is_read
//!   => next_val = val`).
//! - **`<SLICE_INIT:w>` chip**: expands non-empty `AllocSlice` calls into
//!   contiguous `op = 0` (`Alloc`) pushes onto the unified `RAM` bus.
//! - **`<RANGE16>` fixed preprocessed chip** (height `2^16 = 65536`): proves
//!   every 16-bit `<MEM_TRACE:w>` timestamp-gap limb and slice bounds-check limb
//!   lies in `[0, 65536)`.
//! - **`<ROM:w>` scalar chips** (when immutable `Store`/`Load` are present) and
//!   fixed table chips (when static `Map`s are present).
use super::{
  CALL, Parameters, Proof, RAM, RANGE16, ROM, SLICE_INIT, WitnessField,
  build_system_with_fri, check_system_shape, constant, main_var,
};
use crate::{
  Execution,
  bytecode::{Binary, CheckedProgram, Function, Instruction},
  field::{FieldBackend, NativeField, PrimeField},
  ram::{RamBucket, RamOpKind},
};
use multi_stark::{
  expr::Expr,
  lookup::Lookup,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  system::{CircuitInputs, ProverKey, System, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use rustc_hash::{FxHashMap, FxHashSet};

/// Height of the fixed `<RANGE16>` preprocessed lookup table (`2^16`).
pub const RANGE16_HEIGHT: usize = 1 << 16;

/// Maximum logical clock supported by 2×16-bit `RANGE16` timestamp-gap limbs
/// in `<MEM_TRACE:w>` (`K = 32`, supporting up to `2^32` RAM ticks).
const MAX_CLOCK_EXCLUSIVE: u64 = 1u64 << 32;

/// Maximum unsigned slice index / length / remainder supported by 3×16-bit
/// `RANGE16` bounds-check limbs in `SliceRead`/`SliceWrite`/`SliceSub`.
const MAX_SLICE_U48_EXCLUSIVE: u64 = 1u64 << 48;

/// Physical columns allocated for one `Alloc` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub addr_col: usize,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `Read` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub value_cols: Vec<usize>,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `Write` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WriteSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `AllocSlice` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllocSliceSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub is_zero_len_col: usize,
  pub non_empty_col: usize,
  pub inv_len_col: usize,
  pub base_col: usize,
  pub t_after_col: usize,
}

/// Physical columns allocated for one `SliceRead` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceReadSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub idx_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub eff_addr_col: usize,
  pub value_cols: Vec<usize>,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `SliceWrite` site inside a mutable function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceWriteSiteLayout {
  pub pc: usize,
  pub width: usize,
  pub enable_col: usize,
  pub idx_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub eff_addr_col: usize,
  pub ts_next_col: usize,
}

/// Physical columns allocated for one `SliceSub` site inside a function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceSubSiteLayout {
  pub pc: usize,
  pub enable_col: usize,
  pub start_limb_cols: [usize; 3],
  pub new_len_limb_cols: [usize; 3],
  pub rem_limb_cols: [usize; 3],
  pub is_zero_new_col: usize,
  pub non_empty_new_col: usize,
  pub inv_new_col: usize,
  pub out_base_col: usize,
}

/// Public physical column layout of one compiled function chip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionChipLayout {
  pub fn_id: usize,
  pub circuit_index: usize,
  pub name: String,
  pub is_mutable: bool,
  pub no_memoize: bool,
  pub main_width: usize,
  pub active_col: usize,
  /// Physical selector column activating this specific function inside its
  /// circuit. Equal to `active_col` for standalone (ungrouped) chips, and this
  /// function's dedicated `member_sel_m` column for grouped chips.
  pub member_sel_col: usize,
  /// Multiplicity column for memoized pure functions (`None` for mutable and
  /// `no_memoize` functions, whose receive lookup is fixed to `active`).
  pub mult_col: Option<usize>,
  pub t_in_col: Option<usize>,
  pub t_out_col: Option<usize>,
  pub arg_cols: Vec<usize>,
  pub out_cols: Vec<usize>,
  pub alloc_sites: Vec<AllocSiteLayout>,
  pub read_sites: Vec<ReadSiteLayout>,
  pub write_sites: Vec<WriteSiteLayout>,
  pub alloc_slice_sites: Vec<AllocSliceSiteLayout>,
  pub slice_read_sites: Vec<SliceReadSiteLayout>,
  pub slice_write_sites: Vec<SliceWriteSiteLayout>,
  pub slice_sub_sites: Vec<SliceSubSiteLayout>,
}

/// Maximum number of variable terms kept inline in an [`AffineExpr`] before
/// materializing a witness column.
const MAX_AFFINE_TERMS: usize = 4;

/// Maximum number of variable terms kept inline in a block selector
/// [`AffineExpr`] before materializing a dedicated selector column.
const MAX_SEL_TERMS: usize = 16;

/// Maximum number of variable terms kept inline when linearly muxing an
/// all-constant lookup argument slot (`sum_i c_i * en_i`, 0 mux columns).
const MAX_LINEAR_MUX_TERMS: usize = 64;

/// A degree-<=1 linear expression `constant + sum_i coeff_i * col_i` over
/// Goldilocks (`Val`). Column indices in `terms` are strictly increasing with
/// non-zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
struct AffineExpr {
  constant: Val,
  terms: Vec<(usize, Val)>,
}

impl std::hash::Hash for AffineExpr {
  fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
    self.constant.as_canonical_u64().hash(state);
    self.terms.len().hash(state);
    for &(col, coeff) in &self.terms {
      col.hash(state);
      coeff.as_canonical_u64().hash(state);
    }
  }
}

impl AffineExpr {
  fn zero() -> Self {
    Self { constant: Val::ZERO, terms: Vec::new() }
  }

  fn constant(c: u64) -> Self {
    Self { constant: Val::from_u64(c), terms: Vec::new() }
  }

  fn from_val(c: Val) -> Self {
    Self { constant: c, terms: Vec::new() }
  }

  fn col(col: usize) -> Self {
    Self { constant: Val::ZERO, terms: vec![(col, Val::ONE)] }
  }

  fn is_zero(&self) -> bool {
    self.constant == Val::ZERO && self.terms.is_empty()
  }

  fn as_const(&self) -> Option<Val> {
    self.terms.is_empty().then_some(self.constant)
  }

  fn as_single_col(&self) -> Option<usize> {
    if self.constant == Val::ZERO
      && self.terms.len() == 1
      && self.terms[0].1 == Val::ONE
    {
      Some(self.terms[0].0)
    } else {
      None
    }
  }

  fn cmp_canonical(&self, other: &Self) -> std::cmp::Ordering {
    self
      .terms
      .len()
      .cmp(&other.terms.len())
      .then_with(|| {
        self.constant.as_canonical_u64().cmp(&other.constant.as_canonical_u64())
      })
      .then_with(|| {
        for (&(c1, w1), &(c2, w2)) in self.terms.iter().zip(&other.terms) {
          let ord = c1
            .cmp(&c2)
            .then_with(|| w1.as_canonical_u64().cmp(&w2.as_canonical_u64()));
          if ord != std::cmp::Ordering::Equal {
            return ord;
          }
        }
        std::cmp::Ordering::Equal
      })
  }

  fn primary_col(&self, fallback: usize) -> usize {
    self.terms.first().map_or(fallback, |&(c, _)| c)
  }

  fn add_const(&self, k: Val) -> Self {
    Self { constant: self.constant + k, terms: self.terms.clone() }
  }

  fn neg(&self) -> Self {
    Self {
      constant: Val::ZERO - self.constant,
      terms: self.terms.iter().map(|&(c, w)| (c, Val::ZERO - w)).collect(),
    }
  }

  fn scale(&self, k: Val) -> Self {
    if k == Val::ZERO {
      return Self::zero();
    }
    if k == Val::ONE {
      return self.clone();
    }
    Self {
      constant: self.constant * k,
      terms: self.terms.iter().map(|&(c, w)| (c, w * k)).collect(),
    }
  }

  fn add(&self, other: &Self) -> Self {
    let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < self.terms.len() && j < other.terms.len() {
      let (ci, wi) = self.terms[i];
      let (cj, wj) = other.terms[j];
      match ci.cmp(&cj) {
        std::cmp::Ordering::Less => {
          terms.push((ci, wi));
          i += 1;
        },
        std::cmp::Ordering::Greater => {
          terms.push((cj, wj));
          j += 1;
        },
        std::cmp::Ordering::Equal => {
          let sum = wi + wj;
          if sum != Val::ZERO {
            terms.push((ci, sum));
          }
          i += 1;
          j += 1;
        },
      }
    }
    terms.extend_from_slice(&self.terms[i..]);
    terms.extend_from_slice(&other.terms[j..]);
    Self { constant: self.constant + other.constant, terms }
  }

  fn sub(&self, other: &Self) -> Self {
    self.add(&other.neg())
  }

  fn to_expr(&self) -> Expr<Val> {
    let neg_one = Val::ZERO - Val::ONE;
    let mut acc: Option<Expr<Val>> = None;
    for &(col, coeff) in &self.terms {
      acc = Some(match acc {
        None => {
          if coeff == Val::ONE {
            main_var(col)
          } else if coeff == neg_one {
            constant(0) - main_var(col)
          } else {
            Expr::constant(coeff) * main_var(col)
          }
        },
        Some(prev) => {
          if coeff == Val::ONE {
            prev + main_var(col)
          } else if coeff == neg_one {
            prev - main_var(col)
          } else {
            prev + Expr::constant(coeff) * main_var(col)
          }
        },
      });
    }
    match acc {
      None => Expr::constant(self.constant),
      Some(prev) => {
        if self.constant == Val::ZERO {
          prev
        } else {
          prev + Expr::constant(self.constant)
        }
      },
    }
  }

  fn eval(&self, row: &[Val]) -> Val {
    let mut acc = self.constant;
    for &(col, coeff) in &self.terms {
      acc += coeff * row[col];
    }
    acc
  }

  fn remap_cols(&self, map: &[usize]) -> Self {
    if self.terms.is_empty() {
      return self.clone();
    }
    let mut mapped: Vec<(usize, Val)> =
      self.terms.iter().map(|&(v, w)| (map[v], w)).collect();
    mapped.sort_unstable_by_key(|&(c, _)| c);
    let mut merged: Vec<(usize, Val)> = Vec::with_capacity(mapped.len());
    for (c, w) in mapped {
      if let Some(last) = merged.last_mut()
        && last.0 == c
      {
        last.1 += w;
        if last.1 == Val::ZERO {
          merged.pop();
        }
      } else if w != Val::ZERO {
        merged.push((c, w));
      }
    }
    Self { constant: self.constant, terms: merged }
  }

  fn record_touch(&self, block: usize, touch: &mut [BitSet]) {
    for &(col, _) in &self.terms {
      touch[col].set(block);
    }
  }
}

/// Compact dynamic bitset for CFG block touch/conflict masks and switch arm sets.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BitSet {
  words: Vec<u64>,
}

impl BitSet {
  fn new(n_bits: usize) -> Self {
    Self { words: vec![0u64; n_bits.div_ceil(64)] }
  }

  fn singleton(n_bits: usize, bit: usize) -> Self {
    let mut s = Self::new(n_bits);
    s.set(bit);
    s
  }

  fn set(&mut self, bit: usize) {
    self.words[bit >> 6] |= 1u64 << (bit & 63);
  }

  fn clear(&mut self) {
    self.words.fill(0);
  }

  fn is_empty(&self) -> bool {
    self.words.iter().all(|&w| w == 0)
  }

  fn or_assign(&mut self, other: &Self) {
    for (a, &b) in self.words.iter_mut().zip(&other.words) {
      *a |= b;
    }
  }

  fn intersects(&self, other: &Self) -> bool {
    self.words.iter().zip(&other.words).any(|(&a, &b)| (a & b) != 0)
  }

  fn count_ones(&self) -> usize {
    self.words.iter().map(|w| w.count_ones() as usize).sum()
  }

  fn iter_ones(&self) -> impl Iterator<Item = usize> + '_ {
    self.words.iter().enumerate().flat_map(|(wi, &word)| {
      let mut w = word;
      let base = wi << 6;
      std::iter::from_fn(move || {
        if w == 0 {
          None
        } else {
          let tz = w.trailing_zeros() as usize;
          w &= w - 1;
          Some(base + tz)
        }
      })
    })
  }
}

#[derive(Clone, Debug)]
struct PhiOp {
  dest_col: usize,
  sources: Vec<(AffineExpr, AffineExpr)>,
}

#[derive(Clone, Debug)]
enum CompiledOp {
  EvalAffine {
    dest_col: usize,
    expr: AffineExpr,
  },
  Mul {
    dest_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  Div {
    dest_col: usize,
    inv_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  EqTest {
    dest_col: usize,
    inv_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  AssertNeq {
    expr: AffineExpr,
    value: u64,
    inv_col: usize,
  },
  AssertNotAllEq {
    tests: Vec<BranchMultiTest>,
  },
  Store {
    values: Vec<AffineExpr>,
    addr_col: usize,
  },
  Load {
    width: usize,
    pointer: AffineExpr,
    dest_cols: Vec<usize>,
  },
  Alloc {
    width: usize,
    addr_col: usize,
  },
  Read {
    width: usize,
    dest_cols: Vec<usize>,
  },
  Write {
    width: usize,
  },
  AllocSlice {
    width: usize,
    len: AffineExpr,
    is_zero_len_col: usize,
    non_empty_col: usize,
    inv_len_col: usize,
    base_col: usize,
    t_after_col: usize,
  },
  SliceRead {
    width: usize,
    base: AffineExpr,
    len: AffineExpr,
    index: AffineExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
    dest_cols: Vec<usize>,
  },
  SliceWrite {
    width: usize,
    base: AffineExpr,
    len: AffineExpr,
    index: AffineExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
  },
  SliceSub {
    base: AffineExpr,
    parent_len: AffineExpr,
    start: AffineExpr,
    new_len: AffineExpr,
    start_limb_cols: [usize; 3],
    new_len_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    is_zero_new_col: usize,
    non_empty_new_col: usize,
    inv_new_col: usize,
    out_base_col: usize,
  },
  CallPure {
    callee: usize,
    args: Vec<AffineExpr>,
    dest_cols: Vec<usize>,
  },
  CallPurePush {
    callee: usize,
    dest_cols: Vec<usize>,
  },
  CallMutable {
    callee: usize,
    t_out_col: usize,
    dest_cols: Vec<usize>,
  },
  Hint {
    pc: usize,
    key: Vec<AffineExpr>,
    dest_cols: Vec<usize>,
  },
  MuxWrite {
    enable: AffineExpr,
    dest_col: usize,
    src: AffineExpr,
  },
}

#[derive(Clone, Debug)]
struct BranchMultiTest {
  reg: AffineExpr,
  value: u64,
  inv_col: usize,
}

#[derive(Clone, Debug)]
enum BlockTerm {
  Fallthrough {
    target: usize,
  },
  BranchSingle {
    reg: AffineExpr,
    value: u64,
    inv_col: usize,
    taken_target: usize,
    taken_flow_col: usize,
    other_target: usize,
    other_flow_col: Option<usize>,
  },
  BranchSingleBool {
    reg: AffineExpr,
    expect_one: bool,
    taken_target: usize,
    taken_flow_col: usize,
    other_target: usize,
    other_flow_col: Option<usize>,
  },
  BranchMulti {
    tests: Vec<BranchMultiTest>,
    taken_target: usize,
    taken_flow_col: usize,
    other_target: usize,
    other_flow_col: Option<usize>,
  },
  SwitchExhaustive {
    regs: Vec<AffineExpr>,
    cases: Vec<(Vec<u64>, usize, Option<usize>)>,
  },
  Ret {
    values: Vec<AffineExpr>,
    ts_out: Option<AffineExpr>,
  },
  Fail,
}

#[derive(Clone, Debug)]
struct CompiledBlock {
  /// When a join block materialized a dedicated selector column `sel_col = expr`,
  /// populate `row[sel_col] = expr.eval(row)` on block entry.
  sel_mat: Option<(usize, AffineExpr)>,
  phis: Vec<PhiOp>,
  ops: Vec<CompiledOp>,
  post_ops: Vec<CompiledOp>,
  term: BlockTerm,
}

#[derive(Clone, Debug)]
struct CompiledFunction {
  layout: FunctionChipLayout,
  blocks: Vec<CompiledBlock>,
}

#[derive(Clone, Debug)]
struct FixedTableSpec {
  maps: Vec<usize>,
  height: usize,
}

/// Configuration for multi-function chip grouping in [`MutableStarkBackend`].
///
/// Cold functions of the same execution category (`is_mutable`, `no_memoize`)
/// and compatible width are compiled together into one multi-function STARK
/// chip (equivalent to a top-level `Switch` over per-member selector columns
/// `member_sel_0..k-1` with `sum(member_sel_m) = active`).
///
/// All poolable witness columns (`RAM`, `RANGE16`, `CALL` outputs, limbs,
/// arithmetic temps) are shared across every member in a group, and mutually
/// exclusive lookups across members are automatically merged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutableGroupConfig {
  /// Maximum number of functions packed into one grouped chip (`>= 1`).
  /// Setting `max_members = 1` disables grouping.
  pub max_members: usize,
  /// Maximum standalone width ratio numerator
  /// (`max_width * den <= min_width * num`) allowed within a group.
  pub max_width_ratio_num: usize,
  /// Maximum standalone width ratio denominator (`>= 1`).
  pub max_width_ratio_den: usize,
  /// Optional per-function execution row counts (length `num_functions`, e.g.
  /// from [`Self::row_counts_from_execution`]). When provided, functions with
  /// `rows >= hot_threshold` are kept standalone so high-row traces are never
  /// widened by cold functions.
  pub hot_row_counts: Option<Vec<usize>>,
  /// Row-count threshold separating cold (`rows < hot_threshold`) from hot
  /// (`rows >= hot_threshold`) functions when `hot_row_counts` is set.
  pub hot_threshold: usize,
}

impl Default for MutableGroupConfig {
  fn default() -> Self {
    Self {
      max_members: 16,
      max_width_ratio_num: 2,
      max_width_ratio_den: 1,
      hot_row_counts: None,
      hot_threshold: 4096,
    }
  }
}

impl MutableGroupConfig {
  /// Extract per-function execution row counts from a recorded [`Execution`]
  /// for profile-guided hot/cold grouping.
  pub fn row_counts_from_execution<B: WitnessField>(
    program: &CheckedProgram<B>,
    record: &Execution<B>,
  ) -> Vec<usize> {
    let n = program.program.functions.len();
    let program_no_memoize = program.program.no_memoize;
    (0..n)
      .map(|fn_id| {
        let uses_push_log =
          program.program.functions[fn_id].is_mutable || program_no_memoize;
        if uses_push_log {
          record.mutable_queries.table(fn_id).map_or(0, |t| t.len())
        } else {
          record.queries.tables[fn_id].len()
        }
      })
      .collect()
  }

  /// Attach profile-guided hot/cold row counts from `record`.
  pub fn with_execution_profile<B: WitnessField>(
    mut self,
    program: &CheckedProgram<B>,
    record: &Execution<B>,
  ) -> Self {
    self.hot_row_counts =
      Some(Self::row_counts_from_execution(program, record));
    self
  }

  fn validate(&self, num_functions: usize) -> Result<(), String> {
    if self.max_members == 0 {
      return Err("MutableGroupConfig.max_members must be >= 1".into());
    }
    if self.max_width_ratio_den == 0
      || self.max_width_ratio_num < self.max_width_ratio_den
    {
      return Err(
        "MutableGroupConfig requires max_width_ratio_num >= max_width_ratio_den >= 1"
          .into(),
      );
    }
    if let Some(counts) = &self.hot_row_counts
      && counts.len() != num_functions
    {
      return Err(format!(
        "MutableGroupConfig.hot_row_counts length {} does not match program function count {num_functions}",
        counts.len()
      ));
    }
    Ok(())
  }
}

/// Self-contained Multi-STARK backend supporting mutable functions, mutable
/// pointers (`MutPtr<T>`), sorted memory-trace RAM checking (`<MEM_TRACE:w>`,
/// `<SLICE_INIT:w>`, `<RANGE16>`), pure memoized functions, immutable ROM
/// (`<ROM:w>`), and static fixed tables.
pub struct MutableStarkBackend<'a, B: WitnessField = PrimeField> {
  program: &'a CheckedProgram<B>,
  system: System<GoldilocksBlake3V6Config>,
  key: ProverKey<GoldilocksBlake3V6Config>,
  names: Vec<String>,
  /// Per-function compiled layout & blocks, indexed by `fn_id`.
  functions: Vec<CompiledFunction>,
  /// Function-ID groups mapped 1-to-1 to function circuits
  /// `0..function_groups.len()`.
  function_groups: Vec<Vec<usize>>,
  fixed_tables: Vec<FixedTableSpec>,
  fixed_table_offset: usize,
  rom_widths: Vec<usize>,
  rom_offset: usize,
  ram_widths: Vec<usize>,
  mem_trace_offset: usize,
  slice_widths: Vec<usize>,
  slice_init_offset: usize,
  range16_circuit: Option<usize>,
  parameters: Parameters,
  enforce_floor: bool,
}

impl<'a, B: WitnessField> MutableStarkBackend<'a, B> {
  /// Build a production backend enforcing [`Parameters::check`] (the proved
  /// security floor).
  pub fn new(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    parameters.check()?;
    Self::build(program, parameters, true, None)
  }

  /// Build a backend without the security floor, for fast unit/integration tests.
  /// Verification still enforces every algebraic constraint, LogUp balance, and
  /// trace shape invariant.
  pub fn new_below_floor(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
  ) -> Result<Self, String> {
    if !stark_key::security::LOG_BLOWUP_RANGE.contains(&parameters.log_blowup)
      || parameters.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    Self::build(program, parameters, false, None)
  }

  /// Build a production backend with multi-function chip grouping enabled,
  /// enforcing [`Parameters::check`] (the proved security floor).
  pub fn new_grouped(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
    config: &MutableGroupConfig,
  ) -> Result<Self, String> {
    parameters.check()?;
    Self::build(program, parameters, true, Some(config))
  }

  /// Build a grouped backend without the security floor, for fast
  /// unit/integration tests.
  pub fn new_grouped_below_floor(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
    config: &MutableGroupConfig,
  ) -> Result<Self, String> {
    if !stark_key::security::LOG_BLOWUP_RANGE.contains(&parameters.log_blowup)
      || parameters.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    Self::build(program, parameters, false, Some(config))
  }

  fn build(
    program: &'a CheckedProgram<B>,
    parameters: Parameters,
    enforce_floor: bool,
    group_config: Option<&MutableGroupConfig>,
  ) -> Result<Self, String> {
    if program.field.modulus() != Val::ORDER_U64 {
      return Err("MutableStarkBackend requires the Goldilocks field".into());
    }
    let num_fns = program.program.functions.len();
    if let Some(cfg) = group_config {
      cfg.validate(num_fns)?;
    }

    let mut circuits = Vec::new();
    let mut names = Vec::new();
    let mut compiled_slots: Vec<Option<CompiledFunction>> =
      (0..num_fns).map(|_| None).collect();
    let function_groups: Vec<Vec<usize>>;

    // 1. Function circuits (ungrouped 1-per-function or multi-function grouped).
    match group_config {
      None => {
        function_groups = (0..num_fns).map(|fn_id| vec![fn_id]).collect();
        for fn_id in 0..num_fns {
          let (mut members, input, _) =
            compile_grouped_function_chip(program, fn_id, &[fn_id])?;
          let compiled = members.pop().unwrap();
          names.push(compiled.layout.name.clone());
          circuits.push(input);
          compiled_slots[fn_id] = Some(compiled);
        }
      },
      Some(cfg) if cfg.max_members == 1 => {
        function_groups = (0..num_fns).map(|fn_id| vec![fn_id]).collect();
        for fn_id in 0..num_fns {
          let (mut members, input, _) =
            compile_grouped_function_chip(program, fn_id, &[fn_id])?;
          let compiled = members.pop().unwrap();
          names.push(compiled.layout.name.clone());
          circuits.push(input);
          compiled_slots[fn_id] = Some(compiled);
        }
      },
      Some(cfg) => {
        let program_no_memoize = program.program.no_memoize;
        let mut standalone_cache: Vec<
          Option<(CompiledFunction, CircuitInputs<Val>)>,
        > = Vec::with_capacity(num_fns);
        let mut infos = Vec::with_capacity(num_fns);

        let static_hot = if cfg.hot_row_counts.is_none() {
          compute_static_hot_functions(&program.program)
        } else {
          vec![false; num_fns]
        };

        for fn_id in 0..num_fns {
          let (mut members, input, total_pinned) =
            compile_grouped_function_chip(program, fn_id, &[fn_id])?;
          let compiled = members.pop().unwrap();
          let f = &program.program.functions[fn_id];
          let in_w = program.inputs[fn_id].width();
          let out_w = program.outputs[fn_id].width();
          let uses_push_log = f.is_mutable || program_no_memoize;
          let header_pinned = 1usize
            + usize::from(!uses_push_log)
            + if f.is_mutable { 2 } else { 0 }
            + in_w
            + out_w;
          let internal_pinned = total_pinned.saturating_sub(header_pinned);
          let pool_width = input.main_width.saturating_sub(total_pinned);
          let uses_slice = f.code.iter().any(|op| {
            matches!(
              op,
              Instruction::AllocSlice { .. }
                | Instruction::SliceRead { .. }
                | Instruction::SliceWrite { .. }
                | Instruction::SliceSub { .. }
            )
          });
          infos.push(StandaloneFnInfo {
            fn_id,
            is_mutable: f.is_mutable,
            uses_push_log,
            uses_slice,
            is_static_hot: static_hot[fn_id],
            in_w,
            out_w,
            standalone_main_width: input.main_width,
            internal_pinned,
            pool_width,
          });
          standalone_cache.push(Some((compiled, input)));
        }

        function_groups = plan_function_groups(&infos, cfg);

        for (gi, group) in function_groups.iter().enumerate() {
          if group.len() == 1 {
            let fn_id = group[0];
            let (mut compiled, input) = standalone_cache[fn_id].take().unwrap();
            compiled.layout.circuit_index = gi;
            names.push(compiled.layout.name.clone());
            circuits.push(input);
            compiled_slots[fn_id] = Some(compiled);
          } else {
            let (members, input, _) =
              compile_grouped_function_chip(program, gi, group)?;
            let first_name = &program.program.functions[group[0]].name;
            names.push(format!(
              "<group:{gi}:{first_name}+{}fns>",
              group.len() - 1
            ));
            circuits.push(input);
            for compiled in members {
              let fn_id = compiled.layout.fn_id;
              compiled_slots[fn_id] = Some(compiled);
            }
          }
        }
      },
    }

    let compiled_functions: Vec<CompiledFunction> =
      compiled_slots.into_iter().map(Option::unwrap).collect();

    // 2. Fixed table circuits (for any static `Map`s in the program).
    let fixed_table_offset = circuits.len();
    let fixed_tables = build_fixed_tables(program, &mut circuits, &mut names)?;

    // 3. Immutable `<ROM:w>` scalar circuits.
    let rom_widths = program.rom_widths();
    let rom_offset = circuits.len();
    for &w in &rom_widths {
      circuits.push(build_rom_circuit(w)?);
      names.push(format!("<ROM:{w}>"));
    }

    // 4. Mutable sorted `<MEM_TRACE:w>` circuits.
    let ram_widths = program.ram_widths().to_vec();
    let mem_trace_offset = circuits.len();
    for &w in &ram_widths {
      circuits.push(build_mem_trace_circuit(w)?);
      names.push(format!("<MEM_TRACE:{w}>"));
    }

    // 5. Mutable `<SLICE_INIT:w>` circuits (one per width used by `AllocSlice`).
    let slice_widths = program.slice_widths().to_vec();
    let slice_init_offset = circuits.len();
    for &w in &slice_widths {
      circuits.push(build_slice_init_circuit(w)?);
      names.push(format!("<SLICE_INIT:{w}>"));
    }

    // 6. `<RANGE16>` fixed preprocessed circuit (height 2^16 = 65536).
    let range16_circuit = if !ram_widths.is_empty()
      || !slice_widths.is_empty()
      || program.has_slice_sub()
    {
      let idx = circuits.len();
      circuits.push(build_range16_circuit());
      names.push("<RANGE16>".into());
      Some(idx)
    } else {
      None
    };

    let (system, key) = build_system_with_fri(
      circuits,
      &names,
      parameters.commitment(),
      parameters.fri(),
      None,
      super::LookupGroupPolicy::FftDominance,
      false,
    )?;

    Ok(Self {
      program,
      system,
      key,
      names,
      functions: compiled_functions,
      function_groups,
      fixed_tables,
      fixed_table_offset,
      rom_widths,
      rom_offset,
      ram_widths,
      mem_trace_offset,
      slice_widths,
      slice_init_offset,
      range16_circuit,
      parameters,
      enforce_floor,
    })
  }

  pub const fn system(&self) -> &System<GoldilocksBlake3V6Config> {
    &self.system
  }

  pub const fn parameters(&self) -> Parameters {
    self.parameters
  }

  pub fn circuit_names(&self) -> &[String] {
    &self.names
  }

  pub fn circuit_index(&self, name: &str) -> Option<usize> {
    self.names.iter().position(|n| n == name)
  }

  pub fn function_layout(&self, fn_id: usize) -> Option<&FunctionChipLayout> {
    self.functions.get(fn_id).map(|f| &f.layout)
  }

  /// Function-ID groups mapped 1-to-1 to function circuits
  /// `0..self.num_function_circuits()`.
  pub fn function_groups(&self) -> &[Vec<usize>] {
    &self.function_groups
  }

  /// Number of function circuits (smaller than `program.functions.len()` when
  /// multi-function grouping is active).
  pub fn num_function_circuits(&self) -> usize {
    self.function_groups.len()
  }

  pub fn rom_circuit_index(&self, width: usize) -> Option<usize> {
    self.rom_widths.binary_search(&width).ok().map(|i| self.rom_offset + i)
  }

  pub fn mem_trace_circuit_index(&self, width: usize) -> Option<usize> {
    self
      .ram_widths
      .binary_search(&width)
      .ok()
      .map(|i| self.mem_trace_offset + i)
  }

  pub fn slice_init_circuit_index(&self, width: usize) -> Option<usize> {
    self
      .slice_widths
      .binary_search(&width)
      .ok()
      .map(|i| self.slice_init_offset + i)
  }

  pub const fn range16_circuit_index(&self) -> Option<usize> {
    self.range16_circuit
  }

  /// Build the public claim vector for an execution of `entry`:
  /// - Mutable entry: `[CALL, entry_id, t_in=0, args..., t_out=final_clock, output...]`
  /// - Pure entry: `[CALL, entry_id, args..., output...]`
  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
  ) -> Result<Vec<Val>, String> {
    let fn_id = self.program.entry(entry)?.function;
    self.program.inputs[fn_id].validate(args, self.program.field)?;
    self.program.outputs[fn_id].validate(output, self.program.field)?;
    if self.program.is_mutable(fn_id) {
      if final_clock >= MAX_CLOCK_EXCLUSIVE {
        return Err("final_clock exceeds 32-bit timestamp bound".into());
      }
      let mut claim = Vec::with_capacity(4 + args.len() + output.len());
      claim.push(Val::from_u64(CALL));
      claim.push(Val::from_usize(fn_id));
      claim.push(Val::ZERO); // t_in = 0
      claim.extend(args.iter().copied().map(B::into_stark));
      claim.push(Val::from_u64(final_clock));
      claim.extend(output.iter().copied().map(B::into_stark));
      Ok(claim)
    } else {
      let mut claim = Vec::with_capacity(2 + args.len() + output.len());
      claim.push(Val::from_u64(CALL));
      claim.push(Val::from_usize(fn_id));
      claim.extend(args.iter().copied().map(B::into_stark));
      claim.extend(output.iter().copied().map(B::into_stark));
      Ok(claim)
    }
  }

  /// Generate all Stage-1 trace matrices linearly from an [`Execution`] record.
  ///
  /// Mutable function chips scan `record.mutable_queries` and `record.ram.log()`
  /// linearly without hash lookups; pure function chips read `record.queries`.
  pub fn build_traces(
    &self,
    record: &Execution<B>,
  ) -> Result<Vec<RowMajorMatrix<Val>>, String> {
    if record.final_clock >= MAX_CLOCK_EXCLUSIVE {
      return Err("final_clock exceeds 32-bit timestamp bound".into());
    }
    let mut range16_counts = if self.range16_circuit.is_some() {
      vec![0u64; RANGE16_HEIGHT]
    } else {
      Vec::new()
    };

    let mut traces = Vec::with_capacity(self.system.circuits.len());

    // 1. Function traces (one matrix per function group).
    let program_no_memoize = self.program.program.no_memoize;
    for group in &self.function_groups {
      let first = &self.functions[group[0]];
      let matrix = if first.layout.is_mutable {
        populate_grouped_mutable_function_trace(
          self.program,
          &self.functions,
          group,
          record,
          &mut range16_counts,
        )?
      } else if program_no_memoize {
        populate_grouped_push_pure_function_trace(
          self.program,
          &self.functions,
          group,
          record,
          &mut range16_counts,
        )?
      } else {
        populate_grouped_pure_function_trace(
          self.program,
          &self.functions,
          group,
          record,
          &mut range16_counts,
        )?
      };
      traces.push(matrix);
    }

    // 2. Fixed table traces.
    let num_fns = self.program.program.functions.len();
    for table in &self.fixed_tables {
      let mut values = Vec::with_capacity(table.height * table.maps.len());
      for row in 0..table.height {
        for &mi in &table.maps {
          let count = record
            .queries
            .fixed_counts(num_fns + mi)
            .and_then(|cs| cs.get(row).copied())
            .unwrap_or(0);
          values.push(Val::from_u64(count));
        }
      }
      traces.push(RowMajorMatrix::new(values, table.maps.len()));
    }
    debug_assert_eq!(
      traces.len(),
      self.fixed_table_offset + self.fixed_tables.len()
    );

    // 3. Immutable `<ROM:w>` traces.
    for &w in &self.rom_widths {
      traces.push(populate_rom_trace(record, w)?);
    }

    // 4. Mutable sorted `<MEM_TRACE:w>` traces.
    if !self.ram_widths.is_empty() {
      let mut width_events: Vec<Vec<usize>> =
        vec![Vec::new(); self.ram_widths.len()];
      for (ev_idx, h) in record.ram.log().headers().iter().enumerate() {
        let wi = self
          .ram_widths
          .binary_search(&h.width)
          .map_err(|_| format!("unexpected RAM event width {}", h.width))?;
        width_events[wi].push(ev_idx);
      }
      for (&w, ev_indices) in self.ram_widths.iter().zip(&width_events) {
        traces.push(populate_mem_trace(
          record,
          w,
          ev_indices,
          &mut range16_counts,
        )?);
      }
    } else if !record.ram.log().is_empty() {
      return Err("unexpected RAM events in program without RAM widths".into());
    }

    // 5. Mutable `<SLICE_INIT:w>` traces.
    for &w in &self.slice_widths {
      traces.push(populate_slice_init_trace(record, w)?);
    }

    // 6. `<RANGE16>` trace.
    if self.range16_circuit.is_some() {
      let values: Vec<Val> =
        range16_counts.into_iter().map(Val::from_u64).collect();
      traces.push(RowMajorMatrix::new(values, 1));
    }

    Ok(traces)
  }

  /// Generate traces from `record` and prove them with real `multi-stark`.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    record: &Execution<B>,
  ) -> Result<Proof, String> {
    let traces = self.build_traces(record)?;
    self.prove_traces(entry, args, &record.output, record.final_clock, traces)
  }

  /// Prove prebuilt (or adversarially tampered) Stage-1 trace matrices.
  ///
  /// Uses `SystemWitness::from_stage_1` so callers (including negative-control
  /// tampering tests) can pass modified trace matrices and test that [`Self::verify`]
  /// cryptographically rejects them.
  pub fn prove_traces(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<Proof, String> {
    let claim = self.claim(entry, args, output, final_clock)?;
    self.check_trace_shapes(&traces)?;
    let witness = SystemWitness::from_stage_1(traces, &self.system);
    Ok(self.system.prove(&self.key, &claim, witness))
  }

  /// Cryptographically verify a proof against the trusted compiled system and
  /// public claim `(entry, args, output, final_clock)`.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    final_clock: u64,
    proof: &Proof,
  ) -> Result<(), String> {
    let claim = self.claim(entry, args, output, final_clock)?;
    check_system_shape(&self.system, &proof.active, &proof.log_degrees)?;
    if self.enforce_floor {
      stark_key::security::check_shard_htensor_cap(
        &self.system,
        &proof.active,
        &proof.log_degrees,
        self.parameters.log_blowup,
        stark_key::security::DEFAULT_HTENSOR_CAP,
      )?;
    }
    self
      .system
      .verify(&claim, proof)
      .map_err(|e| format!("STARK verification failed: {e:?}"))
  }

  fn check_trace_shapes(
    &self,
    traces: &[RowMajorMatrix<Val>],
  ) -> Result<(), String> {
    if traces.len() != self.system.circuits.len() {
      return Err("wrong circuit count".into());
    }
    let mut active = Vec::with_capacity(traces.len());
    let mut degrees = Vec::new();
    for (trace, circuit) in traces.iter().zip(&self.system.circuits) {
      let height = trace.height();
      if trace.width != circuit.main_width
        || !trace.values.len().is_multiple_of(trace.width)
        || (height != 0 && !height.is_power_of_two())
      {
        return Err("invalid main trace shape".into());
      }
      active.push(height != 0);
      if height != 0 {
        degrees.push(
          u8::try_from(height.ilog2())
            .map_err(|_e| "trace height log overflow")?,
        );
      }
    }
    check_system_shape(&self.system, &active, &degrees)
  }
}

// ---------------------------------------------------------------------------
// Auxiliary circuit builders: <ROM:w>, <MEM_TRACE:w>, <SLICE_INIT:w>, <RANGE16>, fixed tables

fn build_rom_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // Scalar layout: [count, active, addr, payload_0..payload_{w-1}].
  let width = payload_width
    .checked_add(3)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("ROM too wide")?;
  let count = main_var(0);
  let active = main_var(1);
  let address = main_var(2);
  let mut args =
    vec![constant(ROM), constant(payload_width as u64), address.clone()];
  args.extend((3..width).map(main_var));
  let transition = Expr::IsTransition * Expr::main_next(1);
  let constraints = vec![
    active.clone() * (active.clone() - constant(1)),
    count.clone() * (constant(1) - active.clone()),
    Expr::IsFirstRow * address.clone(),
    transition.clone() * (active - constant(1)),
    transition * (Expr::main_next(2) - address - constant(1)),
  ];
  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups: vec![Lookup::pull(count, args)],
    ..Default::default()
  })
}

fn build_mem_trace_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // Sorted `<MEM_TRACE:w>` layout (width = w + 7, 32-bit clock K = 32):
  //   0: active
  //   1: addr
  //   2: ts
  //   3: is_read
  //   4: is_write
  //   5: d0   (low 16-bit limb of ts' - ts - 1 when same_addr == 1)
  //   6: d1   (high 16-bit limb of ts' - ts - 1 when same_addr == 1)
  //   7..7+w: val_0..val_{w-1}
  let width = payload_width
    .checked_add(7)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("MEM_TRACE too wide")?;

  let active = main_var(0);
  let addr = main_var(1);
  let ts = main_var(2);
  let is_read = main_var(3);
  let is_write = main_var(4);
  let d0 = main_var(5);
  let d1 = main_var(6);

  let next_active = Expr::main_next(0);
  let next_addr = Expr::main_next(1);
  let next_ts = Expr::main_next(2);
  let next_is_read = Expr::main_next(3);
  let next_is_write = Expr::main_next(4);
  let next_d0 = Expr::main_next(5);
  let next_d1 = Expr::main_next(6);

  // Degree-1 derived selectors & opcode:
  let is_alloc = active.clone() - is_read.clone() - is_write.clone();
  let same_addr = is_read.clone() + is_write.clone();
  let op = is_read.clone() + constant(2) * is_write.clone();
  let next_is_alloc =
    next_active.clone() - next_is_read.clone() - next_is_write.clone();
  let next_same_addr = next_is_read.clone() + next_is_write;

  let mut constraints = Vec::with_capacity(9 + payload_width);
  // 1..4: Booleanity & mutual exclusivity (`active=0 => is_read=is_write=0`,
  //       `active=1 => exactly one of {is_alloc, is_read, is_write} is 1`).
  constraints.push(active.clone() * (active.clone() - constant(1)));
  constraints.push(is_read * (main_var(3) - constant(1)));
  constraints.push(is_write * (main_var(4) - constant(1)));
  constraints.push(is_alloc.clone() * (is_alloc - constant(1)));
  // 5..6: First row starts at addr = 0 with Alloc (same_addr = 0).
  constraints.push(Expr::IsFirstRow * addr.clone());
  constraints.push(Expr::IsFirstRow * same_addr.clone());
  // 7: Active prefix (no 0 -> 1 transition).
  constraints.push(
    Expr::IsTransition * next_active.clone() * (active.clone() - constant(1)),
  );
  // 8: Address advances by +1 on Alloc and stays constant on Read/Write.
  constraints.push(
    Expr::IsTransition
      * next_active
      * (next_addr - addr.clone() - next_is_alloc),
  );
  // 9: Strict 32-bit chronological ordering on same address.
  constraints.push(
    Expr::IsTransition
      * next_same_addr
      * (next_ts
        - ts.clone()
        - constant(1)
        - next_d0
        - constant(65536) * next_d1),
  );
  // 10: Read-after-write payload consistency.
  for j in 0..payload_width {
    let col = 7 + j;
    let col_u32 = u32::try_from(col).map_err(|_e| "MEM_TRACE col overflow")?;
    constraints.push(
      Expr::IsTransition
        * next_is_read.clone()
        * (Expr::main_next(col_u32) - main_var(col)),
    );
  }

  let mut ram_args = Vec::with_capacity(5 + payload_width);
  ram_args.push(constant(RAM));
  ram_args.push(constant(payload_width as u64));
  ram_args.push(addr);
  ram_args.push(ts);
  ram_args.push(op);
  ram_args.extend((7..width).map(main_var));

  let lookups = vec![
    Lookup::pull(active, ram_args),
    Lookup::push(same_addr.clone(), vec![constant(RANGE16), d0]),
    Lookup::push(same_addr, vec![constant(RANGE16), d1]),
  ];

  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups,
    ..Default::default()
  })
}

fn build_slice_init_circuit(
  payload_width: usize,
) -> Result<CircuitInputs<Val>, String> {
  // [active, is_start, is_end, cur_addr, rem, cur_ts, inv_rem_m1, init_0..init_{w-1}].
  let width = payload_width
    .checked_add(7)
    .filter(|&w| u32::try_from(w).is_ok())
    .ok_or("SLICE_INIT too wide")?;
  let active = main_var(0);
  let is_start = main_var(1);
  let is_end = main_var(2);
  let cur_addr = main_var(3);
  let rem = main_var(4);
  let cur_ts = main_var(5);
  let inv_rem_m1 = main_var(6);

  let next_active = Expr::main_next(0);
  let next_is_start = Expr::main_next(1);
  let next_cur_addr = Expr::main_next(3);
  let next_rem = Expr::main_next(4);
  let next_cur_ts = Expr::main_next(5);

  // Given active, is_end ∈ {0, 1} and (1 - active) * is_end = 0,
  // `cont = active - is_end` equals `active * (1 - is_end)` at degree 1.
  let cont = active.clone() - is_end.clone();
  let rem_m1 = rem.clone() - constant(1);

  let mut constraints = vec![
    active.clone() * (active.clone() - constant(1)),
    is_start.clone() * (is_start.clone() - constant(1)),
    is_end.clone() * (is_end.clone() - constant(1)),
    (constant(1) - active.clone()) * is_start.clone(),
    (constant(1) - active.clone()) * is_end.clone(),
    is_end.clone() * rem_m1.clone(),
    cont.clone() * (constant(1) - rem_m1 * inv_rem_m1),
    Expr::IsFirstRow * (active.clone() - is_start.clone()),
    Expr::IsLastRow * cont.clone(),
    Expr::IsTransition
      * (next_active * (constant(1) - next_is_start) - cont.clone()),
    Expr::IsTransition
      * cont.clone()
      * (next_cur_addr - cur_addr.clone() - constant(1)),
    Expr::IsTransition
      * cont.clone()
      * (next_cur_ts - cur_ts.clone() - constant(1)),
    Expr::IsTransition * cont.clone() * (next_rem - rem.clone() + constant(1)),
  ];
  for j in 0..payload_width {
    let col = 7 + j;
    let col_u32 = u32::try_from(col).map_err(|_e| "SLICE_INIT col overflow")?;
    constraints.push(
      Expr::IsTransition
        * cont.clone()
        * (Expr::main_next(col_u32) - main_var(col)),
    );
  }

  let mut slice_args = Vec::with_capacity(6 + payload_width);
  slice_args.push(constant(SLICE_INIT));
  slice_args.push(constant(payload_width as u64));
  slice_args.push(cur_ts.clone());
  slice_args.push(rem.clone());
  slice_args.extend((7..width).map(main_var));
  slice_args.push(cur_addr.clone());
  slice_args.push(cur_ts.clone() + rem);

  let mut ram_args = Vec::with_capacity(5 + payload_width);
  ram_args.push(constant(RAM));
  ram_args.push(constant(payload_width as u64));
  ram_args.push(cur_addr);
  ram_args.push(cur_ts);
  ram_args.push(constant(0)); // op = 0 (Alloc)
  ram_args.extend((7..width).map(main_var));

  let lookups =
    vec![Lookup::pull(is_start, slice_args), Lookup::push(active, ram_args)];
  Ok(CircuitInputs {
    main_width: width,
    constraints,
    lookups,
    ..Default::default()
  })
}

fn build_range16_circuit() -> CircuitInputs<Val> {
  let prep_values: Vec<Val> =
    (0..RANGE16_HEIGHT).map(Val::from_usize).collect();
  let preprocessed = RowMajorMatrix::new(prep_values, 1);
  let lookups = vec![Lookup::pull(
    main_var(0),
    vec![constant(RANGE16), Expr::preprocessed(0)],
  )];
  CircuitInputs {
    main_width: 1,
    preprocessed: Some(preprocessed),
    constraints: vec![],
    lookups,
    ..Default::default()
  }
}

fn build_fixed_tables<B: WitnessField>(
  checked: &CheckedProgram<B>,
  circuits: &mut Vec<CircuitInputs<Val>>,
  names: &mut Vec<String>,
) -> Result<Vec<FixedTableSpec>, String> {
  let program = &checked.program;
  let mut groups: Vec<(usize, Vec<usize>)> = vec![];
  for (id, map) in program.maps.iter().enumerate() {
    if let Some((_, maps)) = groups.iter_mut().find(|(input, _)| {
      program.tables[*input].rows.len() == program.tables[map.input].rows.len()
    }) {
      maps.push(id);
    } else {
      groups.push((map.input, vec![id]));
    }
  }
  let mut specs = Vec::with_capacity(groups.len());
  for (input_id, maps) in groups {
    let input = &program.tables[input_id];
    let real_height = input.rows.len();
    let height =
      if real_height == 0 { 0 } else { real_height.next_power_of_two() };
    let mut width = 1usize;
    let mut columns: Vec<(usize, usize, usize)> = vec![];
    let mut lookups = vec![];
    let mut constraints = vec![];
    for (col, &mi) in maps.iter().enumerate() {
      let map = &program.maps[mi];
      let in_w = checked.inputs[program.functions.len() + mi].width();
      let out_w = checked.outputs[program.functions.len() + mi].width();
      let mut offsets = [0usize; 2];
      for ((table, size), offset) in
        [(map.input, in_w), (map.output, out_w)].into_iter().zip(&mut offsets)
      {
        *offset = if let Some((_, start, _)) =
          columns.iter().find(|(id, _, _)| *id == table)
        {
          *start
        } else {
          let start = width;
          width =
            width.checked_add(size).ok_or("fixed table width overflow")?;
          columns.push((table, start, size));
          start
        };
      }
      let mut args =
        vec![constant(CALL), constant((program.functions.len() + mi) as u64)];
      if height == 0 {
        args.resize(2 + in_w + out_w, constant(0));
        constraints.push(main_var(col));
      } else {
        for (start, len) in [(offsets[0], in_w), (offsets[1], out_w)] {
          let s =
            u32::try_from(start).map_err(|_e| "fixed table col overflow")?;
          let e = u32::try_from(start + len)
            .map_err(|_e| "fixed table col overflow")?;
          args.extend((s..e).map(Expr::preprocessed));
        }
      }
      lookups.push(Lookup::pull(main_var(col), args));
    }
    let preprocessed = if height == 0 {
      None
    } else {
      let mut values = Vec::with_capacity(height * width);
      for row in 0..height {
        let row = if row < real_height { row } else { 0 };
        values.push(Val::ONE);
        for &(id, _, _) in &columns {
          values.extend(
            program.tables[id].rows[row].iter().copied().map(Val::from_u64),
          );
        }
      }
      Some(RowMajorMatrix::new(values, width))
    };
    circuits.push(CircuitInputs {
      main_width: maps.len(),
      preprocessed,
      constraints,
      lookups,
      ..Default::default()
    });
    names.push(format!("<table:{}>", input.name));
    specs.push(FixedTableSpec { maps, height });
  }
  Ok(specs)
}

// ---------------------------------------------------------------------------
// Bytecode-to-AIR compiler for one function (pure or mutable)

struct RawBlock {
  pcs: Vec<usize>,
  succs: Vec<usize>,
}

fn build_cfg(f: &Function<u64>) -> Result<Vec<RawBlock>, String> {
  let n = f.code.len();
  if n == 0 {
    return Err("empty function bytecode".into());
  }
  // 1. Forward reachability from PC 0.
  let mut reachable = vec![false; n];
  let mut stack = vec![0usize];
  while let Some(pc) = stack.pop() {
    if pc >= n || reachable[pc] {
      continue;
    }
    reachable[pc] = true;
    match &f.code[pc] {
      Instruction::Ret { .. } | Instruction::Fail { .. } => {},
      Instruction::Jump { target } => stack.push(*target),
      Instruction::Branch { tests, otherwise } => {
        if !tests.is_empty() {
          stack.push(*otherwise);
        }
        stack.push(pc + 1);
      },
      _ => stack.push(pc + 1),
    }
  }

  // 2. Basic block leaders among reachable PCs.
  let mut is_leader = vec![false; n];
  is_leader[0] = true;
  for pc in 0..n {
    if !reachable[pc] {
      continue;
    }
    match &f.code[pc] {
      Instruction::Jump { target } => {
        if *target < n {
          is_leader[*target] = true;
        }
      },
      Instruction::Branch { tests, otherwise } if !tests.is_empty() => {
        if pc + 1 < n {
          is_leader[pc + 1] = true;
        }
        if *otherwise < n {
          is_leader[*otherwise] = true;
        }
      },
      _ => {},
    }
  }

  let leaders: Vec<usize> =
    (0..n).filter(|&pc| reachable[pc] && is_leader[pc]).collect();
  let mut leader_to_block = FxHashMap::default();
  for (bi, &pc) in leaders.iter().enumerate() {
    leader_to_block.insert(pc, bi);
  }

  let mut blocks = Vec::with_capacity(leaders.len());
  for &start in &leaders {
    let mut pcs = Vec::new();
    let mut pc = start;
    let succs = loop {
      pcs.push(pc);
      match &f.code[pc] {
        Instruction::Ret { .. } | Instruction::Fail { .. } => break vec![],
        Instruction::Jump { target } => {
          break vec![leader_to_block[target]];
        },
        Instruction::Branch { tests, otherwise } if !tests.is_empty() => {
          break vec![leader_to_block[&(pc + 1)], leader_to_block[otherwise]];
        },
        _ => {
          let next = pc + 1;
          if next < n && is_leader[next] {
            break vec![leader_to_block[&next]];
          }
          pc = next;
        },
      }
    };
    blocks.push(RawBlock { pcs, succs });
  }
  Ok(blocks)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VColKind {
  Pinned,
  Poolable,
}

struct VColAlloc {
  kinds: Vec<VColKind>,
}

impl VColAlloc {
  fn new() -> Self {
    Self { kinds: Vec::new() }
  }

  fn alloc_pinned(&mut self) -> usize {
    let c = self.kinds.len();
    self.kinds.push(VColKind::Pinned);
    c
  }

  fn alloc_poolable(&mut self) -> usize {
    let c = self.kinds.len();
    self.kinds.push(VColKind::Poolable);
    c
  }

  fn len(&self) -> usize {
    self.kinds.len()
  }
}

#[derive(Clone, Debug)]
struct VPhi {
  dest: usize,
  /// `(pred_block, flow_expr, value_expr)`. Block IDs are raw during lowering,
  /// then remapped to dense live block indices.
  sources: Vec<(usize, AffineExpr, AffineExpr)>,
}

#[derive(Clone, Debug)]
enum VOp {
  EvalAffine {
    dest_col: usize,
    expr: AffineExpr,
  },
  Mul {
    dest_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  Div {
    dest_col: usize,
    inv_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  EqTest {
    dest_col: usize,
    inv_col: usize,
    left: AffineExpr,
    right: AffineExpr,
  },
  GuardEq {
    lhs: AffineExpr,
    rhs: AffineExpr,
  },
  AssertNeq {
    expr: AffineExpr,
    value: u64,
    inv_col: usize,
  },
  AssertNotAllEq {
    tests: Vec<BranchMultiTest>,
  },
  Store {
    values: Vec<AffineExpr>,
    addr_col: usize,
  },
  Load {
    width: usize,
    pointer: AffineExpr,
    dest_cols: Vec<usize>,
  },
  Alloc {
    width: usize,
    addr_col: usize,
  },
  Read {
    width: usize,
    dest_cols: Vec<usize>,
  },
  Write {
    width: usize,
  },
  AllocSlice {
    width: usize,
    len: AffineExpr,
    cur_ts: AffineExpr,
    is_zero_len_col: usize,
    non_empty_col: usize,
    inv_len_col: usize,
    base_col: usize,
    t_after_col: usize,
  },
  SliceRead {
    width: usize,
    base: AffineExpr,
    len: AffineExpr,
    index: AffineExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
    dest_cols: Vec<usize>,
  },
  SliceWrite {
    width: usize,
    base: AffineExpr,
    len: AffineExpr,
    index: AffineExpr,
    idx_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    eff_addr_col: usize,
  },
  SliceSub {
    base: AffineExpr,
    parent_len: AffineExpr,
    start: AffineExpr,
    new_len: AffineExpr,
    start_limb_cols: [usize; 3],
    new_len_limb_cols: [usize; 3],
    rem_limb_cols: [usize; 3],
    is_zero_new_col: usize,
    non_empty_new_col: usize,
    inv_new_col: usize,
    out_base_col: usize,
  },
  CallPure {
    callee: usize,
    args: Vec<AffineExpr>,
    dest_cols: Vec<usize>,
  },
  CallPurePush {
    callee: usize,
    dest_cols: Vec<usize>,
  },
  CallMutable {
    callee: usize,
    t_out_col: usize,
    dest_cols: Vec<usize>,
  },
  Hint {
    pc: usize,
    key: Vec<AffineExpr>,
    dest_cols: Vec<usize>,
  },
}

#[derive(Clone, Debug)]
struct VLookup {
  block: usize,
  is_push: bool,
  bus_tag: u64,
  sub_tag: u64,
  enable: AffineExpr,
  args: Vec<AffineExpr>,
}

#[derive(Clone, Debug)]
struct VBlock {
  sel: AffineExpr,
  sel_mat: Option<(usize, AffineExpr)>,
  phis: Vec<VPhi>,
  ops: Vec<VOp>,
  term: BlockTerm,
}

#[derive(Clone, Debug)]
struct PoolSlot {
  phys_col: usize,
  touch: BitSet,
  conflict: BitSet,
}

fn compute_must_fail_blocks(
  f: &Function<u64>,
  raw_blocks: &[RawBlock],
) -> Vec<bool> {
  let num_blocks = raw_blocks.len();
  let mut must_fail = vec![false; num_blocks];

  for (bi, raw) in raw_blocks.iter().enumerate() {
    let mut local_const: Vec<Option<Val>> = vec![None; f.registers];
    for &pc in &raw.pcs {
      match &f.code[pc] {
        Instruction::Literal { dest, value } => {
          local_const[*dest] = Some(Val::from_u64(*value));
        },
        Instruction::Copy { dest, source } => {
          let vals: Vec<Option<Val>> =
            source.iter().map(|&r| local_const[r]).collect();
          for (&d, v) in dest.iter().zip(vals) {
            local_const[d] = v;
          }
        },
        Instruction::Neg { dest, source } => {
          local_const[*dest] = local_const[*source].map(|v| Val::ZERO - v);
        },
        Instruction::Binary { dest, operator, left, right } => {
          local_const[*dest] = match (local_const[*left], local_const[*right]) {
            (Some(a), Some(b)) => match operator {
              Binary::Add => Some(a + b),
              Binary::Sub => Some(a - b),
              Binary::Mul => Some(a * b),
              Binary::Div => {
                if b == Val::ZERO {
                  must_fail[bi] = true;
                  break;
                }
                Some(a * NativeField::<Val>::new().inverse(b).unwrap())
              },
            },
            _ => None,
          };
        },
        Instruction::Fail { .. } => {
          must_fail[bi] = true;
          break;
        },
        Instruction::AssertEq { left, right, .. } => {
          for (&l, &r) in left.iter().zip(right) {
            if let (Some(a), Some(b)) = (local_const[l], local_const[r])
              && a != b
            {
              must_fail[bi] = true;
              break;
            }
          }
          if must_fail[bi] {
            break;
          }
        },
        Instruction::Guard { tests, .. } => {
          for &(r, v) in tests {
            if let Some(a) = local_const[r]
              && a != Val::from_u64(v)
            {
              must_fail[bi] = true;
              break;
            }
          }
          if must_fail[bi] {
            break;
          }
        },
        Instruction::PtrEq { dest, .. }
        | Instruction::MutPtrEq { dest, .. }
        | Instruction::Store { dest, .. }
        | Instruction::Alloc { dest, .. }
        | Instruction::SliceLen { dest, .. } => {
          local_const[*dest] = None;
        },
        Instruction::Load { dest, .. }
        | Instruction::Read { dest, .. }
        | Instruction::AllocSlice { dest, .. }
        | Instruction::SliceRead { dest, .. }
        | Instruction::SliceSub { dest, .. }
        | Instruction::Call { dest, .. }
        | Instruction::Hint { dest, .. } => {
          for &d in dest {
            local_const[d] = None;
          }
        },
        Instruction::Write { .. }
        | Instruction::SliceWrite { .. }
        | Instruction::Branch { .. }
        | Instruction::Jump { .. }
        | Instruction::Ret { .. } => {},
      }
    }
  }

  for bi in (0..num_blocks).rev() {
    if !must_fail[bi]
      && !raw_blocks[bi].succs.is_empty()
      && raw_blocks[bi].succs.iter().all(|&s| must_fail[s])
    {
      must_fail[bi] = true;
    }
  }
  must_fail
}

fn compute_live_in_regs(
  f: &Function<u64>,
  raw_blocks: &[RawBlock],
  must_fail: &[bool],
) -> Vec<Vec<bool>> {
  let num_blocks = raw_blocks.len();
  let mut live_in = vec![vec![false; f.registers]; num_blocks];

  for bi in (0..num_blocks).rev() {
    if must_fail[bi] {
      continue;
    }
    let mut live = vec![false; f.registers];
    for &s in &raw_blocks[bi].succs {
      if !must_fail[s] {
        for (dst, &src) in live.iter_mut().zip(&live_in[s]) {
          *dst |= src;
        }
      }
    }
    for &pc in raw_blocks[bi].pcs.iter().rev() {
      match &f.code[pc] {
        Instruction::Literal { dest, .. } => {
          live[*dest] = false;
        },
        Instruction::Copy { dest, source } => {
          for &d in dest {
            live[d] = false;
          }
          for &s in source {
            live[s] = true;
          }
        },
        Instruction::Neg { dest, source } => {
          live[*dest] = false;
          live[*source] = true;
        },
        Instruction::Binary { dest, left, right, .. }
        | Instruction::PtrEq { dest, left, right }
        | Instruction::MutPtrEq { dest, left, right } => {
          live[*dest] = false;
          live[*left] = true;
          live[*right] = true;
        },
        Instruction::Guard { tests, .. }
        | Instruction::Branch { tests, .. } => {
          for &(r, _) in tests {
            live[r] = true;
          }
        },
        Instruction::Jump { .. } | Instruction::Fail { .. } => {},
        Instruction::Call { args, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          for &a in args {
            live[a] = true;
          }
        },
        Instruction::Store { value, dest, .. } => {
          live[*dest] = false;
          for &v in value {
            live[v] = true;
          }
        },
        Instruction::Load { pointer, dest, .. }
        | Instruction::Read { pointer, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          live[*pointer] = true;
        },
        Instruction::Hint { key, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          for &k in key {
            live[k] = true;
          }
        },
        Instruction::AssertEq { left, right, .. } => {
          for &l in left {
            live[l] = true;
          }
          for &r in right {
            live[r] = true;
          }
        },
        Instruction::Ret { value } => {
          for &v in value {
            live[v] = true;
          }
        },
        Instruction::Alloc { values, dest, .. } => {
          live[*dest] = false;
          for &v in values {
            live[v] = true;
          }
        },
        Instruction::Write { pointer, values, .. } => {
          live[*pointer] = true;
          for &v in values {
            live[v] = true;
          }
        },
        Instruction::AllocSlice { init, len, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          for &v in init {
            live[v] = true;
          }
          live[*len] = true;
        },
        Instruction::SliceLen { slice, dest, .. } => {
          live[*dest] = false;
          for &s in slice {
            live[s] = true;
          }
        },
        Instruction::SliceRead { slice, index, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          for &s in slice {
            live[s] = true;
          }
          live[*index] = true;
        },
        Instruction::SliceWrite { slice, index, values, .. } => {
          for &s in slice {
            live[s] = true;
          }
          live[*index] = true;
          for &v in values {
            live[v] = true;
          }
        },
        Instruction::SliceSub { slice, start, len, dest, .. } => {
          for &d in dest {
            live[d] = false;
          }
          for &s in slice {
            live[s] = true;
          }
          live[*start] = true;
          live[*len] = true;
        },
      }
    }
    live_in[bi] = live;
  }
  live_in
}

fn replace_expr_with_const(
  env: &mut [Option<AffineExpr>],
  target: &AffineExpr,
  val: Val,
) {
  let c = AffineExpr::from_val(val);
  for slot in env.iter_mut() {
    if slot.as_ref() == Some(target) {
      *slot = Some(c.clone());
    }
  }
}

/// Evaluate branch `tests` against `env`:
/// - returns `None` if statically unsatisfiable (constant mismatch or
///   contradictory tests on the same affine expression),
/// - otherwise returns `Some(dyn_tests)` sorted canonically by `AffineExpr`
///   with duplicate `(expr, val)` tests removed.
fn canonicalize_branch_tests(
  tests: &[(usize, u64)],
  env: &[Option<AffineExpr>],
) -> Option<Vec<(AffineExpr, u64)>> {
  let mut dyn_tests: Vec<(AffineExpr, u64)> = Vec::new();
  for &(reg, val) in tests {
    let reg_expr = env[reg].as_ref().expect("defined reg").clone();
    let target = Val::from_u64(val);
    if let Some(c) = reg_expr.as_const() {
      if c != target {
        return None;
      }
    } else if let Some(&(_, prev_val)) =
      dyn_tests.iter().find(|(e, _)| *e == reg_expr)
    {
      if Val::from_u64(prev_val) != target {
        return None;
      }
    } else {
      dyn_tests.push((reg_expr, val));
    }
  }
  dyn_tests.sort_by(|a, b| a.0.cmp_canonical(&b.0));
  Some(dyn_tests)
}

/// Check if testing `expr == val` is an equality test against `{0, 1}` on a
/// virtual column provably constrained to `{0, 1}` whenever the current block
/// is active (or its affine complement `1 - col`).
///
/// Returns `Some((bool_vcol, expect_one))` where `expect_one == true` means
/// the branch is taken iff `bool_vcol == 1` (and `false` iff `bool_vcol == 0`).
fn as_known_bool_test(
  expr: &AffineExpr,
  val: u64,
  known_bool_vcols: &FxHashSet<usize>,
) -> Option<(usize, bool)> {
  let target = Val::from_u64(val);
  if target != Val::ZERO && target != Val::ONE {
    return None;
  }
  let target_is_one = target == Val::ONE;
  if let Some(c) = expr.as_single_col()
    && known_bool_vcols.contains(&c)
  {
    return Some((c, target_is_one));
  }
  let neg_one = Val::ZERO - Val::ONE;
  if expr.constant == Val::ONE
    && expr.terms.len() == 1
    && expr.terms[0].1 == neg_one
    && known_bool_vcols.contains(&expr.terms[0].0)
  {
    return Some((expr.terms[0].0, !target_is_one));
  }
  None
}

fn compute_mutual_exclusivity_local(
  vblocks: &[VBlock],
  offset: usize,
) -> Vec<Vec<bool>> {
  let n = vblocks.len();
  let mut incoming_conds: Vec<Vec<FxHashMap<usize, BitSet>>> =
    vec![Vec::new(); n];
  let mut block_conds: Vec<FxHashMap<usize, BitSet>> =
    vec![FxHashMap::default(); n];
  let mut switch_arity = vec![0usize; n];

  for (bi, blk) in vblocks.iter().enumerate() {
    if bi > 0 && !incoming_conds[bi].is_empty() {
      let first = &incoming_conds[bi][0];
      let rest = &incoming_conds[bi][1..];
      for (&sw, arms0) in first {
        if rest.iter().all(|m| m.contains_key(&sw)) {
          let mut merged = arms0.clone();
          for m in rest {
            merged.or_assign(&m[&sw]);
          }
          if merged.count_ones() < switch_arity[sw] {
            block_conds[bi].insert(sw, merged);
          }
        }
      }
    }

    match &blk.term {
      BlockTerm::Fallthrough { target } => {
        incoming_conds[*target - offset].push(block_conds[bi].clone());
      },
      BlockTerm::BranchSingle { taken_target, other_target, .. }
      | BlockTerm::BranchSingleBool { taken_target, other_target, .. }
      | BlockTerm::BranchMulti { taken_target, other_target, .. } => {
        switch_arity[bi] = 2;
        let mut c0 = block_conds[bi].clone();
        c0.insert(bi, BitSet::singleton(2, 0));
        incoming_conds[*taken_target - offset].push(c0);
        let mut c1 = block_conds[bi].clone();
        c1.insert(bi, BitSet::singleton(2, 1));
        incoming_conds[*other_target - offset].push(c1);
      },
      BlockTerm::SwitchExhaustive { cases, .. } => {
        let k = cases.len();
        switch_arity[bi] = k;
        for (arm, (_, target, _)) in cases.iter().enumerate() {
          let mut ca = block_conds[bi].clone();
          ca.insert(bi, BitSet::singleton(k, arm));
          incoming_conds[*target - offset].push(ca);
        }
      },
      BlockTerm::Ret { .. } | BlockTerm::Fail => {},
    }
  }

  let mut mutex = vec![vec![false; n]; n];
  for b1 in 0..n {
    for b2 in (b1 + 1)..n {
      let disjoint = block_conds[b1].iter().any(|(&sw, a1)| {
        block_conds[b2].get(&sw).is_some_and(|a2| !a1.intersects(a2))
      });
      if disjoint {
        mutex[b1][b2] = true;
        mutex[b2][b1] = true;
      }
    }
  }
  mutex
}

fn compute_grouped_mutual_exclusivity(
  vblocks: &[VBlock],
  member_ranges: &[std::ops::Range<usize>],
) -> (Vec<Vec<bool>>, Vec<BitSet>) {
  let n = vblocks.len();
  // Blocks from distinct member functions are ALWAYS pairwise mutually
  // exclusive (`sum(member_sel_m) = active in {0, 1}`).
  let mut mutex = vec![vec![true; n]; n];
  for range in member_ranges {
    let start = range.start;
    let local =
      compute_mutual_exclusivity_local(&vblocks[range.clone()], start);
    let len = range.len();
    for i in 0..len {
      for j in 0..len {
        mutex[start + i][start + j] = local[i][j];
      }
    }
  }

  let mut non_mutex_mask = Vec::with_capacity(n);
  for row in &mutex {
    let mut mask = BitSet::new(n);
    for (b2, &is_mutex) in row.iter().enumerate() {
      if !is_mutex {
        mask.set(b2);
      }
    }
    non_mutex_mask.push(mask);
  }
  (mutex, non_mutex_mask)
}

fn record_vop_touch(op: &VOp, bi: usize, touch: &mut [BitSet]) {
  match op {
    VOp::EvalAffine { dest_col, expr } => {
      touch[*dest_col].set(bi);
      expr.record_touch(bi, touch);
    },
    VOp::Mul { dest_col, left, right } => {
      touch[*dest_col].set(bi);
      left.record_touch(bi, touch);
      right.record_touch(bi, touch);
    },
    VOp::Div { dest_col, inv_col, left, right }
    | VOp::EqTest { dest_col, inv_col, left, right } => {
      touch[*dest_col].set(bi);
      touch[*inv_col].set(bi);
      left.record_touch(bi, touch);
      right.record_touch(bi, touch);
    },
    VOp::GuardEq { lhs, rhs } => {
      lhs.record_touch(bi, touch);
      rhs.record_touch(bi, touch);
    },
    VOp::AssertNeq { expr, inv_col, .. } => {
      expr.record_touch(bi, touch);
      touch[*inv_col].set(bi);
    },
    VOp::AssertNotAllEq { tests } => {
      for tc in tests {
        tc.reg.record_touch(bi, touch);
        touch[tc.inv_col].set(bi);
      }
    },
    VOp::Store { values, addr_col } => {
      for v in values {
        v.record_touch(bi, touch);
      }
      touch[*addr_col].set(bi);
    },
    VOp::Load { pointer, dest_cols, .. } => {
      pointer.record_touch(bi, touch);
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::Alloc { addr_col, .. } => {
      touch[*addr_col].set(bi);
    },
    VOp::Read { dest_cols, .. } => {
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::Write { .. } => {},
    VOp::AllocSlice {
      len,
      cur_ts,
      is_zero_len_col,
      non_empty_col,
      inv_len_col,
      base_col,
      t_after_col,
      ..
    } => {
      len.record_touch(bi, touch);
      cur_ts.record_touch(bi, touch);
      touch[*is_zero_len_col].set(bi);
      touch[*non_empty_col].set(bi);
      touch[*inv_len_col].set(bi);
      touch[*base_col].set(bi);
      touch[*t_after_col].set(bi);
    },
    VOp::SliceRead {
      base,
      len,
      index,
      idx_limb_cols,
      rem_limb_cols,
      eff_addr_col,
      dest_cols,
      ..
    } => {
      base.record_touch(bi, touch);
      len.record_touch(bi, touch);
      index.record_touch(bi, touch);
      for &c in idx_limb_cols.iter().chain(rem_limb_cols) {
        touch[c].set(bi);
      }
      touch[*eff_addr_col].set(bi);
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::SliceWrite {
      base,
      len,
      index,
      idx_limb_cols,
      rem_limb_cols,
      eff_addr_col,
      ..
    } => {
      base.record_touch(bi, touch);
      len.record_touch(bi, touch);
      index.record_touch(bi, touch);
      for &c in idx_limb_cols.iter().chain(rem_limb_cols) {
        touch[c].set(bi);
      }
      touch[*eff_addr_col].set(bi);
    },
    VOp::SliceSub {
      base,
      parent_len,
      start,
      new_len,
      start_limb_cols,
      new_len_limb_cols,
      rem_limb_cols,
      is_zero_new_col,
      non_empty_new_col,
      inv_new_col,
      out_base_col,
    } => {
      base.record_touch(bi, touch);
      parent_len.record_touch(bi, touch);
      start.record_touch(bi, touch);
      new_len.record_touch(bi, touch);
      for &c in
        start_limb_cols.iter().chain(new_len_limb_cols).chain(rem_limb_cols)
      {
        touch[c].set(bi);
      }
      touch[*is_zero_new_col].set(bi);
      touch[*non_empty_new_col].set(bi);
      touch[*inv_new_col].set(bi);
      touch[*out_base_col].set(bi);
    },
    VOp::CallPure { args, dest_cols, .. } => {
      for a in args {
        a.record_touch(bi, touch);
      }
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::CallPurePush { dest_cols, .. } => {
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::CallMutable { t_out_col, dest_cols, .. } => {
      touch[*t_out_col].set(bi);
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
    VOp::Hint { key, dest_cols, .. } => {
      for k in key {
        k.record_touch(bi, touch);
      }
      for &c in dest_cols {
        touch[c].set(bi);
      }
    },
  }
}

fn remap_vop(op: &mut VOp, map: &[usize]) {
  match op {
    VOp::EvalAffine { dest_col, expr } => {
      *dest_col = map[*dest_col];
      *expr = expr.remap_cols(map);
    },
    VOp::Mul { dest_col, left, right } => {
      *dest_col = map[*dest_col];
      *left = left.remap_cols(map);
      *right = right.remap_cols(map);
    },
    VOp::Div { dest_col, inv_col, left, right }
    | VOp::EqTest { dest_col, inv_col, left, right } => {
      *dest_col = map[*dest_col];
      *inv_col = map[*inv_col];
      *left = left.remap_cols(map);
      *right = right.remap_cols(map);
    },
    VOp::GuardEq { lhs, rhs } => {
      *lhs = lhs.remap_cols(map);
      *rhs = rhs.remap_cols(map);
    },
    VOp::AssertNeq { expr, inv_col, .. } => {
      *expr = expr.remap_cols(map);
      *inv_col = map[*inv_col];
    },
    VOp::AssertNotAllEq { tests } => {
      for tc in tests {
        tc.reg = tc.reg.remap_cols(map);
        tc.inv_col = map[tc.inv_col];
      }
    },
    VOp::Store { values, addr_col } => {
      for v in values {
        *v = v.remap_cols(map);
      }
      *addr_col = map[*addr_col];
    },
    VOp::Load { pointer, dest_cols, .. } => {
      *pointer = pointer.remap_cols(map);
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::Alloc { addr_col, .. } => {
      *addr_col = map[*addr_col];
    },
    VOp::Read { dest_cols, .. } => {
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::Write { .. } => {},
    VOp::AllocSlice {
      len,
      cur_ts,
      is_zero_len_col,
      non_empty_col,
      inv_len_col,
      base_col,
      t_after_col,
      ..
    } => {
      *len = len.remap_cols(map);
      *cur_ts = cur_ts.remap_cols(map);
      *is_zero_len_col = map[*is_zero_len_col];
      *non_empty_col = map[*non_empty_col];
      *inv_len_col = map[*inv_len_col];
      *base_col = map[*base_col];
      *t_after_col = map[*t_after_col];
    },
    VOp::SliceRead {
      base,
      len,
      index,
      idx_limb_cols,
      rem_limb_cols,
      eff_addr_col,
      dest_cols,
      ..
    } => {
      *base = base.remap_cols(map);
      *len = len.remap_cols(map);
      *index = index.remap_cols(map);
      for c in idx_limb_cols {
        *c = map[*c];
      }
      for c in rem_limb_cols {
        *c = map[*c];
      }
      *eff_addr_col = map[*eff_addr_col];
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::SliceWrite {
      base,
      len,
      index,
      idx_limb_cols,
      rem_limb_cols,
      eff_addr_col,
      ..
    } => {
      *base = base.remap_cols(map);
      *len = len.remap_cols(map);
      *index = index.remap_cols(map);
      for c in idx_limb_cols {
        *c = map[*c];
      }
      for c in rem_limb_cols {
        *c = map[*c];
      }
      *eff_addr_col = map[*eff_addr_col];
    },
    VOp::SliceSub {
      base,
      parent_len,
      start,
      new_len,
      start_limb_cols,
      new_len_limb_cols,
      rem_limb_cols,
      is_zero_new_col,
      non_empty_new_col,
      inv_new_col,
      out_base_col,
    } => {
      *base = base.remap_cols(map);
      *parent_len = parent_len.remap_cols(map);
      *start = start.remap_cols(map);
      *new_len = new_len.remap_cols(map);
      for c in start_limb_cols {
        *c = map[*c];
      }
      for c in new_len_limb_cols {
        *c = map[*c];
      }
      for c in rem_limb_cols {
        *c = map[*c];
      }
      *is_zero_new_col = map[*is_zero_new_col];
      *non_empty_new_col = map[*non_empty_new_col];
      *inv_new_col = map[*inv_new_col];
      *out_base_col = map[*out_base_col];
    },
    VOp::CallPure { args, dest_cols, .. } => {
      for a in args {
        *a = a.remap_cols(map);
      }
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::CallPurePush { dest_cols, .. } => {
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::CallMutable { t_out_col, dest_cols, .. } => {
      *t_out_col = map[*t_out_col];
      for c in dest_cols {
        *c = map[*c];
      }
    },
    VOp::Hint { key, dest_cols, .. } => {
      for k in key {
        *k = k.remap_cols(map);
      }
      for c in dest_cols {
        *c = map[*c];
      }
    },
  }
}

fn remap_term_cols(term: &mut BlockTerm, map: &[usize]) {
  match term {
    BlockTerm::Fallthrough { .. } | BlockTerm::Fail => {},
    BlockTerm::BranchSingle {
      reg,
      inv_col,
      taken_flow_col,
      other_flow_col,
      ..
    } => {
      *reg = reg.remap_cols(map);
      *inv_col = map[*inv_col];
      *taken_flow_col = map[*taken_flow_col];
      if let Some(oc) = other_flow_col {
        *oc = map[*oc];
      }
    },
    BlockTerm::BranchSingleBool {
      reg, taken_flow_col, other_flow_col, ..
    } => {
      *reg = reg.remap_cols(map);
      *taken_flow_col = map[*taken_flow_col];
      if let Some(oc) = other_flow_col {
        *oc = map[*oc];
      }
    },
    BlockTerm::BranchMulti {
      tests, taken_flow_col, other_flow_col, ..
    } => {
      for tc in tests {
        tc.reg = tc.reg.remap_cols(map);
        tc.inv_col = map[tc.inv_col];
      }
      *taken_flow_col = map[*taken_flow_col];
      if let Some(oc) = other_flow_col {
        *oc = map[*oc];
      }
    },
    BlockTerm::SwitchExhaustive { regs, cases } => {
      for reg in regs {
        *reg = reg.remap_cols(map);
      }
      for (_, _, fc) in cases {
        if let Some(c) = fc {
          *c = map[*c];
        }
      }
    },
    BlockTerm::Ret { values, ts_out } => {
      for v in values {
        *v = v.remap_cols(map);
      }
      if let Some(ts) = ts_out {
        *ts = ts.remap_cols(map);
      }
    },
  }
}

fn find_alias(alias: &[usize], mut x: usize) -> usize {
  while alias[x] != x {
    x = alias[x];
  }
  x
}

fn coalesce_phis(
  vblocks: &mut [VBlock],
  vlookups: &mut [VLookup],
  vcol_kinds: &[VColKind],
  mutex: &[Vec<bool>],
  touch: &mut [BitSet],
) -> Vec<usize> {
  let num_vcols = vcol_kinds.len();
  let mut alias: Vec<usize> = (0..num_vcols).collect();

  for (bi, blk) in vblocks.iter().enumerate() {
    if blk.phis.is_empty() {
      continue;
    }
    // Count how many distinct phis in this block read each canonical vcol.
    let mut phi_ref_count: FxHashMap<usize, usize> = FxHashMap::default();
    for phi in &blk.phis {
      let mut seen = Vec::new();
      for (_, _, expr) in &phi.sources {
        for &(c, _) in &expr.terms {
          let rc = find_alias(&alias, c);
          if !seen.contains(&rc) {
            seen.push(rc);
            *phi_ref_count.entry(rc).or_insert(0) += 1;
          }
        }
      }
    }

    for phi in &blk.phis {
      let dst = find_alias(&alias, phi.dest);
      if vcol_kinds[dst] != VColKind::Poolable {
        continue;
      }
      for (si, (_, _, expr)) in phi.sources.iter().enumerate() {
        let Some(raw_src) = expr.as_single_col() else {
          continue;
        };
        let src = find_alias(&alias, raw_src);
        if src == dst
          || vcol_kinds[src] != VColKind::Poolable
          || touch[src].is_empty()
          || phi_ref_count.get(&src).copied().unwrap_or(0) > 1
        {
          continue;
        }
        let mut ok = true;
        for b in touch[src].iter_ones() {
          if b >= bi {
            ok = false;
            break;
          }
          for (sj, &(other_pred, _, ref other_expr)) in
            phi.sources.iter().enumerate()
          {
            if sj == si {
              continue;
            }
            let other_single =
              other_expr.as_single_col().map(|c| find_alias(&alias, c));
            if other_single == Some(src) || other_single == Some(dst) {
              continue;
            }
            if !mutex[b][other_pred] {
              ok = false;
              break;
            }
          }
          if !ok {
            break;
          }
          for bd in touch[dst].iter_ones() {
            if bd < bi && !mutex[b][bd] {
              ok = false;
              break;
            }
          }
          if !ok {
            break;
          }
        }
        if ok {
          alias[src] = dst;
          let src_touch = touch[src].clone();
          touch[dst].or_assign(&src_touch);
          touch[src].clear();
        }
      }
    }
  }

  let resolved: Vec<usize> =
    (0..num_vcols).map(|v| find_alias(&alias, v)).collect();

  // Remap all virtual IR structures through `resolved`, and drop self-copy phi edges.
  for blk in vblocks.iter_mut() {
    blk.sel = blk.sel.remap_cols(&resolved);
    if let Some((c, expr)) = &mut blk.sel_mat {
      *c = resolved[*c];
      *expr = expr.remap_cols(&resolved);
    }
    blk.phis.retain_mut(|phi| {
      phi.dest = resolved[phi.dest];
      let dest_expr = AffineExpr::col(phi.dest);
      phi.sources.retain_mut(|(_, flow, val)| {
        *flow = flow.remap_cols(&resolved);
        *val = val.remap_cols(&resolved);
        *val != dest_expr
      });
      !phi.sources.is_empty()
    });
    for op in &mut blk.ops {
      remap_vop(op, &resolved);
    }
    remap_term_cols(&mut blk.term, &resolved);
  }
  for lk in vlookups.iter_mut() {
    lk.enable = lk.enable.remap_cols(&resolved);
    for arg in &mut lk.args {
      *arg = arg.remap_cols(&resolved);
    }
  }

  resolved
}

fn group_candidate_lookups(
  vlookups: &[VLookup],
  vcol_kinds: &[VColKind],
  mutex: &[Vec<bool>],
) -> Vec<Vec<usize>> {
  let mut buckets: FxHashMap<(bool, usize, u64, u64), Vec<usize>> =
    FxHashMap::default();
  let mut bucket_keys: Vec<(bool, usize, u64, u64)> = Vec::new();
  for (li, lk) in vlookups.iter().enumerate() {
    let key = (lk.is_push, lk.args.len(), lk.bus_tag, lk.sub_tag);
    if !buckets.contains_key(&key) {
      bucket_keys.push(key);
    }
    buckets.entry(key).or_default().push(li);
  }

  let is_poolable_single = |e: &AffineExpr| -> bool {
    e.as_single_col().is_some_and(|c| vcol_kinds[c] == VColKind::Poolable)
  };

  let mut groups: Vec<Vec<usize>> = Vec::new();
  for key in bucket_keys {
    let items = &buckets[&key];
    let mut local_groups: Vec<Vec<usize>> = Vec::new();
    for &li in items {
      let lk = &vlookups[li];
      let mut best: Option<(usize, usize)> = None;
      for (gi, g) in local_groups.iter().enumerate() {
        if g.iter().all(|&gj| mutex[lk.block][vlookups[gj].block]) {
          let rep = &vlookups[g[0]];
          let score = lk
            .args
            .iter()
            .zip(&rep.args)
            .filter(|(a, b)| {
              a == b
                || (is_poolable_single(a) && is_poolable_single(b))
                || (a.as_const().is_some() && b.as_const().is_some())
            })
            .count();
          if best.is_none_or(|(best_score, _)| score > best_score) {
            best = Some((score, gi));
          }
        }
      }
      if let Some((_, gi)) = best {
        local_groups[gi].push(li);
      } else {
        local_groups.push(vec![li]);
      }
    }
    groups.extend(local_groups);
  }

  // Level-2 pass: try merging mutually exclusive CALL groups of the same
  // `(is_push, arity)` across different callees when non-poolable differences
  // are within budget (`est_mux <= merged_len - 1`).
  let mut merged_groups: Vec<Vec<usize>> = Vec::with_capacity(groups.len());
  let mut call_buckets: FxHashMap<(bool, usize), Vec<Vec<usize>>> =
    FxHashMap::default();
  let mut call_keys: Vec<(bool, usize)> = Vec::new();
  for g in groups {
    let first = &vlookups[g[0]];
    if first.bus_tag == CALL {
      let ck = (first.is_push, first.args.len());
      if !call_buckets.contains_key(&ck) {
        call_keys.push(ck);
      }
      call_buckets.entry(ck).or_default().push(g);
    } else {
      merged_groups.push(g);
    }
  }
  for ck in call_keys {
    let mut cgroups = call_buckets.remove(&ck).unwrap();
    // Largest groups first so cross-callee merging coalesces into big buckets.
    cgroups.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a[0].cmp(&b[0])));
    let mut out: Vec<Vec<usize>> = Vec::new();
    for g in cgroups {
      let mut merged_into = None;
      for (oi, og) in out.iter().enumerate() {
        let all_mutex = g.iter().all(|&a| {
          og.iter().all(|&b| mutex[vlookups[a].block][vlookups[b].block])
        });
        if !all_mutex {
          continue;
        }
        let arity = vlookups[og[0]].args.len();
        let mut est_mux = 0usize;
        for slot in 0..arity {
          let first_arg = &vlookups[og[0]].args[slot];
          let all_eq = og
            .iter()
            .chain(&g)
            .all(|&idx| &vlookups[idx].args[slot] == first_arg);
          if all_eq {
            continue;
          }
          let all_poolable = og
            .iter()
            .chain(&g)
            .all(|&idx| is_poolable_single(&vlookups[idx].args[slot]));
          let all_const = og
            .iter()
            .chain(&g)
            .all(|&idx| vlookups[idx].args[slot].as_const().is_some());
          if !all_poolable && !all_const {
            est_mux += 1;
          }
        }
        if est_mux <= og.len() + g.len() {
          merged_into = Some(oi);
          break;
        }
      }
      if let Some(oi) = merged_into {
        out[oi].extend(g);
      } else {
        out.push(g);
      }
    }
    merged_groups.extend(out);
  }

  merged_groups
}

fn color_virtual_columns(
  vcol_kinds: &[VColKind],
  touch: &[BitSet],
  non_mutex_mask: &[BitSet],
  vlookups: &[VLookup],
  candidate_groups: &[Vec<usize>],
) -> (Vec<usize>, Vec<PoolSlot>, usize) {
  let num_vcols = vcol_kinds.len();
  let num_blocks = non_mutex_mask.len();
  let mut phys_of_vcol = vec![usize::MAX; num_vcols];
  let mut next_phys = 0usize;

  // 1. Pinned columns always get dedicated physical columns.
  for (v, &kind) in vcol_kinds.iter().enumerate() {
    if kind == VColKind::Pinned {
      phys_of_vcol[v] = next_phys;
      next_phys += 1;
    }
  }

  // Precompute conflict bitsets for every live poolable virtual column.
  let mut conflict: Vec<BitSet> = vec![BitSet::new(num_blocks); num_vcols];
  for (v, &kind) in vcol_kinds.iter().enumerate() {
    if kind == VColKind::Poolable && !touch[v].is_empty() {
      for b in touch[v].iter_ones() {
        conflict[v].or_assign(&non_mutex_mask[b]);
      }
    }
  }

  let mut slots: Vec<PoolSlot> = Vec::new();
  let mut slot_of_vcol: Vec<Option<usize>> = vec![None; num_vcols];

  let assign_to_slot =
    |v: usize,
     si: usize,
     slots: &mut [PoolSlot],
     phys_of_vcol: &mut [usize],
     slot_of_vcol: &mut [Option<usize>]| {
      phys_of_vcol[v] = slots[si].phys_col;
      slot_of_vcol[v] = Some(si);
      slots[si].touch.or_assign(&touch[v]);
      slots[si].conflict.or_assign(&conflict[v]);
    };

  let new_slot = |next_phys: &mut usize, slots: &mut Vec<PoolSlot>| -> usize {
    let phys_col = *next_phys;
    *next_phys += 1;
    let si = slots.len();
    slots.push(PoolSlot {
      phys_col,
      touch: BitSet::new(num_blocks),
      conflict: BitSet::new(num_blocks),
    });
    si
  };

  // 2. Pass 1: Lookup-guided co-coloring (largest groups first).
  let mut group_order: Vec<usize> = (0..candidate_groups.len())
    .filter(|&gi| candidate_groups[gi].len() >= 2)
    .collect();
  group_order.sort_by(|&a, &b| {
    candidate_groups[b]
      .len()
      .cmp(&candidate_groups[a].len())
      .then_with(|| a.cmp(&b))
  });

  for gi in group_order {
    let g = &candidate_groups[gi];
    let arity = vlookups[g[0]].args.len();
    for arg_idx in 0..arity {
      let mut vs: Vec<usize> = Vec::new();
      for &li in g {
        if let Some(v) = vlookups[li].args[arg_idx].as_single_col()
          && vcol_kinds[v] == VColKind::Poolable
          && !touch[v].is_empty()
          && !vs.contains(&v)
        {
          vs.push(v);
        }
      }
      if vs.len() < 2 {
        continue;
      }
      // First try attaching unassigned `v`s to any already-assigned member's slot.
      let existing_slots: Vec<usize> =
        vs.iter().filter_map(|&v| slot_of_vcol[v]).collect();
      for si in existing_slots {
        for &v in &vs {
          if slot_of_vcol[v].is_none()
            && !touch[v].intersects(&slots[si].conflict)
          {
            assign_to_slot(
              v,
              si,
              &mut slots,
              &mut phys_of_vcol,
              &mut slot_of_vcol,
            );
          }
        }
      }
      // Partition remaining unassigned `v`s into mutually non-interfering cliques.
      let mut rem: Vec<usize> =
        vs.into_iter().filter(|&v| slot_of_vcol[v].is_none()).collect();
      while rem.len() >= 2 {
        let mut clique = Vec::new();
        let mut clique_touch = BitSet::new(num_blocks);
        let mut clique_conflict = BitSet::new(num_blocks);
        let mut next_rem = Vec::new();
        for v in rem {
          if !touch[v].intersects(&clique_conflict) {
            clique.push(v);
            clique_touch.or_assign(&touch[v]);
            clique_conflict.or_assign(&conflict[v]);
          } else {
            next_rem.push(v);
          }
        }
        rem = next_rem;
        if clique.len() >= 2 {
          let si = slots
            .iter()
            .position(|s| !clique_touch.intersects(&s.conflict))
            .unwrap_or_else(|| new_slot(&mut next_phys, &mut slots));
          for v in clique {
            assign_to_slot(
              v,
              si,
              &mut slots,
              &mut phys_of_vcol,
              &mut slot_of_vcol,
            );
          }
        }
      }
    }
  }

  // 3. Pass 2: Greedy coloring of remaining poolable columns (most constrained first).
  let mut remaining: Vec<usize> = (0..num_vcols)
    .filter(|&v| {
      vcol_kinds[v] == VColKind::Poolable
        && !touch[v].is_empty()
        && slot_of_vcol[v].is_none()
    })
    .collect();
  remaining.sort_by(|&a, &b| {
    conflict[b]
      .count_ones()
      .cmp(&conflict[a].count_ones())
      .then_with(|| touch[b].count_ones().cmp(&touch[a].count_ones()))
      .then_with(|| a.cmp(&b))
  });
  for v in remaining {
    let si = slots
      .iter()
      .position(|s| !touch[v].intersects(&s.conflict))
      .unwrap_or_else(|| new_slot(&mut next_phys, &mut slots));
    assign_to_slot(v, si, &mut slots, &mut phys_of_vcol, &mut slot_of_vcol);
  }

  (phys_of_vcol, slots, next_phys)
}

/// Static bytecode call-site count threshold above which a function is treated
/// as statically hot (kept standalone during unprofiled grouping when
/// `MutableGroupConfig.hot_row_counts` is `None`).
const STATIC_HOT_CALL_SITES: usize = 64;

/// Minimum number of distinct caller functions required for a function to be
/// treated as statically hot by direct call-site count. Filtering out low-fan-in
/// callers avoids keeping local single-parent join-point functions (e.g. arms
/// of one large switch) ungrouped.
const STATIC_HOT_DISTINCT_CALLERS: usize = 8;

/// Maximum distinct callees of a statically hot wrapper function whose heat is
/// propagated to its direct callees during unprofiled grouping.
const STATIC_HOT_PROPAGATE_MAX_CALLEES: usize = 8;

fn compute_static_hot_functions(
  program: &crate::bytecode::Program<u64>,
) -> Vec<bool> {
  let num_fns = program.functions.len();
  let mut direct_calls = vec![0usize; num_fns];
  let mut distinct_callers = vec![0usize; num_fns];
  let mut callees: Vec<Vec<usize>> = vec![Vec::new(); num_fns];
  for (caller, f) in program.functions.iter().enumerate() {
    let mut seen_in_caller: FxHashSet<usize> = FxHashSet::default();
    for op in &f.code {
      if let Instruction::Call { function: callee, .. } = op
        && *callee < num_fns
      {
        direct_calls[*callee] += 1;
        if seen_in_caller.insert(*callee) {
          distinct_callers[*callee] += 1;
          if *callee != caller {
            callees[caller].push(*callee);
          }
        }
      }
    }
  }
  let mut is_hot: Vec<bool> = (0..num_fns)
    .map(|i| {
      direct_calls[i] >= STATIC_HOT_CALL_SITES
        && distinct_callers[i] >= STATIC_HOT_DISTINCT_CALLERS
    })
    .collect();
  for _ in 0..2 {
    let prev = is_hot.clone();
    for u in 0..num_fns {
      if prev[u] && callees[u].len() <= STATIC_HOT_PROPAGATE_MAX_CALLEES {
        for &v in &callees[u] {
          is_hot[v] = true;
        }
      }
    }
  }
  is_hot
}

/// Standalone compilation statistics used by [`plan_function_groups`].
#[derive(Clone, Copy, Debug)]
struct StandaloneFnInfo {
  fn_id: usize,
  is_mutable: bool,
  uses_push_log: bool,
  uses_slice: bool,
  is_static_hot: bool,
  in_w: usize,
  out_w: usize,
  standalone_main_width: usize,
  internal_pinned: usize,
  pool_width: usize,
}

/// Standalone functions wider than this stay ungrouped.
const OUTLIER_MAIN_WIDTH: usize = 512;
/// Standalone functions with more than this many internal pinned selector
/// columns stay ungrouped.
const OUTLIER_INTERNAL_PINNED: usize = 128;
/// Maximum standalone width for merging small leftover push-log functions
/// across distinct `(in_w, out_w)` signatures.
const CROSS_SIG_MAX_WIDTH: usize = 64;

struct GroupAcc {
  members: Vec<usize>,
  is_mutable: bool,
  uses_push_log: bool,
  uses_slice: bool,
  min_w: usize,
  max_w: usize,
  max_in: usize,
  max_out: usize,
  max_pool: usize,
  sum_pinned_plus_sel: usize,
}

impl GroupAcc {
  fn singleton(info: &StandaloneFnInfo) -> Self {
    Self {
      members: vec![info.fn_id],
      is_mutable: info.is_mutable,
      uses_push_log: info.uses_push_log,
      uses_slice: info.uses_slice,
      min_w: info.standalone_main_width,
      max_w: info.standalone_main_width,
      max_in: info.in_w,
      max_out: info.out_w,
      max_pool: info.pool_width,
      sum_pinned_plus_sel: 1 + info.internal_pinned,
    }
  }

  fn can_add(
    &self,
    info: &StandaloneFnInfo,
    config: &MutableGroupConfig,
  ) -> bool {
    if self.members.len() >= config.max_members {
      return false;
    }
    let new_min_w = self.min_w.min(info.standalone_main_width);
    let new_max_w = self.max_w.max(info.standalone_main_width);
    if new_max_w.saturating_mul(config.max_width_ratio_den)
      > new_min_w.saturating_mul(config.max_width_ratio_num)
    {
      return false;
    }
    let header = 1usize
      + usize::from(!self.uses_push_log)
      + if self.is_mutable { 2 } else { 0 };
    let new_max_in = self.max_in.max(info.in_w);
    let new_max_out = self.max_out.max(info.out_w);
    let new_max_pool = self.max_pool.max(info.pool_width);
    let new_pinned_sum = self.sum_pinned_plus_sel + 1 + info.internal_pinned;
    let est_width =
      header + new_max_in + new_max_out + new_max_pool + new_pinned_sum;
    let width_cap =
      new_max_w.saturating_mul(2).max(160).min(OUTLIER_MAIN_WIDTH);
    est_width <= width_cap
  }

  fn push(&mut self, info: &StandaloneFnInfo) {
    self.members.push(info.fn_id);
    self.min_w = self.min_w.min(info.standalone_main_width);
    self.max_w = self.max_w.max(info.standalone_main_width);
    self.max_in = self.max_in.max(info.in_w);
    self.max_out = self.max_out.max(info.out_w);
    self.max_pool = self.max_pool.max(info.pool_width);
    self.sum_pinned_plus_sel += 1 + info.internal_pinned;
  }
}

fn pack_sorted_bucket(
  mut bucket: Vec<StandaloneFnInfo>,
  config: &MutableGroupConfig,
) -> Vec<GroupAcc> {
  bucket.sort_unstable_by_key(|info| {
    (
      info.standalone_main_width,
      info.internal_pinned,
      info.in_w,
      info.out_w,
      info.fn_id,
    )
  });
  let mut accs: Vec<GroupAcc> = Vec::new();
  for info in bucket {
    if let Some(last) = accs.last_mut()
      && last.can_add(&info, config)
    {
      last.push(&info);
    } else {
      accs.push(GroupAcc::singleton(&info));
    }
  }
  accs
}

fn plan_function_groups(
  infos: &[StandaloneFnInfo],
  config: &MutableGroupConfig,
) -> Vec<Vec<usize>> {
  let mut final_groups: Vec<Vec<usize>> = Vec::new();

  // Step 1: Partition into standalone outliers/hot functions vs exact-signature
  // cold buckets `(is_mutable, uses_push_log, uses_slice, in_w, out_w)`.
  let mut sig_buckets: FxHashMap<
    (bool, bool, bool, usize, usize),
    Vec<StandaloneFnInfo>,
  > = FxHashMap::default();
  let mut sig_keys: Vec<(bool, bool, bool, usize, usize)> = Vec::new();

  for &info in infos {
    let is_hot = match &config.hot_row_counts {
      Some(counts) => counts[info.fn_id] >= config.hot_threshold,
      None => info.is_static_hot,
    };
    let is_outlier = info.standalone_main_width > OUTLIER_MAIN_WIDTH
      || info.internal_pinned > OUTLIER_INTERNAL_PINNED;
    if is_hot || is_outlier {
      final_groups.push(vec![info.fn_id]);
      continue;
    }
    let key = (
      info.is_mutable,
      info.uses_push_log,
      info.uses_slice,
      info.in_w,
      info.out_w,
    );
    if !sig_buckets.contains_key(&key) {
      sig_keys.push(key);
    }
    sig_buckets.entry(key).or_default().push(info);
  }

  // Step 2: Pack each exact-signature bucket by sorted width.
  // Collect small leftover push-log groups (`len <= 3` and `max_w <= CROSS_SIG_MAX_WIDTH`)
  // for optional cross-signature merging (Step 3).
  let mut cross_sig_pool: FxHashMap<(bool, bool, bool), Vec<StandaloneFnInfo>> =
    FxHashMap::default();
  let mut cross_sig_keys: Vec<(bool, bool, bool)> = Vec::new();

  for key in sig_keys {
    let bucket = sig_buckets.remove(&key).unwrap();
    let accs = pack_sorted_bucket(bucket, config);
    for acc in accs {
      if acc.uses_push_log
        && acc.members.len() <= 3
        && acc.max_w <= CROSS_SIG_MAX_WIDTH
      {
        let cat = (acc.is_mutable, acc.uses_push_log, acc.uses_slice);
        if !cross_sig_pool.contains_key(&cat) {
          cross_sig_keys.push(cat);
        }
        let pool = cross_sig_pool.entry(cat).or_default();
        for fn_id in acc.members {
          pool.push(infos[fn_id]);
        }
      } else {
        final_groups.push(acc.members);
      }
    }
  }

  // Step 3: Merge small leftover push-log functions across `(in_w, out_w)`
  // (keeping separate degree-1 receive lookups per distinct `(in_w, out_w)`).
  for cat in cross_sig_keys {
    let pool = cross_sig_pool.remove(&cat).unwrap();
    for acc in pack_sorted_bucket(pool, config) {
      final_groups.push(acc.members);
    }
  }

  for g in &mut final_groups {
    g.sort_unstable();
  }
  final_groups.sort_unstable_by_key(|g| g[0]);
  final_groups
}

#[derive(Default)]
struct MemberVirtualSites {
  alloc_sites: Vec<(usize, usize, AffineExpr, usize)>,
  read_sites: Vec<(usize, usize, AffineExpr, Vec<usize>)>,
  write_sites: Vec<(usize, usize, AffineExpr)>,
  alloc_slice_sites:
    Vec<(usize, usize, AffineExpr, usize, usize, usize, usize, usize)>,
  slice_read_sites:
    Vec<(usize, usize, AffineExpr, [usize; 3], [usize; 3], usize, Vec<usize>)>,
  slice_write_sites:
    Vec<(usize, usize, AffineExpr, [usize; 3], [usize; 3], usize)>,
  slice_sub_sites: Vec<(
    usize,
    AffineExpr,
    [usize; 3],
    [usize; 3],
    [usize; 3],
    usize,
    usize,
    usize,
    usize,
  )>,
}

fn build_fn_id_expr(
  members: &[usize],
  bucket: &[usize],
  member_sel_phys: &[usize],
) -> Expr<Val> {
  if bucket.len() == 1 {
    return constant(members[bucket[0]] as u64);
  }
  let mut acc: Option<Expr<Val>> = None;
  for &m in bucket {
    let id = members[m] as u64;
    if id == 0 {
      continue;
    }
    let ms = main_var(member_sel_phys[m]);
    let term = if id == 1 { ms } else { constant(id) * ms };
    acc = Some(match acc {
      None => term,
      Some(prev) => prev + term,
    });
  }
  acc.unwrap_or_else(|| constant(0))
}

fn build_sum_sel_expr(
  bucket: &[usize],
  member_sel_phys: &[usize],
) -> Expr<Val> {
  let mut acc: Option<Expr<Val>> = None;
  for &m in bucket {
    let ms = main_var(member_sel_phys[m]);
    acc = Some(match acc {
      None => ms,
      Some(prev) => prev + ms,
    });
  }
  acc.unwrap_or_else(|| constant(0))
}

fn shift_term_targets_down(term: &mut BlockTerm, offset: usize) {
  if offset == 0 {
    return;
  }
  match term {
    BlockTerm::Fallthrough { target } => {
      *target -= offset;
    },
    BlockTerm::BranchSingle { taken_target, other_target, .. }
    | BlockTerm::BranchSingleBool { taken_target, other_target, .. }
    | BlockTerm::BranchMulti { taken_target, other_target, .. } => {
      *taken_target -= offset;
      *other_target -= offset;
    },
    BlockTerm::SwitchExhaustive { cases, .. } => {
      for (_, tgt, _) in cases {
        *tgt -= offset;
      }
    },
    BlockTerm::Ret { .. } | BlockTerm::Fail => {},
  }
}

/// Compile one or more functions of the same execution category into a single
/// Multi-STARK circuit.
///
/// When `members.len() == 1`, produces the exact standalone function layout
/// with zero extra selector columns (`member_sel_col == active_col`).
/// When `members.len() >= 2`, allocates one pinned selector column
/// `member_sel_m` per member constrained by `member_sel_m * (member_sel_m - active) = 0`
/// and `sum(member_sel_m) = active`, shares all header (`t_in`, `t0`, `t_out`,
/// `arg_cols`, `out_cols`) and poolable witness columns across every member,
/// and automatically merges mutually exclusive lookups across members.
fn compile_grouped_function_chip<B: WitnessField>(
  checked: &CheckedProgram<B>,
  circuit_index: usize,
  members: &[usize],
) -> Result<(Vec<CompiledFunction>, CircuitInputs<Val>, usize), String> {
  if members.is_empty() {
    return Err("cannot compile empty function group".into());
  }
  let num_functions = checked.program.functions.len();
  let program_no_memoize = checked.program.no_memoize;
  let is_mutable = checked.program.functions[members[0]].is_mutable;
  let uses_push_log = is_mutable || program_no_memoize;
  let first_in = checked.inputs[members[0]].width();
  let first_out = checked.outputs[members[0]].width();

  for &fn_id in &members[1..] {
    if checked.program.functions[fn_id].is_mutable != is_mutable {
      return Err("grouped chip members must have identical mutability".into());
    }
    if !uses_push_log
      && (checked.inputs[fn_id].width() != first_in
        || checked.outputs[fn_id].width() != first_out)
    {
      return Err(
        "memoized pure grouped chip members must share identical (in_w, out_w)"
          .into(),
      );
    }
  }

  let max_in =
    members.iter().map(|&id| checked.inputs[id].width()).max().unwrap_or(0);
  let max_out =
    members.iter().map(|&id| checked.outputs[id].width()).max().unwrap_or(0);

  // -------------------------------------------------------------------------
  // Stage A: Lower every member's bytecode into one shared Virtual IR
  //          (with per-member entry selectors `member_sel_cols[m]`).
  let mut vcols = VColAlloc::new();
  // Virtual columns provably constrained to `{0, 1}` whenever their defining
  // block (and hence every block dominated by it) is active.
  let mut known_bool_vcols: FxHashSet<usize> = FxHashSet::default();

  let active_col = vcols.alloc_pinned();
  known_bool_vcols.insert(active_col);
  let member_sel_cols: Vec<usize> = if members.len() == 1 {
    vec![active_col]
  } else {
    (0..members.len())
      .map(|_| {
        let c = vcols.alloc_pinned();
        known_bool_vcols.insert(c);
        c
      })
      .collect()
  };
  let mult_col = if uses_push_log { None } else { Some(vcols.alloc_pinned()) };

  let (t_in_col, t_out_col) = if is_mutable {
    (Some(vcols.alloc_pinned()), Some(vcols.alloc_pinned()))
  } else {
    (None, None)
  };

  let arg_cols: Vec<usize> =
    (0..max_in).map(|_| vcols.alloc_pinned()).collect();
  let out_cols: Vec<usize> =
    (0..max_out).map(|_| vcols.alloc_pinned()).collect();

  // Incoming edge states per raw block: `(pred_live_block, flow_expr, exit_env, exit_ts)`.
  type EdgeState =
    (usize, AffineExpr, Vec<Option<AffineExpr>>, Option<AffineExpr>);

  let mut vblocks: Vec<VBlock> = Vec::new();
  let mut vlookups: Vec<VLookup> = Vec::new();
  let mut member_block_ranges: Vec<std::ops::Range<usize>> =
    Vec::with_capacity(members.len());
  let mut member_sites: Vec<MemberVirtualSites> =
    Vec::with_capacity(members.len());

  let stark_field = NativeField::<Val>::new();

  for (member_idx, &fn_id) in members.iter().enumerate() {
    let f = &checked.program.functions[fn_id];
    let input_width = checked.inputs[fn_id].width();
    let raw_blocks = build_cfg(f)?;
    let num_raw_blocks = raw_blocks.len();

    // Compute predecessors (all edges strictly increase block index since CFG is forward-only).
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_raw_blocks];
    for (bi, b) in raw_blocks.iter().enumerate() {
      for &succ in &b.succs {
        if succ <= bi {
          return Err("non-forward CFG edge in bytecode".into());
        }
        preds[succ].push(bi);
      }
    }

    let must_fail = compute_must_fail_blocks(f, &raw_blocks);
    let live_in_regs = compute_live_in_regs(f, &raw_blocks, &must_fail);

    let mut incoming: Vec<Vec<EdgeState>> = vec![Vec::new(); num_raw_blocks];
    let mut raw_to_live: Vec<Option<usize>> = vec![None; num_raw_blocks];
    let mut sites = MemberVirtualSites::default();
    let start_live = vblocks.len();
    let entry_sel_col = member_sel_cols[member_idx];

    for (bi, raw) in raw_blocks.iter().enumerate() {
      if bi > 0 && incoming[bi].is_empty() {
        continue;
      }
      let live_bi = vblocks.len();
      raw_to_live[bi] = Some(live_bi);

      let mut phis: Vec<VPhi> = Vec::new();
      let (sel, sel_mat, mut env, mut ts_cur) = if bi == 0 {
        let mut env = vec![None; f.registers];
        for (i, &col) in arg_cols[..input_width].iter().enumerate() {
          env[i] = Some(AffineExpr::col(col));
        }
        let ts_init =
          t_in_col.map(|tin| AffineExpr::col(tin).add_const(Val::ONE));
        (AffineExpr::col(entry_sel_col), None, env, ts_init)
      } else {
        let edges = &incoming[bi];
        if edges.len() == 1 {
          (edges[0].1.clone(), None, edges[0].2.clone(), edges[0].3.clone())
        } else {
          // Join block: sum incoming flow expressions as an AffineExpr; only
          // materialize a dedicated selector column if the term count exceeds cap.
          let mut sel_sum = AffineExpr::zero();
          for (_, flow, _, _) in edges {
            sel_sum = sel_sum.add(flow);
          }
          let (sel, sel_mat) = if sel_sum.terms.len() <= MAX_SEL_TERMS {
            (sel_sum, None)
          } else {
            let sc = vcols.alloc_pinned();
            (AffineExpr::col(sc), Some((sc, sel_sum)))
          };

          // Only create phis for registers that are actually LIVE at `bi`.
          let mut env = vec![None; f.registers];
          for r in 0..f.registers {
            if !live_in_regs[bi][r] {
              continue;
            }
            if edges.iter().all(|(_, _, e, _)| e[r].is_some()) {
              let first = edges[0].2[r].as_ref().unwrap();
              if edges.iter().all(|(_, _, e, _)| e[r].as_ref() == Some(first)) {
                env[r] = Some(first.clone());
              } else {
                let phi_col = vcols.alloc_poolable();
                let sources: Vec<(usize, AffineExpr, AffineExpr)> = edges
                  .iter()
                  .map(|(pred_live, flow, e, _)| {
                    (*pred_live, flow.clone(), e[r].as_ref().unwrap().clone())
                  })
                  .collect();
                let all_bool = sources.iter().all(|(_, _, expr)| {
                  expr
                    .as_const()
                    .is_some_and(|c| c == Val::ZERO || c == Val::ONE)
                    || expr
                      .as_single_col()
                      .is_some_and(|c| known_bool_vcols.contains(&c))
                });
                if all_bool {
                  known_bool_vcols.insert(phi_col);
                }
                phis.push(VPhi { dest: phi_col, sources });
                env[r] = Some(AffineExpr::col(phi_col));
              }
            }
          }

          // Timestamp phi merge for mutable functions (skipped when all incoming
          // edges share the exact same affine timestamp expression!).
          let ts_cur = if f.is_mutable {
            let first = edges[0].3.as_ref().unwrap();
            if edges.iter().all(|(_, _, _, ts)| ts.as_ref() == Some(first)) {
              Some(first.clone())
            } else {
              let phi_ts = vcols.alloc_poolable();
              let sources = edges
                .iter()
                .map(|(pred_live, flow, _, ts)| {
                  (*pred_live, flow.clone(), ts.as_ref().unwrap().clone())
                })
                .collect();
              phis.push(VPhi { dest: phi_ts, sources });
              Some(AffineExpr::col(phi_ts))
            }
          } else {
            None
          };
          (sel, sel_mat, env, ts_cur)
        }
      };

      if must_fail[bi] {
        vblocks.push(VBlock {
          sel,
          sel_mat,
          phis,
          ops: Vec::new(),
          term: BlockTerm::Fail,
        });
        continue;
      }

      let mut ops: Vec<VOp> = Vec::new();
      let mut term: Option<BlockTerm> = None;

      let bind_affine = |expr: AffineExpr,
                         vcols: &mut VColAlloc,
                         ops: &mut Vec<VOp>|
       -> AffineExpr {
        if expr.terms.len() <= MAX_AFFINE_TERMS {
          expr
        } else {
          let dest_col = vcols.alloc_poolable();
          ops.push(VOp::EvalAffine { dest_col, expr });
          AffineExpr::col(dest_col)
        }
      };

      for &pc in &raw.pcs {
        match &f.code[pc] {
          Instruction::Literal { dest, value } => {
            env[*dest] = Some(AffineExpr::constant(*value));
          },
          Instruction::Copy { dest, source } => {
            let vals: Vec<AffineExpr> = source
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            for (&d, v) in dest.iter().zip(vals) {
              env[d] = Some(v);
            }
          },
          Instruction::Neg { dest, source } => {
            let src = env[*source].as_ref().expect("defined reg").clone();
            let res = bind_affine(src.neg(), &mut vcols, &mut ops);
            env[*dest] = Some(res);
          },
          Instruction::Binary { dest, operator, left, right } => {
            let l = env[*left].as_ref().expect("defined reg").clone();
            let r = env[*right].as_ref().expect("defined reg").clone();
            match operator {
              Binary::Add => {
                let res = bind_affine(l.add(&r), &mut vcols, &mut ops);
                env[*dest] = Some(res);
              },
              Binary::Sub => {
                let res = bind_affine(l.sub(&r), &mut vcols, &mut ops);
                env[*dest] = Some(res);
              },
              Binary::Mul => {
                if let Some(c) = l.as_const() {
                  let res = bind_affine(r.scale(c), &mut vcols, &mut ops);
                  env[*dest] = Some(res);
                } else if let Some(c) = r.as_const() {
                  let res = bind_affine(l.scale(c), &mut vcols, &mut ops);
                  env[*dest] = Some(res);
                } else {
                  let dest_col = vcols.alloc_poolable();
                  ops.push(VOp::Mul { dest_col, left: l, right: r });
                  env[*dest] = Some(AffineExpr::col(dest_col));
                }
              },
              Binary::Div => {
                if let Some(c) = r.as_const()
                  && c != Val::ZERO
                {
                  let inv_c = stark_field.inverse(c).unwrap();
                  let res = bind_affine(l.scale(inv_c), &mut vcols, &mut ops);
                  env[*dest] = Some(res);
                } else {
                  let dest_col = vcols.alloc_poolable();
                  let inv_col = vcols.alloc_poolable();
                  ops.push(VOp::Div { dest_col, inv_col, left: l, right: r });
                  env[*dest] = Some(AffineExpr::col(dest_col));
                }
              },
            }
          },
          Instruction::PtrEq { dest, left, right }
          | Instruction::MutPtrEq { dest, left, right } => {
            let l = env[*left].as_ref().expect("defined reg").clone();
            let r = env[*right].as_ref().expect("defined reg").clone();
            let diff = l.sub(&r);
            if let Some(c) = diff.as_const() {
              env[*dest] =
                Some(AffineExpr::constant(if c == Val::ZERO { 1 } else { 0 }));
            } else {
              let eq_col = vcols.alloc_poolable();
              let inv_col = vcols.alloc_poolable();
              known_bool_vcols.insert(eq_col);
              ops.push(VOp::EqTest {
                dest_col: eq_col,
                inv_col,
                left: l,
                right: r,
              });
              env[*dest] = Some(AffineExpr::col(eq_col));
            }
          },
          Instruction::Guard { tests, .. } => {
            let mut failed = false;
            for &(reg, val) in tests {
              let v = env[reg].as_ref().expect("defined reg").clone();
              let target_val = Val::from_u64(val);
              if let Some(c) = v.as_const() {
                if c != target_val {
                  failed = true;
                  break;
                }
              } else {
                ops.push(VOp::GuardEq {
                  lhs: v.clone(),
                  rhs: AffineExpr::from_val(target_val),
                });
                replace_expr_with_const(&mut env, &v, target_val);
              }
            }
            if failed {
              term = Some(BlockTerm::Fail);
              break;
            }
          },
          Instruction::AssertEq { left, right, .. } => {
            let mut failed = false;
            for (&l, &r) in left.iter().zip(right) {
              let lv = env[l].as_ref().expect("defined reg").clone();
              let rv = env[r].as_ref().expect("defined reg").clone();
              let diff = lv.sub(&rv);
              if let Some(c) = diff.as_const() {
                if c != Val::ZERO {
                  failed = true;
                  break;
                }
              } else {
                ops.push(VOp::GuardEq { lhs: lv.clone(), rhs: rv.clone() });
                if let Some(c) = rv.as_const() {
                  replace_expr_with_const(&mut env, &lv, c);
                } else if let Some(c) = lv.as_const() {
                  replace_expr_with_const(&mut env, &rv, c);
                }
              }
            }
            if failed {
              term = Some(BlockTerm::Fail);
              break;
            }
          },
          Instruction::Store { value, dest, .. } => {
            let width = value.len();
            let vals: Vec<AffineExpr> = value
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let addr_col = vcols.alloc_poolable();
            let mut l_args = Vec::with_capacity(3 + width);
            l_args.push(AffineExpr::constant(ROM));
            l_args.push(AffineExpr::constant(width as u64));
            l_args.push(AffineExpr::col(addr_col));
            l_args.extend(vals.iter().cloned());
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: ROM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: l_args,
            });
            env[*dest] = Some(AffineExpr::col(addr_col));
            ops.push(VOp::Store { values: vals, addr_col });
          },
          Instruction::Load { pointer, dest, .. } => {
            let width = dest.len();
            let ptr = env[*pointer].as_ref().expect("defined reg").clone();
            let dest_cols: Vec<usize> =
              (0..width).map(|_| vcols.alloc_poolable()).collect();
            let mut l_args = Vec::with_capacity(3 + width);
            l_args.push(AffineExpr::constant(ROM));
            l_args.push(AffineExpr::constant(width as u64));
            l_args.push(ptr.clone());
            l_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: ROM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: l_args,
            });
            for (&r, &col) in dest.iter().zip(&dest_cols) {
              env[r] = Some(AffineExpr::col(col));
            }
            ops.push(VOp::Load { width, pointer: ptr, dest_cols });
          },
          Instruction::Alloc { values, dest, .. } => {
            let width = values.len();
            let vals: Vec<AffineExpr> = values
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let addr_col = vcols.alloc_poolable();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();
            let mut ram_args = Vec::with_capacity(5 + width);
            ram_args.push(AffineExpr::constant(RAM));
            ram_args.push(AffineExpr::constant(width as u64));
            ram_args.push(AffineExpr::col(addr_col));
            ram_args.push(cur_ts.clone());
            ram_args.push(AffineExpr::constant(0)); // op = 0 (Alloc)
            ram_args.extend(vals);
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: RAM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: ram_args,
            });
            // Affine clock bump: `cur_ts + 1` (0 witness columns, 0 constraints).
            ts_cur = Some(cur_ts.add_const(Val::ONE));
            env[*dest] = Some(AffineExpr::col(addr_col));
            sites.alloc_sites.push((pc, width, sel.clone(), addr_col));
            ops.push(VOp::Alloc { width, addr_col });
          },
          Instruction::Read { pointer, dest, .. } => {
            let width = dest.len();
            let ptr = env[*pointer].as_ref().expect("defined reg").clone();
            let dest_cols: Vec<usize> =
              (0..width).map(|_| vcols.alloc_poolable()).collect();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();

            let mut push_args = Vec::with_capacity(5 + width);
            push_args.push(AffineExpr::constant(RAM));
            push_args.push(AffineExpr::constant(width as u64));
            push_args.push(ptr);
            push_args.push(cur_ts.clone());
            push_args.push(AffineExpr::constant(1)); // op = 1 (Read)
            push_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: RAM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: push_args,
            });

            ts_cur = Some(cur_ts.add_const(Val::ONE));
            for (&r, &col) in dest.iter().zip(&dest_cols) {
              env[r] = Some(AffineExpr::col(col));
            }
            sites.read_sites.push((pc, width, sel.clone(), dest_cols.clone()));
            ops.push(VOp::Read { width, dest_cols });
          },
          Instruction::Write { pointer, values, .. } => {
            let width = values.len();
            let ptr = env[*pointer].as_ref().expect("defined reg").clone();
            let new_vals: Vec<AffineExpr> = values
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();

            let mut push_args = Vec::with_capacity(5 + width);
            push_args.push(AffineExpr::constant(RAM));
            push_args.push(AffineExpr::constant(width as u64));
            push_args.push(ptr);
            push_args.push(cur_ts.clone());
            push_args.push(AffineExpr::constant(2)); // op = 2 (Write)
            push_args.extend(new_vals);
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: RAM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: push_args,
            });

            ts_cur = Some(cur_ts.add_const(Val::ONE));
            sites.write_sites.push((pc, width, sel.clone()));
            ops.push(VOp::Write { width });
          },
          Instruction::AllocSlice { init, len, dest, .. } => {
            let width = init.len();
            let init_exprs: Vec<AffineExpr> = init
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let len_expr = env[*len].as_ref().expect("defined reg").clone();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();
            let is_zero_len_col = vcols.alloc_poolable();
            // `non_empty = sel * (1 - is_zero)` forces 0 when inactive and serves
            // as the SLICE_INIT lookup enable, so keep it pinned.
            let non_empty_col = vcols.alloc_pinned();
            known_bool_vcols.insert(is_zero_len_col);
            known_bool_vcols.insert(non_empty_col);
            let inv_len_col = vcols.alloc_poolable();
            let base_col = vcols.alloc_poolable();
            let t_after_col = vcols.alloc_poolable();

            let mut l_args = Vec::with_capacity(6 + width);
            l_args.push(AffineExpr::constant(SLICE_INIT));
            l_args.push(AffineExpr::constant(width as u64));
            l_args.push(cur_ts.clone());
            l_args.push(len_expr.clone());
            l_args.extend(init_exprs);
            l_args.push(AffineExpr::col(base_col));
            l_args.push(AffineExpr::col(t_after_col));
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: SLICE_INIT,
              sub_tag: width as u64,
              enable: AffineExpr::col(non_empty_col),
              args: l_args,
            });

            ts_cur = Some(AffineExpr::col(t_after_col));
            env[dest[0]] = Some(AffineExpr::col(base_col));
            env[dest[1]] = Some(len_expr.clone());
            sites.alloc_slice_sites.push((
              pc,
              width,
              sel.clone(),
              is_zero_len_col,
              non_empty_col,
              inv_len_col,
              base_col,
              t_after_col,
            ));
            ops.push(VOp::AllocSlice {
              width,
              len: len_expr,
              cur_ts,
              is_zero_len_col,
              non_empty_col,
              inv_len_col,
              base_col,
              t_after_col,
            });
          },
          Instruction::SliceLen { slice, dest, .. } => {
            let len_expr = env[slice[1]].as_ref().expect("defined reg").clone();
            env[*dest] = Some(len_expr);
          },
          Instruction::SliceRead { slice, index, dest, .. } => {
            let width = dest.len();
            let base = env[slice[0]].as_ref().expect("defined reg").clone();
            let len = env[slice[1]].as_ref().expect("defined reg").clone();
            let idx = env[*index].as_ref().expect("defined reg").clone();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();
            let idx_l0 = vcols.alloc_poolable();
            let idx_l1 = vcols.alloc_poolable();
            let idx_l2 = vcols.alloc_poolable();
            let rem_l0 = vcols.alloc_poolable();
            let rem_l1 = vcols.alloc_poolable();
            let rem_l2 = vcols.alloc_poolable();
            let eff_addr_col = vcols.alloc_poolable();
            let dest_cols: Vec<usize> =
              (0..width).map(|_| vcols.alloc_poolable()).collect();

            for limb in [idx_l0, idx_l1, idx_l2, rem_l0, rem_l1, rem_l2] {
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: RANGE16,
                sub_tag: 0,
                enable: sel.clone(),
                args: vec![
                  AffineExpr::constant(RANGE16),
                  AffineExpr::col(limb),
                ],
              });
            }

            let mut push_args = Vec::with_capacity(5 + width);
            push_args.push(AffineExpr::constant(RAM));
            push_args.push(AffineExpr::constant(width as u64));
            push_args.push(AffineExpr::col(eff_addr_col));
            push_args.push(cur_ts.clone());
            push_args.push(AffineExpr::constant(1)); // op = 1 (Read)
            push_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: RAM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: push_args,
            });

            ts_cur = Some(cur_ts.add_const(Val::ONE));
            for (&r, &col) in dest.iter().zip(&dest_cols) {
              env[r] = Some(AffineExpr::col(col));
            }
            sites.slice_read_sites.push((
              pc,
              width,
              sel.clone(),
              [idx_l0, idx_l1, idx_l2],
              [rem_l0, rem_l1, rem_l2],
              eff_addr_col,
              dest_cols.clone(),
            ));
            ops.push(VOp::SliceRead {
              width,
              base,
              len,
              index: idx,
              idx_limb_cols: [idx_l0, idx_l1, idx_l2],
              rem_limb_cols: [rem_l0, rem_l1, rem_l2],
              eff_addr_col,
              dest_cols,
            });
          },
          Instruction::SliceWrite { slice, index, values, .. } => {
            let width = values.len();
            let base = env[slice[0]].as_ref().expect("defined reg").clone();
            let len = env[slice[1]].as_ref().expect("defined reg").clone();
            let idx = env[*index].as_ref().expect("defined reg").clone();
            let new_vals: Vec<AffineExpr> = values
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let cur_ts =
              ts_cur.as_ref().expect("mutable function clock").clone();
            let idx_l0 = vcols.alloc_poolable();
            let idx_l1 = vcols.alloc_poolable();
            let idx_l2 = vcols.alloc_poolable();
            let rem_l0 = vcols.alloc_poolable();
            let rem_l1 = vcols.alloc_poolable();
            let rem_l2 = vcols.alloc_poolable();
            let eff_addr_col = vcols.alloc_poolable();

            for limb in [idx_l0, idx_l1, idx_l2, rem_l0, rem_l1, rem_l2] {
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: RANGE16,
                sub_tag: 0,
                enable: sel.clone(),
                args: vec![
                  AffineExpr::constant(RANGE16),
                  AffineExpr::col(limb),
                ],
              });
            }

            let mut push_args = Vec::with_capacity(5 + width);
            push_args.push(AffineExpr::constant(RAM));
            push_args.push(AffineExpr::constant(width as u64));
            push_args.push(AffineExpr::col(eff_addr_col));
            push_args.push(cur_ts.clone());
            push_args.push(AffineExpr::constant(2)); // op = 2 (Write)
            push_args.extend(new_vals);
            vlookups.push(VLookup {
              block: live_bi,
              is_push: true,
              bus_tag: RAM,
              sub_tag: width as u64,
              enable: sel.clone(),
              args: push_args,
            });

            ts_cur = Some(cur_ts.add_const(Val::ONE));
            sites.slice_write_sites.push((
              pc,
              width,
              sel.clone(),
              [idx_l0, idx_l1, idx_l2],
              [rem_l0, rem_l1, rem_l2],
              eff_addr_col,
            ));
            ops.push(VOp::SliceWrite {
              width,
              base,
              len,
              index: idx,
              idx_limb_cols: [idx_l0, idx_l1, idx_l2],
              rem_limb_cols: [rem_l0, rem_l1, rem_l2],
              eff_addr_col,
            });
          },
          Instruction::SliceSub { slice, start, len, dest, .. } => {
            let base = env[slice[0]].as_ref().expect("defined reg").clone();
            let parent_len =
              env[slice[1]].as_ref().expect("defined reg").clone();
            let start_expr = env[*start].as_ref().expect("defined reg").clone();
            let new_len_expr = env[*len].as_ref().expect("defined reg").clone();
            let s0 = vcols.alloc_poolable();
            let s1 = vcols.alloc_poolable();
            let s2 = vcols.alloc_poolable();
            let n0 = vcols.alloc_poolable();
            let n1 = vcols.alloc_poolable();
            let n2 = vcols.alloc_poolable();
            let r0 = vcols.alloc_poolable();
            let r1 = vcols.alloc_poolable();
            let r2 = vcols.alloc_poolable();
            let is_zero_new_col = vcols.alloc_poolable();
            // Keep `non_empty_new_col` pinned so `non_empty * (1 - len * inv) = 0`
            // stays degree 3 and vanishes when `sel = 0`.
            let non_empty_new_col = vcols.alloc_pinned();
            known_bool_vcols.insert(is_zero_new_col);
            known_bool_vcols.insert(non_empty_new_col);
            let inv_new_col = vcols.alloc_poolable();
            let out_base_col = vcols.alloc_poolable();

            for limb in [s0, s1, s2, n0, n1, n2, r0, r1, r2] {
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: RANGE16,
                sub_tag: 0,
                enable: sel.clone(),
                args: vec![
                  AffineExpr::constant(RANGE16),
                  AffineExpr::col(limb),
                ],
              });
            }

            env[dest[0]] = Some(AffineExpr::col(out_base_col));
            env[dest[1]] = Some(new_len_expr.clone());
            sites.slice_sub_sites.push((
              pc,
              sel.clone(),
              [s0, s1, s2],
              [n0, n1, n2],
              [r0, r1, r2],
              is_zero_new_col,
              non_empty_new_col,
              inv_new_col,
              out_base_col,
            ));
            ops.push(VOp::SliceSub {
              base,
              parent_len,
              start: start_expr,
              new_len: new_len_expr,
              start_limb_cols: [s0, s1, s2],
              new_len_limb_cols: [n0, n1, n2],
              rem_limb_cols: [r0, r1, r2],
              is_zero_new_col,
              non_empty_new_col,
              inv_new_col,
              out_base_col,
            });
          },
          Instruction::Call { function: callee, args, dest } => {
            let arg_exprs: Vec<AffineExpr> = args
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let dest_cols: Vec<usize> =
              (0..dest.len()).map(|_| vcols.alloc_poolable()).collect();
            if *callee < num_functions && checked.is_mutable(*callee) {
              let t_call_out = vcols.alloc_poolable();
              let cur_ts =
                ts_cur.as_ref().expect("mutable function clock").clone();
              let mut l_args =
                Vec::with_capacity(4 + arg_exprs.len() + dest_cols.len());
              l_args.push(AffineExpr::constant(CALL));
              l_args.push(AffineExpr::constant(*callee as u64));
              l_args.push(cur_ts);
              l_args.extend(arg_exprs);
              l_args.push(AffineExpr::col(t_call_out));
              l_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: CALL,
                sub_tag: *callee as u64,
                enable: sel.clone(),
                args: l_args,
              });
              ts_cur = Some(AffineExpr::col(t_call_out));
              ops.push(VOp::CallMutable {
                callee: *callee,
                t_out_col: t_call_out,
                dest_cols: dest_cols.clone(),
              });
            } else if *callee < num_functions && program_no_memoize {
              let mut l_args =
                Vec::with_capacity(2 + arg_exprs.len() + dest_cols.len());
              l_args.push(AffineExpr::constant(CALL));
              l_args.push(AffineExpr::constant(*callee as u64));
              l_args.extend(arg_exprs);
              l_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: CALL,
                sub_tag: *callee as u64,
                enable: sel.clone(),
                args: l_args,
              });
              ops.push(VOp::CallPurePush {
                callee: *callee,
                dest_cols: dest_cols.clone(),
              });
            } else {
              let mut l_args =
                Vec::with_capacity(2 + arg_exprs.len() + dest_cols.len());
              l_args.push(AffineExpr::constant(CALL));
              l_args.push(AffineExpr::constant(*callee as u64));
              l_args.extend(arg_exprs.iter().cloned());
              l_args.extend(dest_cols.iter().copied().map(AffineExpr::col));
              vlookups.push(VLookup {
                block: live_bi,
                is_push: true,
                bus_tag: CALL,
                sub_tag: *callee as u64,
                enable: sel.clone(),
                args: l_args,
              });
              ops.push(VOp::CallPure {
                callee: *callee,
                args: arg_exprs,
                dest_cols: dest_cols.clone(),
              });
            }
            for (&r, &col) in dest.iter().zip(&dest_cols) {
              env[r] = Some(AffineExpr::col(col));
            }
          },
          Instruction::Hint { key, dest, .. } => {
            let key_exprs: Vec<AffineExpr> = key
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            let dest_cols: Vec<usize> =
              (0..dest.len()).map(|_| vcols.alloc_poolable()).collect();
            for (&r, &col) in dest.iter().zip(&dest_cols) {
              env[r] = Some(AffineExpr::col(col));
            }
            ops.push(VOp::Hint { pc, key: key_exprs, dest_cols });
          },
          Instruction::Branch { tests, .. } if !tests.is_empty() => {
            let taken_target = raw.succs[0];
            let other_target = raw.succs[1];

            // Filter statically known constants, deduplicate, and sort tests
            // canonically by `AffineExpr`.
            let Some(dyn_tests) = canonicalize_branch_tests(tests, &env) else {
              if must_fail[other_target] {
                term = Some(BlockTerm::Fail);
              } else {
                incoming[other_target].push((
                  live_bi,
                  sel.clone(),
                  env.clone(),
                  ts_cur.clone(),
                ));
                term = Some(BlockTerm::Fallthrough { target: other_target });
              }
              break;
            };

            if dyn_tests.is_empty() {
              if must_fail[taken_target] {
                term = Some(BlockTerm::Fail);
              } else {
                incoming[taken_target].push((
                  live_bi,
                  sel.clone(),
                  env.clone(),
                  ts_cur.clone(),
                ));
                term = Some(BlockTerm::Fallthrough { target: taken_target });
              }
            } else {
              // Try collapsing an `m >= 1` variable switch chain testing the
              // exact same canonical expression tuple against pairwise-distinct
              // constant tuples and ending in a must-fail block into an
              // inverse-free, degree-2 `SwitchExhaustive`.
              let mut handled = false;
              {
                let base_regs: Vec<AffineExpr> =
                  dyn_tests.iter().map(|(e, _)| e.clone()).collect();
                let c0_u64: Vec<u64> =
                  dyn_tests.iter().map(|&(_, v)| v).collect();
                let c0_canon: Vec<u64> = c0_u64
                  .iter()
                  .map(|&v| Val::from_u64(v).as_canonical_u64())
                  .collect();
                let mut cases: Vec<(Vec<u64>, usize)> = Vec::new();
                let mut seen_tuples: FxHashSet<Vec<u64>> = FxHashSet::default();
                seen_tuples.insert(c0_canon);
                if !must_fail[taken_target] {
                  cases.push((c0_u64, taken_target));
                }
                let mut cur = other_target;
                while !must_fail[cur] {
                  if preds[cur].len() != 1 || !incoming[cur].is_empty() {
                    break;
                  }
                  let cur_raw = &raw_blocks[cur];
                  if cur_raw.pcs.is_empty() || cur_raw.succs.len() != 2 {
                    break;
                  }
                  let prefix_noop =
                    cur_raw.pcs[..cur_raw.pcs.len() - 1].iter().all(|&p| {
                      matches!(
                        &f.code[p],
                        Instruction::Copy { dest, source }
                          if dest.is_empty() && source.is_empty()
                      ) || matches!(
                        &f.code[p],
                        Instruction::Guard { tests, .. } if tests.is_empty()
                      )
                    });
                  if !prefix_noop {
                    break;
                  }
                  let last_pc = *cur_raw.pcs.last().unwrap();
                  let Instruction::Branch { tests: next_tests, .. } =
                    &f.code[last_pc]
                  else {
                    break;
                  };
                  if next_tests.is_empty() {
                    break;
                  }
                  let Some(next_dyn) =
                    canonicalize_branch_tests(next_tests, &env)
                  else {
                    break;
                  };
                  if next_dyn.len() != base_regs.len()
                    || !next_dyn
                      .iter()
                      .zip(&base_regs)
                      .all(|((e, _), b)| e == b)
                  {
                    break;
                  }
                  let nv_u64: Vec<u64> =
                    next_dyn.iter().map(|&(_, v)| v).collect();
                  let nv_canon: Vec<u64> = nv_u64
                    .iter()
                    .map(|&v| Val::from_u64(v).as_canonical_u64())
                    .collect();
                  if !seen_tuples.insert(nv_canon) {
                    break;
                  }
                  let tm = cur_raw.succs[0];
                  let om = cur_raw.succs[1];
                  if !must_fail[tm] {
                    cases.push((nv_u64, tm));
                  }
                  cur = om;
                }

                // Require `cases.len() < 2^30 << p` so `sum(t_i) = 1` over F_p
                // with `t_i in {0, 1}` guarantees exact uniqueness in Z.
                if must_fail[cur] && cases.len() < (1usize << 30) {
                  handled = true;
                  if cases.is_empty() {
                    term = Some(BlockTerm::Fail);
                  } else if cases.len() == 1 {
                    let (cs, tgt) = cases.into_iter().next().unwrap();
                    let mut arm_env = env.clone();
                    for (reg, c) in base_regs.iter().zip(cs) {
                      ops.push(VOp::GuardEq {
                        lhs: reg.clone(),
                        rhs: AffineExpr::constant(c),
                      });
                      replace_expr_with_const(
                        &mut arm_env,
                        reg,
                        Val::from_u64(c),
                      );
                    }
                    incoming[tgt].push((
                      live_bi,
                      sel.clone(),
                      arm_env,
                      ts_cur.clone(),
                    ));
                    term = Some(BlockTerm::Fallthrough { target: tgt });
                  } else {
                    let k = cases.len();
                    let mut case_entries: Vec<(
                      Vec<u64>,
                      usize,
                      Option<usize>,
                    )> = Vec::with_capacity(k);
                    let mut sum_prev = AffineExpr::zero();
                    let (last_cs, tgt_last) = cases.pop().unwrap();
                    for (cs, tgt) in cases {
                      let fc = vcols.alloc_pinned();
                      let flow = AffineExpr::col(fc);
                      sum_prev = sum_prev.add(&flow);
                      let mut arm_env = env.clone();
                      for (reg, &c) in base_regs.iter().zip(&cs) {
                        replace_expr_with_const(
                          &mut arm_env,
                          reg,
                          Val::from_u64(c),
                        );
                      }
                      incoming[tgt].push((
                        live_bi,
                        flow,
                        arm_env,
                        ts_cur.clone(),
                      ));
                      case_entries.push((cs, tgt, Some(fc)));
                    }
                    let rem_expr = sel.sub(&sum_prev);
                    let (last_col, last_flow) =
                      if rem_expr.terms.len() <= MAX_SEL_TERMS {
                        (None, rem_expr)
                      } else {
                        let fc = vcols.alloc_pinned();
                        (Some(fc), AffineExpr::col(fc))
                      };
                    let mut arm_env = env.clone();
                    for (reg, &c) in base_regs.iter().zip(&last_cs) {
                      replace_expr_with_const(
                        &mut arm_env,
                        reg,
                        Val::from_u64(c),
                      );
                    }
                    incoming[tgt_last].push((
                      live_bi,
                      last_flow,
                      arm_env,
                      ts_cur.clone(),
                    ));
                    case_entries.push((last_cs, tgt_last, last_col));
                    term = Some(BlockTerm::SwitchExhaustive {
                      regs: base_regs,
                      cases: case_entries,
                    });
                  }
                }
              }

              if !handled {
                if must_fail[other_target] {
                  let mut arm_env = env.clone();
                  for (reg_expr, val) in &dyn_tests {
                    ops.push(VOp::GuardEq {
                      lhs: reg_expr.clone(),
                      rhs: AffineExpr::constant(*val),
                    });
                    replace_expr_with_const(
                      &mut arm_env,
                      reg_expr,
                      Val::from_u64(*val),
                    );
                  }
                  incoming[taken_target].push((
                    live_bi,
                    sel.clone(),
                    arm_env,
                    ts_cur.clone(),
                  ));
                  term = Some(BlockTerm::Fallthrough { target: taken_target });
                } else if must_fail[taken_target] {
                  let mut other_env = env.clone();
                  if dyn_tests.len() == 1 {
                    let (reg_expr, val) = dyn_tests.into_iter().next().unwrap();
                    if let Some((bool_col, expect_one)) =
                      as_known_bool_test(&reg_expr, val, &known_bool_vcols)
                    {
                      // Known boolean `!= 1` is `== 0`, `!= 0` is `== 1` (0 inv_col, deg 2).
                      let expected_other = if expect_one { 0u64 } else { 1u64 };
                      let bool_expr = AffineExpr::col(bool_col);
                      ops.push(VOp::GuardEq {
                        lhs: bool_expr.clone(),
                        rhs: AffineExpr::constant(expected_other),
                      });
                      replace_expr_with_const(
                        &mut other_env,
                        &bool_expr,
                        Val::from_u64(expected_other),
                      );
                      replace_expr_with_const(
                        &mut other_env,
                        &reg_expr,
                        if Val::from_u64(val) == Val::ZERO {
                          Val::ONE
                        } else {
                          Val::ZERO
                        },
                      );
                    } else {
                      let inv_col = vcols.alloc_poolable();
                      ops.push(VOp::AssertNeq {
                        expr: reg_expr,
                        value: val,
                        inv_col,
                      });
                    }
                  } else {
                    let mut test_cols = Vec::with_capacity(dyn_tests.len());
                    for (reg_expr, val) in dyn_tests {
                      let inv_col = vcols.alloc_poolable();
                      test_cols.push(BranchMultiTest {
                        reg: reg_expr,
                        value: val,
                        inv_col,
                      });
                    }
                    ops.push(VOp::AssertNotAllEq { tests: test_cols });
                  }
                  incoming[other_target].push((
                    live_bi,
                    sel.clone(),
                    other_env,
                    ts_cur.clone(),
                  ));
                  term = Some(BlockTerm::Fallthrough { target: other_target });
                } else if dyn_tests.len() == 1 {
                  let (reg_expr, val) = dyn_tests.into_iter().next().unwrap();
                  let taken_flow_col = vcols.alloc_pinned();
                  let taken_flow = AffineExpr::col(taken_flow_col);
                  let other_expr = sel.sub(&taken_flow);
                  let (other_flow_col, other_flow) =
                    if other_expr.terms.len() <= MAX_SEL_TERMS {
                      (None, other_expr)
                    } else {
                      let oc = vcols.alloc_pinned();
                      (Some(oc), AffineExpr::col(oc))
                    };
                  let mut taken_env = env.clone();
                  replace_expr_with_const(
                    &mut taken_env,
                    &reg_expr,
                    Val::from_u64(val),
                  );
                  if let Some((bool_col, expect_one)) =
                    as_known_bool_test(&reg_expr, val, &known_bool_vcols)
                  {
                    let bool_expr = AffineExpr::col(bool_col);
                    let mut other_env = env.clone();
                    replace_expr_with_const(
                      &mut taken_env,
                      &bool_expr,
                      if expect_one { Val::ONE } else { Val::ZERO },
                    );
                    replace_expr_with_const(
                      &mut other_env,
                      &bool_expr,
                      if expect_one { Val::ZERO } else { Val::ONE },
                    );
                    replace_expr_with_const(
                      &mut other_env,
                      &reg_expr,
                      if Val::from_u64(val) == Val::ZERO {
                        Val::ONE
                      } else {
                        Val::ZERO
                      },
                    );
                    incoming[taken_target].push((
                      live_bi,
                      taken_flow,
                      taken_env,
                      ts_cur.clone(),
                    ));
                    incoming[other_target].push((
                      live_bi,
                      other_flow,
                      other_env,
                      ts_cur.clone(),
                    ));
                    term = Some(BlockTerm::BranchSingleBool {
                      reg: bool_expr,
                      expect_one,
                      taken_target,
                      taken_flow_col,
                      other_target,
                      other_flow_col,
                    });
                  } else {
                    let inv_col = vcols.alloc_poolable();
                    incoming[taken_target].push((
                      live_bi,
                      taken_flow,
                      taken_env,
                      ts_cur.clone(),
                    ));
                    incoming[other_target].push((
                      live_bi,
                      other_flow,
                      env.clone(),
                      ts_cur.clone(),
                    ));
                    term = Some(BlockTerm::BranchSingle {
                      reg: reg_expr,
                      value: val,
                      inv_col,
                      taken_target,
                      taken_flow_col,
                      other_target,
                      other_flow_col,
                    });
                  }
                } else {
                  let mut test_cols = Vec::with_capacity(dyn_tests.len());
                  let mut taken_env = env.clone();
                  for (reg_expr, val) in dyn_tests {
                    let inv_col = vcols.alloc_poolable();
                    replace_expr_with_const(
                      &mut taken_env,
                      &reg_expr,
                      Val::from_u64(val),
                    );
                    test_cols.push(BranchMultiTest {
                      reg: reg_expr,
                      value: val,
                      inv_col,
                    });
                  }
                  let taken_flow_col = vcols.alloc_pinned();
                  let taken_flow = AffineExpr::col(taken_flow_col);
                  let other_expr = sel.sub(&taken_flow);
                  let (other_flow_col, other_flow) =
                    if other_expr.terms.len() <= MAX_SEL_TERMS {
                      (None, other_expr)
                    } else {
                      let oc = vcols.alloc_pinned();
                      (Some(oc), AffineExpr::col(oc))
                    };
                  incoming[taken_target].push((
                    live_bi,
                    taken_flow,
                    taken_env,
                    ts_cur.clone(),
                  ));
                  incoming[other_target].push((
                    live_bi,
                    other_flow,
                    env.clone(),
                    ts_cur.clone(),
                  ));
                  term = Some(BlockTerm::BranchMulti {
                    tests: test_cols,
                    taken_target,
                    taken_flow_col,
                    other_target,
                    other_flow_col,
                  });
                }
              }
            }
          },
          Instruction::Branch { .. } => {
            // Empty test list: unconditional fallthrough.
          },
          Instruction::Jump { .. } => {
            let target = raw.succs[0];
            if must_fail[target] {
              term = Some(BlockTerm::Fail);
            } else {
              incoming[target].push((
                live_bi,
                sel.clone(),
                env.clone(),
                ts_cur.clone(),
              ));
              term = Some(BlockTerm::Fallthrough { target });
            }
          },
          Instruction::Ret { value } => {
            let ret_vals: Vec<AffineExpr> = value
              .iter()
              .map(|&r| env[r].as_ref().expect("defined reg").clone())
              .collect();
            term =
              Some(BlockTerm::Ret { values: ret_vals, ts_out: ts_cur.clone() });
          },
          Instruction::Fail { .. } => {
            term = Some(BlockTerm::Fail);
          },
        }
      }

      let term = match term {
        Some(t) => t,
        None => {
          let target = raw.succs[0];
          if must_fail[target] {
            BlockTerm::Fail
          } else {
            incoming[target].push((live_bi, sel.clone(), env, ts_cur));
            BlockTerm::Fallthrough { target }
          }
        },
      };

      vblocks.push(VBlock { sel, sel_mat, phis, ops, term });
    }

    // Remap block targets in this member's `VBlock.term` from raw block indices
    // to global dense live block indices.
    for blk in &mut vblocks[start_live..] {
      match &mut blk.term {
        BlockTerm::Fallthrough { target } => {
          *target = raw_to_live[*target].expect("live fallthrough target");
        },
        BlockTerm::BranchSingle { taken_target, other_target, .. }
        | BlockTerm::BranchSingleBool { taken_target, other_target, .. }
        | BlockTerm::BranchMulti { taken_target, other_target, .. } => {
          *taken_target =
            raw_to_live[*taken_target].expect("live taken target");
          *other_target =
            raw_to_live[*other_target].expect("live other target");
        },
        BlockTerm::SwitchExhaustive { cases, .. } => {
          for (_, tgt, _) in cases {
            *tgt = raw_to_live[*tgt].expect("live switch target");
          }
        },
        BlockTerm::Ret { .. } | BlockTerm::Fail => {},
      }
    }

    let end_live = vblocks.len();
    member_block_ranges.push(start_live..end_live);
    member_sites.push(sites);
  }

  // -------------------------------------------------------------------------
  // Stage B: Exact mutual exclusivity across live CFG blocks (and pairwise
  //          mutual exclusivity across distinct members in this group).
  let num_live_blocks = vblocks.len();
  let (mutex, non_mutex_mask) =
    compute_grouped_mutual_exclusivity(&vblocks, &member_block_ranges);

  // -------------------------------------------------------------------------
  // Stage C: Compute virtual-column touch sets and safely coalesce Phis.
  let num_vcols = vcols.len();
  let mut touch: Vec<BitSet> = vec![BitSet::new(num_live_blocks); num_vcols];
  for (bi, blk) in vblocks.iter().enumerate() {
    blk.sel.record_touch(bi, &mut touch);
    if let Some((sc, expr)) = &blk.sel_mat {
      touch[*sc].set(bi);
      expr.record_touch(bi, &mut touch);
    }
    for phi in &blk.phis {
      touch[phi.dest].set(bi);
      for (pred_bi, flow, val) in &phi.sources {
        flow.record_touch(bi, &mut touch);
        val.record_touch(*pred_bi, &mut touch);
      }
    }
    for op in &blk.ops {
      record_vop_touch(op, bi, &mut touch);
    }
    match &blk.term {
      BlockTerm::Fallthrough { .. } | BlockTerm::Fail => {},
      BlockTerm::BranchSingle {
        reg,
        inv_col,
        taken_flow_col,
        other_flow_col,
        ..
      } => {
        reg.record_touch(bi, &mut touch);
        touch[*inv_col].set(bi);
        touch[*taken_flow_col].set(bi);
        if let Some(oc) = other_flow_col {
          touch[*oc].set(bi);
        }
      },
      BlockTerm::BranchSingleBool {
        reg,
        taken_flow_col,
        other_flow_col,
        ..
      } => {
        reg.record_touch(bi, &mut touch);
        touch[*taken_flow_col].set(bi);
        if let Some(oc) = other_flow_col {
          touch[*oc].set(bi);
        }
      },
      BlockTerm::BranchMulti {
        tests, taken_flow_col, other_flow_col, ..
      } => {
        for tc in tests {
          tc.reg.record_touch(bi, &mut touch);
          touch[tc.inv_col].set(bi);
        }
        touch[*taken_flow_col].set(bi);
        if let Some(oc) = other_flow_col {
          touch[*oc].set(bi);
        }
      },
      BlockTerm::SwitchExhaustive { regs, cases } => {
        for reg in regs {
          reg.record_touch(bi, &mut touch);
        }
        for (_, _, fc) in cases {
          if let Some(c) = *fc {
            touch[c].set(bi);
          }
        }
      },
      BlockTerm::Ret { values, ts_out } => {
        for v in values {
          v.record_touch(bi, &mut touch);
        }
        if let Some(ts) = ts_out {
          ts.record_touch(bi, &mut touch);
        }
      },
    }
  }
  for lk in &vlookups {
    lk.enable.record_touch(lk.block, &mut touch);
    for arg in &lk.args {
      arg.record_touch(lk.block, &mut touch);
    }
  }

  let phi_alias = coalesce_phis(
    &mut vblocks,
    &mut vlookups,
    &vcols.kinds,
    &mutex,
    &mut touch,
  );

  // -------------------------------------------------------------------------
  // Stage D: Lookup grouping + interference graph coloring into physical cols.
  let candidate_groups =
    group_candidate_lookups(&vlookups, &vcols.kinds, &mutex);
  let (phys_of_canon, mut pool_slots, mut next_phys) = color_virtual_columns(
    &vcols.kinds,
    &touch,
    &non_mutex_mask,
    &vlookups,
    &candidate_groups,
  );

  // Compose `phi_alias` -> `phys_of_canon` for every original virtual column.
  let phys_map: Vec<usize> = (0..num_vcols)
    .map(|v| {
      let c = phi_alias[v];
      let p = phys_of_canon[c];
      debug_assert!(
        p != usize::MAX
          || (vcols.kinds[c] == VColKind::Poolable && touch[c].is_empty()),
        "live virtual column {v} (canon {c}) was not assigned a physical column"
      );
      if p == usize::MAX { 0 } else { p }
    })
    .collect();

  // Remap all VBlocks and VLookups to physical column indices.
  for blk in &mut vblocks {
    blk.sel = blk.sel.remap_cols(&phys_map);
    if let Some((c, expr)) = &mut blk.sel_mat {
      *c = phys_map[*c];
      *expr = expr.remap_cols(&phys_map);
    }
    for phi in &mut blk.phis {
      phi.dest = phys_map[phi.dest];
      for (_, flow, val) in &mut phi.sources {
        *flow = flow.remap_cols(&phys_map);
        *val = val.remap_cols(&phys_map);
      }
    }
    for op in &mut blk.ops {
      remap_vop(op, &phys_map);
    }
    remap_term_cols(&mut blk.term, &phys_map);
  }
  for lk in &mut vlookups {
    lk.enable = lk.enable.remap_cols(&phys_map);
    for arg in &mut lk.args {
      *arg = arg.remap_cols(&phys_map);
    }
  }

  // -------------------------------------------------------------------------
  // Stage E: Emit degree-<=3 AIR constraints, merge lookups with pooled mux
  //          columns, and assemble CompiledFunction(s) + FunctionChipLayout(s).
  let total_pinned =
    vcols.kinds.iter().filter(|&&k| k == VColKind::Pinned).count();
  let active_phys = phys_map[active_col];
  let member_sel_phys: Vec<usize> =
    member_sel_cols.iter().map(|&c| phys_map[c]).collect();
  let mult_phys = mult_col.map(|c| phys_map[c]);
  let t_in_phys = t_in_col.map(|c| phys_map[c]);
  let t_out_phys = t_out_col.map(|c| phys_map[c]);
  let arg_phys: Vec<usize> = arg_cols.iter().map(|&c| phys_map[c]).collect();
  let out_phys: Vec<usize> = out_cols.iter().map(|&c| phys_map[c]).collect();

  let mut constraints: Vec<Expr<Val>> = Vec::new();
  let mut lookups: Vec<Lookup<Expr<Val>>> = Vec::new();

  let active = main_var(active_phys);
  constraints.push(active.clone() * (active.clone() - constant(1)));

  if members.len() >= 2 {
    let mut sum_sel: Option<Expr<Val>> = None;
    for &ms_phys in &member_sel_phys {
      let ms = main_var(ms_phys);
      // ms * (ms - active) = 0  (degree 2):
      //   active = 0 => ms^2 = 0 => ms = 0
      //   active = 1 => ms in {0, 1}
      constraints.push(ms.clone() * (ms.clone() - active.clone()));
      sum_sel = Some(match sum_sel {
        None => ms,
        Some(prev) => prev + ms,
      });
    }
    // sum(member_sel_m) = active  (degree 1):
    //   active = 1 => exactly one member_sel_m = 1, all others = 0
    constraints.push(sum_sel.unwrap() - active.clone());
  }

  if let Some(m) = mult_phys {
    constraints.push((constant(1) - active.clone()) * main_var(m));
  }

  // Receive lookup(s): one per distinct `(in_w, out_w)` signature bucket in
  // this group (collapses to a single receive lookup when all members share
  // `(in_w, out_w)`!).
  let mut sig_buckets: Vec<(usize, usize, Vec<usize>)> = Vec::new();
  for (m, &fn_id) in members.iter().enumerate() {
    let iw = checked.inputs[fn_id].width();
    let ow = checked.outputs[fn_id].width();
    if let Some((_, _, bucket)) =
      sig_buckets.iter_mut().find(|(biw, bow, _)| *biw == iw && *bow == ow)
    {
      bucket.push(m);
    } else {
      sig_buckets.push((iw, ow, vec![m]));
    }
  }
  let single_sig = sig_buckets.len() == 1;
  for (iw, ow, bucket) in &sig_buckets {
    let fn_id_expr = build_fn_id_expr(members, bucket, &member_sel_phys);
    if is_mutable {
      let en = if single_sig {
        active.clone()
      } else {
        build_sum_sel_expr(bucket, &member_sel_phys)
      };
      let mut recv_args = Vec::with_capacity(4 + iw + ow);
      recv_args.push(constant(CALL));
      recv_args.push(fn_id_expr);
      recv_args.push(main_var(t_in_phys.unwrap()));
      recv_args.extend(arg_phys[..*iw].iter().copied().map(main_var));
      recv_args.push(main_var(t_out_phys.unwrap()));
      recv_args.extend(out_phys[..*ow].iter().copied().map(main_var));
      lookups.push(Lookup::pull(en, recv_args));
    } else if program_no_memoize {
      let en = if single_sig {
        active.clone()
      } else {
        build_sum_sel_expr(bucket, &member_sel_phys)
      };
      let mut recv_args = Vec::with_capacity(2 + iw + ow);
      recv_args.push(constant(CALL));
      recv_args.push(fn_id_expr);
      recv_args.extend(arg_phys[..*iw].iter().copied().map(main_var));
      recv_args.extend(out_phys[..*ow].iter().copied().map(main_var));
      lookups.push(Lookup::pull(en, recv_args));
    } else {
      let mut recv_args = Vec::with_capacity(2 + iw + ow);
      recv_args.push(constant(CALL));
      recv_args.push(fn_id_expr);
      recv_args.extend(arg_phys[..*iw].iter().copied().map(main_var));
      recv_args.extend(out_phys[..*ow].iter().copied().map(main_var));
      lookups.push(Lookup::pull(main_var(mult_phys.unwrap()), recv_args));
    }
  }

  let pow2_16 = constant(1u64 << 16);
  let pow2_32 = constant(1u64 << 32);

  let mut compiled_blocks: Vec<CompiledBlock> =
    Vec::with_capacity(num_live_blocks);
  let mut block_to_member: Vec<usize> = vec![0; num_live_blocks];
  for (m, range) in member_block_ranges.iter().enumerate() {
    for b in range.clone() {
      block_to_member[b] = m;
    }
  }
  type ReturnTerm = (AffineExpr, Vec<AffineExpr>, Option<AffineExpr>);
  let mut member_return_terms: Vec<Vec<ReturnTerm>> =
    vec![Vec::new(); members.len()];
  let mut all_return_terms: Vec<ReturnTerm> = Vec::new();

  for (bi, blk) in vblocks.into_iter().enumerate() {
    let sel_expr = blk.sel.to_expr();
    if let Some((sc, ref sum_affine)) = blk.sel_mat {
      constraints.push(main_var(sc) - sum_affine.to_expr());
    }

    let mut compiled_phis = Vec::with_capacity(blk.phis.len());
    for phi in blk.phis {
      // Guarded phi constraint: `sum_i flow_i * (dest - val_i) = 0` (degree 2).
      // Vanishes when `sel = 0`, allowing `dest` to be pooled across mutex blocks!
      let dest_e = main_var(phi.dest);
      let mut acc: Option<Expr<Val>> = None;
      let mut sources = Vec::with_capacity(phi.sources.len());
      for (_, flow, val) in phi.sources {
        let term = flow.to_expr() * (dest_e.clone() - val.to_expr());
        acc = Some(match acc {
          None => term,
          Some(prev) => prev + term,
        });
        sources.push((flow, val));
      }
      if let Some(c) = acc {
        constraints.push(c);
      }
      compiled_phis.push(PhiOp { dest_col: phi.dest, sources });
    }

    let mut compiled_ops = Vec::with_capacity(blk.ops.len());
    for op in blk.ops {
      match op {
        VOp::EvalAffine { dest_col, expr } => {
          constraints
            .push(sel_expr.clone() * (main_var(dest_col) - expr.to_expr()));
          compiled_ops.push(CompiledOp::EvalAffine { dest_col, expr });
        },
        VOp::Mul { dest_col, left, right } => {
          constraints.push(
            sel_expr.clone()
              * (main_var(dest_col) - left.to_expr() * right.to_expr()),
          );
          compiled_ops.push(CompiledOp::Mul { dest_col, left, right });
        },
        VOp::Div { dest_col, inv_col, left, right } => {
          let r_e = right.to_expr();
          constraints.push(
            sel_expr.clone() * (constant(1) - r_e.clone() * main_var(inv_col)),
          );
          constraints.push(
            sel_expr.clone() * (main_var(dest_col) * r_e - left.to_expr()),
          );
          compiled_ops.push(CompiledOp::Div { dest_col, inv_col, left, right });
        },
        VOp::EqTest { dest_col, inv_col, left, right } => {
          let eq = main_var(dest_col);
          let diff = left.to_expr() - right.to_expr();
          constraints
            .push(sel_expr.clone() * eq.clone() * (eq.clone() - constant(1)));
          constraints.push(sel_expr.clone() * eq.clone() * diff.clone());
          constraints.push(
            sel_expr.clone() * (constant(1) - eq - diff * main_var(inv_col)),
          );
          compiled_ops.push(CompiledOp::EqTest {
            dest_col,
            inv_col,
            left,
            right,
          });
        },
        VOp::GuardEq { lhs, rhs } => {
          let diff = lhs.sub(&rhs);
          if !diff.is_zero() {
            constraints.push(sel_expr.clone() * diff.to_expr());
          }
        },
        VOp::AssertNeq { expr, value, inv_col } => {
          let diff = expr.to_expr() - constant(value);
          constraints
            .push(sel_expr.clone() * (constant(1) - diff * main_var(inv_col)));
          compiled_ops.push(CompiledOp::AssertNeq { expr, value, inv_col });
        },
        VOp::AssertNotAllEq { tests } => {
          let mut bezout: Option<Expr<Val>> = None;
          for tc in &tests {
            let diff = tc.reg.to_expr() - constant(tc.value);
            let prod = diff * main_var(tc.inv_col);
            bezout = Some(match bezout {
              None => prod,
              Some(prev) => prev + prod,
            });
          }
          constraints.push(sel_expr.clone() * (constant(1) - bezout.unwrap()));
          compiled_ops.push(CompiledOp::AssertNotAllEq { tests });
        },
        VOp::Store { values, addr_col } => {
          compiled_ops.push(CompiledOp::Store { values, addr_col });
        },
        VOp::Load { width, pointer, dest_cols } => {
          compiled_ops.push(CompiledOp::Load { width, pointer, dest_cols });
        },
        VOp::Alloc { width, addr_col } => {
          compiled_ops.push(CompiledOp::Alloc { width, addr_col });
        },
        VOp::Read { width, dest_cols } => {
          compiled_ops.push(CompiledOp::Read { width, dest_cols });
        },
        VOp::Write { width } => {
          compiled_ops.push(CompiledOp::Write { width });
        },
        VOp::AllocSlice {
          width,
          len,
          cur_ts,
          is_zero_len_col,
          non_empty_col,
          inv_len_col,
          base_col,
          t_after_col,
        } => {
          let is_zero = main_var(is_zero_len_col);
          let non_empty = main_var(non_empty_col);
          let inv_len = main_var(inv_len_col);
          let base = main_var(base_col);
          let t_after = main_var(t_after_col);
          let len_e = len.to_expr();
          let ts_e = cur_ts.to_expr();
          constraints.push(
            sel_expr.clone()
              * is_zero.clone()
              * (is_zero.clone() - constant(1)),
          );
          constraints.push(sel_expr.clone() * is_zero.clone() * len_e.clone());
          constraints.push(
            non_empty.clone() - sel_expr.clone() * (constant(1) - is_zero),
          );
          constraints
            .push(non_empty.clone() * (constant(1) - len_e.clone() * inv_len));
          let empty_active = sel_expr.clone() - non_empty.clone();
          constraints.push(empty_active.clone() * base);
          constraints.push(empty_active * (t_after.clone() - ts_e.clone()));
          constraints.push(non_empty * (t_after - ts_e - len_e));
          compiled_ops.push(CompiledOp::AllocSlice {
            width,
            len,
            is_zero_len_col,
            non_empty_col,
            inv_len_col,
            base_col,
            t_after_col,
          });
        },
        VOp::SliceRead {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
          dest_cols,
        } => {
          let idx_sum = main_var(idx_limb_cols[0])
            + pow2_16.clone() * main_var(idx_limb_cols[1])
            + pow2_32.clone() * main_var(idx_limb_cols[2]);
          let rem_sum = main_var(rem_limb_cols[0])
            + pow2_16.clone() * main_var(rem_limb_cols[1])
            + pow2_32.clone() * main_var(rem_limb_cols[2]);
          constraints.push(sel_expr.clone() * (index.to_expr() - idx_sum));
          constraints.push(
            sel_expr.clone()
              * (len.to_expr() - constant(1) - index.to_expr() - rem_sum),
          );
          constraints.push(
            sel_expr.clone()
              * (main_var(eff_addr_col) - base.to_expr() - index.to_expr()),
          );
          compiled_ops.push(CompiledOp::SliceRead {
            width,
            base,
            len,
            index,
            idx_limb_cols,
            rem_limb_cols,
            eff_addr_col,
            dest_cols,
          });
        },
        VOp::SliceWrite {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
        } => {
          let idx_sum = main_var(idx_limb_cols[0])
            + pow2_16.clone() * main_var(idx_limb_cols[1])
            + pow2_32.clone() * main_var(idx_limb_cols[2]);
          let rem_sum = main_var(rem_limb_cols[0])
            + pow2_16.clone() * main_var(rem_limb_cols[1])
            + pow2_32.clone() * main_var(rem_limb_cols[2]);
          constraints.push(sel_expr.clone() * (index.to_expr() - idx_sum));
          constraints.push(
            sel_expr.clone()
              * (len.to_expr() - constant(1) - index.to_expr() - rem_sum),
          );
          constraints.push(
            sel_expr.clone()
              * (main_var(eff_addr_col) - base.to_expr() - index.to_expr()),
          );
          compiled_ops.push(CompiledOp::SliceWrite {
            width,
            base,
            len,
            index,
            idx_limb_cols,
            rem_limb_cols,
            eff_addr_col,
          });
        },
        VOp::SliceSub {
          base,
          parent_len,
          start,
          new_len,
          start_limb_cols,
          new_len_limb_cols,
          rem_limb_cols,
          is_zero_new_col,
          non_empty_new_col,
          inv_new_col,
          out_base_col,
        } => {
          let start_sum = main_var(start_limb_cols[0])
            + pow2_16.clone() * main_var(start_limb_cols[1])
            + pow2_32.clone() * main_var(start_limb_cols[2]);
          let new_len_sum = main_var(new_len_limb_cols[0])
            + pow2_16.clone() * main_var(new_len_limb_cols[1])
            + pow2_32.clone() * main_var(new_len_limb_cols[2]);
          let rem_sum = main_var(rem_limb_cols[0])
            + pow2_16.clone() * main_var(rem_limb_cols[1])
            + pow2_32.clone() * main_var(rem_limb_cols[2]);
          constraints.push(sel_expr.clone() * (start.to_expr() - start_sum));
          constraints
            .push(sel_expr.clone() * (new_len.to_expr() - new_len_sum));
          constraints.push(
            sel_expr.clone()
              * (parent_len.to_expr()
                - start.to_expr()
                - new_len.to_expr()
                - rem_sum),
          );
          let is_zero = main_var(is_zero_new_col);
          let non_empty = main_var(non_empty_new_col);
          let inv_new = main_var(inv_new_col);
          let out_base = main_var(out_base_col);
          let new_len_e = new_len.to_expr();
          constraints.push(
            sel_expr.clone()
              * is_zero.clone()
              * (is_zero.clone() - constant(1)),
          );
          constraints
            .push(sel_expr.clone() * is_zero.clone() * new_len_e.clone());
          constraints.push(
            non_empty.clone() - sel_expr.clone() * (constant(1) - is_zero),
          );
          constraints
            .push(non_empty.clone() * (constant(1) - new_len_e * inv_new));
          constraints
            .push((sel_expr.clone() - non_empty.clone()) * out_base.clone());
          constraints
            .push(non_empty * (out_base - base.to_expr() - start.to_expr()));
          compiled_ops.push(CompiledOp::SliceSub {
            base,
            parent_len,
            start,
            new_len,
            start_limb_cols,
            new_len_limb_cols,
            rem_limb_cols,
            is_zero_new_col,
            non_empty_new_col,
            inv_new_col,
            out_base_col,
          });
        },
        VOp::CallPure { callee, args, dest_cols } => {
          compiled_ops.push(CompiledOp::CallPure { callee, args, dest_cols });
        },
        VOp::CallPurePush { callee, dest_cols } => {
          compiled_ops.push(CompiledOp::CallPurePush { callee, dest_cols });
        },
        VOp::CallMutable { callee, t_out_col, dest_cols } => {
          compiled_ops.push(CompiledOp::CallMutable {
            callee,
            t_out_col,
            dest_cols,
          });
        },
        VOp::Hint { pc, key, dest_cols } => {
          compiled_ops.push(CompiledOp::Hint { pc, key, dest_cols });
        },
      }
    }

    match &blk.term {
      BlockTerm::Fallthrough { .. } => {},
      BlockTerm::BranchSingle {
        reg,
        value,
        inv_col,
        taken_flow_col,
        other_flow_col,
        ..
      } => {
        let taken = main_var(*taken_flow_col);
        let diff = reg.to_expr() - constant(*value);
        // 2-column 1-test branch (degree <= 3):
        //   taken * (taken - sel) = 0
        //   taken * diff = 0
        //   (sel - taken) * (1 - diff * inv) = 0
        constraints.push(taken.clone() * (taken.clone() - sel_expr.clone()));
        constraints.push(taken.clone() * diff.clone());
        let other = match other_flow_col {
          Some(oc) => {
            constraints.push(main_var(*oc) + taken - sel_expr.clone());
            main_var(*oc)
          },
          None => sel_expr.clone() - taken,
        };
        constraints.push(other * (constant(1) - diff * main_var(*inv_col)));
      },
      BlockTerm::BranchSingleBool {
        reg,
        expect_one,
        taken_flow_col,
        other_flow_col,
        ..
      } => {
        let taken = main_var(*taken_flow_col);
        // Known-boolean 1-test branch (degree 2, 0 inv_col):
        //   expect_one == true:  taken - sel * reg = 0
        //   expect_one == false: taken - sel * (1 - reg) = 0
        if *expect_one {
          constraints.push(taken.clone() - sel_expr.clone() * reg.to_expr());
        } else {
          constraints.push(
            taken.clone() - sel_expr.clone() * (constant(1) - reg.to_expr()),
          );
        }
        if let Some(oc) = other_flow_col {
          constraints.push(main_var(*oc) + taken - sel_expr.clone());
        }
      },
      BlockTerm::BranchMulti {
        tests, taken_flow_col, other_flow_col, ..
      } => {
        // Bezout multi-test branch (degree <= 3, m inv_cols, 0 eq_col, 0 and_col):
        //   taken * (taken - sel) = 0
        //   taken * (reg_i - val_i) = 0  for each i
        //   other * (1 - sum_i (reg_i - val_i) * inv_i) = 0
        let taken = main_var(*taken_flow_col);
        constraints.push(taken.clone() * (taken.clone() - sel_expr.clone()));
        let mut bezout: Option<Expr<Val>> = None;
        for tc in tests {
          let diff = tc.reg.to_expr() - constant(tc.value);
          constraints.push(taken.clone() * diff.clone());
          let prod = diff * main_var(tc.inv_col);
          bezout = Some(match bezout {
            None => prod,
            Some(prev) => prev + prod,
          });
        }
        let other = match other_flow_col {
          Some(oc) => {
            constraints.push(main_var(*oc) + taken - sel_expr.clone());
            main_var(*oc)
          },
          None => sel_expr.clone() - taken,
        };
        constraints.push(other * (constant(1) - bezout.unwrap()));
      },
      BlockTerm::SwitchExhaustive { regs, cases } => {
        // Degree-2 inverse-free exhaustive switch (m >= 1):
        //   t_i * (t_i - sel) = 0 for every arm i
        //   sum(t_i) = sel (exact by construction if last arm is affine)
        //   For each coordinate d in 0..m:
        //     sel * regs[d] - sum_i c_{i,d} * t_i = 0
        let k = cases.len();
        let mut sum_prev = AffineExpr::zero();
        let mut arm_exprs: Vec<Expr<Val>> = Vec::with_capacity(k);
        for (_, _, fc) in &cases[..k - 1] {
          let col = fc.expect("non-last switch case must have flow col");
          let t = main_var(col);
          constraints.push(t.clone() * (t.clone() - sel_expr.clone()));
          sum_prev = sum_prev.add(&AffineExpr::col(col));
          arm_exprs.push(t);
        }
        let (_, _, last_fc) = &cases[k - 1];
        let last_expr = match *last_fc {
          Some(col) => {
            let total = sum_prev.add(&AffineExpr::col(col)).sub(&blk.sel);
            constraints.push(total.to_expr());
            main_var(col)
          },
          None => blk.sel.sub(&sum_prev).to_expr(),
        };
        constraints
          .push(last_expr.clone() * (last_expr.clone() - sel_expr.clone()));
        arm_exprs.push(last_expr);

        for (d, reg) in regs.iter().enumerate() {
          let c0_val = Val::from_u64(cases[0].0[d]);
          if cases.iter().all(|(cs, _, _)| Val::from_u64(cs[d]) == c0_val) {
            let diff = reg.sub(&AffineExpr::from_val(c0_val));
            if !diff.is_zero() {
              constraints.push(sel_expr.clone() * diff.to_expr());
            }
          } else {
            let mut weighted: Option<Expr<Val>> = None;
            for ((cs, _, _), t) in cases.iter().zip(&arm_exprs) {
              let c_val = Val::from_u64(cs[d]);
              if c_val != Val::ZERO {
                let term = if c_val == Val::ONE {
                  t.clone()
                } else {
                  Expr::constant(c_val) * t.clone()
                };
                weighted = Some(match weighted {
                  None => term,
                  Some(prev) => prev + term,
                });
              }
            }
            let lhs = sel_expr.clone() * reg.to_expr();
            constraints.push(match weighted {
              None => lhs,
              Some(rhs) => lhs - rhs,
            });
          }
        }
      },
      BlockTerm::Ret { values, ts_out } => {
        let rt = (blk.sel.clone(), values.clone(), ts_out.clone());
        member_return_terms[block_to_member[bi]].push(rt.clone());
        all_return_terms.push(rt);
      },
      BlockTerm::Fail => {
        constraints.push(sel_expr);
      },
    }

    compiled_blocks.push(CompiledBlock {
      sel_mat: blk.sel_mat,
      phis: compiled_phis,
      ops: compiled_ops,
      post_ops: Vec::new(),
      term: blk.term,
    });
  }

  // Tie each member selector to the sum of its return block selectors, and tie
  // shared `out_cols` / `t_out_col` to the sum across all return blocks.
  for (m, m_terms) in member_return_terms.iter().enumerate() {
    let ms_phys = member_sel_phys[m];
    if m_terms.is_empty() {
      constraints.push(main_var(ms_phys));
    } else {
      let mut ret_sel_sum = AffineExpr::zero();
      for (sc, _, _) in m_terms {
        ret_sel_sum = ret_sel_sum.add(sc);
      }
      let diff = AffineExpr::col(ms_phys).sub(&ret_sel_sum);
      if !diff.is_zero() {
        constraints.push(diff.to_expr());
      }
    }
  }

  if !all_return_terms.is_empty() {
    for (j, &out_col) in out_phys.iter().enumerate() {
      let mut sum: Option<Expr<Val>> = None;
      for (sc, vals, _) in &all_return_terms {
        if j < vals.len() {
          let term = sc.to_expr() * vals[j].to_expr();
          sum = Some(match sum {
            None => term,
            Some(prev) => prev + term,
          });
        }
      }
      match sum {
        None => constraints.push(main_var(out_col)),
        Some(s) => constraints.push(main_var(out_col) - s),
      }
    }
    if let Some(tout_col) = t_out_phys {
      let mut sum = all_return_terms[0].0.to_expr()
        * all_return_terms[0].2.as_ref().unwrap().to_expr();
      for (sc, _, ts) in &all_return_terms[1..] {
        sum = sum + sc.to_expr() * ts.as_ref().unwrap().to_expr();
      }
      constraints.push(main_var(tout_col) - sum);
    }
  } else {
    for &out_col in &out_phys {
      constraints.push(main_var(out_col));
    }
    if let Some(tout_col) = t_out_phys {
      constraints.push(main_var(tout_col));
    }
  }

  // -------------------------------------------------------------------------
  // Final mutually exclusive lookup merging with pooled mux columns.
  type MuxKey = Vec<(usize, AffineExpr, AffineExpr)>;
  let mut mux_cache: FxHashMap<MuxKey, usize> = FxHashMap::default();
  let mut worklist: Vec<Vec<usize>> = candidate_groups;
  let mut wi = 0usize;
  while wi < worklist.len() {
    let mut rem = std::mem::take(&mut worklist[wi]);
    wi += 1;
    if rem.is_empty() {
      continue;
    }
    if rem.len() == 1 {
      let lk = &vlookups[rem[0]];
      let args: Vec<Expr<Val>> =
        lk.args.iter().map(AffineExpr::to_expr).collect();
      let en = lk.enable.to_expr();
      lookups.push(if lk.is_push {
        Lookup::push(en, args)
      } else {
        Lookup::pull(en, args)
      });
      continue;
    }

    let arity = vlookups[rem[0]].args.len();
    let mut dropped: Vec<usize> = Vec::new();
    loop {
      if rem.len() == 1 {
        let lk = &vlookups[rem[0]];
        let args: Vec<Expr<Val>> =
          lk.args.iter().map(AffineExpr::to_expr).collect();
        let en = lk.enable.to_expr();
        lookups.push(if lk.is_push {
          Lookup::push(en, args)
        } else {
          Lookup::pull(en, args)
        });
        break;
      }
      let inline_const_mux = |slot: usize| -> Option<AffineExpr> {
        if !rem.iter().all(|&li| vlookups[li].args[slot].as_const().is_some()) {
          return None;
        }
        let mut lin = AffineExpr::zero();
        for &li in &rem {
          let c = vlookups[li].args[slot].as_const().unwrap();
          if c != Val::ZERO {
            lin = lin.add(&vlookups[li].enable.scale(c));
          }
        }
        (lin.terms.len() <= MAX_LINEAR_MUX_TERMS).then_some(lin)
      };

      let mut new_mux_needed = 0usize;
      for slot in 0..arity {
        let first_arg = &vlookups[rem[0]].args[slot];
        if rem.iter().all(|&li| &vlookups[li].args[slot] == first_arg) {
          continue;
        }
        if inline_const_mux(slot).is_some() {
          continue;
        }
        let mut key: MuxKey = rem
          .iter()
          .map(|&li| {
            let lk = &vlookups[li];
            (lk.block, lk.enable.clone(), lk.args[slot].clone())
          })
          .collect();
        key.sort_by_key(|(b, _, _)| *b);
        if !mux_cache.contains_key(&key) {
          new_mux_needed += 1;
        }
      }
      let mut rem_touch = BitSet::new(num_live_blocks);
      for &li in &rem {
        rem_touch.set(vlookups[li].block);
      }
      let free_pool_slots = pool_slots
        .iter()
        .filter(|s| !rem_touch.intersects(&s.conflict))
        .count();
      let net_new_cols = new_mux_needed.saturating_sub(free_pool_slots);
      if net_new_cols < rem.len()
        && new_mux_needed <= rem.len().saturating_mul(2)
      {
        let mut merged_en = AffineExpr::zero();
        for &li in &rem {
          merged_en = merged_en.add(&vlookups[li].enable);
        }
        let mut merged_args = Vec::with_capacity(arity);
        for slot in 0..arity {
          let first_arg = &vlookups[rem[0]].args[slot];
          if rem.iter().all(|&li| &vlookups[li].args[slot] == first_arg) {
            merged_args.push(first_arg.to_expr());
            continue;
          }
          if let Some(lin) = inline_const_mux(slot) {
            merged_args.push(lin.to_expr());
            continue;
          }
          let mut key: MuxKey = rem
            .iter()
            .map(|&li| {
              let lk = &vlookups[li];
              (lk.block, lk.enable.clone(), lk.args[slot].clone())
            })
            .collect();
          key.sort_by_key(|(b, _, _)| *b);
          let mux_col = if let Some(&cached) = mux_cache.get(&key) {
            cached
          } else {
            let mut mux_touch = BitSet::new(num_live_blocks);
            let mut mux_conflict = BitSet::new(num_live_blocks);
            for (b, _, _) in &key {
              mux_touch.set(*b);
              mux_conflict.or_assign(&non_mutex_mask[*b]);
            }
            let si = pool_slots
              .iter()
              .position(|s| !mux_touch.intersects(&s.conflict))
              .unwrap_or_else(|| {
                let phys_col = next_phys;
                next_phys += 1;
                let idx = pool_slots.len();
                pool_slots.push(PoolSlot {
                  phys_col,
                  touch: BitSet::new(num_live_blocks),
                  conflict: BitSet::new(num_live_blocks),
                });
                idx
              });
            pool_slots[si].touch.or_assign(&mux_touch);
            pool_slots[si].conflict.or_assign(&mux_conflict);
            let col = pool_slots[si].phys_col;
            let col_e = main_var(col);
            let mut mux_c: Option<Expr<Val>> = None;
            for (b, en, arg) in &key {
              let term = en.to_expr() * (col_e.clone() - arg.to_expr());
              mux_c = Some(match mux_c {
                None => term,
                Some(prev) => prev + term,
              });
              compiled_blocks[*b].post_ops.push(CompiledOp::MuxWrite {
                enable: en.clone(),
                dest_col: col,
                src: arg.clone(),
              });
            }
            if let Some(c) = mux_c {
              constraints.push(c);
            }
            mux_cache.insert(key, col);
            col
          };
          merged_args.push(main_var(mux_col));
        }
        let is_push = vlookups[rem[0]].is_push;
        lookups.push(if is_push {
          Lookup::push(merged_en.to_expr(), merged_args)
        } else {
          Lookup::pull(merged_en.to_expr(), merged_args)
        });
        break;
      }

      // Drop the member with the fewest shared argument slots with the rest.
      let worst_pos = (0..rem.len())
        .min_by_key(|&pos| {
          let li = rem[pos];
          let mut matches = 0usize;
          for (other_pos, &oj) in rem.iter().enumerate() {
            if other_pos == pos {
              continue;
            }
            matches += vlookups[li]
              .args
              .iter()
              .zip(&vlookups[oj].args)
              .filter(|(a, b)| a == b)
              .count();
          }
          (matches, std::cmp::Reverse(pos))
        })
        .unwrap();
      dropped.push(rem.swap_remove(worst_pos));
    }
    if !dropped.is_empty() {
      worklist.push(dropped);
    }
  }

  let main_width = next_phys;
  if u32::try_from(main_width).is_err() {
    let first_name = &checked.program.functions[members[0]].name;
    return Err(format!("{first_name}: chip width overflow"));
  }

  let ts_next_fallback = t_out_phys.unwrap_or(active_phys);
  let mut compiled_blocks_iter = compiled_blocks.into_iter();
  let mut compiled_members = Vec::with_capacity(members.len());

  for (((member_idx, &fn_id), sites), range) in
    members.iter().enumerate().zip(member_sites).zip(member_block_ranges)
  {
    let f = &checked.program.functions[fn_id];
    let input_width = checked.inputs[fn_id].width();
    let output_width = checked.outputs[fn_id].width();
    let ms_phys = member_sel_phys[member_idx];
    let start = range.start;
    let len = range.len();
    let mut local_blocks: Vec<CompiledBlock> =
      compiled_blocks_iter.by_ref().take(len).collect();
    for blk in &mut local_blocks {
      shift_term_targets_down(&mut blk.term, start);
    }

    let alloc_sites = sites
      .alloc_sites
      .into_iter()
      .map(|(pc, width, sel, addr_col)| AllocSiteLayout {
        pc,
        width,
        enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
        addr_col: phys_map[addr_col],
        ts_next_col: ts_next_fallback,
      })
      .collect();
    let read_sites = sites
      .read_sites
      .into_iter()
      .map(|(pc, width, sel, value_cols)| ReadSiteLayout {
        pc,
        width,
        enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
        value_cols: value_cols.into_iter().map(|c| phys_map[c]).collect(),
        ts_next_col: ts_next_fallback,
      })
      .collect();
    let write_sites = sites
      .write_sites
      .into_iter()
      .map(|(pc, width, sel)| WriteSiteLayout {
        pc,
        width,
        enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
        ts_next_col: ts_next_fallback,
      })
      .collect();
    let alloc_slice_sites = sites
      .alloc_slice_sites
      .into_iter()
      .map(
        |(
          pc,
          width,
          sel,
          is_zero_len_col,
          non_empty_col,
          inv_len_col,
          base_col,
          t_after_col,
        )| AllocSliceSiteLayout {
          pc,
          width,
          enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
          is_zero_len_col: phys_map[is_zero_len_col],
          non_empty_col: phys_map[non_empty_col],
          inv_len_col: phys_map[inv_len_col],
          base_col: phys_map[base_col],
          t_after_col: phys_map[t_after_col],
        },
      )
      .collect();
    let slice_read_sites = sites
      .slice_read_sites
      .into_iter()
      .map(
        |(
          pc,
          width,
          sel,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
          value_cols,
        )| SliceReadSiteLayout {
          pc,
          width,
          enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
          idx_limb_cols: [
            phys_map[idx_limb_cols[0]],
            phys_map[idx_limb_cols[1]],
            phys_map[idx_limb_cols[2]],
          ],
          rem_limb_cols: [
            phys_map[rem_limb_cols[0]],
            phys_map[rem_limb_cols[1]],
            phys_map[rem_limb_cols[2]],
          ],
          eff_addr_col: phys_map[eff_addr_col],
          value_cols: value_cols.into_iter().map(|c| phys_map[c]).collect(),
          ts_next_col: ts_next_fallback,
        },
      )
      .collect();
    let slice_write_sites = sites
      .slice_write_sites
      .into_iter()
      .map(|(pc, width, sel, idx_limb_cols, rem_limb_cols, eff_addr_col)| {
        SliceWriteSiteLayout {
          pc,
          width,
          enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
          idx_limb_cols: [
            phys_map[idx_limb_cols[0]],
            phys_map[idx_limb_cols[1]],
            phys_map[idx_limb_cols[2]],
          ],
          rem_limb_cols: [
            phys_map[rem_limb_cols[0]],
            phys_map[rem_limb_cols[1]],
            phys_map[rem_limb_cols[2]],
          ],
          eff_addr_col: phys_map[eff_addr_col],
          ts_next_col: ts_next_fallback,
        }
      })
      .collect();
    let slice_sub_sites = sites
      .slice_sub_sites
      .into_iter()
      .map(
        |(
          pc,
          sel,
          start_limb_cols,
          new_len_limb_cols,
          rem_limb_cols,
          is_zero_new_col,
          non_empty_new_col,
          inv_new_col,
          out_base_col,
        )| SliceSubSiteLayout {
          pc,
          enable_col: sel.remap_cols(&phys_map).primary_col(ms_phys),
          start_limb_cols: [
            phys_map[start_limb_cols[0]],
            phys_map[start_limb_cols[1]],
            phys_map[start_limb_cols[2]],
          ],
          new_len_limb_cols: [
            phys_map[new_len_limb_cols[0]],
            phys_map[new_len_limb_cols[1]],
            phys_map[new_len_limb_cols[2]],
          ],
          rem_limb_cols: [
            phys_map[rem_limb_cols[0]],
            phys_map[rem_limb_cols[1]],
            phys_map[rem_limb_cols[2]],
          ],
          is_zero_new_col: phys_map[is_zero_new_col],
          non_empty_new_col: phys_map[non_empty_new_col],
          inv_new_col: phys_map[inv_new_col],
          out_base_col: phys_map[out_base_col],
        },
      )
      .collect();

    let layout = FunctionChipLayout {
      fn_id,
      circuit_index,
      name: f.name.clone(),
      is_mutable: f.is_mutable,
      no_memoize: program_no_memoize,
      main_width,
      active_col: active_phys,
      member_sel_col: ms_phys,
      mult_col: mult_phys,
      t_in_col: t_in_phys,
      t_out_col: t_out_phys,
      arg_cols: arg_phys[..input_width].to_vec(),
      out_cols: out_phys[..output_width].to_vec(),
      alloc_sites,
      read_sites,
      write_sites,
      alloc_slice_sites,
      slice_read_sites,
      slice_write_sites,
      slice_sub_sites,
    };
    compiled_members.push(CompiledFunction { layout, blocks: local_blocks });
  }

  let circuit =
    CircuitInputs { main_width, constraints, lookups, ..Default::default() };
  Ok((compiled_members, circuit, total_pinned))
}

// ---------------------------------------------------------------------------
// Witness population (pure linear scan for mutable chips; memoized for pure chips)

fn populate_grouped_pure_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  functions: &[CompiledFunction],
  group: &[usize],
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let width = functions[group[0]].layout.main_width;
  let total_rows: usize =
    group.iter().map(|&fn_id| record.queries.tables[fn_id].len()).sum();
  if total_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = total_rows
    .checked_next_power_of_two()
    .ok_or("function trace height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(width).ok_or("function trace size overflow")?,
  );
  let mut in_buf = Vec::new();
  let mut out_buf = Vec::new();
  let mut row_idx = 0usize;
  for &fn_id in group {
    let mut result = Ok(());
    let compiled = &functions[fn_id];
    record.queries.for_each_row_in(
      fn_id,
      &mut in_buf,
      &mut out_buf,
      |args, out, mult| {
        if result.is_err() {
          return;
        }
        let row = &mut values[row_idx * width..(row_idx + 1) * width];
        row[compiled.layout.active_col] = Val::ONE;
        row[compiled.layout.member_sel_col] = Val::ONE;
        row[compiled.layout.mult_col.unwrap()] = Val::from_u64(mult);
        for (&col, &v) in compiled.layout.arg_cols.iter().zip(args) {
          row[col] = B::into_stark(v);
        }
        if let Err(e) = populate_function_row(
          checked,
          compiled,
          record,
          row,
          None,
          &[],
          &[],
          range16_counts,
        ) {
          result = Err(e);
          return;
        }
        for (&col, &expected) in compiled.layout.out_cols.iter().zip(out) {
          if row[col] != B::into_stark(expected) {
            result = Err(format!(
              "{}: witness output mismatch at row {row_idx}",
              compiled.layout.name
            ));
            return;
          }
        }
        row_idx += 1;
      },
    );
    result?;
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_grouped_push_pure_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  functions: &[CompiledFunction],
  group: &[usize],
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let width = functions[group[0]].layout.main_width;
  let total_rows: usize = group
    .iter()
    .map(|&fn_id| record.mutable_queries.table(fn_id).map_or(0, |t| t.len()))
    .sum();
  if total_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = total_rows
    .checked_next_power_of_two()
    .ok_or("no_memoize function trace height overflow")?;
  let mut values = Val::zero_vec(
    height
      .checked_mul(width)
      .ok_or("no_memoize function trace size overflow")?,
  );
  let mut row_idx = 0usize;
  for &fn_id in group {
    let Some(table) = record.mutable_queries.table(fn_id) else {
      continue;
    };
    let compiled = &functions[fn_id];
    for rec in table.iter() {
      let row = &mut values[row_idx * width..(row_idx + 1) * width];
      row[compiled.layout.active_col] = Val::ONE;
      row[compiled.layout.member_sel_col] = Val::ONE;
      for (&col, &v) in compiled.layout.arg_cols.iter().zip(rec.args) {
        row[col] = B::into_stark(v);
      }
      populate_function_row(
        checked,
        compiled,
        record,
        row,
        None,
        &[],
        rec.mutable_subcalls,
        range16_counts,
      )?;
      for (&col, &expected) in compiled.layout.out_cols.iter().zip(rec.output) {
        if row[col] != B::into_stark(expected) {
          return Err(format!(
            "{}: witness output mismatch at row {row_idx}",
            compiled.layout.name
          ));
        }
      }
      row_idx += 1;
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_grouped_mutable_function_trace<B: WitnessField>(
  checked: &CheckedProgram<B>,
  functions: &[CompiledFunction],
  group: &[usize],
  record: &Execution<B>,
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let width = functions[group[0]].layout.main_width;
  let total_rows: usize = group
    .iter()
    .map(|&fn_id| record.mutable_queries.table(fn_id).map_or(0, |t| t.len()))
    .sum();
  if total_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = total_rows
    .checked_next_power_of_two()
    .ok_or("mutable function trace height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(width).ok_or("mutable function trace size overflow")?,
  );
  let mut row_idx = 0usize;
  for &fn_id in group {
    let Some(table) = record.mutable_queries.table(fn_id) else {
      continue;
    };
    let compiled = &functions[fn_id];
    for rec in table.iter() {
      let row = &mut values[row_idx * width..(row_idx + 1) * width];
      row[compiled.layout.active_col] = Val::ONE;
      row[compiled.layout.member_sel_col] = Val::ONE;
      row[compiled.layout.t_in_col.unwrap()] = Val::from_u64(rec.t_in);
      for (&col, &v) in compiled.layout.arg_cols.iter().zip(rec.args) {
        row[col] = B::into_stark(v);
      }
      populate_function_row(
        checked,
        compiled,
        record,
        row,
        Some(rec.t_in + 1),
        rec.direct_ram_events,
        rec.mutable_subcalls,
        range16_counts,
      )?;
      if row[compiled.layout.t_out_col.unwrap()] != Val::from_u64(rec.t_out) {
        return Err(format!(
          "{}: witness t_out mismatch at row {row_idx}",
          compiled.layout.name
        ));
      }
      for (&col, &expected) in compiled.layout.out_cols.iter().zip(rec.output) {
        if row[col] != B::into_stark(expected) {
          return Err(format!(
            "{}: witness output mismatch at row {row_idx}",
            compiled.layout.name
          ));
        }
      }
      row_idx += 1;
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

#[allow(clippy::too_many_arguments)]
fn populate_function_row<B: WitnessField>(
  checked: &CheckedProgram<B>,
  compiled: &CompiledFunction,
  record: &Execution<B>,
  row: &mut [Val],
  mut cur_ts: Option<u64>,
  direct_ram_events: &[usize],
  mutable_subcalls: &[(usize, usize)],
  range16_counts: &mut [u64],
) -> Result<(), String> {
  let stark_field = NativeField::<Val>::new();
  let mut ram_cursor = 0usize;
  let mut subcall_cursor = 0usize;
  let mut block_active = vec![false; compiled.blocks.len()];
  block_active[0] = true;

  for (bi, block) in compiled.blocks.iter().enumerate() {
    if !block_active[bi] {
      continue;
    }
    if let Some((sel_col, sel_expr)) = &block.sel_mat {
      row[*sel_col] = sel_expr.eval(row);
    }

    for phi in &block.phis {
      for (fc, expr) in &phi.sources {
        if fc.eval(row) != Val::ZERO {
          row[phi.dest_col] = expr.eval(row);
          break;
        }
      }
    }

    for op in block.ops.iter().chain(&block.post_ops) {
      match op {
        CompiledOp::EvalAffine { dest_col, expr } => {
          row[*dest_col] = expr.eval(row);
        },
        CompiledOp::Mul { dest_col, left, right } => {
          row[*dest_col] = left.eval(row) * right.eval(row);
        },
        CompiledOp::Div { dest_col, inv_col, left, right } => {
          let r = right.eval(row);
          let inv = stark_field
            .inverse(r)
            .ok_or_else(|| "division by zero in witness".to_owned())?;
          row[*inv_col] = inv;
          row[*dest_col] = left.eval(row) * inv;
        },
        CompiledOp::EqTest { dest_col, inv_col, left, right } => {
          let diff = left.eval(row) - right.eval(row);
          if diff == Val::ZERO {
            row[*dest_col] = Val::ONE;
            row[*inv_col] = Val::ZERO;
          } else {
            row[*dest_col] = Val::ZERO;
            row[*inv_col] = stark_field.inverse(diff).unwrap();
          }
        },
        CompiledOp::AssertNeq { expr, value, inv_col } => {
          let diff = expr.eval(row) - Val::from_u64(*value);
          row[*inv_col] = stark_field
            .inverse(diff)
            .ok_or_else(|| "failed AssertNeq in witness".to_owned())?;
        },
        CompiledOp::AssertNotAllEq { tests } => {
          let mut found = false;
          for tc in tests {
            let diff = tc.reg.eval(row) - Val::from_u64(tc.value);
            if !found && diff != Val::ZERO {
              row[tc.inv_col] = stark_field.inverse(diff).unwrap();
              found = true;
            } else {
              row[tc.inv_col] = Val::ZERO;
            }
          }
          if !found {
            return Err("failed AssertNotAllEq in witness".into());
          }
        },
        CompiledOp::Store { values, addr_col, .. } => {
          let field = checked.field;
          let words: Vec<B::Element> = values
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let addr = record.memory.address_of(&words).ok_or_else(|| {
            "missing ROM cell during witness population".to_owned()
          })?;
          row[*addr_col] = Val::from_usize(addr);
        },
        CompiledOp::Load { width, pointer, dest_cols } => {
          let addr = usize::try_from(pointer.eval(row).as_canonical_u64())
            .map_err(|_e| "ROM address overflow")?;
          let mut buf = vec![checked.field.zero(); *width];
          if !record.memory.read_words_by_width(*width, addr, &mut buf) {
            return Err(
              "dangling ROM pointer during witness population".into(),
            );
          }
          for (&col, &val) in dest_cols.iter().zip(&buf) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::Alloc { width, addr_col } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Alloc")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Alloc
            || ev.width != *width
            || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Alloc".into());
          }
          row[*addr_col] = Val::from_usize(ev.addr);
          cur_ts = Some(ts + 1);
        },
        CompiledOp::Read { width, dest_cols } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Read")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Read || ev.width != *width || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Read".into());
          }
          for (&col, &val) in dest_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          cur_ts = Some(ts + 1);
        },
        CompiledOp::Write { width } => {
          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for Write")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Write
            || ev.width != *width
            || ev.cur_ts != ts
          {
            return Err("RAM log mismatch at Write".into());
          }
          cur_ts = Some(ts + 1);
        },
        CompiledOp::AllocSlice {
          width,
          len,
          is_zero_len_col,
          non_empty_col,
          inv_len_col,
          base_col,
          t_after_col,
        } => {
          let ts = cur_ts.expect("mutable clock");
          let len_val = len.eval(row);
          let len_u64 = len_val.as_canonical_u64();
          if len_u64 == 0 {
            row[*is_zero_len_col] = Val::ONE;
            row[*non_empty_col] = Val::ZERO;
            row[*inv_len_col] = Val::ZERO;
            row[*base_col] = Val::ZERO;
            row[*t_after_col] = Val::from_u64(ts);
          } else {
            let ev_idx = *direct_ram_events
              .get(ram_cursor)
              .ok_or("missing direct RAM event for AllocSlice")?;
            ram_cursor += 1;
            let ev = record
              .ram
              .log()
              .get(ev_idx)
              .ok_or("RAM log index out of bounds")?;
            if ev.kind != RamOpKind::Alloc
              || ev.width != *width
              || ev.cur_ts != ts
            {
              return Err("RAM log mismatch at AllocSlice".into());
            }
            row[*is_zero_len_col] = Val::ZERO;
            row[*non_empty_col] = Val::ONE;
            row[*inv_len_col] = stark_field.inverse(len_val).unwrap();
            row[*base_col] = Val::from_usize(ev.addr);
            let t_after =
              ts.checked_add(len_u64).ok_or("AllocSlice timestamp overflow")?;
            row[*t_after_col] = Val::from_u64(t_after);
            cur_ts = Some(t_after);
          }
        },
        CompiledOp::SliceRead {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
          dest_cols,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let len_u64 = len.eval(row).as_canonical_u64();
          let idx_u64 = index.eval(row).as_canonical_u64();
          if idx_u64 >= len_u64 {
            return Err("SliceRead index out of bounds in witness".into());
          }
          let idx_limbs =
            record_u48_limbs(idx_u64, range16_counts, "SliceRead index")?;
          let rem_limbs = record_u48_limbs(
            len_u64 - 1 - idx_u64,
            range16_counts,
            "SliceRead remaining",
          )?;
          for i in 0..3 {
            row[idx_limb_cols[i]] = Val::from_u64(idx_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          let eff_addr = base_u64 + idx_u64;
          row[*eff_addr_col] = Val::from_u64(eff_addr);

          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for SliceRead")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Read
            || ev.width != *width
            || ev.cur_ts != ts
            || u64::try_from(ev.addr).ok() != Some(eff_addr)
          {
            return Err("RAM log mismatch at SliceRead".into());
          }
          for (&col, &val) in dest_cols.iter().zip(ev.old_words) {
            row[col] = B::into_stark(val);
          }
          cur_ts = Some(ts + 1);
        },
        CompiledOp::SliceWrite {
          width,
          base,
          len,
          index,
          idx_limb_cols,
          rem_limb_cols,
          eff_addr_col,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let len_u64 = len.eval(row).as_canonical_u64();
          let idx_u64 = index.eval(row).as_canonical_u64();
          if idx_u64 >= len_u64 {
            return Err("SliceWrite index out of bounds in witness".into());
          }
          let idx_limbs =
            record_u48_limbs(idx_u64, range16_counts, "SliceWrite index")?;
          let rem_limbs = record_u48_limbs(
            len_u64 - 1 - idx_u64,
            range16_counts,
            "SliceWrite remaining",
          )?;
          for i in 0..3 {
            row[idx_limb_cols[i]] = Val::from_u64(idx_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          let eff_addr = base_u64 + idx_u64;
          row[*eff_addr_col] = Val::from_u64(eff_addr);

          let ev_idx = *direct_ram_events
            .get(ram_cursor)
            .ok_or("missing direct RAM event for SliceWrite")?;
          ram_cursor += 1;
          let ev = record
            .ram
            .log()
            .get(ev_idx)
            .ok_or("RAM log index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if ev.kind != RamOpKind::Write
            || ev.width != *width
            || ev.cur_ts != ts
            || u64::try_from(ev.addr).ok() != Some(eff_addr)
          {
            return Err("RAM log mismatch at SliceWrite".into());
          }
          cur_ts = Some(ts + 1);
        },
        CompiledOp::SliceSub {
          base,
          parent_len,
          start,
          new_len,
          start_limb_cols,
          new_len_limb_cols,
          rem_limb_cols,
          is_zero_new_col,
          non_empty_new_col,
          inv_new_col,
          out_base_col,
        } => {
          let base_u64 = base.eval(row).as_canonical_u64();
          let parent_len_u64 = parent_len.eval(row).as_canonical_u64();
          let start_u64 = start.eval(row).as_canonical_u64();
          let new_len_val = new_len.eval(row);
          let new_len_u64 = new_len_val.as_canonical_u64();
          if u128::from(start_u64) + u128::from(new_len_u64)
            > u128::from(parent_len_u64)
          {
            return Err("SliceSub out of bounds in witness".into());
          }
          let rem_u64 = parent_len_u64 - start_u64 - new_len_u64;
          let start_limbs =
            record_u48_limbs(start_u64, range16_counts, "SliceSub start")?;
          let new_len_limbs =
            record_u48_limbs(new_len_u64, range16_counts, "SliceSub len")?;
          let rem_limbs =
            record_u48_limbs(rem_u64, range16_counts, "SliceSub remaining")?;
          for i in 0..3 {
            row[start_limb_cols[i]] = Val::from_u64(start_limbs[i]);
            row[new_len_limb_cols[i]] = Val::from_u64(new_len_limbs[i]);
            row[rem_limb_cols[i]] = Val::from_u64(rem_limbs[i]);
          }
          if new_len_u64 == 0 {
            row[*is_zero_new_col] = Val::ONE;
            row[*non_empty_new_col] = Val::ZERO;
            row[*inv_new_col] = Val::ZERO;
            row[*out_base_col] = Val::ZERO;
          } else {
            row[*is_zero_new_col] = Val::ZERO;
            row[*non_empty_new_col] = Val::ONE;
            row[*inv_new_col] = stark_field.inverse(new_len_val).unwrap();
            row[*out_base_col] = Val::from_u64(base_u64 + start_u64);
          }
        },
        CompiledOp::CallPure { callee, args, dest_cols } => {
          let field = checked.field;
          let key_args: Vec<B::Element> = args
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let out = record
            .queries
            .get(&crate::QueryInput { function: *callee, args: key_args })
            .ok_or_else(|| {
              format!("missing pure query for callable {callee}")
            })?;
          for (&col, &val) in dest_cols.iter().zip(out.output.iter()) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::CallPurePush { callee, dest_cols } => {
          let &(sub_fn, sub_idx) = mutable_subcalls
            .get(subcall_cursor)
            .ok_or("missing push-log pure subcall record")?;
          subcall_cursor += 1;
          if sub_fn != *callee {
            return Err("push-log pure subcall callee mismatch".into());
          }
          let sub_rec = record
            .mutable_queries
            .table(*callee)
            .and_then(|t| t.get(sub_idx))
            .ok_or("push-log pure subcall record index out of bounds")?;
          for (&col, &val) in dest_cols.iter().zip(sub_rec.output) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::CallMutable { callee, t_out_col, dest_cols } => {
          let &(sub_fn, sub_idx) = mutable_subcalls
            .get(subcall_cursor)
            .ok_or("missing mutable subcall record")?;
          subcall_cursor += 1;
          if sub_fn != *callee {
            return Err("mutable subcall callee mismatch".into());
          }
          let sub_rec = record
            .mutable_queries
            .table(*callee)
            .and_then(|t| t.get(sub_idx))
            .ok_or("mutable subcall record index out of bounds")?;
          let ts = cur_ts.expect("mutable clock");
          if sub_rec.t_in != ts {
            return Err("mutable subcall t_in mismatch".into());
          }
          row[*t_out_col] = Val::from_u64(sub_rec.t_out);
          for (&col, &val) in dest_cols.iter().zip(sub_rec.output) {
            row[col] = B::into_stark(val);
          }
          cur_ts = Some(sub_rec.t_out);
        },
        CompiledOp::Hint { pc, key, dest_cols } => {
          let field = checked.field;
          let key_vals: Vec<B::Element> = key
            .iter()
            .map(|v| field.from_u64(v.eval(row).as_canonical_u64()))
            .collect();
          let mut out_vals = vec![field.zero(); dest_cols.len()];
          let site = record.hints.sites[compiled.layout.fn_id][*pc]
            .as_ref()
            .ok_or("missing hint site")?;
          site.evaluate(&key_vals, &mut out_vals, field)?;
          for (&col, &val) in dest_cols.iter().zip(&out_vals) {
            row[col] = B::into_stark(val);
          }
        },
        CompiledOp::MuxWrite { enable, dest_col, src } => {
          if enable.eval(row) != Val::ZERO {
            row[*dest_col] = src.eval(row);
          }
        },
      }
    }

    match &block.term {
      BlockTerm::Fallthrough { target } => {
        block_active[*target] = true;
      },
      BlockTerm::BranchSingle {
        reg,
        value,
        inv_col,
        taken_target,
        taken_flow_col,
        other_target,
        other_flow_col,
      } => {
        let diff = reg.eval(row) - Val::from_u64(*value);
        if diff == Val::ZERO {
          row[*inv_col] = Val::ZERO;
          row[*taken_flow_col] = Val::ONE;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ZERO;
          }
          block_active[*taken_target] = true;
        } else {
          row[*inv_col] = stark_field.inverse(diff).unwrap();
          row[*taken_flow_col] = Val::ZERO;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ONE;
          }
          block_active[*other_target] = true;
        }
      },
      BlockTerm::BranchSingleBool {
        reg,
        expect_one,
        taken_target,
        taken_flow_col,
        other_target,
        other_flow_col,
      } => {
        let v = reg.eval(row);
        let is_taken = if *expect_one { v == Val::ONE } else { v == Val::ZERO };
        if is_taken {
          row[*taken_flow_col] = Val::ONE;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ZERO;
          }
          block_active[*taken_target] = true;
        } else {
          row[*taken_flow_col] = Val::ZERO;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ONE;
          }
          block_active[*other_target] = true;
        }
      },
      BlockTerm::BranchMulti {
        tests,
        taken_target,
        taken_flow_col,
        other_target,
        other_flow_col,
      } => {
        let mut mismatch_found = false;
        for tc in tests {
          let diff = tc.reg.eval(row) - Val::from_u64(tc.value);
          if !mismatch_found && diff != Val::ZERO {
            row[tc.inv_col] = stark_field.inverse(diff).unwrap();
            mismatch_found = true;
          } else {
            row[tc.inv_col] = Val::ZERO;
          }
        }
        if !mismatch_found {
          row[*taken_flow_col] = Val::ONE;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ZERO;
          }
          block_active[*taken_target] = true;
        } else {
          row[*taken_flow_col] = Val::ZERO;
          if let Some(oc) = other_flow_col {
            row[*oc] = Val::ONE;
          }
          block_active[*other_target] = true;
        }
      },
      BlockTerm::SwitchExhaustive { regs, cases } => {
        let vals: Vec<Val> = regs.iter().map(|r| r.eval(row)).collect();
        let Some(matched_idx) = cases.iter().position(|(cs, _, _)| {
          cs.iter().zip(&vals).all(|(&c, &v)| Val::from_u64(c) == v)
        }) else {
          return Err(
            "SwitchExhaustive: no matching arm during witness population"
              .into(),
          );
        };
        for (idx, (_, _, fc)) in cases.iter().enumerate() {
          if let Some(col) = *fc {
            row[col] = if idx == matched_idx { Val::ONE } else { Val::ZERO };
          }
        }
        block_active[cases[matched_idx].1] = true;
      },
      BlockTerm::Ret { values, ts_out } => {
        for (&out_col, val) in compiled.layout.out_cols.iter().zip(values) {
          row[out_col] = val.eval(row);
        }
        if let Some(tout_col) = compiled.layout.t_out_col {
          row[tout_col] = ts_out.as_ref().unwrap().eval(row);
        }
      },
      BlockTerm::Fail => {
        return Err("executed Fail block during witness population".into());
      },
    }
  }

  if ram_cursor != direct_ram_events.len() {
    return Err(
      "unconsumed direct RAM events during witness population".into(),
    );
  }
  if subcall_cursor != mutable_subcalls.len() {
    return Err("unconsumed mutable subcalls during witness population".into());
  }
  Ok(())
}

fn record_u48_limbs(
  val: u64,
  range16_counts: &mut [u64],
  label: &str,
) -> Result<[u64; 3], String> {
  if val >= MAX_SLICE_U48_EXCLUSIVE {
    return Err(format!("{label} value {val} exceeds 48 bits"));
  }
  let l0 = val & 0xffff;
  let l1 = (val >> 16) & 0xffff;
  let l2 = (val >> 32) & 0xffff;
  range16_counts[l0 as usize] += 1;
  range16_counts[l1 as usize] += 1;
  range16_counts[l2 as usize] += 1;
  Ok([l0, l1, l2])
}

fn populate_rom_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let width = payload_width + 3;
  let cells = record.memory.width_cells(payload_width);
  let len = cells.len();
  if len == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), width));
  }
  let height = len.checked_next_power_of_two().ok_or("ROM height overflow")?;
  let mut values =
    Val::zero_vec(height.checked_mul(width).ok_or("ROM size overflow")?);
  for addr in 0..len {
    let row = &mut values[addr * width..(addr + 1) * width];
    let mult = cells.multiplicity(addr).ok_or("missing ROM multiplicity")?;
    row[0] = Val::from_u64(mult);
    row[1] = Val::ONE;
    row[2] = Val::from_usize(addr);
    match cells.row_words(addr).ok_or("missing ROM cell")? {
      crate::memory::RomRow::Wide(words) => {
        for (dst, &w) in row[3..].iter_mut().zip(words) {
          *dst = B::into_stark(w);
        }
      },
      crate::memory::RomRow::Narrow(words) => {
        for (dst, &w) in row[3..].iter_mut().zip(words) {
          *dst = Val::from_u64(u64::from(w));
        }
      },
    }
  }
  Ok(RowMajorMatrix::new(values, width))
}

fn populate_mem_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
  ev_indices: &[usize],
  range16_counts: &mut [u64],
) -> Result<RowMajorMatrix<Val>, String> {
  let col_width =
    payload_width.checked_add(7).ok_or("MEM_TRACE width overflow")?;
  let total = ev_indices.len();
  if total == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), col_width));
  }
  let num_cells = record.ram.bucket(payload_width).map_or(0, RamBucket::len);
  let headers = record.ram.log().headers();

  // Linear O(N) counting sort by `addr`: events for the same `addr` are already
  // appended to `record.ram.log()` in strictly increasing `ts` order, so stable
  // bucket scatter yields exact `(addr, ts)` sorted order in O(N) time.
  let mut counts = vec![0usize; num_cells];
  for &ev_idx in ev_indices {
    let addr = headers[ev_idx].addr;
    if addr >= num_cells {
      return Err(format!(
        "MEM_TRACE<{payload_width}>: event addr {addr} >= allocated cells {num_cells}"
      ));
    }
    counts[addr] += 1;
  }
  let mut offsets = vec![0usize; num_cells];
  let mut running = 0usize;
  for addr in 0..num_cells {
    offsets[addr] = running;
    running += counts[addr];
  }
  debug_assert_eq!(running, total);

  let mut sorted_indices = vec![0usize; total];
  for &ev_idx in ev_indices {
    let addr = headers[ev_idx].addr;
    let pos = offsets[addr];
    sorted_indices[pos] = ev_idx;
    offsets[addr] = pos + 1;
  }

  let height =
    total.checked_next_power_of_two().ok_or("MEM_TRACE height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(col_width).ok_or("MEM_TRACE size overflow")?,
  );

  let mut prev_addr = 0usize;
  let mut prev_ts = 0u64;
  let mut prev_row_base = 0usize;

  for (row_idx, &ev_idx) in sorted_indices.iter().enumerate() {
    let ev =
      record.ram.log().get(ev_idx).ok_or("RAM log index out of bounds")?;
    if ev.cur_ts >= MAX_CLOCK_EXCLUSIVE {
      return Err(format!(
        "MEM_TRACE<{payload_width}>: timestamp {} exceeds 32-bit bound",
        ev.cur_ts
      ));
    }
    let (is_read, is_write, d0, d1) = if row_idx == 0 {
      if ev.addr != 0 || ev.kind != RamOpKind::Alloc {
        return Err(format!(
          "MEM_TRACE<{payload_width}>: first row must be Alloc at addr 0 (got {:?} at addr {})",
          ev.kind, ev.addr
        ));
      }
      (Val::ZERO, Val::ZERO, 0u64, 0u64)
    } else {
      match ev.kind {
        RamOpKind::Alloc => {
          if ev.addr != prev_addr + 1 {
            return Err(format!(
              "MEM_TRACE<{payload_width}>: Alloc addr {} does not follow prev_addr {}",
              ev.addr, prev_addr
            ));
          }
          (Val::ZERO, Val::ZERO, 0u64, 0u64)
        },
        RamOpKind::Read | RamOpKind::Write => {
          if ev.addr != prev_addr {
            return Err(format!(
              "MEM_TRACE<{payload_width}>: {:?} addr {} does not match prev_addr {}",
              ev.kind, ev.addr, prev_addr
            ));
          }
          if ev.cur_ts <= prev_ts {
            return Err(format!(
              "MEM_TRACE<{payload_width}>: non-increasing timestamp prev_ts={prev_ts}, cur_ts={}",
              ev.cur_ts
            ));
          }
          let diff = ev.cur_ts - prev_ts - 1;
          if diff >= MAX_CLOCK_EXCLUSIVE {
            return Err(format!(
              "MEM_TRACE<{payload_width}>: timestamp delta {diff} exceeds 32-bit bound"
            ));
          }
          let d0 = diff & 0xffff;
          let d1 = diff >> 16;
          range16_counts[d0 as usize] += 1;
          range16_counts[d1 as usize] += 1;
          if ev.kind == RamOpKind::Read {
            let prev_vals =
              &values[prev_row_base + 7..prev_row_base + col_width];
            for (j, (&prev_v, &w)) in
              prev_vals.iter().zip(ev.new_words).enumerate()
            {
              if prev_v != B::into_stark(w) {
                return Err(format!(
                  "MEM_TRACE<{payload_width}>: Read value mismatch at addr {}, word {j}",
                  ev.addr
                ));
              }
            }
            (Val::ONE, Val::ZERO, d0, d1)
          } else {
            (Val::ZERO, Val::ONE, d0, d1)
          }
        },
      }
    };

    let base = row_idx * col_width;
    let row = &mut values[base..base + col_width];
    row[0] = Val::ONE;
    row[1] = Val::from_usize(ev.addr);
    row[2] = Val::from_u64(ev.cur_ts);
    row[3] = is_read;
    row[4] = is_write;
    row[5] = Val::from_u64(d0);
    row[6] = Val::from_u64(d1);
    for (dst, &w) in row[7..].iter_mut().zip(ev.new_words) {
      *dst = B::into_stark(w);
    }

    prev_addr = ev.addr;
    prev_ts = ev.cur_ts;
    prev_row_base = base;
  }

  Ok(RowMajorMatrix::new(values, col_width))
}

fn populate_slice_init_trace<B: WitnessField>(
  record: &Execution<B>,
  payload_width: usize,
) -> Result<RowMajorMatrix<Val>, String> {
  let col_width = payload_width + 7;
  let total_rows: usize = record
    .ram
    .slice_inits()
    .iter()
    .filter(|r| r.width == payload_width)
    .map(|r| r.len)
    .sum();
  if total_rows == 0 {
    return Ok(RowMajorMatrix::new(Vec::new(), col_width));
  }
  let height = total_rows
    .checked_next_power_of_two()
    .ok_or("SLICE_INIT height overflow")?;
  let mut values = Val::zero_vec(
    height.checked_mul(col_width).ok_or("SLICE_INIT size overflow")?,
  );
  let stark_field = NativeField::<Val>::new();
  let mut row_idx = 0usize;
  for rec in record.ram.slice_inits() {
    if rec.width != payload_width {
      continue;
    }
    let mut ts = rec.start_ts;
    for k in 0..rec.len {
      let row = &mut values[row_idx * col_width..(row_idx + 1) * col_width];
      let rem = rec.len - k;
      row[0] = Val::ONE;
      row[1] = if k == 0 { Val::ONE } else { Val::ZERO };
      row[2] = if k + 1 == rec.len { Val::ONE } else { Val::ZERO };
      row[3] = Val::from_usize(rec.base_addr + k);
      row[4] = Val::from_usize(rem);
      row[5] = Val::from_u64(ts);
      row[6] = if rem == 1 {
        Val::ZERO
      } else {
        stark_field.inverse(Val::from_usize(rem - 1)).unwrap()
      };
      for (dst, &w) in row[7..].iter_mut().zip(&rec.init_words) {
        *dst = B::into_stark(w);
      }
      row_idx += 1;
      ts += 1;
    }
  }
  Ok(RowMajorMatrix::new(values, col_width))
}
