//! CUDA source for compiled row writers.
//!
//! Each compiled circuit becomes one compilation unit with a kernel and an
//! `extern "C"` launcher. A kernel thread fills whole physical rows, exactly as
//! the interpreter's `populate_kernel` does: output row `r` is physical circuit
//! row `base + (first + r) % height`, packing `lanes` consecutive logical rows
//! (`1` for scalar chips and groups, `K >= 2` for vectorized ungrouped chips),
//! left zero (the launcher clears the tile first) at or beyond the record's
//! real rows; otherwise each active lane's owning member is selected by its
//! `first` row and its function's straight-line body runs over its recorded
//! query. Slots are local variables; a guarded kernel defines its slots as zero
//! and assigns them only when its guard is one. Writes go through the member's
//! placement into the lane's `lane_width` slice, followed by the selector, the
//! depth section (as `fill_depth` in `population.cu` interprets it), the group
//! writes in order and the multiplicity at `lanes * lane_width + lane`. Gap
//! limbs' range-table uses are not counted here: the device record's upload
//! counts them for every device circuit. A member's query `q` is row
//! `q - offset` of its tables, which a shard image holds for only some queries.
//!
//! The launcher's arguments are those of `aiur_gpu_populate` with the
//! interpreter's scratch replaced by the circuit's callee slots, and it
//! likewise resets `error`, copies it to the page-locked `status` and
//! synchronizes the calling thread's default stream. `callees[j]`
//! indexes `circuit->callees` for the `j`th name in
//! [`CompiledCircuit::callees`], then for each width in
//! [`CompiledCircuit::roms`]: that width's ROM cells, which stores and
//! loads find as `population.cu` does.
use crate::{ClosedForm, Described, closed::closed_forms, hints::WordHint};
use aiur::trace::{
  Polynomial,
  describe::{
    DepthDescription, DepthSlotKind, FunctionDescription, NodeDescription,
    Operand, PopulationDescription,
  },
};
use std::fmt::Write;

/// One compiled circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledCircuit {
  /// The physical circuit's name.
  pub name: String,
  /// Member function names, in row order.
  pub members: Vec<String>,
  /// Callee function names, in launcher slot order.
  pub callees: Vec<String>,
  /// ROM widths, in launcher slot order after the callees.
  pub roms: Vec<usize>,
  /// The launcher's symbol.
  pub symbol: String,
  /// The unit's file name and source.
  pub file: String,
  pub source: String,
}

/// The circuits compiled from a description, and why the others were not.
#[derive(Clone, Debug, Default)]
pub struct Emitted {
  pub circuits: Vec<CompiledCircuit>,
  pub skipped: Vec<(String, String)>,
}

/// Which function circuits to compile.
#[derive(Clone, Debug)]
pub enum Selection {
  /// Every circuit that the emitter supports.
  All,
  /// These circuits by name; each must be supported.
  Named(Vec<String>),
}

/// Prepended to every launcher symbol.
pub const SYMBOL_PREFIX: &str = "aiur_tracegen";

/// The largest unit emitted under explicit [`Selection::Named`]. nvcc's
/// optimizer is superlinear in the length of a straight-line function, so a
/// larger unit would dominate a bundle's build; its circuit is left to the
/// interpreter.
pub const MAX_UNIT_BYTES: usize = 16 << 20;

/// Default auto-skip byte threshold (`1.5 MiB`) applied under [`Selection::All`]
/// so massive single-row circuits (e.g. 12-round `B2M16::compress_ref`,
/// `b2_round2_m1`) skip 20–30+ min `nvcc -O3` compiles and fall back cleanly
/// via `AIUR_GPU_TRACE=compiled-or-cpu`. Override via
/// `AIUR_TRACEGEN_MAX_UNIT_BYTES`.
pub const DEFAULT_AUTO_MAX_UNIT_BYTES: usize = 3 << 19;

/// Default auto-skip line-count threshold (`50,000` lines) applied under
/// [`Selection::All`]. Override via `AIUR_TRACEGEN_MAX_UNIT_LINES`.
pub const DEFAULT_AUTO_MAX_UNIT_LINES: usize = 50_000;

fn configured_auto_unit_limits() -> Result<(usize, usize), String> {
  let max_bytes = match std::env::var("AIUR_TRACEGEN_MAX_UNIT_BYTES") {
    Ok(raw) if !raw.trim().is_empty() => raw.trim().parse::<usize>().map_err(
      |e| format!("invalid AIUR_TRACEGEN_MAX_UNIT_BYTES {raw:?}: {e}"),
    )?,
    Ok(_) | Err(std::env::VarError::NotPresent) => DEFAULT_AUTO_MAX_UNIT_BYTES,
    Err(e) => return Err(format!("AIUR_TRACEGEN_MAX_UNIT_BYTES: {e}")),
  };
  let max_lines = match std::env::var("AIUR_TRACEGEN_MAX_UNIT_LINES") {
    Ok(raw) if !raw.trim().is_empty() => raw.trim().parse::<usize>().map_err(
      |e| format!("invalid AIUR_TRACEGEN_MAX_UNIT_LINES {raw:?}: {e}"),
    )?,
    Ok(_) | Err(std::env::VarError::NotPresent) => DEFAULT_AUTO_MAX_UNIT_LINES,
    Err(e) => return Err(format!("AIUR_TRACEGEN_MAX_UNIT_LINES: {e}")),
  };
  Ok((max_bytes.min(MAX_UNIT_BYTES), max_lines))
}

/// Maximum lookup slots (`callees + roms`) passed by value in `Slots` to stay
/// comfortably within sm_80's 4 KiB kernel parameter bank alongside the fixed
/// launch arguments. Larger circuits fall back to the GPU interpreter.
pub const MAX_SLOTS: usize = 900;

/// Emits the selected circuits. `tag` distinguishes the launcher symbols of
/// bundles linked into one binary.
pub fn emit(
  described: &Described,
  selection: &Selection,
  tag: &str,
) -> Result<Emitted, String> {
  if !tag.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
    return Err("bundle tag must be an identifier".into());
  }
  let d = &described.description;
  if d.modulus != 0xffff_ffff_0000_0001 {
    return Err("compiled writers require the Goldilocks field".into());
  }
  let closed = closed_forms(&described.program);
  for (map, description) in d.maps.iter().enumerate() {
    if described.program.maps.get(map).map(|m| &m.name)
      != Some(&description.name)
    {
      return Err("map description does not match the program".into());
    }
  }
  if let Selection::Named(names) = selection {
    for name in names {
      if !d.circuits.iter().any(|c| &c.name == name) {
        return Err(format!("no function circuit named {name:?}"));
      }
    }
  }
  let auto_limits = if matches!(selection, Selection::All) {
    Some(configured_auto_unit_limits()?)
  } else {
    None
  };
  let mut emitted = Emitted::default();
  for (ci, circuit) in d.circuits.iter().enumerate() {
    let wanted = match selection {
      Selection::All => true,
      Selection::Named(names) => names.contains(&circuit.name),
    };
    if !wanted {
      continue;
    }
    let symbol = format!("{SYMBOL_PREFIX}_{tag}_{ci}");
    match Unit::circuit(d, &closed, ci, &symbol, auto_limits) {
      Ok(unit) => emitted.circuits.push(unit),
      Err(reason) => {
        if matches!(selection, Selection::Named(_)) {
          return Err(format!("{}: {reason}", circuit.name));
        }
        emitted.skipped.push((circuit.name.clone(), reason));
      },
    }
  }
  Ok(emitted)
}

const PRELUDE: &str = r#"#include <cuda_runtime.h>
#include <goldilocks.cuh>

#include <cstdint>

using namespace multi_stark_cuda;

// Layouts shared with `crates/aiur/src/trace/stark/gpu.rs` and
// `crates/aiur/cuda/population.cu` (compiled ABI version 7).
struct AiurFunction {
    const uint32_t* code;
    const uint64_t* constants;
    const uint64_t* rows;
    const uint64_t* multiplicities;
    const uint64_t* depths;
    uint64_t count;
    uint64_t first;
    uint64_t offset;
    uint32_t code_len;
    uint32_t scratch;
    uint32_t inputs;
    uint32_t outputs;
    uint32_t stride;
    uint32_t pad;
};
struct AiurCallee {
    const uint64_t* rows;
    const uint32_t* index;
    const uint64_t* multiplicities;
    const uint64_t* depths;
    const uint64_t* ids;
    uint64_t count;
    uint32_t mask;
    uint32_t inputs;
    uint32_t outputs;
    uint32_t stride;
};
struct AiurCircuit {
    const AiurFunction* members;
    const AiurCallee* callees;
    uint64_t real;
    uint32_t member_count;
    uint32_t width;
    uint32_t scratch;
    uint32_t lanes;
};
struct AiurPopulationError {
    int32_t code;
    uint32_t op;
    uint64_t row;
};
struct AiurArena {
    const uint8_t* bytes;
    const uint64_t* words;
    uint64_t len;
};
struct AiurArenas {
    const AiurArena* arenas;
    uint64_t count;
};

namespace {

constexpr int32_t ERROR_ZERO_INVERSE = 1, ERROR_NO_ARM = 2, ERROR_NO_FAILURE = 3,
                  ERROR_MAP_DOMAIN = 4, ERROR_MISSING_CALLEE = 5, ERROR_HINT_DOMAIN = 6,
                  ERROR_ENCODING = 7, ERROR_DEPTH_GAP = 9, ERROR_DEPTH_EXACT = 10,
                  ERROR_PENDING_CALLEE = 11, ERROR_MISSING_HEIGHT = 12,
                  ERROR_MISSING_STORE = 13, ERROR_MISSING_LOAD = 14;
constexpr unsigned BLOCK = 128;

__device__ __noinline__ void fail(AiurPopulationError* error, int32_t code, uint32_t op,
                                  uint64_t row) {
    if (atomicCAS(&error->code, 0, code) == 0) {
        error->op = op;
        error->row = row;
    }
}

__device__ __noinline__ uint64_t inverse(uint64_t value) {
    return goldilocks_pow(value, GOLDILOCKS_P - 2);
}

// The callee index hash of `population.cu`'s `index_kernel`.
__device__ __noinline__ int64_t find_query(const AiurCallee& callee, const uint64_t* key,
                                           uint32_t inputs) {
    if (inputs != callee.inputs) return -1;
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ inputs;
    for (uint32_t i = 0; i < inputs; ++i) {
        h ^= key[i];
        h *= 0x100000001b3ULL;
        h ^= h >> 29;
    }
    h ^= h >> 32;
    h *= 0xd6e8feb86659fd93ULL;
    h ^= h >> 32;
    uint64_t slot = h & callee.mask;
    for (uint64_t probe = 0; probe <= callee.mask; ++probe) {
        const uint32_t entry = callee.index[slot];
        if (entry == 0) return -1;
        const uint64_t query = entry - 1;
        const uint64_t* stored = callee.rows + query * callee.stride;
        bool equal = true;
        for (uint32_t i = 0; i < inputs && equal; ++i) equal = stored[i] == key[i];
        if (equal) return int64_t(query);
        slot = (slot + 1) & callee.mask;
    }
    return -1;
}

// The row of the ROM cell at `address`, as `population.cu`'s `find_cell`.
__device__ __noinline__ int64_t find_cell(const AiurCallee& rom, uint64_t address) {
    if (!rom.ids) return address < rom.count ? int64_t(address) : -1;
    uint64_t low = 0, high = rom.count;
    while (low < high) {
        const uint64_t middle = low + (high - low) / 2;
        if (rom.ids[middle] < address) low = middle + 1;
        else high = middle;
    }
    return low < rom.count && rom.ids[low] == address ? int64_t(low) : -1;
}

"#;

struct Unit<'a> {
  d: &'a PopulationDescription,
  closed: &'a [Option<ClosedForm>],
  callees: Vec<String>,
  roms: Vec<usize>,
  s: String,
}

fn operand(v: Operand) -> String {
  match v {
    Operand::Const(c) => format!("0x{c:x}ull"),
    Operand::Slot(i) => format!("s{i}"),
  }
}

fn polynomial(p: &Polynomial) -> String {
  match p {
    Polynomial::Const(c) => format!("0x{c:x}ull"),
    Polynomial::Var(v) => format!("row[{v}]"),
    Polynomial::Add(xs) => {
      format!("goldilocks_add({}, {})", polynomial(&xs[0]), polynomial(&xs[1]))
    },
    Polynomial::Sub(xs) => {
      format!("goldilocks_sub({}, {})", polynomial(&xs[0]), polynomial(&xs[1]))
    },
    Polynomial::Mul(xs) => {
      format!("goldilocks_mul({}, {})", polynomial(&xs[0]), polynomial(&xs[1]))
    },
  }
}

fn bounded(p: &Polynomial, width: usize, modulus: u64) -> bool {
  match p {
    Polynomial::Const(c) => *c < modulus,
    Polynomial::Var(v) => *v < width,
    Polynomial::Add(xs) | Polynomial::Sub(xs) | Polynomial::Mul(xs) => {
      bounded(&xs[0], width, modulus) && bounded(&xs[1], width, modulus)
    },
  }
}

fn depth_bounded(depth: &DepthDescription, width: usize, modulus: u64) -> bool {
  let column = |c: usize| c + 1 < width;
  let value_width = width.saturating_sub(1);
  depth.column.is_none_or(column)
    && depth.slots.iter().all(|slot| {
      bounded(&slot.enable, value_width, modulus)
        && slot.args.iter().all(|a| bounded(a, value_width, modulus))
        && match &slot.kind {
          DepthSlotKind::Exact => true,
          DepthSlotKind::Gap { limbs } => {
            limbs.iter().all(|l| column(l.column) && l.width >= 1)
          },
          DepthSlotKind::External { column: c } => column(*c),
        }
    })
}

impl Unit<'_> {
  fn circuit(
    d: &PopulationDescription,
    closed: &[Option<ClosedForm>],
    ci: usize,
    symbol: &str,
    auto_limits: Option<(usize, usize)>,
  ) -> Result<CompiledCircuit, String> {
    let circuit = &d.circuits[ci];
    if circuit.members.is_empty() {
      return Err("no members".into());
    }
    let lanes = circuit.lanes;
    if lanes == 0 {
      return Err("invalid lane count".into());
    }
    let width = circuit.width;
    if !width.is_multiple_of(lanes) || width / lanes < 2 {
      return Err("circuit width incompatible with lane count".into());
    }
    let lane_stride = width / lanes;
    let lane_width = lane_stride - 1;
    let mult_base = lanes * lane_width;
    let mut unit =
      Unit { d, closed, callees: vec![], roms: vec![], s: String::new() };
    for (m, member) in circuit.members.iter().enumerate() {
      let function = &d.functions[member.function];
      if member.columns.iter().any(|&c| c + 1 >= lane_stride)
        || member.selector + 1 >= lane_stride
        || member.writes.iter().any(|w| {
          w.column + 1 >= lane_stride
            || !bounded(&w.value, lane_width, d.modulus)
        })
        || !depth_bounded(&member.depth, lane_stride, d.modulus)
      {
        return Err("placement outside the circuit".into());
      }
      for slot in &member.depth.slots {
        if let DepthSlotKind::Gap { limbs } = &slot.kind
          && limbs.iter().map(|l| u64::from(l.width)).sum::<u64>() > 63
        {
          return Err("depth gap limbs wider than 63 bits".into());
        }
        if slot.callees.is_empty()
          || slot.callees.iter().any(|c| d.function(c).is_none())
        {
          return Err("depth slot callee is not a function".into());
        }
      }
      unit.function(m, function, member)?;
    }
    let slot_count = unit.callees.len() + unit.roms.len();
    if slot_count > MAX_SLOTS {
      return Err(format!(
        "{slot_count} lookup slots exceed the {MAX_SLOTS} parameter bound"
      ));
    }
    let mut s = String::new();
    let _ = writeln!(
      s,
      "// Generated by aiur-tracegen for circuit {:?}. Do not edit.",
      circuit.name
    );
    s.push_str(PRELUDE);
    let slots = slot_count.max(1);
    let _ = writeln!(
      s,
      "struct Slots {{ uint32_t v[{slots}]; }};\nconstexpr uint32_t ROMS = {}u;\n",
      unit.callees.len()
    );
    s.push_str(&unit.s);
    let _ = writeln!(
      s,
      "__global__ void __launch_bounds__(BLOCK) circuit_kernel(AiurCircuit circuit, AiurArenas arenas,\n\
       Slots slots, uint64_t* output, uint64_t base, uint64_t first, uint64_t rows, uint64_t height,\n\
       AiurPopulationError* error) {{\n\
       const uint64_t threads = uint64_t(gridDim.x) * blockDim.x;\n\
       for (uint64_t r = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; r < rows; r += threads) {{\n\
       uint64_t* row = output + r * {width}u;\n\
       const uint64_t phys_index = base + (first + r) % height;\n\
       const uint64_t logical_base = phys_index * {lanes}ull;\n\
       if (logical_base >= circuit.real) continue;\n\
       for (uint32_t lane = 0; lane < {lanes}u; ++lane) {{\n\
       const uint64_t index = logical_base + uint64_t(lane);\n\
       if (index >= circuit.real) break;\n\
       uint32_t lo = 0, hi = circuit.member_count;\n\
       while (lo + 1 < hi) {{\n\
       const uint32_t mid = lo + (hi - lo) / 2;\n\
       if (circuit.members[mid].first <= index) lo = mid;\n\
       else hi = mid;\n\
       }}\n\
       const uint32_t member = lo;\n\
       const AiurFunction& f = circuit.members[member];\n\
       uint64_t* lane_row = row + uint64_t(lane) * {lane_width}ull;\n\
       uint64_t* lane_mult = row + {mult_base}ull + uint64_t(lane);\n\
       bool ok = false;\n\
       switch (member) {{"
    );
    for m in 0..circuit.members.len() {
      let _ = writeln!(
        s,
        "case {m}: ok = fill_{m}(f, circuit.callees, arenas, slots, index - f.first - f.offset, index, lane_row, lane_mult, error); break;"
      );
    }
    let _ = writeln!(
      s,
      "default: fail(error, ERROR_ENCODING, 0, index); break;\n}}\nif (!ok) break;\n}}\n}}\n}}\n\n}}  // namespace\n"
    );
    let _ = writeln!(
      s,
      "extern \"C\" int {symbol}(int device, const AiurCircuit* circuit, const AiurArena* arenas,\n\
       uint64_t arena_count, const uint32_t* callees, uint32_t callee_count, uint64_t* output,\n\
       uint64_t base, uint64_t first, uint64_t rows, uint64_t height, AiurPopulationError* error,\n\
       AiurPopulationError* status) {{\n\
       *status = AiurPopulationError{{}};\n\
       if (callee_count != {count}u || circuit->width != {width}u\n\
           || circuit->member_count != {members}u\n\
           || (circuit->lanes > 1u ? circuit->lanes : 1u) != {lanes}u || height == 0)\n\
           return int(cudaErrorInvalidValue);\n\
       cudaError_t result = cudaSetDevice(device);\n\
       if (result != cudaSuccess || rows == 0) return int(result);\n\
       const cudaStream_t stream = cudaStreamPerThread;\n\
       result = cudaMemsetAsync(output, 0, rows * {width}u * sizeof(uint64_t), stream);\n\
       if (result != cudaSuccess) return int(result);\n\
       result = cudaMemsetAsync(error, 0, sizeof(AiurPopulationError), stream);\n\
       if (result != cudaSuccess) return int(result);\n\
       Slots slots{{}};\n\
       for (uint32_t i = 0; i < callee_count; ++i) slots.v[i] = callees[i];\n\
       const uint64_t wanted = (rows + BLOCK - 1) / BLOCK;\n\
       const unsigned blocks = unsigned(wanted < 65536 ? wanted : 65536);\n\
       (void)cudaGetLastError();\n\
       circuit_kernel<<<blocks, BLOCK, 0, stream>>>(*circuit, AiurArenas{{arenas, arena_count}},\n\
                                                    slots, output, base, first, rows, height,\n\
                                                    error);\n\
       result = cudaGetLastError();\n\
       if (result != cudaSuccess) return int(result);\n\
       result = cudaMemcpyAsync(status, error, sizeof(AiurPopulationError),\n\
                                cudaMemcpyDeviceToHost, stream);\n\
       if (result != cudaSuccess) return int(result);\n\
       return int(cudaStreamSynchronize(stream));\n\
       }}",
      count = unit.callees.len() + unit.roms.len(),
      members = circuit.members.len(),
    );
    if s.len() > MAX_UNIT_BYTES {
      return Err(format!(
        "writer of {} KiB exceeds the {} KiB unit bound",
        s.len() >> 10,
        MAX_UNIT_BYTES >> 10
      ));
    }
    if let Some((max_bytes, max_lines)) = auto_limits {
      let line_count = s.bytes().filter(|&b| b == b'\n').count();
      if s.len() >= max_bytes || line_count >= max_lines {
        return Err(format!(
          "writer of {} KiB ({line_count} lines) meets/exceeds the Selection::All auto-skip bound ({} KiB / {max_lines} lines); falling back via compiled-or-cpu",
          s.len() >> 10,
          max_bytes >> 10,
        ));
      }
    }
    Ok(CompiledCircuit {
      name: circuit.name.clone(),
      members: circuit
        .members
        .iter()
        .map(|m| d.functions[m.function].name.clone())
        .collect(),
      callees: unit.callees,
      roms: unit.roms,
      symbol: symbol.to_owned(),
      file: format!("{symbol}.cu"),
      source: s,
    })
  }

  /// A member's depth section, after its selector: the checks and writes
  /// of `fill_depth` in `population.cu`, in the same order, failing with the
  /// same codes at kernel position zero.
  fn depth(&mut self, depth: &DepthDescription, b: &mut String) {
    if depth.is_empty() {
      return;
    }
    let fail =
      |code: &str| format!("fail(error, {code}, 0u, row_index); return false;");
    let _ =
      writeln!(b, "const uint64_t depth = f.depths ? f.depths[query] : 0;");
    if let Some(column) = depth.column {
      let _ = writeln!(
        b,
        "if (!f.depths) {{ {} }}\nrow[{column}] = depth;",
        fail("ERROR_MISSING_HEIGHT")
      );
    }
    for slot in &depth.slots {
      let key: Vec<String> = slot.args.iter().map(polynomial).collect();
      let _ = writeln!(
        b,
        "if ({} == 1u) {{\n\
         const uint64_t key[{n}] = {{{keys}}};\n\
         const AiurCallee* callee = nullptr;\n\
         int64_t found = -1;",
        polynomial(&slot.enable),
        n = key.len().max(1),
        keys = if key.is_empty() { "0".to_owned() } else { key.join(", ") },
      );
      for name in &slot.callees {
        let index = self.callee_slot(name);
        let _ = writeln!(
          b,
          "if (found < 0) {{ callee = &callees[slots.v[{index}]]; \
           found = find_query(*callee, key, {}u); }}",
          key.len()
        );
      }
      let _ = writeln!(
        b,
        "if (found < 0) {{ {} }}\n\
         if (callee->multiplicities[found] == 0) {{ {} }}\n\
         if (!callee->depths) {{ {} }}\n\
         const uint64_t height = callee->depths[found];",
        fail("ERROR_MISSING_CALLEE"),
        fail("ERROR_PENDING_CALLEE"),
        fail("ERROR_MISSING_HEIGHT"),
      );
      match &slot.kind {
        DepthSlotKind::Exact => {
          let _ = writeln!(
            b,
            "if (height + 1 != depth) {{ {} }}",
            fail("ERROR_DEPTH_EXACT")
          );
        },
        DepthSlotKind::External { column } => {
          let _ = writeln!(b, "row[{column}] = height;");
        },
        DepthSlotKind::Gap { limbs } => {
          let bits: u32 = limbs.iter().map(|l| l.width).sum();
          let _ = writeln!(
            b,
            "if (depth <= height) {{ {gap} }}\n\
             uint64_t rest = depth - 1 - height;\n\
             if ((rest >> {bits}u) != 0) {{ {gap} }}",
            gap = fail("ERROR_DEPTH_GAP"),
          );
          for limb in limbs {
            let _ = writeln!(
              b,
              "row[{}] = rest & 0x{:x}ull;\nrest >>= {}u;",
              limb.column,
              (1u64 << limb.width) - 1,
              limb.width
            );
          }
        },
      }
      let _ = writeln!(b, "}}");
    }
  }

  /// The index of ROM width `width` among the ROM slots, which follow the
  /// callee slots (at `ROMS`).
  fn rom_slot(&mut self, width: usize) -> usize {
    if let Some(i) = self.roms.iter().position(|&w| w == width) {
      return i;
    }
    self.roms.push(width);
    self.roms.len() - 1
  }

  fn callee_slot(&mut self, name: &str) -> usize {
    if let Some(i) = self.callees.iter().position(|c| c == name) {
      return i;
    }
    self.callees.push(name.to_owned());
    self.callees.len() - 1
  }

  /// `fill_{m}`: one member's logical row into `row[0..lane_width]` and its
  /// multiplicity into `*multiplicity`. Kernel indices in errors are the
  /// function's kernel positions, as in the interpreter.
  fn function(
    &mut self,
    m: usize,
    f: &FunctionDescription,
    member: &aiur::trace::describe::MemberDescription,
  ) -> Result<(), String> {
    let mut b = String::new();
    let _ = writeln!(
      b,
      "// {}\n__device__ __noinline__ bool fill_{m}(const AiurFunction& f, const AiurCallee* callees,\n\
       AiurArenas arenas, const Slots& slots, uint64_t query, uint64_t row_index,\n\
       uint64_t* __restrict__ row, uint64_t* __restrict__ multiplicity,\n\
       AiurPopulationError* error) {{\n\
       const uint64_t* __restrict__ recorded = f.rows + query * f.stride;",
      sanitize_comment(&f.name)
    );
    for i in 0..f.inputs + f.outputs {
      let _ = writeln!(b, "const uint64_t s{i} = recorded[{i}];");
    }
    // Each column write is emitted as soon as its guard and value exist,
    // after any earlier write to the same column, so values need not stay
    // live until the end of the body. Writes to distinct columns commute.
    let mut defined = vec![None; f.slots];
    for (k, kernel) in f.kernels.iter().enumerate() {
      for slot in &mut defined[kernel.start..kernel.start + kernel.width] {
        *slot = Some(k);
      }
    }
    let ready = |v: Operand| match v {
      Operand::Slot(i) => defined.get(i).copied().flatten(),
      Operand::Const(_) => None,
    };
    let mut after: Vec<Vec<usize>> = vec![vec![]; f.kernels.len() + 1];
    let mut last: std::collections::HashMap<usize, Option<usize>> =
      Default::default();
    for (i, w) in f.writes.iter().enumerate() {
      let mut at = ready(w.guard).max(ready(w.value));
      if let Some(&previous) = last.get(&w.column) {
        at = at.max(previous);
      }
      last.insert(w.column, at);
      after[at.map_or(0, |k| k + 1)].push(i);
    }
    let emit_writes = |b: &mut String, list: &[usize]| -> Result<(), String> {
      for &i in list {
        let w = &f.writes[i];
        let column =
          *member.columns.get(w.column).ok_or("write outside the placement")?;
        match w.guard {
          Operand::Const(1) => {
            let _ = writeln!(b, "row[{column}] = {};", operand(w.value));
          },
          Operand::Const(_) => {},
          guard => {
            let _ = writeln!(
              b,
              "if ({} == 1u) row[{column}] = {};",
              operand(guard),
              operand(w.value)
            );
          },
        }
      }
      Ok(())
    };
    emit_writes(&mut b, &after[0])?;
    for (k, kernel) in f.kernels.iter().enumerate() {
      let slots: Vec<String> = (kernel.start..kernel.start + kernel.width)
        .map(|i| format!("s{i}"))
        .collect();
      let fail = |code: &str| {
        format!("fail(error, {code}, {k}u, row_index); return false;")
      };
      for slot in &slots {
        let _ = writeln!(b, "uint64_t {slot} = 0;");
      }
      let mut body = String::new();
      match &kernel.node {
        NodeDescription::Add { a, b: y } => {
          let _ = writeln!(
            body,
            "{} = goldilocks_add({}, {});",
            slots[0],
            operand(*a),
            operand(*y)
          );
        },
        NodeDescription::Sub { a, b: y } => {
          let _ = writeln!(
            body,
            "{} = goldilocks_sub({}, {});",
            slots[0],
            operand(*a),
            operand(*y)
          );
        },
        NodeDescription::Mul { a, b: y } => {
          let _ = writeln!(
            body,
            "{} = goldilocks_mul({}, {});",
            slots[0],
            operand(*a),
            operand(*y)
          );
        },
        NodeDescription::Select { guard, a, b: y } => {
          let _ = writeln!(
            body,
            "{} = {} == 1u ? {} : {};",
            slots[0],
            operand(*guard),
            operand(*a),
            operand(*y)
          );
        },
        NodeDescription::Inverse { value } => {
          let v = operand(*value);
          let _ = writeln!(
            body,
            "if ({v} == 0u) {{ {} }}\n{} = inverse({v});",
            fail("ERROR_ZERO_INVERSE"),
            slots[0]
          );
        },
        NodeDescription::Choice { tests } => {
          if tests.len() != kernel.width {
            return Err("choice shape mismatch".into());
          }
          for (t, test) in tests.iter().enumerate() {
            let condition = if test.is_empty() {
              "true".to_owned()
            } else {
              test
                .iter()
                .map(|v| format!("{} == 0u", operand(*v)))
                .collect::<Vec<_>>()
                .join(" && ")
            };
            let keyword = if t == 0 { "if" } else { "else if" };
            let _ =
              writeln!(body, "{keyword} ({condition}) {} = 1u;", slots[t]);
          }
          let _ = writeln!(body, "else {{ {} }}", fail("ERROR_NO_ARM"));
        },
        NodeDescription::Failure { differences } => {
          if differences.len() != kernel.width {
            return Err("failure shape mismatch".into());
          }
          for (i, v) in differences.iter().enumerate() {
            let v = operand(*v);
            let keyword = if i == 0 { "if" } else { "else if" };
            let _ = writeln!(
              body,
              "{keyword} ({v} != 0u) {} = inverse({v});",
              slots[i]
            );
          }
          let _ = writeln!(body, "else {{ {} }}", fail("ERROR_NO_FAILURE"));
        },
        NodeDescription::Call { callee, args } => {
          let slot = self.callee_slot(callee);
          let key: Vec<String> = args.iter().map(|v| operand(*v)).collect();
          let _ = writeln!(
            body,
            "const uint64_t key[{n}] = {{{keys}}};\n\
             const AiurCallee& callee = callees[slots.v[{slot}]];\n\
             const int64_t found = find_query(callee, key, {inputs}u);\n\
             if (found < 0 || callee.outputs != {width}u) {{ {missing} }}\n\
             const uint64_t* values = callee.rows + uint64_t(found) * callee.stride + callee.inputs;",
            n = key.len().max(1),
            keys = if key.is_empty() { "0".to_owned() } else { key.join(", ") },
            inputs = key.len(),
            width = kernel.width,
            missing = fail("ERROR_MISSING_CALLEE"),
          );
          for (i, slot) in slots.iter().enumerate() {
            let _ = writeln!(body, "{slot} = values[{i}];");
          }
        },
        NodeDescription::Map { map, args } => {
          let description = self.d.maps.get(*map).ok_or("unknown map")?;
          let form = self
            .closed
            .get(*map)
            .and_then(Option::as_ref)
            .ok_or_else(|| {
              format!("map {:?} has no verified closed form", description.name)
            })?;
          if args.len() != form.radix.len()
            || kernel.width != form.outputs.len()
          {
            return Err(format!("map {:?} shape mismatch", description.name));
          }
          let a = operand(args[0]);
          let y =
            args.get(1).map_or_else(|| "0ull".to_owned(), |v| operand(*v));
          let domain: Vec<String> = args
            .iter()
            .zip(&form.radix)
            .map(|(v, r)| format!("{} < {r}u", operand(*v)))
            .collect();
          let _ = writeln!(
            body,
            "if (!({})) {{ {} }}\nconst uint64_t a = {a}, b = {y};\n(void)a; (void)b;",
            domain.join(" && "),
            fail("ERROR_MAP_DOMAIN")
          );
          for (slot, expression) in slots.iter().zip(&form.outputs) {
            let _ = writeln!(body, "{slot} = {expression};");
          }
        },
        NodeDescription::Hint { site, key } => {
          let hint = WordHint::of(site).ok_or_else(|| {
            format!(
              "hint channel {:?} is neither a word hint nor an arena read",
              site.channel
            )
          })?;
          if key.len() != hint.key_width()
            || kernel.width != hint.output_width()
          {
            return Err(format!("hint {:?} shape mismatch", site.channel));
          }
          let key: Vec<String> = key.iter().map(|v| operand(*v)).collect();
          hint.emit(&key, &slots, &mut body, &fail("ERROR_HINT_DOMAIN"));
        },
        NodeDescription::Store { width, values } => {
          if values.len() != *width || kernel.width != 1 {
            return Err("store shape mismatch".into());
          }
          let slot = self.rom_slot(*width);
          let key: Vec<String> = values.iter().map(|v| operand(*v)).collect();
          let _ = writeln!(
            body,
            "const uint64_t key[{n}] = {{{keys}}};\n\
             const AiurCallee& rom = callees[slots.v[ROMS + {slot}u]];\n\
             const int64_t found = find_query(rom, key, {width}u);\n\
             if (found < 0 || rom.outputs != 0u) {{ {missing} }}\n\
             {target} = rom.ids ? rom.ids[found] : uint64_t(found);",
            n = key.len().max(1),
            keys = if key.is_empty() { "0".to_owned() } else { key.join(", ") },
            missing = fail("ERROR_MISSING_STORE"),
            target = slots[0],
          );
        },
        NodeDescription::Load { width, address } => {
          if kernel.width != *width {
            return Err("load shape mismatch".into());
          }
          let slot = self.rom_slot(*width);
          let _ = writeln!(
            body,
            "const AiurCallee& rom = callees[slots.v[ROMS + {slot}u]];\n\
             if (rom.inputs != {width}u || rom.outputs != 0u) {{ {encoding} }}\n\
             const int64_t found = find_cell(rom, {address});\n\
             if (found < 0) {{ {missing} }}\n\
             const uint64_t* cell = rom.rows + uint64_t(found) * rom.stride;",
            address = operand(*address),
            encoding = fail("ERROR_ENCODING"),
            missing = fail("ERROR_MISSING_LOAD"),
          );
          for (i, slot) in slots.iter().enumerate() {
            let _ = writeln!(body, "{slot} = cell[{i}];");
          }
        },
      }
      match kernel.guard {
        Operand::Const(1) => {
          let _ = writeln!(b, "{{\n{body}}}");
        },
        Operand::Const(_) => {},
        guard => {
          let _ = writeln!(b, "if ({} == 1u) {{\n{body}}}", operand(guard));
        },
      }
      emit_writes(&mut b, &after[k + 1])?;
    }
    let _ = writeln!(b, "row[{}] = 1u;", member.selector);
    self.depth(&member.depth, &mut b);
    for w in &member.writes {
      let _ = writeln!(b, "row[{}] = {};", w.column, polynomial(&w.value));
    }
    let _ = writeln!(
      b,
      "*multiplicity = f.multiplicities[query];\nreturn true;\n}}\n"
    );
    self.s.push_str(&b);
    Ok(())
  }
}

fn sanitize_comment(text: &str) -> String {
  let mut sanitized = text.replace(['\r', '\n'], " ");
  while sanitized.ends_with('\\') {
    sanitized.pop();
  }
  sanitized
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn sanitize_comment_strips_line_breaks_and_trailing_backslashes() {
    assert_eq!(sanitize_comment("foo\r\nbar\\"), "foo  bar");
    assert_eq!(sanitize_comment("a\rb\nc\\\\\\"), "a b c");
    assert_eq!(sanitize_comment("plain::fn_name"), "plain::fn_name");
  }

  #[test]
  fn auto_skip_defaults_match_1_5_mib_and_50k_lines() {
    assert_eq!(DEFAULT_AUTO_MAX_UNIT_BYTES, 1_572_864);
    assert_eq!(DEFAULT_AUTO_MAX_UNIT_LINES, 50_000);
    assert!(DEFAULT_AUTO_MAX_UNIT_BYTES < MAX_UNIT_BYTES);
  }
}
