//! End-to-end Pure Protocol `v7` (`F9 00`: `Goldilocks^5`, `BLAKE2b-512`,
//! `stage_1_pinning = true`) verification tests for `tiling2_v7_backend.rs`:
//!
//! 1. **Real `Option B` Mixed-Compact `A1d`-shaped 5-circuit fixture**
//!    (`2 × W=20` narrow shards sharing one `Arc` fixed matrix + 1 wide unit
//!    `"Blake2b512::g_fn"` + 1 compact map table + 1 compact ROM table = `5`
//!    circuits, `16` public claim words -> 1 unchunked 20-element claim row,
//!    `lookup_group_size = 3`, multi-height `2^13` / `2^9` exercising full
//!    16-ary `a = 4` folding and multi-height pruned `BLAKE2b-512` MMCS):
//!    - Full production `CDHZ25` Pure `v7` (`lb=4, q=142, mla=4, lfp=8, qpow=28`)
//!      prove + verify with `Tiling2V7Prover::verify_v7_pinned`,
//!      `Tiling2V7Prover::verify_v7_f900_envelope`,
//!      `verify_v7_pinned_from_vk_bytes`,
//!      `verify_v7_f900_envelope_from_vk_bytes`, AND direct
//!      `whir_prover::verify_v7_batch_ref` (`ACCEPT`).
//!    - `vk_digest_64()` exact match against `compute_vk_digest_v7`
//!      (`Blake2bDomain::V7VerifyingKey`) and `whir_prover::decode_v7_key_bytes`.
//!    - `vk_stats().check_hop3_ram_layout()` = `Ok(())` verifying every
//!      `Hop3RamLayout::new(true)` cap.
//!    - **1-bit tamper rejection** across header, VK, claims, and proof body.
//!    - `PrePacked` witness path + `prove_v7_pinned_dropping_key` memory-bounded
//!      path.
//! 2. **Option B multi-shard active-in-both-shards + Option C `SingleCircuit`
//!    (`1` circuit)** roundtrip and `whir_prover::verify_v7_batch_ref` parity.
//! 3. **Fail-closed security guards** (retired `mla=1`, sub-floor `q`/`qpow`,
//!    nonzero `cpow`, negative/CPU-build GPU device, verifier-only prover,
//!    retired `v6` / `F8` / `F9 02` envelopes, and `Hop3RamLayout` overflow).

use aiur::{
  bytecode::{
    Binary, CheckedProgram, Entry, Function, Instruction, Map,
    Program as RawProgram, Table, Type, VERSION,
  },
  field::NativeField,
  trace::{
    Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
    PopulationStep, TraceArtifact, TracePlan, stark::V7Parameters,
  },
  value::IoType,
};
use multi_stark::{
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  system::compute_vk_digest_v7,
  types::{ExtVal5, Val},
};
use serde_json::{Value, json};
use stark_shrinker::{
  FIXED_MAGIC, HOP3_MAX_CIRC, TILING_V2_LAYOUT_FORMAT,
  TILING2_V7_DEFAULT_PARAMS, Tiling2Layout,
  Tiling2V7Config, Tiling2V7Prover, Tiling2V7Witness, decode_v7_claims_bytes,
  encode_v7_claims_bytes,
  v7::{V7_128_WIRE_HEADER, V7_HEADER_LEN, V7EnvelopeHeader},
  v7_claim_digest_64, verify_v7_f900_envelope_from_vk_bytes,
  verify_v7_pinned_from_vk_bytes,
};
use whir_prover::{
  decode_v7_key_bytes, decode_v7_pinned_batch_proof,
  field_ext5::digest64_to_bytes, verify_v7_batch_ref,
};

const ENTRY_NAME: &str = "FixedHopV7Full::verify_root";
const WIDE_CHIP_NAME: &str = "Blake2b512::g_fn";
const MAP_NAME: &str = "UInt8::inc_map";

const BUS_ENTRY: u64 = 30;
const BUS_GFN: u64 = 10;
const BUS_MAP: u64 = 20;
const BUS_ROM: u64 = 40;

fn encode_fixed_block(rows: usize, width: usize, values: &[u64]) -> Vec<u8> {
  assert_eq!(values.len(), rows * width);
  let mut out = Vec::with_capacity(24 + values.len() * 2);
  out.extend_from_slice(FIXED_MAGIC);
  out.extend_from_slice(&(rows as u64).to_le_bytes());
  out.extend_from_slice(&(width as u64).to_le_bytes());
  for &v in values {
    assert!(v < Val::ORDER_U64);
    if v == 0 {
      out.push(0);
    } else {
      let le = v.to_le_bytes();
      let len = (8 - v.leading_zeros() as usize / 8).max(1);
      out.push(u8::try_from(len).unwrap());
      out.extend_from_slice(&le[..len]);
    }
  }
  out
}

/// Build a genuine Aiur program (`FixedHopV7Full::verify_root` +
/// `Blake2b512::g_fn` + `UInt8::inc_map` + width-2 ROM `Store`/`Load`) matching
/// the exact 16-word `FixedHopV7Full` entry ABI.
fn build_hop25_test_program(
  call_gfn_twice: bool,
) -> (CheckedProgram<NativeField<Val>>, TraceArtifact) {
  let pair_ty = Type::Tuple { items: vec![Type::Field, Type::Field] };
  let unit_ty = Type::Tuple { items: vec![] };

  let tables = vec![
    Table {
      name: "inc_in".into(),
      r#type: Type::Tuple { items: vec![Type::Field] },
      rows: (0..32u64).map(|k| vec![k]).collect(),
    },
    Table {
      name: "inc_out".into(),
      r#type: Type::Field,
      rows: (0..32u64).map(|k| vec![k + 1]).collect(),
    },
  ];
  let maps = vec![Map {
    name: MAP_NAME.into(),
    params: vec![Type::Field],
    result: Type::Field,
    input: 0,
    output: 1,
  }];

  // Function 0 (`FixedHopV7Full::verify_root`):
  //   r0..r15: 16 public claim words
  //   r16: g_out = Blake2b512::g_fn(r0, r1)
  //   r17: m_out = UInt8::inc_map(r2)
  //   r18: rom_ptr = Store((r3, r4))
  //   r19, r20: (rom_v0, rom_v1) = Load(r18)
  //   r21: optional 2nd g_fn call output
  let mut fn0_code = vec![
    Instruction::Call { function: 1, args: vec![0, 1], dest: vec![16] },
    Instruction::Call { function: 2, args: vec![2], dest: vec![17] },
    Instruction::Store {
      r#type: pair_ty.clone(),
      value: vec![3, 4],
      dest: 18,
    },
    Instruction::Load {
      r#type: pair_ty.clone(),
      pointer: 18,
      dest: vec![19, 20],
    },
  ];
  if call_gfn_twice {
    fn0_code.push(Instruction::Call {
      function: 1,
      args: vec![5, 6],
      dest: vec![21],
    });
  }
  fn0_code.push(Instruction::Ret { value: vec![] });

  // Function 1 (`Blake2b512::g_fn`):
  //   r0 = a, r1 = b
  //   r2 = inc_map(b)
  //   r3 = a * a
  //   r4 = r3 + r2
  let fn1_code = vec![
    Instruction::Call { function: 2, args: vec![1], dest: vec![2] },
    Instruction::Binary { dest: 3, operator: Binary::Mul, left: 0, right: 0 },
    Instruction::Binary { dest: 4, operator: Binary::Add, left: 3, right: 2 },
    Instruction::Ret { value: vec![4] },
  ];

  let raw = RawProgram {
    version: VERSION,
    modulus: Val::ORDER_U64,
    functions: vec![
      Function {
        name: ENTRY_NAME.into(),
        params: vec![Type::Field; 16],
        result: unit_ty,
        registers: if call_gfn_twice { 22 } else { 21 },
        code: fn0_code,
      },
      Function {
        name: WIDE_CHIP_NAME.into(),
        params: vec![Type::Field, Type::Field],
        result: Type::Field,
        registers: 5,
        code: fn1_code,
      },
    ],
    enums: vec![],
    tables,
    maps,
    entries: vec![Entry {
      name: ENTRY_NAME.into(),
      function: 0,
      inputs: vec![IoType::Field; 16],
      output: Some(IoType::Tuple { items: vec![] }),
    }],
  };

  // Chip 0 (`FixedHopV7Full::verify_root`):
  //   cols 0..16: w0..w15
  //   col 16: g_out
  //   col 17: m_out
  //   col 18: rom_addr
  //   col 19: rom_v0
  //   col 20: rom_v1
  //   if call_gfn_twice: col 21 = g_out2, col 22 = activation (+ mult col 23)
  //   else:              col 21 = activation (+ mult col 22)
  let fn0_witnesses = if call_gfn_twice { 22 } else { 21 };
  let chip0_width = if call_gfn_twice { 23 } else { 22 };
  let chip0_act = if call_gfn_twice { 22 } else { 21 };
  let mut fn0_steps = vec![
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Call {
        name: WIDE_CHIP_NAME.into(),
        args: vec![Polynomial::Var(0), Polynomial::Var(1)],
        dest: vec![16],
      },
    },
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Call {
        name: MAP_NAME.into(),
        args: vec![Polynomial::Var(2)],
        dest: vec![17],
      },
    },
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Store {
        r#type: pair_ty.clone(),
        values: vec![Polynomial::Var(3), Polynomial::Var(4)],
        dest: 18,
      },
    },
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Load {
        r#type: pair_ty,
        address: Polynomial::Var(18),
        dest: vec![19, 20],
      },
    },
  ];
  if call_gfn_twice {
    fn0_steps.push(PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Call {
        name: WIDE_CHIP_NAME.into(),
        args: vec![Polynomial::Var(5), Polynomial::Var(6)],
        dest: vec![21],
      },
    });
  }
  let fn0_writes: Vec<ColumnWrite> = (0..fn0_witnesses)
    .map(|col| ColumnWrite {
      column: col,
      source: col,
      guard: Polynomial::Const(1),
    })
    .collect();

  // Chip 1 (`Blake2b512::g_fn`):
  //   col 0: a, col 1: b, col 2: b_inc, col 3: c, col 4: activation
  //   (+ multiplicity col 5 -> wide_width = 6)
  let fn1_steps = vec![
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Call {
        name: MAP_NAME.into(),
        args: vec![Polynomial::Var(1)],
        dest: vec![2],
      },
    },
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Assign {
        dest: vec![3],
        values: vec![Polynomial::Mul(Box::new([
          Polynomial::Var(0),
          Polynomial::Var(0),
        ]))],
      },
    },
    PopulationStep {
      guard: Polynomial::Const(1),
      action: Action::Assign {
        dest: vec![4],
        values: vec![Polynomial::Add(Box::new([
          Polynomial::Var(3),
          Polynomial::Var(2),
        ]))],
      },
    },
  ];
  let fn1_writes = vec![
    ColumnWrite { column: 0, source: 0, guard: Polynomial::Const(1) },
    ColumnWrite { column: 1, source: 1, guard: Polynomial::Const(1) },
    ColumnWrite { column: 2, source: 2, guard: Polynomial::Const(1) },
    ColumnWrite { column: 3, source: 4, guard: Polynomial::Const(1) },
  ];

  let trace = TraceArtifact {
    version: 3,
    modulus: Val::ORDER_U64,
    limbs: vec![],
    chips: vec![
      Chip {
        name: ENTRY_NAME.into(),
        width: chip0_width,
        activation: chip0_act,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      },
      Chip {
        name: WIDE_CHIP_NAME.into(),
        width: 5,
        activation: 4,
        inputs: vec![0, 1],
        output: vec![Polynomial::Var(3)],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      },
    ],
    functions: vec![
      FunctionPlan {
        name: ENTRY_NAME.into(),
        chip: ENTRY_NAME.into(),
        witnesses: fn0_witnesses,
        inputs: (0..16).collect(),
        output: vec![],
        steps: fn0_steps,
        writes: fn0_writes,
      },
      FunctionPlan {
        name: WIDE_CHIP_NAME.into(),
        chip: WIDE_CHIP_NAME.into(),
        witnesses: 5,
        inputs: vec![0, 1],
        output: vec![4],
        steps: fn1_steps,
        writes: fn1_writes,
      },
    ],
    groups: vec![],
    vectorized: vec![],
  };

  let mut checked = raw.check_field::<Val>().expect("check_field");
  checked.track_depth(&trace).expect("track_depth");
  (checked, trace)
}

/// Build the `narrow_circuit` JSON graph (`main_width = 20, fixed_width = 4`):
/// - Fixed columns `[sel_recv, sel_sends, 0, 0]` (`var 20`, `var 21`, ...)
/// - Constraint: `sel_sends * (main[12] - main[13]) = 0` (`w3 == rom_v0`)
/// - Lookups:
///   1. `(-sel_recv * main[0], [30, main[1..17], 0, 0, 0])` (receive entry claim)
///   2. `( sel_sends * main[0], [10, main[1], main[2], main[3]])` (call wide `g_fn`)
///   3. `( sel_sends * main[4], [20, main[5], main[6], 0])` (query compact map)
///   4. `( sel_sends * main[8], [40, main[9], main[10], main[11]])` (query compact ROM)
fn narrow_circuit_w20_json(call_gfn_twice: bool) -> Value {
  // Node indices:
  //  0..20: var 0..19 (main[0..19])
  //  20: var 20 (fixed[0] = sel_recv)
  //  21: var 21 (fixed[1] = sel_sends)
  //  22: const 0
  //  23: const BUS_ENTRY (30)
  //  24: const BUS_GFN (10)
  //  25: const BUS_MAP (20)
  //  26: const BUS_ROM (40)
  //  27: mul(20, 0) = sel_recv * main[0]
  //  28: neg(27) = -sel_recv * main[0]
  //  29: mul(21, 0) = sel_sends * main[0]
  //  30: mul(21, 4) = sel_sends * main[4]
  //  31: mul(21, 8) = sel_sends * main[8]
  //  32: sub(12, 13) = main[12] - main[13]
  //  33: mul(21, 32) = sel_sends * (main[12] - main[13])
  //  34 (if call_gfn_twice): mul(21, 16) = sel_sends * main[16]
  let mut nodes: Vec<Value> = (0..22).map(|i| json!(["var", i])).collect();
  nodes.push(json!(["const", "0"])); // 22
  nodes.push(json!(["const", BUS_ENTRY.to_string()])); // 23
  nodes.push(json!(["const", BUS_GFN.to_string()])); // 24
  nodes.push(json!(["const", BUS_MAP.to_string()])); // 25
  nodes.push(json!(["const", BUS_ROM.to_string()])); // 26
  nodes.push(json!(["mul", 20, 0])); // 27
  nodes.push(json!(["neg", 27])); // 28
  nodes.push(json!(["mul", 21, 0])); // 29
  nodes.push(json!(["mul", 21, 4])); // 30
  nodes.push(json!(["mul", 21, 8])); // 31
  nodes.push(json!(["sub", 12, 13])); // 32
  nodes.push(json!(["mul", 21, 32])); // 33
  if call_gfn_twice {
    nodes.push(json!(["mul", 21, 16])); // 34
  }

  let mut entry_args: Vec<usize> = vec![23];
  entry_args.extend(1..=16);
  entry_args.extend([22, 22, 22]);

  let mut lookups = vec![
    json!([28, entry_args]),
    json!([29, [24, 1, 2, 3]]),
    json!([30, [25, 5, 6, 22]]),
    json!([31, [26, 9, 10, 11]]),
  ];
  if call_gfn_twice {
    lookups.push(json!([34, [24, 17, 18, 19]]));
  }

  json!({
    "width": 20,
    "fixed_width": 4,
    "nodes": nodes,
    "zeros": [33],
    "lookups": lookups,
  })
}

/// Build the `wide_unit` JSON graph for `"Blake2b512::g_fn"`
/// (`main_width = 6`: `[a, b, b_inc, c, act, mult]`, `fixed_width = 1`: `[key]`):
/// - Constraints (degree 3):
///   - `act * (act - 1) = 0`
///   - `act * (a * a + b_inc - c) = 0`
/// - Lookups:
///   - `(-mult, [10, a, b, c])` (receive call from narrow shard)
///   - `( act,  [20, b, b_inc, 0])` (send map query to compact map table!)
fn wide_unit_gfn_json() -> Value {
  // Nodes:
  //  0..6: var 0..5 (main: a, b, b_inc, c, act, mult)
  //  6: var 6 (fixed[0]: key_base + r)
  //  7: const 0
  //  8: const 1
  //  9: const BUS_GFN (10)
  // 10: const BUS_MAP (20)
  // 11: neg(5) = -mult
  // 12: sub(4, 8) = act - 1
  // 13: mul(4, 12) = act * (act - 1)
  // 14: mul(0, 0) = a * a
  // 15: add(14, 2) = a * a + b_inc
  // 16: sub(15, 3) = a * a + b_inc - c
  // 17: mul(4, 16) = act * (a * a + b_inc - c)
  json!({
    "width": 6,
    "fixed_width": 1,
    "nodes": [
      ["var", 0],
      ["var", 1],
      ["var", 2],
      ["var", 3],
      ["var", 4],
      ["var", 5],
      ["var", 6],
      ["const", "0"],
      ["const", "1"],
      ["const", BUS_GFN.to_string()],
      ["const", BUS_MAP.to_string()],
      ["neg", 5],
      ["sub", 4, 8],
      ["mul", 4, 12],
      ["mul", 0, 0],
      ["add", 14, 2],
      ["sub", 15, 3],
      ["mul", 4, 16],
    ],
    "zeros": [13, 17],
    "lookups": [
      [11, [9, 0, 1, 3]],
      [4, [10, 1, 2, 7]],
    ],
  })
}

/// `Compact.ofMaps` (`W = 20`: `main_width = 1`, `n_fixed = 19`, `fixed_width = 22`).
fn compact_maps_w20_json() -> Value {
  // var 0: main[0] (multiplicity)
  // var 1: fixed[0] (sel_l)
  // var 3: fixed[2] (code)
  // var 4: fixed[3] (arg0)
  // var 5: fixed[4] (arg1)
  // var 6: fixed[5] (arg2)
  json!({
    "width": 1,
    "fixed_width": 22,
    "nodes": [
      ["var", 0],
      ["var", 1],
      ["var", 3],
      ["var", 4],
      ["var", 5],
      ["var", 6],
      ["mul", 1, 0],
      ["neg", 6],
    ],
    "zeros": [],
    "lookups": [
      [7, [2, 3, 4, 5]],
    ],
  })
}

/// `Compact.ofRoms` (`W = 20`: `main_width = 19`, `n_fixed = 1`, `fixed_width = 4`).
fn compact_roms_w20_json() -> Value {
  // var 0: main[0] (multiplicity)
  // var 1: main[1] (rom_v0)
  // var 2: main[2] (rom_v1)
  // var 19: fixed[0] (sel_l)
  // var 21: fixed[2] (code)
  // var 22: fixed[3] (addr)
  json!({
    "width": 19,
    "fixed_width": 4,
    "nodes": [
      ["var", 0],
      ["var", 1],
      ["var", 2],
      ["var", 19],
      ["var", 21],
      ["var", 22],
      ["mul", 3, 0],
      ["neg", 6],
    ],
    "zeros": [],
    "lookups": [
      [7, [4, 5, 1, 2]],
    ],
  })
}

/// Build an `Option B` Mixed-Compact `ix-tiling-v2-layout-1` fixture (`W = 20`,
/// `shards` narrow shards + 1 wide unit `"Blake2b512::g_fn"` + 1 compact map
/// table + 1 compact ROM table = `shards + 3` circuits).
fn build_option_b_a1d_fixture(
  shards: usize,
  cap_per_shard: usize,
  wide_cap: usize,
  compact_rows: usize,
  call_gfn_twice: bool,
) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
  let w = 20usize;
  let places = cap_per_shard * 2;
  let neg_one = (-Val::ONE).as_canonical_u64().to_string();
  let wide_width = if call_gfn_twice { 24 } else { 23 };
  let act_slot = if call_gfn_twice { 22 } else { 21 };
  let mult_slot = if call_gfn_twice { 23 } else { 22 };

  // Slots 0..wide_width correspond 1-to-1 with `verify_root` wide columns.
  let slots: Vec<Value> =
    (0..wide_width).map(|c| json!({ "column": c })).collect();
  let mut row0_cells: Vec<Value> = vec![json!(mult_slot)];
  row0_cells.extend((0..16).map(|c| json!(c)));
  row0_cells.extend([Value::Null, Value::Null, Value::Null]);

  let lane4 = if call_gfn_twice {
    json!({ "msg": { "ts": BUS_GFN.to_string(), "mk": "0", "mc": "1", "cells": [act_slot, 5, 6, 21] } })
  } else {
    json!("empty")
  };

  let template = json!({
    "slots": slots,
    "rows": [
      {
        "message": {
          "ts": BUS_ENTRY.to_string(),
          "mk": "0",
          "mc": neg_one,
          "key": false,
          "cells": row0_cells,
        }
      },
      {
        "gate": {
          "lanes": [
            { "msg": { "ts": BUS_GFN.to_string(), "mk": "0", "mc": "1", "cells": [act_slot, 0, 1, 16] } },
            { "msg": { "ts": BUS_MAP.to_string(), "mk": "0", "mc": "1", "cells": [act_slot, 2, 17, null] } },
            { "msg": { "ts": BUS_ROM.to_string(), "mk": "0", "mc": "1", "cells": [act_slot, 18, 19, 20] } },
            { "gate": { "qm": "0", "q": ["1", neg_one, "0", "0"], "qc": "0", "cells": [3, 19, null, null] } },
            lane4
          ],
          "spans": []
        }
      }
    ]
  });

  let mut request_row = vec![Value::String(BUS_ENTRY.to_string())];
  request_row.extend(std::iter::repeat_n(Value::String("0".into()), w - 1));

  let narrow_circuits: Vec<Value> =
    (0..shards).map(|_| narrow_circuit_w20_json(call_gfn_twice)).collect();

  let layout_json = json!({
    "format": TILING_V2_LAYOUT_FORMAT,
    "field": "goldilocks",
    "modulus": Val::ORDER_U64.to_string(),
    "bound": 16,
    "width": w,
    "shards": shards,
    "fixed_width": 4,
    "places": places,
    "ids_per_shard": cap_per_shard,
    "caps": [cap_per_shard],
    "buses": [
      ["1", "0", BUS_ENTRY.to_string(), false],
      ["1", "1", BUS_GFN.to_string(), true],
      ["1", "2", BUS_MAP.to_string(), true],
      ["2", "2", BUS_ROM.to_string(), true],
    ],
    "request": [request_row],
    "circuits": [
      {
        "chip": ENTRY_NAME,
        "unroll": false,
        "wide": { "width": wide_width }
      }
    ],
    "templates": [template],
    "compact": [
      { "n_fixed": w - 1, "main_width": 1, "fixed_width": w + 2, "rows": compact_rows },
      { "n_fixed": 1, "main_width": w - 1, "fixed_width": 4, "rows": compact_rows },
    ],
    "narrow_circuits": narrow_circuits,
    "wide_units": [
      {
        "chip": WIDE_CHIP_NAME,
        "key_base": 1000,
        "cap": wide_cap,
        "circuit": wide_unit_gfn_json(),
      }
    ],
    "compact_circuits": [
      compact_maps_w20_json(),
      compact_roms_w20_json(),
    ],
  });

  // Shard fixed matrix (`places x 4`): even rows `[1, 0, 0, 0]`, odd rows `[0, 1, 0, 0]`.
  let mut shard_fixed = vec![0u64; places * 4];
  for i in 0..cap_per_shard {
    shard_fixed[(2 * i) * 4] = 1;
    shard_fixed[(2 * i + 1) * 4 + 1] = 1;
  }
  let fixed_bin = encode_fixed_block(places, 4, &shard_fixed);

  // Compact tables (`tables.bin`): block 0 = maps (`compact_rows x 22`), block 1 = ROMs (`compact_rows x 4`).
  let map_fw = w + 2;
  let mut map_fixed = vec![0u64; compact_rows * map_fw];
  for k in 0..32usize {
    let base = k * map_fw;
    map_fixed[base] = 1; // sel_l
    map_fixed[base + 1] = 0; // sel_w
    map_fixed[base + 2] = BUS_MAP;
    map_fixed[base + 3] = k as u64;
    map_fixed[base + 4] = (k + 1) as u64;
  }
  let mut rom_fixed = vec![0u64; compact_rows * 4];
  for addr in 0..4usize {
    let base = addr * 4;
    rom_fixed[base] = 1; // sel_l
    rom_fixed[base + 1] = 0; // sel_w
    rom_fixed[base + 2] = BUS_ROM;
    rom_fixed[base + 3] = addr as u64;
  }
  let mut tables_bin = encode_fixed_block(compact_rows, map_fw, &map_fixed);
  tables_bin.extend_from_slice(&encode_fixed_block(compact_rows, 4, &rom_fixed));

  (serde_json::to_vec(&layout_json).expect("serialize layout"), fixed_bin, tables_bin)
}

/// Build an `Option C` `SingleCircuit` (`1` circuit, `W = 20`) fixture matching
/// a 1-shard narrow circuit with 16 public words and zero wide units.
fn build_option_c_single_circuit_fixture(rows: usize) -> (Vec<u8>, Vec<u8>) {
  assert!(rows.is_power_of_two() && rows >= 512);
  let w = 20usize;
  let neg_one = (-Val::ONE).as_canonical_u64().to_string();

  let slots: Vec<Value> = (0..18).map(|c| json!({ "column": c })).collect();
  let mut row0_cells: Vec<Value> = vec![json!(17)];
  row0_cells.extend((0..16).map(|c| json!(c)));
  row0_cells.extend([Value::Null, Value::Null, Value::Null]);

  let template = json!({
    "slots": slots,
    "rows": [
      {
        "message": {
          "ts": BUS_ENTRY.to_string(),
          "mk": "0",
          "mc": neg_one,
          "key": false,
          "cells": row0_cells,
        }
      }
    ]
  });

  // SingleCircuit graph: main_width = 20, fixed_width = 1 (`sel_recv`).
  let mut nodes: Vec<Value> = (0..21).map(|i| json!(["var", i])).collect();
  nodes.push(json!(["const", "0"])); // 21
  nodes.push(json!(["const", BUS_ENTRY.to_string()])); // 22
  nodes.push(json!(["mul", 20, 0])); // 23 = sel_recv * main[0]
  nodes.push(json!(["neg", 23])); // 24 = -sel_recv * main[0]
  let mut entry_args: Vec<usize> = vec![22];
  entry_args.extend(1..=16);
  entry_args.extend([21, 21, 21]);

  let mut request_row = vec![Value::String(BUS_ENTRY.to_string())];
  request_row.extend(std::iter::repeat_n(Value::String("0".into()), w - 1));

  let layout_json = json!({
    "format": TILING_V2_LAYOUT_FORMAT,
    "field": "goldilocks",
    "modulus": Val::ORDER_U64.to_string(),
    "bound": 16,
    "width": w,
    "shards": 1,
    "fixed_width": 1,
    "places": rows,
    "ids_per_shard": rows,
    "caps": [rows],
    "buses": [
      ["1", "0", BUS_ENTRY.to_string(), false],
    ],
    "request": [request_row],
    "circuits": [
      {
        "chip": "SingleEntry",
        "unroll": false,
        "wide": { "width": 18 }
      }
    ],
    "templates": [template],
    "compact": [],
    "single_circuit": {
      "num_circuits": 1,
      "rows": rows,
      "main_width": w,
      "fixed_width": 1,
      "num_constraints": 0,
      "num_lookups": 1,
      "constituents": [
        {
          "kind": "shard",
          "index": 0,
          "rows": rows,
          "main_offset": 0,
          "main_width": w,
          "fixed_offset": 0,
          "fixed_width": 1,
          "active_col": null
        }
      ],
      "circuit": {
        "width": w,
        "fixed_width": 1,
        "nodes": nodes,
        "zeros": [],
        "lookups": [
          [24, entry_args],
        ]
      }
    }
  });

  let fixed_vals = vec![1u64; rows];
  let fixed_bin = encode_fixed_block(rows, 1, &fixed_vals);
  (serde_json::to_vec(&layout_json).expect("serialize layout"), fixed_bin)
}

/// Vary only the layout metadata. Even at the production limits this fixture
/// allocates no tall fixed columns, packed witness, or LDE.
fn shape_only_single(k: usize, cubic: bool) -> Vec<u8> {
  let (bytes, _) = build_option_c_single_circuit_fixture(512);
  let mut layout: Value = serde_json::from_slice(&bytes).unwrap();
  let rows = 1usize << k;
  layout["places"] = json!(rows);
  layout["ids_per_shard"] = json!(rows);
  layout["caps"][0] = json!(rows);
  let sc = &mut layout["single_circuit"];
  sc["rows"] = json!(rows);
  sc["constituents"][0]["rows"] = json!(rows);
  if cubic {
    // Existing node 23 has degree two. Multiplying by column 1 gives
    // degree three, requiring a two-chunk transparent quotient.
    sc["circuit"]["nodes"].as_array_mut().unwrap().push(json!(["mul", 23, 1]));
    sc["circuit"]["zeros"] = json!([25]);
    sc["num_constraints"] = json!(1);
  }
  serde_json::to_vec(&layout).unwrap()
}

#[test]
fn v7_preflight_trace_and_quotient_boundaries() {
  for (params, cap) in [
    (stark_shrinker::v7::V7_INNER_LB3_PARAMS, 25),
    (TILING2_V7_DEFAULT_PARAMS, 23),
    (stark_shrinker::v7::V7_EP1_PARAMS, 23),
  ] {
    let cfg = Tiling2V7Config::new(params);
    let check = |k, cubic| {
      let layout = Tiling2Layout::parse(&shape_only_single(k, cubic)).unwrap();
      cfg.check_layout(&layout)
    };
    check(cap, false).expect("linear quotient at trace cap");
    check(cap - 1, true).expect("two quotient chunks at domain cap");
    assert!(check(cap + 1, false).unwrap_err().contains("outside admissible"));
    let bytes = shape_only_single(cap, true);
    let err =
      Tiling2V7Prover::prepare_from_bytes(&bytes, &[], None, cfg.clone())
        .err()
        .expect("quotient over cap must fail before reading fixed.bin");
    assert!(err.contains("quotient log degree"), "{err}");
    let unchecked = Tiling2V7Config { enforce_cdhz25_floor: false, ..cfg };
    assert!(
      unchecked.check_layout(&Tiling2Layout::parse(&bytes).unwrap()).is_err()
    );
  }
}

#[test]
fn v7_preflight_keeps_below_floor_cpu_geometry_separate() {
  let params = V7Parameters {
    num_queries: 8,
    query_proof_of_work_bits: 0,
    ..TILING2_V7_DEFAULT_PARAMS
  };
  let layout = Tiling2Layout::parse(&shape_only_single(24, false)).unwrap();
  let mut cfg = Tiling2V7Config::new(params);
  assert!(cfg.check_layout(&layout).is_err());
  cfg.enforce_cdhz25_floor = false;
  cfg.check_layout(&layout).expect("small CPU profile uses field geometry");
}

#[test]
fn v7_preflight_mixed_heights_and_tensor_shape() {
  let (bytes, _, _) = build_option_b_a1d_fixture(2, 256, 512, 512, false);
  let mut layout: Value = serde_json::from_slice(&bytes).unwrap();
  let cfg = Tiling2V7Config::hop25_default(None);
  let check = |layout: &Value| {
    let parsed =
      Tiling2Layout::parse(&serde_json::to_vec(layout).unwrap()).unwrap();
    cfg.check_layout(&parsed)
  };
  check(&layout).expect("the five-circuit production-profile shape fits");
  layout["wide_units"][0]["cap"] = json!(1usize << 24);
  assert!(check(&layout).unwrap_err().contains("mixed-compact max height"));
  layout["wide_units"][0]["cap"] = json!(512);
  // Five active fixed circuits at one height yield 45 openings (k_open=6).
  // This tests shape arithmetic only, before wire-width and RAM checks.
  layout["wide_units"][0]["circuit"]["width"] = json!(1usize << 26);
  check(&layout).expect("k_col + k_open = 32");
  layout["wide_units"][0]["circuit"]["width"] = json!((1usize << 26) + 1);
  let err = check(&layout).unwrap_err();
  assert!(err.contains("linear tensor-PCS cap"), "{err}");
}

#[test]
fn option_b_a1d_pure_v7_production_cdhz25_e2e_verify_and_tamper_reject() {
  // 5-circuit Option B `A1d` shape:
  //   2 narrow shards (W=20, 2^13 = 8192 rows sharing ONE Arc fixed matrix!)
  //   + 1 wide unit `Blake2b512::g_fn` (2^9 = 512 rows)
  //   + 1 compact map table (2^9 = 512 rows)
  //   + 1 compact ROM table (2^9 = 512 rows)
  // Multi-height LDEs (`2^17` and `2^13`) under `lb=4, mla=4, lfp=8, q=142, qpow=28`
  // exercise full 16-ary (`a=4`) FRI folding AND `a=1` transition AND multi-height MMCS!
  let (layout_json, fixed_bin, tables_bin) =
    build_option_b_a1d_fixture(2, 4096, 512, 512, false);
  let layout = Tiling2Layout::parse(&layout_json).expect("parse layout");
  assert!(!layout.is_single_circuit());
  assert_eq!(layout.shard_width(), 20);
  assert_eq!(layout.shards(), 2);

  let params = TILING2_V7_DEFAULT_PARAMS;
  assert_eq!(params.log_blowup, 4);
  assert_eq!(params.num_queries, 142);
  assert_eq!(params.max_log_arity, 4);
  assert_eq!(params.log_final_poly_len, 8);
  assert_eq!(params.query_proof_of_work_bits, 28);
  assert_eq!(params.commit_proof_of_work_bits, 0);

  let prover =
    Tiling2V7Prover::prepare(layout, &fixed_bin, Some(&tables_bin), params)
      .expect("prepare A1d Pure v7 prover");

  // 1. Check `vk_digest_64()` exact parity with `Blake2bDomain::V7VerifyingKey` and `whir-prover`.
  let expected_vk64 = compute_vk_digest_v7::<Val, ExtVal5>(
    &prover.verifier_system().circuits,
    Blake2bDomain::V7VerifyingKey,
  );
  assert_eq!(prover.vk_digest_64(), expected_vk64);
  let decoded_whir_vk =
    decode_v7_key_bytes(prover.vk_bytes(), true).expect("whir decode VK");
  assert_eq!(digest64_to_bytes(&decoded_whir_vk.vk_digest_64), expected_vk64);

  // 2. Check `vk_stats()` fits 100% INSIDE existing `Hop3RamLayout::new(true)`!
  let stats = prover.check_hop3_ram_layout().expect("A1d fits Hop3RamLayout");
  assert!(stats.fits_hop3_ram_layout());
  assert_eq!(stats.n_circ, 5);
  assert_eq!(stats.circuit_log_heights, vec![13, 13, 9, 9, 9]);
  assert_eq!(stats.fri_rounds, 2); // 17 -> 13 (a=4), 13 -> 12 (a=1)
  assert_eq!(stats.num_claims, 1);
  assert_eq!(stats.total_claim_vals, 20);
  assert_eq!(stats.final_poly_len, 256);
  assert_eq!(stats.num_queries, 142);
  assert!(stats.vk_bytes_len > 0);

  // 3. Execute the real Aiur program and populate wide `Trace<Val>`.
  let (program, artifact) = build_hop25_test_program(false);
  let plan = TracePlan::new(&program, artifact).expect("trace plan");
  let public_args: Vec<Val> = (0..16u64).map(|i| Val::from_u64(i + 3)).collect();
  let record = program
    .execute(ENTRY_NAME, public_args.clone())
    .expect("execute verify_root");
  assert!(record.output.is_empty());
  let trace = plan
    .generate(&record, ENTRY_NAME, &public_args, false)
    .expect("generate trace");

  let mut wide_claim = Vec::with_capacity(18);
  wide_claim.push(Val::ONE); // CALL_TAG
  wide_claim.push(Val::ZERO); // callable 0
  wide_claim.extend_from_slice(&public_args);

  // 4. Prove full Pure v7 (`lb=4, q=142, mla=4, lfp=8, qpow=28`) 1-shard PinnedBatchProof!
  let (proof_bytes, claims_bytes, f900_envelope) = prover
    .prove_v7_pinned(
      Tiling2V7Witness::AiurExecution { plan: &plan, record: &record, trace },
      &wide_claim,
      None,
    )
    .expect("prove A1d Pure v7");

  assert!(f900_envelope.starts_with(&V7_128_WIRE_HEADER));
  assert_eq!(f900_envelope.len(), V7_HEADER_LEN + proof_bytes.len());
  let expected_narrow =
    prover.claim_shape().unwrap().encode_claims(&public_args).unwrap();
  assert_eq!(decode_v7_claims_bytes(&claims_bytes).unwrap(), expected_narrow);

  // 5. Verify via ALL verification paths (`Tiling2V7Prover`, standalone VK, and `whir_prover::verify_v7_batch_ref`).
  prover
    .verify_v7_pinned(&claims_bytes, &proof_bytes)
    .expect("prover verify_v7_pinned ACCEPT");
  let hdr = prover
    .verify_v7_f900_envelope(&claims_bytes, &f900_envelope)
    .expect("prover verify_v7_f900_envelope ACCEPT");
  assert_eq!(hdr.shrinker_vk_digest_64, prover.vk_digest_64());
  assert_eq!(hdr.claim_digest_64, v7_claim_digest_64(&expected_narrow));
  assert_eq!(hdr.params, params);

  verify_v7_pinned_from_vk_bytes(prover.vk_bytes(), &claims_bytes, &proof_bytes, true)
    .expect("standalone verify_v7_pinned_from_vk_bytes ACCEPT");
  verify_v7_f900_envelope_from_vk_bytes(
    prover.vk_bytes(),
    &claims_bytes,
    &f900_envelope,
  )
  .expect("standalone verify_v7_f900_envelope_from_vk_bytes ACCEPT");

  let decoded_pb = decode_v7_pinned_batch_proof(&proof_bytes)
    .expect("whir decode_v7_pinned_batch_proof");
  assert_eq!(decoded_pb.headers.len(), 1);
  assert_eq!(decoded_pb.proofs.len(), 1);
  assert_eq!(decoded_pb.pinned.len(), 1);
  verify_v7_batch_ref(&decoded_whir_vk, &decoded_pb)
    .expect("direct whir_prover::verify_v7_batch_ref ACCEPT");

  // Also verify direct `Hop 3` (`CoreChipAir` v2) witness-tape encoding + dynamic `max_dag_nodes <= 4096` check!
  let (hop3_s_len, hop3_e_len) = prover
    .check_hop3_proof_limits(&proof_bytes)
    .expect("Hop 3 CoreChipAir v2 dynamic limits must accept Hop 2.5 proof");
  assert!(hop3_s_len > 0 && hop3_e_len > 0);
  let (hop3_wit_s, hop3_wit_e) =
    whir_prover::hop3_v7_aggr_air::encode_hop3_witness_tapes(
      &decoded_whir_vk,
      &decoded_pb,
      true,
    )
    .expect("Hop 3 CoreChipAir v2 encode_hop3_witness_tapes must accept Hop 2.5 proof");
  assert_eq!(hop3_wit_s.len(), hop3_s_len);
  assert_eq!(hop3_wit_e.len(), hop3_e_len);

  // 6. 1-bit tamper rejection across ALL 4 surfaces:
  // (a) Header 1-bit flips (tag, version, ext_deg, lb, q, qpow, mla, lfp, flags, salt, vk_dig, claim_dig).
  for &byte_idx in &[0usize, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 45, 76, 77, 108, 140] {
    let mut bad_env = f900_envelope.clone();
    bad_env[byte_idx] ^= 0x01;
    // Flipping bit 0 of flags (`byte 11`) toggles fixed_outer_shape 1->0 (valid for F9 00),
    // so flip bit 1 (reserved) on byte 11 to test reserved-flag rejection!
    if byte_idx == 11 {
      bad_env[byte_idx] ^= 0x03;
    }
    assert!(
      prover.verify_v7_f900_envelope(&claims_bytes, &bad_env).is_err(),
      "header tamper at byte {byte_idx} was NOT rejected"
    );
    assert!(
      verify_v7_f900_envelope_from_vk_bytes(
        prover.vk_bytes(),
        &claims_bytes,
        &bad_env
      )
      .is_err(),
      "standalone header tamper at byte {byte_idx} was NOT rejected"
    );
  }

  // (b) VK 1-bit flips (header, vk_digest_64, params, circuit body, preprocessed commit root).
  let vk_len = prover.vk_bytes().len();
  for &byte_idx in &[0usize, 2, 4, 6, 40, 70, vk_len / 2, vk_len - 10, vk_len - 1] {
    let mut bad_vk = prover.vk_bytes().to_vec();
    bad_vk[byte_idx] ^= 0x01;
    assert!(
      verify_v7_pinned_from_vk_bytes(&bad_vk, &claims_bytes, &proof_bytes, true)
        .is_err(),
      "VK tamper at byte {byte_idx} was NOT rejected"
    );
    assert!(
      verify_v7_f900_envelope_from_vk_bytes(&bad_vk, &claims_bytes, &f900_envelope)
        .is_err(),
      "VK envelope tamper at byte {byte_idx} was NOT rejected"
    );
  }

  // (c) Claims 1-bit flips + trailing byte.
  for &byte_idx in &[0usize, 8, 16, 24, claims_bytes.len() - 8] {
    let mut bad_claims = claims_bytes.clone();
    bad_claims[byte_idx] ^= 0x01;
    assert!(
      prover.verify_v7_pinned(&bad_claims, &proof_bytes).is_err(),
      "claims tamper at byte {byte_idx} was NOT rejected"
    );
    assert!(
      prover.verify_v7_f900_envelope(&bad_claims, &f900_envelope).is_err(),
      "claims envelope tamper at byte {byte_idx} was NOT rejected"
    );
  }
  let mut claims_trailing = claims_bytes.clone();
  claims_trailing.push(0);
  assert!(prover.verify_v7_pinned(&claims_trailing, &proof_bytes).is_err());

  // (d) Proof body 1-bit flips + truncation + trailing byte (BOTH verifiers must REJECT!).
  let plen = proof_bytes.len();
  for &byte_idx in &[0usize, 16, plen / 4, plen / 2, (3 * plen) / 4, plen - 16, plen - 1] {
    let mut bad_proof = proof_bytes.clone();
    bad_proof[byte_idx] ^= 0x01;
    assert!(
      prover.verify_v7_pinned(&claims_bytes, &bad_proof).is_err(),
      "proof body tamper at byte {byte_idx} was NOT rejected by Tiling2V7Prover"
    );
    let whir_ok = decode_v7_pinned_batch_proof(&bad_proof)
      .and_then(|pb| verify_v7_batch_ref(&decoded_whir_vk, &pb))
      .is_ok();
    assert!(
      !whir_ok,
      "proof body tamper at byte {byte_idx} was NOT rejected by whir_prover::verify_v7_batch_ref"
    );
    let mut bad_env = f900_envelope.clone();
    bad_env[V7_HEADER_LEN + byte_idx] ^= 0x01;
    assert!(
      prover.verify_v7_f900_envelope(&claims_bytes, &bad_env).is_err(),
      "envelope body tamper at byte {byte_idx} was NOT rejected"
    );
  }
  assert!(prover.verify_v7_pinned(&claims_bytes, &proof_bytes[..plen - 1]).is_err());
  let mut proof_trailing = proof_bytes.clone();
  proof_trailing.push(0);
  assert!(prover.verify_v7_pinned(&claims_bytes, &proof_trailing).is_err());
}

#[test]
fn option_b_prepacked_and_dropping_key_and_option_c_single_circuit_parity() {
  // Fast below-floor parameters (`q=8, qpow=0, lb=4, mla=4, lfp=8`) to exercise
  // multiple structural paths quickly:
  //   (1) Option B `A1d` with `PrePacked` witness + `prove_v7_pinned_dropping_key`
  //       + double wide-unit call (`call_gfn_twice = true`).
  //   (2) Option C `SingleCircuit` (1 circuit, `W=20`, `2^9` rows).
  let fast_params = V7Parameters {
    log_blowup: 4,
    num_queries: 8,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
    max_log_arity: 4,
    log_final_poly_len: 8,
  };
  let cfg = Tiling2V7Config {
    enforce_cdhz25_floor: false,
    ..Tiling2V7Config::new(fast_params)
  };

  // (1) Option B `A1d` (`2` narrow shards, `1` wide unit with 2 active calls, compact map & ROM).
  let (layout_json, fixed_bin, tables_bin) =
    build_option_b_a1d_fixture(2, 256, 512, 512, true);
  let mut prover = Tiling2V7Prover::prepare_from_bytes(
    &layout_json,
    &fixed_bin,
    Some(&tables_bin),
    cfg.clone(),
  )
  .expect("prepare Option B fast");

  let (program, artifact) = build_hop25_test_program(true);
  let plan = TracePlan::new(&program, artifact).expect("plan");
  let public_args: Vec<Val> = (0..16u64).map(|i| Val::from_u64(i + 1)).collect();
  let record = program.execute(ENTRY_NAME, public_args.clone()).expect("exec");
  let trace = plan
    .generate(&record, ENTRY_NAME, &public_args, false)
    .expect("generate");
  let mut wide_claim = vec![Val::ONE, Val::ZERO];
  wide_claim.extend_from_slice(&public_args);

  // Pack first, drop `trace`, then prove via `PrePacked` + `prove_v7_pinned_dropping_key`.
  let (traces, narrow_claims) =
    prover.pack_witness(&plan, &record, &trace, &wide_claim).expect("pack");
  drop(trace);
  assert_eq!(traces.len(), 5);
  assert_eq!(
    narrow_claims,
    prover.claim_shape().unwrap().encode_claims(&public_args).unwrap()
  );

  let (proof_bytes, claims_bytes, env_bytes) = prover
    .prove_v7_pinned_dropping_key(
      Tiling2V7Witness::PrePacked { traces },
      &public_args,
      None,
    )
    .expect("prove dropping key");
  // Below-floor params must NOT mint an invalid F9 00 envelope, and
  // `prove_v7_pinned_dropping_key` must clear `keep_prover_key = false` (P2-1).
  assert!(env_bytes.is_empty());
  assert!(!prover.config().keep_prover_key);
  prover.verify_v7_pinned(&claims_bytes, &proof_bytes).expect("verify Option B");
  verify_v7_pinned_from_vk_bytes(prover.vk_bytes(), &claims_bytes, &proof_bytes, false)
    .expect("standalone verify Option B");

  // Both `pack_witness` and a second prove after key/tables were dropped must fail closed.
  let fresh_trace =
    plan.generate(&record, ENTRY_NAME, &public_args, false).unwrap();
  assert!(
    prover
      .pack_witness(&plan, &record, &fresh_trace, &wide_claim)
      .unwrap_err()
      .contains("released")
  );
  assert!(
    prover
      .prove_v7_pinned(
        Tiling2V7Witness::PrePacked { traces: vec![] },
        &public_args,
        None
      )
      .is_err()
  );

  // (2) Option C `SingleCircuit` (`1` circuit, `W = 20`, `512` rows).
  let (sc_layout_json, sc_fixed_bin) = build_option_c_single_circuit_fixture(512);
  let sc_prover =
    Tiling2V7Prover::prepare_from_bytes(&sc_layout_json, &sc_fixed_bin, None, cfg)
      .expect("prepare Option C SingleCircuit");
  assert!(sc_prover.layout().is_single_circuit());
  let sc_stats = sc_prover.check_hop3_ram_layout().expect("Option C fits Hop3");
  assert_eq!(sc_stats.n_circ, 1);

  let mut main_vals = Val::zero_vec(512 * 20);
  main_vals[0] = Val::ONE; // mult = 1 on row 0
  for (i, &w) in public_args.iter().enumerate() {
    main_vals[1 + i] = w;
  }
  let sc_trace = multi_stark::p3_matrix::dense::RowMajorMatrix::new(main_vals, 20);
  let (sc_proof, sc_claims, _) = sc_prover
    .prove_v7_pinned(
      Tiling2V7Witness::PrePacked { traces: vec![sc_trace] },
      &public_args,
      None,
    )
    .expect("prove Option C SingleCircuit");
  sc_prover
    .verify_v7_pinned(&sc_claims, &sc_proof)
    .expect("verify Option C SingleCircuit");
  let sc_whir_vk =
    decode_v7_key_bytes(sc_prover.vk_bytes(), false).expect("whir decode SC VK");
  let sc_whir_pb =
    decode_v7_pinned_batch_proof(&sc_proof).expect("whir decode SC proof");
  verify_v7_batch_ref(&sc_whir_vk, &sc_whir_pb)
    .expect("whir_prover verify_v7_batch_ref Option C ACCEPT");
}

#[test]
fn fail_closed_security_guards_and_hop3_ram_caps() {
  let (layout_json, fixed_bin, tables_bin) =
    build_option_b_a1d_fixture(1, 256, 512, 512, false);

  // 1. Reject legacy binary mla=1, sub-floor q=141, sub-floor qpow=27, nonzero cpow=1.
  for bad_params in [
    V7Parameters { max_log_arity: 1, log_final_poly_len: 0, ..TILING2_V7_DEFAULT_PARAMS },
    V7Parameters { num_queries: 141, ..TILING2_V7_DEFAULT_PARAMS },
    V7Parameters { query_proof_of_work_bits: 27, ..TILING2_V7_DEFAULT_PARAMS },
    V7Parameters { commit_proof_of_work_bits: 1, ..TILING2_V7_DEFAULT_PARAMS },
  ] {
    let layout = Tiling2Layout::parse(&layout_json).unwrap();
    assert!(
      Tiling2V7Prover::prepare(layout, &fixed_bin, Some(&tables_bin), bad_params)
        .is_err(),
      "expected rejection for sub-floor/retired params {bad_params:?}"
    );
  }

  // 2. Reject negative CUDA device and GPU device on CPU-only build.
  let layout = Tiling2Layout::parse(&layout_json).unwrap();
  assert!(
    Tiling2V7Prover::prepare_on_device(
      layout,
      &fixed_bin,
      Some(&tables_bin),
      TILING2_V7_DEFAULT_PARAMS,
      Some(-1),
    )
    .is_err()
  );
  if !cfg!(feature = "cuda") {
    let layout = Tiling2Layout::parse(&layout_json).unwrap();
    let err = Tiling2V7Prover::prepare_on_device(
      layout,
      &fixed_bin,
      Some(&tables_bin),
      TILING2_V7_DEFAULT_PARAMS,
      Some(0),
    )
    .err()
    .expect("CPU build must reject GPU device");
    assert!(err.contains("CPU-only"), "unexpected error: {err}");
  }

  // 3. Verifier-only (`keep_prover_key = false`) cannot prove, and rejects retired v6/F8/F9 02 headers.
  let verifier_only = Tiling2V7Prover::prepare_from_bytes(
    &layout_json,
    &fixed_bin,
    Some(&tables_bin),
    Tiling2V7Config {
      keep_prover_key: false,
      ..Tiling2V7Config::new(TILING2_V7_DEFAULT_PARAMS)
    },
  )
  .expect("verifier-only prepare");
  let dummy_claims = encode_v7_claims_bytes(&[vec![Val::ONE; 20]]);
  assert!(
    verifier_only
      .prove_v7_pinned(
        Tiling2V7Witness::PrePacked { traces: vec![] },
        &[Val::ZERO; 16],
        None
      )
      .is_err()
  );
  for retired in [
    b"IXSTARK6\0payload".as_slice(),
    b"IXAIUR2\0payload".as_slice(),
    b"IXAGGR2\0payload".as_slice(),
    &[0xF8, 0x00, 0x00, 0x06, 0x05],
  ] {
    assert!(verifier_only.verify_v7_f900_envelope(&dummy_claims, retired).is_err());
  }
  let zk_hdr = V7EnvelopeHeader {
    zk: true,
    ext_degree: 5,
    params: TILING2_V7_DEFAULT_PARAMS,
    fixed_outer_shape: true,
    salt_bytes: 64,
    shrinker_vk_digest_64: verifier_only.vk_digest_64(),
    claim_digest_64: [0u8; 64],
  }
  .to_bytes()
  .unwrap();
  assert!(verifier_only.verify_v7_f900_envelope(&dummy_claims, &zk_hdr).is_err());

  // 4. `Tiling2V7VkStats::check_hop3_ram_layout` catches exceeded Hop3 caps.
  let mut overflow_stats = verifier_only.vk_stats().expect("vk_stats");
  overflow_stats.n_circ = HOP3_MAX_CIRC + 1;
  let err = overflow_stats.check_hop3_ram_layout().unwrap_err();
  assert!(err.contains("n_circ"), "unexpected error: {err}");
  assert!(!overflow_stats.fits_hop3_ram_layout());
}

#[test]
fn v7_claim_digest_64_framing_kats_and_whir_parity() {
  use whir_prover::field_ext5::Val as WhirVal;

  let to_hex = |bs: &[u8; 64]| -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(128);
    for &b in bs {
      out.push(HEX[(b >> 4) as usize] as char);
      out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
  };

  let c_12_3 = vec![
    vec![Val::from_u64(1), Val::from_u64(2)],
    vec![Val::from_u64(3)],
  ];
  let c_1_23 = vec![
    vec![Val::from_u64(1)],
    vec![Val::from_u64(2), Val::from_u64(3)],
  ];
  let c_123 = vec![vec![Val::from_u64(1), Val::from_u64(2), Val::from_u64(3)]];

  let d_12_3 = v7_claim_digest_64(&c_12_3);
  let d_1_23 = v7_claim_digest_64(&c_1_23);
  let d_123 = v7_claim_digest_64(&c_123);

  assert_eq!(
    to_hex(&d_12_3),
    "9c27d5570463fa99eb3090525c72b09fb5d706d57d2adc6ee8965cebaa47cd4d\
     8abc4ca019b44b899c491e3efcba33bc5a19863a369376b9d4f7822aef4ab275"
  );
  assert_eq!(
    to_hex(&d_1_23),
    "acba5c4b33242babc1015f7f212dc17a7c3cd5285d8bb3cbda85d26e319c75cf\
     39e56d548d663e466b9135e3db50b2997fa211d33a9acde8072763f003c4c211"
  );

  // Splice and empty-row boundary separation.
  assert_ne!(d_12_3, d_1_23);
  assert_ne!(d_12_3, d_123);
  assert_ne!(d_1_23, d_123);
  assert_ne!(v7_claim_digest_64(&[]), v7_claim_digest_64(&[vec![]]));

  // Exact byte-for-byte parity with `whir_prover` framed claim helpers.
  let w_12_3 = vec![
    vec![WhirVal::from_u64(1), WhirVal::from_u64(2)],
    vec![WhirVal::from_u64(3)],
  ];
  let w_1_23 = vec![
    vec![WhirVal::from_u64(1)],
    vec![WhirVal::from_u64(2), WhirVal::from_u64(3)],
  ];
  let w_row_123 = [
    WhirVal::from_u64(1),
    WhirVal::from_u64(2),
    WhirVal::from_u64(3),
  ];
  assert_eq!(
    encode_v7_claims_bytes(&c_12_3),
    whir_prover::encode_v7_claims_bytes(&w_12_3)
  );
  assert_eq!(
    d_12_3,
    digest64_to_bytes(&whir_prover::v7_claim_digest_64_from_claims(&w_12_3))
  );
  assert_eq!(
    d_1_23,
    digest64_to_bytes(&whir_prover::v7_claim_digest_64_from_claims(&w_1_23))
  );
  assert_eq!(
    d_123,
    digest64_to_bytes(&whir_prover::v7_claim_digest_64_from_row(&w_row_123))
  );
  assert_eq!(
    stark_shrinker::v7::hash_publics_v7(&c_123[0]),
    d_123
  );

  // Domain separation from `Blake2bDomain::V7VerifyingKey`.
  let framed = encode_v7_claims_bytes(&c_12_3);
  assert_eq!(d_12_3, Blake2bDomain::V7Claim.hash_bytes(&framed));
  assert_ne!(d_12_3, Blake2bDomain::V7VerifyingKey.hash_bytes(&framed));
}
