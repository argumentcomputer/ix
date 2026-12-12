//! Emission from the grouped fixture shared with `aiur`'s own tests.
#![cfg(feature = "emit")]
use aiur_tracegen::cuda::{Selection, emit};

use aiur::trace::TraceArtifact;

const FIXTURE: &str =
  concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/grouping.ixa");

fn fixture() -> (aiur::Program, TraceArtifact) {
  let (package, _) =
    aiur::artifact::Package::load(std::path::Path::new(FIXTURE)).unwrap();
  package.traced().unwrap()
}

fn describe(
  (program, trace): (aiur::Program, TraceArtifact),
) -> aiur_tracegen::Described {
  aiur_tracegen::describe(&program.check().unwrap(), trace).unwrap()
}

#[test]
fn emits_supported_circuits_and_explains_the_rest() {
  let artifact = describe(fixture());
  let emitted = emit(&artifact, &Selection::All, "fixture").unwrap();
  assert!(emitted.skipped.is_empty(), "{:?}", emitted.skipped);
  // The memory circuit's stores and loads read ROM slots after its callees.
  let memory = emitted
    .circuits
    .iter()
    .find(|c| c.name == "arithmetic_and_memory")
    .unwrap();
  assert!(!memory.roms.is_empty());
  assert!(memory.source.contains("callees[slots.v[ROMS + 0u]]"));
  assert!(memory.source.contains(&format!(
    "callee_count != {}u",
    memory.callees.len() + memory.roms.len()
  )));
  for circuit in &emitted.circuits {
    assert!(circuit.symbol.starts_with("aiur_tracegen_fixture_"));
    assert!(
      circuit.source.contains(&format!("extern \"C\" int {}(", circuit.symbol))
    );
  }
  // Emission is deterministic, so cached objects are reused.
  let again = emit(&artifact, &Selection::All, "fixture").unwrap();
  assert_eq!(again.circuits, emitted.circuits);
  assert!(
    emit(&artifact, &Selection::Named(vec!["missing".into()]), "fixture")
      .is_err()
  );
  let named = Selection::Named(vec![emitted.circuits[0].name.clone()]);
  assert_eq!(emit(&artifact, &named, "fixture").unwrap().circuits.len(), 1);
  assert!(emit(&artifact, &Selection::All, "not an identifier").is_err());
}

#[test]
fn fingerprint_covers_plans_and_placement() {
  let original = describe(fixture());
  let (program, mut trace) = fixture();
  trace.groups.clear();
  assert_ne!(original.fingerprint, describe((program, trace)).fingerprint);
  let (program, mut trace) = fixture();
  trace.functions[1].writes.reverse();
  assert_ne!(original.fingerprint, describe((program, trace)).fingerprint);
  assert_eq!(original.fingerprint, describe(fixture()).fingerprint);
}

#[test]
fn sources_carry_the_preamble_and_fingerprint() {
  let described = describe(fixture());
  let files =
    aiur_tracegen::bundle::sources(&described, "fixture", "// Header.\n")
      .unwrap();
  let emitted = emit(&described, &Selection::All, "fixture").unwrap();
  assert_eq!(files.len(), emitted.circuits.len() + 1);
  let fingerprint =
    format!("// Population fingerprint {}", described.fingerprint);
  for (name, contents) in &files {
    assert!(contents.starts_with("// Header.\n"), "{name}");
    assert!(contents.lines().nth(1).unwrap().starts_with(&fingerprint));
  }
  let (_, binding) = files.last().unwrap();
  assert!(binding.contains("pub static BUNDLE"));
  for circuit in &emitted.circuits {
    assert!(binding.contains(&circuit.symbol));
  }
  assert!(
    aiur_tracegen::bundle::sources(&described, "fixture", "not a comment\n")
      .is_err()
  );
}

fn depth_fixture() -> aiur_tracegen::Described {
  let path =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/depth.ixa");
  let (package, _) =
    aiur::artifact::Package::load(std::path::Path::new(path)).unwrap();
  let (program, trace) = package.traced().unwrap();
  let mut program = program.check().unwrap();
  program.track_depth(&trace).unwrap();
  aiur_tracegen::describe(&program, trace).unwrap()
}

#[test]
fn depth_circuits_compile_with_their_depth_sections() {
  use aiur::trace::describe::DepthSlotKind;
  let described = depth_fixture();
  let d = &described.description;
  let emitted = emit(&described, &Selection::All, "depth").unwrap();
  assert!(
    !emitted.skipped.iter().any(|(_, r)| r.contains("depth")),
    "{:?}",
    emitted.skipped
  );
  let kinds: Vec<&DepthSlotKind> = d
    .circuits
    .iter()
    .flat_map(|c| &c.members)
    .flat_map(|m| &m.depth.slots)
    .map(|s| &s.kind)
    .collect();
  assert!(kinds.iter().any(|k| matches!(k, DepthSlotKind::Exact)));
  assert!(kinds.iter().any(|k| matches!(k, DepthSlotKind::External { .. })));
  assert!(
    kinds
      .iter()
      .any(|k| matches!(k, DepthSlotKind::Gap { limbs } if limbs.len() == 2))
  );
  for circuit in &d.circuits {
    let depth = circuit.members.iter().any(|m| !m.depth.is_empty());
    let Some(unit) = emitted.circuits.iter().find(|c| c.name == circuit.name)
    else {
      assert!(!depth, "{} was not compiled", circuit.name);
      continue;
    };
    for member in &circuit.members {
      let depth = &member.depth;
      if let Some(column) = depth.column {
        assert!(unit.source.contains(&format!("row[{column}] = depth;")));
      }
      for slot in &depth.slots {
        for callee in &slot.callees {
          assert!(unit.callees.contains(callee), "{}", circuit.name);
        }
        match &slot.kind {
          DepthSlotKind::Exact => {
            assert!(unit.source.contains("height + 1 != depth"));
          },
          DepthSlotKind::External { column } => {
            assert!(unit.source.contains(&format!("row[{column}] = height;")));
          },
          DepthSlotKind::Gap { limbs } => {
            for limb in limbs {
              assert!(unit.source.contains(&format!(
                "row[{}] = rest & 0x{:x}ull;",
                limb.column,
                (1u64 << limb.width) - 1
              )));
            }
          },
        }
      }
    }
  }
  let fib = Selection::Named(vec!["Depth::fib".into()]);
  assert_eq!(emit(&described, &fib, "depth").unwrap().circuits.len(), 1);
}

#[test]
fn fingerprint_covers_depth_sections() {
  let original = depth_fixture();
  let mut changed = original.description.clone();
  let member = changed
    .circuits
    .iter_mut()
    .flat_map(|c| &mut c.members)
    .find(|m| !m.depth.slots.is_empty())
    .unwrap();
  member.depth.slots.reverse();
  member.depth.slots.pop();
  assert_ne!(
    aiur::trace::describe::compiled_fingerprint(&changed),
    original.fingerprint
  );
}

#[test]
fn arena_read_circuits_compile_with_device_arenas() {
  use serde_json::json;
  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;
  let f = || json!({"kind":"field"});
  let pair = || json!({"kind":"tuple","items":[f(),f()]});
  let program: aiur::Program = serde_json::from_value(json!({
    "version": 1,
    "modulus": GOLDILOCKS,
    "enums": [],
    "maps": [],
    "tables": [],
    "functions": [{
      "name": "root",
      "params": [f(), f()],
      "result": f(),
      "registers": 6,
      "code": [
        {"op":"hint","channel":"ixvm.io.read","type":f(),"key_type":pair(),"key":[0,1],"dest":[2]},
        {"op":"hint","channel":"ixvm.io.read2","type":pair(),"key_type":pair(),"key":[0,1],"dest":[3,4]},
        {"op":"literal","dest":5,"value":0},
        {"op":"ret","value":[5]}
      ]
    }],
    "entries": [{"name":"root","function":0,"inputs":[f(),f()],"output":f()}]
  }))
  .unwrap();
  let writes: Vec<_> = (0..6)
    .map(|i| json!({"column": i, "source": i, "guard": {"const": 1}}))
    .collect();
  let artifact: TraceArtifact = serde_json::from_value(json!({
    "version": 3,
    "modulus": GOLDILOCKS,
    "functions": [{
      "name": "root",
      "chip": "root",
      "witnesses": 6,
      "inputs": [0, 1],
      "output": [5],
      "steps": [
        {
          "guard": {"const": 1},
          "action": {
            "op": "hint",
            "channel": "ixvm.io.read",
            "instruction": 0,
            "type": f(),
            "key_type": pair(),
            "key": [{"var": 0}, {"var": 1}],
            "dest": [2]
          }
        },
        {
          "guard": {"const": 1},
          "action": {
            "op": "hint",
            "channel": "ixvm.io.read2",
            "instruction": 1,
            "type": pair(),
            "key_type": pair(),
            "key": [{"var": 0}, {"var": 1}],
            "dest": [3, 4]
          }
        }
      ],
      "writes": writes
    }],
    "chips": [{
      "name": "root",
      "width": 7,
      "activation": 6,
      "inputs": [0, 1],
      "output": [{"var": 5}],
      "constraints": [{"mul": [{"var": 6}, {"sub": [{"const": 1}, {"var": 6}]}]}],
      "sends": [],
      "memory": []
    }]
  }))
  .unwrap();
  let described = describe((program, artifact));
  let emitted = emit(&described, &Selection::All, "arena").unwrap();
  assert!(emitted.skipped.is_empty(), "{:?}", emitted.skipped);
  assert_eq!(emitted.circuits.len(), 1);
  let src = &emitted.circuits[0].source;
  assert!(src.contains("struct AiurArena {"), "{src}");
  assert!(src.contains("const AiurArena* arenas"), "{src}");
  assert!(src.contains("uint64_t arena_count"), "{src}");
  assert!(src.contains("arenas.arenas[channel]"), "{src}");
  assert!(src.contains("1ull > arena->len - offset"), "{src}");
  assert!(src.contains("2ull > arena->len - offset"), "{src}");
  assert!(src.contains("arena->words[offset + 1u]"), "{src}");
  assert!(src.contains("arena->bytes[offset + 1u]"), "{src}");
  assert!(src.contains("ERROR_HINT_DOMAIN"), "{src}");
  let files =
    aiur_tracegen::bundle::sources(&described, "arena", "// Arena test.\n")
      .unwrap();
  let (_, binding) = files.last().unwrap();
  assert!(
    binding.contains("arenas: *const ::core::ffi::c_void, arena_count: u64"),
    "{binding}"
  );
}

#[test]
fn vectorized_circuits_emit_lane_loops_and_validate_shapes() {
  use aiur::trace::VectorizedChip;
  let path =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../aiur/tests/fixtures/depth.ixa");
  let (package, _) =
    aiur::artifact::Package::load(std::path::Path::new(path)).unwrap();
  let (program, scalar_trace) = package.traced().unwrap();
  let mut program = program.check().unwrap();
  program.track_depth(&scalar_trace).unwrap();
  let scalar = aiur_tracegen::describe(&program, scalar_trace.clone()).unwrap();

  let mut vec_trace = scalar_trace;
  vec_trace.version = 4;
  vec_trace.vectorized = vec![
    VectorizedChip { chip: "Depth::fib".into(), lanes: 4 },
    VectorizedChip { chip: "Depth::even".into(), lanes: 2 },
    VectorizedChip { chip: "Depth::odd".into(), lanes: 2 },
  ];
  let described = aiur_tracegen::describe(&program, vec_trace).unwrap();
  assert_ne!(described.fingerprint, scalar.fingerprint);

  let lanes_of = |name: &str| {
    described
      .description
      .circuits
      .iter()
      .find(|c| c.name == name)
      .unwrap()
      .lanes
  };
  assert_eq!(lanes_of("Depth::fib"), 4);
  assert_eq!(lanes_of("Depth::even"), 2);
  assert_eq!(lanes_of("Depth::odd"), 2);
  assert_eq!(lanes_of("Depth::run"), 1);

  let emitted = emit(&described, &Selection::All, "vecdepth").unwrap();
  assert!(emitted.skipped.is_empty(), "{:?}", emitted.skipped);

  let fib_desc = described
    .description
    .circuits
    .iter()
    .find(|c| c.name == "Depth::fib")
    .unwrap();
  let fib_lane_width = fib_desc.width / 4 - 1;
  let fib_mult_base = 4 * fib_lane_width;
  let fib =
    emitted.circuits.iter().find(|c| c.name == "Depth::fib").unwrap();
  assert!(fib.source.contains("uint32_t lanes;"), "{}", fib.source);
  assert!(
    fib.source.contains("const uint64_t logical_base = phys_index * 4ull;"),
    "{}",
    fib.source
  );
  assert!(
    fib.source.contains("for (uint32_t lane = 0; lane < 4u; ++lane)"),
    "{}",
    fib.source
  );
  assert!(
    fib.source.contains(&format!(
      "uint64_t* lane_row = row + uint64_t(lane) * {fib_lane_width}ull;"
    )),
    "{}",
    fib.source
  );
  assert!(
    fib.source.contains(&format!(
      "uint64_t* lane_mult = row + {fib_mult_base}ull + uint64_t(lane);"
    )),
    "{}",
    fib.source
  );
  assert!(
    fib.source.contains("(circuit->lanes > 1u ? circuit->lanes : 1u) != 4u"),
    "{}",
    fib.source
  );
  assert!(
    fib.source.contains("*multiplicity = f.multiplicities[query];"),
    "{}",
    fib.source
  );

  // Invalid lane count / width / out-of-lane placements are rejected.
  let fib_idx = described
    .description
    .circuits
    .iter()
    .position(|c| c.name == "Depth::fib")
    .unwrap();

  let clone_described = || aiur_tracegen::Described {
    program: described.program.clone(),
    description: described.description.clone(),
    fingerprint: described.fingerprint.clone(),
  };

  let mut zero_lanes = clone_described();
  zero_lanes.description.circuits[fib_idx].lanes = 0;
  let err = emit(
    &zero_lanes,
    &Selection::Named(vec!["Depth::fib".into()]),
    "bad",
  )
  .unwrap_err();
  assert!(err.contains("invalid lane count"), "{err}");

  let mut indivisible = clone_described();
  indivisible.description.circuits[fib_idx].width += 1;
  let err = emit(
    &indivisible,
    &Selection::Named(vec!["Depth::fib".into()]),
    "bad",
  )
  .unwrap_err();
  assert!(err.contains("incompatible with lane count"), "{err}");

  let mut out_of_lane = clone_described();
  out_of_lane.description.circuits[fib_idx].members[0].selector =
    fib_lane_width;
  let err = emit(
    &out_of_lane,
    &Selection::Named(vec!["Depth::fib".into()]),
    "bad",
  )
  .unwrap_err();
  assert!(err.contains("placement outside the circuit"), "{err}");
}
