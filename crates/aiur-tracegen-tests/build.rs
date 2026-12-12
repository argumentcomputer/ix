//! With feature `cuda`, generates the trace bundles of `aiur`'s depth,
//! grouping, memory and arena-read fixtures into
//! `$OUT_DIR/{depth,grouping,memory,arena}` and compiles them.
#[cfg(feature = "cuda")]
#[allow(unreachable_pub)]
mod arena_fixture {
  include!("src/arena_fixture.rs");
}

fn main() {
  println!("cargo:rerun-if-changed=build.rs");
  println!("cargo:rerun-if-changed=src/arena_fixture.rs");
  #[cfg(feature = "cuda")]
  {
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let build_bundle =
      |tag: &str, program: &aiur::bytecode::CheckedProgram, trace| {
        let described = aiur_tracegen::describe(program, trace)
          .expect("the fixture describes");
        let directory = out.join(tag);
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        for (name, contents) in
          aiur_tracegen::bundle::sources(&described, tag, "// Test fixture.\n")
            .expect("the fixture's bundle generates")
        {
          std::fs::write(directory.join(name), contents).unwrap();
        }
        aiur_tracegen::bundle::build(&aiur_tracegen::bundle::Config {
          tag,
          directory: &directory,
        });
      };
    for (tag, fixture, depth) in [
      ("depth", "../aiur/tests/fixtures/depth.ixa", true),
      ("grouping", "../aiur/tests/fixtures/grouping.ixa", false),
      ("memory", "../aiur/tests/fixtures/memory.ixa", false),
    ] {
      println!("cargo:rerun-if-changed={fixture}");
      let (package, _) =
        aiur::artifact::Package::load(std::path::Path::new(fixture))
          .expect("the fixture loads");
      let (program, trace) = package.traced().expect("the fixture is traced");
      let mut program = program.check().expect("the fixture checks");
      if depth {
        program.track_depth(&trace).expect("the fixture tracks depth");
      }
      if tag == "depth" {
        let mut vectorized = trace.clone();
        vectorized.version = 4;
        vectorized.vectorized = vec![
          aiur::trace::VectorizedChip { chip: "Depth::fib".into(), lanes: 4 },
          aiur::trace::VectorizedChip { chip: "Depth::even".into(), lanes: 2 },
          aiur::trace::VectorizedChip { chip: "Depth::odd".into(), lanes: 2 },
        ];
        build_bundle("depth_vectorized", &program, vectorized);
      }
      build_bundle(tag, &program, trace);
    }
    let (arena_program, arena_trace) = arena_fixture::build();
    build_bundle("arena", &arena_program, arena_trace);
  }
}
