//! CPU-only host advice and wrapper support for the ordinary Aiur recursive
//! STARK verifier (`Protocol v6`, and feeding Endpoint 1 `v6` / `v6-zk`
//! shrinking via [`compress_wrap`]).
//!
//! Source and compilation live in the independent `MultiStark` Lean package;
//! there are no generated Rust kernels. By default this crate links neither
//! CUDA (`cuda` is an opt-in feature only) nor `ix-prover`, preserving
//! standalone CPU-only verifier isolation (enforced by
//! `Scripts/CheckVerifierLinkage.lean`).
pub mod aggregation;
pub mod compress_wrap;
pub mod v7;

use aiur::{
  bytecode::{CheckedProgram, Type},
  field::FieldBackend,
  hints::{HintChannels, PreparedHints},
  library::{
    advice::{Advice, Entry, Payload},
    io::{StreamAdvice, Streams},
  },
  maps::MapOverrides,
};

/// Prepare a recursive invocation from the JSON interchange format, binding
/// it as compact [`Advice`].
pub fn prepare<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
) -> Result<PreparedHints<'a, B>, String> {
  prepare_advice(program, &Advice::from_streams(program.field(), streams)?)
}

/// Bind recursive verifier advice. The hints share the advice payload;
/// dropping `advice` afterwards releases only its stream metadata.
pub fn prepare_advice<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams(program, advice)
}

/// Reference binding through field-element arenas decoded from JSON.
pub fn prepare_reference<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams(program, &streams.prepare(program.field())?)
}

fn bind_streams<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  arenas: &impl StreamAdvice<B>,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams_with(program, arenas, |channels, field| {
    channels.insert_fixed::<1, 1>(
      "goldilocks.inverse",
      Type::Field,
      Type::Field,
      move |[x]| Ok([field.inverse(x).unwrap_or_else(|| field.zero())]),
    )
  })
}

/// Bind a Goldilocks verifier compiled over a wide ambient field. Arithmetic
/// advice uses the Goldilocks modulus, independently of the ambient inverse.
pub fn prepare_compress_gl<'a, B: FieldBackend<Word = aiur::FieldWord>>(
  program: &'a CheckedProgram<B>,
  streams: &Streams,
) -> Result<PreparedHints<'a, B>, String> {
  prepare_compress_gl_advice(
    program,
    &Advice::from_streams(program.field(), streams)?,
  )
}

pub fn prepare_compress_gl_advice<
  'a,
  B: FieldBackend<Word = aiur::FieldWord>,
>(
  program: &'a CheckedProgram<B>,
  advice: &Advice<B>,
) -> Result<PreparedHints<'a, B>, String> {
  bind_streams_with(program, advice, aiur::library::goldilocks::register)
}

fn bind_streams_with<'a, B: FieldBackend>(
  program: &'a CheckedProgram<B>,
  arenas: &impl StreamAdvice<B>,
  register_field: impl FnOnce(
    &mut HintChannels<B::Element>,
    B,
  ) -> Result<(), String>,
) -> Result<PreparedHints<'a, B>, String> {
  let field = program.field();
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field)?;
  aiur::library::u64::register(&mut channels, field)?;
  aiur::library::goldilocks::register_ext5(&mut channels, field)?;
  aiur::library::ixcc::register(&mut channels, field)?;
  register_field(&mut channels, field)?;
  arenas.register_read::<1>("stark.io.read1", false, &mut channels)?;
  arenas.register_read::<8>("stark.io.read8", false, &mut channels)?;
  arenas.register_read::<64>("stark.io.read64", false, &mut channels)?;
  let mut data = arenas.metadata(
    "stark.io.info",
    &Type::Tuple { items: vec![Type::Field; 2] },
    None,
    |_, key| key.len() == 1,
    false,
  )?;
  data.extend(arenas.metadata(
    "stark.io.address",
    &Type::Tuple {
      items: vec![Type::Field, Type::Tuple { items: vec![Type::Field; 64] }],
    },
    None,
    |_, key| key.len() == 64,
    false,
  )?);
  // The retired v6 circuit still declares an eight-word channel. Select
  // by the program entry, never by the width supplied by the witness.
  let width = if program.entry(v7::V7_AGGR_ENTRY).is_ok() { 16 } else { 8 };
  data.extend(arenas.metadata(
    "stark.io.digest",
    &Type::Tuple { items: vec![Type::Field; width] },
    Some(4),
    |channel, key| channel == 4 && key.len() == width,
    false,
  )?);
  let prepared = program.prepare_hint_channels(&data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  prepared.with_map_overrides(&maps)
}

pub fn digest_words(bytes: &[u8]) -> Vec<u64> {
  blake3::hash(bytes)
    .as_bytes()
    .as_chunks::<4>()
    .0
    .iter()
    .map(|b| u64::from(u32::from_le_bytes(*b)))
    .collect()
}

pub fn claims_bytes(claims: &[Vec<multi_stark::types::Val>]) -> Vec<u8> {
  use multi_stark::p3_field::PrimeField64;
  let mut bytes = (claims.len() as u64).to_le_bytes().to_vec();
  for claim in claims {
    bytes.extend_from_slice(&(claim.len() as u64).to_le_bytes());
    for word in claim {
      bytes.extend_from_slice(&word.as_canonical_u64().to_le_bytes());
    }
  }
  bytes
}

pub use aiur::library::io::Invocation;

/// Recursive advice taken directly from proof, key and claims bytes, laid
/// out as [`invocation`] lays out its streams.
pub fn advice<B: FieldBackend>(
  field: B,
  key: &[u8],
  claims: &[u8],
  proof: &[u8],
) -> Result<Advice<B>, String> {
  Advice::from_entries(
    field,
    [proof, key, claims].into_iter().enumerate().map(|(channel, bytes)| {
      Entry {
        channel: channel as u64,
        key: &[0],
        payload: Payload::Bytes(bytes),
      }
    }),
  )
}

/// The proof is advice. Only the key and public claims enter the statement.
pub fn invocation(key: &[u8], claims: &[u8], proof: &[u8]) -> Invocation {
  use aiur::library::io::Stream;
  let mut args = digest_words(key);
  args.extend(digest_words(claims));
  let streams = Streams(
    [proof, key, claims]
      .iter()
      .enumerate()
      .map(|(channel, bytes)| Stream {
        channel: channel as u64,
        key: vec![0],
        values: bytes.iter().map(|&b| u64::from(b)).collect(),
      })
      .collect(),
  );
  Invocation {
    entry: "MultiStark::verify_multi_stark_proof".into(),
    args,
    streams,
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::field::NativeField;
  use multi_stark::types::Val;

  #[test]
  fn direct_advice_matches_invocation_layout() {
    let field = NativeField::<Val>::new();
    let (key, claims, proof) = ([1u8, 2, 255], [0u8; 9], [7u8; 70]);
    let direct = advice(field, &key, &claims, &proof).unwrap();
    let streams = invocation(&key, &claims, &proof).streams;
    let adapted = Advice::from_streams(field, &streams).unwrap();
    assert_eq!(direct.streams(), adapted.streams());
    assert_eq!(direct.retained_bytes(), adapted.retained_bytes());
    assert!((0..3).all(|c| direct.is_byte_channel(c)));
  }

  #[test]
  fn stark_io_digest_binds_16_word_v7_and_8_word_legacy_keys() {
    use aiur::{
      bytecode::{Entry, Function, Instruction, Program, VERSION},
      library::io::Stream,
      value::IoType,
    };
    use multi_stark::p3_field::PrimeField64;

    let build_probe =
      |entry: &str, width: usize| -> CheckedProgram<NativeField<Val>> {
        let key_ty = Type::Tuple { items: vec![Type::Field; width] };
        let pair = Type::Tuple { items: vec![Type::Field; 2] };
        Program {
          version: VERSION,
          modulus: Val::ORDER_U64,
          functions: vec![Function {
            name: "probe".into(),
            params: vec![Type::Field; width],
            result: pair.clone(),
            registers: width + 2,
            code: vec![
              Instruction::Hint {
                channel: "stark.io.digest".into(),
                key_type: key_ty,
                r#type: pair,
                key: (0..width).collect(),
                dest: vec![width, width + 1],
              },
              Instruction::Ret { value: vec![width, width + 1] },
            ],
          }],
          enums: vec![],
          tables: vec![],
          maps: vec![],
          entries: vec![Entry {
            name: entry.into(),
            function: 0,
            inputs: vec![IoType::Field; width],
            output: Some(IoType::Tuple { items: vec![IoType::Field; 2] }),
          }],
        }
        .check_field::<Val>()
        .unwrap()
      };

    let field = NativeField::<Val>::new();
    let v7_key = v7::b2m16_digest_words(b"v7-preimage").to_vec();
    let v6_key = digest_words(b"v6-preimage");
    let streams = Streams(vec![
      Stream { channel: 4, key: v7_key.clone(), values: vec![1, 2, 3, 4, 5] },
      Stream { channel: 4, key: v6_key.clone(), values: vec![9, 8] },
    ]);

    let prog16 = build_probe(v7::V7_AGGR_ENTRY, 16);
    let rec16 = prepare(&prog16, &streams)
      .unwrap()
      .execute(v7::V7_AGGR_ENTRY, field.decode(&v7_key).unwrap())
      .unwrap();
    assert_eq!(rec16.output, field.decode(&[0, 5]).unwrap());

    let prog8 = build_probe("probe", 8);
    let rec8 = prepare(&prog8, &streams)
      .unwrap()
      .execute("probe", field.decode(&v6_key).unwrap())
      .unwrap();
    assert_eq!(rec8.output, field.decode(&[5, 2]).unwrap());

    // Entry-selected width refuses mismatched hint channel lookups.
    let wrong_v7 = build_probe(v7::V7_AGGR_ENTRY, 8);
    assert!(
      prepare(&wrong_v7, &streams)
        .and_then(|h| {
          h.execute(v7::V7_AGGR_ENTRY, field.decode(&v6_key)?)
            .map_err(|e| e.to_string())
        })
        .is_err()
    );
    let wrong_v6 = build_probe("probe", 16);
    assert!(
      prepare(&wrong_v6, &streams)
        .and_then(|h| {
          h.execute("probe", field.decode(&v7_key)?).map_err(|e| e.to_string())
        })
        .is_err()
    );
  }
}
