//! Hint sites a compiled writer evaluates itself: the word providers of
//! `aiur::library::{u32, u64, ixcc}` (`ixcc.divmod`, `ixcc.divmod64`) under
//! [`aiur::trace::describe::WORD_HINT_CONTRACT`], and device advice-arena reads
//! (two-field `(channel, offset)` key with field outputs, mirroring
//! `HINT_ARENA_READ` in `crates/aiur/cuda/population.cu`). Each implementation
//! mirrors the registered host/device behavior, including its errors.
//!
//! Host-advice channels such as `ixcc.guess.*`, `ixvm.params.*`,
//! `stark.io.info`, and `kzg.io.div` depend on per-invocation witness or
//! metadata computation rather than device advice arenas, so [`WordHint::of`]
//! returns `None` for them and leaves those circuits on the runtime fallback.
use aiur::{bytecode::Type, trace::describe::HintSite};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WordHint {
  /// `u32.bytes`: the bytes of the key truncated to 32 bits.
  Bytes,
  /// `u32.sub`: the bytes of the wrapping 32-bit difference.
  Sub,
  /// `u32.add` and `u32.add3`: the bytes of the wrapping sum of `words`
  /// little-endian byte words; a key word above 255 is an error.
  Sum { words: usize },
  /// `u64.add2` and `u64.add3`: the 8 little-endian bytes of the wrapping
  /// 64-bit sum of `words` little-endian byte words (`[U8; 8]`); any key word
  /// above 255 is an error.
  Sum64 { words: usize },
  /// `goldilocks.inverse`: canonical Goldilocks multiplicative inverse
  /// (`0 -> 0`).
  GoldilocksInverse,
  /// `goldilocks.ext5_inverse`: canonical `Fp^5 = Fp[X]/(X^5 - 3)` inverse
  /// (`0 -> 0`).
  GoldilocksExt5Inverse,
  /// `u32.lt`: the bytes of `a`, `a - b` and `b`.
  Lt,
  /// `bytes_le`: the eight little-endian bytes of the key.
  BytesLe,
  /// `ixcc.divmod`: `(x / y, x % y)` on canonical field words with Lean's
  /// convention at `y = 0` (`(0, x)`).
  IxccDivMod,
  /// `ixcc.divmod64`: `(q_lo, q_hi, r_lo, r_hi)` for 64-bit words passed as
  /// little-endian byte tuples `([U8; 8], [U8; 8])` with Lean's convention at
  /// `y = 0`; any key byte above 255 is an error.
  IxccDivMod64,
  /// Advice arena read (`HINT_ARENA_READ`): reads `outputs` consecutive values
  /// of `arenas[channel]` starting at `offset` (e.g. `ixvm.io.read`).
  ArenaRead { outputs: usize },
}

fn fields(n: usize) -> Type {
  Type::Tuple { items: vec![Type::Field; n] }
}

fn is_host_only_hint(channel: &str) -> bool {
  channel.starts_with("ixcc.guess.")
    || channel.starts_with("ixvm.params.")
    || matches!(channel, "stark.io.info" | "kzg.io.div")
}

impl WordHint {
  /// The contract implementation of `site`, if it has one.
  pub(crate) fn of(site: &HintSite) -> Option<Self> {
    let bytes = fields(4);
    let pair = fields(2);
    let word8 = fields(8);
    let words = |n: usize| Type::Tuple { items: vec![fields(4); n] };
    let words64 = |n: usize| Type::Tuple { items: vec![word8.clone(); n] };
    let ext5 = fields(5);
    let (hint, key, output) = match site.channel.as_str() {
      "u32.bytes" => (Self::Bytes, Type::Field, bytes),
      "u32.sub" => (Self::Sub, pair, bytes),
      "u32.add" => (Self::Sum { words: 2 }, words(2), bytes),
      "u32.add3" => (Self::Sum { words: 3 }, words(3), bytes),
      "u32.lt" => (Self::Lt, pair, words(3)),
      "bytes_le" => (Self::BytesLe, Type::Field, word8),
      "u64.add2" => (Self::Sum64 { words: 2 }, words64(2), word8),
      "u64.add3" => (Self::Sum64 { words: 3 }, words64(3), word8),
      "goldilocks.inverse" => {
        (Self::GoldilocksInverse, Type::Field, Type::Field)
      },
      "goldilocks.ext5_inverse" => {
        (Self::GoldilocksExt5Inverse, ext5.clone(), ext5)
      },
      "ixcc.divmod" => (Self::IxccDivMod, pair.clone(), pair),
      "ixcc.divmod64" => (
        Self::IxccDivMod64,
        Type::Tuple { items: vec![word8.clone(), word8] },
        bytes,
      ),
      _ => {
        if is_host_only_hint(&site.channel) || site.key_type != pair {
          return None;
        }
        let outputs = match &site.r#type {
          Type::Field => 1,
          Type::Tuple { items } if items.iter().all(|t| *t == Type::Field) => {
            items.len()
          },
          _ => return None,
        };
        return Some(Self::ArenaRead { outputs });
      },
    };
    (site.key_type == key && site.r#type == output).then_some(hint)
  }

  pub(crate) fn key_width(self) -> usize {
    match self {
      Self::Bytes | Self::BytesLe | Self::GoldilocksInverse => 1,
      Self::Sub | Self::Lt | Self::IxccDivMod | Self::ArenaRead { .. } => 2,
      Self::GoldilocksExt5Inverse => 5,
      Self::Sum { words } => 4 * words,
      Self::Sum64 { words } => 8 * words,
      Self::IxccDivMod64 => 16,
    }
  }

  pub(crate) fn output_width(self) -> usize {
    match self {
      Self::GoldilocksInverse => 1,
      Self::GoldilocksExt5Inverse => 5,
      Self::Bytes | Self::Sub | Self::Sum { .. } | Self::IxccDivMod64 => 4,
      Self::IxccDivMod => 2,
      Self::Lt => 12,
      Self::BytesLe | Self::Sum64 { .. } => 8,
      Self::ArenaRead { outputs } => outputs,
    }
  }

  /// CUDA statements assigning `out` from `key`; an invalid key runs the
  /// statement `fail`.
  pub(crate) fn emit(
    self,
    key: &[String],
    out: &[String],
    s: &mut String,
    fail: &str,
  ) {
    use std::fmt::Write;
    let bytes = |s: &mut String, word: &str, out: &[String]| {
      for (i, o) in out.iter().enumerate() {
        let _ = writeln!(s, "{o} = (uint64_t)(({word}) >> {}) & 255u;", 8 * i);
      }
    };
    match self {
      Self::Bytes => bytes(s, &format!("(uint32_t)({})", key[0]), out),
      Self::Sub => bytes(
        s,
        &format!("(uint32_t)((uint32_t)({}) - (uint32_t)({}))", key[0], key[1]),
        out,
      ),
      Self::Sum { words } => {
        let _ = writeln!(s, "{{ uint32_t sum = 0u;");
        for w in 0..words {
          let limbs = &key[4 * w..4 * w + 4];
          let _ = writeln!(
            s,
            "if (({}) > 255u || ({}) > 255u || ({}) > 255u || ({}) > 255u) {{ {fail} }}",
            limbs[0], limbs[1], limbs[2], limbs[3]
          );
          let _ = writeln!(
            s,
            "sum += (uint32_t)({}) | ((uint32_t)({}) << 8) | ((uint32_t)({}) << 16) | ((uint32_t)({}) << 24);",
            limbs[0], limbs[1], limbs[2], limbs[3]
          );
        }
        bytes(s, "sum", out);
        s.push_str("}\n");
      },
      Self::Sum64 { words } => {
        let _ = writeln!(s, "{{ uint64_t sum = 0ull;");
        for w in 0..words {
          let limbs = &key[8 * w..8 * w + 8];
          let _ = writeln!(
            s,
            "if ((({}) | ({}) | ({}) | ({}) | ({}) | ({}) | ({}) | ({})) > 255ull) {{ {fail} }}",
            limbs[0],
            limbs[1],
            limbs[2],
            limbs[3],
            limbs[4],
            limbs[5],
            limbs[6],
            limbs[7]
          );
          let _ = writeln!(
            s,
            "sum += (uint64_t)({}) | ((uint64_t)({}) << 8) | ((uint64_t)({}) << 16) | ((uint64_t)({}) << 24) | ((uint64_t)({}) << 32) | ((uint64_t)({}) << 40) | ((uint64_t)({}) << 48) | ((uint64_t)({}) << 56);",
            limbs[0],
            limbs[1],
            limbs[2],
            limbs[3],
            limbs[4],
            limbs[5],
            limbs[6],
            limbs[7]
          );
        }
        bytes(s, "sum", out);
        s.push_str("}\n");
      },
      Self::GoldilocksInverse => {
        let _ = writeln!(
          s,
          "{{ const uint64_t x = canonicalize({});\n\
           {} = x == 0ull ? 0ull : canonicalize(goldilocks_pow(x, 0xfffffffeffffffffull));\n}}",
          key[0], out[0]
        );
      },
      Self::GoldilocksExt5Inverse => {
        // Frobenius inverse in Goldilocks^5 = Fp[X] / (X^5 - 3):
        // g_k = 3^(k*(p-1)/5) mod p; conj = a^(p+p^2+p^3+p^4); norm = a * conj in Fp.
        let _ = writeln!(
          s,
          "{{ const uint64_t a0 = canonicalize({}), a1 = canonicalize({}), a2 = canonicalize({}), a3 = canonicalize({}), a4 = canonicalize({});\n\
           constexpr uint64_t G1 = 0x0e736627a0aeb983ull;\n\
           constexpr uint64_t G2 = 0xdb8edc802dc0b266ull;\n\
           constexpr uint64_t G3 = 0x02efb5c2a6f35241ull;\n\
           constexpr uint64_t G4 = 0x130e07948a9d41d6ull;\n\
           auto mul5 = [](uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4,\n\
                          uint64_t y0, uint64_t y1, uint64_t y2, uint64_t y3, uint64_t y4,\n\
                          uint64_t& r0, uint64_t& r1, uint64_t& r2, uint64_t& r3, uint64_t& r4) {{\n\
             const uint64_t s0 = goldilocks_add(goldilocks_add(goldilocks_mul(x1, y4), goldilocks_mul(x2, y3)), goldilocks_add(goldilocks_mul(x3, y2), goldilocks_mul(x4, y1)));\n\
             r0 = goldilocks_add(goldilocks_mul(x0, y0), goldilocks_mul(3ull, s0));\n\
             const uint64_t s1 = goldilocks_add(goldilocks_add(goldilocks_mul(x2, y4), goldilocks_mul(x3, y3)), goldilocks_mul(x4, y2));\n\
             r1 = goldilocks_add(goldilocks_add(goldilocks_mul(x0, y1), goldilocks_mul(x1, y0)), goldilocks_mul(3ull, s1));\n\
             const uint64_t s2 = goldilocks_add(goldilocks_mul(x3, y4), goldilocks_mul(x4, y3));\n\
             r2 = goldilocks_add(goldilocks_add(goldilocks_add(goldilocks_mul(x0, y2), goldilocks_mul(x1, y1)), goldilocks_mul(x2, y0)), goldilocks_mul(3ull, s2));\n\
             const uint64_t s3 = goldilocks_mul(x4, y4);\n\
             r3 = goldilocks_add(goldilocks_add(goldilocks_add(goldilocks_mul(x0, y3), goldilocks_mul(x1, y2)), goldilocks_add(goldilocks_mul(x2, y1), goldilocks_mul(x3, y0))), goldilocks_mul(3ull, s3));\n\
             r4 = goldilocks_add(goldilocks_add(goldilocks_add(goldilocks_mul(x0, y4), goldilocks_mul(x1, y3)), goldilocks_add(goldilocks_mul(x2, y2), goldilocks_mul(x3, y1))), goldilocks_mul(x4, y0));\n\
           }};\n\
           const uint64_t f1_0 = a0, f1_1 = goldilocks_mul(a1, G1), f1_2 = goldilocks_mul(a2, G2), f1_3 = goldilocks_mul(a3, G3), f1_4 = goldilocks_mul(a4, G4);\n\
           const uint64_t f2_0 = a0, f2_1 = goldilocks_mul(a1, G2), f2_2 = goldilocks_mul(a2, G4), f2_3 = goldilocks_mul(a3, G1), f2_4 = goldilocks_mul(a4, G3);\n\
           uint64_t t0, t1, t2, t3, t4;\n\
           mul5(f1_0, f1_1, f1_2, f1_3, f1_4, f2_0, f2_1, f2_2, f2_3, f2_4, t0, t1, t2, t3, t4);\n\
           const uint64_t u0 = t0, u1 = goldilocks_mul(t1, G2), u2 = goldilocks_mul(t2, G4), u3 = goldilocks_mul(t3, G1), u4 = goldilocks_mul(t4, G3);\n\
           uint64_t c0, c1, c2, c3, c4;\n\
           mul5(t0, t1, t2, t3, t4, u0, u1, u2, u3, u4, c0, c1, c2, c3, c4);\n\
           const uint64_t ns = goldilocks_add(goldilocks_add(goldilocks_mul(a1, c4), goldilocks_mul(a2, c3)), goldilocks_add(goldilocks_mul(a3, c2), goldilocks_mul(a4, c1)));\n\
           const uint64_t norm = canonicalize(goldilocks_add(goldilocks_mul(a0, c0), goldilocks_mul(3ull, ns)));\n\
           const uint64_t inv_n = norm == 0ull ? 0ull : goldilocks_pow(norm, 0xfffffffeffffffffull);\n\
           {} = canonicalize(goldilocks_mul(c0, inv_n));\n\
           {} = canonicalize(goldilocks_mul(c1, inv_n));\n\
           {} = canonicalize(goldilocks_mul(c2, inv_n));\n\
           {} = canonicalize(goldilocks_mul(c3, inv_n));\n\
           {} = canonicalize(goldilocks_mul(c4, inv_n));\n}}",
          key[0], key[1], key[2], key[3], key[4],
          out[0], out[1], out[2], out[3], out[4]
        );
      },
      Self::Lt => {
        let a = format!("(uint32_t)({})", key[0]);
        let b = format!("(uint32_t)({})", key[1]);
        bytes(s, &a, &out[..4]);
        bytes(s, &format!("(uint32_t)({a} - {b})"), &out[4..8]);
        bytes(s, &b, &out[8..]);
      },
      Self::BytesLe => bytes(s, &key[0], out),
      Self::IxccDivMod => {
        let _ = writeln!(
          s,
          "{{ const uint64_t x = {}, y = {};\n\
           {} = y == 0ull ? 0ull : x / y;\n\
           {} = y == 0ull ? x : x % y;\n}}",
          key[0], key[1], out[0], out[1]
        );
      },
      Self::IxccDivMod64 => {
        let _ = writeln!(s, "{{ uint64_t x = 0ull, y = 0ull;");
        for i in 0..8 {
          let _ = writeln!(
            s,
            "if ((({}) | ({})) > 255ull) {{ {fail} }}",
            key[i],
            key[8 + i]
          );
          let _ = writeln!(
            s,
            "x |= (uint64_t)({}) << {}; y |= (uint64_t)({}) << {};",
            key[i],
            8 * i,
            key[8 + i],
            8 * i
          );
        }
        let _ = writeln!(
          s,
          "const uint64_t q = y == 0ull ? 0ull : x / y;\n\
           const uint64_t r = y == 0ull ? x : x % y;\n\
           {} = q & 0xffffffffull;\n\
           {} = q >> 32;\n\
           {} = r & 0xffffffffull;\n\
           {} = r >> 32;\n}}",
          out[0], out[1], out[2], out[3]
        );
      },
      Self::ArenaRead { outputs } => {
        let _ = writeln!(
          s,
          "{{ const uint64_t channel = {}, offset = {};\n\
           const AiurArena* arena = channel < arenas.count ? &arenas.arenas[channel] : nullptr;",
          key[0], key[1]
        );
        if outputs == 0 {
          let _ =
            writeln!(s, "if (!arena || offset > arena->len) {{ {fail} }}");
        } else {
          let _ = writeln!(
            s,
            "if (!arena || offset > arena->len || {outputs}ull > arena->len - offset) {{ {fail} }}"
          );
          s.push_str("if (arena->words) {\n");
          for (i, o) in out.iter().enumerate() {
            let _ = writeln!(s, "{o} = arena->words[offset + {i}u];");
          }
          s.push_str("} else {\n");
          for (i, o) in out.iter().enumerate() {
            let _ = writeln!(s, "{o} = uint64_t(arena->bytes[offset + {i}u]);");
          }
          s.push_str("}\n");
        }
        s.push_str("}\n");
      },
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::library::ixcc::{DIVMOD, DIVMOD64, GUESS_PREFIX};

  fn site(channel: &str, key_type: Type, output_type: Type) -> HintSite {
    HintSite {
      function: "Prog::f".into(),
      instruction: 0,
      channel: channel.into(),
      r#type: output_type,
      key_type,
    }
  }

  #[test]
  fn matches_u32_u64_and_ixcc_divmod_contracts() {
    let bytes = fields(4);
    let words = |n: usize| Type::Tuple { items: vec![bytes.clone(); n] };
    let word64 = fields(8);

    let cases = [
      ("u32.bytes", Type::Field, bytes.clone(), WordHint::Bytes, 1, 4),
      ("u32.sub", fields(2), bytes.clone(), WordHint::Sub, 2, 4),
      ("u32.add", words(2), bytes.clone(), WordHint::Sum { words: 2 }, 8, 4),
      ("u32.add3", words(3), bytes.clone(), WordHint::Sum { words: 3 }, 12, 4),
      ("u32.lt", fields(2), words(3), WordHint::Lt, 2, 12),
      ("bytes_le", Type::Field, word64.clone(), WordHint::BytesLe, 1, 8),
      (
        "u64.add2",
        Type::Tuple { items: vec![word64.clone(), word64.clone()] },
        word64.clone(),
        WordHint::Sum64 { words: 2 },
        16,
        8,
      ),
      (
        "u64.add3",
        Type::Tuple {
          items: vec![word64.clone(), word64.clone(), word64.clone()],
        },
        word64.clone(),
        WordHint::Sum64 { words: 3 },
        24,
        8,
      ),
      (
        "goldilocks.inverse",
        Type::Field,
        Type::Field,
        WordHint::GoldilocksInverse,
        1,
        1,
      ),
      (
        "goldilocks.ext5_inverse",
        fields(5),
        fields(5),
        WordHint::GoldilocksExt5Inverse,
        5,
        5,
      ),
      (DIVMOD, fields(2), fields(2), WordHint::IxccDivMod, 2, 2),
      (
        DIVMOD64,
        Type::Tuple { items: vec![word64.clone(), word64] },
        bytes.clone(),
        WordHint::IxccDivMod64,
        16,
        4,
      ),
    ];

    for (channel, key_ty, out_ty, expected, kw, ow) in cases {
      let hint = WordHint::of(&site(channel, key_ty, out_ty))
        .unwrap_or_else(|| panic!("expected contract for {channel}"));
      assert_eq!(hint, expected);
      assert_eq!(hint.key_width(), kw);
      assert_eq!(hint.output_width(), ow);
    }
  }

  #[test]
  fn rejects_mismatched_types_and_guess_channels() {
    // Mismatched signatures on ixcc.divmod / ixcc.divmod64 must be rejected.
    assert_eq!(WordHint::of(&site(DIVMOD, Type::Field, fields(2))), None);
    assert_eq!(WordHint::of(&site(DIVMOD, fields(2), fields(4))), None);
    assert_eq!(WordHint::of(&site(DIVMOD64, fields(16), fields(4))), None);
    assert_eq!(
      WordHint::of(&site(
        DIVMOD64,
        Type::Tuple { items: vec![fields(8), fields(8)] },
        fields(2),
      )),
      None
    );

    // Tier-2 guess channels are host-advice witnesses, never closed-form word hints.
    let guess_channel = format!("{GUESS_PREFIX}sort");
    assert_eq!(
      WordHint::of(&site(&guess_channel, Type::Field, Type::Field)),
      None
    );
    assert_eq!(
      WordHint::of(&site(&format!("{GUESS_PREFIX}f1"), fields(2), fields(2))),
      None
    );
  }

  #[test]
  fn ixcc_divmod_hints_match_contract_and_emit_cuda() {
    let pair = fields(2);
    let divmod_site = HintSite {
      function: "f".into(),
      instruction: 0,
      channel: "ixcc.divmod".into(),
      key_type: pair.clone(),
      r#type: pair,
    };
    let divmod = WordHint::of(&divmod_site).unwrap();
    assert_eq!(divmod, WordHint::IxccDivMod);
    assert_eq!((divmod.key_width(), divmod.output_width()), (2, 2));
    let mut code = String::new();
    divmod.emit(
      &["k0".into(), "k1".into()],
      &["o0".into(), "o1".into()],
      &mut code,
      "return;",
    );
    assert!(code.contains("y == 0ull ? 0ull : x / y"), "{code}");
    assert!(code.contains("y == 0ull ? x : x % y"), "{code}");

    let word8 = fields(8);
    let divmod64_site = HintSite {
      function: "f".into(),
      instruction: 1,
      channel: "ixcc.divmod64".into(),
      key_type: Type::Tuple { items: vec![word8.clone(), word8] },
      r#type: fields(4),
    };
    let divmod64 = WordHint::of(&divmod64_site).unwrap();
    assert_eq!(divmod64, WordHint::IxccDivMod64);
    assert_eq!((divmod64.key_width(), divmod64.output_width()), (16, 4));
    let mut code64 = String::new();
    let keys: Vec<String> = (0..16).map(|i| format!("k{i}")).collect();
    let outs: Vec<String> = (0..4).map(|i| format!("o{i}")).collect();
    divmod64.emit(&keys, &outs, &mut code64, "FAIL;");
    assert!(code64.contains("> 255ull"), "{code64}");
    assert!(code64.contains("FAIL;"), "{code64}");
    assert!(code64.contains("q & 0xffffffffull"), "{code64}");
    assert!(code64.contains("r >> 32"), "{code64}");

    // Wrong signature must be rejected.
    let bad = HintSite { r#type: fields(2), ..divmod64_site };
    assert!(WordHint::of(&bad).is_none());
  }

  #[test]
  fn arena_read_hints_match_shape_and_emit_cuda() {
    let pair = fields(2);
    let read1_site = HintSite {
      function: "IxVMIO::read_byte".into(),
      instruction: 0,
      channel: "ixvm.io.read".into(),
      key_type: pair.clone(),
      r#type: Type::Field,
    };
    let read1 = WordHint::of(&read1_site).unwrap();
    assert_eq!(read1, WordHint::ArenaRead { outputs: 1 });
    assert_eq!((read1.key_width(), read1.output_width()), (2, 1));
    let mut code1 = String::new();
    read1.emit(
      &["k0".into(), "k1".into()],
      &["o0".into()],
      &mut code1,
      "FAIL;",
    );
    assert!(code1.contains("arenas.arenas[channel]"), "{code1}");
    assert!(code1.contains("1ull > arena->len - offset"), "{code1}");
    assert!(code1.contains("arena->words[offset + 0u]"), "{code1}");
    assert!(code1.contains("arena->bytes[offset + 0u]"), "{code1}");
    assert!(code1.contains("FAIL;"), "{code1}");

    let read4_site = HintSite {
      channel: "ixvm.io.read4".into(),
      r#type: fields(4),
      ..read1_site.clone()
    };
    let read4 = WordHint::of(&read4_site).unwrap();
    assert_eq!(read4, WordHint::ArenaRead { outputs: 4 });
    assert_eq!((read4.key_width(), read4.output_width()), (2, 4));
    let mut code4 = String::new();
    let outs: Vec<String> = (0..4).map(|i| format!("o{i}")).collect();
    read4.emit(&["k0".into(), "k1".into()], &outs, &mut code4, "FAIL;");
    assert!(code4.contains("4ull > arena->len - offset"), "{code4}");
    assert!(code4.contains("offset + 3u"), "{code4}");

    let empty_site = HintSite {
      channel: "read0".into(),
      r#type: Type::Tuple { items: vec![] },
      ..read1_site.clone()
    };
    let read0 = WordHint::of(&empty_site).unwrap();
    assert_eq!(read0, WordHint::ArenaRead { outputs: 0 });
    let mut code0 = String::new();
    read0.emit(&["k0".into(), "k1".into()], &[], &mut code0, "FAIL;");
    assert!(code0.contains("!arena || offset > arena->len"), "{code0}");
    assert!(!code0.contains("arena->words"), "{code0}");

    // Non-arena key width and mismatched word-hint channels must be rejected.
    let info_site = HintSite {
      channel: "ixvm.io.info".into(),
      key_type: fields(33),
      r#type: pair.clone(),
      ..read1_site.clone()
    };
    assert!(WordHint::of(&info_site).is_none());
    let bad_divmod = HintSite {
      channel: "ixcc.divmod".into(),
      key_type: pair.clone(),
      r#type: Type::Field,
      ..read1_site.clone()
    };
    assert!(WordHint::of(&bad_divmod).is_none());
    let guess_site = HintSite {
      channel: "ixcc.guess.split".into(),
      key_type: pair.clone(),
      r#type: Type::Field,
      ..read1_site.clone()
    };
    assert!(WordHint::of(&guess_site).is_none());
    for (channel, out) in [
      ("ixvm.params.key", fields(8)),
      ("ixvm.params.span", pair.clone()),
      ("ixvm.params.tagkey", fields(64)),
      ("stark.io.info", pair.clone()),
      ("kzg.io.div", Type::Field),
    ] {
      let host_site = HintSite {
        channel: channel.into(),
        key_type: pair.clone(),
        r#type: out,
        ..read1_site.clone()
      };
      assert!(WordHint::of(&host_site).is_none(), "{channel}");
    }
  }
}
