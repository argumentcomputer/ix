//! Hint sites a compiled writer evaluates itself, under
//! [`aiur::trace::describe::WORD_HINT_CONTRACT`]: the word providers of
//! `aiur::library::u32`, `aiur::library::u64`, and `aiur::library::ixcc`
//! (`ixcc.divmod`, `ixcc.divmod64`), identified by channel and by the exact
//! key and output types they are registered with. Each implementation mirrors
//! the registered closure, including its errors.
//!
//! Host-advice channels such as `ixcc.guess.*` depend on per-invocation witness
//! computation rather than a fixed word function, so [`WordHint::of`] returns
//! `None` for them and leaves those circuits on the runtime fallback.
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
  /// `u32.lt`: the bytes of `a`, `a - b` and `b`.
  Lt,
  /// `bytes_le`: the eight little-endian bytes of the key.
  BytesLe,
  /// `ixcc.divmod`: `(x / y, x % y)` on canonical field words with Lean's
  /// convention at `y = 0` (`(0, x)`).
  Divmod,
  /// `ixcc.divmod64`: `(q_lo, q_hi, r_lo, r_hi)` for 64-bit words passed as
  /// little-endian byte tuples `([U8; 8], [U8; 8])` with Lean's convention at
  /// `y = 0`; any key byte above 255 is an error.
  Divmod64,
}

fn fields(n: usize) -> Type {
  Type::Tuple { items: vec![Type::Field; n] }
}

impl WordHint {
  /// The contract implementation of `site`, if it has one.
  pub(crate) fn of(site: &HintSite) -> Option<Self> {
    let bytes = fields(4);
    let words = |n: usize| Type::Tuple { items: vec![bytes.clone(); n] };
    let word64 = fields(8);
    let (hint, key, output) = match site.channel.as_str() {
      "u32.bytes" => (Self::Bytes, Type::Field, bytes.clone()),
      "u32.sub" => (Self::Sub, fields(2), bytes.clone()),
      "u32.add" => (Self::Sum { words: 2 }, words(2), bytes.clone()),
      "u32.add3" => (Self::Sum { words: 3 }, words(3), bytes.clone()),
      "u32.lt" => (Self::Lt, fields(2), words(3)),
      "bytes_le" => (Self::BytesLe, Type::Field, word64),
      "ixcc.divmod" => (Self::Divmod, fields(2), fields(2)),
      "ixcc.divmod64" => (
        Self::Divmod64,
        Type::Tuple { items: vec![word64.clone(), word64] },
        bytes,
      ),
      _ => return None,
    };
    (site.key_type == key && site.r#type == output).then_some(hint)
  }

  pub(crate) fn key_width(self) -> usize {
    match self {
      Self::Bytes | Self::BytesLe => 1,
      Self::Sub | Self::Lt | Self::Divmod => 2,
      Self::Sum { words } => 4 * words,
      Self::Divmod64 => 16,
    }
  }

  pub(crate) fn output_width(self) -> usize {
    match self {
      Self::Bytes | Self::Sub | Self::Sum { .. } | Self::Divmod64 => 4,
      Self::Divmod => 2,
      Self::Lt => 12,
      Self::BytesLe => 8,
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
      Self::Lt => {
        let a = format!("(uint32_t)({})", key[0]);
        let b = format!("(uint32_t)({})", key[1]);
        bytes(s, &a, &out[..4]);
        bytes(s, &format!("(uint32_t)({a} - {b})"), &out[4..8]);
        bytes(s, &b, &out[8..]);
      },
      Self::BytesLe => bytes(s, &key[0], out),
      Self::Divmod => {
        let _ = writeln!(
          s,
          "{{ const uint64_t x = ({}), y = ({});",
          key[0], key[1]
        );
        let _ = writeln!(s, "{} = (y == 0ull) ? 0ull : (x / y);", out[0]);
        let _ = writeln!(s, "{} = (y == 0ull) ? x : (x % y);", out[1]);
        s.push_str("}\n");
      },
      Self::Divmod64 => {
        s.push_str("{\n");
        for (name, slice) in [("x", &key[..8]), ("y", &key[8..16])] {
          let checks = slice
            .iter()
            .map(|k| format!("({k}) > 255u"))
            .collect::<Vec<_>>()
            .join(" || ");
          let _ = writeln!(s, "if ({checks}) {{ {fail} }}");
          let expr = slice
            .iter()
            .enumerate()
            .map(|(i, k)| format!("((uint64_t)({k}) << {})", 8 * i))
            .collect::<Vec<_>>()
            .join(" | ");
          let _ = writeln!(s, "const uint64_t {name} = {expr};");
        }
        s.push_str("const uint64_t q = (y == 0ull) ? 0ull : (x / y);\n");
        s.push_str("const uint64_t r = (y == 0ull) ? x : (x % y);\n");
        let _ = writeln!(s, "{} = q & 0xffffffffull;", out[0]);
        let _ = writeln!(s, "{} = q >> 32;", out[1]);
        let _ = writeln!(s, "{} = r & 0xffffffffull;", out[2]);
        let _ = writeln!(s, "{} = r >> 32;", out[3]);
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
      (DIVMOD, fields(2), fields(2), WordHint::Divmod, 2, 2),
      (
        DIVMOD64,
        Type::Tuple { items: vec![word64.clone(), word64] },
        bytes.clone(),
        WordHint::Divmod64,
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
      WordHint::of(&site(
        &format!("{GUESS_PREFIX}f1"),
        fields(2),
        fields(2)
      )),
      None
    );
  }

  #[test]
  fn emits_cuda_for_divmod_and_divmod64() {
    let mut divmod_cuda = String::new();
    WordHint::Divmod.emit(
      &["s0".into(), "s1".into()],
      &["s2".into(), "s3".into()],
      &mut divmod_cuda,
      "FAIL();",
    );
    assert!(divmod_cuda.contains("const uint64_t x = (s0), y = (s1);"));
    assert!(divmod_cuda.contains("s2 = (y == 0ull) ? 0ull : (x / y);"));
    assert!(divmod_cuda.contains("s3 = (y == 0ull) ? x : (x % y);"));

    let keys: Vec<String> = (0..16).map(|i| format!("k{i}")).collect();
    let outs: Vec<String> = (0..4).map(|i| format!("o{i}")).collect();
    let mut divmod64_cuda = String::new();
    WordHint::Divmod64.emit(&keys, &outs, &mut divmod64_cuda, "FAIL();");
    assert!(divmod64_cuda.contains("(k0) > 255u"));
    assert!(divmod64_cuda.contains("(k15) > 255u"));
    assert!(divmod64_cuda.contains("FAIL();"));
    assert!(divmod64_cuda.contains("const uint64_t x = "));
    assert!(divmod64_cuda.contains("const uint64_t y = "));
    assert!(divmod64_cuda.contains("const uint64_t q = (y == 0ull) ? 0ull : (x / y);"));
    assert!(divmod64_cuda.contains("const uint64_t r = (y == 0ull) ? x : (x % y);"));
    assert!(divmod64_cuda.contains("o0 = q & 0xffffffffull;"));
    assert!(divmod64_cuda.contains("o1 = q >> 32;"));
    assert!(divmod64_cuda.contains("o2 = r & 0xffffffffull;"));
    assert!(divmod64_cuda.contains("o3 = r >> 32;"));
  }
}
