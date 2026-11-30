//! Hint sites a compiled writer evaluates itself, under
//! [`aiur::trace::describe::WORD_HINT_CONTRACT`]: the word providers of
//! `aiur::library::{u32, u64, ixcc}`, identified by channel and by the exact
//! key and output types they are registered with. Each implementation mirrors
//! the registered closure, including its errors.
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
  /// `ixcc.divmod`: `(x / y, x % y)` with Lean's convention at `y = 0`
  /// (`(0, x)`).
  IxccDivMod,
  /// `ixcc.divmod64`: `(x / y, x % y)` on two little-endian byte words,
  /// returned as 32-bit halves `(q_lo, q_hi, r_lo, r_hi)`; a key byte above
  /// 255 is an error.
  IxccDivMod64,
}

fn fields(n: usize) -> Type {
  Type::Tuple { items: vec![Type::Field; n] }
}

impl WordHint {
  /// The contract implementation of `site`, if it has one.
  pub(crate) fn of(site: &HintSite) -> Option<Self> {
    let bytes = fields(4);
    let pair = fields(2);
    let word8 = fields(8);
    let words = |n: usize| Type::Tuple { items: vec![fields(4); n] };
    let (hint, key, output) = match site.channel.as_str() {
      "u32.bytes" => (Self::Bytes, Type::Field, bytes),
      "u32.sub" => (Self::Sub, pair, bytes),
      "u32.add" => (Self::Sum { words: 2 }, words(2), bytes),
      "u32.add3" => (Self::Sum { words: 3 }, words(3), bytes),
      "u32.lt" => (Self::Lt, pair, words(3)),
      "bytes_le" => (Self::BytesLe, Type::Field, word8),
      "ixcc.divmod" => (Self::IxccDivMod, pair.clone(), pair),
      "ixcc.divmod64" => (
        Self::IxccDivMod64,
        Type::Tuple { items: vec![word8.clone(), word8] },
        bytes,
      ),
      _ => return None,
    };
    (site.key_type == key && site.r#type == output).then_some(hint)
  }

  pub(crate) fn key_width(self) -> usize {
    match self {
      Self::Bytes | Self::BytesLe => 1,
      Self::Sub | Self::Lt | Self::IxccDivMod => 2,
      Self::Sum { words } => 4 * words,
      Self::IxccDivMod64 => 16,
    }
  }

  pub(crate) fn output_width(self) -> usize {
    match self {
      Self::Bytes | Self::Sub | Self::Sum { .. } | Self::IxccDivMod64 => 4,
      Self::IxccDivMod => 2,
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
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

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
}
