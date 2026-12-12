//! Fixed-arity host calls. Erase the type of the complete register handler,
//! after specializing argument gathering, the provider, and result writes.
use crate::{bytecode::Layout, field::FieldBackend};
use std::sync::Arc;

type Validator<F> = dyn Fn(&[F]) -> Result<(), String> + Send + Sync;
pub(crate) type OutputCheck<F> = Option<Arc<Validator<F>>>;
pub(crate) type RegisterMap<F> =
  dyn Fn(&mut [F], Option<&mut [u64]>) -> Result<(), String> + Send + Sync;

#[derive(Clone, Copy)]
pub(crate) enum DirectMapKind {
  FromField,
  RangePair,
  RawXor,
  RawAnd,
  RawOr,
  RawLt,
  RawAdd,
  RawSub,
  RawMul,
  RawXorSplit4,
  RawXorSplit7,
  RawSumByte,
  RawBitDecomp,
}

#[derive(Clone, Copy)]
pub(crate) enum DirectHintKind {
  U32Bytes,
  U32Sub,
  U32Add,
  U32Add3,
  U32Lt,
  BytesLe,
  IxccDivMod,
  IxccDivMod64,
}

impl DirectHintKind {
  #[inline(always)]
  #[allow(clippy::cast_possible_truncation)] // Bounds are checked before casting.
  pub(crate) fn eval_slice<B: FieldBackend>(
    self,
    field: B,
    key: &[B::Element],
    output: &mut [B::Element],
  ) -> Result<(), String> {
    #[inline(always)]
    fn read_u32_word<B: FieldBackend>(
      field: B,
      bytes: &[B::Element],
    ) -> Result<u32, String> {
      let b0 = field.try_to_u64(bytes[0]).unwrap_or(u64::MAX);
      let b1 = field.try_to_u64(bytes[1]).unwrap_or(u64::MAX);
      let b2 = field.try_to_u64(bytes[2]).unwrap_or(u64::MAX);
      let b3 = field.try_to_u64(bytes[3]).unwrap_or(u64::MAX);
      if (b0 | b1 | b2 | b3) > 255 {
        return Err("non-byte u32 sum operand".into());
      }
      Ok(u32::from_le_bytes([b0 as u8, b1 as u8, b2 as u8, b3 as u8]))
    }

    #[inline(always)]
    fn write_u32_bytes<B: FieldBackend>(
      field: B,
      out: &mut [B::Element],
      word: u32,
    ) {
      let bytes = word.to_le_bytes();
      out[0] = field.from_u64(u64::from(bytes[0]));
      out[1] = field.from_u64(u64::from(bytes[1]));
      out[2] = field.from_u64(u64::from(bytes[2]));
      out[3] = field.from_u64(u64::from(bytes[3]));
    }

    #[inline(always)]
    fn read_u64_le<B: FieldBackend>(
      field: B,
      bytes: &[B::Element],
    ) -> Result<u64, String> {
      let mut word = 0u64;
      for (i, &elem) in bytes.iter().enumerate() {
        let byte = field.try_to_u64(elem)?;
        if byte >= 256 {
          return Err(format!(
            "{}: key byte {i} is {byte}, not below 256",
            crate::library::ixcc::DIVMOD64
          ));
        }
        word |= byte << (8 * i);
      }
      Ok(word)
    }

    match self {
      Self::U32Bytes => {
        if key.len() != 1 || output.len() != 4 {
          return Err("hint input width mismatch".into());
        }
        let word = field.try_to_u64(key[0])? as u32;
        write_u32_bytes(field, output, word);
      },
      Self::U32Sub => {
        if key.len() != 2 || output.len() != 4 {
          return Err("hint input width mismatch".into());
        }
        let a = field.try_to_u64(key[0])? as u32;
        let b = field.try_to_u64(key[1])? as u32;
        write_u32_bytes(field, output, a.wrapping_sub(b));
      },
      Self::U32Add => {
        if key.len() != 8 || output.len() != 4 {
          return Err("hint input width mismatch".into());
        }
        let w0 = read_u32_word(field, &key[0..4])?;
        let w1 = read_u32_word(field, &key[4..8])?;
        write_u32_bytes(field, output, w0.wrapping_add(w1));
      },
      Self::U32Add3 => {
        if key.len() != 12 || output.len() != 4 {
          return Err("hint input width mismatch".into());
        }
        let w0 = read_u32_word(field, &key[0..4])?;
        let w1 = read_u32_word(field, &key[4..8])?;
        let w2 = read_u32_word(field, &key[8..12])?;
        write_u32_bytes(field, output, w0.wrapping_add(w1).wrapping_add(w2));
      },
      Self::U32Lt => {
        if key.len() != 2 || output.len() != 12 {
          return Err("hint input width mismatch".into());
        }
        let a = field.try_to_u64(key[0])? as u32;
        let b = field.try_to_u64(key[1])? as u32;
        write_u32_bytes(field, &mut output[0..4], a);
        write_u32_bytes(field, &mut output[4..8], a.wrapping_sub(b));
        write_u32_bytes(field, &mut output[8..12], b);
      },
      Self::BytesLe => {
        if key.len() != 1 || output.len() != 8 {
          return Err("hint input width mismatch".into());
        }
        let bytes = field.try_to_u64(key[0])?.to_le_bytes();
        for (dst, byte) in output.iter_mut().zip(bytes) {
          *dst = field.from_u64(u64::from(byte));
        }
      },
      Self::IxccDivMod => {
        if key.len() != 2 || output.len() != 2 {
          return Err("hint input width mismatch".into());
        }
        let x = field.try_to_u64(key[0])?;
        let y = field.try_to_u64(key[1])?;
        let (q, r) = crate::library::ixcc::divmod_u64(x, y);
        output[0] = field.from_u64(q);
        output[1] = field.from_u64(r);
      },
      Self::IxccDivMod64 => {
        if key.len() != 16 || output.len() != 4 {
          return Err("hint input width mismatch".into());
        }
        let x = read_u64_le(field, &key[0..8])?;
        let y = read_u64_le(field, &key[8..16])?;
        let (q, r) = crate::library::ixcc::divmod_u64(x, y);
        output[0] = field.from_u64(q & 0xffff_ffff);
        output[1] = field.from_u64(q >> 32);
        output[2] = field.from_u64(r & 0xffff_ffff);
        output[3] = field.from_u64(r >> 32);
      },
    }
    Ok(())
  }
}

pub(crate) struct BoundMap<F> {
  pub(crate) direct: Option<DirectMapKind>,
  pub(crate) dynamic: Arc<RegisterMap<F>>,
}

pub(crate) type MapCalls<F> = Vec<Option<BoundMap<F>>>;
pub(crate) type RegisterHint<F> =
  dyn Fn(&mut [F]) -> Result<(), String> + Send + Sync;
pub(crate) type MapBinder<F> = dyn Fn(&[usize], &[usize], OutputCheck<F>) -> Option<Arc<RegisterMap<F>>>
  + Send
  + Sync;
pub(crate) type HintBinder<F> = dyn Fn(&[usize], &[usize], OutputCheck<F>) -> Option<Arc<RegisterHint<F>>>
  + Send
  + Sync;

pub(crate) fn output_check<B: FieldBackend>(
  layout: &Layout,
  field: B,
) -> OutputCheck<B::Element> {
  if B::ALL_ELEMENTS_VALID && !layout.has_shape_checks() {
    None
  } else {
    let layout = layout.clone();
    Some(Arc::new(move |output| layout.validate(output, field)))
  }
}

#[inline]
pub(crate) fn bump(counts: &mut [u64], row: usize) -> Result<(), String> {
  let count =
    counts.get_mut(row).ok_or("map override row index out of bounds")?;
  *count = count.checked_add(1).ok_or("map multiplicity overflow")?;
  Ok(())
}

pub(crate) fn map_binder<F, C, const INPUTS: usize, const OUTPUTS: usize>(
  function: Arc<C>,
) -> Arc<MapBinder<F>>
where
  F: Copy + Send + Sync + 'static,
  C: Fn([F; INPUTS]) -> Result<(usize, [F; OUTPUTS]), String>
    + Send
    + Sync
    + 'static,
{
  Arc::new(move |args, dest, check| {
    // Unreachable bytecode may have arbitrary operand widths. Leave those
    // sites on the generic path instead of rejecting an otherwise valid program.
    let args: [usize; INPUTS] = args.try_into().ok()?;
    let dest: [usize; OUTPUTS] = dest.try_into().ok()?;
    let function = function.clone();
    Some(Arc::new(move |registers, counts| {
      // Gather all inputs before writing any output, including aliased
      // operands and destinations. C is still concrete at this point.
      let input = std::array::from_fn(|i| registers[args[i]]);
      let (row, output) = function(input)?;
      if let Some(check) = &check {
        check(&output)?;
      }
      if let Some(counts) = counts {
        bump(counts, row)?;
      }
      for i in 0..OUTPUTS {
        registers[dest[i]] = output[i];
      }
      Ok(())
    }))
  })
}

pub(crate) fn hint_binder<F, C, const INPUTS: usize, const OUTPUTS: usize>(
  function: Arc<C>,
) -> Arc<HintBinder<F>>
where
  F: Copy + Send + Sync + 'static,
  C: Fn([F; INPUTS]) -> Result<[F; OUTPUTS], String> + Send + Sync + 'static,
{
  Arc::new(move |args, dest, check| {
    let args: [usize; INPUTS] = args.try_into().ok()?;
    let dest: [usize; OUTPUTS] = dest.try_into().ok()?;
    let function = function.clone();
    Some(Arc::new(move |registers| {
      let input = std::array::from_fn(|i| registers[args[i]]);
      let output = function(input)?;
      if let Some(check) = &check {
        check(&output)?;
      }
      for i in 0..OUTPUTS {
        registers[dest[i]] = output[i];
      }
      Ok(())
    }))
  })
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn register_handlers_gather_before_writes_and_check_count_errors() {
    let binder = map_binder(Arc::new(|[a, b]: [u64; 2]| {
      Ok((usize::try_from(a + b).unwrap(), [b, a]))
    }));
    let call = binder(&[0, 1], &[0, 1], None).unwrap();
    let mut registers = [2, 5];
    let mut counts = [0; 8];
    call(&mut registers, Some(&mut counts)).unwrap();
    assert_eq!(registers, [5, 2]);
    assert_eq!(counts[7], 1);
    counts[7] = u64::MAX;
    assert!(
      call(&mut registers, Some(&mut counts)).unwrap_err().contains("overflow")
    );
    assert_eq!(registers, [5, 2]);
    assert_eq!(counts[7], u64::MAX);
    assert!(
      call(&mut registers, Some(&mut []))
        .unwrap_err()
        .contains("out of bounds")
    );
    assert_eq!(registers, [5, 2]);
    // Uncounted evaluation skips multiplicity updates while preserving outputs.
    call(&mut registers, None).unwrap();
    assert_eq!(registers, [2, 5]);
    assert_eq!(counts[7], u64::MAX);

    let binder = hint_binder(Arc::new(|[a, b]: [u64; 2]| Ok([b, a])));
    let call = binder(&[0, 1], &[0, 1], None).unwrap();
    call(&mut registers).unwrap();
    assert_eq!(registers, [5, 2]);
  }

  #[test]
  fn native_fields_keep_enum_validation() {
    use crate::{
      bytecode::{Constructor, Enum, Type},
      field::{NativeField, PrimeField},
    };
    use multi_stark::p3_goldilocks::Goldilocks;
    let field = NativeField::<Goldilocks>::new();
    assert!(output_check(&Layout::Field, field).is_none());
    let scalar_check =
      output_check(&Layout::Field, PrimeField::new(97).unwrap()).unwrap();
    assert!(scalar_check(&[97]).is_err());
    let layout = Type::Enum { name: "Choice".into() }
      .layout(
        &[Enum {
          name: "Choice".into(),
          constructors: vec![
            Constructor { name: "None".into(), fields: vec![] },
            Constructor { name: "Some".into(), fields: vec![Type::Field] },
          ],
        }],
        &mut vec![],
      )
      .unwrap();
    for (words, message) in
      [([2, 0], "invalid enum tag"), ([0, 1], "nonzero enum padding")]
    {
      let binder = hint_binder(Arc::new(move |[]: [Goldilocks; 0]| {
        Ok(words.map(|x| field.from_u64(x)))
      }));
      let call = binder(&[], &[0, 1], output_check(&layout, field)).unwrap();
      let mut registers = [field.one(); 2];
      assert!(call(&mut registers).unwrap_err().contains(message));
      assert_eq!(registers, [field.one(); 2]);
    }
  }

  #[test]
  fn direct_hint_eval_slice_matches_divmod_and_word_contracts() {
    use crate::field::NativeField;
    use multi_stark::p3_goldilocks::Goldilocks;

    let field = NativeField::<Goldilocks>::new();
    let f = |v: u64| field.from_u64(v);

    // ixcc.divmod including Lean y == 0 convention (0, x).
    let mut out2 = [field.zero(); 2];
    DirectHintKind::IxccDivMod
      .eval_slice(field, &[f(47), f(9)], &mut out2)
      .unwrap();
    assert_eq!(out2, [f(5), f(2)]);
    DirectHintKind::IxccDivMod
      .eval_slice(field, &[f(47), f(0)], &mut out2)
      .unwrap();
    assert_eq!(out2, [f(0), f(47)]);

    // ixcc.divmod64 on full 64-bit values + y == 0 + invalid byte >= 256.
    let x: u64 = 0xfedc_ba98_7654_3210;
    let y: u64 = 0x0000_0001_2345_6789;
    let mut key16 = [field.zero(); 16];
    for (i, b) in x.to_le_bytes().into_iter().enumerate() {
      key16[i] = f(u64::from(b));
    }
    for (i, b) in y.to_le_bytes().into_iter().enumerate() {
      key16[8 + i] = f(u64::from(b));
    }
    let mut out4 = [field.zero(); 4];
    DirectHintKind::IxccDivMod64.eval_slice(field, &key16, &mut out4).unwrap();
    let (q, r) = (x / y, x % y);
    assert_eq!(
      out4,
      [f(q & 0xffff_ffff), f(q >> 32), f(r & 0xffff_ffff), f(r >> 32)]
    );
    // y == 0 => (0, x)
    for slot in &mut key16[8..16] {
      *slot = f(0);
    }
    DirectHintKind::IxccDivMod64.eval_slice(field, &key16, &mut out4).unwrap();
    assert_eq!(out4, [f(0), f(0), f(x & 0xffff_ffff), f(x >> 32)]);
    // Byte >= 256 fails loudly.
    key16[3] = f(256);
    assert!(
      DirectHintKind::IxccDivMod64
        .eval_slice(field, &key16, &mut out4)
        .is_err()
    );
  }
}
