//! Raw byte-decomposition advice shared by word arithmetic and IxVM conversion.
//! Aiur range lookups and recomposition constraints validate the answer.
use crate::{
  bytecode::Type, field::FieldBackend, hints::HintChannels,
  host::DirectHintKind,
};

pub fn register<B: FieldBackend>(
  channels: &mut HintChannels<B::Element>,
  field: B,
) -> Result<(), String> {
  channels.insert_direct_fixed::<1, 8>(
    "bytes_le",
    Type::Field,
    Type::Tuple { items: vec![Type::Field; 8] },
    DirectHintKind::BytesLe,
    #[inline(always)]
    move |input| {
      Ok(
        field
          .try_to_u64(input[0])?
          .to_le_bytes()
          .map(|byte| field.from_u64(u64::from(byte))),
      )
    },
  )?;
  let word = Type::Tuple { items: vec![Type::Field; 8] };
  channels.insert_fixed::<16, 8>(
    "u64.add2",
    Type::Tuple { items: vec![word.clone(), word.clone()] },
    word.clone(),
    move |input| {
      let mut a = [0u8; 8];
      let mut b = [0u8; 8];
      for i in 0..8 {
        a[i] = u8::try_from(field.try_to_u64(input[i])?).map_err(|error| {
          format!("u64.add2 operand byte out of range: {error}")
        })?;
        b[i] =
          u8::try_from(field.try_to_u64(input[8 + i])?).map_err(|error| {
            format!("u64.add2 operand byte out of range: {error}")
          })?;
      }
      let sum = u64::from_le_bytes(a).wrapping_add(u64::from_le_bytes(b));
      Ok(sum.to_le_bytes().map(|byte| field.from_u64(u64::from(byte))))
    },
  )?;
  channels.insert_fixed::<24, 8>(
    "u64.add3",
    Type::Tuple { items: vec![word.clone(), word.clone(), word.clone()] },
    word,
    move |input| {
      let mut a = [0u8; 8];
      let mut b = [0u8; 8];
      let mut c = [0u8; 8];
      for i in 0..8 {
        a[i] = u8::try_from(field.try_to_u64(input[i])?).map_err(|error| {
          format!("u64.add3 operand byte out of range: {error}")
        })?;
        b[i] =
          u8::try_from(field.try_to_u64(input[8 + i])?).map_err(|error| {
            format!("u64.add3 operand byte out of range: {error}")
          })?;
        c[i] =
          u8::try_from(field.try_to_u64(input[16 + i])?).map_err(|error| {
            format!("u64.add3 operand byte out of range: {error}")
          })?;
      }
      let sum = u64::from_le_bytes(a)
        .wrapping_add(u64::from_le_bytes(b))
        .wrapping_add(u64::from_le_bytes(c));
      Ok(sum.to_le_bytes().map(|byte| field.from_u64(u64::from(byte))))
    },
  )
}
