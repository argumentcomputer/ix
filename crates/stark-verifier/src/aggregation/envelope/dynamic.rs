//! Bounded selectors for DynamicLinkStatement and its optional bridge.
//! Semantic field and codec checks are performed by the compiled verifier.

use super::{Ordinary, Witness};

pub(super) fn array<const N: usize>(
  rest: &mut &[u8],
) -> Result<[u8; N], String> {
  let (head, tail) =
    rest.split_first_chunk::<N>().ok_or("truncated aggregation claim")?;
  *rest = tail;
  Ok(*head)
}

pub(super) fn optional_address(
  rest: &mut &[u8],
) -> Result<Option<[u8; 64]>, String> {
  match array::<1>(rest)?[0] {
    0 => Ok(None),
    1 => Ok(Some(array(rest)?)),
    _ => Err("invalid optional aggregation address".into()),
  }
}

pub(super) struct Link {
  vk: [u8; 64],
  entry: [u8; 8],
  bridge: Option<Bridge>,
}

struct Bridge {
  spec: [u8; 64],
  binding: [u8; 64],
  target: [u8; 64],
  codec: [u8; 8],
  cert: [u8; 64],
}

impl Link {
  /// Read the selectors of `Ix.DynamicLink.putDynamicLink`, without allocating
  /// the two u32-length-prefixed word arrays or trusting their counts.
  pub(super) fn read(bytes: &[u8]) -> Result<Self, String> {
    let mut rest = bytes
      .strip_prefix(&[0xe8, 0x0d])
      .ok_or("invalid DynamicLink statement tag")?;
    let vk = array(&mut rest)?;
    let entry = array(&mut rest)?;
    for _ in 0..2 {
      let len = u32::from_le_bytes(array(&mut rest)?);
      let size = usize::try_from(len)
        .map_err(|e| format!("DynamicLink array length overflow: {e}"))?
        .checked_mul(8)
        .ok_or("DynamicLink array length overflow")?;
      rest = rest.get(size..).ok_or("truncated DynamicLink word array")?;
    }
    let bridge = match array::<1>(&mut rest)?[0] {
      0 => None,
      1 => Some(Bridge {
        spec: array(&mut rest)?,
        binding: array(&mut rest)?,
        target: array(&mut rest)?,
        codec: array(&mut rest)?,
        cert: array(&mut rest)?,
      }),
      _ => return Err("invalid DynamicLink bridge kind".into()),
    };
    if !rest.is_empty() {
      return Err("trailing DynamicLink statement bytes".into());
    }
    Ok(Self { vk, entry, bridge })
  }

  /// Address of the added `Ix.DynamicLink.LinkedCircuitEntry` in Mode 3a.
  pub(super) fn linked_address(
    &self,
    typ: &[u8; 64],
  ) -> Result<[u8; 64], String> {
    let b =
      self.bridge.as_ref().ok_or("evaluation discharge needs a bridge")?;
    if u64::from_le_bytes(b.codec) != 1 {
      return Err("evaluation discharge needs the address-pair codec".into());
    }
    let mut preimage = Vec::with_capacity(2 + 64 * 6 + 8 * 2);
    for part in [
      &[0xe8, 0x0f][..],
      &self.vk,
      &self.entry,
      &b.codec,
      &b.target,
      &b.cert,
      typ,
      &b.spec,
      &b.binding,
    ] {
      preimage.extend_from_slice(part);
    }
    Ok(*ixon::Address::hash(&preimage).as_bytes())
  }
}

pub(super) fn project(
  slots: &Ordinary<'_>,
  witness: &mut Witness,
) -> Result<(), String> {
  witness.children[0] = slots.child(0, 2)?;
  witness.output = slots.bytes(2, 2)?;
  if Link::read(&witness.output)?.bridge.is_some() {
    let raw = slots.bytes(6, 1)?;
    let [kind @ 0..=1] = raw.as_slice() else {
      return Err("bridge certificate kind must be a single 0 or 1".into());
    };
    witness.aux_kinds[0] = *kind;
    slots.attach_proved_child(witness, 1, u64::from(*kind))?;
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn bridge_selector_consumes_the_complete_statement() {
    let mut raw = vec![0xe8, 0x0d];
    raw.extend([0; 72]);
    raw.extend(2u32.to_le_bytes());
    raw.extend([7; 16]);
    raw.extend(1u32.to_le_bytes());
    raw.extend([8; 8]);
    let mut none = raw.clone();
    none.push(0);
    assert!(Link::read(&none).unwrap().bridge.is_none());
    none.push(1);
    assert!(Link::read(&none).is_err());
    raw.push(1);
    raw.extend([0; 264]);
    assert!(Link::read(&raw).unwrap().bridge.is_some());
    let mut partial = raw.clone();
    partial.pop();
    assert!(Link::read(&partial).is_err());
    raw[74..78].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(Link::read(&raw).is_err());
  }
}
