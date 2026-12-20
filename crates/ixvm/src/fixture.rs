//! The committed IxVM witness fixture (`IxVM/IxVM/fixtures/*.ixf`), in Ixon
//! serialization. `IxVM/IxVM/Fixture.lean` documents the grammar and builds
//! the execution package's hints from it.
use aiur::{
  artifact::Case,
  ixon::Reader,
  library::io::{Invocation, Stream, Streams},
};
use std::path::Path;

pub const MAGIC: &[u8; 8] = b"IXVMFIX\0";
pub const VERSION: u64 = 3;

/// `KernelRoleSpec::spec_digest` for `IxVM::verify_claim` (`Check` / `CheckEnv`
/// / `Eval` / `Binding` claim context).
const SPEC_DIGEST: [u8; 32] = [
  92, 172, 217, 124, 18, 44, 3, 106, 214, 223, 146, 85, 93, 223, 200, 205, 209,
  189, 250, 181, 29, 29, 120, 255, 27, 46, 110, 77, 95, 218, 177, 124,
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Serialized {
  pub address: [u8; 32],
  pub bytes: Vec<u8>,
  pub hint: u64,
}

impl Serialized {
  /// The address as the verifier's 32 byte-valued arguments.
  pub fn address_words(&self) -> Vec<u64> {
    words(&self.address)
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fixture {
  /// The Ixon wire format of the serialized bytes.
  pub format: String,
  pub name: String,
  pub address: [u8; 32],
  /// Correctly hashed, but ill-typed: the verifier must reject it.
  pub invalid_proof: Serialized,
  pub constants: Vec<Serialized>,
  pub blobs: Vec<Serialized>,
  pub roles: Vec<Serialized>,
}

fn words(address: &[u8; 32]) -> Vec<u64> {
  address.iter().copied().map(u64::from).collect()
}

fn address(r: &mut Reader<'_>) -> Result<[u8; 32], String> {
  Ok(r.raw(32)?.try_into().expect("32 bytes"))
}

fn serialized(r: &mut Reader<'_>) -> Result<Serialized, String> {
  Ok(Serialized {
    address: address(r)?,
    bytes: r.bytes()?.to_vec(),
    hint: r.nat()?,
  })
}

impl Fixture {
  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut r = Reader::new(bytes);
    if r.raw(MAGIC.len()).ok() != Some(&MAGIC[..]) {
      return Err("not an IxVM fixture".into());
    }
    let version = r.nat()?;
    // Version 3: Ixon v5 records, each carrying its binder data. Version 2
    // carried the binder data beside the records, which IxVM no longer reads.
    if version != VERSION {
      return Err(format!("unsupported IxVM fixture version {version}"));
    }
    let fixture = Self {
      format: r.string()?,
      name: r.string()?,
      address: address(&mut r)?,
      invalid_proof: serialized(&mut r)?,
      constants: r.list(serialized)?,
      blobs: r.list(serialized)?,
      roles: r.list(serialized)?,
    };
    r.finish()?;
    Ok(fixture)
  }

  pub fn load(path: &Path) -> Result<Self, String> {
    let bytes = std::fs::read(path)
      .map_err(|e| format!("cannot read fixture {}: {e}", path.display()))?;
    Self::decode(&bytes)
      .map_err(|e| format!("invalid fixture {}: {e}", path.display()))
  }

  /// The target address as the verifier's 32 byte-valued arguments.
  pub fn address_words(&self) -> Vec<u64> {
    words(&self.address)
  }

  /// Build an `IxVM::verify_claim` (`Check`, validator 3) invocation for either
  /// the fixture's valid target (`invalid == false`) or its `invalid_proof`
  /// negative control (`invalid == true`).
  pub fn check_claim_invocation(
    &self,
    invalid: bool,
  ) -> Result<Invocation, String> {
    let role = self
      .roles
      .first()
      .ok_or("IxVM fixture has no role-table entry for Check claim")?;
    let target =
      if invalid { &self.invalid_proof.address } else { &self.address };
    let mut claim_bytes = Vec::with_capacity(101);
    // TagN(4) flag=14, size=4 (0xE4 = 228), format=4, validator=3 (Check).
    claim_bytes.extend_from_slice(&[228, 4, 3]);
    claim_bytes.extend_from_slice(&SPEC_DIGEST);
    claim_bytes.extend_from_slice(&role.address);
    claim_bytes.push(0); // opt_axioms = None
    claim_bytes.extend_from_slice(target);
    claim_bytes.push(0); // opt_assumptions = None

    let digest = blake3::hash(&claim_bytes);
    let args: Vec<u64> = digest
      .as_bytes()
      .as_chunks::<4>()
      .0
      .iter()
      .map(|chunk| u64::from(u32::from_le_bytes(*chunk)))
      .collect();

    let mut streams = Vec::with_capacity(
      1 + self.constants.len() * 2 + 2 + self.blobs.len() + self.roles.len(),
    );
    streams.push(Stream {
      channel: 0,
      key: args.clone(),
      values: claim_bytes.into_iter().map(u64::from).collect(),
    });
    for entry in
      self.constants.iter().chain(std::iter::once(&self.invalid_proof))
    {
      let key = entry.address_words();
      streams.push(Stream {
        channel: 2,
        key: key.clone(),
        values: entry.bytes.iter().copied().map(u64::from).collect(),
      });
      streams.push(Stream { channel: 3, key, values: vec![entry.hint] });
    }
    for entry in &self.blobs {
      streams.push(Stream {
        channel: 4,
        key: entry.address_words(),
        values: entry.bytes.iter().copied().map(u64::from).collect(),
      });
    }
    for entry in &self.roles {
      streams.push(Stream {
        channel: 6,
        key: entry.address_words(),
        values: entry.bytes.iter().copied().map(u64::from).collect(),
      });
    }
    Ok(Invocation {
      entry: "IxVM::verify_claim".to_owned(),
      args,
      streams: Streams(streams),
    })
  }

  /// Positive (`accept: true`) and `invalidProof` negative (`accept: false`)
  /// `IxVM::verify_claim` `Check` cases constructed from this fixture.
  pub fn check_claim_cases(&self) -> Result<Vec<Case>, String> {
    Ok(vec![
      Case {
        label: format!("Fixture Check ({})", self.name),
        accept: true,
        rejects_with: None,
        exercises: None,
        invocation: self.check_claim_invocation(false)?,
      },
      Case {
        label: format!("Fixture Check invalidProof ({})", self.name),
        accept: false,
        rejects_with: None,
        exercises: None,
        invocation: self.check_claim_invocation(true)?,
      },
    ])
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  /// The committed fixture decodes strictly, and its addresses are the
  /// BLAKE3 hashes of their bytes.
  #[test]
  fn committed_fixture_is_well_formed() {
    let path = concat!(
      env!("CARGO_MANIFEST_DIR"),
      "/../../IxVM_A/IxVM_A/fixtures/nat-add-comm.ixf"
    );
    let fixture = Fixture::load(Path::new(path)).unwrap();
    assert_eq!(fixture.format, "ixon-v5");
    assert_eq!(fixture.name, "Nat.add_comm");
    let [binding] = fixture.roles.as_slice() else {
      panic!("the committed fixture must carry one binding");
    };
    assert_eq!(&binding.bytes[..4], &[0xe8, 0x03, 5, 111]);
    assert!(fixture.constants.iter().any(|c| c.address == fixture.address));
    for entry in fixture
      .constants
      .iter()
      .chain(&fixture.blobs)
      .chain(&fixture.roles)
      .chain([&fixture.invalid_proof])
    {
      assert_eq!(*blake3::hash(&entry.bytes).as_bytes(), entry.address);
    }
    let cases = fixture.check_claim_cases().unwrap();
    assert_eq!(cases.len(), 2);
    assert!(cases[0].accept);
    assert!(!cases[1].accept);
    assert_eq!(cases[0].invocation.entry, "IxVM::verify_claim");
    assert_eq!(cases[0].invocation.args.len(), 8);
    assert_ne!(cases[0].invocation.args, cases[1].invocation.args);
    let field = aiur::field::NativeField::<multi_stark::types::Val>::new();
    for case in &cases {
      assert_eq!(case.invocation.streams.0[0].values.len(), 101);
      aiur::library::advice::Advice::from_streams(
        field,
        &case.invocation.streams,
      )
      .unwrap();
    }
    let bytes = std::fs::read(path).unwrap();
    for end in [0, 8, 9, bytes.len() - 1] {
      assert!(Fixture::decode(&bytes[..end]).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(Fixture::decode(&trailing).unwrap_err().contains("trailing"));
  }
}
