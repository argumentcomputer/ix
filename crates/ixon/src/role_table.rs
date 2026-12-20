//! Canonical E8 03 role-binding sections, matching IxCK's `RoleTable` codec.
//!
//! This is wire validation only (`RoleTable.wireWF` in
//! `IxCK/Kernel/Ixon/RoleTable.lean`). It neither authenticates the section nor
//! admits its roles/evidence. In particular, any byte-sized version, repeated
//! bound addresses, missing dependencies and unbound evidence can be canonical.
//! Semantic admission is a separate check. Bound packing uses this codec only
//! to select the artifact's actual role/evidence support addresses.

use ix_common::address::Address;

macro_rules! roles {
  ($($role:ident => $name:literal),+ $(,)?) => {
    /// Indices are IxCK's `Role.all` order, independent of native primitive pins.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    #[repr(u8)]
    pub enum Role { $($role),+ }

    impl Role {
      pub const ALL: [Self; 111] = [$(Self::$role),+];
      pub const fn index(self) -> u8 { self as u8 }
      /// The inert axiom roles: `sorryAx` and Lean's compiler-trust axioms. A
      /// binding names each, no claim certifies one, and no accepted constant
      /// uses one. Mirror of IxCK's `Role.inert`.
      pub const fn is_inert(self) -> bool {
        matches!(self, Self::SorryAx | Self::TrustCompiler | Self::OfReduceBool | Self::OfReduceNat)
      }
      pub fn from_index(index: u8) -> Option<Self> {
        Self::ALL.get(usize::from(index)).copied()
      }
      /// Source spelling, also checked against independently generated vectors.
      pub const fn lean_name(self) -> &'static str {
        match self { $(Self::$role => $name),+ }
      }
    }
  };
}

roles! {
  Nat => "Nat",
  NatZero => "Nat.zero",
  NatSucc => "Nat.succ",
  NatRec => "Nat.rec",
  Bool => "Bool",
  BoolFalse => "Bool.false",
  BoolTrue => "Bool.true",
  BoolRec => "Bool.rec",
  Eq => "Eq",
  EqRefl => "Eq.refl",
  EqRec => "Eq.rec",
  PUnit => "PUnit",
  PUnitUnit => "PUnit.unit",
  PUnitRec => "PUnit.rec",
  Empty => "Empty",
  EmptyRec => "Empty.rec",
  False => "False",
  FalseRec => "False.rec",
  True => "True",
  TrueIntro => "True.intro",
  And => "And",
  AndIntro => "And.intro",
  AndRec => "And.rec",
  Iff => "Iff",
  IffIntro => "Iff.intro",
  IffRec => "Iff.rec",
  Nonempty => "Nonempty",
  NonemptyIntro => "Nonempty.intro",
  NonemptyRec => "Nonempty.rec",
  List => "List",
  ListNil => "List.nil",
  ListCons => "List.cons",
  Quot => "Quot",
  QuotMk => "Quot.mk",
  QuotLift => "Quot.lift",
  QuotInd => "Quot.ind",
  QuotSound => "Quot.sound",
  String => "String",
  StringOfList => "String.ofList",
  Char => "Char",
  CharOfNat => "Char.ofNat",
  NatPred => "Nat.pred",
  NatAdd => "Nat.add",
  NatSub => "Nat.sub",
  NatMul => "Nat.mul",
  NatPow => "Nat.pow",
  NatBeq => "Nat.beq",
  NatBle => "Nat.ble",
  NatDiv => "Nat.div",
  NatMod => "Nat.mod",
  NatGcd => "Nat.gcd",
  NatLand => "Nat.land",
  NatLor => "Nat.lor",
  NatXor => "Nat.xor",
  NatShiftLeft => "Nat.shiftLeft",
  NatShiftRight => "Nat.shiftRight",
  Propext => "propext",
  Choice => "Classical.choice",
  SorryAx => "sorryAx",
  Decidable => "Decidable",
  DecidableIsTrue => "Decidable.isTrue",
  DecidableIsFalse => "Decidable.isFalse",
  Not => "Not",
  OfDecideEqTrue => "of_decide_eq_true",
  OfDecideEqFalse => "of_decide_eq_false",
  DecidableDecide => "Decidable.decide",
  NatLe => "Nat.le",
  NatDecEq => "Nat.decEq",
  NatDecLe => "Nat.decLe",
  NatDecLt => "Nat.decLt",
  Int => "Int",
  IntOfNat => "Int.ofNat",
  IntNegSucc => "Int.negSucc",
  IntNegOfNat => "Int.negOfNat",
  IntSubNatNat => "Int.subNatNat",
  IntNeg => "Int.neg",
  IntAdd => "Int.add",
  IntSub => "Int.sub",
  IntMul => "Int.mul",
  IntNatAbs => "Int.natAbs",
  IntEdiv => "Int.ediv",
  IntEmod => "Int.emod",
  IntPow => "Int.pow",
  BitVec => "BitVec",
  BitVecOfNat => "BitVec.ofNat",
  BitVecToNat => "BitVec.toNat",
  BitVecUlt => "BitVec.ult",
  StringDecEq => "String.decEq",
  ByteArray => "ByteArray",
  ByteArrayEmpty => "ByteArray.empty",
  StringToByteArray => "String.toByteArray",
  ListAppend => "List.append",
  StringAppend => "String.append",
  IfThenElse => "ite",
  IntLe => "Int.le",
  IntDecEq => "Int.decEq",
  IntDecLe => "Int.decLe",
  IntDecLt => "Int.decLt",
  IntBmod => "Int.bmod",
  IntBdiv => "Int.bdiv",
  CharUtf8Size => "Char.utf8Size",
  StringUtf8ByteSize => "String.utf8ByteSize",
  StringBack => "String.back",
  TrustCompiler => "Lean.trustCompiler",
  ReduceBool => "Lean.reduceBool",
  ReduceNat => "Lean.reduceNat",
  OfReduceBool => "Lean.ofReduceBool",
  OfReduceNat => "Lean.ofReduceNat",
  OutParam => "outParam",
  OptParam => "optParam",
  AutoParam => "autoParam",
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Evidence {
  DefEq,
  Proof(Address),
}

/// A wire table; construction does not assert canonicality or admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleTable {
  pub version: u8,
  pub bound: Vec<(Role, Address)>,
  pub evidence: Vec<(Role, Vec<Evidence>)>,
}

fn byte_count(len: usize) -> Result<u8, String> {
  u8::try_from(len)
    .map_err(|error| format!("role table: count exceeds 255: {error}"))
}

fn ascending<T>(entries: &[(Role, T)]) -> Result<(), String> {
  if entries.windows(2).any(|p| p[0].0 >= p[1].0) {
    Err("role table: roles are not strictly ascending".into())
  } else {
    Ok(())
  }
}

fn byte(input: &mut &[u8]) -> Result<u8, String> {
  let (b, rest) = input.split_first().ok_or("role table: truncated byte")?;
  *input = rest;
  Ok(*b)
}

fn role(input: &mut &[u8]) -> Result<Role, String> {
  Role::from_index(byte(input)?)
    .ok_or_else(|| "role table: unknown role".into())
}

fn address(input: &mut &[u8]) -> Result<Address, String> {
  let (bytes, rest) =
    input.split_at_checked(32).ok_or("role table: truncated address")?;
  let address = Address::from_slice(bytes).map_err(|e| e.to_string())?;
  *input = rest;
  Ok(address)
}

impl RoleTable {
  /// Every record the table names: each bound address, then each proof of
  /// its evidence, in table order.
  pub fn records(&self) -> impl Iterator<Item = &Address> {
    let proofs = self.evidence.iter().flat_map(|(_, entries)| {
      entries.iter().filter_map(|entry| match entry {
        Evidence::Proof(address) => Some(address),
        Evidence::DefEq => None,
      })
    });
    self.bound.iter().map(|(_, address)| address).chain(proofs)
  }

  /// Exact counterpart of IxCK's wireWF; Address and version widths are typed.
  pub fn check_wire(&self) -> Result<(), String> {
    byte_count(self.bound.len())?;
    byte_count(self.evidence.len())?;
    ascending(&self.bound)?;
    ascending(&self.evidence)?;
    for (_, es) in &self.evidence {
      byte_count(es.len())?;
    }
    Ok(())
  }

  /// Serialize canonical data without sorting, dropping or truncating entries.
  pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
    self.check_wire()?;
    let mut out = vec![0xe8, 0x03, self.version, byte_count(self.bound.len())?];
    for (r, a) in &self.bound {
      out.push(r.index());
      out.extend_from_slice(a.as_bytes());
    }
    out.push(byte_count(self.evidence.len())?);
    for (r, es) in &self.evidence {
      out.extend_from_slice(&[r.index(), byte_count(es.len())?]);
      for e in es {
        match e {
          Evidence::DefEq => out.push(0),
          Evidence::Proof(a) => {
            out.push(1);
            out.extend_from_slice(a.as_bytes());
          },
        }
      }
    }
    Ok(out)
  }

  /// Decode exactly one canonical section, consuming all bytes.
  pub fn from_bytes(mut input: &[u8]) -> Result<Self, String> {
    if byte(&mut input)? != 0xe8 || byte(&mut input)? != 0x03 {
      return Err("role table: expected E8 03".into());
    }
    let version = byte(&mut input)?;
    let n = byte(&mut input)?;
    let mut bound = Vec::with_capacity(usize::from(n));
    for _ in 0..n {
      bound.push((role(&mut input)?, address(&mut input)?));
    }
    let m = byte(&mut input)?;
    let mut evidence = Vec::with_capacity(usize::from(m));
    for _ in 0..m {
      let r = role(&mut input)?;
      let k = byte(&mut input)?;
      let mut es = Vec::with_capacity(usize::from(k));
      for _ in 0..k {
        es.push(match byte(&mut input)? {
          0 => Evidence::DefEq,
          1 => Evidence::Proof(address(&mut input)?),
          _ => return Err("role table: unknown evidence tag".into()),
        });
      }
      evidence.push((r, es));
    }
    if !input.is_empty() {
      return Err("role table: trailing bytes".into());
    }
    let table = Self { version, bound, evidence };
    table.check_wire()?;
    Ok(table)
  }

  /// The literal class of a table that binds every role: BLAKE3 of
  /// [`LITERAL_CLASS_TAG`] followed by the addresses it binds to
  /// [`CLASS_ROLES`], in role order. Mirrors `Ix.ClaimContext.literalClassOf`.
  pub fn literal_class(&self) -> Result<Address, String> {
    if self.bound.len() != Role::ALL.len() {
      return Err(
        "literal class: the role table does not bind every role".into(),
      );
    }
    let mut bytes = LITERAL_CLASS_TAG.to_vec();
    for role in CLASS_ROLES {
      let (_, address) =
        self.bound.iter().find(|(r, _)| *r == role).ok_or_else(|| {
          format!(
            "literal class: the role table does not bind {}",
            role.lean_name()
          )
        })?;
      bytes.extend_from_slice(address.as_bytes());
    }
    Ok(Address::hash(&bytes))
  }
}

/// The roles the checker uses without a reference to them, in role order:
/// a `Nat` literal's type and constructor forms, a `String` literal's type and
/// constructor form, and the standard axioms the axiom policy admits as the
/// binding binds them (`propext`, `Classical.choice`, and `Quot.sound`, an axiom
/// record). Two bindings that bind these alike have the same literal
/// class, and typing transfers between them. Mirrors
/// `Ix.ClaimContext.classRoles`; a checker change that fabricates a reference
/// to another role must add it to both.
pub const CLASS_ROLES: [Role; 13] = [
  Role::Nat,
  Role::NatZero,
  Role::NatSucc,
  Role::List,
  Role::ListNil,
  Role::ListCons,
  Role::QuotSound,
  Role::String,
  Role::StringOfList,
  Role::Char,
  Role::CharOfNat,
  Role::Propext,
  Role::Choice,
];

/// The tag of a literal class preimage: `N4(0xE, 12)`, after the binding
/// section's `E8 03`.
pub const LITERAL_CLASS_TAG: [u8; 2] = [0xE8, 0x04];

#[cfg(test)]
mod tests;
