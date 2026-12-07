import IxCK.Ixon.Canonical

/-! # Canonical per-record reading contract (`Ixon.Verify.Canonical.Reads`)

Extracted from `IxCK/Ixon/Verify/Canonical.lean` (definitions only, without the
codec verification proof tree). -/

namespace Ixon.Verify.Canonical

open Ixon

/-- The per-record canonical contract: `bytes` is exactly the serialization of
a wire-well-formed constant whose binder data and modes are in canonical form,
within the byte and aggregate universe-node limits. Canonicality here is byte
spelling, the binder data's spelling and the record-level mode rule (no theorem
asserts anything); it asserts nothing about mutual-block order, typing, or
address authentication. -/
structure Reads (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) (constant : Constant) : Prop where
  wire : constant.wireWF
  encoded : serConstant constant = bytes
  bytesFit : bytes.size ≤ maxBytes
  nodesFit : Bounded.univNodes constant.univs ≤ maxUnivNodes
  binders : constant.bindersCanonical = true
  modes : constant.modesCanonical = true

end Ixon.Verify.Canonical
