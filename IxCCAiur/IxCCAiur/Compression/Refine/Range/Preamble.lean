import IxCCAiur.Compression.WireBridge.Prim

/-! # The batch preamble of a range tree (`Refine.Range.Preamble`)

Shapes `10` and `12` of the aggregator read the preamble of an IxVM batch, the bytes that fix
the batch challenges (`Aggregation::aggr_load_preamble`, `stark_key::range::preamble_bytes`):

* a count and that many shard headers (`aggr_read_headers_n`): per header a count and that many
  active flags (`aggr_read_bits_n`), a count that must be `1` and one digest
  (`aggr_read_cap_n`), a count and that many log degrees (`aggr_read_bytes_n`), and the header's
  claims (`StarkVerifier::read_claims`);
* a count and that many messages (`aggr_read_messages_n`): a count and that many canonical words,
  then a canonical multiplicity;
* under stage-1 pinning a count and that many groups of rows of canonical extension elements
  (`aggr_read_pins_n`, `aggr_read_pin_rows_n`, `aggr_read_exts_n`); nothing without pinning;
* and nothing after that.

Every count is read with `ProofDeserialize::read_count`, which accepts every word whose top byte
is zero (`readCountLax`). `readPreambleLax pinning bytes` is that reader: it returns the
headers, messages and pinned values exactly when the deployed reader parses `bytes` without a
failure, and it is a function of the bytes, so two nodes of a range tree that read the same
preamble bytes read the same preamble. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire

/-- The deployed count reader (`ProofDeserialize::read_count`): a word whose top byte is zero,
as its value. -/
def readCountLax (s : ByteList) : ParseNat :=
  let r := readU64LE s
  if r.ok == 0 then { ok := 0, val := 0, rest := .nil }
  else if r.val.b7 == 0 then { ok := 1, val := WireBridge.u64Val r.val, rest := r.rest }
  else { ok := 0, val := 0, rest := .nil }

/-- `n` claims, each a count and that many canonical words (`StarkVerifier::read_claims_n`). -/
def readClaimsNLax (s : ByteList) : Nat → ParseU64ListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let rm := readCountLax s
    if rm.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let rv := readCanonicalU64VecN rm.rest rm.val
      if rv.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let t := readClaimsNLax rv.rest n
        { ok := t.ok, val := .cons rv.val t.val, rest := t.rest }

/-- A count and that many claims (`StarkVerifier::read_claims`), returning the bytes after
them. -/
def readClaimsLax (s : ByteList) : ParseU64ListList :=
  let rn := readCountLax s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readClaimsNLax rn.rest rn.val

/-- The parts of a batch the preamble fixes: headers, messages and the claimed values at `z₀`. -/
structure Preamble where
  headers : ShardHeaderList
  messages : BatchMessageList
  pinned : OpenedRound
  deriving DecidableEq

/-- A count, then that many bytes (`aggr_read_bits_n`, `aggr_read_bytes_n`). -/
def readU8VecLax (s : ByteList) : ParseNatList :=
  let rn := readCountLax s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readU8VecN rn.rest rn.val

/-- A count that must be `1`, then one digest (`aggr_read_cap_n` after the count check). -/
def readMerkleCapLax (s : ByteList) : ParseDigestList :=
  let rn := readCountLax s
  if rn.ok == 0 || rn.val != 1 then { ok := 0, val := .nil, rest := .nil }
  else
    let rd := readDigest rn.rest
    if rd.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else { ok := 1, val := .cons rd.val .nil, rest := rd.rest }

/-- One shard header (`Aggregation::aggr_read_header`). -/
def readShardHeaderLax (s : ByteList) : ParseShardHeader :=
  let bad : ParseShardHeader :=
    { ok := 0, val := { active := .nil, stage1 := .nil, logDegrees := .nil, claims := .nil },
      rest := .nil }
  let r0 := readU8VecLax s;          if r0.ok == 0 then bad else
  let r1 := readMerkleCapLax r0.rest; if r1.ok == 0 then bad else
  let r2 := readU8VecLax r1.rest;     if r2.ok == 0 then bad else
  let r3 := readClaimsLax r2.rest;    if r3.ok == 0 then bad else
  { ok := 1
    val := { active := r0.val, stage1 := r1.val, logDegrees := r2.val, claims := r3.val }
    rest := r3.rest }

/-- `n` shard headers (`Aggregation::aggr_read_headers_n`). -/
def readShardHeaderVecNLax (s : ByteList) : Nat → ParseShardHeaders
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readShardHeaderLax s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readShardHeaderVecNLax r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }

/-- One message (`Aggregation::aggr_read_message`): a count and that many canonical words
(`StarkVerifier::read_one_claim`), then a canonical multiplicity. -/
def readBatchMessageLax (s : ByteList) : ParseBatchMessage :=
  let bad : ParseBatchMessage :=
    { ok := 0, val := { args := .nil, multiplicity := u64Zero }, rest := .nil }
  let rn := readCountLax s; if rn.ok == 0 then bad else
  let r0 := readCanonicalU64VecN rn.rest rn.val; if r0.ok == 0 then bad else
  let r1 := readU64LE r0.rest; if r1.ok == 0 || glLtPBytes r1.val == 0 then bad else
  { ok := 1, val := { args := r0.val, multiplicity := r1.val }, rest := r1.rest }

/-- `n` messages (`Aggregation::aggr_read_messages_n`). -/
def readBatchMessageVecNLax (s : ByteList) : Nat → ParseBatchMessages
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readBatchMessageLax s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readBatchMessageVecNLax r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }

/-- A count, then that many canonical extension elements (`aggr_read_exts_n`). -/
def readExtVecLax (s : ByteList) : ParseExtList :=
  let rn := readCountLax s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readExtVecN rn.rest rn.val

/-- `n` rows of extension elements, each a count and its elements (`aggr_read_pin_rows_n`). -/
def readExtVecVecNLax (s : ByteList) : Nat → ParseExtListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtVecLax s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readExtVecVecNLax r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }

/-- `n` groups of rows, each a count and its rows (`aggr_read_pins_n`). -/
def readOpenedRoundNLax (s : ByteList) : Nat → ParseOpenedRound
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let rm := readCountLax s
    if rm.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let r := readExtVecVecNLax rm.rest rm.val
      if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let t := readOpenedRoundNLax r.rest n
        { ok := t.ok, val := .cons r.val t.val, rest := t.rest }

/-- The claimed values at `z₀`: none without pinning, a count and that many groups under
pinning; any other pinning flag has no reader. -/
def readPinnedLax (pinning : Nat) (s : ByteList) : ParseOpenedRound :=
  if pinning == 0 then { ok := 1, val := .nil, rest := s }
  else if pinning == 1 then
    let rn := readCountLax s
    if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else readOpenedRoundNLax rn.rest rn.val
  else { ok := 0, val := .nil, rest := .nil }

/-- **The preamble reader** (`Aggregation::aggr_load_preamble` after the hash check): headers,
messages and the pinned values, with no bytes left. -/
def readPreambleLax (pinning : Nat) (s : ByteList) : Option Preamble :=
  let rnh := readCountLax s
  if rnh.ok == 0 then none else
  let rh := readShardHeaderVecNLax rnh.rest rnh.val
  if rh.ok == 0 then none else
  let rnm := readCountLax rh.rest
  if rnm.ok == 0 then none else
  let rm := readBatchMessageVecNLax rnm.rest rnm.val
  if rm.ok == 0 then none else
  let rp := readPinnedLax pinning rm.rest
  if rp.ok == 0 then none else
  match rp.rest with
  | .cons _ _ => none
  | .nil => some { headers := rh.val, messages := rm.val, pinned := rp.val }

end Refine.Range
