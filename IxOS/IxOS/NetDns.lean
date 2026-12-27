import IxOS.NetPacket

/-!
# Verified RFC 1035 DNS Wire Protocol Codec & Compression-Loop-Safe Parser (`IxOS.NetDns`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) RFC 1035 DNS wire protocol encoder and
fail-closed, compression-loop-safe decoder for IxOS, suitable for direct `IxCC` compilation
and bare-metal UDP/IPv4 DNS resolution.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero FFI; all theorems
depend exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Covered RFC 1035 Components & Guarantees

1. **DNS Header & Flags (§4.1.1, 12 bytes)**:
   `DnsFlags`, `DnsHeader`, `encodeDnsHeader`, `decodeDnsHeader`, lossless roundtrip for valid
   4-bit `opcode`/`rcode` flags, exact 12-byte wire length, and fail-closed short-input rejection.
2. **Domain Name Codec & Compression-Loop-Safe Decoder (§4.1.4)**:
   `DnsLabel`, `DnsName`, `ValidLabel`, `dnsNameWireLen`, `ValidDnsName`, `encodeDnsName`,
   and full-packet compression-aware `decodeDnsNameAt` enforcing:
   - strict backward-pointer monotonicity (`ptr < cur`, `ptr < minJumpBound`, `ptr < packet.length`),
     structurally guaranteeing cycle freedom (rejecting self-pointers, mutual loops, and
     label-then-backpointer cycles for all fuel values);
   - rejection of reserved label tag bits (`0x40` / `0x80`, lengths `64..191`);
   - enforcement of the RFC 1035 255-octet uncompressed wire-length bound (`decodeDnsNameAt_valid`);
   - explicit fuel bound (`fuel = 0` fails closed).
3. **Questions, Resource Records & Full Messages (§4.1.2–§4.1.3, RFC 3596 AAAA, RFC 6891 EDNS0)**:
   `DnsQType` (including `.aaaa = 28`, `.opt = 41`), `DnsQuestion`, `DnsRData` (`.a`, `.aaaa`,
   `.cname`, `.raw`), `DnsRR`, `DnsMessage`, `Edns0Opt`, `encodeDnsMessage`, `decodeDnsMessage`,
   `encodeDnsMessageWithEdns0`, `decodeDnsMessageWithEdns0`, `mkStandardQuery`, `mkAResponse`,
   `mkAaaaResponse`, with verified end-to-end roundtrips (`decodeDnsMessage_encodeDnsMessage`,
   `decodeDnsMessage_mkAaaaResponse`, `Edns0Opt.ofRR_toRR`,
   `decodeDnsMessageWithEdns0_encodeDnsMessageWithEdns0`) and fail-closed rejection of short
   packets, invalid `A`/`AAAA` record lengths (`rdlength ≠ 4` / `rdlength ≠ 16`), malformed or
   duplicate EDNS0 `OPT` records, truncated records, trailing garbage, and compression loops.
-/

set_option autoImplicit false

namespace IxOS.NetDns

open IxOS.NetPacket

/-! ## 0. Packet-Offset Reading & Byte-Slicing Helpers -/

/-- Slice `len` bytes starting at byte offset `start` inside `packet`, failing closed if
`start + len > packet.length`. -/
def sliceBytes (packet : List UInt8) (start len : Nat) : Option (List UInt8) :=
  if start + len ≤ packet.length then
    some ((packet.drop start).take len)
  else
    none

/-- Read a big-endian `UInt16` at byte offset `off` inside `packet`, returning `(value, off + 2)`. -/
def readU16At (packet : List UInt8) (off : Nat) : Option (UInt16 × Nat) :=
  match u16OfBe (packet.drop off) with
  | some (v, _) => some (v, off + 2)
  | none        => none

/-- Read a big-endian `UInt32` at byte offset `off` inside `packet`, returning `(value, off + 4)`. -/
def readU32At (packet : List UInt8) (off : Nat) : Option (UInt32 × Nat) :=
  match u32OfBe (packet.drop off) with
  | some (v, _) => some (v, off + 4)
  | none        => none

private theorem list_getElem?_append_exact (pre : List UInt8) (b : UInt8) (post : List UInt8) :
    (pre ++ b :: post)[pre.length]? = some b := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ, ih]

theorem sliceBytes_append (pre mid post : List UInt8) :
    sliceBytes (pre ++ mid ++ post) pre.length mid.length = some mid := by
  unfold sliceBytes
  have hle : pre.length + mid.length ≤ (pre ++ (mid ++ post)).length := by
    simp only [List.length_append]
    omega
  simp only [List.append_assoc, hle, ↓reduceIte, List.drop_left, List.take_left]

theorem sliceBytes_some_length (packet : List UInt8) (start len : Nat) (xs : List UInt8)
    (h : sliceBytes packet start len = some xs) :
    xs.length = len ∧ start + len ≤ packet.length := by
  unfold sliceBytes at h
  split at h
  · rename_i hle
    injection h with hxs
    subst hxs
    refine ⟨?_, hle⟩
    simp only [List.length_take, List.length_drop]
    omega
  · cases h

theorem readU16At_append (pre post : List UInt8) (v : UInt16) :
    readU16At (pre ++ u16ToBe v ++ post) pre.length = some (v, pre.length + 2) := by
  unfold readU16At
  rw [List.append_assoc, List.drop_left, u16OfBe_u16ToBe]

theorem readU32At_append (pre post : List UInt8) (v : UInt32) :
    readU32At (pre ++ u32ToBe v ++ post) pre.length = some (v, pre.length + 4) := by
  unfold readU32At
  rw [List.append_assoc, List.drop_left, u32OfBe_u32ToBe]

private theorem u8_and_0xC0_toNat (b : UInt8) :
    (b &&& 0xC0).toNat = (b.toNat / 64) * 64 := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have h192 : (0xC0 : UInt8).toNat = 192 := rfl
  rw [UInt8.toNat_and, h192]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    have hmul : ((b.toNat / 64) * 64) % 2 = 0 := by omega
    simp [Nat.testBit, hmul]
  | succ i1 =>
    cases i1 with
    | zero =>
      have hmul : (((b.toNat / 64) * 64) / 2) % 2 = 0 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul]
    | succ i2 =>
      cases i2 with
      | zero =>
        have hmul : (((b.toNat / 64) * 64) / 4) % 2 = 0 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul]
      | succ i3 =>
        cases i3 with
        | zero =>
          have hmul : (((b.toNat / 64) * 64) / 8) % 2 = 0 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul]
        | succ i4 =>
          cases i4 with
          | zero =>
            have hmul : (((b.toNat / 64) * 64) / 16) % 2 = 0 := by omega
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul]
          | succ i5 =>
            cases i5 with
            | zero =>
              have hmul : (((b.toNat / 64) * 64) / 32) % 2 = 0 := by omega
              simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul]
            | succ i6 =>
              cases i6 with
              | zero =>
                have hc : Nat.testBit 192 6 = true := rfl
                rw [hc, Bool.and_true]
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
                have hdiv : (b.toNat / 64) * 64 / 2 ^ 6 = b.toNat / 2 ^ 6 := by omega
                rw [hdiv]
              | succ i7 =>
                cases i7 with
                | zero =>
                  have hc : Nat.testBit 192 7 = true := rfl
                  rw [hc, Bool.and_true]
                  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have hdiv : (b.toNat / 64) * 64 / 2 ^ 7 = b.toNat / 2 ^ 7 := by omega
                  rw [hdiv]
                | succ i8 =>
                  have hpow192 : 192 < 2 ^ (i8 + 8) := by
                    have h8 : 2 ^ 8 ≤ 2 ^ (i8 + 8) := Nat.pow_le_pow_right (by omega) (by omega)
                    omega
                  have hpowMul : (b.toNat / 64) * 64 < 2 ^ (i8 + 8) := by
                    have h8 : 2 ^ 8 ≤ 2 ^ (i8 + 8) := Nat.pow_le_pow_right (by omega) (by omega)
                    omega
                  rw [Nat.testBit_lt_two_pow hpow192, Bool.and_false,
                      Nat.testBit_lt_two_pow hpowMul]

private theorem u8_and_0x3F_toNat (b : UInt8) :
    (b &&& 0x3F).toNat = b.toNat % 64 := by
  have h63 : (0x3F : UInt8).toNat = 63 := rfl
  rw [UInt8.toNat_and, h63]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem u8_ptr_eq_bitwise (b0 b1 : UInt8) (h : 192 ≤ b0.toNat) :
    (b0.toNat - 192) * 256 + b1.toNat = (b0 &&& 0x3F).toNat * 256 + b1.toNat := by
  have hlt : b0.toNat < 256 := b0.toBitVec.isLt
  rw [u8_and_0x3F_toNat]
  have : b0.toNat % 64 = b0.toNat - 192 := by omega
  rw [this]

/-! ## 1. DNS Header & Flags (RFC 1035 §4.1.1, 12 Bytes) -/

/-- Fixed RFC 1035 DNS header length in bytes (`12`). -/
def dnsHeaderLen : Nat := 12

/-- RFC 1035 §4.1.1 16-bit DNS header flags word.
`opcode` and `rcode` are 4-bit unsigned fields (`< 16`); reserved `Z` bits (bits 6..4)
are encoded as zero. -/
structure DnsFlags where
  qr     : Bool := false
  opcode : UInt8 := 0
  aa     : Bool := false
  tc     : Bool := false
  rd     : Bool := false
  ra     : Bool := false
  rcode  : UInt8 := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Well-formedness predicate for `DnsFlags`: both 4-bit fields fit in `0..15`. -/
def DnsFlags.Valid (f : DnsFlags) : Prop :=
  f.opcode.toNat < 16 ∧ f.rcode.toNat < 16

/-- Pack `DnsFlags` into its RFC 1035 §4.1.1 big-endian 16-bit flags word:
`[QR:15 | OPCODE:14..11 | AA:10 | TC:9 | RD:8 | RA:7 | Z(0):6..4 | RCODE:3..0]`. -/
def DnsFlags.toUInt16 (f : DnsFlags) : UInt16 :=
  UInt16.ofNat (
    (if f.qr then 0x8000 else 0) +
    ((f.opcode.toNat % 16) * 2048) +
    (if f.aa then 0x0400 else 0) +
    (if f.tc then 0x0200 else 0) +
    (if f.rd then 0x0100 else 0) +
    (if f.ra then 0x0080 else 0) +
    (f.rcode.toNat % 16))

/-- Unpack an RFC 1035 §4.1.1 16-bit flags word into `DnsFlags`. -/
def DnsFlags.ofUInt16 (w : UInt16) : DnsFlags :=
  let n := w.toNat
  { qr     := (n / 32768) % 2 == 1
    opcode := UInt8.ofNat ((n / 2048) % 16)
    aa     := (n / 1024) % 2 == 1
    tc     := (n / 512) % 2 == 1
    rd     := (n / 256) % 2 == 1
    ra     := (n / 128) % 2 == 1
    rcode  := UInt8.ofNat (n % 16) }

/-- RFC 1035 §4.1.1 12-byte DNS message header. -/
structure DnsHeader where
  id      : UInt16
  flags   : DnsFlags
  qdCount : UInt16 := 0
  anCount : UInt16 := 0
  nsCount : UInt16 := 0
  arCount : UInt16 := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode a `DnsHeader` into exactly 12 big-endian wire bytes. -/
def encodeDnsHeader (h : DnsHeader) : List UInt8 :=
  u16ToBe h.id ++
  u16ToBe h.flags.toUInt16 ++
  u16ToBe h.qdCount ++
  u16ToBe h.anCount ++
  u16ToBe h.nsCount ++
  u16ToBe h.arCount

/-- Decode a 12-byte RFC 1035 DNS header from the front of a byte stream.
Fails closed if fewer than 12 bytes are present. -/
def decodeDnsHeader (bs : List UInt8) : Option (DnsHeader × List UInt8) :=
  match takeBytes 12 bs with
  | none => none
  | some (hdrBytes, rest) =>
    match hdrBytes with
    | [id0, id1, fl0, fl1, qd0, qd1, an0, an1, ns0, ns1, ar0, ar1] =>
      some ({ id      := u16OfBeBytes id0 id1
              flags   := DnsFlags.ofUInt16 (u16OfBeBytes fl0 fl1)
              qdCount := u16OfBeBytes qd0 qd1
              anCount := u16OfBeBytes an0 an1
              nsCount := u16OfBeBytes ns0 ns1
              arCount := u16OfBeBytes ar0 ar1 }, rest)
    | _ => none

theorem DnsFlags.ofUInt16_valid (w : UInt16) : (DnsFlags.ofUInt16 w).Valid := by
  unfold DnsFlags.Valid DnsFlags.ofUInt16
  dsimp only
  constructor
  · rw [UInt8.toNat_ofNat']
    have hlt : (w.toNat / 2048) % 16 < 16 := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlt
  · rw [UInt8.toNat_ofNat']
    have hlt : w.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlt

private theorem dnsFlags_word_fields (bQr op bAa bTc bRd bRa rc : Nat)
    (hQr : bQr < 2) (hop : op < 16) (hAa : bAa < 2) (hTc : bTc < 2)
    (hRd : bRd < 2) (hRa : bRa < 2) (hrc : rc < 16) :
    let w := bQr * 32768 + op * 2048 + bAa * 1024 + bTc * 512 + bRd * 256 + bRa * 128 + rc
    w < 65536 ∧
    (w / 32768) % 2 = bQr ∧
    (w / 2048) % 16 = op ∧
    (w / 1024) % 2 = bAa ∧
    (w / 512) % 2 = bTc ∧
    (w / 256) % 2 = bRd ∧
    (w / 128) % 2 = bRa ∧
    w % 16 = rc := by
  dsimp only
  omega

theorem DnsFlags.ofUInt16_toUInt16 (f : DnsFlags) (hv : f.Valid) :
    DnsFlags.ofUInt16 f.toUInt16 = f := by
  rcases f with ⟨qr, opcode, aa, tc, rd, ra, rcode⟩
  rcases hv with ⟨hop, hrc⟩
  dsimp only at hop hrc
  have hEqQr : (if qr then 0x8000 else 0) = (if qr then 1 else 0) * 32768 := by cases qr <;> rfl
  have hEqAa : (if aa then 0x0400 else 0) = (if aa then 1 else 0) * 1024 := by cases aa <;> rfl
  have hEqTc : (if tc then 0x0200 else 0) = (if tc then 1 else 0) * 512 := by cases tc <;> rfl
  have hEqRd : (if rd then 0x0100 else 0) = (if rd then 1 else 0) * 256 := by cases rd <;> rfl
  have hEqRa : (if ra then 0x0080 else 0) = (if ra then 1 else 0) * 128 := by cases ra <;> rfl
  have hQr : (if qr then 1 else 0) < 2 := by cases qr <;> decide
  have hAa : (if aa then 1 else 0) < 2 := by cases aa <;> decide
  have hTc : (if tc then 1 else 0) < 2 := by cases tc <;> decide
  have hRd : (if rd then 1 else 0) < 2 := by cases rd <;> decide
  have hRa : (if ra then 1 else 0) < 2 := by cases ra <;> decide
  obtain ⟨hlt, fQr, fOp, fAa, fTc, fRd, fRa, fRc⟩ :=
    dnsFlags_word_fields
      (if qr then 1 else 0) opcode.toNat (if aa then 1 else 0) (if tc then 1 else 0)
      (if rd then 1 else 0) (if ra then 1 else 0) rcode.toNat
      hQr hop hAa hTc hRd hRa hrc
  have hnat :
      (DnsFlags.toUInt16 ⟨qr, opcode, aa, tc, rd, ra, rcode⟩).toNat =
        (if qr then 1 else 0) * 32768 + opcode.toNat * 2048 +
          (if aa then 1 else 0) * 1024 + (if tc then 1 else 0) * 512 +
          (if rd then 1 else 0) * 256 + (if ra then 1 else 0) * 128 + rcode.toNat := by
    unfold DnsFlags.toUInt16
    dsimp only
    rw [hEqQr, hEqAa, hEqTc, hEqRd, hEqRa,
        Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt hrc,
        UInt16.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  unfold DnsFlags.ofUInt16
  dsimp only
  rw [hnat, fQr, fOp, fAa, fTc, fRd, fRa, fRc]
  congr 1
  · cases qr <;> rfl
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · cases aa <;> rfl
  · cases tc <;> rfl
  · cases rd <;> rfl
  · cases ra <;> rfl
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- RFC 1035 standard recursive query flags (`RD = 1`) encode to `0x0100`. -/
theorem DnsFlags.standardQuery_toUInt16 :
    ({ rd := true } : DnsFlags).toUInt16 = 0x0100 := rfl

/-- RFC 1035 standard recursive response flags (`QR = 1, RD = 1, RA = 1`) encode to `0x8180`. -/
theorem DnsFlags.standardResponse_toUInt16 :
    ({ qr := true, rd := true, ra := true } : DnsFlags).toUInt16 = 0x8180 := rfl

theorem encodeDnsHeader_length (h : DnsHeader) : (encodeDnsHeader h).length = 12 := by
  simp [encodeDnsHeader, u16ToBe]

theorem decodeDnsHeader_encodeDnsHeader (h : DnsHeader) (rest : List UInt8)
    (hv : h.flags.Valid) :
    decodeDnsHeader (encodeDnsHeader h ++ rest) = some (h, rest) := by
  have htake : takeBytes 12 (encodeDnsHeader h ++ rest) = some (encodeDnsHeader h, rest) := by
    rw [← encodeDnsHeader_length h]
    exact takeBytes_append (encodeDnsHeader h) rest
  unfold decodeDnsHeader
  rw [htake]
  rcases h with ⟨id, flags, qdCount, anCount, nsCount, arCount⟩
  dsimp only at hv
  simp only [encodeDnsHeader, u16ToBe, List.cons_append, List.nil_append,
    u16OfBeBytes_roundtrip, DnsFlags.ofUInt16_toUInt16 flags hv]

theorem decodeDnsHeader_rejects_short (bs : List UInt8) (h : bs.length < 12) :
    decodeDnsHeader bs = none := by
  unfold decodeDnsHeader
  rw [takeBytes_short 12 bs h]

/-! ## 2. RFC 1035 Domain Name Codec & Compression-Loop-Safe Decoder (§4.1.4) -/

/-- A single DNS domain label (raw octets; RFC 1035 restricts length to `1..63`). -/
abbrev DnsLabel := List UInt8

/-- A DNS domain name represented as its sequence of labels (root `.` is `[]`). -/
abbrev DnsName := List DnsLabel

/-- RFC 1035 §2.3.4 label length invariant: `1 ≤ l.length ≤ 63`. -/
def ValidLabel (l : DnsLabel) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63

/-- Uncompressed RFC 1035 wire byte length of a domain name: each label contributes
`1 + l.length` bytes, plus `1` byte for the terminating `0x00` root label. -/
def dnsNameWireLen : DnsName → Nat
  | []      => 1
  | l :: ls => 1 + l.length + dnsNameWireLen ls

/-- RFC 1035 §2.3.4 domain name invariant: every label has length `1..63` and the total
uncompressed wire representation is at most `255` octets. -/
def ValidDnsName (name : DnsName) : Prop :=
  (∀ l ∈ name, ValidLabel l) ∧ dnsNameWireLen name ≤ 255

/-- Encode a `DnsName` into uncompressed RFC 1035 length-prefixed labels terminated by `0x00`. -/
def encodeDnsName : DnsName → List UInt8
  | []      => [0]
  | l :: ls => UInt8.ofNat l.length :: l ++ encodeDnsName ls

theorem dnsNameWireLen_pos (name : DnsName) : 1 ≤ dnsNameWireLen name := by
  cases name with
  | nil => simp [dnsNameWireLen]
  | cons l ls =>
    have := dnsNameWireLen_pos ls
    simp [dnsNameWireLen]
    omega

theorem encodeDnsName_length (name : DnsName) :
    (encodeDnsName name).length = dnsNameWireLen name := by
  induction name with
  | nil => rfl
  | cons l ls ih =>
    simp only [encodeDnsName, dnsNameWireLen, List.cons_append, List.length_cons,
      List.length_append, ih]
    omega

theorem ValidDnsName.length_lt_256 {name : DnsName} (hv : ValidDnsName name) :
    name.length < 256 := by
  have hbound : ∀ ns : DnsName, (∀ l ∈ ns, ValidLabel l) → 2 * ns.length + 1 ≤ dnsNameWireLen ns := by
    intro ns
    induction ns with
    | nil =>
      intro _
      simp [dnsNameWireLen]
    | cons l ls ih =>
      intro hall
      have hl : ValidLabel l := hall l (by simp)
      have hls : ∀ x ∈ ls, ValidLabel x := fun x hx => hall x (by simp [hx])
      have hrec := ih hls
      simp only [List.length_cons, dnsNameWireLen]
      have : 1 ≤ l.length := hl.1
      omega
  have h1 := hbound name hv.1
  have h2 := hv.2
  omega

/-- Internal recursive RFC 1035 §4.1.4 compression-aware domain name decoder.

Maintains:
- `cur`: current byte offset in `packet`;
- `wireLen`: uncompressed wire bytes already consumed before `cur`;
- `minJumpBound`: strict upper bound on any subsequent compression pointer target.
  Initialized to the starting `offset` and updated to `ptr` on every pointer jump, enforcing
  strictly decreasing pointer targets (`ptr < minJumpBound`, `ptr < cur`, `ptr < packet.length`)
  so no compression cycle (self-pointer, mutual loop, or label-then-backpointer cycle) can ever
  be followed;
- `fuel`: explicit step budget (returns `none` at `0`).

Note on tag decoding: for any byte `b0 : UInt8`,
- `b0.toNat = 0` is the `0x00` root terminator;
- `1 ≤ b0.toNat ≤ 63` is equivalent to `b0 ≠ 0 ∧ (b0 &&& 0xC0) = 0` (normal label);
- `192 ≤ b0.toNat` is equivalent to `(b0 &&& 0xC0) = 0xC0` (compression pointer, with 14-bit
  target `(b0.toNat - 192) * 256 + b1.toNat = ((b0 &&& 0x3F).toNat <<< 8) ||| b1.toNat`);
- `64 ≤ b0.toNat ≤ 191` corresponds to reserved label tag bits `0x40` / `0x80` (rejected).

Returns `(decodedLabels, nextOffsetAfterOriginalName)`. -/
def decodeDnsNameAux
    (packet : List UInt8)
    (cur : Nat)
    (wireLen : Nat)
    (minJumpBound : Nat) : Nat → Option (DnsName × Nat)
  | 0 => none
  | fuel + 1 =>
    match packet[cur]? with
    | none => none
    | some b0 =>
      let b0n := b0.toNat
      if b0n == 0 then
        if wireLen + 1 ≤ 255 then
          some ([], cur + 1)
        else
          none
      else if b0n < 64 then
        if wireLen + 1 + b0n < 255 then
          match sliceBytes packet (cur + 1) b0n with
          | none => none
          | some label =>
            match decodeDnsNameAux packet (cur + 1 + b0n) (wireLen + 1 + b0n) minJumpBound fuel with
            | none => none
            | some (restLabels, nextOff) => some (label :: restLabels, nextOff)
        else
          none
      else if 192 ≤ b0n then
        match packet[cur + 1]? with
        | none => none
        | some b1 =>
          let ptr := (b0n - 192) * 256 + b1.toNat
          if ptr < packet.length && ptr < cur && ptr < minJumpBound then
            match decodeDnsNameAux packet ptr wireLen ptr fuel with
            | none => none
            | some (labels, _afterTarget) => some (labels, cur + 2)
          else
            none
      else
        none

/-- Decode a (possibly RFC 1035 §4.1.4 pointer-compressed) DNS domain name starting at byte
`offset` in `packet` with step budget `fuel`.

Returns `(decodedLabels, nextOffsetAfterOriginalName)`. Fails closed on fuel exhaustion,
out-of-bounds offsets or pointers, non-backward/cyclic pointers, reserved label tags (`0x40`/`0x80`),
or uncompressed wire lengths exceeding `255` octets. -/
def decodeDnsNameAt (packet : List UInt8) (offset : Nat) (fuel : Nat) :
    Option (DnsName × Nat) :=
  decodeDnsNameAux packet offset 0 offset fuel

private theorem decodeDnsNameAux_encodeDnsName
    (name : DnsName) (pre post : List UInt8) (wireLen minJumpBound fuel : Nat)
    (hlabels : ∀ l ∈ name, ValidLabel l)
    (hlen : wireLen + dnsNameWireLen name ≤ 255)
    (hfuel : name.length < fuel) :
    decodeDnsNameAux (pre ++ encodeDnsName name ++ post) pre.length wireLen minJumpBound fuel =
      some (name, pre.length + (encodeDnsName name).length) := by
  induction name generalizing pre wireLen fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold decodeDnsNameAux
      have hget : (pre ++ encodeDnsName [] ++ post)[pre.length]? = some 0 := by
        rw [encodeDnsName, List.append_assoc]
        exact list_getElem?_append_exact pre 0 post
      rw [hget]
      have hle : wireLen + 1 ≤ 255 := by
        simp [dnsNameWireLen] at hlen
        omega
      simp [encodeDnsName, hle]
  | cons l ls ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hl : ValidLabel l := hlabels l (by simp)
      have hls : ∀ x ∈ ls, ValidLabel x := fun x hx => hlabels x (by simp [hx])
      have hl1 : 1 ≤ l.length := hl.1
      have hl63 : l.length ≤ 63 := hl.2
      have hfuel' : ls.length < fuel' := by simp at hfuel; omega
      have hlsPos : 1 ≤ dnsNameWireLen ls := dnsNameWireLen_pos ls
      have hwireStep : wireLen + 1 + l.length < 255 := by
        simp [dnsNameWireLen] at hlen
        omega
      have hwireNext : (wireLen + 1 + l.length) + dnsNameWireLen ls ≤ 255 := by
        simp [dnsNameWireLen] at hlen
        omega
      let b0 : UInt8 := UInt8.ofNat l.length
      have hb0Nat : b0.toNat = l.length := by
        dsimp [b0]
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hlNe0 : (l.length == 0) = false := beq_false_of_ne (by omega)
      have hlLt64 : l.length < 64 := by omega
      have hget : (pre ++ encodeDnsName (l :: ls) ++ post)[pre.length]? = some b0 := by
        have hrew : pre ++ encodeDnsName (l :: ls) ++ post =
            pre ++ b0 :: (l ++ encodeDnsName ls ++ post) := by
          simp [encodeDnsName, b0, List.append_assoc]
        rw [hrew]
        exact list_getElem?_append_exact pre b0 (l ++ encodeDnsName ls ++ post)
      have hslice : sliceBytes (pre ++ encodeDnsName (l :: ls) ++ post) (pre.length + 1) l.length =
          some l := by
        have hrew : pre ++ encodeDnsName (l :: ls) ++ post =
            (pre ++ [b0]) ++ l ++ (encodeDnsName ls ++ post) := by
          simp [encodeDnsName, b0, List.append_assoc]
        have hpre1 : (pre ++ [b0]).length = pre.length + 1 := by simp
        rw [hrew, ← hpre1]
        exact sliceBytes_append (pre ++ [b0]) l (encodeDnsName ls ++ post)
      have hrec :
          decodeDnsNameAux (pre ++ encodeDnsName (l :: ls) ++ post)
            (pre.length + 1 + l.length) (wireLen + 1 + l.length) minJumpBound fuel' =
          some (ls, pre.length + 1 + l.length + (encodeDnsName ls).length) := by
        have hrew : pre ++ encodeDnsName (l :: ls) ++ post =
            (pre ++ [b0] ++ l) ++ encodeDnsName ls ++ post := by
          simp [encodeDnsName, b0, List.append_assoc]
        have hpreL : (pre ++ [b0] ++ l).length = pre.length + 1 + l.length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hrew, ← hpreL]
        have hih := ih (pre ++ [b0] ++ l) (wireLen + 1 + l.length) fuel' hls hwireNext hfuel'
        rw [hih, hpreL]
      unfold decodeDnsNameAux
      rw [hget]
      dsimp only
      rw [hb0Nat]
      simp only [hlNe0, Bool.false_eq_true, ↓reduceIte, hlLt64, hwireStep]
      rw [hslice, hrec]
      simp only [encodeDnsName, List.cons_append, List.length_cons, List.length_append]
      congr 2
      omega

/-- General roundtrip for `decodeDnsNameAt` on any valid uncompressed domain name with sufficient
fuel (`name.length < fuel`). -/
theorem decodeDnsNameAt_encodeDnsName_of_fuel
    (prefixBytes suffixBytes : List UInt8) (name : DnsName) (fuel : Nat)
    (hv : ValidDnsName name) (hfuel : name.length < fuel) :
    decodeDnsNameAt (prefixBytes ++ encodeDnsName name ++ suffixBytes) prefixBytes.length fuel =
      some (name, prefixBytes.length + (encodeDnsName name).length) := by
  unfold decodeDnsNameAt
  exact decodeDnsNameAux_encodeDnsName name prefixBytes suffixBytes 0 prefixBytes.length fuel
    hv.1 (by simp [hv.2]) hfuel

/-- Headline RFC 1035 domain-name codec roundtrip at standard fuel `256`. -/
theorem decodeDnsNameAt_encodeDnsName
    (prefixBytes suffixBytes : List UInt8) (name : DnsName)
    (hv : ValidDnsName name) :
    decodeDnsNameAt (prefixBytes ++ encodeDnsName name ++ suffixBytes) prefixBytes.length 256 =
      some (name, prefixBytes.length + (encodeDnsName name).length) :=
  decodeDnsNameAt_encodeDnsName_of_fuel prefixBytes suffixBytes name 256 hv hv.length_lt_256

private theorem decodeDnsNameAux_valid
    (packet : List UInt8) (cur wireLen minJumpBound fuel : Nat)
    (name : DnsName) (nextOff : Nat)
    (h : decodeDnsNameAux packet cur wireLen minJumpBound fuel = some (name, nextOff)) :
    (∀ l ∈ name, ValidLabel l) ∧ wireLen + dnsNameWireLen name ≤ 255 ∧ nextOff ≤ packet.length := by
  induction fuel generalizing cur wireLen minJumpBound name nextOff with
  | zero =>
    simp [decodeDnsNameAux] at h
  | succ fuel' ih =>
    unfold decodeDnsNameAux at h
    cases hget : packet[cur]? with
    | none => rw [hget] at h; cases h
    | some b0 =>
      rw [hget] at h
      dsimp only at h
      have hcurLt : cur < packet.length := by
        cases hc : decide (cur < packet.length) with
        | true => exact decide_eq_true_eq.mp hc
        | false =>
          have hge : packet.length ≤ cur := by
            have := of_decide_eq_false hc
            omega
          rw [List.getElem?_eq_none hge] at hget
          cases hget
      cases hzero : (b0.toNat == 0) with
      | true =>
        simp only [hzero, ↓reduceIte] at h
        split at h
        · rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨(fun _ hmem => by cases hmem), ?_, by omega⟩
          simp only [dnsNameWireLen]
          exact hle
        · cases h
      | false =>
        simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
        have hb0Pos : 1 ≤ b0.toNat := by
          have hne0 : b0.toNat ≠ 0 := by
            intro hz
            rw [hz] at hzero
            cases hzero
          omega
        split at h
        · rename_i hlt64
          split at h
          · rename_i hwireLt
            cases hslice : sliceBytes packet (cur + 1) b0.toNat with
            | none => rw [hslice] at h; cases h
            | some label =>
              rw [hslice] at h
              cases hrec : decodeDnsNameAux packet (cur + 1 + b0.toNat) (wireLen + 1 + b0.toNat)
                  minJumpBound fuel' with
              | none => rw [hrec] at h; cases h
              | some p =>
                rw [hrec] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hlabLen, _⟩ := sliceBytes_some_length packet (cur + 1) b0.toNat label hslice
                obtain ⟨hrecLabels, hrecWire, hrecOff⟩ := ih _ _ _ p.1 p.2 hrec
                refine ⟨?_, ?_, hrecOff⟩
                · intro x hx
                  cases hx with
                  | head => exact ⟨by omega, by omega⟩
                  | tail _ hmem => exact hrecLabels x hmem
                · simp only [dnsNameWireLen]
                  omega
          · cases h
        · split at h
          · cases hget1 : packet[cur + 1]? with
            | none => rw [hget1] at h; cases h
            | some b1 =>
              rw [hget1] at h
              dsimp only at h
              have hcur1Lt : cur + 1 < packet.length := by
                cases hc : decide (cur + 1 < packet.length) with
                | true => exact decide_eq_true_eq.mp hc
                | false =>
                  have hge : packet.length ≤ cur + 1 := by
                    have := of_decide_eq_false hc
                    omega
                  rw [List.getElem?_eq_none hge] at hget1
                  cases hget1
              split at h
              · cases hrec : decodeDnsNameAux packet
                    ((b0.toNat - 192) * 256 + b1.toNat) wireLen
                    ((b0.toNat - 192) * 256 + b1.toNat) fuel' with
                | none => rw [hrec] at h; cases h
                | some p =>
                  rw [hrec] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hrecLabels, hrecWire, _⟩ := ih _ _ _ p.1 p.2 hrec
                  exact ⟨hrecLabels, hrecWire, by omega⟩
              · cases h
          · cases h

/-- Soundness of `decodeDnsNameAt`: every accepted domain name satisfies `ValidDnsName`
(every label has length `1..63` and uncompressed wire length `≤ 255`) and `nextOff ≤ packet.length`. -/
theorem decodeDnsNameAt_valid
    (packet : List UInt8) (offset fuel : Nat) (name : DnsName) (nextOff : Nat)
    (h : decodeDnsNameAt packet offset fuel = some (name, nextOff)) :
    ValidDnsName name ∧ nextOff ≤ packet.length := by
  obtain ⟨hlabels, hwire, hoff⟩ := decodeDnsNameAux_valid packet offset 0 offset fuel name nextOff h
  exact ⟨⟨hlabels, by simpa using hwire⟩, hoff⟩

/-- Overlong names (`dnsNameWireLen name > 255`) are never accepted by `decodeDnsNameAt`. -/
theorem decodeDnsNameAt_rejects_overlong
    (packet : List UInt8) (offset fuel : Nat) (name : DnsName) (nextOff : Nat)
    (hover : 255 < dnsNameWireLen name) :
    decodeDnsNameAt packet offset fuel ≠ some (name, nextOff) := by
  intro h
  have hle := (decodeDnsNameAt_valid packet offset fuel name nextOff h).1.2
  omega

/-- Fuel exhaustion always fails closed. -/
theorem decodeDnsNameAt_rejects_fuel_zero (packet : List UInt8) (offset : Nat) :
    decodeDnsNameAt packet offset 0 = none := rfl

/-- General backward-pointer / bounds security theorem: any compression pointer at `offset` whose
14-bit target `ptr = ((b0 &&& 0x3F).toNat * 256 + b1.toNat)` is out of bounds (`ptr ≥ packet.length`)
or non-backward (`ptr ≥ offset`) is rejected for every fuel value. -/
theorem decodeDnsNameAt_rejects_nonbackward_or_oob_pointer
    (packet : List UInt8) (offset fuel : Nat) (b0 b1 : UInt8)
    (h0 : packet[offset]? = some b0)
    (h1 : packet[offset + 1]? = some b1)
    (htag : b0 &&& 0xC0 = 0xC0)
    (hbad : packet.length ≤ (b0 &&& 0x3F).toNat * 256 + b1.toNat ∨
            offset ≤ (b0 &&& 0x3F).toNat * 256 + b1.toNat) :
    decodeDnsNameAt packet offset fuel = none := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    have hb0Ge192 : 192 ≤ b0.toNat := by
      have hn := congrArg UInt8.toNat htag
      rw [u8_and_0xC0_toNat] at hn
      change (b0.toNat / 64) * 64 = 192 at hn
      omega
    have hptrEq : (b0.toNat - 192) * 256 + b1.toNat = (b0 &&& 0x3F).toNat * 256 + b1.toNat :=
      u8_ptr_eq_bitwise b0 b1 hb0Ge192
    unfold decodeDnsNameAt decodeDnsNameAux
    rw [h0]
    dsimp only
    have hne0 : (b0.toNat == 0) = false := beq_false_of_ne (by omega)
    have hnotlt64 : ¬ b0.toNat < 64 := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hnotlt64, hb0Ge192]
    rw [h1]
    dsimp only
    rw [hptrEq]
    have hcond :
        (decide ((b0 &&& 0x3F).toNat * 256 + b1.toNat < packet.length) &&
         decide ((b0 &&& 0x3F).toNat * 256 + b1.toNat < offset) &&
         decide ((b0 &&& 0x3F).toNat * 256 + b1.toNat < offset)) = false := by
      cases hbad with
      | inl hoob =>
        have hf : decide ((b0 &&& 0x3F).toNat * 256 + b1.toNat < packet.length) = false :=
          decide_eq_false (by omega)
        rw [hf]; rfl
      | inr hnb =>
        have hf : decide ((b0 &&& 0x3F).toNat * 256 + b1.toNat < offset) = false :=
          decide_eq_false (by omega)
        rw [hf, Bool.and_false]
    rw [hcond]
    rfl

/-- General 2-node compression cycle freedom: for ANY packet, ANY two offsets `i` and `j`,
and ANY `fuel`, if offset `i` holds a compression pointer targeting `j` and offset `j` holds
a compression pointer targeting `i`, then `decodeDnsNameAt packet i fuel = none`. -/
theorem decodeDnsNameAt_rejects_any_two_cycle
    (packet : List UInt8) (i j fuel : Nat) (a0 a1 b0 b1 : UInt8)
    (hi0 : packet[i]? = some a0) (hi1 : packet[i + 1]? = some a1)
    (haTag : a0 &&& 0xC0 = 0xC0) (haPtr : (a0 &&& 0x3F).toNat * 256 + a1.toNat = j)
    (hj0 : packet[j]? = some b0) (hj1 : packet[j + 1]? = some b1)
    (hbTag : b0 &&& 0xC0 = 0xC0) (hbPtr : (b0 &&& 0x3F).toNat * 256 + b1.toNat = i) :
    decodeDnsNameAt packet i fuel = none := by
  cases Nat.lt_or_ge j i with
  | inr hge =>
    exact decodeDnsNameAt_rejects_nonbackward_or_oob_pointer packet i fuel a0 a1
      hi0 hi1 haTag (Or.inr (by omega))
  | inl hlt =>
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      have haGe192 : 192 ≤ a0.toNat := by
        have hn := congrArg UInt8.toNat haTag
        rw [u8_and_0xC0_toNat] at hn
        change (a0.toNat / 64) * 64 = 192 at hn
        omega
      have haPtrEq : (a0.toNat - 192) * 256 + a1.toNat = j := by
        rw [u8_ptr_eq_bitwise a0 a1 haGe192, haPtr]
      unfold decodeDnsNameAt decodeDnsNameAux
      rw [hi0]
      dsimp only
      have haNe0 : (a0.toNat == 0) = false := beq_false_of_ne (by omega)
      have haNotLt64 : ¬ a0.toNat < 64 := by omega
      simp only [haNe0, Bool.false_eq_true, ↓reduceIte, haNotLt64, haGe192]
      rw [hi1]
      dsimp only
      rw [haPtrEq]
      split
      · have hjNone : decodeDnsNameAux packet j 0 j fuel' = none :=
          decodeDnsNameAt_rejects_nonbackward_or_oob_pointer packet j fuel' b0 b1
            hj0 hj1 hbTag (Or.inr (by omega))
        rw [hjNone]
      · rfl

/-- Concrete DoS test: self-pointing compression loop `[0xC0, 0x00]` fails closed for all `fuel`. -/
theorem decodeDnsNameAt_rejects_self_pointer (fuel : Nat) :
    decodeDnsNameAt [0xC0, 0x00] 0 fuel = none :=
  decodeDnsNameAt_rejects_nonbackward_or_oob_pointer [0xC0, 0x00] 0 fuel 0xC0 0x00
    rfl rfl rfl (Or.inr (Nat.le_refl 0))

/-- Concrete DoS test: 2-node mutual compression loop `[0xC0, 0x02, 0xC0, 0x00]` fails closed
from offset `0` for all `fuel`. -/
theorem decodeDnsNameAt_rejects_mutual_loop (fuel : Nat) :
    decodeDnsNameAt [0xC0, 0x02, 0xC0, 0x00] 0 fuel = none :=
  decodeDnsNameAt_rejects_nonbackward_or_oob_pointer [0xC0, 0x02, 0xC0, 0x00] 0 fuel 0xC0 0x02
    rfl rfl rfl (Or.inr (by decide))

/-- Concrete DoS test: 2-node mutual compression loop `[0xC0, 0x02, 0xC0, 0x00]` also fails closed
when entered from offset `2` (backward jump to `0`, then blocked on forward jump to `2`) for all
`fuel`. -/
theorem decodeDnsNameAt_rejects_mutual_loop_at_2 (fuel : Nat) :
    decodeDnsNameAt [0xC0, 0x02, 0xC0, 0x00] 2 fuel = none := by
  cases fuel with
  | zero => rfl
  | succ fuel1 =>
    cases fuel1 with
    | zero => decide
    | succ fuel2 =>
      have hstep :
          decodeDnsNameAux [0xC0, 0x02, 0xC0, 0x00] 0 0 0 (fuel2 + 1) = none :=
        decodeDnsNameAt_rejects_mutual_loop (fuel2 + 1)
      unfold decodeDnsNameAt decodeDnsNameAux
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_cons, List.length_nil]
      have h192 : (0xC0 : UInt8).toNat = 192 := rfl
      have h0 : (0x00 : UInt8).toNat = 0 := rfl
      simp only [h192, h0]
      simp only [show (192 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
        show ¬ (192 < 64) by omega, show (192 ≤ 192) by omega,
        show (192 - 192) * 256 + 0 = 0 by rfl,
        show (decide (0 < 0 + 1 + 1 + 1 + 1) && decide (0 < 2) && decide (0 < 2)) = true by rfl,
        hstep]

/-- Concrete DoS test: label-then-backpointer self-cycle `[0x01, 0x61, 0xC0, 0x00]` (label `"a"`
followed by pointer back to offset `0`) fails closed for all `fuel` via `minJumpBound`. -/
theorem decodeDnsNameAt_rejects_label_self_cycle (fuel : Nat) :
    decodeDnsNameAt [0x01, 0x61, 0xC0, 0x00] 0 fuel = none := by
  cases fuel with
  | zero => rfl
  | succ fuel1 =>
    cases fuel1 with
    | zero => rfl
    | succ fuel2 => rfl

/-- Concrete DoS test: out-of-bounds compression pointer `[0xC0, 0xFF]` on a 2-byte packet fails
closed for all `fuel`. -/
theorem decodeDnsNameAt_rejects_oob_pointer (fuel : Nat) :
    decodeDnsNameAt [0xC0, 0xFF] 0 fuel = none :=
  decodeDnsNameAt_rejects_nonbackward_or_oob_pointer [0xC0, 0xFF] 0 fuel 0xC0 0xFF
    rfl rfl rfl (Or.inl (by decide))

/-- Reserved label tag bits (`0x40` / `0x80`, i.e., bytes `64..191`) fail closed for any packet,
offset, and fuel. -/
theorem decodeDnsNameAt_rejects_reserved_tag
    (packet : List UInt8) (offset fuel : Nat) (b : UInt8)
    (hb : packet[offset]? = some b)
    (htag : b &&& 0xC0 = 0x40 ∨ b &&& 0xC0 = 0x80) :
    decodeDnsNameAt packet offset fuel = none := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    have hrange : 64 ≤ b.toNat ∧ b.toNat < 192 := by
      cases htag with
      | inl h40 =>
        have hn := congrArg UInt8.toNat h40
        rw [u8_and_0xC0_toNat] at hn
        change (b.toNat / 64) * 64 = 64 at hn
        omega
      | inr h80 =>
        have hn := congrArg UInt8.toNat h80
        rw [u8_and_0xC0_toNat] at hn
        change (b.toNat / 64) * 64 = 128 at hn
        omega
    unfold decodeDnsNameAt decodeDnsNameAux
    rw [hb]
    dsimp only
    have hne0 : (b.toNat == 0) = false := beq_false_of_ne (by omega)
    have hnotlt64 : ¬ b.toNat < 64 := by omega
    have hnotge192 : ¬ 192 ≤ b.toNat := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hnotlt64, hnotge192]

/-- Positive RFC 1035 §4.1.4 compression witness: `"com"` at offset 0 followed by
`"www"` + pointer `[0xC0, 0x00]` at offset 5 decodes to `["www", "com"]` ending at offset 11. -/
theorem decodeDnsNameAt_compression_example :
    decodeDnsNameAt
      [0x03, 0x63, 0x6F, 0x6D, 0x00,
       0x03, 0x77, 0x77, 0x77, 0xC0, 0x00] 5 256 =
      some ([[0x77, 0x77, 0x77], [0x63, 0x6F, 0x6D]], 11) := by
  decide

/-! ## 3. DNS Questions, Resource Records & Full Messages -/

/-- RFC 1035 / RFC 3596 / RFC 6891 DNS record / query type (`TYPE` / `QTYPE`). -/
inductive DnsQType where
  | a
  | ns
  | cname
  | txt
  | aaaa
  | opt
  | other (code : UInt16)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode `DnsQType` to its 16-bit IANA / RFC 1035 / RFC 6891 type code. -/
def DnsQType.toUInt16 : DnsQType → UInt16
  | .a          => 1
  | .ns         => 2
  | .cname      => 5
  | .txt        => 16
  | .aaaa       => 28
  | .opt        => 41
  | .other code => code

/-- Decode a 16-bit wire type code into `DnsQType`. -/
def DnsQType.ofUInt16 : UInt16 → DnsQType
  | 1  => .a
  | 2  => .ns
  | 5  => .cname
  | 16 => .txt
  | 28 => .aaaa
  | 41 => .opt
  | c  => .other c

/-- Canonical representation predicate for `DnsQType`: standard types are always canonical;
`.other code` must not alias one of the six dedicated constructors. -/
def DnsQType.Canonical : DnsQType → Prop
  | .other code => code ≠ 1 ∧ code ≠ 2 ∧ code ≠ 5 ∧ code ≠ 16 ∧ code ≠ 28 ∧ code ≠ 41
  | _           => True

theorem DnsQType.ofUInt16_toUInt16 (qt : DnsQType) (hc : qt.Canonical) :
    DnsQType.ofUInt16 qt.toUInt16 = qt := by
  cases qt with
  | a | ns | cname | txt | aaaa | opt => rfl
  | other code =>
    rcases hc with ⟨h1, h2, h5, h16, h28, h41⟩
    unfold DnsQType.toUInt16 DnsQType.ofUInt16
    split
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rfl

theorem DnsQType.toUInt16_ofUInt16 (code : UInt16) :
    (DnsQType.ofUInt16 code).toUInt16 = code := by
  unfold DnsQType.ofUInt16
  split <;> rfl

/-- RFC 1035 Internet class (`IN = 1`). -/
def dnsClassIn : UInt16 := 1

/-- RFC 1035 §4.1.2 DNS question section entry. -/
structure DnsQuestion where
  qname  : DnsName
  qtype  : DnsQType
  qclass : UInt16 := dnsClassIn
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Decoded RFC 1035 / RFC 3596 resource record `RDATA` payload. -/
inductive DnsRData where
  | a (addr : Ipv4Addr)
  | aaaa (addr : Ipv6Addr)
  | cname (target : DnsName)
  | raw (bytes : List UInt8)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- RFC 1035 §4.1.3 DNS resource record (`RR`). -/
structure DnsRR where
  name   : DnsName
  rtype  : DnsQType
  rclass : UInt16 := dnsClassIn
  ttl    : UInt32
  rdata  : DnsRData
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Complete RFC 1035 DNS message carrying header identity/flags, questions, and answer RRs. -/
structure DnsMessage where
  id        : UInt16
  flags     : DnsFlags
  questions : List DnsQuestion
  answers   : List DnsRR
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Well-formedness predicate for a `DnsQuestion`. -/
def ValidDnsQuestion (q : DnsQuestion) : Prop :=
  ValidDnsName q.qname ∧ q.qtype.Canonical

/-- Consistency and length well-formedness between `rtype` and `rdata`. -/
def ValidRDataFor : DnsQType → DnsRData → Prop
  | .a,       .a _       => True
  | .aaaa,    .aaaa _    => True
  | .cname,   .cname tgt => ValidDnsName tgt
  | .ns,      .raw bs    => bs.length < 65536
  | .txt,     .raw bs    => bs.length < 65536
  | .opt,     .raw bs    => bs.length < 65536
  | .other _, .raw bs    => bs.length < 65536
  | _,        _          => False

/-- Well-formedness predicate for a `DnsRR`. -/
def ValidDnsRR (rr : DnsRR) : Prop :=
  ValidDnsName rr.name ∧ rr.rtype.Canonical ∧ ValidRDataFor rr.rtype rr.rdata

/-- Well-formedness predicate for a `DnsMessage`. -/
def ValidDnsMessage (msg : DnsMessage) : Prop :=
  msg.flags.Valid ∧
  msg.questions.length < 65536 ∧
  msg.answers.length < 65536 ∧
  (∀ q ∈ msg.questions, ValidDnsQuestion q) ∧
  (∀ rr ∈ msg.answers, ValidDnsRR rr)

/-- Encode a single `DnsQuestion` (`QNAME ++ QTYPE ++ QCLASS`). -/
def encodeDnsQuestion (q : DnsQuestion) : List UInt8 :=
  encodeDnsName q.qname ++ u16ToBe q.qtype.toUInt16 ++ u16ToBe q.qclass

/-- Encode a list of DNS questions sequentially. -/
def encodeDnsQuestions : List DnsQuestion → List UInt8
  | []      => []
  | q :: qs => encodeDnsQuestion q ++ encodeDnsQuestions qs

/-- Encode `DnsRData` into its raw wire bytes (without the 2-byte `RDLENGTH` prefix). -/
def encodeDnsRData : DnsRData → List UInt8
  | .a addr    => addr.toBeBytes
  | .aaaa addr => addr.toBeBytes
  | .cname tgt => encodeDnsName tgt
  | .raw bytes => bytes

/-- Encode a single `DnsRR` (`NAME ++ TYPE ++ CLASS ++ TTL ++ RDLENGTH ++ RDATA`). -/
def encodeDnsRR (rr : DnsRR) : List UInt8 :=
  let rdataBytes := encodeDnsRData rr.rdata
  encodeDnsName rr.name ++
  u16ToBe rr.rtype.toUInt16 ++
  u16ToBe rr.rclass ++
  u32ToBe rr.ttl ++
  u16ToBe (UInt16.ofNat rdataBytes.length) ++
  rdataBytes

/-- Encode a list of DNS resource records sequentially. -/
def encodeDnsRRs : List DnsRR → List UInt8
  | []        => []
  | rr :: rrs => encodeDnsRR rr ++ encodeDnsRRs rrs

/-- Encode a `DnsMessage` into RFC 1035 wire bytes, automatically setting
`qdCount = msg.questions.length`, `anCount = msg.answers.length`, `nsCount = 0`, `arCount = 0`. -/
def encodeDnsMessage (msg : DnsMessage) : List UInt8 :=
  let hdr : DnsHeader :=
    { id      := msg.id
      flags   := msg.flags
      qdCount := UInt16.ofNat msg.questions.length
      anCount := UInt16.ofNat msg.answers.length
      nsCount := 0
      arCount := 0 }
  encodeDnsHeader hdr ++
  encodeDnsQuestions msg.questions ++
  encodeDnsRRs msg.answers

/-- Decode a single `DnsQuestion` starting at byte offset `off` in `packet`. -/
def decodeDnsQuestionAt (packet : List UInt8) (off : Nat) (fuel : Nat := 256) :
    Option (DnsQuestion × Nat) :=
  match decodeDnsNameAt packet off fuel with
  | none => none
  | some (qname, afterName) =>
    match readU16At packet afterName with
    | none => none
    | some (qtypeRaw, afterType) =>
      match readU16At packet afterType with
      | none => none
      | some (qclass, afterClass) =>
        some ({ qname, qtype := DnsQType.ofUInt16 qtypeRaw, qclass }, afterClass)

/-- Decode `count` consecutive DNS questions starting at `off` in `packet`. -/
def decodeDnsQuestionsAt (packet : List UInt8) (off : Nat) :
    Nat → Option (List DnsQuestion × Nat)
  | 0 => some ([], off)
  | n + 1 =>
    match decodeDnsQuestionAt packet off with
    | none => none
    | some (q, nextOff) =>
      match decodeDnsQuestionsAt packet nextOff n with
      | none => none
      | some (qs, endOff) => some (q :: qs, endOff)

/-- Decode a single `DnsRR` starting at byte offset `off` in `packet`.
Enforces exact `rdlength = 4` for `A` records, exact `rdlength = 16` for `AAAA` records,
compression-safe exact-length domain-name decoding for `CNAME` records, and exact in-bounds
slicing for all other record types. -/
def decodeDnsRRAt (packet : List UInt8) (off : Nat) (fuel : Nat := 256) :
    Option (DnsRR × Nat) :=
  match decodeDnsNameAt packet off fuel with
  | none => none
  | some (name, afterName) =>
    match readU16At packet afterName with
    | none => none
    | some (rtypeRaw, afterType) =>
      match readU16At packet afterType with
      | none => none
      | some (rclass, afterClass) =>
        match readU32At packet afterClass with
        | none => none
        | some (ttl, afterTtl) =>
          match readU16At packet afterTtl with
          | none => none
          | some (rdlen, rdataStart) =>
            let rdLenNat := rdlen.toNat
            let rtype := DnsQType.ofUInt16 rtypeRaw
            match rtype with
            | .a =>
              if rdLenNat == 4 then
                match sliceBytes packet rdataStart 4 with
                | none => none
                | some bytes =>
                  match Ipv4Addr.ofBeBytes? bytes with
                  | none => none
                  | some addr =>
                    some ({ name, rtype, rclass, ttl, rdata := .a addr }, rdataStart + 4)
              else
                none
            | .aaaa =>
              if rdLenNat == 16 then
                match sliceBytes packet rdataStart 16 with
                | none => none
                | some bytes =>
                  match Ipv6Addr.ofBeBytes? bytes with
                  | some (addr, []) =>
                    some ({ name, rtype, rclass, ttl, rdata := .aaaa addr }, rdataStart + 16)
                  | _ => none
              else
                none
            | .cname =>
              match sliceBytes packet rdataStart rdLenNat with
              | none => none
              | some _ =>
                match decodeDnsNameAt packet rdataStart fuel with
                | none => none
                | some (target, nameEnd) =>
                  if nameEnd == rdataStart + rdLenNat then
                    some ({ name, rtype, rclass, ttl, rdata := .cname target },
                      rdataStart + rdLenNat)
                  else
                    none
            | _ =>
              match sliceBytes packet rdataStart rdLenNat with
              | none => none
              | some bytes =>
                some ({ name, rtype, rclass, ttl, rdata := .raw bytes },
                  rdataStart + rdLenNat)

/-- Decode `count` consecutive DNS resource records starting at `off` in `packet`. -/
def decodeDnsRRsAt (packet : List UInt8) (off : Nat) :
    Nat → Option (List DnsRR × Nat)
  | 0 => some ([], off)
  | n + 1 =>
    match decodeDnsRRAt packet off with
    | none => none
    | some (rr, nextOff) =>
      match decodeDnsRRsAt packet nextOff n with
      | none => none
      | some (rrs, endOff) => some (rr :: rrs, endOff)

/-- Decode and validate a complete RFC 1035 DNS message.
Parses the 12-byte header, `qdCount` questions, `anCount` answers, and validates any trailing
`nsCount` authority and `arCount` additional records (requiring exact consumption of the entire
message buffer with zero truncation, zero trailing garbage, valid A-record lengths, and
compression-loop-safe name decoding). -/
def decodeDnsMessage (bs : List UInt8) : Option DnsMessage :=
  match decodeDnsHeader bs with
  | none => none
  | some (hdr, _rest) =>
    match decodeDnsQuestionsAt bs dnsHeaderLen hdr.qdCount.toNat with
    | none => none
    | some (questions, afterQd) =>
      match decodeDnsRRsAt bs afterQd hdr.anCount.toNat with
      | none => none
      | some (answers, afterAn) =>
        match decodeDnsRRsAt bs afterAn hdr.nsCount.toNat with
        | none => none
        | some (_authority, afterNs) =>
          match decodeDnsRRsAt bs afterNs hdr.arCount.toNat with
          | none => none
          | some (_additional, afterAr) =>
            if afterAr == bs.length then
              some { id        := hdr.id
                     flags     := hdr.flags
                     questions := questions
                     answers   := answers }
            else
              none

/-- Construct a standard recursive DNS query (`QR = 0`, `OPCODE = 0`, `RD = true`, `RCODE = 0`,
single question in class `IN`, zero answers). -/
def mkStandardQuery (id : UInt16) (name : DnsName) (qtype : DnsQType := .a) : DnsMessage :=
  { id        := id
    flags     := { qr := false, opcode := 0, aa := false, tc := false,
                   rd := true, ra := false, rcode := 0 }
    questions := [{ qname := name, qtype := qtype, qclass := dnsClassIn }]
    answers   := [] }

/-- Construct a standard DNS IPv4 `A`-record response (`QR = 1`, `OPCODE = 0`, `RD = true`,
`RA = true`, `RCODE = 0`, echoing the `A` question and returning one IPv4 answer record). -/
def mkAResponse (id : UInt16) (name : DnsName) (addr : Ipv4Addr) (ttl : UInt32 := 60) :
    DnsMessage :=
  { id        := id
    flags     := { qr := true, opcode := 0, aa := false, tc := false,
                   rd := true, ra := true, rcode := 0 }
    questions := [{ qname := name, qtype := .a, qclass := dnsClassIn }]
    answers   := [{ name   := name
                    rtype  := .a
                    rclass := dnsClassIn
                    ttl    := ttl
                    rdata  := .a addr }] }

private theorem decodeDnsQuestionAt_append
    (pre post : List UInt8) (q : DnsQuestion) (hv : ValidDnsQuestion q) :
    decodeDnsQuestionAt (pre ++ encodeDnsQuestion q ++ post) pre.length 256 =
      some (q, pre.length + (encodeDnsQuestion q).length) := by
  rcases q with ⟨qname, qtype, qclass⟩
  rcases hv with ⟨hname, hqtype⟩
  dsimp only at hname hqtype
  unfold decodeDnsQuestionAt encodeDnsQuestion
  dsimp only
  have h1 :
      pre ++ (encodeDnsName qname ++ u16ToBe qtype.toUInt16 ++ u16ToBe qclass) ++ post =
      pre ++ encodeDnsName qname ++ (u16ToBe qtype.toUInt16 ++ u16ToBe qclass ++ post) := by
    simp [List.append_assoc]
  rw [h1, decodeDnsNameAt_encodeDnsName pre _ qname hname]
  dsimp only
  have h2 :
      pre ++ encodeDnsName qname ++ (u16ToBe qtype.toUInt16 ++ u16ToBe qclass ++ post) =
      (pre ++ encodeDnsName qname) ++ u16ToBe qtype.toUInt16 ++ (u16ToBe qclass ++ post) := by
    simp [List.append_assoc]
  have hlen1 : (pre ++ encodeDnsName qname).length = pre.length + (encodeDnsName qname).length := by
    simp [List.length_append]
  rw [h2, ← hlen1, readU16At_append]
  dsimp only
  have h3 :
      (pre ++ encodeDnsName qname) ++ u16ToBe qtype.toUInt16 ++ (u16ToBe qclass ++ post) =
      (pre ++ encodeDnsName qname ++ u16ToBe qtype.toUInt16) ++ u16ToBe qclass ++ post := by
    simp [List.append_assoc]
  have hlen2 : (pre ++ encodeDnsName qname ++ u16ToBe qtype.toUInt16).length =
      (pre ++ encodeDnsName qname).length + 2 := by
    simp only [List.length_append, u16ToBe_length]
  rw [h3, ← hlen2, readU16At_append]
  dsimp only
  rw [DnsQType.ofUInt16_toUInt16 qtype hqtype]
  congr 2
  rw [hlen2, hlen1]
  simp only [List.length_append, u16ToBe_length]
  omega

private theorem decodeDnsQuestionsAt_append
    (pre post : List UInt8) (qs : List DnsQuestion)
    (hv : ∀ q ∈ qs, ValidDnsQuestion q) :
    decodeDnsQuestionsAt (pre ++ encodeDnsQuestions qs ++ post) pre.length qs.length =
      some (qs, pre.length + (encodeDnsQuestions qs).length) := by
  induction qs generalizing pre with
  | nil =>
    simp [decodeDnsQuestionsAt, encodeDnsQuestions]
  | cons q rest ih =>
    have hq : ValidDnsQuestion q := hv q (by simp)
    have hrest : ∀ x ∈ rest, ValidDnsQuestion x := fun x hx => hv x (by simp [hx])
    simp only [List.length_cons]
    unfold decodeDnsQuestionsAt
    have h1 :
        pre ++ encodeDnsQuestions (q :: rest) ++ post =
        pre ++ encodeDnsQuestion q ++ (encodeDnsQuestions rest ++ post) := by
      simp [encodeDnsQuestions, List.append_assoc]
    rw [h1, decodeDnsQuestionAt_append pre (encodeDnsQuestions rest ++ post) q hq]
    dsimp only
    have h2 :
        pre ++ encodeDnsQuestion q ++ (encodeDnsQuestions rest ++ post) =
        (pre ++ encodeDnsQuestion q) ++ encodeDnsQuestions rest ++ post := by
      simp [List.append_assoc]
    have hlen : (pre ++ encodeDnsQuestion q).length = pre.length + (encodeDnsQuestion q).length := by
      simp [List.length_append]
    rw [h2, ← hlen, ih (pre ++ encodeDnsQuestion q) hrest]
    simp [encodeDnsQuestions, List.length_append, Nat.add_assoc]

private theorem decodeDnsRRAt_append
    (pre post : List UInt8) (rr : DnsRR) (hv : ValidDnsRR rr) :
    decodeDnsRRAt (pre ++ encodeDnsRR rr ++ post) pre.length 256 =
      some (rr, pre.length + (encodeDnsRR rr).length) := by
  rcases rr with ⟨name, rtype, rclass, ttl, rdata⟩
  rcases hv with ⟨hname, hrtype, hrdata⟩
  dsimp only at hname hrtype hrdata
  let rdataBytes := encodeDnsRData rdata
  let rdLen16 : UInt16 := UInt16.ofNat rdataBytes.length
  unfold decodeDnsRRAt encodeDnsRR
  dsimp only
  change
    (match decodeDnsNameAt
        (pre ++ (encodeDnsName name ++ u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
          u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes) ++ post) pre.length 256 with | _ => _) =
    some (({ name, rtype, rclass, ttl, rdata } : DnsRR),
      pre.length + (encodeDnsName name ++ u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
        u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes).length)
  have h1 :
      pre ++ (encodeDnsName name ++ u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
        u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes) ++ post =
      pre ++ encodeDnsName name ++ (u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
        u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes ++ post) := by
    simp [List.append_assoc]
  rw [h1, decodeDnsNameAt_encodeDnsName pre _ name hname]
  dsimp only
  let p1 := pre ++ encodeDnsName name
  have hp1Len : p1.length = pre.length + (encodeDnsName name).length := by
    simp [p1, List.length_append]
  have h2 :
      pre ++ encodeDnsName name ++ (u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
        u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes ++ post) =
      p1 ++ u16ToBe rtype.toUInt16 ++ (u16ToBe rclass ++ u32ToBe ttl ++
        u16ToBe rdLen16 ++ rdataBytes ++ post) := by
    simp [p1, List.append_assoc]
  rw [h2, ← hp1Len, readU16At_append]
  dsimp only
  let p2 := p1 ++ u16ToBe rtype.toUInt16
  have hp2Len : p2.length = p1.length + 2 := by
    simp [p2, List.length_append, u16ToBe_length]
  have h3 :
      p1 ++ u16ToBe rtype.toUInt16 ++ (u16ToBe rclass ++ u32ToBe ttl ++
        u16ToBe rdLen16 ++ rdataBytes ++ post) =
      p2 ++ u16ToBe rclass ++ (u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes ++ post) := by
    simp [p2, List.append_assoc]
  rw [h3, ← hp2Len, readU16At_append]
  dsimp only
  let p3 := p2 ++ u16ToBe rclass
  have hp3Len : p3.length = p2.length + 2 := by
    simp [p3, List.length_append, u16ToBe_length]
  have h4 :
      p2 ++ u16ToBe rclass ++ (u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes ++ post) =
      p3 ++ u32ToBe ttl ++ (u16ToBe rdLen16 ++ rdataBytes ++ post) := by
    simp [p3, List.append_assoc]
  rw [h4, ← hp3Len, readU32At_append]
  dsimp only
  let p4 := p3 ++ u32ToBe ttl
  have hp4Len : p4.length = p3.length + 4 := by
    simp [p4, List.length_append, u32ToBe_length]
  have h5 :
      p3 ++ u32ToBe ttl ++ (u16ToBe rdLen16 ++ rdataBytes ++ post) =
      p4 ++ u16ToBe rdLen16 ++ (rdataBytes ++ post) := by
    simp [p4, List.append_assoc]
  rw [h5, ← hp4Len, readU16At_append]
  dsimp only
  let p5 := p4 ++ u16ToBe rdLen16
  have hp5Len : p5.length = p4.length + 2 := by
    simp [p5, List.length_append, u16ToBe_length]
  have h6 : p4 ++ u16ToBe rdLen16 ++ (rdataBytes ++ post) = p5 ++ rdataBytes ++ post := by
    simp [p5, List.append_assoc]
  have htotalLen :
      p5.length + rdataBytes.length =
      pre.length + (encodeDnsName name ++ u16ToBe rtype.toUInt16 ++ u16ToBe rclass ++
        u32ToBe ttl ++ u16ToBe rdLen16 ++ rdataBytes).length := by
    simp only [p5, p4, p3, p2, p1, List.length_append, u16ToBe_length, u32ToBe_length]
    omega
  rw [h6, ← hp5Len, DnsQType.ofUInt16_toUInt16 rtype hrtype]
  cases rtype with
  | a =>
    cases rdata with
    | a addr =>
      have hlen4 : rdataBytes.length = 4 := by
        simp [rdataBytes, encodeDnsRData, Ipv4Addr.toBeBytes_length]
      have hrd : rdLen16.toNat = 4 := by
        simp [rdLen16, hlen4]
      dsimp only
      rw [hrd]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hslice : sliceBytes (p5 ++ rdataBytes ++ post) p5.length 4 = some addr.toBeBytes := by
        rw [← hlen4]
        exact sliceBytes_append p5 rdataBytes post
      rw [hslice]
      dsimp only
      rw [Ipv4Addr.ofBeBytes_toBeBytes]
      dsimp only
      rw [← hlen4, htotalLen]
    | aaaa _ => cases hrdata
    | cname _ => cases hrdata
    | raw _ => cases hrdata
  | aaaa =>
    cases rdata with
    | aaaa addr =>
      have hlen16 : rdataBytes.length = 16 := by
        simp [rdataBytes, encodeDnsRData, Ipv6Addr.toBeBytes_length]
      have hrd : rdLen16.toNat = 16 := by
        simp [rdLen16, hlen16]
      dsimp only
      rw [hrd]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hslice : sliceBytes (p5 ++ rdataBytes ++ post) p5.length 16 = some addr.toBeBytes := by
        rw [← hlen16]
        exact sliceBytes_append p5 rdataBytes post
      rw [hslice]
      dsimp only
      rw [Ipv6Addr.ofBeBytes_toBeBytes_nil]
      dsimp only
      rw [← hlen16, htotalLen]
    | a _ => cases hrdata
    | cname _ => cases hrdata
    | raw _ => cases hrdata
  | cname =>
    cases rdata with
    | cname tgt =>
      have htgtLen : (encodeDnsName tgt).length ≤ 255 := by
        rw [encodeDnsName_length]
        exact hrdata.2
      have hrd : rdLen16.toNat = rdataBytes.length := by
        dsimp [rdLen16, rdataBytes, encodeDnsRData]
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hrd]
      have hslice : sliceBytes (p5 ++ rdataBytes ++ post) p5.length rdataBytes.length =
          some rdataBytes := sliceBytes_append p5 rdataBytes post
      rw [hslice]
      dsimp only [rdataBytes, encodeDnsRData]
      rw [decodeDnsNameAt_encodeDnsName p5 post tgt hrdata]
      dsimp only
      simp only [beq_self_eq_true, ↓reduceIte]
      exact congrArg
        (fun off => some (({ name, rtype := .cname, rclass, ttl, rdata := .cname tgt } : DnsRR), off))
        htotalLen
    | a _ => cases hrdata
    | aaaa _ => cases hrdata
    | raw _ => cases hrdata
  | ns | txt | opt | other code =>
    cases rdata with
    | raw bs =>
      have hrd : rdLen16.toNat = rdataBytes.length := by
        dsimp [rdLen16, rdataBytes, encodeDnsRData]
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hrdata]
      dsimp only
      rw [hrd]
      have hslice : sliceBytes (p5 ++ rdataBytes ++ post) p5.length rdataBytes.length =
          some rdataBytes := sliceBytes_append p5 rdataBytes post
      rw [hslice]
      dsimp only
      rw [htotalLen]
      rfl
    | a _ => cases hrdata
    | aaaa _ => cases hrdata
    | cname _ => cases hrdata

private theorem decodeDnsRRsAt_append
    (pre post : List UInt8) (rrs : List DnsRR)
    (hv : ∀ rr ∈ rrs, ValidDnsRR rr) :
    decodeDnsRRsAt (pre ++ encodeDnsRRs rrs ++ post) pre.length rrs.length =
      some (rrs, pre.length + (encodeDnsRRs rrs).length) := by
  induction rrs generalizing pre with
  | nil =>
    simp [decodeDnsRRsAt, encodeDnsRRs]
  | cons rr rest ih =>
    have hrr : ValidDnsRR rr := hv rr (by simp)
    have hrest : ∀ x ∈ rest, ValidDnsRR x := fun x hx => hv x (by simp [hx])
    simp only [List.length_cons]
    unfold decodeDnsRRsAt
    have h1 :
        pre ++ encodeDnsRRs (rr :: rest) ++ post =
        pre ++ encodeDnsRR rr ++ (encodeDnsRRs rest ++ post) := by
      simp [encodeDnsRRs, List.append_assoc]
    rw [h1, decodeDnsRRAt_append pre (encodeDnsRRs rest ++ post) rr hrr]
    dsimp only
    have h2 :
        pre ++ encodeDnsRR rr ++ (encodeDnsRRs rest ++ post) =
        (pre ++ encodeDnsRR rr) ++ encodeDnsRRs rest ++ post := by
      simp [List.append_assoc]
    have hlen : (pre ++ encodeDnsRR rr).length = pre.length + (encodeDnsRR rr).length := by
      simp [List.length_append]
    rw [h2, ← hlen, ih (pre ++ encodeDnsRR rr) hrest]
    simp [encodeDnsRRs, List.length_append, Nat.add_assoc]

/-- Headline full RFC 1035 DNS message codec roundtrip theorem. -/
theorem decodeDnsMessage_encodeDnsMessage (msg : DnsMessage) (hv : ValidDnsMessage msg) :
    decodeDnsMessage (encodeDnsMessage msg) = some msg := by
  rcases msg with ⟨id, flags, questions, answers⟩
  rcases hv with ⟨hflags, hqLen, haLen, hqs, has⟩
  dsimp only at hflags hqLen haLen hqs has
  let hdr : DnsHeader :=
    { id      := id
      flags   := flags
      qdCount := UInt16.ofNat questions.length
      anCount := UInt16.ofNat answers.length
      nsCount := 0
      arCount := 0 }
  have hhdr :
      decodeDnsHeader (encodeDnsHeader hdr ++ encodeDnsQuestions questions ++ encodeDnsRRs answers) =
        some (hdr, encodeDnsQuestions questions ++ encodeDnsRRs answers) := by
    rw [List.append_assoc]
    exact decodeDnsHeader_encodeDnsHeader hdr (encodeDnsQuestions questions ++ encodeDnsRRs answers)
      hflags
  unfold decodeDnsMessage encodeDnsMessage
  dsimp only
  rw [hhdr]
  dsimp only
  have hqdNat : hdr.qdCount.toNat = questions.length := by
    dsimp [hdr]
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hqLen]
  have hanNat : hdr.anCount.toNat = answers.length := by
    dsimp [hdr]
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt haLen]
  have hnsNat : hdr.nsCount.toNat = 0 := rfl
  have hhdrLen : (encodeDnsHeader hdr).length = dnsHeaderLen := encodeDnsHeader_length hdr
  rw [hqdNat, ← hhdrLen, decodeDnsQuestionsAt_append (encodeDnsHeader hdr) (encodeDnsRRs answers)
      questions hqs]
  dsimp only
  let pQd := encodeDnsHeader hdr ++ encodeDnsQuestions questions
  have hpQdLen : pQd.length = (encodeDnsHeader hdr).length + (encodeDnsQuestions questions).length := by
    simp [pQd, List.length_append]
  have hrrAppend :
      encodeDnsHeader hdr ++ encodeDnsQuestions questions ++ encodeDnsRRs answers =
      pQd ++ encodeDnsRRs answers ++ [] := by
    simp [pQd]
  rw [hanNat, ← hpQdLen, hrrAppend, decodeDnsRRsAt_append pQd [] answers has]
  dsimp only
  rw [hnsNat]
  simp only [decodeDnsRRsAt, List.append_nil, List.length_append, beq_self_eq_true, ↓reduceIte]
  rfl

/-- Clean roundtrip corollary for standard recursive DNS queries (`mkStandardQuery`). -/
theorem decodeDnsMessage_mkStandardQuery
    (id : UInt16) (name : DnsName) (qtype : DnsQType := .a)
    (hname : ValidDnsName name) (hqtype : qtype.Canonical) :
    decodeDnsMessage (encodeDnsMessage (mkStandardQuery id name qtype)) =
      some (mkStandardQuery id name qtype) := by
  apply decodeDnsMessage_encodeDnsMessage
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (0 : UInt8).toNat < 16; decide
  · change (0 : UInt8).toNat < 16; decide
  · simp [mkStandardQuery]
  · simp [mkStandardQuery]
  · intro q hq
    simp only [mkStandardQuery, List.mem_singleton] at hq
    subst hq
    exact ⟨hname, hqtype⟩
  · intro rr hrr
    simp [mkStandardQuery] at hrr

/-- Clean roundtrip corollary for standard IPv4 A-record DNS responses (`mkAResponse`). -/
theorem decodeDnsMessage_mkAResponse
    (id : UInt16) (name : DnsName) (addr : Ipv4Addr) (ttl : UInt32 := 60)
    (hname : ValidDnsName name) :
    decodeDnsMessage (encodeDnsMessage (mkAResponse id name addr ttl)) =
      some (mkAResponse id name addr ttl) := by
  apply decodeDnsMessage_encodeDnsMessage
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (0 : UInt8).toNat < 16; decide
  · change (0 : UInt8).toNat < 16; decide
  · simp [mkAResponse]
  · simp [mkAResponse]
  · intro q hq
    simp only [mkAResponse, List.mem_singleton] at hq
    subst hq
    exact ⟨hname, trivial⟩
  · intro rr hrr
    simp only [mkAResponse, List.mem_singleton] at hrr
    subst hrr
    exact ⟨hname, trivial, trivial⟩

/-- Fail-closed rejection of DNS messages shorter than the 12-byte header. -/
theorem decodeDnsMessage_rejects_short (bs : List UInt8) (h : bs.length < 12) :
    decodeDnsMessage bs = none := by
  unfold decodeDnsMessage
  rw [decodeDnsHeader_rejects_short bs h]

/-- Fail-closed concrete security test: a DNS message whose question name contains a compression
self-pointer (`[0xC0, 0x0C]` at offset 12) is rejected. -/
theorem decodeDnsMessage_rejects_compression_loop :
    decodeDnsMessage
      [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01] = none := rfl

/-- Fail-closed concrete security test: an IPv4 `A` answer record with `rdlength = 3 ≠ 4` is
rejected. -/
theorem decodeDnsMessage_rejects_bad_a_rdlen :
    decodeDnsMessage
      [0x12, 0x34, 0x81, 0x80, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x03,
       0x01, 0x02, 0x03] = none := rfl

/-- Positive RFC 1035 compressed response witness: a standard DNS response for `"com"` where the
answer RR uses pointer `[0xC0, 0x0C]` referencing the question name at offset 12 decodes cleanly
to `mkAResponse 0x1234 [[0x63, 0x6F, 0x6D]] ⟨93, 184, 216, 34⟩ 60`. -/
theorem decodeDnsMessage_compressed_response_example :
    decodeDnsMessage
      [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
       0x03, 0x63, 0x6F, 0x6D, 0x00, 0x00, 0x01, 0x00, 0x01,
       0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
       93, 184, 216, 34] =
      some (mkAResponse 0x1234 [[0x63, 0x6F, 0x6D]] ⟨93, 184, 216, 34⟩ 60) := by
  decide

/-- Positive RFC 1035 compressed `CNAME` RDATA witness: answer name uses `[0xC0, 0x0C]` and
`CNAME` RDATA `"www" + [0xC0, 0x0C]` resolves cleanly to `["www", "com"]`. -/
theorem decodeDnsMessage_compressed_cname_example :
    decodeDnsMessage
      [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
       0x03, 0x63, 0x6F, 0x6D, 0x00, 0x00, 0x05, 0x00, 0x01,
       0xC0, 0x0C, 0x00, 0x05, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x06,
       0x03, 0x77, 0x77, 0x77, 0xC0, 0x0C] =
      some { id        := 0x1234
             flags     := { qr := true, opcode := 0, aa := false, tc := false,
                            rd := true, ra := true, rcode := 0 }
             questions := [{ qname := [[0x63, 0x6F, 0x6D]], qtype := .cname, qclass := dnsClassIn }]
             answers   := [{ name   := [[0x63, 0x6F, 0x6D]]
                             rtype  := .cname
                             rclass := dnsClassIn
                             ttl    := 60
                             rdata  := .cname [[0x77, 0x77, 0x77], [0x63, 0x6F, 0x6D]] }] } := by
  decide

/-! ## 4. RFC 3596 IPv6 `AAAA` Responses & RFC 6891 EDNS0 `OPT` Pseudo-RR -/

/-- Construct a standard DNS IPv6 `AAAA`-record response (`QR = 1`, `OPCODE = 0`, `RD = true`,
`RA = true`, `RCODE = 0`, echoing the `AAAA` question and returning one 16-byte IPv6 answer). -/
def mkAaaaResponse (id : UInt16) (name : DnsName) (addr : Ipv6Addr) (ttl : UInt32 := 60) :
    DnsMessage :=
  { id        := id
    flags     := { qr := true, opcode := 0, aa := false, tc := false,
                   rd := true, ra := true, rcode := 0 }
    questions := [{ qname := name, qtype := .aaaa, qclass := dnsClassIn }]
    answers   := [{ name   := name
                    rtype  := .aaaa
                    rclass := dnsClassIn
                    ttl    := ttl
                    rdata  := .aaaa addr }] }

/-- Clean roundtrip corollary for standard IPv6 `AAAA`-record DNS responses (`mkAaaaResponse`). -/
theorem decodeDnsMessage_mkAaaaResponse
    (id : UInt16) (name : DnsName) (addr : Ipv6Addr) (ttl : UInt32 := 60)
    (hname : ValidDnsName name) :
    decodeDnsMessage (encodeDnsMessage (mkAaaaResponse id name addr ttl)) =
      some (mkAaaaResponse id name addr ttl) := by
  apply decodeDnsMessage_encodeDnsMessage
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (0 : UInt8).toNat < 16; decide
  · change (0 : UInt8).toNat < 16; decide
  · simp [mkAaaaResponse]
  · simp [mkAaaaResponse]
  · intro q hq
    simp only [mkAaaaResponse, List.mem_singleton] at hq
    subst hq
    exact ⟨hname, trivial⟩
  · intro rr hrr
    simp only [mkAaaaResponse, List.mem_singleton] at hrr
    subst hrr
    exact ⟨hname, trivial, trivial⟩

/-- Fail-closed security theorem: any DNS message whose `AAAA` answer RR carries `rdlength ≠ 16`
is rejected for all `id`, valid `flags`, valid `name`, `rclass`, `ttl`, and trailing bytes. -/
theorem decodeDnsMessage_rejects_bad_aaaa_rdlen
    (id : UInt16) (flags : DnsFlags) (name : DnsName) (rclass : UInt16) (ttl : UInt32)
    (rdlen : UInt16) (rdataTail : List UInt8)
    (hflags : flags.Valid) (hname : ValidDnsName name) (hbad : rdlen.toNat ≠ 16) :
    decodeDnsMessage
      (encodeDnsHeader { id, flags, qdCount := 0, anCount := 1, nsCount := 0, arCount := 0 } ++
       encodeDnsName name ++ u16ToBe DnsQType.aaaa.toUInt16 ++ u16ToBe rclass ++
       u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) = none := by
  let hdr : DnsHeader := { id, flags, qdCount := 0, anCount := 1, nsCount := 0, arCount := 0 }
  let body := encodeDnsName name ++ u16ToBe DnsQType.aaaa.toUInt16 ++ u16ToBe rclass ++
    u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail
  have hrew0 :
      encodeDnsHeader hdr ++ encodeDnsName name ++ u16ToBe DnsQType.aaaa.toUInt16 ++
        u16ToBe rclass ++ u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail =
      encodeDnsHeader hdr ++ body := by
    simp [body, List.append_assoc]
  unfold decodeDnsMessage
  rw [hrew0, decodeDnsHeader_encodeDnsHeader hdr body hflags]
  dsimp only [hdr]
  have hqd0 : (0 : UInt16).toNat = 0 := rfl
  have han1 : (1 : UInt16).toNat = 1 := rfl
  rw [hqd0, han1]
  simp only [decodeDnsQuestionsAt]
  unfold decodeDnsRRsAt decodeDnsRRAt
  have hhdrLen : (encodeDnsHeader hdr).length = dnsHeaderLen := encodeDnsHeader_length hdr
  have h1 : encodeDnsHeader hdr ++ body =
      encodeDnsHeader hdr ++ encodeDnsName name ++
        (u16ToBe DnsQType.aaaa.toUInt16 ++ u16ToBe rclass ++
         u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) := by
    simp [body, List.append_assoc]
  rw [← hhdrLen, h1, decodeDnsNameAt_encodeDnsName (encodeDnsHeader hdr) _ name hname]
  dsimp only
  let p1 := encodeDnsHeader hdr ++ encodeDnsName name
  have hp1Len : p1.length = (encodeDnsHeader hdr).length + (encodeDnsName name).length := by
    simp [p1, List.length_append]
  have h2 :
      encodeDnsHeader hdr ++ encodeDnsName name ++
        (u16ToBe DnsQType.aaaa.toUInt16 ++ u16ToBe rclass ++
         u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) =
      p1 ++ u16ToBe DnsQType.aaaa.toUInt16 ++
        (u16ToBe rclass ++ u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) := by
    simp [p1, List.append_assoc]
  rw [h2, ← hp1Len, readU16At_append]
  dsimp only
  let p2 := p1 ++ u16ToBe DnsQType.aaaa.toUInt16
  have hp2Len : p2.length = p1.length + 2 := by
    simp [p2, List.length_append, u16ToBe_length]
  have h3 :
      p1 ++ u16ToBe DnsQType.aaaa.toUInt16 ++
        (u16ToBe rclass ++ u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) =
      p2 ++ u16ToBe rclass ++ (u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) := by
    simp [p2, List.append_assoc]
  rw [h3, ← hp2Len, readU16At_append]
  dsimp only
  let p3 := p2 ++ u16ToBe rclass
  have hp3Len : p3.length = p2.length + 2 := by
    simp [p3, List.length_append, u16ToBe_length]
  have h4 :
      p2 ++ u16ToBe rclass ++ (u32ToBe ttl ++ u16ToBe rdlen ++ rdataTail) =
      p3 ++ u32ToBe ttl ++ (u16ToBe rdlen ++ rdataTail) := by
    simp [p3, List.append_assoc]
  rw [h4, ← hp3Len, readU32At_append]
  dsimp only
  let p4 := p3 ++ u32ToBe ttl
  have hp4Len : p4.length = p3.length + 4 := by
    simp [p4, List.length_append, u32ToBe_length]
  have h5 :
      p3 ++ u32ToBe ttl ++ (u16ToBe rdlen ++ rdataTail) =
      p4 ++ u16ToBe rdlen ++ rdataTail := by
    simp [p4, List.append_assoc]
  rw [h5, ← hp4Len, readU16At_append]
  dsimp only
  have hne16 : (rdlen.toNat == 16) = false := beq_false_of_ne hbad
  simp only [DnsQType.ofUInt16_toUInt16 .aaaa trivial, hne16, Bool.false_eq_true, ↓reduceIte]

/-- Fail-closed concrete security witness: an IPv6 `AAAA` answer record carrying only 4 bytes
(`rdlength = 4 ≠ 16`) is rejected. -/
theorem decodeDnsMessage_rejects_bad_aaaa_rdlen_example :
    decodeDnsMessage
      [0x12, 0x34, 0x81, 0x80, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x1C, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
       0x7F, 0x00, 0x00, 0x01] = none := rfl

/-- Positive RFC 3596 compressed `AAAA` response witness: `"com"` answered with pointer
`[0xC0, 0x0C]` and 16-byte `::1` decodes cleanly to
`mkAaaaResponse 0x1234 [[0x63, 0x6F, 0x6D]] Ipv6Addr.localhost 60`. -/
theorem decodeDnsMessage_compressed_aaaa_example :
    decodeDnsMessage
      [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
       0x03, 0x63, 0x6F, 0x6D, 0x00, 0x00, 0x1C, 0x00, 0x01,
       0xC0, 0x0C, 0x00, 0x1C, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x10,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01] =
      some (mkAaaaResponse 0x1234 [[0x63, 0x6F, 0x6D]] Ipv6Addr.localhost 60) := by
  decide

/-- RFC 6891 §6.1 EDNS0 `OPT` pseudo-RR (`NAME = []`, `TYPE = 41`).
`udpPayloadSize` is stored in the RR `CLASS` field; `(extRcode, version, flags)` are packed into
the 32-bit `TTL` field; `options` holds the raw `{OPTION-CODE, OPTION-LENGTH, OPTION-DATA}`
RDATA octets. -/
structure Edns0Opt where
  udpPayloadSize : UInt16 := 1232
  extRcode       : UInt8 := 0
  version        : UInt8 := 0
  flags          : UInt16 := 0
  options        : List UInt8 := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether the DNSSEC OK (`DO`, bit 15 = `0x8000`) flag is set on an EDNS0 OPT record. -/
def Edns0Opt.dnssecOk (opt : Edns0Opt) : Bool :=
  (opt.flags &&& 0x8000) != 0

/-- Pack RFC 6891 §6.1.3 `(extRcode, version, flags)` into the 32-bit OPT `TTL` word. -/
def Edns0Opt.packTtl (extRcode version : UInt8) (flags : UInt16) : UInt32 :=
  UInt32.ofNat (extRcode.toNat * 16777216 + version.toNat * 65536 + flags.toNat)

/-- Encode an `Edns0Opt` into its wire `DnsRR` representation (`NAME = []`, `TYPE = .opt`,
`CLASS = udpPayloadSize`, `TTL = packTtl extRcode version flags`, `RDATA = .raw options`). -/
def Edns0Opt.toRR (opt : Edns0Opt) : DnsRR :=
  { name   := []
    rtype  := .opt
    rclass := opt.udpPayloadSize
    ttl    := Edns0Opt.packTtl opt.extRcode opt.version opt.flags
    rdata  := .raw opt.options }

/-- Decode an `Edns0Opt` from a `DnsRR`, failing closed unless `rr.name = []` (RFC 6891 §6.1.2),
`rr.rtype = .opt` (`41`), and `rr.rdata = .raw options`. -/
def Edns0Opt.ofRR? (rr : DnsRR) : Option Edns0Opt :=
  if rr.name == [] && rr.rtype == .opt then
    match rr.rdata with
    | .raw options =>
      let n := rr.ttl.toNat
      some { udpPayloadSize := rr.rclass
             extRcode       := UInt8.ofNat (n / 16777216)
             version        := UInt8.ofNat ((n / 65536) % 256)
             flags          := UInt16.ofNat (n % 65536)
             options        := options }
    | _ => none
  else
    none

/-- Exact lossless roundtrip for RFC 6891 EDNS0 OPT pseudo-RR encoding and decoding. -/
theorem Edns0Opt.ofRR_toRR (opt : Edns0Opt) :
    Edns0Opt.ofRR? opt.toRR = some opt := by
  rcases opt with ⟨udpPayloadSize, extRcode, version, flags, options⟩
  have he : extRcode.toNat < 256 := extRcode.toBitVec.isLt
  have hv : version.toNat < 256 := version.toBitVec.isLt
  have hf : flags.toNat < 65536 := flags.toBitVec.isLt
  have httl : (Edns0Opt.packTtl extRcode version flags).toNat =
      extRcode.toNat * 16777216 + version.toNat * 65536 + flags.toNat := by
    unfold Edns0Opt.packTtl
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold Edns0Opt.ofRR? Edns0Opt.toRR
  dsimp only
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, httl]
  congr 1
  congr 1
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  · apply UInt16.toNat_inj.mp
    rw [UInt16.toNat_ofNat']
    omega

theorem Edns0Opt.toRR_valid (opt : Edns0Opt) (hlen : opt.options.length < 65536) :
    ValidDnsRR opt.toRR := by
  refine ⟨⟨?_, ?_⟩, trivial, hlen⟩
  · intro l hl
    cases hl
  · simp [Edns0Opt.toRR, dnsNameWireLen]

theorem Edns0Opt.ofRR?_rejects_nonroot (rr : DnsRR) (h : rr.name ≠ []) :
    Edns0Opt.ofRR? rr = none := by
  unfold Edns0Opt.ofRR?
  have hne : (rr.name == []) = false := beq_false_of_ne h
  simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem Edns0Opt.ofRR?_rejects_nonopt (rr : DnsRR) (h : rr.rtype ≠ .opt) :
    Edns0Opt.ofRR? rr = none := by
  unfold Edns0Opt.ofRR?
  have hne : (rr.rtype == .opt) = false := beq_false_of_ne h
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Extract at most one RFC 6891 EDNS0 OPT record from an additional RR list, failing closed on
any malformed OPT record (e.g., non-root owner name) or duplicate OPT records (RFC 6891 §6.1.1). -/
def extractEdns0Opt : List DnsRR → Option (Option Edns0Opt)
  | [] => some none
  | rr :: rest =>
    if rr.rtype == .opt then
      match Edns0Opt.ofRR? rr with
      | none => none
      | some opt =>
        match extractEdns0Opt rest with
        | some none => some (some opt)
        | _         => none
    else
      extractEdns0Opt rest

/-- Encode a `DnsMessage` with one RFC 6891 EDNS0 `OPT` pseudo-RR in the additional section
(`arCount = 1`). -/
def encodeDnsMessageWithEdns0 (msg : DnsMessage) (opt : Edns0Opt) : List UInt8 :=
  let hdr : DnsHeader :=
    { id      := msg.id
      flags   := msg.flags
      qdCount := UInt16.ofNat msg.questions.length
      anCount := UInt16.ofNat msg.answers.length
      nsCount := 0
      arCount := 1 }
  encodeDnsHeader hdr ++
  encodeDnsQuestions msg.questions ++
  encodeDnsRRs msg.answers ++
  encodeDnsRR opt.toRR

/-- Decode a complete RFC 1035 / RFC 6891 DNS message and extract its optional EDNS0 `OPT`
pseudo-RR from the additional section. Fails closed on truncation, trailing bytes, malformed
RRs, malformed OPT records, or duplicate OPT records. -/
def decodeDnsMessageWithEdns0 (bs : List UInt8) : Option (DnsMessage × Option Edns0Opt) :=
  match decodeDnsHeader bs with
  | none => none
  | some (hdr, _rest) =>
    match decodeDnsQuestionsAt bs dnsHeaderLen hdr.qdCount.toNat with
    | none => none
    | some (questions, afterQd) =>
      match decodeDnsRRsAt bs afterQd hdr.anCount.toNat with
      | none => none
      | some (answers, afterAn) =>
        match decodeDnsRRsAt bs afterAn hdr.nsCount.toNat with
        | none => none
        | some (_authority, afterNs) =>
          match decodeDnsRRsAt bs afterNs hdr.arCount.toNat with
          | none => none
          | some (additional, afterAr) =>
            if afterAr == bs.length then
              match extractEdns0Opt additional with
              | none => none
              | some opt? =>
                some ({ id        := hdr.id
                        flags     := hdr.flags
                        questions := questions
                        answers   := answers }, opt?)
            else
              none

/-- Wire-level roundtrip for `encodeDnsMessageWithEdns0` / `decodeDnsMessageWithEdns0`,
recovering both the exact `DnsMessage` and the exact `Edns0Opt` record. -/
theorem decodeDnsMessageWithEdns0_encodeDnsMessageWithEdns0
    (msg : DnsMessage) (opt : Edns0Opt)
    (hv : ValidDnsMessage msg) (hopt : opt.options.length < 65536) :
    decodeDnsMessageWithEdns0 (encodeDnsMessageWithEdns0 msg opt) = some (msg, some opt) := by
  rcases msg with ⟨id, flags, questions, answers⟩
  rcases hv with ⟨hflags, hqLen, haLen, hqs, has⟩
  dsimp only at hflags hqLen haLen hqs has
  let hdr : DnsHeader :=
    { id      := id
      flags   := flags
      qdCount := UInt16.ofNat questions.length
      anCount := UInt16.ofNat answers.length
      nsCount := 0
      arCount := 1 }
  let tailAfterHdr := encodeDnsQuestions questions ++ encodeDnsRRs answers ++ encodeDnsRR opt.toRR
  have hrewHdr :
      encodeDnsHeader hdr ++ encodeDnsQuestions questions ++ encodeDnsRRs answers ++
        encodeDnsRR opt.toRR =
      encodeDnsHeader hdr ++ tailAfterHdr := by
    simp [tailAfterHdr, List.append_assoc]
  have hhdr :
      decodeDnsHeader
        (encodeDnsHeader hdr ++ encodeDnsQuestions questions ++ encodeDnsRRs answers ++
          encodeDnsRR opt.toRR) =
      some (hdr, tailAfterHdr) := by
    rw [hrewHdr]
    exact decodeDnsHeader_encodeDnsHeader hdr tailAfterHdr hflags
  unfold decodeDnsMessageWithEdns0 encodeDnsMessageWithEdns0
  dsimp only
  rw [hhdr]
  dsimp only
  have hqdNat : hdr.qdCount.toNat = questions.length := by
    dsimp [hdr]
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hqLen]
  have hanNat : hdr.anCount.toNat = answers.length := by
    dsimp [hdr]
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt haLen]
  have hnsNat : hdr.nsCount.toNat = 0 := rfl
  have harNat : hdr.arCount.toNat = 1 := rfl
  have hhdrLen : (encodeDnsHeader hdr).length = dnsHeaderLen := encodeDnsHeader_length hdr
  have hrewQd :
      encodeDnsHeader hdr ++ encodeDnsQuestions questions ++ encodeDnsRRs answers ++
        encodeDnsRR opt.toRR =
      encodeDnsHeader hdr ++ encodeDnsQuestions questions ++
        (encodeDnsRRs answers ++ encodeDnsRR opt.toRR) := by
    simp [List.append_assoc]
  rw [hqdNat, ← hhdrLen, hrewQd,
      decodeDnsQuestionsAt_append (encodeDnsHeader hdr)
        (encodeDnsRRs answers ++ encodeDnsRR opt.toRR) questions hqs]
  dsimp only
  let pQd := encodeDnsHeader hdr ++ encodeDnsQuestions questions
  have hpQdLen : pQd.length = (encodeDnsHeader hdr).length + (encodeDnsQuestions questions).length := by
    simp [pQd, List.length_append]
  have hrewAn :
      encodeDnsHeader hdr ++ encodeDnsQuestions questions ++
        (encodeDnsRRs answers ++ encodeDnsRR opt.toRR) =
      pQd ++ encodeDnsRRs answers ++ encodeDnsRR opt.toRR := by
    simp [pQd, List.append_assoc]
  rw [hanNat, ← hpQdLen, hrewAn,
      decodeDnsRRsAt_append pQd (encodeDnsRR opt.toRR) answers has]
  dsimp only
  rw [hnsNat]
  simp only [decodeDnsRRsAt]
  let pAn := pQd ++ encodeDnsRRs answers
  have hpAnLen : pAn.length = pQd.length + (encodeDnsRRs answers).length := by
    simp [pAn, List.length_append]
  have hrewAr :
      pQd ++ encodeDnsRRs answers ++ encodeDnsRR opt.toRR =
      pAn ++ encodeDnsRRs [opt.toRR] ++ [] := by
    simp [pAn, encodeDnsRRs]
  have harOne : hdr.arCount.toNat = ([opt.toRR] : List DnsRR).length := by
    rw [harNat]; rfl
  have hoptList : ∀ rr ∈ ([opt.toRR] : List DnsRR), ValidDnsRR rr := by
    intro rr hrr
    simp only [List.mem_singleton] at hrr
    subst hrr
    exact Edns0Opt.toRR_valid opt hopt
  rw [harOne, ← hpAnLen, hrewAr, decodeDnsRRsAt_append pAn [] [opt.toRR] hoptList]
  dsimp only
  simp only [List.append_nil, List.length_append, beq_self_eq_true, ↓reduceIte,
    extractEdns0Opt, Edns0Opt.ofRR_toRR]
  rfl

end IxOS.NetDns
