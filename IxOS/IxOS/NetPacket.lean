import IxOS.Types

/-!
# Verified Network Packet Codecs & RFC 1071 Checksums (`IxOS.NetPacket`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) network packet parser, encoder, and
RFC 1071 one's-complement checksum library for IxOS, suitable for direct `IxCC` compilation
and bare-metal VirtIO-net / wire-level packet verification.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero FFI; all theorems
depend exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Covered Protocols & Guarantees

1. **Big-Endian Network Codecs (`u16ToBe`, `u16OfBe`, `u32ToBe`, `u32OfBe`)**:
   Lossless roundtrip proofs for 16-bit and 32-bit network byte order.
2. **IPv4 Addressing & CIDR (`Ipv4Addr`, `Cidr4`)**:
   Packed `UInt32` and 4-byte codecs, RFC 1918 private / loopback / multicast classifiers,
   and safe CIDR prefix matching (`prefixLen ∈ 0..32`, rejecting `> 32`).
3. **Ethernet II Frames (`MacAddr`, `EthHeader`, 14 bytes)**:
   Exact 14-byte encoding/decoding with fail-closed short-input rejection.
4. **RFC 1071 16-Bit One's-Complement Internet Checksum (`onesCompAdd`, `fold16`, `sum16Be`,
   `inetChecksum`, `verifyInetChecksum`)**:
   Commutative/associative one's-complement arithmetic, exact `mod 65535` fold characterization,
   and self-verification for appended or even-aligned zero-slot checksums (even or odd payloads).
5. **RFC 791 IPv4 Header (`Ipv4Header`, 20 bytes, `ihl = 5`)**:
   Automatic RFC 1071 header checksum computation on encode and fail-closed validation on decode
   (length ≥ 20, version = 4, IHL = 5, totalLen ≥ 20, valid header checksum).
6. **RFC 768 UDP Header & Datagram (`UdpHeader`, `UdpPacket`)**:
   8-byte header codec, IPv4 pseudo-header checksum (with RFC 768 `0x0000 ↦ 0xFFFF` rule),
   and fail-closed datagram framing.
7. **RFC 9293 TCP Header (`TcpFlags`, `TcpHeader`, 20 bytes, `dataOffset = 5`)**:
   Lossless control-flag bitmask codec and 20-byte header framing.
8. **RFC 826 ARP Packet (`ArpOp`, `ArpPacket`, 28 bytes Ethernet/IPv4)**:
   Fail-closed validation of `htype = 1`, `ptype = 0x0800`, `hlen = 6`, `plen = 4`, and opcode.
9. **End-to-End UDP-over-IPv4 (`encapsulateUdpIpv4` / `decapsulateUdpIpv4`)**:
   Full encapsulation with valid IPv4 and UDP pseudo-header checksums and verified roundtrip
   decapsulation.
10. **RFC 8200 IPv6 Addressing, CIDR, Header & UDP-over-IPv6 (`Ipv6Addr`, `Cidr6`, `Ipv6Header`,
    `encapsulateUdpIpv6` / `decapsulateUdpIpv6`)**:
    4×32-bit big-endian IPv6 addresses with loopback, IPv4-mapped (`::ffff:0:0/96`), link-local
    (`fe80::/10`), ULA (`fc00::/7`), and multicast (`ff00::/8`) classifiers; safe 0..128 CIDR
    prefix matching; exact 40-byte RFC 8200 IPv6 header codecs; and end-to-end UDP-over-IPv6
    enforcing RFC 8200 §8.1 mandatory non-zero UDP pseudo-header checksums.
-/

set_option autoImplicit false

namespace IxOS.NetPacket

/-! ## 0. Byte-Stream & Unsigned-Integer Helpers -/

/-- Consume exactly `n` bytes from the front of a byte stream, failing closed if fewer
than `n` bytes remain. -/
def takeBytes : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0,     bs        => some ([], bs)
  | n + 1, b :: rest =>
    match takeBytes n rest with
    | some (xs, rem) => some (b :: xs, rem)
    | none           => none
  | _ + 1, []        => none

theorem takeBytes_append (xs ys : List UInt8) :
    takeBytes xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeBytes, ih]

theorem takeBytes_short (n : Nat) (bs : List UInt8) (h : bs.length < n) :
    takeBytes n bs = none := by
  induction n generalizing bs with
  | zero => omega
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [List.length_cons] at h
      simp only [takeBytes, ih rest (by omega)]

private theorem takeBytes_some_head (n : Nat) (b : UInt8) (rest xs rem : List UInt8)
    (h : takeBytes (n + 1) (b :: rest) = some (xs, rem)) :
    ∃ xs', xs = b :: xs' := by
  simp only [takeBytes] at h
  cases htake : takeBytes n rest with
  | none => rw [htake] at h; cases h
  | some p =>
    rw [htake] at h
    injection h with hpair
    injection hpair with hxs _
    exact ⟨p.1, hxs.symm⟩

private theorem u16_complement_toNat (x : UInt16) : (~~~x).toNat = 65535 - x.toNat := by
  have hx : x.toNat < 65536 := x.toBitVec.isLt
  change (~~~x.toBitVec).toNat = 65535 - x.toNat
  rw [BitVec.toNat_not]
  change 2 ^ 16 - 1 - x.toNat = 65535 - x.toNat
  omega

private theorem u32_shiftRight_toNat (x : UInt32) (n : Nat) (hn : n < 32) :
    (x >>> UInt32.ofNat n).toNat = x.toNat / 2 ^ n := by
  rw [UInt32.toNat_shiftRight]
  have hmod : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hmod32 : (UInt32.ofNat n).toNat % 32 = n := by
    rw [hmod]
    exact Nat.mod_eq_of_lt hn
  rw [hmod32, Nat.shiftRight_eq_div_pow]

/-! ## 1. Fixed-Width Network Big-Endian Byte Codecs (`u16ToBe`, `u16OfBe`, `u32ToBe`, `u32OfBe`) -/

/-- Decode a big-endian `UInt16` from two raw bytes (`b0` high, `b1` low). -/
def u16OfBeBytes (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (b0.toNat * 256 + b1.toNat)

/-- Decode a big-endian `UInt32` from four raw bytes (`b0` MSB .. `b3` LSB). -/
def u32OfBeBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

/-- Encode a `UInt16` into 2 big-endian (network byte order) bytes. -/
def u16ToBe (v : UInt16) : List UInt8 :=
  [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)]

/-- Decode a 2-byte big-endian `UInt16` from the front of a byte stream. -/
def u16OfBe : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest => some (u16OfBeBytes b0 b1, rest)
  | _                => none

/-- Encode a `UInt32` into 4 big-endian (network byte order) bytes. -/
def u32ToBe (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat / 16777216)
  , UInt8.ofNat ((v.toNat / 65536) % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256)
  , UInt8.ofNat (v.toNat % 256) ]

/-- Decode a 4-byte big-endian `UInt32` from the front of a byte stream. -/
def u32OfBe : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest => some (u32OfBeBytes b0 b1 b2 b3, rest)
  | _                            => none

theorem u16ToBe_length (v : UInt16) : (u16ToBe v).length = 2 := rfl

theorem u32ToBe_length (v : UInt32) : (u32ToBe v).length = 4 := rfl

theorem u16OfBeBytes_toNat (b0 b1 : UInt8) :
    (u16OfBeBytes b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  unfold u16OfBeBytes
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u32OfBeBytes_toNat (b0 b1 b2 b3 : UInt8) :
    (u32OfBeBytes b0 b1 b2 b3).toNat =
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  unfold u32OfBeBytes
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u16OfBeBytes_roundtrip (v : UInt16) :
    u16OfBeBytes (UInt8.ofNat (v.toNat / 256)) (UInt8.ofNat (v.toNat % 256)) = v := by
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  rw [u16OfBeBytes_toNat, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  omega

theorem u32OfBeBytes_roundtrip (v : UInt32) :
    u32OfBeBytes
      (UInt8.ofNat (v.toNat / 16777216))
      (UInt8.ofNat ((v.toNat / 65536) % 256))
      (UInt8.ofNat ((v.toNat / 256) % 256))
      (UInt8.ofNat (v.toNat % 256)) = v := by
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [u32OfBeBytes_toNat,
      UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : (v.toNat / 65536) % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : (v.toNat / 256) % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  omega

/-- Exact lossless roundtrip for 16-bit big-endian codec. -/
theorem u16OfBe_u16ToBe (v : UInt16) (rest : List UInt8) :
    u16OfBe (u16ToBe v ++ rest) = some (v, rest) := by
  simp only [u16ToBe, List.cons_append, List.nil_append, u16OfBe, u16OfBeBytes_roundtrip]

/-- Exact lossless roundtrip for 32-bit big-endian codec. -/
theorem u32OfBe_u32ToBe (v : UInt32) (rest : List UInt8) :
    u32OfBe (u32ToBe v ++ rest) = some (v, rest) := by
  simp only [u32ToBe, List.cons_append, List.nil_append, u32OfBe, u32OfBeBytes_roundtrip]

/-! ## 2. IPv4 Address & CIDR Classification (`Ipv4Addr`, `Cidr4`) -/

/-- An IPv4 address `b0.b1.b2.b3` in network octet order. -/
structure Ipv4Addr where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Pack an IPv4 address into a big-endian `UInt32` (`(b0 << 24) | (b1 << 16) | (b2 << 8) | b3`). -/
def Ipv4Addr.toUInt32 (ip : Ipv4Addr) : UInt32 :=
  u32OfBeBytes ip.b0 ip.b1 ip.b2 ip.b3

/-- Unpack a big-endian `UInt32` into its four IPv4 octets. -/
def Ipv4Addr.ofUInt32 (v : UInt32) : Ipv4Addr :=
  { b0 := UInt8.ofNat (v.toNat / 16777216)
    b1 := UInt8.ofNat ((v.toNat / 65536) % 256)
    b2 := UInt8.ofNat ((v.toNat / 256) % 256)
    b3 := UInt8.ofNat (v.toNat % 256) }

/-- Encode an IPv4 address into its 4 network-order bytes. -/
def Ipv4Addr.toBeBytes (ip : Ipv4Addr) : List UInt8 :=
  [ip.b0, ip.b1, ip.b2, ip.b3]

/-- Decode an exact 4-byte network-order IPv4 address. -/
def Ipv4Addr.ofBeBytes? : List UInt8 → Option Ipv4Addr
  | [b0, b1, b2, b3] => some ⟨b0, b1, b2, b3⟩
  | _                => none

/-- Loopback host address `127.0.0.1`. -/
def Ipv4Addr.localhost : Ipv4Addr := ⟨127, 0, 0, 1⟩

/-- Unspecified IPv4 address `0.0.0.0`. -/
def Ipv4Addr.unspecified : Ipv4Addr := ⟨0, 0, 0, 0⟩

/-- Limited broadcast IPv4 address `255.255.255.255`. -/
def Ipv4Addr.broadcast : Ipv4Addr := ⟨255, 255, 255, 255⟩

/-- Whether `ip` belongs to the loopback block `127.0.0.0/8`. -/
def Ipv4Addr.isLoopback (ip : Ipv4Addr) : Bool :=
  ip.b0 == 127

/-- Whether `ip` belongs to an RFC 1918 private block:
`10.0.0.0/8`, `172.16.0.0/12`, or `192.168.0.0/16`. -/
def Ipv4Addr.isPrivate (ip : Ipv4Addr) : Bool :=
  (ip.b0 == 10) ||
  (ip.b0 == 172 && decide (16 ≤ ip.b1.toNat) && decide (ip.b1.toNat ≤ 31)) ||
  (ip.b0 == 192 && ip.b1 == 168)

/-- Whether `ip` belongs to the IPv4 multicast block `224.0.0.0/4` (`224.0.0.0..239.255.255.255`). -/
def Ipv4Addr.isMulticast (ip : Ipv4Addr) : Bool :=
  decide (224 ≤ ip.b0.toNat) && decide (ip.b0.toNat ≤ 239)

/-- An IPv4 CIDR prefix `network / prefixLen`. -/
structure Cidr4 where
  network   : Ipv4Addr
  prefixLen : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Test whether `ip` falls inside the CIDR prefix `c`.
Safe for all `prefixLen ∈ 0..32` (avoiding 32-bit shift wraparound at `prefixLen = 0`);
fails closed (`false`) when `prefixLen > 32`. -/
def Cidr4.contains (c : Cidr4) (ip : Ipv4Addr) : Bool :=
  if c.prefixLen > 32 then
    false
  else if c.prefixLen == 0 then
    true
  else
    let shift := UInt32.ofNat (32 - c.prefixLen)
    (ip.toUInt32 >>> shift) == (c.network.toUInt32 >>> shift)

theorem Ipv4Addr.toBeBytes_length (ip : Ipv4Addr) : ip.toBeBytes.length = 4 := rfl

theorem Ipv4Addr.toUInt32_toNat (ip : Ipv4Addr) :
    ip.toUInt32.toNat =
      ip.b0.toNat * 16777216 + ip.b1.toNat * 65536 + ip.b2.toNat * 256 + ip.b3.toNat :=
  u32OfBeBytes_toNat ip.b0 ip.b1 ip.b2 ip.b3

theorem Ipv4Addr.ofUInt32_toUInt32 (ip : Ipv4Addr) :
    Ipv4Addr.ofUInt32 ip.toUInt32 = ip := by
  rcases ip with ⟨b0, b1, b2, b3⟩
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hval : (Ipv4Addr.mk b0 b1 b2 b3).toUInt32.toNat =
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat :=
    Ipv4Addr.toUInt32_toNat ⟨b0, b1, b2, b3⟩
  unfold Ipv4Addr.ofUInt32
  congr 1 <;> apply UInt8.toNat_inj.mp <;> rw [UInt8.toNat_ofNat', hval] <;> omega

theorem Ipv4Addr.toUInt32_ofUInt32 (v : UInt32) :
    (Ipv4Addr.ofUInt32 v).toUInt32 = v :=
  u32OfBeBytes_roundtrip v

theorem Ipv4Addr.ofBeBytes_toBeBytes (ip : Ipv4Addr) :
    Ipv4Addr.ofBeBytes? ip.toBeBytes = some ip := rfl

private theorem Ipv4Addr.toUInt32_shr24_toNat (ip : Ipv4Addr) :
    (ip.toUInt32 >>> 24).toNat = ip.b0.toNat := by
  have h1 : ip.b1.toNat < 256 := ip.b1.toBitVec.isLt
  have h2 : ip.b2.toNat < 256 := ip.b2.toBitVec.isLt
  have h3 : ip.b3.toNat < 256 := ip.b3.toBitVec.isLt
  have hshift := u32_shiftRight_toNat ip.toUInt32 24 (by omega)
  have hval := Ipv4Addr.toUInt32_toNat ip
  change (ip.toUInt32 >>> UInt32.ofNat 24).toNat = ip.b0.toNat
  rw [hshift, hval]
  omega

theorem Ipv4Addr.isLoopback_iff_u32 (ip : Ipv4Addr) :
    ip.isLoopback = true ↔ ip.toUInt32 >>> 24 = 127 := by
  unfold Ipv4Addr.isLoopback
  constructor
  · intro h
    have hb0 : ip.b0 = 127 := beq_iff_eq.mp h
    apply UInt32.toNat_inj.mp
    rw [Ipv4Addr.toUInt32_shr24_toNat, hb0]
    rfl
  · intro h
    have hnat : (ip.toUInt32 >>> 24).toNat = (127 : UInt32).toNat := congrArg UInt32.toNat h
    rw [Ipv4Addr.toUInt32_shr24_toNat] at hnat
    have hb0 : ip.b0 = 127 := UInt8.toNat_inj.mp hnat
    exact beq_iff_eq.mpr hb0

theorem Ipv4Addr.localhost_isLoopback : Ipv4Addr.localhost.isLoopback = true := rfl

theorem Cidr4.contains_self (c : Cidr4) (h : c.prefixLen ≤ 32) :
    c.contains c.network = true := by
  unfold Cidr4.contains
  have hgt : ¬ c.prefixLen > 32 := by omega
  simp only [hgt, ↓reduceIte]
  split
  · rfl
  · exact beq_self_eq_true _

theorem Cidr4.contains_invalid_prefix (c : Cidr4) (ip : Ipv4Addr) (h : 32 < c.prefixLen) :
    c.contains ip = false := by
  unfold Cidr4.contains
  have hgt : c.prefixLen > 32 := h
  simp only [hgt, ↓reduceIte]

theorem Cidr4.contains_zero (c : Cidr4) (ip : Ipv4Addr) (h : c.prefixLen = 0) :
    c.contains ip = true := by
  unfold Cidr4.contains
  simp [h]

theorem Cidr4.contains_host (c : Cidr4) (ip : Ipv4Addr) (h : c.prefixLen = 32) :
    c.contains ip = true ↔ ip = c.network := by
  unfold Cidr4.contains
  dsimp only
  simp only [h, show ¬ (32 > 32) by omega, show (32 == 0) = false by rfl,
    Bool.false_eq_true, ↓reduceIte]
  have h0 : UInt32.ofNat (32 - 32) = (0 : UInt32) := rfl
  rw [h0]
  have hshr : ∀ x : UInt32, x >>> 0 = x := by
    intro x
    apply UInt32.toNat_inj.mp
    have hs := u32_shiftRight_toNat x 0 (by omega)
    change (x >>> UInt32.ofNat 0).toNat = x.toNat
    rw [hs]
    omega
  rw [hshr, hshr, beq_iff_eq]
  constructor
  · intro heq
    have := congrArg Ipv4Addr.ofUInt32 heq
    rwa [Ipv4Addr.ofUInt32_toUInt32, Ipv4Addr.ofUInt32_toUInt32] at this
  · intro heq
    rw [heq]

theorem Cidr4.loopback_contains_iff (ip : Ipv4Addr) :
    ({ network := ⟨127, 0, 0, 0⟩, prefixLen := 8 } : Cidr4).contains ip = ip.isLoopback := by
  have hnet : (⟨127, 0, 0, 0⟩ : Ipv4Addr).toUInt32 >>> 24 = 127 := by
    apply UInt32.toNat_inj.mp
    rw [Ipv4Addr.toUInt32_shr24_toNat]
    rfl
  have h24 : UInt32.ofNat (32 - 8) = (24 : UInt32) := rfl
  have hcond : ({ network := ⟨127, 0, 0, 0⟩, prefixLen := 8 } : Cidr4).contains ip =
      ((ip.toUInt32 >>> 24) == 127) := by
    unfold Cidr4.contains
    dsimp only
    simp only [show ¬ (8 > 32) by omega, show (8 == 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [h24, hnet]
  rw [hcond]
  cases hlb : ip.isLoopback with
  | true =>
    exact beq_iff_eq.mpr ((Ipv4Addr.isLoopback_iff_u32 ip).mp hlb)
  | false =>
    cases heq : ((ip.toUInt32 >>> 24) == 127) with
    | false => rfl
    | true =>
      have htrue := (Ipv4Addr.isLoopback_iff_u32 ip).mpr (beq_iff_eq.mp heq)
      rw [htrue] at hlb
      cases hlb

theorem Cidr4.multicast_contains_iff (ip : Ipv4Addr) :
    ({ network := ⟨224, 0, 0, 0⟩, prefixLen := 4 } : Cidr4).contains ip = ip.isMulticast := by
  have hshr28 : ∀ a : Ipv4Addr, (a.toUInt32 >>> 28).toNat = a.b0.toNat / 16 := by
    intro a
    have h1 : a.b1.toNat < 256 := a.b1.toBitVec.isLt
    have h2 : a.b2.toNat < 256 := a.b2.toBitVec.isLt
    have h3 : a.b3.toNat < 256 := a.b3.toBitVec.isLt
    have hs := u32_shiftRight_toNat a.toUInt32 28 (by omega)
    have hv := Ipv4Addr.toUInt32_toNat a
    change (a.toUInt32 >>> UInt32.ofNat 28).toNat = a.b0.toNat / 16
    rw [hs, hv]
    omega
  have h28 : UInt32.ofNat (32 - 4) = (28 : UInt32) := rfl
  unfold Cidr4.contains Ipv4Addr.isMulticast
  dsimp only
  simp only [show ¬ (4 > 32) by omega, show (4 == 0) = false by rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [h28]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro heq
    have hn := congrArg UInt32.toNat heq
    rw [hshr28, hshr28] at hn
    have h224 : (224 : UInt8).toNat = 224 := rfl
    rw [h224] at hn
    omega
  · intro ⟨hlo, hhi⟩
    apply UInt32.toNat_inj.mp
    rw [hshr28, hshr28]
    have h224 : (224 : UInt8).toNat = 224 := rfl
    rw [h224]
    omega

theorem Cidr4.private_contains_iff (ip : Ipv4Addr) :
    (({ network := ⟨10, 0, 0, 0⟩, prefixLen := 8 } : Cidr4).contains ip ||
     ({ network := ⟨172, 16, 0, 0⟩, prefixLen := 12 } : Cidr4).contains ip ||
     ({ network := ⟨192, 168, 0, 0⟩, prefixLen := 16 } : Cidr4).contains ip) =
      ip.isPrivate := by
  have hshr20 : ∀ a : Ipv4Addr, (a.toUInt32 >>> 20).toNat = a.b0.toNat * 16 + a.b1.toNat / 16 := by
    intro a
    have h1 : a.b1.toNat < 256 := a.b1.toBitVec.isLt
    have h2 : a.b2.toNat < 256 := a.b2.toBitVec.isLt
    have h3 : a.b3.toNat < 256 := a.b3.toBitVec.isLt
    have hs := u32_shiftRight_toNat a.toUInt32 20 (by omega)
    have hv := Ipv4Addr.toUInt32_toNat a
    change (a.toUInt32 >>> UInt32.ofNat 20).toNat = a.b0.toNat * 16 + a.b1.toNat / 16
    rw [hs, hv]
    omega
  have hshr16 : ∀ a : Ipv4Addr, (a.toUInt32 >>> 16).toNat = a.b0.toNat * 256 + a.b1.toNat := by
    intro a
    have h1 : a.b1.toNat < 256 := a.b1.toBitVec.isLt
    have h2 : a.b2.toNat < 256 := a.b2.toBitVec.isLt
    have h3 : a.b3.toNat < 256 := a.b3.toBitVec.isLt
    have hs := u32_shiftRight_toNat a.toUInt32 16 (by omega)
    have hv := Ipv4Addr.toUInt32_toNat a
    change (a.toUInt32 >>> UInt32.ofNat 16).toNat = a.b0.toNat * 256 + a.b1.toNat
    rw [hs, hv]
    omega
  have h10 : ({ network := ⟨10, 0, 0, 0⟩, prefixLen := 8 } : Cidr4).contains ip = (ip.b0 == 10) := by
    have h24 : UInt32.ofNat (32 - 8) = (24 : UInt32) := rfl
    unfold Cidr4.contains; dsimp only
    simp only [show ¬ (8 > 32) by omega, show (8 == 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [h24]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    · intro heq
      have hn := congrArg UInt32.toNat heq
      rw [Ipv4Addr.toUInt32_shr24_toNat, Ipv4Addr.toUInt32_shr24_toNat] at hn
      exact UInt8.toNat_inj.mp hn
    · intro heq
      apply UInt32.toNat_inj.mp
      rw [Ipv4Addr.toUInt32_shr24_toNat, Ipv4Addr.toUInt32_shr24_toNat, heq]
  have h172 : ({ network := ⟨172, 16, 0, 0⟩, prefixLen := 12 } : Cidr4).contains ip =
      (ip.b0 == 172 && decide (16 ≤ ip.b1.toNat) && decide (ip.b1.toNat ≤ 31)) := by
    have h20 : UInt32.ofNat (32 - 12) = (20 : UInt32) := rfl
    have h1 : ip.b1.toNat < 256 := ip.b1.toBitVec.isLt
    unfold Cidr4.contains; dsimp only
    simp only [show ¬ (12 > 32) by omega, show (12 == 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [h20]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro heq
      have hn := congrArg UInt32.toNat heq
      rw [hshr20, hshr20] at hn
      have ha : (172 : UInt8).toNat = 172 := rfl
      have hb : (16 : UInt8).toNat = 16 := rfl
      dsimp only at hn
      rw [ha, hb] at hn
      refine ⟨⟨UInt8.toNat_inj.mp (by omega), by omega⟩, by omega⟩
    · intro ⟨⟨hb0, hlo⟩, hhi⟩
      apply UInt32.toNat_inj.mp
      rw [hshr20, hshr20, hb0]
      have ha : (172 : UInt8).toNat = 172 := rfl
      have hb : (16 : UInt8).toNat = 16 := rfl
      dsimp only
      rw [ha, hb]
      omega
  have h192 : ({ network := ⟨192, 168, 0, 0⟩, prefixLen := 16 } : Cidr4).contains ip =
      (ip.b0 == 192 && ip.b1 == 168) := by
    have h16 : UInt32.ofNat (32 - 16) = (16 : UInt32) := rfl
    have h1 : ip.b1.toNat < 256 := ip.b1.toBitVec.isLt
    unfold Cidr4.contains; dsimp only
    simp only [show ¬ (16 > 32) by omega, show (16 == 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [h16]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · intro heq
      have hn := congrArg UInt32.toNat heq
      rw [hshr16, hshr16] at hn
      have ha : (192 : UInt8).toNat = 192 := rfl
      have hb : (168 : UInt8).toNat = 168 := rfl
      dsimp only at hn
      rw [ha, hb] at hn
      exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩
    · intro ⟨hb0, hb1⟩
      apply UInt32.toNat_inj.mp
      rw [hshr16, hshr16, hb0, hb1]
  rw [h10, h172, h192]
  rfl

/-! ## 3. Ethernet II Frame Header (`MacAddr`, `EthHeader`, 14 Bytes) -/

/-- 6-octet IEEE 802.3 / Ethernet II MAC address. -/
structure MacAddr where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Ethernet broadcast MAC address `ff:ff:ff:ff:ff:ff`. -/
def MacAddr.broadcast : MacAddr := ⟨0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF⟩

/-- All-zero MAC address `00:00:00:00:00:00`. -/
def MacAddr.zero : MacAddr := ⟨0, 0, 0, 0, 0, 0⟩

/-- Encode a MAC address into 6 raw wire bytes. -/
def MacAddr.toBytes (m : MacAddr) : List UInt8 :=
  [m.b0, m.b1, m.b2, m.b3, m.b4, m.b5]

/-- Decode a 6-byte MAC address from the front of a byte stream. -/
def decodeMacAddr : List UInt8 → Option (MacAddr × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    some (⟨b0, b1, b2, b3, b4, b5⟩, rest)
  | _ => none

/-- EtherType for IPv4 (`0x0800`). -/
def etherTypeIpv4 : UInt16 := 0x0800

/-- EtherType for ARP (`0x0806`). -/
def etherTypeArp : UInt16 := 0x0806

/-- EtherType for IPv6 (`0x86DD`). -/
def etherTypeIpv6 : UInt16 := 0x86DD

/-- Fixed Ethernet II header length in bytes (`14`). -/
def ethHeaderLen : Nat := 14

/-- Ethernet II 14-byte frame header (destination MAC, source MAC, big-endian EtherType). -/
structure EthHeader where
  dst       : MacAddr
  src       : MacAddr
  etherType : UInt16
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode an `EthHeader` into exactly 14 wire bytes. -/
def encodeEthHeader (h : EthHeader) : List UInt8 :=
  h.dst.toBytes ++ h.src.toBytes ++ u16ToBe h.etherType

/-- Decode a 14-byte Ethernet II header from the front of a byte stream. -/
def decodeEthHeader (bs : List UInt8) : Option (EthHeader × List UInt8) :=
  match decodeMacAddr bs with
  | none => none
  | some (dst, r1) =>
    match decodeMacAddr r1 with
    | none => none
    | some (src, r2) =>
      match u16OfBe r2 with
      | none => none
      | some (etherType, rest) =>
        some ({ dst, src, etherType }, rest)

theorem encodeEthHeader_length (h : EthHeader) : (encodeEthHeader h).length = 14 := rfl

theorem decodeEthHeader_encodeEthHeader (h : EthHeader) (rest : List UInt8) :
    decodeEthHeader (encodeEthHeader h ++ rest) = some (h, rest) := by
  rcases h with ⟨⟨d0, d1, d2, d3, d4, d5⟩, ⟨s0, s1, s2, s3, s4, s5⟩, et⟩
  simp only [encodeEthHeader, MacAddr.toBytes,
    List.cons_append, List.nil_append, decodeEthHeader, decodeMacAddr]
  rw [u16OfBe_u16ToBe]

theorem decodeEthHeader_short (bs : List UInt8) (h : bs.length < 14) :
    decodeEthHeader bs = none := by
  unfold decodeEthHeader
  cases h1 : decodeMacAddr bs with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨dst, r1⟩
    dsimp only
    have hr1 : bs.length = r1.length + 6 := by
      cases bs with
      | nil => simp [decodeMacAddr] at h1
      | cons b0 bs1 => cases bs1 with
        | nil => simp [decodeMacAddr] at h1
        | cons b1 bs2 => cases bs2 with
          | nil => simp [decodeMacAddr] at h1
          | cons b2 bs3 => cases bs3 with
            | nil => simp [decodeMacAddr] at h1
            | cons b3 bs4 => cases bs4 with
              | nil => simp [decodeMacAddr] at h1
              | cons b4 bs5 => cases bs5 with
                | nil => simp [decodeMacAddr] at h1
                | cons b5 bs6 =>
                  simp only [decodeMacAddr, Option.some.injEq, Prod.mk.injEq] at h1
                  rw [← h1.2]
                  simp [List.length_cons]
    cases h2 : decodeMacAddr r1 with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨src, r2⟩
      dsimp only
      have hr2 : r1.length = r2.length + 6 := by
        cases r1 with
        | nil => simp [decodeMacAddr] at h2
        | cons b0 bs1 => cases bs1 with
          | nil => simp [decodeMacAddr] at h2
          | cons b1 bs2 => cases bs2 with
            | nil => simp [decodeMacAddr] at h2
            | cons b2 bs3 => cases bs3 with
              | nil => simp [decodeMacAddr] at h2
              | cons b3 bs4 => cases bs4 with
                | nil => simp [decodeMacAddr] at h2
                | cons b4 bs5 => cases bs5 with
                  | nil => simp [decodeMacAddr] at h2
                  | cons b5 bs6 =>
                    simp only [decodeMacAddr, Option.some.injEq, Prod.mk.injEq] at h2
                    rw [← h2.2]
                    simp [List.length_cons]
      have hlt2 : r2.length < 2 := by omega
      cases r2 with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp [List.length_cons] at hlt2
          omega

/-! ## 4. RFC 1071 16-Bit One's-Complement Internet Checksum -/

/-- 16-bit one's-complement addition with end-around carry (RFC 1071). -/
def onesCompAdd (a b : UInt16) : UInt16 :=
  let s := a.toNat + b.toNat
  UInt16.ofNat ((s % 65536) + (s / 65536))

/-- Fold an arbitrary natural-number sum into a 16-bit one's-complement word.
Matches iterated end-around carry folding `n ↦ (n % 65536) + (n / 65536)` identically:
`0` maps to `0`, and every positive `n` maps to the unique value in `[1 .. 65535]`
congruent to `n (mod 65535)`. -/
def fold16 (n : Nat) : UInt16 :=
  if n == 0 then 0
  else UInt16.ofNat (((n - 1) % 65535) + 1)

/-- Raw natural-number sum of big-endian 16-bit words in `bs` (zero-padding a trailing odd byte). -/
def sum16Raw : List UInt8 → Nat
  | b0 :: b1 :: rest => (b0.toNat * 256 + b1.toNat) + sum16Raw rest
  | [b0]             => b0.toNat * 256
  | []               => 0

/-- One's-complement 16-bit big-endian sum of a byte stream, zero-padding a trailing odd byte
per RFC 1071. -/
def sum16Be : List UInt8 → UInt16
  | b0 :: b1 :: rest => onesCompAdd (u16OfBeBytes b0 b1) (sum16Be rest)
  | [b0]             => u16OfBeBytes b0 0
  | []               => 0

/-- RFC 1071 16-bit Internet checksum: bitwise one's complement of `sum16Be bs`. -/
def inetChecksum (bs : List UInt8) : UInt16 :=
  ~~~(sum16Be bs)

/-- Verify an RFC 1071 checksum over a byte sequence that includes its checksum field. -/
def verifyInetChecksum (bs : List UInt8) : Bool :=
  inetChecksum bs == 0

theorem onesCompAdd_toNat (a b : UInt16) :
    (onesCompAdd a b).toNat =
      (a.toNat + b.toNat) % 65536 + (a.toNat + b.toNat) / 65536 := by
  have ha : a.toNat < 65536 := a.toBitVec.isLt
  have hb : b.toNat < 65536 := b.toBitVec.isLt
  unfold onesCompAdd
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem onesCompAdd_comm (a b : UInt16) : onesCompAdd a b = onesCompAdd b a := by
  apply UInt16.toNat_inj.mp
  rw [onesCompAdd_toNat, onesCompAdd_toNat, Nat.add_comm a.toNat b.toNat]

theorem onesCompAdd_zero_left (a : UInt16) : onesCompAdd 0 a = a := by
  apply UInt16.toNat_inj.mp
  have ha : a.toNat < 65536 := a.toBitVec.isLt
  rw [onesCompAdd_toNat]
  change (0 + a.toNat) % 65536 + (0 + a.toNat) / 65536 = a.toNat
  omega

theorem onesCompAdd_zero_right (a : UInt16) : onesCompAdd a 0 = a := by
  rw [onesCompAdd_comm, onesCompAdd_zero_left]

theorem onesCompAdd_complement (a : UInt16) : onesCompAdd a (~~~a) = 0xFFFF := by
  apply UInt16.toNat_inj.mp
  have ha : a.toNat < 65536 := a.toBitVec.isLt
  rw [onesCompAdd_toNat, u16_complement_toNat]
  change (a.toNat + (65535 - a.toNat)) % 65536 + (a.toNat + (65535 - a.toNat)) / 65536 = 65535
  omega

theorem fold16_toNat (n : Nat) :
    (fold16 n).toNat = if n = 0 then 0 else ((n - 1) % 65535) + 1 := by
  unfold fold16
  cases n with
  | zero => rfl
  | succ k =>
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, UInt16.toNat_ofNat']
    have hlt : k % 65535 + 1 < 65536 := by omega
    exact Nat.mod_eq_of_lt hlt

theorem fold16_of_lt (n : Nat) (h : n < 65536) : fold16 n = UInt16.ofNat n := by
  apply UInt16.toNat_inj.mp
  rw [fold16_toNat, UInt16.toNat_ofNat', Nat.mod_eq_of_lt h]
  cases n with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hk : k < 65535 := by omega
    rw [Nat.mod_eq_of_lt hk]

theorem fold16_of_u16 (a : UInt16) : fold16 a.toNat = a := by
  have ha : a.toNat < 2 ^ 16 := a.toBitVec.isLt
  rw [fold16_of_lt a.toNat ha]
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt ha]

/-- Exact modular `mod 65535` characterization of `fold16`. -/
theorem fold16_mod_65535 (n : Nat) : (fold16 n).toNat % 65535 = n % 65535 := by
  rw [fold16_toNat]
  cases n with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-- `fold16` is invariant under the RFC 1071 end-around carry step. -/
theorem fold16_carry_step (n : Nat) : fold16 ((n % 65536) + (n / 65536)) = fold16 n := by
  apply UInt16.toNat_inj.mp
  rw [fold16_toNat, fold16_toNat]
  cases n with
  | zero => rfl
  | succ k =>
    have hpos : (k + 1) % 65536 + (k + 1) / 65536 ≠ 0 := by omega
    simp only [hpos, Nat.succ_ne_zero, ↓reduceIte]
    have hrel : (k + 1) % 65536 + (k + 1) / 65536 - 1 + 65535 * ((k + 1) / 65536) = k := by
      omega
    have hmod : ((k + 1) % 65536 + (k + 1) / 65536 - 1) % 65535 = k % 65535 := by
      have h1 : (((k + 1) % 65536 + (k + 1) / 65536 - 1) + 65535 * ((k + 1) / 65536)) % 65535 =
          k % 65535 := congrArg (· % 65535) hrel
      rw [Nat.add_mul_mod_self_left] at h1
      exact h1
    omega

/-- `fold16` is a monoid homomorphism from `(Nat, +)` to `(UInt16, onesCompAdd)`. -/
theorem fold16_add (m n : Nat) : fold16 (m + n) = onesCompAdd (fold16 m) (fold16 n) := by
  cases m with
  | zero =>
    simp only [Nat.zero_add]
    change fold16 n = onesCompAdd 0 (fold16 n)
    rw [onesCompAdd_zero_left]
  | succ m' =>
    cases n with
    | zero =>
      simp only [Nat.add_zero]
      change fold16 (m' + 1) = onesCompAdd (fold16 (m' + 1)) 0
      rw [onesCompAdd_zero_right]
    | succ n' =>
      apply UInt16.toNat_inj.mp
      rw [fold16_toNat, onesCompAdd_toNat, fold16_toNat, fold16_toNat]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show m' + 1 + (n' + 1) ≠ 0 by omega]
      have hm : m' % 65535 < 65535 := Nat.mod_lt _ (by omega)
      have hn : n' % 65535 < 65535 := Nat.mod_lt _ (by omega)
      have hmod : (m' + 1 + (n' + 1) - 1) % 65535 = (m' % 65535 + n' % 65535 + 1) % 65535 := by
        have h1 : m' + 1 + (n' + 1) - 1 = (m' + n') + 1 := by omega
        rw [h1, Nat.add_mod (m' + n') 1, Nat.add_mod m' n',
            ← Nat.add_mod (m' % 65535 + n' % 65535) 1]
      rw [hmod]
      omega

theorem onesCompAdd_assoc (a b c : UInt16) :
    onesCompAdd (onesCompAdd a b) c = onesCompAdd a (onesCompAdd b c) := by
  rw [← fold16_of_u16 a, ← fold16_of_u16 b, ← fold16_of_u16 c,
      ← fold16_add, ← fold16_add, ← fold16_add, ← fold16_add, Nat.add_assoc]

/-- Exact equivalence between iterative 16-bit one's-complement summing (`sum16Be`)
and `fold16` over the natural-number word sum (`sum16Raw`). -/
theorem sum16Be_eq_fold16 (bs : List UInt8) : sum16Be bs = fold16 (sum16Raw bs) := by
  match bs with
  | [] => rfl
  | [b0] =>
    simp only [sum16Be, sum16Raw]
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    rw [fold16_of_lt (b0.toNat * 256) (by omega)]
    apply UInt16.toNat_inj.mp
    rw [u16OfBeBytes_toNat, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [show (0 : UInt8).toNat = 0 by rfl, Nat.add_zero]
  | b0 :: b1 :: rest =>
    simp only [sum16Be, sum16Raw]
    rw [sum16Be_eq_fold16 rest, ← u16OfBeBytes_toNat b0 b1,
        fold16_add, fold16_of_u16]

theorem sum16Be_u16ToBe (v : UInt16) : sum16Be (u16ToBe v) = v := by
  simp only [u16ToBe, sum16Be, onesCompAdd_zero_right, u16OfBeBytes_roundtrip]

theorem sum16Be_append_even (xs ys : List UInt8) (heven : xs.length % 2 = 0) :
    sum16Be (xs ++ ys) = onesCompAdd (sum16Be xs) (sum16Be ys) := by
  match xs with
  | [] =>
    simp only [List.nil_append, sum16Be, onesCompAdd_zero_left]
  | [_] =>
    simp at heven
  | b0 :: b1 :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    simp only [List.cons_append, sum16Be]
    rw [sum16Be_append_even rest ys hrest, onesCompAdd_assoc]

/-- Inserting the RFC 1071 checksum at any even-aligned 2-byte zero slot (with arbitrary even or
odd trailing bytes) makes `verifyInetChecksum` return `true`. -/
theorem inetChecksum_insert_zero_slot (pre post : List UInt8) (hpre : pre.length % 2 = 0) :
    verifyInetChecksum
      (pre ++ u16ToBe (inetChecksum (pre ++ [0, 0] ++ post)) ++ post) = true := by
  unfold verifyInetChecksum inetChecksum
  have h1 : sum16Be (pre ++ [0, 0] ++ post) = onesCompAdd (sum16Be pre) (sum16Be post) := by
    rw [List.append_assoc, sum16Be_append_even pre ([0, 0] ++ post) hpre]
    simp only [List.cons_append, List.nil_append, sum16Be]
    have hz : u16OfBeBytes 0 0 = 0 := rfl
    rw [hz, onesCompAdd_zero_left]
  let csum : UInt16 := ~~~(sum16Be (pre ++ [0, 0] ++ post))
  have h2 : sum16Be (pre ++ u16ToBe csum ++ post) = 0xFFFF := by
    rw [List.append_assoc, sum16Be_append_even pre (u16ToBe csum ++ post) hpre,
        sum16Be_append_even (u16ToBe csum) post (by simp [u16ToBe]), sum16Be_u16ToBe]
    rw [← onesCompAdd_assoc, onesCompAdd_comm (sum16Be pre) csum, onesCompAdd_assoc,
        onesCompAdd_comm csum (onesCompAdd (sum16Be pre) (sum16Be post))]
    change onesCompAdd (onesCompAdd (sum16Be pre) (sum16Be post))
      (~~~(sum16Be (pre ++ [0, 0] ++ post))) = 0xFFFF
    rw [h1, onesCompAdd_complement]
  rw [h2]
  rfl

/-- RFC 768 variant: replacing a computed `0x0000` checksum with `0xFFFF` at any even-aligned
2-byte zero slot still satisfies `verifyInetChecksum = true` (since `0xFFFF +₁ 0xFFFF = 0xFFFF`). -/
theorem inetChecksum_insert_zero_slot_nonzero (pre post : List UInt8) (hpre : pre.length % 2 = 0) :
    let raw := inetChecksum (pre ++ [0, 0] ++ post)
    let csum := if raw == 0 then (0xFFFF : UInt16) else raw
    verifyInetChecksum (pre ++ u16ToBe csum ++ post) = true := by
  dsimp only
  split
  · rename_i hzero
    unfold verifyInetChecksum inetChecksum
    have hraw : ~~~(sum16Be (pre ++ [0, 0] ++ post)) = 0 := beq_iff_eq.mp hzero
    have hs_allones : sum16Be (pre ++ [0, 0] ++ post) = 0xFFFF := by
      apply UInt16.toNat_inj.mp
      have h0 : (~~~(sum16Be (pre ++ [0, 0] ++ post))).toNat = 0 := congrArg UInt16.toNat hraw
      rw [u16_complement_toNat] at h0
      have hlt : (sum16Be (pre ++ [0, 0] ++ post)).toNat < 65536 :=
        (sum16Be (pre ++ [0, 0] ++ post)).toBitVec.isLt
      change (sum16Be (pre ++ [0, 0] ++ post)).toNat = 65535
      omega
    have h1 : sum16Be (pre ++ [0, 0] ++ post) = onesCompAdd (sum16Be pre) (sum16Be post) := by
      rw [List.append_assoc, sum16Be_append_even pre ([0, 0] ++ post) hpre]
      simp only [List.cons_append, List.nil_append, sum16Be]
      have hz : u16OfBeBytes 0 0 = 0 := rfl
      rw [hz, onesCompAdd_zero_left]
    have hsum : onesCompAdd (sum16Be pre) (sum16Be post) = 0xFFFF := by
      rw [← h1, hs_allones]
    have h2 : sum16Be (pre ++ u16ToBe 0xFFFF ++ post) = 0xFFFF := by
      rw [List.append_assoc, sum16Be_append_even pre (u16ToBe 0xFFFF ++ post) hpre,
          sum16Be_append_even (u16ToBe 0xFFFF) post rfl, sum16Be_u16ToBe,
          ← onesCompAdd_assoc, onesCompAdd_comm (sum16Be pre) 0xFFFF, onesCompAdd_assoc,
          onesCompAdd_comm 0xFFFF (onesCompAdd (sum16Be pre) (sum16Be post)), hsum]
      rfl
    rw [h2]
    rfl
  · exact inetChecksum_insert_zero_slot pre post hpre

/-- Appending the 2 big-endian bytes of `inetChecksum bs` to any even-length byte list
produces a self-verifying byte sequence (`verifyInetChecksum = true`). -/
theorem inetChecksum_append_self (bs : List UInt8) (heven : bs.length % 2 = 0) :
    verifyInetChecksum (bs ++ u16ToBe (inetChecksum bs)) = true := by
  unfold verifyInetChecksum inetChecksum
  rw [sum16Be_append_even bs (u16ToBe (~~~(sum16Be bs))) heven, sum16Be_u16ToBe,
      onesCompAdd_complement]
  rfl

/-- RFC 1071 Section 3 canonical test vector (`00 01 f2 03 f4 f5 f6 f7` → checksum `0x220D`). -/
theorem inetChecksum_rfc1071_vector :
    inetChecksum [0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7] = 0x220D := rfl

/-! ## 5. RFC 791 IPv4 Header (`Ipv4Header`, 20 Bytes, `ihl = 5`) -/

/-- Fixed IPv4 header length without options (`ihl = 5` → `20` bytes). -/
def ipv4HeaderLen : Nat := 20

/-- IPv4 protocol number for ICMP (`1`). -/
def protoIcmp : UInt8 := 1

/-- IPv4 protocol number for TCP (`6`). -/
def protoTcp : UInt8 := 6

/-- IPv4 protocol number for UDP (`17`). -/
def protoUdp : UInt8 := 17

/-- RFC 791 IPv4 header (`version = 4`, `ihl = 5`; header checksum is computed automatically
by `encodeIpv4Header` and verified by `decodeIpv4Header`). -/
structure Ipv4Header where
  dscpEcn   : UInt8 := 0
  totalLen  : UInt16
  ident     : UInt16 := 0
  flagsFrag : UInt16 := 0
  ttl       : UInt8 := 64
  proto     : UInt8
  src       : Ipv4Addr
  dst       : Ipv4Addr
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Bytes `0..9` of an encoded IPv4 header (before the 2-byte checksum at bytes `10..11`). -/
def ipv4HeaderPrefix (h : Ipv4Header) : List UInt8 :=
  [0x45, h.dscpEcn] ++
  u16ToBe h.totalLen ++
  u16ToBe h.ident ++
  u16ToBe h.flagsFrag ++
  [h.ttl, h.proto]

/-- Bytes `12..19` of an encoded IPv4 header (source and destination IPv4 addresses). -/
def ipv4HeaderSuffix (h : Ipv4Header) : List UInt8 :=
  h.src.toBeBytes ++ h.dst.toBeBytes

/-- Encode an `Ipv4Header` into 20 wire bytes with a valid RFC 1071 header checksum at
bytes `10..11`. -/
def encodeIpv4Header (h : Ipv4Header) : List UInt8 :=
  let pre := ipv4HeaderPrefix h
  let post := ipv4HeaderSuffix h
  let csum := inetChecksum (pre ++ [0, 0] ++ post)
  pre ++ u16ToBe csum ++ post

/-- Decode and validate a 20-byte IPv4 header (`ihl = 5`) from the front of a byte stream.
Fails closed unless `bs.length ≥ 20`, `version = 4`, `ihl = 5`, `totalLen ≥ 20`, and the
RFC 1071 header checksum verifies. -/
def decodeIpv4Header (bs : List UInt8) : Option (Ipv4Header × List UInt8) :=
  match takeBytes 20 bs with
  | none => none
  | some (hdrBytes, rest) =>
    match hdrBytes with
    | [verIhl, dscpEcn, tl0, tl1, id0, id1, ff0, ff1, ttl, proto,
       _cs0, _cs1, s0, s1, s2, s3, d0, d1, d2, d3] =>
      let version := verIhl >>> 4
      let ihl := verIhl &&& 0x0F
      let totalLen := u16OfBeBytes tl0 tl1
      if version == 4 && ihl == 5 && decide (20 ≤ totalLen.toNat) &&
         verifyInetChecksum hdrBytes then
        some ({ dscpEcn   := dscpEcn
                totalLen  := totalLen
                ident     := u16OfBeBytes id0 id1
                flagsFrag := u16OfBeBytes ff0 ff1
                ttl       := ttl
                proto     := proto
                src       := ⟨s0, s1, s2, s3⟩
                dst       := ⟨d0, d1, d2, d3⟩ }, rest)
      else
        none
    | _ => none

theorem encodeIpv4Header_length (h : Ipv4Header) : (encodeIpv4Header h).length = 20 := by
  simp [encodeIpv4Header, ipv4HeaderPrefix, ipv4HeaderSuffix, u16ToBe, Ipv4Addr.toBeBytes]

theorem encodeIpv4Header_checksum_valid (h : Ipv4Header) :
    verifyInetChecksum (encodeIpv4Header h) = true := by
  unfold encodeIpv4Header
  exact inetChecksum_insert_zero_slot (ipv4HeaderPrefix h) (ipv4HeaderSuffix h)
    (by simp [ipv4HeaderPrefix, u16ToBe])

theorem decodeIpv4Header_encodeIpv4Header (h : Ipv4Header) (rest : List UInt8)
    (hlen : 20 ≤ h.totalLen.toNat) :
    decodeIpv4Header (encodeIpv4Header h ++ rest) = some (h, rest) := by
  have hvalid := encodeIpv4Header_checksum_valid h
  have htake : takeBytes 20 (encodeIpv4Header h ++ rest) = some (encodeIpv4Header h, rest) := by
    rw [← encodeIpv4Header_length h]
    exact takeBytes_append (encodeIpv4Header h) rest
  unfold decodeIpv4Header
  rw [htake]
  rcases h with ⟨dscpEcn, totalLen, ident, flagsFrag, ttl, proto,
    ⟨s0, s1, s2, s3⟩, ⟨d0, d1, d2, d3⟩⟩
  dsimp only at hlen hvalid ⊢
  let h0 : Ipv4Header :=
    ⟨dscpEcn, totalLen, ident, flagsFrag, ttl, proto, ⟨s0, s1, s2, s3⟩, ⟨d0, d1, d2, d3⟩⟩
  let csum := inetChecksum (ipv4HeaderPrefix h0 ++ [0, 0] ++ ipv4HeaderSuffix h0)
  have henc :
      encodeIpv4Header h0 =
      [0x45, dscpEcn,
       UInt8.ofNat (totalLen.toNat / 256), UInt8.ofNat (totalLen.toNat % 256),
       UInt8.ofNat (ident.toNat / 256), UInt8.ofNat (ident.toNat % 256),
       UInt8.ofNat (flagsFrag.toNat / 256), UInt8.ofNat (flagsFrag.toNat % 256),
       ttl, proto,
       UInt8.ofNat (csum.toNat / 256), UInt8.ofNat (csum.toNat % 256),
       s0, s1, s2, s3, d0, d1, d2, d3] := by
    simp [encodeIpv4Header, ipv4HeaderPrefix, ipv4HeaderSuffix, u16ToBe, Ipv4Addr.toBeBytes,
      h0, csum]
  change (match encodeIpv4Header h0 with | _ => _) = some (h0, rest)
  rw [henc] at hvalid ⊢
  dsimp only
  simp only [u16OfBeBytes_roundtrip, hvalid, decide_eq_true_eq.mpr hlen,
    show ((0x45 : UInt8) >>> 4 == 4) = true by rfl,
    show ((0x45 : UInt8) &&& 0x0F == 5) = true by rfl,
    Bool.and_true, ↓reduceIte]
  rfl

theorem decodeIpv4Header_rejects_bad_version (b0 : UInt8) (rest : List UInt8)
    (hver : b0 >>> 4 ≠ 4) :
    decodeIpv4Header (b0 :: rest) = none := by
  unfold decodeIpv4Header
  cases htake : takeBytes 20 (b0 :: rest) with
  | none => rfl
  | some p =>
    rcases p with ⟨hdrBytes, rem⟩
    obtain ⟨xs', rfl⟩ := takeBytes_some_head 19 b0 rest hdrBytes rem htake
    have hneq : (b0 >>> 4 == 4) = false := beq_false_of_ne hver
    match xs' with
    | [dscpEcn, tl0, tl1, id0, id1, ff0, ff1, ttl, proto,
       cs0, cs1, s0, s1, s2, s3, d0, d1, d2, d3] =>
      simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem decodeIpv4Header_rejects_short (bs : List UInt8) (h : bs.length < 20) :
    decodeIpv4Header bs = none := by
  unfold decodeIpv4Header
  rw [takeBytes_short 20 bs h]

theorem decodeIpv4Header_rejects_bad_ihl (b0 : UInt8) (rest : List UInt8)
    (hihl : b0 &&& 0x0F ≠ 5) :
    decodeIpv4Header (b0 :: rest) = none := by
  unfold decodeIpv4Header
  cases htake : takeBytes 20 (b0 :: rest) with
  | none => rfl
  | some p =>
    rcases p with ⟨hdrBytes, rem⟩
    obtain ⟨xs', rfl⟩ := takeBytes_some_head 19 b0 rest hdrBytes rem htake
    have hneq : (b0 &&& 0x0F == 5) = false := beq_false_of_ne hihl
    match xs' with
    | [dscpEcn, tl0, tl1, id0, id1, ff0, ff1, ttl, proto,
       cs0, cs1, s0, s1, s2, s3, d0, d1, d2, d3] =>
      simp only [hneq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem decodeIpv4Header_rejects_bad_checksum (bs hdr rem : List UInt8)
    (htake : takeBytes 20 bs = some (hdr, rem))
    (hbad : verifyInetChecksum hdr = false) :
    decodeIpv4Header bs = none := by
  unfold decodeIpv4Header
  rw [htake]
  dsimp only
  split
  · simp only [hbad, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-! ## 6. RFC 768 UDP Header & Datagram (`UdpHeader`, `UdpPacket`) -/

/-- Fixed UDP header length in bytes (`8`). -/
def udpHeaderLen : Nat := 8

/-- RFC 768 8-byte UDP header. -/
structure UdpHeader where
  srcPort  : UInt16
  dstPort  : UInt16
  length   : UInt16
  checksum : UInt16 := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A complete UDP datagram (ports, checksum, and payload; wire length is `8 + payload.length`). -/
structure UdpPacket where
  srcPort  : UInt16
  dstPort  : UInt16
  checksum : UInt16 := 0
  payload  : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode an 8-byte UDP header in network byte order. -/
def encodeUdpHeader (h : UdpHeader) : List UInt8 :=
  u16ToBe h.srcPort ++ u16ToBe h.dstPort ++ u16ToBe h.length ++ u16ToBe h.checksum

/-- Decode an 8-byte UDP header from the front of a byte stream. -/
def decodeUdpHeader (bs : List UInt8) : Option (UdpHeader × List UInt8) :=
  match u16OfBe bs with
  | none => none
  | some (srcPort, r1) =>
    match u16OfBe r1 with
    | none => none
    | some (dstPort, r2) =>
      match u16OfBe r2 with
      | none => none
      | some (length, r3) =>
        match u16OfBe r3 with
        | none => none
        | some (checksum, rest) =>
          some ({ srcPort, dstPort, length, checksum }, rest)

/-- RFC 768 12-byte IPv4 pseudo-header for UDP checksum calculation. -/
def ipv4UdpPseudoHeader (src dst : Ipv4Addr) (udpLen : UInt16) : List UInt8 :=
  src.toBeBytes ++ dst.toBeBytes ++ [0, protoUdp] ++ u16ToBe udpLen

/-- RFC 768 UDP checksum over the IPv4 pseudo-header and `udpBytes`.
When `udpBytes` carries a zeroed checksum field, returns the raw RFC 1071 checksum;
when `udpBytes` carries a valid transmitted checksum, returns `0`. -/
def udpPseudoChecksum (src dst : Ipv4Addr) (udpBytes : List UInt8) : UInt16 :=
  let pseudo := ipv4UdpPseudoHeader src dst (UInt16.ofNat udpBytes.length)
  inetChecksum (pseudo ++ udpBytes)

/-- RFC 768 transmitted UDP checksum: replaces a computed `0x0000` checksum with `0xFFFF`
because `0x0000` denotes "no checksum" in IPv4 UDP headers. -/
def udpTransmitChecksum (src dst : Ipv4Addr) (udpBytesZeroCsum : List UInt8) : UInt16 :=
  let raw := udpPseudoChecksum src dst udpBytesZeroCsum
  if raw == 0 then 0xFFFF else raw

/-- Encode a `UdpPacket` into its 8-byte header followed by `p.payload`. -/
def encodeUdpPacket (p : UdpPacket) : List UInt8 :=
  let hdr : UdpHeader :=
    { srcPort  := p.srcPort
      dstPort  := p.dstPort
      length   := UInt16.ofNat (udpHeaderLen + p.payload.length)
      checksum := p.checksum }
  encodeUdpHeader hdr ++ p.payload

/-- Decode a complete UDP datagram, validating `length ≥ 8`, `udpLen ≥ 8`, and an exact
payload slice of `udpLen - 8` bytes with no truncation or trailing garbage. -/
def decodeUdpPacket (bs : List UInt8) : Option UdpPacket :=
  match decodeUdpHeader bs with
  | none => none
  | some (hdr, rest) =>
    if 8 ≤ hdr.length.toNat then
      let payloadLen := hdr.length.toNat - 8
      match takeBytes payloadLen rest with
      | some (payload, []) =>
        some { srcPort  := hdr.srcPort
               dstPort  := hdr.dstPort
               checksum := hdr.checksum
               payload  := payload }
      | _ => none
    else
      none

theorem encodeUdpHeader_length (h : UdpHeader) : (encodeUdpHeader h).length = 8 := rfl

theorem decodeUdpHeader_encodeUdpHeader (h : UdpHeader) (rest : List UInt8) :
    decodeUdpHeader (encodeUdpHeader h ++ rest) = some (h, rest) := by
  rcases h with ⟨srcPort, dstPort, length, checksum⟩
  simp only [encodeUdpHeader, List.append_assoc, decodeUdpHeader, u16OfBe_u16ToBe]

theorem encodeUdpPacket_length (p : UdpPacket) :
    (encodeUdpPacket p).length = 8 + p.payload.length := by
  simp [encodeUdpPacket, encodeUdpHeader, u16ToBe]
  omega

theorem decodeUdpPacket_encodeUdpPacket (p : UdpPacket) (hlen : p.payload.length + 8 < 65536) :
    decodeUdpPacket (encodeUdpPacket p) = some p := by
  rcases p with ⟨srcPort, dstPort, checksum, payload⟩
  dsimp only at hlen
  unfold decodeUdpPacket encodeUdpPacket
  rw [decodeUdpHeader_encodeUdpHeader]
  have hlenNat : (UInt16.ofNat (udpHeaderLen + payload.length)).toNat = 8 + payload.length := by
    rw [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold udpHeaderLen; omega)
  simp only [hlenNat, show 8 ≤ 8 + payload.length by omega, ↓reduceIte,
    show 8 + payload.length - 8 = payload.length by omega]
  have htake : takeBytes payload.length payload = some (payload, []) := by
    simpa using takeBytes_append payload []
  rw [htake]

theorem decodeUdpPacket_rejects_short (bs : List UInt8) (h : bs.length < 8) :
    decodeUdpPacket bs = none := by
  unfold decodeUdpPacket decodeUdpHeader
  cases bs with
  | nil => rfl
  | cons b0 r0 => cases r0 with
    | nil => rfl
    | cons b1 r1 => cases r1 with
      | nil => rfl
      | cons b2 r2 => cases r2 with
        | nil => rfl
        | cons b3 r3 => cases r3 with
          | nil => rfl
          | cons b4 r4 => cases r4 with
            | nil => rfl
            | cons b5 r5 => cases r5 with
              | nil => rfl
              | cons b6 r6 => cases r6 with
                | nil => rfl
                | cons b7 r7 =>
                  simp [List.length_cons] at h
                  omega

theorem decodeUdpPacket_rejects_truncated (hdr : UdpHeader) (payload : List UInt8)
    (h : payload.length + 8 < hdr.length.toNat) :
    decodeUdpPacket (encodeUdpHeader hdr ++ payload) = none := by
  unfold decodeUdpPacket
  rw [decodeUdpHeader_encodeUdpHeader]
  simp only [show 8 ≤ hdr.length.toNat by omega, ↓reduceIte]
  rw [takeBytes_short (hdr.length.toNat - 8) payload (by omega)]

theorem udpTransmitChecksum_ne_zero (src dst : Ipv4Addr) (udpBytesZeroCsum : List UInt8) :
    udpTransmitChecksum src dst udpBytesZeroCsum ≠ 0 := by
  unfold udpTransmitChecksum
  dsimp only
  split
  · decide
  · rename_i hne
    intro h0
    apply hne
    exact beq_iff_eq.mpr h0

theorem udpTransmitChecksum_valid (src dst : Ipv4Addr) (srcPort dstPort : UInt16)
    (payload : List UInt8) :
    let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
    let csum := udpTransmitChecksum src dst udpZero
    let udpSigned := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
    udpPseudoChecksum src dst udpSigned = 0 := by
  dsimp only
  let udpLen : UInt16 := UInt16.ofNat (udpHeaderLen + payload.length)
  let pre : List UInt8 :=
    ipv4UdpPseudoHeader src dst udpLen ++ u16ToBe srcPort ++ u16ToBe dstPort ++ u16ToBe udpLen
  have hpreEven : pre.length % 2 = 0 := by
    simp [pre, ipv4UdpPseudoHeader, Ipv4Addr.toBeBytes, u16ToBe]
  have hlenZero : (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }).length =
      udpHeaderLen + payload.length := by
    simp [encodeUdpPacket, encodeUdpHeader, u16ToBe, udpHeaderLen]
    omega
  have hlenSigned : ∀ c : UInt16,
      (encodeUdpPacket { srcPort, dstPort, checksum := c, payload }).length =
      udpHeaderLen + payload.length := by
    intro c
    simp [encodeUdpPacket, encodeUdpHeader, u16ToBe, udpHeaderLen]
    omega
  have hdecomp : ∀ c : UInt16,
      ipv4UdpPseudoHeader src dst udpLen ++
        encodeUdpPacket { srcPort, dstPort, checksum := c, payload } =
      pre ++ u16ToBe c ++ payload := by
    intro c
    simp [pre, encodeUdpPacket, encodeUdpHeader, udpLen, List.append_assoc]
  have hzeroBytes : u16ToBe 0 = [0, 0] := rfl
  have hraw : udpPseudoChecksum src dst
      (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) =
      inetChecksum (pre ++ [0, 0] ++ payload) := by
    unfold udpPseudoChecksum
    dsimp only
    rw [hlenZero]
    change inetChecksum (ipv4UdpPseudoHeader src dst udpLen ++
      encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) = _
    rw [hdecomp 0, hzeroBytes]
  let raw := inetChecksum (pre ++ [0, 0] ++ payload)
  let csum : UInt16 := if raw == 0 then 0xFFFF else raw
  have hcsumEq : udpTransmitChecksum src dst
      (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) = csum := by
    unfold udpTransmitChecksum
    dsimp only
    rw [hraw]
  rw [hcsumEq]
  unfold udpPseudoChecksum
  dsimp only
  rw [hlenSigned csum]
  change inetChecksum (ipv4UdpPseudoHeader src dst udpLen ++
    encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }) = 0
  rw [hdecomp csum]
  have hver := inetChecksum_insert_zero_slot_nonzero pre payload hpreEven
  exact beq_iff_eq.mp hver

/-! ## 7. RFC 9293 TCP Header (`TcpFlags`, `TcpHeader`, 20 Bytes, `dataOffset = 5`) -/

/-- Fixed minimum TCP header length in bytes (`dataOffset = 5` → `20` bytes). -/
def tcpHeaderLen : Nat := 20

/-- RFC 9293 TCP control flag bits (bits 0..5 of byte 13: FIN, SYN, RST, PSH, ACK, URG). -/
structure TcpFlags where
  fin : Bool := false
  syn : Bool := false
  rst : Bool := false
  psh : Bool := false
  ack : Bool := false
  urg : Bool := false
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode `TcpFlags` into the low 6 control bits of the TCP flags octet. -/
def TcpFlags.toUInt8 (f : TcpFlags) : UInt8 :=
  (if f.fin then 0x01 else 0) +
  (if f.syn then 0x02 else 0) +
  (if f.rst then 0x04 else 0) +
  (if f.psh then 0x08 else 0) +
  (if f.ack then 0x10 else 0) +
  (if f.urg then 0x20 else 0)

/-- Decode the low 6 TCP control flag bits from byte 13. -/
def TcpFlags.ofUInt8 (b : UInt8) : TcpFlags :=
  { fin := (b &&& 0x01) != 0
    syn := (b &&& 0x02) != 0
    rst := (b &&& 0x04) != 0
    psh := (b &&& 0x08) != 0
    ack := (b &&& 0x10) != 0
    urg := (b &&& 0x20) != 0 }

/-- RFC 9293 20-byte TCP header (`dataOffset = 5`, no options). -/
structure TcpHeader where
  srcPort   : UInt16
  dstPort   : UInt16
  seqNum    : UInt32
  ackNum    : UInt32
  flags     : TcpFlags
  window    : UInt16
  checksum  : UInt16 := 0
  urgentPtr : UInt16 := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode a 20-byte TCP header (`dataOffset = 5`, reserved bits zeroed). -/
def encodeTcpHeader (h : TcpHeader) : List UInt8 :=
  u16ToBe h.srcPort ++
  u16ToBe h.dstPort ++
  u32ToBe h.seqNum ++
  u32ToBe h.ackNum ++
  [0x50, h.flags.toUInt8] ++
  u16ToBe h.window ++
  u16ToBe h.checksum ++
  u16ToBe h.urgentPtr

/-- Decode a 20-byte TCP header, failing closed unless `bs.length ≥ 20` and `dataOffset = 5`. -/
def decodeTcpHeader (bs : List UInt8) : Option (TcpHeader × List UInt8) :=
  match takeBytes 20 bs with
  | none => none
  | some (hdrBytes, rest) =>
    match hdrBytes with
    | [sp0, sp1, dp0, dp1, sq0, sq1, sq2, sq3, ak0, ak1, ak2, ak3,
       doffRes, flagByte, w0, w1, c0, c1, u0, u1] =>
      let dataOffset := doffRes >>> 4
      if dataOffset == 5 then
        some ({ srcPort   := u16OfBeBytes sp0 sp1
                dstPort   := u16OfBeBytes dp0 dp1
                seqNum    := u32OfBeBytes sq0 sq1 sq2 sq3
                ackNum    := u32OfBeBytes ak0 ak1 ak2 ak3
                flags     := TcpFlags.ofUInt8 flagByte
                window    := u16OfBeBytes w0 w1
                checksum  := u16OfBeBytes c0 c1
                urgentPtr := u16OfBeBytes u0 u1 }, rest)
      else
        none
    | _ => none

/-- RFC 9293 IPv4 pseudo-header checksum for a TCP segment (`header ++ payload`). -/
def tcpPseudoChecksum (src dst : Ipv4Addr) (tcpBytes : List UInt8) : UInt16 :=
  let pseudo := src.toBeBytes ++ dst.toBeBytes ++ [0, protoTcp] ++
    u16ToBe (UInt16.ofNat tcpBytes.length)
  inetChecksum (pseudo ++ tcpBytes)

theorem TcpFlags.ofUInt8_toUInt8 (f : TcpFlags) :
    TcpFlags.ofUInt8 f.toUInt8 = f := by
  rcases f with ⟨fin, syn, rst, psh, ack, urg⟩
  cases fin <;> cases syn <;> cases rst <;> cases psh <;> cases ack <;> cases urg <;> rfl

theorem encodeTcpHeader_length (h : TcpHeader) : (encodeTcpHeader h).length = 20 := by
  simp [encodeTcpHeader, u16ToBe, u32ToBe]

theorem decodeTcpHeader_encodeTcpHeader (h : TcpHeader) (rest : List UInt8) :
    decodeTcpHeader (encodeTcpHeader h ++ rest) = some (h, rest) := by
  have htake : takeBytes 20 (encodeTcpHeader h ++ rest) = some (encodeTcpHeader h, rest) := by
    rw [← encodeTcpHeader_length h]
    exact takeBytes_append (encodeTcpHeader h) rest
  unfold decodeTcpHeader
  rw [htake]
  rcases h with ⟨srcPort, dstPort, seqNum, ackNum, flags, window, checksum, urgentPtr⟩
  simp only [encodeTcpHeader, u16ToBe, u32ToBe, List.cons_append, List.nil_append,
    show ((0x50 : UInt8) >>> 4 == 5) = true by rfl, ↓reduceIte,
    u16OfBeBytes_roundtrip, u32OfBeBytes_roundtrip, TcpFlags.ofUInt8_toUInt8]

theorem decodeTcpHeader_rejects_short (bs : List UInt8) (h : bs.length < 20) :
    decodeTcpHeader bs = none := by
  unfold decodeTcpHeader
  rw [takeBytes_short 20 bs h]

/-! ## 8. RFC 826 ARP Packet (`ArpOp`, `ArpPacket`, 28 Bytes Ethernet/IPv4) -/

/-- Fixed Ethernet/IPv4 ARP packet length in bytes (`28`). -/
def arpPacketLen : Nat := 28

/-- RFC 826 ARP operation code (`1` = request, `2` = reply). -/
inductive ArpOp where
  | request
  | reply
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def ArpOp.toUInt16 : ArpOp → UInt16
  | .request => 1
  | .reply   => 2

def ArpOp.ofUInt16? : UInt16 → Option ArpOp
  | 1 => some .request
  | 2 => some .reply
  | _ => none

/-- RFC 826 Ethernet/IPv4 ARP packet (`htype = 1`, `ptype = 0x0800`, `hlen = 6`, `plen = 4`). -/
structure ArpPacket where
  op  : ArpOp
  sha : MacAddr
  spa : Ipv4Addr
  tha : MacAddr
  tpa : Ipv4Addr
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode an Ethernet/IPv4 ARP packet into exactly 28 wire bytes. -/
def encodeArp (p : ArpPacket) : List UInt8 :=
  u16ToBe 1 ++
  u16ToBe etherTypeIpv4 ++
  [6, 4] ++
  u16ToBe p.op.toUInt16 ++
  p.sha.toBytes ++
  p.spa.toBeBytes ++
  p.tha.toBytes ++
  p.tpa.toBeBytes

/-- Decode a 28-byte Ethernet/IPv4 ARP packet from the front of a byte stream (returning any
trailing Ethernet padding in the remainder). Fails closed on short input, non-Ethernet `htype`,
non-IPv4 `ptype`, unexpected `hlen`/`plen`, or unknown opcode. -/
def decodeArp (bs : List UInt8) : Option (ArpPacket × List UInt8) :=
  match takeBytes 28 bs with
  | none => none
  | some (pktBytes, rest) =>
    match pktBytes with
    | [ht0, ht1, pt0, pt1, hlen, plen, op0, op1,
       sh0, sh1, sh2, sh3, sh4, sh5, sp0, sp1, sp2, sp3,
       th0, th1, th2, th3, th4, th5, tp0, tp1, tp2, tp3] =>
      let htype := u16OfBeBytes ht0 ht1
      let ptype := u16OfBeBytes pt0 pt1
      let opRaw := u16OfBeBytes op0 op1
      if htype == 1 && ptype == etherTypeIpv4 && hlen == 6 && plen == 4 then
        match ArpOp.ofUInt16? opRaw with
        | some op =>
          some ({ op  := op
                  sha := ⟨sh0, sh1, sh2, sh3, sh4, sh5⟩
                  spa := ⟨sp0, sp1, sp2, sp3⟩
                  tha := ⟨th0, th1, th2, th3, th4, th5⟩
                  tpa := ⟨tp0, tp1, tp2, tp3⟩ }, rest)
        | none => none
      else
        none
    | _ => none

theorem encodeArp_length (p : ArpPacket) : (encodeArp p).length = 28 := by
  simp [encodeArp, u16ToBe, MacAddr.toBytes, Ipv4Addr.toBeBytes]

theorem decodeArp_encodeArp (p : ArpPacket) (rest : List UInt8) :
    decodeArp (encodeArp p ++ rest) = some (p, rest) := by
  have htake : takeBytes 28 (encodeArp p ++ rest) = some (encodeArp p, rest) := by
    rw [← encodeArp_length p]
    exact takeBytes_append (encodeArp p) rest
  unfold decodeArp
  rw [htake]
  rcases p with ⟨op, ⟨sh0, sh1, sh2, sh3, sh4, sh5⟩, ⟨sp0, sp1, sp2, sp3⟩,
    ⟨th0, th1, th2, th3, th4, th5⟩, ⟨tp0, tp1, tp2, tp3⟩⟩
  cases op <;>
    (simp only [encodeArp, u16ToBe, MacAddr.toBytes, Ipv4Addr.toBeBytes,
      ArpOp.toUInt16, List.cons_append, List.nil_append,
      u16OfBeBytes_roundtrip,
      show ((1 : UInt16) == 1) = true by rfl,
      show (etherTypeIpv4 == etherTypeIpv4) = true by rfl,
      show ((6 : UInt8) == 6) = true by rfl,
      show ((4 : UInt8) == 4) = true by rfl,
      Bool.and_true, ↓reduceIte, ArpOp.ofUInt16?])

theorem decodeArp_rejects_short (bs : List UInt8) (h : bs.length < 28) :
    decodeArp bs = none := by
  unfold decodeArp
  rw [takeBytes_short 28 bs h]

/-! ## 9. End-to-End UDP-over-IPv4 Encapsulation & Decapsulation -/

/-- Decoded UDP-over-IPv4 datagram carrying endpoint addresses, ports, and payload bytes. -/
structure UdpIpv4Datagram where
  src     : Ipv4Addr
  dst     : Ipv4Addr
  srcPort : UInt16
  dstPort : UInt16
  payload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encapsulate a UDP payload into a complete IPv4 + UDP packet (`28 + payload.length` bytes),
setting `totalLen = 20 + 8 + payload.length`, `proto = 17`, a valid RFC 1071 IPv4 header
checksum, and a valid non-zero RFC 768 UDP pseudo-header checksum. -/
def encapsulateUdpIpv4 (src dst : Ipv4Addr) (srcPort dstPort : UInt16)
    (payload : List UInt8) (ident : UInt16 := 0) (ttl : UInt8 := 64) : List UInt8 :=
  let totalLen := UInt16.ofNat (ipv4HeaderLen + udpHeaderLen + payload.length)
  let ipHdr : Ipv4Header :=
    { dscpEcn   := 0
      totalLen  := totalLen
      ident     := ident
      flagsFrag := 0
      ttl       := ttl
      proto     := protoUdp
      src       := src
      dst       := dst }
  let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
  let csum := udpTransmitChecksum src dst udpZero
  let udpBytes := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
  encodeIpv4Header ipHdr ++ udpBytes

/-- Decapsulate and verify a complete UDP-over-IPv4 packet:
1. Parses and validates the 20-byte IPv4 header (`version = 4`, `ihl = 5`, `totalLen ≥ 20`,
   valid RFC 1071 IPv4 header checksum).
2. Verifies `proto = 17` (UDP).
3. Slices the exact IPv4 payload (`totalLen - 20` bytes) and decodes the UDP datagram
   (`length ≥ 8`, `udpLen ≥ 8`, exact payload slice).
4. Verifies the RFC 768 UDP pseudo-header checksum whenever `udpPkt.checksum ≠ 0`. -/
def decapsulateUdpIpv4 (bs : List UInt8) : Option UdpIpv4Datagram :=
  match decodeIpv4Header bs with
  | none => none
  | some (ipHdr, afterIp) =>
    if ipHdr.proto != protoUdp then
      none
    else
      let ipPayloadLen := ipHdr.totalLen.toNat - ipv4HeaderLen
      match takeBytes ipPayloadLen afterIp with
      | none => none
      | some (udpBytes, _trailing) =>
        match decodeUdpPacket udpBytes with
        | none => none
        | some udpPkt =>
          let csumOk :=
            if udpPkt.checksum == 0 then true
            else udpPseudoChecksum ipHdr.src ipHdr.dst udpBytes == 0
          if csumOk then
            some { src     := ipHdr.src
                   dst     := ipHdr.dst
                   srcPort := udpPkt.srcPort
                   dstPort := udpPkt.dstPort
                   payload := udpPkt.payload }
          else
            none

/-- End-to-end UDP-over-IPv4 roundtrip (also tolerating trailing Ethernet padding `trailing`). -/
theorem decapsulateUdpIpv4_encapsulateUdpIpv4_append
    (src dst : Ipv4Addr) (srcPort dstPort : UInt16)
    (payload trailing : List UInt8) (ident : UInt16 := 0) (ttl : UInt8 := 64)
    (hlen : 28 + payload.length < 65536) :
    decapsulateUdpIpv4
        (encapsulateUdpIpv4 src dst srcPort dstPort payload ident ttl ++ trailing) =
      some { src, dst, srcPort, dstPort, payload } := by
  unfold decapsulateUdpIpv4 encapsulateUdpIpv4
  dsimp only
  let totalLen : UInt16 := UInt16.ofNat (ipv4HeaderLen + udpHeaderLen + payload.length)
  let ipHdr : Ipv4Header :=
    { dscpEcn := 0, totalLen := totalLen, ident := ident, flagsFrag := 0,
      ttl := ttl, proto := protoUdp, src := src, dst := dst }
  let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
  let csum := udpTransmitChecksum src dst udpZero
  let udpBytes := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
  have htotNat : totalLen.toNat = 28 + payload.length := by
    rw [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ipv4HeaderLen udpHeaderLen; omega)
  have hge20 : 20 ≤ ipHdr.totalLen.toNat := by
    change 20 ≤ totalLen.toNat
    omega
  rw [List.append_assoc, decodeIpv4Header_encodeIpv4Header ipHdr (udpBytes ++ trailing) hge20]
  dsimp only
  have hproto : (ipHdr.proto != protoUdp) = false := by
    simp [ipHdr]
  simp only [hproto, Bool.false_eq_true, ↓reduceIte]
  have hpayLen : ipHdr.totalLen.toNat - ipv4HeaderLen = udpBytes.length := by
    change totalLen.toNat - ipv4HeaderLen =
      (encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }).length
    rw [htotNat, encodeUdpPacket_length]
    dsimp only
    unfold ipv4HeaderLen
    omega
  rw [hpayLen, takeBytes_append udpBytes trailing]
  dsimp only
  have hdecUdp : decodeUdpPacket udpBytes =
      some { srcPort, dstPort, checksum := csum, payload } :=
    decodeUdpPacket_encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
      (by dsimp only; omega)
  rw [hdecUdp]
  dsimp only
  have hcsumValid : udpPseudoChecksum src dst udpBytes = 0 :=
    udpTransmitChecksum_valid src dst srcPort dstPort payload
  have hcsumNeZero : (csum == 0) = false :=
    beq_false_of_ne (udpTransmitChecksum_ne_zero src dst udpZero)
  simp only [ipHdr, hcsumNeZero, Bool.false_eq_true, ↓reduceIte, hcsumValid, beq_self_eq_true]

theorem encapsulateUdpIpv4_length (src dst : Ipv4Addr) (srcPort dstPort : UInt16)
    (payload : List UInt8) (ident : UInt16 := 0) (ttl : UInt8 := 64) :
    (encapsulateUdpIpv4 src dst srcPort dstPort payload ident ttl).length = 28 + payload.length := by
  unfold encapsulateUdpIpv4
  dsimp only
  rw [List.length_append, encodeIpv4Header_length, encodeUdpPacket_length]
  dsimp only
  omega

theorem decapsulateUdpIpv4_rejects_non_udp (h : Ipv4Header) (rest : List UInt8)
    (hlen : 20 ≤ h.totalLen.toNat) (hproto : h.proto ≠ protoUdp) :
    decapsulateUdpIpv4 (encodeIpv4Header h ++ rest) = none := by
  unfold decapsulateUdpIpv4
  rw [decodeIpv4Header_encodeIpv4Header h rest hlen]
  dsimp only
  have hne : (h.proto != protoUdp) = true := by
    simp [bne, beq_false_of_ne hproto]
  simp only [hne, ↓reduceIte]

/-- Exact end-to-end roundtrip for UDP-over-IPv4 encapsulation and decapsulation. -/
theorem decapsulateUdpIpv4_encapsulateUdpIpv4
    (src dst : Ipv4Addr) (srcPort dstPort : UInt16)
    (payload : List UInt8) (ident : UInt16 := 0) (ttl : UInt8 := 64)
    (hlen : 28 + payload.length < 65536) :
    decapsulateUdpIpv4 (encapsulateUdpIpv4 src dst srcPort dstPort payload ident ttl) =
      some { src, dst, srcPort, dstPort, payload } := by
  simpa using decapsulateUdpIpv4_encapsulateUdpIpv4_append
    src dst srcPort dstPort payload [] ident ttl hlen

/-! ## 10. RFC 8200 IPv6 Addressing, CIDR, Header & UDP-over-IPv6 -/

private theorem u8_shiftRight_4_toNat (b : UInt8) : (b >>> 4).toNat = b.toNat / 16 := by
  rw [UInt8.toNat_shiftRight]
  have hmod : (4 : UInt8).toNat % 8 = 4 := rfl
  rw [hmod, Nat.shiftRight_eq_div_pow]

private theorem takeBytes_some_length (n : Nat) (bs out rem : List UInt8)
    (h : takeBytes n bs = some (out, rem)) : out.length = n := by
  induction n generalizing bs out rem with
  | zero =>
    simp only [takeBytes, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ k ih =>
    cases bs with
    | nil => simp [takeBytes] at h
    | cons b rest =>
      simp only [takeBytes] at h
      cases htake : takeBytes k rest with
      | none => rw [htake] at h; cases h
      | some p =>
        rw [htake] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih rest p.1 p.2 htake]

private theorem takeBytes_append_prefix (n : Nat) (xs ys out rem : List UInt8)
    (hle : xs.length ≤ n) (h : takeBytes n (xs ++ ys) = some (out, rem)) :
    ∃ tail, out = xs ++ tail := by
  induction xs generalizing n out rem with
  | nil => exact ⟨out, rfl⟩
  | cons x xs' ih =>
    cases n with
    | zero => simp at hle
    | succ k =>
      simp only [List.length_cons] at hle
      simp only [List.cons_append, takeBytes] at h
      cases htake : takeBytes k (xs' ++ ys) with
      | none => rw [htake] at h; cases h
      | some p =>
        rw [htake] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨tail, htail⟩ := ih k p.1 p.2 (by omega) htake
        exact ⟨tail, by rw [← h.1, htail, List.cons_append]⟩

private theorem decodeUdpPacket_checksum_eq
    (hdr : UdpHeader) (tail : List UInt8) (pkt : UdpPacket)
    (h : decodeUdpPacket (encodeUdpHeader hdr ++ tail) = some pkt) :
    pkt.checksum = hdr.checksum := by
  unfold decodeUdpPacket at h
  rw [decodeUdpHeader_encodeUdpHeader hdr tail] at h
  dsimp only at h
  split at h
  · cases htb : takeBytes (hdr.length.toNat - 8) tail with
    | none => rw [htb] at h; cases h
    | some q =>
      rw [htb] at h
      rcases q with ⟨pay, rem⟩
      cases rem with
      | nil =>
        simp only [Option.some.injEq] at h
        rw [← h]
      | cons _ _ => cases h
  · cases h

/-- A 128-bit IPv6 address stored as four 32-bit big-endian words (`w0` MSB .. `w3` LSB),
matching `ixos_net_abi.h` (`ip6a..ip6d`). Loopback `::1` is `⟨0, 0, 0, 1⟩`. -/
structure Ipv6Addr where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- IPv6 loopback host address `::1`. -/
def Ipv6Addr.localhost : Ipv6Addr := ⟨0, 0, 0, 1⟩

/-- Unspecified IPv6 address `::`. -/
def Ipv6Addr.unspecified : Ipv6Addr := ⟨0, 0, 0, 0⟩

/-- Encode an IPv6 address into its exact 16 network-order bytes. -/
def Ipv6Addr.toBeBytes (a : Ipv6Addr) : List UInt8 :=
  u32ToBe a.w0 ++ u32ToBe a.w1 ++ u32ToBe a.w2 ++ u32ToBe a.w3

/-- Decode a 16-byte big-endian IPv6 address from the front of a byte stream. -/
def Ipv6Addr.ofBeBytes? (bs : List UInt8) : Option (Ipv6Addr × List UInt8) :=
  match u32OfBe bs with
  | none => none
  | some (w0, r1) =>
    match u32OfBe r1 with
    | none => none
    | some (w1, r2) =>
      match u32OfBe r2 with
      | none => none
      | some (w2, r3) =>
        match u32OfBe r3 with
        | none => none
        | some (w3, rest) =>
          some (⟨w0, w1, w2, w3⟩, rest)

/-- Whether `a` is the RFC 4291 IPv6 loopback address `::1`. -/
def Ipv6Addr.isLoopback (a : Ipv6Addr) : Bool :=
  a == Ipv6Addr.localhost

/-- Whether `a` is an RFC 4291 §2.5.5.2 IPv4-mapped IPv6 address (`::ffff:0:0/96`),
used to prevent IPv4-mapped policy/allowlist bypasses. -/
def Ipv6Addr.isIpv4Mapped (a : Ipv6Addr) : Bool :=
  a.w0 == 0 && a.w1 == 0 && a.w2 == 0x0000FFFF

/-- Whether `a` belongs to the IPv6 link-local unicast prefix `fe80::/10`. -/
def Ipv6Addr.isLinkLocal (a : Ipv6Addr) : Bool :=
  (a.w0 >>> 22) == 0x3FA

/-- Whether `a` belongs to the RFC 4193 unique-local IPv6 prefix `fc00::/7`. -/
def Ipv6Addr.isUniqueLocal (a : Ipv6Addr) : Bool :=
  (a.w0 >>> 25) == 0x7E

/-- Whether `a` belongs to the IPv6 multicast prefix `ff00::/8`. -/
def Ipv6Addr.isMulticast (a : Ipv6Addr) : Bool :=
  (a.w0 >>> 24) == 0xFF

theorem Ipv6Addr.toBeBytes_length (a : Ipv6Addr) : a.toBeBytes.length = 16 := rfl

theorem Ipv6Addr.ofBeBytes_toBeBytes (a : Ipv6Addr) (rest : List UInt8) :
    Ipv6Addr.ofBeBytes? (a.toBeBytes ++ rest) = some (a, rest) := by
  rcases a with ⟨w0, w1, w2, w3⟩
  simp only [Ipv6Addr.toBeBytes, List.append_assoc, Ipv6Addr.ofBeBytes?, u32OfBe_u32ToBe]

theorem Ipv6Addr.ofBeBytes_toBeBytes_nil (a : Ipv6Addr) :
    Ipv6Addr.ofBeBytes? a.toBeBytes = some (a, []) := by
  simpa using Ipv6Addr.ofBeBytes_toBeBytes a []

theorem Ipv6Addr.localhost_isLoopback : Ipv6Addr.localhost.isLoopback = true := rfl

theorem Ipv6Addr.localhost_not_ipv4Mapped : Ipv6Addr.localhost.isIpv4Mapped = false := rfl

/-- An IPv6 CIDR prefix `network / prefixLen`. -/
structure Cidr6 where
  network   : Ipv6Addr
  prefixLen : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Compare the top `min bits 32` bits of two 32-bit big-endian words, avoiding 32-bit shift
wraparound at `bits = 0` and `bits ≥ 32`. -/
private def wordPrefixMatch (a b : UInt32) (bits : Nat) : Bool :=
  if bits == 0 then
    true
  else if 32 ≤ bits then
    a == b
  else
    let shift := UInt32.ofNat (32 - bits)
    (a >>> shift) == (b >>> shift)

private theorem wordPrefixMatch_self (a : UInt32) (bits : Nat) :
    wordPrefixMatch a a bits = true := by
  unfold wordPrefixMatch
  split
  · rfl
  · split
    · exact beq_self_eq_true a
    · exact beq_self_eq_true _

/-- Test whether `ip` falls inside the IPv6 CIDR prefix `c`.
Masks word-by-word across `w0..w3` safely for all `prefixLen ∈ 0..128`;
fails closed (`false`) when `prefixLen > 128`. -/
def Cidr6.contains (c : Cidr6) (ip : Ipv6Addr) : Bool :=
  if c.prefixLen > 128 then
    false
  else
    wordPrefixMatch ip.w0 c.network.w0 c.prefixLen &&
    wordPrefixMatch ip.w1 c.network.w1 (c.prefixLen - 32) &&
    wordPrefixMatch ip.w2 c.network.w2 (c.prefixLen - 64) &&
    wordPrefixMatch ip.w3 c.network.w3 (c.prefixLen - 96)

theorem Cidr6.contains_self (c : Cidr6) (h : c.prefixLen ≤ 128) :
    c.contains c.network = true := by
  unfold Cidr6.contains
  have hgt : ¬ c.prefixLen > 128 := by omega
  simp only [hgt, ↓reduceIte, wordPrefixMatch_self, Bool.and_true]

theorem Cidr6.contains_invalid_prefix (c : Cidr6) (ip : Ipv6Addr) (h : 128 < c.prefixLen) :
    c.contains ip = false := by
  unfold Cidr6.contains
  have hgt : c.prefixLen > 128 := h
  simp only [hgt, ↓reduceIte]

theorem Cidr6.contains_zero (c : Cidr6) (ip : Ipv6Addr) (h : c.prefixLen = 0) :
    c.contains ip = true := by
  unfold Cidr6.contains wordPrefixMatch
  simp [h]

theorem Cidr6.contains_host (c : Cidr6) (ip : Ipv6Addr) (h : c.prefixLen = 128) :
    c.contains ip = true ↔ ip = c.network := by
  rcases c with ⟨⟨n0, n1, n2, n3⟩, plen⟩
  rcases ip with ⟨w0, w1, w2, w3⟩
  dsimp only at h
  subst h
  unfold Cidr6.contains wordPrefixMatch
  simp only [show ¬ (128 > 128) by omega, ↓reduceIte,
    show (128 == 0) = false by rfl, show (128 - 32 == 0) = false by rfl,
    show (128 - 64 == 0) = false by rfl, show (128 - 96 == 0) = false by rfl,
    Bool.false_eq_true, show 32 ≤ 128 by omega, show 32 ≤ 128 - 32 by omega,
    show 32 ≤ 128 - 64 by omega, show 32 ≤ 128 - 96 by omega,
    Bool.and_eq_true, beq_iff_eq, Ipv6Addr.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

theorem Cidr6.loopback_contains_iff (ip : Ipv6Addr) :
    ({ network := Ipv6Addr.localhost, prefixLen := 128 } : Cidr6).contains ip =
      ip.isLoopback := by
  apply Bool.eq_iff_iff.mpr
  rw [Cidr6.contains_host _ ip rfl]
  unfold Ipv6Addr.isLoopback
  rw [beq_iff_eq]

theorem Cidr6.ipv4Mapped_contains_iff (ip : Ipv6Addr) :
    ({ network := ⟨0, 0, 0x0000FFFF, 0⟩, prefixLen := 96 } : Cidr6).contains ip =
      ip.isIpv4Mapped := by
  unfold Cidr6.contains wordPrefixMatch Ipv6Addr.isIpv4Mapped
  simp only [show ¬ (96 > 128) by omega, ↓reduceIte,
    show (96 == 0) = false by rfl, show (96 - 32 == 0) = false by rfl,
    show (96 - 64 == 0) = false by rfl, show (96 - 96 == 0) = true by rfl,
    Bool.false_eq_true, show 32 ≤ 96 by omega, show 32 ≤ 96 - 32 by omega,
    show 32 ≤ 96 - 64 by omega, Bool.and_true]

theorem Cidr6.linkLocal_contains_iff (ip : Ipv6Addr) :
    ({ network := ⟨0xFE800000, 0, 0, 0⟩, prefixLen := 10 } : Cidr6).contains ip =
      ip.isLinkLocal := by
  unfold Cidr6.contains wordPrefixMatch Ipv6Addr.isLinkLocal
  simp only [show ¬ (10 > 128) by omega, ↓reduceIte,
    show (10 == 0) = false by rfl, show ¬ (32 ≤ 10) by omega,
    show (10 - 32 == 0) = true by rfl, Bool.false_eq_true, Bool.and_true]
  rfl

theorem Cidr6.uniqueLocal_contains_iff (ip : Ipv6Addr) :
    ({ network := ⟨0xFC000000, 0, 0, 0⟩, prefixLen := 7 } : Cidr6).contains ip =
      ip.isUniqueLocal := by
  unfold Cidr6.contains wordPrefixMatch Ipv6Addr.isUniqueLocal
  simp only [show ¬ (7 > 128) by omega, ↓reduceIte,
    show (7 == 0) = false by rfl, show ¬ (32 ≤ 7) by omega,
    show (7 - 32 == 0) = true by rfl, Bool.false_eq_true, Bool.and_true]
  rfl

theorem Cidr6.multicast_contains_iff (ip : Ipv6Addr) :
    ({ network := ⟨0xFF000000, 0, 0, 0⟩, prefixLen := 8 } : Cidr6).contains ip =
      ip.isMulticast := by
  unfold Cidr6.contains wordPrefixMatch Ipv6Addr.isMulticast
  simp only [show ¬ (8 > 128) by omega, ↓reduceIte,
    show (8 == 0) = false by rfl, show ¬ (32 ≤ 8) by omega,
    show (8 - 32 == 0) = true by rfl, Bool.false_eq_true, Bool.and_true]
  rfl

/-- Fixed RFC 8200 IPv6 base header length in bytes (`40`). -/
def ipv6HeaderLen : Nat := 40

/-- RFC 8200 §3 40-byte IPv6 base header (`version = 6`). -/
structure Ipv6Header where
  trafficClass : UInt8 := 0
  flowLabel    : UInt32 := 0
  payloadLen   : UInt16
  nextHeader   : UInt8
  hopLimit     : UInt8 := 64
  src          : Ipv6Addr
  dst          : Ipv6Addr
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Well-formedness predicate for `Ipv6Header`: the 20-bit flow label fits in `0 .. 2^20 - 1`. -/
def Ipv6Header.Valid (h : Ipv6Header) : Prop :=
  h.flowLabel.toNat < 2 ^ 20

/-- Encode an `Ipv6Header` into exactly 40 big-endian wire bytes (RFC 8200 §3, `version = 6`). -/
def encodeIpv6Header (h : Ipv6Header) : List UInt8 :=
  let tc := h.trafficClass.toNat
  let fl := h.flowLabel.toNat
  [ UInt8.ofNat (96 + tc / 16)
  , UInt8.ofNat ((tc % 16) * 16 + (fl / 65536) % 16)
  , UInt8.ofNat ((fl / 256) % 256)
  , UInt8.ofNat (fl % 256) ] ++
  u16ToBe h.payloadLen ++
  [h.nextHeader, h.hopLimit] ++
  h.src.toBeBytes ++
  h.dst.toBeBytes

/-- Decode a 40-byte RFC 8200 IPv6 header from the front of a byte stream.
Fails closed unless `bs.length ≥ 40` and the top 4-bit version nibble equals `6`. -/
def decodeIpv6Header (bs : List UInt8) : Option (Ipv6Header × List UInt8) :=
  match takeBytes 40 bs with
  | none => none
  | some (hdrBytes, rest) =>
    match hdrBytes with
    | b0 :: b1 :: b2 :: b3 :: r1 =>
      if b0 >>> 4 != 6 then
        none
      else
        match u16OfBe r1 with
        | none => none
        | some (payloadLen, r2) =>
          match r2 with
          | nextHeader :: hopLimit :: r3 =>
            match Ipv6Addr.ofBeBytes? r3 with
            | none => none
            | some (src, r4) =>
              match Ipv6Addr.ofBeBytes? r4 with
              | some (dst, []) =>
                let trafficClass := UInt8.ofNat ((b0.toNat % 16) * 16 + b1.toNat / 16)
                let flowLabel := UInt32.ofNat ((b1.toNat % 16) * 65536 + b2.toNat * 256 + b3.toNat)
                some ({ trafficClass, flowLabel, payloadLen, nextHeader, hopLimit, src, dst }, rest)
              | _ => none
          | _ => none
    | _ => none

theorem encodeIpv6Header_length (h : Ipv6Header) : (encodeIpv6Header h).length = 40 := by
  simp [encodeIpv6Header, u16ToBe, Ipv6Addr.toBeBytes, u32ToBe]

private theorem decodeIpv6Header_encodeIpv6Header_raw (h : Ipv6Header) (rest : List UInt8) :
    decodeIpv6Header (encodeIpv6Header h ++ rest) =
      some ({ h with flowLabel := UInt32.ofNat (h.flowLabel.toNat % 1048576) }, rest) := by
  have htake : takeBytes 40 (encodeIpv6Header h ++ rest) = some (encodeIpv6Header h, rest) := by
    rw [← encodeIpv6Header_length h]
    exact takeBytes_append (encodeIpv6Header h) rest
  rcases h with ⟨tc, fl, payloadLen, nextHeader, hopLimit, src, dst⟩
  have htcLt : tc.toNat < 256 := tc.toBitVec.isLt
  have hb0Nat : (UInt8.ofNat (96 + tc.toNat / 16)).toNat = 96 + tc.toNat / 16 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hb1Nat : (UInt8.ofNat ((tc.toNat % 16) * 16 + (fl.toNat / 65536) % 16)).toNat =
      (tc.toNat % 16) * 16 + (fl.toNat / 65536) % 16 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hb2Nat : (UInt8.ofNat ((fl.toNat / 256) % 256)).toNat = (fl.toNat / 256) % 256 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hb3Nat : (UInt8.ofNat (fl.toNat % 256)).toNat = fl.toNat % 256 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hver6 : UInt8.ofNat (96 + tc.toNat / 16) >>> 4 = 6 := by
    apply UInt8.toNat_inj.mp
    rw [u8_shiftRight_4_toNat, hb0Nat]
    change (96 + tc.toNat / 16) / 16 = 6
    omega
  have htcEq :
      UInt8.ofNat
        ((UInt8.ofNat (96 + tc.toNat / 16)).toNat % 16 * 16 +
         (UInt8.ofNat ((tc.toNat % 16) * 16 + (fl.toNat / 65536) % 16)).toNat / 16) = tc := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', hb0Nat, hb1Nat]
    omega
  have hflEq :
      UInt32.ofNat
        ((UInt8.ofNat ((tc.toNat % 16) * 16 + (fl.toNat / 65536) % 16)).toNat % 16 * 65536 +
         (UInt8.ofNat ((fl.toNat / 256) % 256)).toNat * 256 +
         (UInt8.ofNat (fl.toNat % 256)).toNat) =
      UInt32.ofNat (fl.toNat % 1048576) := by
    rw [hb1Nat, hb2Nat, hb3Nat]
    congr 1
    omega
  unfold decodeIpv6Header
  rw [htake]
  dsimp only
  unfold encodeIpv6Header
  dsimp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hver6]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.append_assoc, List.append_assoc, u16OfBe_u16ToBe]
  dsimp only [List.cons_append, List.nil_append]
  rw [Ipv6Addr.ofBeBytes_toBeBytes]
  dsimp only
  rw [Ipv6Addr.ofBeBytes_toBeBytes_nil]
  dsimp only
  rw [htcEq, hflEq]

theorem decodeIpv6Header_encodeIpv6Header (h : Ipv6Header) (rest : List UInt8)
    (hv : h.Valid) :
    decodeIpv6Header (encodeIpv6Header h ++ rest) = some (h, rest) := by
  rw [decodeIpv6Header_encodeIpv6Header_raw h rest]
  have hfl : UInt32.ofNat (h.flowLabel.toNat % 1048576) = h.flowLabel := by
    apply UInt32.toNat_inj.mp
    have hlt : h.flowLabel.toNat < 1048576 := hv
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  cases h
  dsimp only at hfl ⊢
  rw [hfl]

theorem decodeIpv6Header_rejects_short (bs : List UInt8) (h : bs.length < 40) :
    decodeIpv6Header bs = none := by
  unfold decodeIpv6Header
  rw [takeBytes_short 40 bs h]

theorem decodeIpv6Header_rejects_bad_version (b0 : UInt8) (rest : List UInt8)
    (hver : b0 >>> 4 ≠ 6) :
    decodeIpv6Header (b0 :: rest) = none := by
  unfold decodeIpv6Header
  cases htake : takeBytes 40 (b0 :: rest) with
  | none => rfl
  | some p =>
    rcases p with ⟨hdrBytes, rem⟩
    obtain ⟨xs', rfl⟩ := takeBytes_some_head 39 b0 rest hdrBytes rem htake
    cases xs' with
    | nil => rfl
    | cons b1 xs1 =>
      cases xs1 with
      | nil => rfl
      | cons b2 xs2 =>
        cases xs2 with
        | nil => rfl
        | cons b3 r1 =>
          have hcond : (b0 >>> 4 != 6) = true := by
            simp [bne, beq_false_of_ne hver]
          simp only [hcond, ↓reduceIte]

/-- RFC 8200 §8.1 40-byte IPv6 pseudo-header for UDP checksum calculation
(`16B src ++ 16B dst ++ 4B upper-layer UDP length ++ [0, 0, 0, protoUdp]`). -/
def ipv6UdpPseudoHeader (src dst : Ipv6Addr) (udpLen : UInt32) : List UInt8 :=
  src.toBeBytes ++ dst.toBeBytes ++ u32ToBe udpLen ++ [0, 0, 0, protoUdp]

theorem ipv6UdpPseudoHeader_length (src dst : Ipv6Addr) (udpLen : UInt32) :
    (ipv6UdpPseudoHeader src dst udpLen).length = 40 := by
  simp [ipv6UdpPseudoHeader, Ipv6Addr.toBeBytes, u32ToBe]

/-- RFC 8200 §8.1 UDP checksum over the 40-byte IPv6 pseudo-header and `udpBytes`.
When `udpBytes` carries a zeroed checksum field, returns the raw RFC 1071 checksum;
when `udpBytes` carries a valid transmitted checksum, returns `0`. -/
def udpIpv6PseudoChecksum (src dst : Ipv6Addr) (udpBytes : List UInt8) : UInt16 :=
  let pseudo := ipv6UdpPseudoHeader src dst (UInt32.ofNat udpBytes.length)
  inetChecksum (pseudo ++ udpBytes)

/-- RFC 8200 §8.1 transmitted IPv6 UDP checksum: replaces a computed `0x0000` checksum with
`0xFFFF` because zero checksums are forbidden for UDP over IPv6. -/
def udpIpv6TransmitChecksum (src dst : Ipv6Addr) (udpBytesZeroCsum : List UInt8) : UInt16 :=
  let raw := udpIpv6PseudoChecksum src dst udpBytesZeroCsum
  if raw == 0 then 0xFFFF else raw

theorem udpIpv6TransmitChecksum_ne_zero (src dst : Ipv6Addr) (udpBytesZeroCsum : List UInt8) :
    udpIpv6TransmitChecksum src dst udpBytesZeroCsum ≠ 0 := by
  unfold udpIpv6TransmitChecksum
  dsimp only
  split
  · decide
  · rename_i hne
    intro h0
    apply hne
    exact beq_iff_eq.mpr h0

theorem udpIpv6TransmitChecksum_valid (src dst : Ipv6Addr) (srcPort dstPort : UInt16)
    (payload : List UInt8) :
    let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
    let csum := udpIpv6TransmitChecksum src dst udpZero
    let udpSigned := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
    udpIpv6PseudoChecksum src dst udpSigned = 0 := by
  dsimp only
  let udpLen32 : UInt32 := UInt32.ofNat (udpHeaderLen + payload.length)
  let udpLen16 : UInt16 := UInt16.ofNat (udpHeaderLen + payload.length)
  let pre : List UInt8 :=
    ipv6UdpPseudoHeader src dst udpLen32 ++ u16ToBe srcPort ++ u16ToBe dstPort ++ u16ToBe udpLen16
  have hpreEven : pre.length % 2 = 0 := by
    simp [pre, ipv6UdpPseudoHeader_length, u16ToBe]
  have hlenZero : (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }).length =
      udpHeaderLen + payload.length := by
    simp [encodeUdpPacket, encodeUdpHeader, u16ToBe, udpHeaderLen]
    omega
  have hlenSigned : ∀ c : UInt16,
      (encodeUdpPacket { srcPort, dstPort, checksum := c, payload }).length =
      udpHeaderLen + payload.length := by
    intro c
    simp [encodeUdpPacket, encodeUdpHeader, u16ToBe, udpHeaderLen]
    omega
  have hdecomp : ∀ c : UInt16,
      ipv6UdpPseudoHeader src dst udpLen32 ++
        encodeUdpPacket { srcPort, dstPort, checksum := c, payload } =
      pre ++ u16ToBe c ++ payload := by
    intro c
    simp [pre, encodeUdpPacket, encodeUdpHeader, udpLen16, List.append_assoc]
  have hzeroBytes : u16ToBe 0 = [0, 0] := rfl
  have hraw : udpIpv6PseudoChecksum src dst
      (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) =
      inetChecksum (pre ++ [0, 0] ++ payload) := by
    unfold udpIpv6PseudoChecksum
    dsimp only
    rw [hlenZero]
    change inetChecksum (ipv6UdpPseudoHeader src dst udpLen32 ++
      encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) = _
    rw [hdecomp 0, hzeroBytes]
  let raw := inetChecksum (pre ++ [0, 0] ++ payload)
  let csum : UInt16 := if raw == 0 then 0xFFFF else raw
  have hcsumEq : udpIpv6TransmitChecksum src dst
      (encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }) = csum := by
    unfold udpIpv6TransmitChecksum
    dsimp only
    rw [hraw]
  rw [hcsumEq]
  unfold udpIpv6PseudoChecksum
  dsimp only
  rw [hlenSigned csum]
  change inetChecksum (ipv6UdpPseudoHeader src dst udpLen32 ++
    encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }) = 0
  rw [hdecomp csum]
  have hver := inetChecksum_insert_zero_slot_nonzero pre payload hpreEven
  exact beq_iff_eq.mp hver

/-- Decoded UDP-over-IPv6 datagram carrying endpoint addresses, ports, and payload bytes. -/
structure UdpIpv6Datagram where
  src     : Ipv6Addr
  dst     : Ipv6Addr
  srcPort : UInt16
  dstPort : UInt16
  payload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encapsulate a `UdpIpv6Datagram` into a complete IPv6 + UDP packet (`48 + d.payload.length`
bytes), setting `payloadLen = 8 + d.payload.length`, `nextHeader = 17` (`protoUdp`), and a
valid non-zero RFC 8200 §8.1 UDP pseudo-header checksum. -/
def encapsulateUdpIpv6 (d : UdpIpv6Datagram) (hopLimit : UInt8 := 64) : List UInt8 :=
  let udpZero := encodeUdpPacket
    { srcPort := d.srcPort, dstPort := d.dstPort, checksum := 0, payload := d.payload }
  let csum := udpIpv6TransmitChecksum d.src d.dst udpZero
  let udpBytes := encodeUdpPacket
    { srcPort := d.srcPort, dstPort := d.dstPort, checksum := csum, payload := d.payload }
  let ipHdr : Ipv6Header :=
    { trafficClass := 0
      flowLabel    := 0
      payloadLen   := UInt16.ofNat (udpHeaderLen + d.payload.length)
      nextHeader   := protoUdp
      hopLimit     := hopLimit
      src          := d.src
      dst          := d.dst }
  encodeIpv6Header ipHdr ++ udpBytes

/-- Decapsulate and verify a complete UDP-over-IPv6 packet:
1. Parses and validates the 40-byte RFC 8200 IPv6 header (`version = 6`).
2. Verifies `nextHeader = 17` (UDP).
3. Slices the exact IPv6 payload (`payloadLen` bytes) and decodes the UDP datagram
   (`length ≥ 8`, exact payload slice).
4. Enforces RFC 8200 §8.1: rejects `udpPkt.checksum == 0` unconditionally and verifies
   `udpIpv6PseudoChecksum ipHdr.src ipHdr.dst udpBytes == 0`. -/
def decapsulateUdpIpv6 (bs : List UInt8) : Option UdpIpv6Datagram :=
  match decodeIpv6Header bs with
  | none => none
  | some (ipHdr, afterIp) =>
    if ipHdr.nextHeader != protoUdp then
      none
    else
      match takeBytes ipHdr.payloadLen.toNat afterIp with
      | none => none
      | some (udpBytes, _trailing) =>
        match decodeUdpPacket udpBytes with
        | none => none
        | some udpPkt =>
          if udpPkt.checksum == 0 then
            none
          else if udpIpv6PseudoChecksum ipHdr.src ipHdr.dst udpBytes == 0 then
            some { src     := ipHdr.src
                   dst     := ipHdr.dst
                   srcPort := udpPkt.srcPort
                   dstPort := udpPkt.dstPort
                   payload := udpPkt.payload }
          else
            none

private theorem decapsulateUdpIpv6_of_decode (bs : List UInt8) (ipHdr : Ipv6Header)
    (afterIp : List UInt8) (hdec : decodeIpv6Header bs = some (ipHdr, afterIp)) :
    decapsulateUdpIpv6 bs =
      if ipHdr.nextHeader != protoUdp then
        none
      else
        match takeBytes ipHdr.payloadLen.toNat afterIp with
        | none => none
        | some (udpBytes, _trailing) =>
          match decodeUdpPacket udpBytes with
          | none => none
          | some udpPkt =>
            if udpPkt.checksum == 0 then
              none
            else if udpIpv6PseudoChecksum ipHdr.src ipHdr.dst udpBytes == 0 then
              some { src     := ipHdr.src
                     dst     := ipHdr.dst
                     srcPort := udpPkt.srcPort
                     dstPort := udpPkt.dstPort
                     payload := udpPkt.payload }
            else
              none := by
  unfold decapsulateUdpIpv6
  rw [hdec]

theorem encapsulateUdpIpv6_length (d : UdpIpv6Datagram) (hopLimit : UInt8 := 64) :
    (encapsulateUdpIpv6 d hopLimit).length = 48 + d.payload.length := by
  unfold encapsulateUdpIpv6
  dsimp only
  rw [List.length_append, encodeIpv6Header_length, encodeUdpPacket_length]
  dsimp only
  omega

/-- End-to-end UDP-over-IPv6 roundtrip (also tolerating trailing Ethernet padding `trailing`). -/
theorem decapsulateUdpIpv6_encapsulateUdpIpv6_append
    (d : UdpIpv6Datagram) (trailing : List UInt8) (hopLimit : UInt8 := 64)
    (hlen : d.payload.length + 8 < 65536) :
    decapsulateUdpIpv6 (encapsulateUdpIpv6 d hopLimit ++ trailing) = some d := by
  rcases d with ⟨src, dst, srcPort, dstPort, payload⟩
  dsimp only at hlen
  unfold encapsulateUdpIpv6
  dsimp only
  let payLen : UInt16 := UInt16.ofNat (udpHeaderLen + payload.length)
  let ipHdr : Ipv6Header :=
    { trafficClass := 0, flowLabel := 0, payloadLen := payLen,
      nextHeader := protoUdp, hopLimit := hopLimit, src := src, dst := dst }
  let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
  let csum := udpIpv6TransmitChecksum src dst udpZero
  let udpBytes := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
  have hvalid : ipHdr.Valid := by
    change (0 : UInt32).toNat < 2 ^ 20
    have h0 : (0 : UInt32).toNat = 0 := rfl
    omega
  rw [List.append_assoc,
      decapsulateUdpIpv6_of_decode _ ipHdr (udpBytes ++ trailing)
        (decodeIpv6Header_encodeIpv6Header ipHdr (udpBytes ++ trailing) hvalid)]
  have hnh : (ipHdr.nextHeader != protoUdp) = false := by
    simp [ipHdr]
  simp only [hnh, Bool.false_eq_true, ↓reduceIte]
  have hpayNat : ipHdr.payloadLen.toNat = udpBytes.length := by
    change payLen.toNat =
      (encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }).length
    rw [encodeUdpPacket_length]
    dsimp only [payLen, udpHeaderLen]
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hpayNat, takeBytes_append udpBytes trailing]
  dsimp only
  have hdecUdp : decodeUdpPacket udpBytes =
      some { srcPort, dstPort, checksum := csum, payload } :=
    decodeUdpPacket_encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
      (by dsimp only; omega)
  rw [hdecUdp]
  dsimp only
  have hcsumValid : udpIpv6PseudoChecksum src dst udpBytes = 0 :=
    udpIpv6TransmitChecksum_valid src dst srcPort dstPort payload
  have hcsumNeZero : (csum == 0) = false :=
    beq_false_of_ne (udpIpv6TransmitChecksum_ne_zero src dst udpZero)
  simp only [ipHdr, hcsumNeZero, Bool.false_eq_true, ↓reduceIte, hcsumValid, beq_self_eq_true]

/-- Exact end-to-end roundtrip for UDP-over-IPv6 encapsulation and decapsulation. -/
theorem decapsulateUdpIpv6_encapsulateUdpIpv6
    (d : UdpIpv6Datagram) (hopLimit : UInt8 := 64)
    (hlen : d.payload.length + 8 < 65536) :
    decapsulateUdpIpv6 (encapsulateUdpIpv6 d hopLimit) = some d := by
  simpa using decapsulateUdpIpv6_encapsulateUdpIpv6_append d [] hopLimit hlen

/-- Non-UDP `nextHeader` values fail closed during UDP-over-IPv6 decapsulation. -/
theorem decapsulateUdpIpv6_rejects_non_udp (h : Ipv6Header) (rest : List UInt8)
    (hnh : h.nextHeader ≠ protoUdp) :
    decapsulateUdpIpv6 (encodeIpv6Header h ++ rest) = none := by
  rw [decapsulateUdpIpv6_of_decode _ _ rest (decodeIpv6Header_encodeIpv6Header_raw h rest)]
  have hne : (h.nextHeader != protoUdp) = true := by
    simp [bne, beq_false_of_ne hnh]
  simp only [hne, ↓reduceIte]

/-- RFC 8200 §8.1: UDP packets over IPv6 carrying a zero checksum are unconditionally rejected. -/
theorem decapsulateUdpIpv6_rejects_zero_checksum
    (h : Ipv6Header) (udpPkt : UdpPacket) (trailing : List UInt8 := [])
    (hzero : udpPkt.checksum = 0) :
    decapsulateUdpIpv6 (encodeIpv6Header h ++ encodeUdpPacket udpPkt ++ trailing) = none := by
  rw [List.append_assoc,
      decapsulateUdpIpv6_of_decode _ _ (encodeUdpPacket udpPkt ++ trailing)
        (decodeIpv6Header_encodeIpv6Header_raw h (encodeUdpPacket udpPkt ++ trailing))]
  dsimp only
  split
  · rfl
  · cases htake : takeBytes h.payloadLen.toNat (encodeUdpPacket udpPkt ++ trailing) with
    | none => rfl
    | some p =>
      rcases p with ⟨udpBytes, rem⟩
      dsimp only
      by_cases hlt : h.payloadLen.toNat < 8
      · have hlenLt : udpBytes.length < 8 := by
          rw [takeBytes_some_length h.payloadLen.toNat _ udpBytes rem htake]
          exact hlt
        rw [decodeUdpPacket_rejects_short udpBytes hlenLt]
      · let hdr : UdpHeader :=
          { srcPort  := udpPkt.srcPort
            dstPort  := udpPkt.dstPort
            length   := UInt16.ofNat (udpHeaderLen + udpPkt.payload.length)
            checksum := udpPkt.checksum }
        have hrew : encodeUdpPacket udpPkt ++ trailing =
            encodeUdpHeader hdr ++ (udpPkt.payload ++ trailing) := by
          simp [encodeUdpPacket, hdr, List.append_assoc]
        rw [hrew] at htake
        have hhdrLen : (encodeUdpHeader hdr).length ≤ h.payloadLen.toNat := by
          rw [encodeUdpHeader_length]
          omega
        obtain ⟨tail, rfl⟩ := takeBytes_append_prefix h.payloadLen.toNat
          (encodeUdpHeader hdr) (udpPkt.payload ++ trailing) udpBytes rem hhdrLen htake
        cases hdec : decodeUdpPacket (encodeUdpHeader hdr ++ tail) with
        | none => rfl
        | some decPkt =>
          dsimp only
          have hcs0 : decPkt.checksum = 0 := by
            rw [decodeUdpPacket_checksum_eq hdr tail decPkt hdec]
            exact hzero
          simp [hcs0]

end IxOS.NetPacket
