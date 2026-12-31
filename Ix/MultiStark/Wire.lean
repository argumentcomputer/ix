module
public import Ix.Address
public import Ix.Aiur.Protocol

/-! Host encoding for the generic verifier's digest-bound inputs. -/

public section
namespace MultiStark

/-- The 8 little-endian bytes of `n` as a `u64`. -/
def u64le (n : Nat) : Array UInt8 :=
  (Array.range 8).map (fun i => UInt8.ofNat ((n >>> (8 * i)) % 256))

/-- Serialize public claims to `read_claims`'s wire format (which is also what
the prover's Fiat-Shamir transcript observes): a length-prefixed list of
length-prefixed claims, every word a little-endian `u64`. -/
def serializeClaims (claims : Array (Array Aiur.G)) : ByteArray := Id.run do
  let mut out : Array UInt8 := u64le claims.size
  for c in claims do
    out := out ++ u64le c.size
    for g in c do
      out := out ++ u64le g.val.toNat
  return ⟨out⟩

/-- Pack all 64 bytes of `B2M16(bytes)` (`Address.b2m16`) as sixteen little-endian
`u32` Goldilocks elements, matching `B2M16::pack_digest` and `streams::digest_key`. -/
def digestGs (bytes : ByteArray) : Array Aiur.G :=
  let h := (Address.b2m16 bytes).hash.data
  (Array.range 16).map fun i =>
    .ofNat (h[4*i]!.toNat + 256 * h[4*i+1]!.toNat
      + 65536 * h[4*i+2]!.toNat + 16777216 * h[4*i+3]!.toNat)

/-- Legacy 8-word (`v6`, bytes `0..31`) little-endian `u32` Goldilocks packing of
`B2M16(bytes)`, retained frozen for retired `v6` outer-compression circuits. -/
def digestGs8 (bytes : ByteArray) : Array Aiur.G :=
  let h := (Address.b2m16 bytes).hash.data
  (Array.range 8).map fun i =>
    .ofNat (h[4*i]!.toNat + 256 * h[4*i+1]!.toNat
      + 65536 * h[4*i+2]!.toNat + 16777216 * h[4*i+3]!.toNat)

def verifierPubInput (vkBytes claimBytes : ByteArray) : Array Aiur.G :=
  digestGs vkBytes ++ digestGs claimBytes

/-- Legacy 16-word (`8 + 8`, `v6`) verifier public input, retained frozen for
retired `v6` outer-compression circuits. -/
def verifierPubInput8 (vkBytes claimBytes : ByteArray) : Array Aiur.G :=
  digestGs8 vkBytes ++ digestGs8 claimBytes

end MultiStark
end
