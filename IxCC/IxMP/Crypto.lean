import IxMP.Fixed.Ops
import IxMP.Fixed.Sqr384
import IxMP.Fixed.Proof
import IxMP.Fixed.Proof384
import IxMP.Fixed.ProofSqr256
import IxMP.Fixed.ProofSqr384
import IxMP.Field.Prime
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5
import IxMP.Field.Fp128
import IxMP.Field.Fp128Ext2
import IxMP.Field.Ntt
import IxMP.Field.NttProof
import IxMP.Field.CosetNtt
import IxMP.Field.CosetNttProof
import IxMP.Field.Curve25519
import IxMP.Field.Curve25519Proof
import IxMP.Field.Bls12381Fq
import IxMP.Field.Bls12381Fq12
import IxMP.Field.Bls12381Fq12Proof
import IxMP.Poly.StarkPoly
import IxMP.Poly.StarkPolyProof
import IxMP.Hash.Poseidon2
import IxMP.Hash.Poseidon2Proof
import IxMP.Hash.Merkle
import IxMP.Hash.MerkleProof
import IxMP.Hash.Sha2
import IxMP.Hash.Sha2Proof
import IxMP.Hash.Keccak
import IxMP.Hash.KeccakProof
import IxMP.Hash.Blake3
import IxMP.Hash.Blake3Proof
import IxMP.Stark.FriVerifier
import IxMP.Stark.FriVerifierProof
import IxMP.Stark.MiniStark
import IxMP.Stark.MiniStarkProof
import IxMP.Curve.Bls12381G1
import IxMP.Curve.Bls12381G1Proof
import IxMP.Curve.Ed25519
import IxMP.Curve.Ed25519Proof
import IxMP.Curve.Secp256k1
import IxMP.Curve.Secp256k1Proof
import IxMP.Pairing.Bls12381Pairing
import IxMP.Pairing.Bls12381PairingProof
import IxMP.Pairing.KzgGroth16
import IxMP.Pairing.KzgGroth16Proof
import IxMP.Cipher.ChaCha20Poly1305
import IxMP.Cipher.ChaCha20Poly1305Proof
import IxMP.Cipher.AesGcm
import IxMP.Cipher.AesGcmProof
import IxMP.Sig.Ed25519Sig
import IxMP.Sig.Ed25519SigProof
import IxMP.Sig.Bls12381Sig
import IxMP.Sig.Bls12381SigProof
import IxMP.Protocol.Hpke
import IxMP.Protocol.HpkeProof
import IxMP.Matrix.Frodo1344
import IxMP.Matrix.Proof.Frodo1344
import IxMP.Lattice.MlKem
import IxMP.Lattice.MlKemProof
import IxMP.Lattice.MlDsa
import IxMP.Lattice.MlDsaProof

/-!
# `IxMP.Crypto` — Verified Cryptography, Zero-Knowledge & Post-Quantum Suite

Umbrella entry point importing the certified cryptographic primitives, proof suites, and
zero-knowledge components built on `IxMP`:

* **Fixed-width & Montgomery arithmetic** (`IxMP.Fixed.*`): constant-time 256/384-bit CIOS
  Montgomery multiplication and squaring.
* **Finite fields & NTTs** (`IxMP.Field.*`): Goldilocks, `Fp5`, `Fp128`/`Fp128Ext2`,
  `GF(2^255-19)`, BLS12-381 `Fq`/`Fq2`/`Fq6`/`Fq12`, in-place radix-2 NTT and coset NTT.
* **STARKs & FRI** (`IxMP.Poly.StarkPoly`, `IxMP.Stark.*`): batch inversion, Reed-Solomon LDE,
  multi-round FRI prover/verifier, and end-to-end Goldilocks/Fp5 Mini-STARK.
* **Hashes, MACs & Merkle trees** (`IxMP.Hash.*`): Poseidon2-Goldilocks, SHA-256/SHA-512/HMAC,
  FIPS 202 Keccak/SHA-3/SHAKE, BLAKE3, and Merkle binding / Fiat-Shamir transcripts.
* **Curves, pairings & SNARKs** (`IxMP.Curve.*`, `IxMP.Pairing.*`): X25519/Ed25519, secp256k1 +
  BIP-340 Schnorr, BLS12-381 G1/G2/optimal Ate pairing, KZG10, and Groth16 verification.
* **AEAD ciphers** (`IxMP.Cipher.*`): RFC 8439 ChaCha20-Poly1305 and FIPS 197 / SP 800-38D AES-GCM.
* **Signatures & protocols** (`IxMP.Sig.*`, `IxMP.Protocol.Hpke`): RFC 8032 Ed25519, RFC 5869
  HKDF / RFC 9380 `expand_message_xmd` / BLS12-381 aggregate signatures, and RFC 9180 HPKE.
* **Post-quantum lattice cryptography** (`IxMP.Matrix.Frodo1344`, `IxMP.Lattice.*`): FrodoKEM-1344,
  FIPS 203 ML-KEM-768, and FIPS 204 ML-DSA-44.
-/
