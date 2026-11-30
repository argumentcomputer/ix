# `ep1-blake3-struct`: CertiFRI's BLAKE3 compression, structure style

**Source.** CertiFRI `9ae7dc7dc778f5ccee8a85255fe33a09fa59da2b`
(`remediation/t4-certifri`): `Digest` from `CertiFriP3/Digest.lean`; `Block`,
`State`, `iv`, `quarter`, `round`, `permute`, `rounds` and `compress` from
`CertiFriP3/Blake3.lean`. They are copied, not imported (IxCC may not import
CertiFRI). This is the form the EP1 verifier hashes with: the state is a
16-field `UInt32` record, `quarter` returns a 4-tuple, `rounds 7` is structural
recursion on `Nat`, and the operations are `UInt32` add, xor, shift and or.
There are no arrays, unlike the K4 `blake3` fixture (`Array UInt32` with `set!`).

**Deviations.**
- The namespace is `Ep1Blake3Struct` (`Ep1Blake3Struct.Blake3` for the
  compression function) instead of `CertiFri.P3`.
- The flag constants, the tree (`Node`, `chainBlocks`, `pushChunk`, …) and the
  XOF/keyed variants are left out: the fixture measures the compression
  function alone.

**Wrapper.** `chain n 0 iv` runs `n` compressions of the fixed block `0, 1, …,
63`, feeding each output in as the next chaining value, with the counter
`0, 1, …`, block length 64 and flags `CHUNK_START | CHUNK_END | ROOT` (11).
`entry n` is the XOR of the eight words of the result, below `2^32`, so the
answer is never a large `Nat`.

**Oracle.** At `n = 1` the chaining value is the BLAKE3 digest of the 64 bytes
`0, …, 63` (the official test vector for input length 64, which the K4 twin
`blake3/blake3.c 64` prints: `4eed7141…2511b98`, whose word XOR `0x923d0ed5 =
2453475029` is `entry 1`). The C twin `ep1_blake3_struct.c` uses the K4 twin's
compression function; it agrees with the compiled Lean program at `n` = 0, 1,
2, 10, 20, 22–24, 30, 100, 1000, 10^5 and 10^6.
