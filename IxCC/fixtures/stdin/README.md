# Standard-input (`--stdin`) fixture

`XorZero.lean` is the toy `ByteArray → Bool` fixture for `ixcc compile --exe FILE --stdin --embed-cert`
and `ixcc verify-exe`: it computes the byte-wise XOR of standard input (`xorList input.data.toList 0 == 0`),
printing `#1\n` (`Bool.true`) when the XOR is zero (including empty input) and `#0\n` (`Bool.false`)
otherwise.

- `XorZero.lean` — Lean source (`entry : ByteArray → Bool`)
- `xor.ixe` — anonymous role-bound Ixon v3 closure produced with
  `ix compile --no-build --consts entry --equations --anon --out xor.ixe XorZero.lean`
  (root `entry` = `40e444b54ffbecd5276f1cd5e62aa67be785e5869f8dec193fbc25e71109754f`;
  equations auto-discovered by `ixcc` without a sidecar)
