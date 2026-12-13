import IxCCAiur.CheckHopMain

/-! Pin-time replay of a compiled Goldilocks compression hop.

Run `lake -d IxCCAiur exe ixcc-aiur-check-hop` with the original `ixcc-aiur` compilation
arguments and `--check-tiling2 INPUT.json VK.bin FIXED.bin`.
`INPUT.json` is the exporter's sizing input. `FIXED.bin` is the verifier's padded fixed
trace from `fixed_trace_bytes`. A successful replay records their digests in the package pin. -/
