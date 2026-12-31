# Phase D2 Claim-Binding EP1 ELF Rebuild Recipe (Coordinated Wave R3)

This document records the exact, deterministic procedure to derive Route D pins, compile, verify,
and publish the four claim-binding standalone EP1 verifier ELFs (`claim-compact`, `claim-balanced`,
`claim-tiling2-compact`, `claim-tiling2-balanced`) once the upstream prerequisites land.

Phase D1 lands all Lean verifier code, soundness capstones, compile-time/runtime pin gates,
framing tools, and boundary hardening with **zero ELF or pin rotation**. Phase D2 executes this
recipe in a single coordinated rotation wave (Wave R3).

---

## 1. Prerequisites

Before running this recipe, ensure all three upstream dependencies are merged onto the base branch:

1. **Unified certificate Mode `0x03` (`sb/ixcc-unify`, landed on `origin/jcb/ixcc` as `42cba59b8f` / `jcb/ixcc-unify` `5bc1964f80`):**
   grounded `--nat-cells --stdin` ELF compilation and Route D verification
   (`IxCC/tools/VerifyRouteD.lean` → `IxCCCorrect.Ep1Bridge.CellsShipped.verify`), **plus the EP1
   follow-ups on `jcb/ixcc-ep1-cells`** (`7228a2d64b`..`783d70e1bc` and the `settleFlowsCells`
   fuel bump for `claim-tiling2-*`; see §1.1).
2. **Wave R1 (Inner circuit keys):** final `ixvm-c` and `aggregation-c` verifying-key digests and
   entry indices committed in `tools/formal-aiur.keys`.
3. **Wave R2 (4-hop `lean-tiling2-v1` bundle):** final `tools/ep1-tiling2/{manifest.json,outer-meta.json,outer-stark-*.vk}`,
   `tools/ep1-tiling2-caps/hop{2,3,4}/outer-optb.input.json`, and `lean-tiling2-v1` lines in
   `tools/formal-aiur.keys`.

All Phase D1 entrypoints are already wired and ready:

| Profile | Lean Verifier Root | Soundness Theorem (`_sound_bits_124_ep1`) | Helper / Theorem Files |
|---|---|---|---|
| `claim-compact` | `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned` | `OuterClaimPinnedSound` | `Scripts/Ep1/Ep1Claim{Helpers,Theorem}.lean` |
| `claim-balanced` | `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned` | `OuterClaimPinnedSound` | `Scripts/Ep1/Ep1Claim{Helpers,Theorem}.lean` |
| `claim-tiling2-compact` | `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned` | `OuterClaimTiling2PinnedSound` | `Scripts/Ep1/Ep1ClaimTiling2{Helpers,Theorem}.lean` |
| `claim-tiling2-balanced` | `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned` | `OuterClaimTiling2PinnedSound` | `Scripts/Ep1/Ep1ClaimTiling2{Helpers,Theorem}.lean` |

### 1.1 Mode `0x03` (`--nat-cells`) requirements verified by live dry-runs

Live end-to-end dry-runs of both `tiling2-compact` (`verifyEp1Tiling2CompactPinned`) and
`claim-tiling2-compact` (`verifyEp1ClaimTiling2CompactPinned`) through grounded Mode `0x03`
`ixcc --nat-cells --stdin` established and verified four requirements:

1. **Exact reached `Nat` primitives seeded as `(def, _eqn)` pairs plus the four `NatRep` equations.**
   Probing all eight EP1 profiles (`compact`, `balanced`, `tiling2-{compact,balanced}`,
   `claim-{compact,balanced}`, `claim-tiling2-{compact,balanced}`) showed that every profile reaches
   the exact same 13 `Nat` primitives:
   `add sub mul div mod pow beq ble land lor shiftRight pred blt` (never `gcd`, `xor`, or
   `shiftLeft`).
   - Seeding unreached `gcd`/`xor`/`shiftLeft` entries pollutes shared limb-helper shapes; therefore
     `Scripts/VerifyEp1Elf.lean --nat-cells` seeds ONLY the 13 reached primitives.
   - Seeding ONLY `IxCC.NatEntry.<op>_eqn` theorems causes `ix compile --equations` to omit
     word equations (`UInt64.div`/`mod`) and `IxArrayEquations.{Array_set,Array_pop}` for library
     helpers, causing `ground.natlib: arrayB` refusals. `Scripts/VerifyEp1Elf.lean --nat-cells`
     therefore imports `IxCC.Nat.Proof.LibEqns` into the helper module and seeds **both**
     `IxCC.NatEntry.<op>` (definition) and `IxCC.NatEntry.<op>_eqn` (theorem) for
     all 13 reached primitives plus the four `IxCC.NatRep.{toLimbs_zero,toLimbs_succ,ofLimbs_nil,
     ofLimbs_cons}_eqn` theorems (**30 distinct seeds**) into **both** closures (so Route D's
     sub-reading check holds).
2. **Closure budgets.**
   The checked Nat library can take the binary past the old 64 MiB budget.
   `Scripts/VerifyEp1Elf.lean --nat-cells` defaults to the decoder ceiling of
   268,435,456 bytes. Use `--max-total-bytes N` to lower it. The driver passes
   one value to compilation, certificate replay, executable verification and
   Route D. The binary keeps its 65,536-record limit. The anonymous compact
   theorem export contains 68,351 records in 206,168,520 bytes. Its separate
   budget allows 131,072 records and 268,435,456 bytes. Lower the latter with
   `--max-theorem-bytes N`. The historical 32-byte consumer pins need review
   and regeneration as 64-byte B2M16 addresses before full verification.
3. **Cells-route producer and `Ep1Bridge.SubReading` updates (`jcb/ixcc-ep1-cells`).**
   - `7228a2d64b`: `Recheck.NatCells.cellsMaxBackWork := 2^29` and post-P8
     `Anf.DictSpec.separateRootGroupsPost` separate user and library helpers so `NatLib` limb
     arrays stay packed (`w64`).
   - `783d70e1bc`: `IxCCCorrect.Ep1Bridge.SubReading` compares stored constants modulo
     `ReducibilityHint` (`stripHint`), preventing false sub-reading failures when `bin.ixe` and
     `thm.ixe` share an anonymous constant whose `def` and `abbrev` definitions collide (observed
     on `32 : Nat` at `f1f7fbc78ec7...`: `IxCC.BigNat.karatsubaThreshold` `def` vs
     `Blake3.BLAKE3_OUT_LEN` `abbrev`).
   - `IxCC/Fir/ShapeInfer.lean` (`settleFlowsCells` fuel `256 → ≥ 1024`, untrusted producer only):
     `claim-tiling2-*`'s `Ep1Claim.ep1Tiling2OuterClaims32` chains > 256 straight-line `ByteArray`
     `arrPush` steps across `pushDigestAsU64Words`/`pushTiling2*Claims32`, exhausting the fixed
     `256` fuel and falling back to `demoteAllPacked` (boxing `NatLib` limb arrays). Raising the
     fuel to `1024` resolves this immediately (`packed = 1,150`, `arrLayoutOk = true`).
4. **Live dry-run verification summary (Linux x86-64 host):**
   - `tiling2-compact`: grounded Mode `0x03` `ixcc compile --nat-cells --stdin` **exit `0`**
     (`15m08s`, `3.33 GiB` max RSS, `50 MiB` ELF, reproducible bit-for-bit across independent runs);
     `ixcc check-cert` **exit `0`** (`1m36s`, `2.25 GiB` RSS); `ixcc verify-exe` **exit `0`**
     (`2m59s`, `2.81 GiB` RSS); `VerifyRouteD` (`verifyUnified` → `verifyCells`, with `783d70e1bc`)
     **exit `0`** (`5m03s`); live 4-hop execution via `Scripts/Ep1/Accept.lean` accepted real
     InitStd (`2.93s` raw ELF, `22.5 MiB` RSS) and Mathlib (`3.45s`) 4-hop proofs (`#1`, exit `0`)
     and rejected all 5 adversarial mutations (`bad_vk`, `bad_claim`, `bad_proof`, `bad_trailing`,
     wrong `--expected-claim-digest`) with exit `1`.
   - `claim-tiling2-compact` (with `settleFlowsCells` fuel `1024`): grounded Mode `0x03`
     `ixcc compile --nat-cells --stdin` **exit `0`** (`15m00s`, `3.61 GiB` max RSS, `52 MiB` ELF);
     `ixcc check-cert` **exit `0`** (`1m32s`, `2.62 GiB` RSS); `ixcc verify-exe` **exit `0`**
     (`3m08s`, `2.97 GiB` RSS); live execution via `Accept.lean` on a framed `vk ‖ Ix.Claim.ser ‖ proof`
     envelope with mismatched inner key cleanly returned `#0` and exited `1`.

Until Wave R3 commits Mode `0x03` Route D pins, `Scripts/VerifyEp1Elf.lean --nat-cells` builds and
self-verifies the ELF through `ixcc` (`compile --embed-cert`, `check-cert`, `verify-exe`) and exits
`5` (partial check) without applying Route D.

---

## 2. Step-by-Step Rebuild & Rotation Procedure

Run all commands from the repository root on a Linux x86-64 build host (≥ 16 cores, ≥ 64 GiB RAM,
≥ 65 GiB free disk space; set `LEAN_NUM_THREADS=8`).

### Step 1: Update Compiled-In Lean Key Pins (if rotated in Waves R1/R2)

1. Refresh outer key pins if R1/R2 rotated them:
   - 1-hop outer keys (`Ix/Cert/MultiStark/OuterCompiledPinned.lean`): inspect output of
     `lake exe ep1-pinned-keys`.
   - 4-hop terminal outer keys (`Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean`): run
     `lake env lean --run Scripts/CheckEp1Tiling2PinnedKeys.lean --print-pins`.
2. Refresh inner & hop pins in `Ix/Cert/MultiStark/Ep1Claim.lean`:
   - `pinnedIxvmCVkDigest`, `pinnedIxvmCEntry` (from `tools/formal-aiur.keys` `ixvm-c` line)
   - `pinnedAggrCVkDigest`, `pinnedAggrCEntry` (from `tools/formal-aiur.keys` `aggregation-c` line)
   - `pinnedTiling2Hop1VkDigest`, `pinnedTiling2Hop2VkDigest`, `pinnedTiling2Hop3VkDigest` (from
     `tools/ep1-tiling2/outer-meta.json` `hop_pins[0..2].vk_digest`)

### Step 2: Run Compile-Time & Runtime Pin Gates

```sh
lake build --wfail \
  ix \
  Ix.Cert.MultiStark.Ep1Claim \
  Ix.Cert.MultiStark.OuterClaimPinned \
  Ix.Cert.MultiStark.OuterClaimPinnedSound \
  Ix.Cert.MultiStark.OuterClaimTiling2Pinned \
  Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound \
  Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot \
  Ix.Cert.MultiStark.Ep1ClaimKeys \
  Ix.Cert.MultiStark.Ep1ClaimParity \
  Ix.Cert.ProgramBridge.OuterTiling2ShippedLink

# Runtime pin checks (positive)
lake env lean --run Scripts/CheckEp1ClaimPins.lean
lake env lean --run Scripts/CheckEp1Tiling2PinnedKeys.lean
lake exe ep1-pinned-keys

# Runtime boundary self-tests
lean --run Scripts/Ep1/Accept.lean --self-test
lake env lean --run Scripts/VerifyEp1Elf.lean --self-test
```

Confirm negative controls fail with exit code `1` by mutating `aggregation-c` in a temporary copy
of `tools/formal-aiur.keys` (passed via `--keys`) and `hop_pins[0]` in a temporary copy of
`tools/ep1-tiling2/outer-meta.json` (passed via `--meta`).

### Step 3: Derive & Audit the Four Route D Pins per Claim-Binding Profile

For each profile in `claim-compact`, `claim-balanced`, `claim-tiling2-compact`,
`claim-tiling2-balanced` (Mode `0x03`, `--nat-cells`):

```sh
for p in claim-compact claim-balanced claim-tiling2-compact claim-tiling2-balanced; do
  lake env lean --run Scripts/VerifyEp1Elf.lean --profile "$p" --nat-cells --derive-pins
done
```

For each profile, `--derive-pins` prints four 64-hex addresses: `target`, `env_root`, `thm_digest`,
and `spec` (using repository-local `.lake/build/bin/ix` and in-process pure BLAKE3). Review each
theorem statement at `spec` (`verifyEp1Claim*Pinned_sound_bits_124_ep1`), then paste the four
values into the `m03Target`, `m03EnvRoot`, `m03ThmDigest` and `m03Spec` fields of
`lookupProfile?` in `Scripts/VerifyEp1Elf.lean` (and drop the self-test's "no Mode 0x03 pins"
assertion in the same commit).

### Step 4: Compile & Route-D-Verify All Four Claim-Binding ELFs

```sh
for p in claim-compact claim-balanced claim-tiling2-compact claim-tiling2-balanced; do
  lake env lean --run Scripts/VerifyEp1Elf.lean --profile "$p" --nat-cells
done
```

Each invocation:
1. Rebuilds `bin.ixe` and anonymous `thm.ixe` from the pinned Lean sources, with the `Nat` library
   seeded into both (§1.1).
2. Compiles `.lake/ep1/ep1-<profile>.elf` via `IxCC` (`--nat-cells --max-total-bytes 268435456
   --max-records 65536 --emit-cert <tmp>/ep1.cert --stdin --rc on --opt --embed-cert`, with
   `--region 1073741824` for 1-hop `claim-{compact,balanced}` and default region for 4-hop
   `claim-tiling2-{compact,balanced}`); `ixcc` writes the ELF only after its grounded Mode `0x03`
   verifier accepts the bytes.
3. Independently replays the emitted certificate with `ixcc check-cert --nat-cells --stdin` and
   verifies the self-contained executable with `ixcc verify-exe` (binding `--expect-target` and
   `--expect-env` when Route D pins are committed).
4. Runs `IxCC/tools/VerifyRouteD.lean` (`verifyUnified` → `verifyCells` for Mode `0x03`: full
   ELF + ABI + certificate + IxCK theorem-closure check; exit `0` only on full verification).
5. Hashes the resulting ELF bytes from disk in-process via pure BLAKE3 and cross-checks that the
   digest matches Route D's output.

Record the resulting deterministic ELF BLAKE3 digests in `Scripts/Ep1/elf-digests.txt` under keys:
- `claim-compact:region=1073741824:nat-cells`
- `claim-balanced:region=1073741824:nat-cells`
- `claim-tiling2-compact:nat-cells`
- `claim-tiling2-balanced:nat-cells`

Then re-verify every binary against the committed digest table:

```sh
for p in claim-compact claim-balanced claim-tiling2-compact claim-tiling2-balanced; do
  lake env lean --run Scripts/VerifyEp1Elf.lean --profile "$p" --nat-cells --check-digest \
    ".lake/ep1/ep1-${p}.elf"
done
```

### Step 5: End-to-End Positive & Adversarial Negative-Control Runs

Given a real shrunk proof envelope (`env.bin`), outer key (`vk.bin` for 1-hop), and serialized
claim (`claim.bin` = `Ix.Claim.ser claim`):

```sh
# 1-hop claim-binding frame (vk ‖ Ix.Claim.ser ‖ proof)
lake env lean --run Scripts/Ep1/MakeEp1Frame.lean \
  --claim-file claim.bin env.bin vk.bin frame-1hop.bin

# 4-hop claim-binding frame (vk ‖ Ix.Claim.ser ‖ proof)
lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean \
  --claim-file claim.bin env-4hop.bin frame-4hop.bin

# Positive run (must exit 0 and print vk_blake3 and claim_blake3)
lean --run Scripts/Ep1/Accept.lean \
  --expected-vk-digest "$VK_HEX" \
  --expected-claim-digest "$CLAIM_HEX" \
  .lake/ep1/ep1-claim-compact.elf frame-1hop.bin
```

Run mandatory adversarial negative controls (every case must exit `1`):

1. **Mutated `Ix.Claim` root:** flip 1 bit in the root digest of `claim.bin`, re-frame `vk ‖ bad_claim ‖ proof` directly, run `Accept.lean` → must exit `1` (`#0`).
2. **Mutated `axioms` / `assumptions` / `bindingAssumed` byte:** flip each field in `Ix.Claim.ser` → must exit `1` (`#0`).
3. **Wrong outer VK:** mutate 1 byte of `vk` in the frame → must exit `1` (`#0`).
4. **Wrong proof payload:** flip 1 byte of `proof` → must exit `1` (`#0`).
5. **Trailing byte / truncated frame:** append `0x00` or drop final byte → `Accept.lean` must exit `1` before acceptance.
6. **Digest mismatch flag:** pass wrong `--expected-claim-digest` to `Accept.lean` → must exit `1`.
7. **Closures-only non-zero check:** `VerifyEp1Elf.lean --profile claim-compact --nat-cells --closures-only` → must exit `5` (never `0`).

### Step 6: Trusted-Externs & Hygiene Verification

```sh
(cd IxCC && lake exe check-trusted-externs)
```

---

## 3. Resource Sizing & Grounding Notes

- **Shape budget:** `Ep1Claim.ep1OuterClaims32` and `Ep1Claim.ep1Tiling2OuterClaims32` use only
  flat `UInt32` arithmetic, `ByteArray`, and `blake3KeyDigest32` (zero closures, zero `String`,
  zero `UInt64` heap objects, zero `Nat ≥ 2^32`), adding minimal shape instances relative to
  IxCC's 4,000-instance cap.
- **CI matrix:** add `[claim-compact, claim-balanced, claim-tiling2-compact, claim-tiling2-balanced]`
  to the nightly Route D matrix with a 180-minute per-profile timeout (expected wall time:
  15–35 min per profile on 16–32 cores with ≥ 64 GiB RAM).
- **PR-time gates (fast, seconds):**
  - `lake build --wfail Ix.Cert.MultiStark.Ep1ClaimKeys Ix.Cert.MultiStark.Ep1ClaimParity`
  - `lake env lean --run Scripts/CheckEp1ClaimPins.lean`
  - `lake env lean --run Scripts/CheckEp1Tiling2PinnedKeys.lean`
  - `lean --run Scripts/Ep1/Accept.lean --self-test`
  - `lake env lean --run Scripts/VerifyEp1Elf.lean --self-test`
