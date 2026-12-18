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

1. **Unified certificate Mode `0x03` (`sb/ixcc-unify`, landed as `jcb/ixcc-unify` `5bc1964f80`):**
   grounded `--nat-cells --stdin` ELF compilation and Route D verification
   (`IxCC/tools/VerifyRouteD.lean` → `IxCCCorrect.Ep1Bridge.Shipped.verifyUnified`), **plus the EP1
   follow-ups on `jcb/ixcc-ep1-cells`** (see §1.1).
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

### 1.1 Mode `0x03` (`--nat-cells`) requirements found by the live dry-run

A live dry-run of `tiling2-compact` (`verifyEp1Tiling2CompactPinned`) through `5bc1964f80`'s
`ixcc compile --nat-cells --stdin` established three requirements:

1. **The closures must carry the checked `Nat` library.** The verifier reaches 13 `Nat` primitives
   (`add sub mul div mod pow land lor shiftRight pred beq ble blt`). Without library entries
   `ixcc` declines with `natlib.missing`; with entries but without the representation equations it
   declines with `natlib.rep`. `Scripts/VerifyEp1Elf.lean --nat-cells` therefore imports
   `IxCC.BigNat.Proof.NatLibEqns` into the helper module and seeds all 16
   `IxCC.BigNat.NatEntry.*_eqn` theorems and the four `IxCC.NatRep.{toLimbs_zero,toLimbs_succ,
   ofLimbs_nil,ofLimbs_cons}_eqn` theorems into **both** closures (the theorem closure must contain
   the binary closure for Route D's sub-reading check). With these, `NatLib.prepare`,
   `NatLib.repChecked` and `NatLib.slowChecked` pass (`nUser = 1`, 16 entries).
2. **The binary closure exceeds the 16 MiB default environment budget.** Seeding the library
   takes the 4-hop binary closure from 9.75 MB to about 21.4 MB. `ixcc` needs
   `--max-total-bytes 33554432` (passed by `--nat-cells`), and `IxCC/tools/VerifyRouteD.lean` must
   read the binary closure under the same budget (follow-up on `jcb/ixcc-ep1-cells`).
3. **The untrusted cells shape producer must keep the library's limb arrays packed.**
   `Fir.ShapeInfer.runCells` currently falls back to `demoteAllPacked` (five verifier functions fail
   `funOk` in `inferPreSettle`, and `arrEmpty` join widening boxes some library joins), boxing every
   `natToLimbs`/`natOfLimbs` array, so `Raw.arrLayoutOk` declines
   (`rc.lower: the natRep binding x2 := natToLimbs of f16 is not a packed 64-bit limb array`). The
   fix is in the untrusted producer only (no checker or proof change) and is tracked on
   `jcb/ixcc-ep1-cells`.

Until all three land, `--nat-cells` builds are dry-runs: without committed Mode `0x03` Route D
pins, `Scripts/VerifyEp1Elf.lean --nat-cells` builds and self-verifies the ELF and exits `5`.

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
lean --run Scripts/VerifyEp1Elf.lean --self-test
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
2. Compiles `.lake/ep1/ep1-<profile>.elf` via `IxCC` (`--nat-cells --max-total-bytes 33554432
   --stdin --rc on --opt --embed-cert`, with `--region 1073741824` for 1-hop
   `claim-{compact,balanced}` and default region for 4-hop `claim-tiling2-{compact,balanced}`);
   `ixcc` writes the ELF only after its grounded Mode `0x03` verifier accepts the bytes.
3. Runs `IxCC/tools/VerifyRouteD.lean` (`verifyUnified` → `verifyCells` for Mode `0x03`: full
   ELF + ABI + certificate + IxCK theorem-closure check; exit `0` only on full verification).
4. Hashes the resulting ELF bytes from disk in-process via pure BLAKE3 and cross-checks that the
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
  - `lean --run Scripts/VerifyEp1Elf.lean --self-test`
