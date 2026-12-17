# D2-ep1-binding: making the standalone EP1 ELF verify an Ix claim

Tree read: `/home/sam/repos/ix.e2e-soundness` at 05f10abcd (branch `sb/e2e-soundness`).
Read-only design. No builds were run, so every cost figure below comes from the docs and CI
config cited next to it.

## 0. Summary

- **New entries.** Add `verifyEp1ClaimCompactPinned` and `verifyEp1ClaimBalancedPinned` for the
  1-hop route, and `verifyEp1ClaimTiling2{Compact,Balanced}Pinned` for the 4-hop route. They read
  the frame `vk ‖ Ix.Claim.ser bytes ‖ proof`. They compute the outer claims inside the verified
  function from four compiled-in key pins (`ixvm-c` and `aggregation-c`, digest and entry) and the
  claim bytes, then run the existing strict verifier on them. The prover never supplies claims, so
  there is nothing to compare and no encoding disjunction.
- **Theorem.** It keeps the existing `_sound_bits_124_ep1` shape, with `claimsBytes` replaced by
  `ep1OuterClaims claimBytes`. That shape is what Route D needs. The step from there to "the claim
  holds" is a separate IxCCAiur corollary, and it is still conditional (section 4).
- **Cost.** One ELF compile takes about 50 minutes per profile on a 32-vCPU CI runner
  (`nightly.yml:247-252`), and there are six ELF digests. Local regeneration is therefore well
  over 30 minutes, so the change has to land without it:
  - pure Lean modules come first;
  - the old entries stay in place and stay pinned;
  - a named CI job produces the new ELF pins.
  - The four Route D pins (`target`, `env_root`, `thm_digest`, `spec`) do not need the ELF.
    `VerifyEp1Elf.lean --derive-pins` produces them, so they can run on PRs and locally.

## 1. Current state (05f10abcd)

### 1.1 What the ELF verifies

- **The entry.** `Ix/Cert/MultiStark/OuterCompiledPinned.lean:192-197` defines
  `verifyEp1CompactPinned bs`. It calls `decodeEp1Frame bs` (`OuterCompiled.lean:3448`) to get
  `(vkBytes, claimsBytes, compactBytes)`, checks `blake3KeyDigest32 vkBytes ==
  pinnedCompactVkDigest` (:73), and then runs `verifyCompactCompact32Strict vk claims proof`
  (:165).
- **What the strict verifier checks** (`verifyCompactWithParams32Strict`, :138-156):
  - the key parameters and `keyCheck32`;
  - `claims.size ≤ 4` and every claim length ≤ 64;
  - `fixedActiveOk32`;
  - zero commit-PoW;
  - `verifyTensorMultiArity32`.
- **The claims come from the prover.** No byte of `claimsBytes` is compared with anything. Its
  inner-VK and statement words are whatever the prover framed (H1).
- **Balanced** is the same shape (:181-186). **Tiling2** is the same shape with lb5 parameters
  (`OuterTiling2CompiledPinned.lean:123,134`; pins :83-115).

### 1.2 The current theorem

- `verifyEp1CompactPinned_sound_bits_124_ep1` is at `OuterCompiledPinnedSound.lean:306-324`. Its
  conclusion:
  - the frame decodes;
  - `Blake3.Pure.hash vk = pinnedCompactVkHash`;
  - `outerAcceptsStrict false "compact" vk claimsBytes proof = true`;
  - for every `fixed` with `outerKeyCheck false "compact" vk fixed = true`, the 124-bit outer
    soundness statement holds for those `claimsBytes`
    (`OuterSoundImportedBits124 ∨ OuterSoundNoFixedBits124`).
- The header (:29-37) says the relying party must check `outerClaimOk*` itself. That is the H1
  gap, stated in the code.
- Tiling2 has the same shape (`OuterTiling2CompiledPinnedSound.lean:326,382`). Its fixed-root
  hypothesis is not evaluated: the docstring of `Scripts/CheckEp1Tiling2PinnedKeys.lean` says so
  explicitly.

### 1.3 Where the binding lives today: scripts only

- **`Scripts/Ep1/MakeEp1Frame.lean`** reads `innerVk = env[70..102]` and
  `claimDigest = env[102..134]` from the shrunk envelope. It compares `innerVk` with the
  `aggregation-c` field of the keys file; `--allow-unpinned-inner-vk` turns that check off. It
  compares `claimDigest` only if `--expected-claim-digest` is passed. It then frames
  `serializeSingleClaimWords([1,0] ++ digestWords innerVk ++ digestWords claimDigest)`.
- **`MakeEp1Tiling2Frame.lean`** does the same through `outer-meta.json` and
  `outerClaimOkTiling2Checked`.
- **Who sees this.** The relying party who runs the ELF sees none of these checks.

### 1.4 What `ix verify` does

`verifyShrunkRawProofWith` (`Ix/Cli/FormalAggregate.lean:1267-1417`):
- **Expected values** (:1296-1297):
  - `expectedInnerVk := (Address.blake3 vctx.aggr.key).hash`, a Rust hash;
  - `expectedClaim := (Address.blake3 stmtBytes).hash`;
  - `stmtBytes = statementBytesForRaw outClaimBytes` (:93-96), which is
    `serializeClaims #[buildClaim aggr.index (pubInput allowed outClaimBytes) #[]]`.
  - `pubInput` (`Ix/Aggr/Protocol.lean:33`) uses `digestGs` (`Ix/MultiStark/Wire.lean:28-32`),
    which calls `Blake3.Rust.hash`, an extern with no Lean semantics.
- **The check.** It calls `checkOuter` (`Ix/Cli/BatchVerifier.lean:509-573`), which runs:
  1. `wideCheck expectedEntry claims innerVk stmt`, where `wideCheck` is
     `outerClaimOkWideCompatWithEntry`, an OR of the direct and CompressWrap encodings
     (`BatchVerifierLean.lean:70-74`);
  2. `outerAcceptsStrict`;
  3. the key check.
- **The Rust path.** `--rust-verifier` returns from `checkOuter` before any of these Lean checks.
- **Aggregation key.** The default is `aggregation-c` (`FormalAiur.fixedIxvmVkEnabled`).
  `allowed` comes from `FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggrVk`
  (`FormalKeys.lean:788-811`), which is
  `allowedOfDigests ixvmC_digest ixvmC_entry blake3(aggrKey) aggrC_entry`.

### 1.5 Extraction theory and what it does not reach

`IxCCAiur/.../CompiledIxVMOuterExtract.lean`:
- **`OuterExtractedInnerFails` (:1047-1077).** When the outer claims are
  `[1, recursionEntryIndex, packDigest8(blake3Pure(encodeKey kA)), b]`, the extracted inner root
  has key `encodeKey kA`, is an active `ix_aggr` execution, and `¬InnerFails`. Otherwise there is
  a BLAKE3 collision.
- **`SingleHopTransparentExtractConclusion` (:1870-1921)** bounds the probability of
  `accept ∧ OuterExtractedInnerFails`.
- **`compiled_ixvm_shipped_{1,4}hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` (:4270, :4287)**
  instantiate it with `InnerFails := CompiledIxVMVSetFullConsumerFails`. They take these
  hypotheses:
  - `InnerAggrKeyBound progA kA`;
  - `ShippedHopsBindPins`;
  - the IxVM-C build facts (`hFrontDrv … hHfuel`, :4178-4223);
  - `ChildKnowledgeAfter`, inside the conclusion body.
- **What does not exist.** No theorem in IxCCAiur mentions `verifyEp1*Pinned` or
  `outerAcceptsStrict`; grep finds no hits. The ELF theorem and the extraction theory meet only
  informally, at the outer statement predicate `OneShardStatementHoldsFieldPlainBase`
  (`CompiledIxVMOuterE2E.lean:402`).

### 1.6 Pins, gates and CI

- **Route D pins** are in `Scripts/VerifyEp1Elf.lean:53-110`: four profiles, each with
  `target`, `envRoot`, `thmDigest` and `spec`. `IxCC/IxCCCorrect/Ep1Bridge/Shipped.lean` is
  generic: `Pins` (:~30), `verify` (:202), `verify_sound` (:212). It holds no per-verifier
  constant, so it does not need regenerating.
- **ELF digests.** `Scripts/Ep1/elf-digests.txt` has six lines: compact, balanced,
  tiling2-compact, tiling2-balanced, and the two `region=1073741824` variants. Each ELF is about
  32.3 MB.
- **Nightly ELF job.** `nightly-ep1-elf` (`nightly.yml:253-299`) uses matrix
  `[compact, balanced]` only, `timeout-minutes: 180`, and a 32-vCPU runner. The comment at
  :247-252 reads: "The ELF step alone takes about 50 minutes, too long for the pull-request plan."
  Tiling2 ELFs are never rebuilt in CI (A5-ixcc-4).
- **On PRs.** `ci.yml:1704-1713` runs `ep1-pinned-keys --keys tools/formal-aiur.keys` with no
  `--profile` (L22). `ci.yml:1931` builds `OuterCompiledPinnedSound`, `OuterTiling2Sound` and
  `Ep1Bridge.Shipped`.
- **Missing executable.** `lakefile.lean:625` defines `ep1-pinned-keys`, but there is no
  `ep1-tiling2-pinned-keys` lean_exe (L11), although `Scripts/CheckEp1Tiling2PinnedKeys.lean`
  exists. `wide-hop-pins` (:618) and `tiling2-fixed-root-check` (:638) do exist.

## 2. Target statements

### 2.1 Expected statement: one shared pure function

**Check of the formula against `statementBytesForRaw`.** `Aiur.buildClaim f i o = #[1, f] ++ i
++ o`. `serializeClaims #[c]` is `u64le 1 ++ u64le c.size ++ words(c)` (`Wire.lean:17-23`).
`serializeSingleClaimWords ws` is `encU64Le 1 ++ encU64Le ws.length ++ words`
(`OuterCompact.lean:117-118`). The two formats are identical. `digestGs` packs a 32-byte digest
into 8 little-endian u32 words, exactly as `digestWords` does (`OuterCompact.lean:108-110`).
Therefore:

```
statementBytesForRaw ctx c
  = serializeSingleClaimWords ([1, ctx.aggr.index]
      ++ digestWords (RustBlake3 ctx.allowed) ++ digestWords (RustBlake3 c))
```

The words are below 2^32, which is less than the Goldilocks order, so `G.ofNat w |>.val.toNat = w`.

New module `Ix/Cert/MultiStark/Ep1Claim.lean`. It is Mathlib-free and imports only
`OuterCompact` and `OuterCompiled`.

```lean
namespace Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact

/-- `ixvm-c`, `aggregation-c` lines of `tools/formal-aiur.keys`. -/
def pinnedIxvmCVkDigest   : Digest := ⟨…⟩   -- 01c2e017…5370
def pinnedIxvmCEntry      : Nat    := 0
def pinnedAggrCVkDigest   : Digest := ⟨…⟩   -- ca239dd4…7d26
def pinnedAggrCEntry      : Nat    := 0

def digestBytes (d : Digest) : ByteArray        -- 32 LE bytes of the 8 u32 limbs
def u64leBytes (n : Nat) : ByteArray

/-- `Aggr.allowedOfDigests` on the pinned digests (80 bytes). -/
def ep1Allowed : ByteArray :=
  digestBytes pinnedIxvmCVkDigest ++ u64leBytes pinnedIxvmCEntry ++
  digestBytes pinnedAggrCVkDigest ++ u64leBytes pinnedAggrCEntry

/-- The inner `ix_aggr` statement bytes for an output claim, parametric in the hash.
`statementBytesForRaw` is this at the Rust hash. -/
def ep1StatementWith (h : ByteArray → ByteArray) (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords ([1, aggrIdx] ++ digestWords (h allowed) ++ digestWords (h claimBytes))

def ep1Statement (claimBytes : ByteArray) : ByteArray :=
  ep1StatementWith CertiFri.P3.blake3 ep1Allowed pinnedAggrCEntry claimBytes

/-- The canonical outer claims of the 1-hop `MultiStark::verify_multi_stark_proof` circuit. -/
def ep1OuterClaims (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords ([1, Ix.Cert.ProgramBridge.recursionEntryIndex]
    ++ digestWords (digestBytes pinnedAggrCVkDigest)
    ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes)))

/-- Compiled form: `b3HashWith`, no closures, no `List.map` lambdas. -/
def ep1OuterClaims32 (claimBytes : ByteArray) : ByteArray
theorem ep1OuterClaims32_eq (c) : ep1OuterClaims32 c = ep1OuterClaims c
```

The ELF's hash is pure Lean (`b3HashWith`, the same function `blake3KeyDigest32` uses). The
lemmas `blake3KeyDigest32_eq` (`OuterCompiledPinned.lean:287`) and `blake3_eq_pure`
(`Blake3Parity.lean:816`) link it to `Blake3.hash` and `Blake3.Pure`. No Rust-parity assumption
enters the theorem.

**`ix verify`** switches from `statementBytesForRaw` to `ep1StatementWith CertiFri.P3.blake3`
(section 3.4). A Rust/Lean BLAKE3 difference then becomes a completeness failure (the prover
hashed differently, so the proof is rejected) and never a soundness gap.

The parametric `ep1StatementWith` is still needed for the non-default modes (`aggregation`,
`aggregation-a`, `--dev-keys`). There `allowed` and `aggrIdx` vary, and the outer route is not
the pinned ELF.

### 2.2 Input: the claim bytes on stdin (chosen)

**Frame.** Keep `decodeEp1Frame` and its three fields unchanged. The middle field becomes the
`Ix.Claim.ser` bytes instead of the outer claims. This reuses the decoder and its lemmas with no
new framing proof.

**The ELF does not decode the claim.** It hashes the bytes. The theorem is about those exact
bytes, and the relying party checks that the middle field equals `Ix.Claim.ser` of the claim they
mean. Keeping `Ix.Claim.get` out of the ELF closure keeps it free of the Serialize machinery,
`String`, and big `Nat`, which the grounded-compile rules forbid.

**Cost:**
- two extra BLAKE3 calls over at most a few hundred bytes, plus one over 160 bytes;
- the 80-byte `ep1Allowed` digest is a constant that the compiler may fold;
- this is negligible next to FRI verification.

**A frame in the old format is not a vulnerability.** Its middle field is about 162 bytes of
outer claims. It would be hashed as a "claim", and the proof would fail. An optional magic prefix
on the middle field (`"ixclaim\0"`) would give a clearer refusal, but it is not needed for
soundness.

### 2.3 New verified entries (1-hop)

New module `Ix/Cert/MultiStark/OuterClaimPinned.lean`:

```lean
def verifyEp1ClaimCompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedCompactVkDigest then false
    else verifyCompactCompact32Strict vkBytes (Ep1Claim.ep1OuterClaims32 claimBytes) compactBytes

def verifyEp1ClaimBalancedPinned (bs : ByteArray) : Bool := -- same, balanced pins/params

def verifyEp1ClaimCompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vk, claimBytes, proof) =>
    (Blake3.hash vk == pinnedCompactVkDigest) &&
      outerAcceptsStrict false "compact" vk (Ep1Claim.ep1OuterClaims claimBytes) proof

theorem verifyEp1ClaimCompactPinned_eq (bs) :
    verifyEp1ClaimCompactPinned bs = verifyEp1ClaimCompactPinnedSpec bs
```

**The outer claims are computed, never accepted.** That settles the encoding question.
- On the pinned 1-hop key the ELF has only the direct `[1, 0] ++ vk ++ stmt` encoding, which is
  the one the `compiled-trace-v1` recursion circuit emits (`Recursion.lean:15-33`).
- The CompressWrap disjunct of `outerClaimOkWideCompat` disappears from this route (A11-ep1-5).
- It stays only in the 2-hop dev branch of `ix verify` (`FormalAggregate.lean:1393-1400`).

**Inner key choice: only `aggregation-c`, the default.** The ELF refuses nothing explicitly: a
proof made under `aggregation` or `aggregation-a` has a different inner VK in its claims, so it
fails verification against the pinned claims. Shipping more inner keys would need one ELF per key,
or a disjunction in the theorem; neither is worth it.

### 2.4 The theorem (Route D form)

New module `OuterClaimPinnedSound.lean`. The type is exactly what `Ep1Bridge.verify` needs:
`∀ bs, verifyX bs = true → P`.

```lean
theorem verifyEp1ClaimCompactPinned_sound_bits_124_ep1 :
    ∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true →
      ∃ vkBytes claimBytes compactBytes,
        decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
        Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
        outerAcceptsStrict false "compact" vkBytes (Ep1Claim.ep1OuterClaims claimBytes)
          compactBytes = true ∧
        Ep1Claim.ep1OuterClaims claimBytes =
          serializeSingleClaimWords ([1, 0] ++ digestWords (digestBytes pinnedAggrCVkDigest)
            ++ digestWords (CertiFri.P3.blake3
                 (ep1StatementWith CertiFri.P3.blake3 Ep1Claim.ep1Allowed 0 claimBytes))) ∧
        ∀ fixed, outerKeyCheck false "compact" vkBytes fixed = true →
          ∃ P, outerProfileStrict false "compact" = some P ∧
            P.verifyCompactSingleBytes vkBytes (Ep1Claim.ep1OuterClaims claimBytes) compactBytes ∧
            ((∃ T k sys, … OuterSoundImportedBits124 P vkBytes k sys T) ∨
             (∃ k sys, … OuterSoundNoFixedBits124 P vkBytes k sys))
```

**Proof.** This is `verifyEp1CompactPinned_sound_bits_124_ep1` with `claimsBytes :=
ep1OuterClaims claimBytes`. The existing proof is generic in `claimsBytes`, so the new one is
`_eq` plus that instantiation plus `ep1OuterClaims32_eq`. The fourth conjunct is `rfl` after
unfolding; it is stated so that a reader of the ELF theorem sees the claim formula without opening
`Ep1Claim`.

### 2.5 Relying-party corollary (IxCCAiur, not Route D)

New file `IxCCAiur/.../CompiledIxVMOuterEp1Claim.lean`:

```lean
/-- Claims-word bridge. -/
theorem ep1OuterClaims_packDigest8 (claimBytes) (kA : Key)
    (hkA : Blake3.Pure.hash (encodeKey kA) = pinnedAggrCVkHash) :
    decodeClaimsFp (ep1OuterClaims claimBytes) = some #[ #[1, recursionEntryIndex]
      ++ ofFn (packDigest8 (Address.blake3Pure (encodeKey kA)))
      ++ ofFn (packDigest8 (Address.blake3Pure (ep1Statement claimBytes))) ]

/-- The ELF-accept event is inside `SingleHopTransparentExtractConclusion`'s event with
`cb₀ := ep1Statement claimBytes`. -/
theorem ep1_claim_extract (… all hypotheses of
    compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e …)
    (hkA : Blake3.Pure.hash (encodeKey kA) = pinnedAggrCVkHash) (claimBytes : ByteArray) :
    Pr[ ELF-predicate accepts (pinnedVk, claimBytes, proof) ∧
        ¬ (∃ extracted active ix_aggr root, key = encodeKey kA,
             claims = ep1Statement claimBytes, ¬ CompiledIxVMVSetFullConsumerFails …) ]
      ≤ workO / 2^124 + Σ κ
```

`packDigest8` (`ProgramPin.lean:669`) and `digestWords` use the same little-endian u32 packing,
so the bridge lemma is a word-by-word `Nat` → `Fp` cast with all values below 2^32.

### 2.6 4-hop entries

New module `OuterClaimTiling2Pinned.lean`.

**Compiled-in pins:**
- `ep1Tiling2HopPins : List OuterHopPin`, the three pins of `tools/ep1-tiling2/outer-meta.json`:
  - `836727cf…`, channel 1, function 0, no spec;
  - `dc10d7b3…` and `7e092b27…`, channel `2^34+1`, function 0, spec
    `{12, [[2^34+1,0…],[2^35+1,0…]]}`;
- `ep1Tiling2TerminalSpec := {shardWidth := 20, requestTemplate := #[#[1, 0×19]]}`.

**Spec form:**
```lean
def ep1Tiling2OuterClaims? (claimBytes : ByteArray) : Option ByteArray := do
  let args ← tiling2ExpectedArgs true ep1Tiling2HopPins
               (digestBytes pinnedAggrCVkDigest) (CertiFri.P3.blake3 (ep1Statement claimBytes))
  let rows ← tiling2EncodeClaims ep1Tiling2TerminalSpec args
  pure (serializeMultiClaimWords rows)
```

**Compiled form `ep1Tiling2OuterClaims32`.** `tiling2EncodeClaims` and `chainHopStatementsChecked`
use `.all fun`, `.map fun` and `eraseDups`, which are closures that the grounded compile forbids.
Because everything except the statement digest is constant, the compiled form can be straight-line
code:
1. hop 1 hashes `[1,0] ++ cwArgs(aggrVk, stmtD)`;
2. hops 2 and 3 split 16 words into rows of 10 + 6 (`per = 12-2`) with two fixed headers;
3. the terminal row is `[1] ++ cwArgs(vk3, d3) ++ [0,0,0]`.

`ep1Tiling2OuterClaims32_eq : ep1Tiling2OuterClaims32 c = (ep1Tiling2OuterClaims? c).getD default`.
It is proved by unfolding against the constant pins, and the spec side is `some` for every `c`.

**Entry.** `verifyEp1ClaimTiling2CompactPinned` (lb5 compact) and the Balanced variant run
`verifyCompactCompactLb532Strict vk (ep1Tiling2OuterClaims32 claimBytes) proof`. The theorem
mirrors `verifyEp1Tiling2CompactPinned_sound_bits_124_ep1`.

**L9 answer: necessary, not sufficient.** The verified chain computation fixes the terminal claims
as the exact image of `(pinned aggr-c VK, stmt(claim))` under the pinned hop digests. That the
terminal statement forces hop 3, then hop 2, then hop 1 to have verified the predecessor key rests
on three facts:
- the FixedHop circuits compare `key_digest_outputs` with `key_values` in their fixed tables;
- those fixed tables contain the predecessor key;
- the terminal key commits to those tables only through its fixed-trace root.

This is `ShippedHopsBindPins` (`CompiledIxVMOuterExtract.lean:893-916`), a hypothesis of the 4-hop
theorems that nothing evaluates.

**Trust that remains in the blobs:**
1. the Rust generator of the six terminal `.vk`. The fixed traces are not committed, and the
   fixed root is not recomputed in Lean (`CheckEp1Tiling2PinnedKeys.lean` docstring, item 6);
2. the hop 2 and hop 3 key bytes (109,863 B and 11,703 B), pinned only by digest, with the bytes
   uncommitted (`tools/ep1-tiling2-caps/README.md`);
3. the hop 1 key, which `wide-hop-pins` derives in Lean, so it is the best-covered.

**To close it:**
- commit the hop 2 and hop 3 key bytes;
- extend `tiling2-fixed-root-check` into an evaluator of the Boolean form of `ShippedHopsBindPins`
  for hops 2-4 on those bytes;
- run it on PRs. It is cheap on hops 2 and 3; the terminal fixed-root recomputation (2^24 × 105)
  is the expensive part and belongs in nightly.

## 3. Executed-code changes

| # | Change | Circuit | VK | ELF bytes / re-pin |
|---|---|---|---|---|
| E1 | `Ep1Claim.lean` (defs, compiled form, `_eq`) | no | no | no (new module; old closures unchanged) |
| E2 | `OuterClaimPinned{,Sound}.lean`, new entries and theorems | no | no | adds new ELFs `claim-compact` and `claim-balanced`; old pins unchanged |
| E3 | `OuterClaimTiling2Pinned{,Sound}.lean` | no | no | adds new ELFs `claim-tiling2-compact` and `claim-tiling2-balanced` |
| E4 | `ix verify`: `verifyShrunkRawProofWith` calls `verifyEp1Claim*PinnedSpec` on the pinned 1-hop and 4-hop routes with `aggregation-c`; other modes use `ep1StatementWith CertiFri.P3.blake3` in place of `statementBytesForRaw` | no | no | no (CLI only) |
| E5 | `MakeEp1Frame*` become framing: `vk ‖ Ix.Claim.ser ‖ proof`; inner-key and claim-digest options become diagnostics | no | no | no |
| E6 | `VerifyEp1Elf.lean`: four new profiles with empty pins (the script already refuses: "has no Route D pins yet") | no | no | pins filled in later by CI |
| E7 | New gate executable `ep1-claim-pins`, and `ep1-tiling2-pinned-keys` as a lean_exe | no | no | no |
| E8 | Prover side: the Rust aggregator computes `pubInput` with Rust BLAKE3, which is byte-identical; no change | no | no | no |

**Nothing changes a circuit or a VK.** The new ELFs are new artifacts. The old ELFs and their
pins stay as they are, because the old modules are not edited. This matters: each Route D pin is a
content address of a closure, and adding a module does not move the closures of
`verifyEp1CompactPinned` or of its theorem.

**New coupling.** The new ELF bytes depend on the `ixvm-c` and `aggregation-c` key digests.
Rebuilding either circuit now requires re-pinning the claim ELFs. Before, only an outer-key change
did. This is the cost of binding, and it cannot be avoided.

### 3.4 `ix verify` on the same function

In `FormalAggregate.verifyShrunkRawProofWith`, when the profile is the pinned 1-hop
compact/balanced or the pinned 4-hop compact/balanced, and the aggregation mode is `aggregation-c`:
1. `claimBytes := Ix.Claim.ser claim` (the same bytes `outClaimBytes` is now);
2. `ok := verifyEp1Claim<profile>PinnedSpec (frame vk claimBytes proof)`;
3. the key check runs as before (`outerKeyChecksPinnedVk` and the fixed variant).

The claims decoded from the envelope are ignored on this route. The `wideCheck` call and the
Rust-hashed `expectedInnerVk`/`expectedClaim` go away there.

**`--rust-verifier`** (`BatchVerifier.lean:509` early return) must either refuse the pinned
`aggregation-c` route or also run step 2. Otherwise the claim binding for that flag rests on
Rust. Recommendation: run step 2. It is only the claim recomputation plus a Lean
`outerAcceptsStrict`, which ix already does on the default path.

**Framing only.** After E4 and E5, `MakeEp1Frame` reduces to: parse the envelope, take `vk` and
`compactBytes`, take the claim file bytes, and write three length-prefixed fields. The header,
shrinker and inner-key checks remain only as early diagnostics, because the ELF enforces all of
them. `MakeEp1Tiling2Frame` no longer needs `outer-meta.json`, since the pins are compiled in.

## 4. Proof plan

### 4.1 Lemmas

| Lemma | Reuse | Hard? | Lines |
|---|---|---|---|
| `ep1OuterClaims32_eq` (compiled form equals spec) | `b3HashWith_eq`, `blake3KeyDigest32_eq`, `digestWords` loops | low | 120 |
| `verifyEp1Claim{Compact,Balanced}Pinned_eq` | the `verifyEp1*Pinned_eq` pattern (:548, :564) | low | 60 |
| `_frame_accepts`, `_sound_tight`, `_sound_bits_124`, `_sound_bits_124_ep1` | instances of the `OuterCompiledPinnedSound.lean` proofs at a computed `claimsBytes` | low | 150 |
| `statementBytesForRaw_eq_ep1StatementWith` (`serializeClaims` + `buildClaim` + `digestGs` equals `serializeSingleClaimWords`, for any `h` with 32-byte output) | `Wire.lean` unfolding; `G.ofNat` val below 2^32 | medium (two fold encoders) | 150 |
| `ep1OuterClaims_packDigest8` | `blake3_eq_pure`, `packDigest8` | medium | 100 |
| `ep1_claim_extract` (section 2.5) | `compiled_ixvm_shipped_1hop_extract_*`, `outerCompactStepWitnessed_knownTarget` (:560) | **high** (see below) | 250-400 |
| `ep1Tiling2OuterClaims32_eq` and the tiling2 entries and theorems | `tiling2ExpectedArgs_spec` (:695), `chainHopStatementsChecked_eq_some_iff` (:669); the tiling2 Sound file | medium (closure-free rewrite) | 350 |
| Negative controls: `_rejects_wrong_vk`, `_rejects_other_claim` (claims differ, so `outerAcceptsStrict` runs on different claims), `#guard_msgs` axiom fences | existing pattern | low | 80 |

**Total:** about 1,300-1,500 lines of Lean, plus about 250 lines of gate script and about 150
lines of CLI change.

### 4.2 Hard part: from the ELF theorem to the inner tree

The ELF theorem's probabilistic content is `OuterSoundImportedBits124 P vk k sys T`, a statement
about the concrete profile `P`. The extraction capstones are stated over an abstract
`ThreeStageOuterSpec` with a byte verifier `V` and `ComputesByteVerifier`. `ep1_claim_extract`
must show that the spec used for the shipped 1-hop compact hop is the one the ELF verifier
computes, with the same outer statement `OneShardStatementHoldsFieldPlainBase` on the same
preamble. Nothing in the tree states this today. If the shipped-hop spec is defined from
`outerProfileStrict` (to be confirmed in `ShippedNarrowHop.toCompressWrapNarrowHop`), the lemma is
a rewrite. If not, it is the largest single task here.

### 4.3 Remaining hypotheses, classified

**Ledger: assumptions stated and not proved.**
- the random-oracle model for BLAKE3 in Fiat-Shamir;
- BLAKE3 second-preimage resistance (the collision disjunct);
- `ChildKnowledgeAfter`, the knowledge-soundness assumption on the inner recursive tree.

**Evaluated facts: Boolean hypotheses that a CI executable decides.**

| Hypothesis | Decided by | Runs on |
|---|---|---|
| `outerKeyCheck false profile vk fixed` (1-hop) | `ep1-pinned-keys --profile` | nightly only today (L22); move to PRs |
| `outerKeyCheckPinnedVk` (tiling2) | `ep1-tiling2-pinned-keys` | lean_exe missing today (L11) |
| `hkA` (`Blake3.Pure.hash (encodeKey kA) = pinnedAggrCVkHash`) and `InnerAggrKeyBound progA kA` for `aggregation-c` | needs a small evaluator over the committed `aggregation-c` key | not run anywhere today |
| IxVM-C build facts (`hFrontDrv … hHfuel`, `hprog`) | the ShippedLinkGate and IxVM-C cutover checks | run today |

**Open: proof obligations not yet discharged.**
- Root-claim semantics. `CompiledIxVMVSetFullConsumerFails` is a leaf-level conclusion. Turning
  "an active `ix_aggr` root with public input `(allowed, claim)`" into "the claim holds" needs the
  aggregation partition theorems, which carry `PartitionChannelConsistent` (C1, L25) and
  acyclicity.
- `ShippedHopsBindPins` (4-hop only), with no evaluator.

## 5. Order of work (each step lands independently)

1. **S1: shared statement function.** Add `Ep1Claim.lean` (E1) and the
   `statementBytesForRaw_eq_ep1StatementWith` lemma. Switch `ix verify` to `ep1StatementWith
   CertiFri.P3.blake3` on every route. This is pure Lean, with no pin change.
2. **S2: pin gate.** Add `ep1-claim-pins` (E7), which compares the four `Ep1Claim` constants with
   the `ixvm-c` and `aggregation-c` lines and `ep1Allowed` with
   `FormalKeys.pinnedCompiledFixedAllowedBlob?` (`FormalKeys.lean:705-712`). Add a `#guard` module
   `Ep1ClaimKeys.lean` that compares the constants with the embedded keys text (`Ix.FormalAiurKeys`)
   at build time. Make `ep1-tiling2-pinned-keys` a lean_exe. All of these run on PRs.
3. **S3: 1-hop entries and theorems.** Add `OuterClaimPinned{,Sound}` (E2) and wire them into the
   `ci.yml:1931` build list. This is pure Lean.
4. **S4: `ix verify` on the shared function.** Make `ix verify` call `verifyEp1Claim*PinnedSpec`
   (E4), including on `--rust-verifier`. Rewrite `MakeEp1Frame` as framing (E5).
5. **S5: new profiles, unpinned.** Add the `claim-*` profiles to `VerifyEp1Elf.lean` with empty pins
   (E6). Add the `ep1-claim-elf-pins` CI job (section 7).
6. **S6: commit the CI-produced pins.** Commit the Route D pins and the `elf-digests.txt` lines that
   S5's job produces. This is a one-line-per-pin diff.
7. **S7: tiling2.** Add `OuterClaimTiling2Pinned{,Sound}` (E3), then repeat S5 and S6 for the two
   tiling2 profiles. In parallel: commit the hop 2 and hop 3 keys and add a
   `ShippedHopsBindPins` evaluator.
8. **S8: extraction corollary.** Add `ep1_claim_extract` and `ep1OuterClaims_packDigest8` in
   IxCCAiur. This step is independent of the pins.
9. **S9: retire the old route.** Retire the old pinned entries from the user-facing docs, and keep
   them pinned for one release.

## 6. Adversarial tests

### 6.1 Lean-level, on PRs (fixtures under `Tests/Ix/Ep1Claim/`)

- **The claim binds the outer claims:**
  - `ep1OuterClaims c ≠ ep1OuterClaims c'` for two committed claims that differ in one byte (a
    `decide`/`#guard` on the concrete values);
  - a claim with `axioms := some a` against the same claim with `none`;
  - a claim with `assumptions := some x`;
  - a claim with the validator byte flipped to `ERASED_LEAN_ASSUMED`.
- **Pins:**
  - mutating any of the four `Ep1Claim` constants in a copy makes `ep1-claim-pins` fail;
  - a keys file with an edited `aggregation-c` digest fails the gate. Add this as a negative-control
    mode, `ep1-claim-pins --keys tests/fixtures/keys-bad-aggrc.txt`, which must exit non-zero.
- **Parity:** `ep1StatementWith CertiFri.P3.blake3 = statementBytesForRaw` under Rust BLAKE3, run
  on about 50 random claim byte strings. This is a differential test of the Rust hash, not a proof
  premise.
- **Encoding:** a frame whose outer claims use the CompressWrap encoding of the same
  `(innerVk, stmt)` is not accepted by `ix verify` on the pinned 1-hop route. It is checked through
  the `ep1OuterClaims` path, which never reads claims.
- **Axiom fences:** `#guard_msgs` on `#print axioms` for every new theorem, allowing only the
  standard three.

### 6.2 ELF-level, in the CI job that builds the ELF (`Scripts/Ep1/NegativeControls.lean`, run after `VerifyEp1Elf`)

For each profile, with a real proof produced by the same job (or the release fixture):
1. **Accept:** the honest frame `(vk, ser claim, proof)` exits 0 with stdout `#1\n` (`Accept.lean`).
2. **Other claim:** the same proof with `ser claim'`, where `claim'` differs in the root address
   by one byte, is rejected.
3. **Assumptions dropped:** the same proof with the claim's `assumptions` or `axioms` field set to
   none is rejected. This proves the conditions are bound.
4. **Old-format frame** (middle field = outer claims bytes) is rejected.
5. **Wrong aggregation key:** a proof made under `aggregation-a`, if one is available from the
   nightly sweep, is rejected.
6. **Wrong outer key** (the existing `_rejects_wrong_vk`, run on the binary) is rejected.
7. **4-hop:** the proof is accepted with the correct claim and rejected with a claim made under
   hop pins with one flipped `vk_digest`. The ELF has no meta input, so the mutation is simulated
   by a claim that matches a mutated chain, and that claim fails.

Negative fixtures, meaning claims and keys files without proofs, go under
`tests/fixtures/ep1-claim/`. Proofs are CI artifacts, not committed, because they are about
400 KB each and tied to the keys.

## 7. Pins, regeneration cost and gates

### 7.1 Pin inventory

| Pin | Where | Regenerate with | Cost |
|---|---|---|---|
| Route D `target`, `envRoot`, `thmDigest`, `spec` (four new profiles) | `Scripts/VerifyEp1Elf.lean:53-110` | `lake build ix Ix.Cert.MultiStark.OuterClaimPinnedSound`, then `lean --run Scripts/VerifyEp1Elf.lean --profile claim-compact --derive-pins` | warm: a few minutes per profile. The closure compile is measured at 37 s and 10.8 GB peak RSS for a 44k-constant CertiFRI closure (`IxCC/docs/ep1-bridge.md:576`). Cold `.lake`: hours (this tree has no `.lake`) |
| ELF digests (four new lines) | `Scripts/Ep1/elf-digests.txt` | `lean --run Scripts/VerifyEp1Elf.lean --profile P --out … --check-digest`; this also builds `ixcc IxCCCorrect` and `tools/VerifyRouteD.lean` | about 50 min per profile on a 32-vCPU runner for the ELF step (`nightly.yml:247-252`); 180 min job timeout. Peak RAM not recorded anywhere: unknown |
| `Ep1Claim` key constants | `Ix/Cert/MultiStark/Ep1Claim.lean` | hand-edit from `tools/formal-aiur.keys`; `ep1-claim-pins` checks them | seconds |
| `Ep1Bridge/Shipped` | generic | none | none |
| Old 1-hop and tiling2 pins | unchanged | none (old modules not edited) | none |
| `pinnedCompact/BalancedVkDigest`, tiling2 VK digests | reused | none | none |

### 7.2 Cost estimate for this machine (24 cores, 47 GB, 30 GB cgroup cap)

- **ELF step.** About 50 minutes per profile on 32 vCPUs. With 24 cores, expect 50-70 minutes per
  profile; the IxCC compile is not known to scale linearly.
- **Full regeneration.** Four new profiles (compact, balanced, tiling2-compact, tiling2-balanced),
  plus the region variants if they are kept, run serially under the one-heavy-command rule. That
  is about 3.5-5 hours, plus `lake build ixcc IxCCCorrect`.
- **Peak RAM** of the ELF compile is unmeasured. The only figure in the tree is 10.8 GB for the
  theorem-closure `ix compile`. The ELF compile runs under `ulimit -s 262144`. Fitting under the
  30 GB cap is plausible but not established.
- **Route D pins only, without the ELF.** `--derive-pins` with a warm `.lake` takes roughly 10-20
  minutes for all four profiles, at about 11 GB peak. **That part fits under 30 minutes. The ELF
  digests do not.**
- **Conclusion.** Land without local ELF regeneration, in this order:
  1. S1-S4 are pure Lean, buildable by module (`lake build Ix.Cert.MultiStark.OuterClaimPinnedSound`).
  2. The old entries stay and stay pinned.
  3. The new Route D pins can be derived locally if the owner wishes (under 30 minutes, warm),
     or by CI.
  4. The ELF digests come from a new job, `ep1-claim-elf-pins`. It is a `workflow_dispatch` plus
     nightly matrix over `[claim-compact, claim-balanced, claim-tiling2-compact,
     claim-tiling2-balanced]` with the same runner class and a 180-minute timeout. Each run
     executes `--derive-pins`, then the ELF build, then the negative controls, and uploads
     `pins-<profile>.txt` and the ELF as artifacts. A maintainer commits the printed lines (S6).

### 7.3 Interim, after S1-S5 and before S6

**Closed:**
- `ix verify`, on the Lean verifier path (and on `--rust-verifier` if section 3.4 is adopted),
  binds the inner `aggregation-c` VK and the statement of the very claim it reports. It does this
  through the same pure function that the new ELF runs, with a Lean theorem (not Route D) about it.
- The four key constants are tied to `tools/formal-aiur.keys` on every PR.
- The CompressWrap disjunct is gone from the pinned route.

**Not closed:**
- The shipped standalone ELFs, old profiles, still verify only the outer key. For anyone who runs
  the ELF, H1 stays open, and binding still rests on `MakeEp1Frame`'s script checks.
- The new ELFs do not exist as pinned artifacts. `VerifyEp1Elf.lean` refuses their profiles until
  S6.
- Tiling2 binding stays conditional on `ShippedHopsBindPins` until S7's evaluator exists.
- In every phase, the meaning of "accept" stays conditional: it carries the ledger assumptions and
  the open obligations of section 4.3 (root-claim semantics and C1).

### 7.4 Gates (L22, L11): what must run on PRs

**PR, required, cheap:**
- `lake build` of `Ep1Claim`, `OuterClaimPinned{,Sound}`, `OuterClaimTiling2Pinned{,Sound}`, and
  `Ep1ClaimKeys` (the `#guard`). Add them to `ci.yml:1931`.
- `ep1-pinned-keys --keys … --profile compact --profile balanced`. Evaluating `outerKeyCheck`
  takes seconds to minutes; moving it from nightly to PRs fixes the key-check half of L22.
- `ep1-tiling2-pinned-keys` as a new lean_exe, without `--fixed` (L11).
- `ep1-claim-pins` and its negative-control mode.
- `VerifyEp1Elf.lean --derive-pins` for every profile, compared with the committed Route D pins.
  This needs no ELF and catches a pinned module or theorem edited without re-pinning. It fixes the
  pin half of L22.

**PR, path-filtered on** `Ix/Cert/MultiStark/Outer*Pinned*`, `Ix/Cert/MultiStark/Ep1Claim*`,
`Scripts/Ep1/**`, `Scripts/VerifyEp1Elf.lean` and `tools/formal-aiur.keys`:
- the `ep1-claim-elf-pins` job, as a required check, about 1 hour on 4 parallel runners.

**Nightly:**
- `nightly-ep1-elf` extended to all eight profiles. Tiling2 is not covered today (A5-ixcc-4).
- The ELF negative controls of section 6.2.
- Plain IxCC compiler changes move ELF bytes. They are caught here, not on PRs.

## 8. Claim policy

**What is inside "the claim holds".** The claim bytes are proven exactly. `Ix.Claim.ser`
(`Ix/Claim.lean:1015-1029`) writes the following, so a claim that carries axioms or assumptions
states them in the bytes the ELF binds:
- the variant tag;
- the validator byte, which encodes `bindingAssumed` and `literalClass` (`getPayload` :981-999);
- the context `spec`, `binding` and `axioms` (`putContext` :889-892);
- the payload: the root and the `assumptions` address (:944-957).

Changing any of them changes `ep1OuterClaims`.

**Caveat.** `axioms` and `assumptions` are addresses of trees. What they name is resolved
off-chain, and that resolution is presentation.

**Relying-party policy (outside the ELF).** `ClaimPolicy.refusal` (`Ix/Cli/ClaimPolicy.lean:305-338`)
is a pure function of the claim alone. It checks:
- the spec digest against the current `Ix.SpecDigest`;
- eval, catalog and other kinds;
- the default role table;
- `axioms`, `bindingAssumed` and assumptions.

`admit` (:804-846) adds table admission, which is IO, and `--require-theorem`. These decide which
claims a party cares about. They do not decide whether a proof is valid, and they need no proof
bytes. So:
- The ELF stays policy-free.
- Expose `refusal` as `ix claim policy FILE` (pure), so that an ELF user can apply the same
  default policy to the claim they feed in.
- Do not compile the policy into the ELF in v1. The spec digest and the default-table address
  change with releases, which would add a third re-pin trigger.
- If wanted later, add a `verifyEp1ClaimDefaultPolicy` variant. It would do a fixed-offset header
  check: variant `checkEnv`, validator `ERASED_LEAN`, `axioms = none`, `assumptions = none`, spec
  and binding equal to the pinned constants. It needs a gate tying those constants to
  `Ix.SpecDigest.specDigest` and `defaultTableAddress`.

**Presentation only:** display names, the axiom-name classification, catalog member listing, and
`--require-theorem` name lookup.

## 9. Open questions and risks

1. **Biggest risk: the composition gap (section 4.2).** No theorem connects the concrete
   `outerAcceptsStrict`/ELF verifier to the abstract outer spec of the extraction capstones, and
   the capstones end at leaf semantics.
   - After this change, the ELF theorem honestly says: "a 124-bit-sound outer proof for the outer
     claims that bind (pinned `aggregation-c` key, statement of these claim bytes)."
   - "The claim holds" stays a conditional corollary. It depends on `ChildKnowledgeAfter`, the ROM,
     `InnerAggrKeyBound`, the IxVM-C facts, and root-claim semantics (C1).
   - Docs and notices must not cite the ELF as proving the claim. The L10-style citation of
     `outerVerify_sound` has to go.
2. **Re-pin cascade.** Every `ixvm-c` or `aggregation-c` rebuild now invalidates four ELF digests,
   each costing an hour of CI. The PR path filter on `tools/formal-aiur.keys` makes this visible.
   Expect friction during circuit churn.
3. **Unmeasured peak RAM of the ELF compile** relative to the 30 GB cap. Record `/usr/bin/time -v`
   in the CI job.
4. **Grounded-compile risk for `ep1Tiling2OuterClaims32`.** The closure-free rewrite and its `_eq`
   proof are the riskiest Lean work in the tiling2 part.
5. **`--rust-verifier`.** If it keeps its early return, the claim binding there rests on Rust.
   Decide between refusing it and running the Lean claim recomputation (section 3.4).
6. **`InnerAggrKeyBound` for `aggregation-c`** has no evaluator yet. Someone must write one before
   S8 is meaningful.
7. **4-hop trust (L9)** remains in the uncommitted hop 2 and hop 3 key bytes and the terminal fixed
   traces until S7's evaluator lands.
8. **Open: shipped-hop spec definition.** Does `ShippedNarrowHop.toCompressWrapNarrowHop` take its
   outer profile from `outerProfileStrict false "compact"`? This decides whether section 4.2 is a
   rewrite or a new refinement.
