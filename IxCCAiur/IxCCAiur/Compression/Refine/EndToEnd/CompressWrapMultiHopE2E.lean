import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendMultiHopE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import Ix.Cert.MultiStarkRefinement.WireDeserialize
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBaseTight
import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.TightBoundBits
import CryptixProofs.CertiFRI.P3.BitsDischarge

/-!
# Shipped `"ix/compress-wrap/v1\0"` Statement-Root Multi-Hop `LeanTiling2V1` 3-Stage & 4-Stage E2E (`Refine.EndToEnd.CompressWrapMultiHopE2E`)

Closes the shipped multi-hop (`hops ≥ 2`, `4`-hop, and `MAX_AIUR_HOPS = 8`) statement-root
chaining layer for `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`)
and `MultiStark.StarkShrinkNarrow.FixedHopKey.program` (`FixedHop::verify_root`) over **ONE shared
lazily sampled `ByteAns` random oracle**, with ZERO `OuterTiling2{Single,Mixed}MirrorBridge`
hypotheses!

## Architecture & Plug-In Design
1. **Section 1 — Canonical `"ix/compress-wrap/v1\0"` Statement-Root Mirror, `OuterCompact` Parity
   Bridges, Concrete `NarrowCW`/`NarrowFixedHop` Providers, & Deterministic `k`-Hop Chaining (`18` public theorems):**
   - `zeroDigest8`, `compressWrapStmtDigest`, `CompressWrapMirrorLenient` (deduplicated alias of
     `Refine.Outer.CompressWrapMirrorLenient`), `CompressWrapMirrorByDigests`, and
     `compressWrapMirrorLenient_iff_byDigests` (exact equivalence between
     `StarkWire.computeStatementDigest` and `packDigest8V05 ∘ AddressV05.blake3Pure` on
     `"ix/compress-wrap/v1\0" || kd || cd` + `RecursionEntryMirrorLenient`).
   - `compressWrapStatementArgs_map_fp`: exact word-for-word parity between shipped
     `Ix.Cert.MultiStark.OuterCompact.compressWrapStatementArgs` and
     `[digestValue zeroDigest8, digestValue (compressWrapStmtDigest vkDig cb)]`.
   - `StatementRootMirrorProvider` (plus `.ofByDigests`) AND concrete shipped instances
     `StatementRootMirrorProvider.ofNarrowCW` (from `Refine.Outer.NarrowCW.Matches`),
     `StatementRootMirrorProvider.ofNarrowFixedHop` / `ofNarrowFixedHop_rec` (from
     `Refine.Outer.NarrowFixedHop.Matches`): wiring BOTH shipped `CompressWrap::verify_root` and
     `FixedHop::verify_root` (even mixing them inside the same multi-hop chain!) under both Option C
     (`SingleCircuit`) and Option B (`MixedCompact`) via
     `outerTiling2{Single,Mixed}SourceObsHolds_to_compressWrap_lenient`.
   - `outerHopPinClaimsBytes`, `chainHopStatementsChecked_step_eq`,
     `chainHopStatementsChecked_ofFn_eq`, `tiling2ExpectedArgs_ofFn_eq`,
     `compressWrapMultiHopMirror_chain_lenient`, `compressWrapMultiHopMirror_chain_of_hopPins`,
     `compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64`, and
     `compressWrapMultiHopMirror_chain_innerRoot`: deterministic `k`-hop unchaining directly aligned
     with `OuterCompact.chainHopStatementsChecked` and `OuterCompact.tiling2ExpectedArgs` down to
     inner `IXAGGR2` `(innerVk, innerClaims)` up to a concrete 256-bit BLAKE3 collision.
2. **Section 2 — Constructive Statement-Root Per-Hop Packages & Concrete Shipped Hops (`7` public theorems):**
   - `CompressWrapSingleTransparentHop`, `CompressWrapMixedStrictTransparentHop`,
     `CompressWrapSingleZkPinnedVkHop`, `CompressWrapMixedStrictZkPinnedVkHop`, and unified
     `CompressWrapNarrowHop` supporting heterogeneous per-hop entrypoints
     (`CompressWrap::verify_root` + `FixedHop::verify_root`) AND heterogeneous per-hop modes
     (transparent & pinned-VK `--stark-zk`, Option B strict & Option C).
   - `ShippedOuterProgram` (`narrowCW` | `narrowFixedHop`) and `ShippedCompressWrapHop`
     (carrying ZERO abstract `StatementRootMirrorProvider`, wired directly from `NarrowCW.Matches`
     and `NarrowFixedHop.Matches` via `ShippedOuterProgram.provider` and `ShippedCompressWrapHop.toBound`).
3. **Section 3 — Inner-Agnostic 3-Stage & 4-Stage Shared-Oracle Master Combinators (`6` public
   theorems):**
   - 3-stage: `compressWrap_threeStage_multihop_{transparent,heterogeneous,zk}_pcd_compose`
     (`124 + 123 → 123 / 122` bits transparent; `123.7 + 123 → 123 / 122` bits heterogeneous &
     pure pinned-VK ZK with zero `WO`).
   - 4-stage: `compressWrap_fourStage_multihop_{transparent,heterogeneous,zk}_pcd_compose`
     (`124 + 124 + 123 → 123 / 122` bits transparent with zero bit loss;
     `124 + 123.7 + 123 → 123 / 121` bits heterogeneous & pure pinned-VK ZK with zero `WO`).
4. **Section 4 — Complete 3-Stage `CompressWrap`/`FixedHop` Multi-Hop E2E Matrix (`74` capstones):**
   `4` production root shapes (`catalog`, `dynamicLink`, `linkedCheckEnv`, `sharded_topoOrdered`)
   × `2` production aggregators (`handwritten_aggr`, `fixed_ixvm_aggr`) × `3` hop depths
   (`multihop`, `4hop` `compactFourHops = 4`, `8hop` `maxAiurHops = 8`) × `3` chain modes
   (`transparent`, `zk_pinnedVk`, `heterogeneous`), plus concrete `ShippedCompressWrapHop`
   (`NarrowCW`/`NarrowFixedHop`, ZERO abstract provider) `multihop` & `8hop` capstones.
5. **Section 5 — Complete 4-Stage `Frontend → IxonLite → Compiled IxVM → Aggregation → CompressWrap`
   Multi-Hop E2E Matrix (`79` capstones):**
   Exact same `4 × 2 × 3 × 3 = 72` symmetric matrix lifted end-to-end from `verifyElabIxonLitePure`,
   plus `7` concrete `ShippedCompressWrapHop` (`NarrowCW`/`NarrowFixedHop`, ZERO abstract provider)
   multi-hop & `8hop` capstones across `linkedCheckEnv` and `sharded_topoOrdered` (`handwritten_aggr`
   and `fixed_ixvm_aggr`, heterogeneous & transparent 122-bit).
6. **Section 6 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
   `185` 1-to-1 locks strictly within `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompressWrapMultiHopE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields16B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion
   compiled_frontend_elab_ixon_lite_certified_bits_124_withCap)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer (RecursionEntryMirrorLenient knownClaims_of_lenient)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E

universe u

/-! ## Section 1: Statement-Root Mirror, `OuterCompact` Parity Bridges, & Deterministic `"ix/compress-wrap/v1\0"` Multi-Hop Chaining -/

section StatementRootChaining

/-- Zero 8-word digest (`[0; 8]`), the reserved public prefix of `CompressWrap::verify_root` and
`FixedHop::verify_root`. -/
def zeroDigest8 : Digest8 := fun _ => 0

/-- Packed `"ix/compress-wrap/v1\0"` statement-root digest for a 32-byte inner VK digest `vkDig`
and known inner claims bytes `cb`. -/
def compressWrapStmtDigest (vkDig cb : ByteArray) : Digest8 :=
  packDigest8V05 (_root_.AddressV05.blake3Pure
    (compressWrapStatementDomain ++ vkDig ++ (_root_.AddressV05.blake3Pure cb).hash))

/-- Exact byte equality between `OuterCompact.compressWrapStatementDomain` and
`Ix.Cert.AiurCompression.compressWrapDomain`. -/
theorem compressWrapStatementDomain_toList :
    compressWrapStatementDomain.data.toList = Ix.Cert.AiurCompression.compressWrapDomain := by
  decide

/-- Exact 20-byte length of `OuterCompact.compressWrapStatementDomain`. -/
theorem compressWrapStatementDomain_size : compressWrapStatementDomain.size = 20 := by
  decide

private theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp only [ByteArray.data_append, Array.toList_append]

private theorem blake3Pure_hash_toList (x : ByteArray) :
    (_root_.AddressV05.blake3Pure x).hash.data.toList = (Blake3.Pure.digest x.data.toList).toList := by
  change (Blake3.Pure.digest x.data.toList).toArray.toList = _
  exact Vector.toList_toArray

private theorem digest8OfWords_eq_digest32WordsToList (w : StarkWire.Digest32Words) (i : Fin 8) :
    digest8OfWords w i = (((CompressWrapSpec.digest32WordsToList w).getD i.val 0 : Nat) : Fp) := by
  fin_cases i <;> rfl

private theorem packBytes32ToU32Words_eq_packDigest8 (d : List UInt8) (i : Fin 8) :
    (((Ix.Cert.AiurCompression.packBytes32ToU32Words d).getD i.val 0 : Nat) : Fp) =
      packDigest8V05 ⟨⟨d.toArray⟩⟩ i := by
  have hget : ∀ k, (d.toArray.getD k 0) = d.getD k 0 := by
    intro k
    by_cases hk : k < d.length
    · simp [Array.getD, List.getD, hk]
    · simp [Array.getD, List.getD, hk]
  fin_cases i <;>
    simp only [Ix.Cert.AiurCompression.packBytes32ToU32Words, Ix.Cert.AiurCompression.u32leOf4,
      packDigest8V05, List.range, List.range.loop, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hget]

/-- **Exact bridge from `StarkWire.computeStatementDigest` to `packDigest8V05 ∘ AddressV05.blake3Pure`:**
for any key bytes `kb` and claims bytes `cb` under `2 ^ 64` bytes, packing the pure mirror's
`computeStatementDigest` agrees coordinate-for-coordinate with
`packDigest8V05 (AddressV05.blake3Pure (compressWrapStatementDomain ++ (AddressV05.blake3Pure kb).hash ++ (AddressV05.blake3Pure cb).hash))`. -/
theorem digest8OfWords_computeStatementDigest_eq
    (kb cb : ByteArray) (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64) :
    digest8OfWords
      (StarkWire.computeStatementDigest
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList)) =
      packDigest8V05 (_root_.AddressV05.blake3Pure
        (compressWrapStatementDomain ++ (_root_.AddressV05.blake3Pure kb).hash ++
          (_root_.AddressV05.blake3Pure cb).hash)) := by
  have hvK : CompressWrapSpec.ValidBytes (WireBridge.ofBytes kb.data.toList) := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]
    exact CompressWrapSpec.validBytes_ofUInt8List _
  have hvC : CompressWrapSpec.ValidBytes (WireBridge.ofBytes cb.data.toList) := by
    rw [WireBridge.ofBytes_eq_ofUInt8List]
    exact CompressWrapSpec.validBytes_ofUInt8List _
  have hlK : StarkWire.byteListLen (WireBridge.ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [WireBridge.byteListLen_ofBytes, Array.length_toList]; change kb.size ≤ _; omega
  have hlC : StarkWire.byteListLen (WireBridge.ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [WireBridge.byteListLen_ofBytes, Array.length_toList]; change cb.size ≤ _; omega
  have hpure := (CompressWrapSpec.computeStatementDigest_eq_pure hvK hvC hlK hlC).1
  have htoK : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes kb.data.toList) =
      kb.data.toList := by
    rw [WireBridge.ofBytes_eq_ofUInt8List, CompressWrapSpec.byteListToUInt8List_ofUInt8List]
  have htoC : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) =
      cb.data.toList := by
    rw [WireBridge.ofBytes_eq_ofUInt8List, CompressWrapSpec.byteListToUInt8List_ofUInt8List]
  rw [htoK, htoC] at hpure
  have hpre :
      (compressWrapStatementDomain ++ (_root_.AddressV05.blake3Pure kb).hash ++
        (_root_.AddressV05.blake3Pure cb).hash).data.toList =
      Ix.Cert.AiurCompression.compressWrapPreimage
        (Blake3.Pure.digest kb.data.toList).toList
        (Blake3.Pure.digest cb.data.toList).toList := by
    rw [byteArray_append_toList, byteArray_append_toList, compressWrapStatementDomain_toList,
      blake3Pure_hash_toList, blake3Pure_hash_toList]
    rfl
  funext i
  rw [digest8OfWords_eq_digest32WordsToList, hpure]
  unfold Ix.Cert.AiurCompression.rootStatementWords Ix.Cert.AiurCompression.rootStatementDigest
    Ix.Cert.AiurCompression.compressWrapStatementDigest
  rw [packBytes32ToU32Words_eq_packDigest8]
  have hvec :
      (⟨⟨(Blake3.Pure.digest (Ix.Cert.AiurCompression.compressWrapPreimage
          (Blake3.Pure.digest kb.data.toList).toList
          (Blake3.Pure.digest cb.data.toList).toList)).toList.toArray⟩⟩ : _root_.AddressV05) =
      _root_.AddressV05.blake3Pure
        (compressWrapStatementDomain ++ (_root_.AddressV05.blake3Pure kb).hash ++
          (_root_.AddressV05.blake3Pure cb).hash) := by
    show (⟨⟨(Blake3.Pure.digest _).toList.toArray⟩⟩ : _root_.AddressV05) =
      ⟨⟨(Blake3.Pure.digest _).toArray⟩⟩
    rw [hpre, Vector.toArray_toList]
  rw [hvec]

/-- **Canonical `"ix/compress-wrap/v1\0"` statement-root lenient mirror (`CompressWrapMirrorLenient`):**
Exact shared predicate for `CompressWrap::verify_root` and `FixedHop::verify_root` (deduplicated
alias for `Refine.Outer.CompressWrapMirrorLenient`):
- `reserved` is all-zero (`∀ i, reserved i = 0`), and
- concrete key and claims bytes `(kb, cb)` (each `< 2 ^ 64`) hash under `StarkWire.computeStatementDigest`
  to `stmtDig`, pass `readSystem` and `readClaimsLax`, and whenever `cb.size < 2 ^ 35` admit a proof
  `pb` accepted by `verifyMultiStarkProofPureF`. -/
abbrev CompressWrapMirrorLenient : Digest8 → Digest8 → Prop :=
  Refine.Outer.CompressWrapMirrorLenient

abbrev CompressWrapMirrorF : Nat → Digest8 → Digest8 → Prop :=
  Refine.Outer.CompressWrapMirrorF

abbrev CompressWrapStatementSecondPreimage : ByteArray → ByteArray → Prop :=
  Refine.Outer.CompressWrapStatementSecondPreimage

/-- **Equivalent 32-byte digest / `RecursionEntryMirrorLenient` formulation of
`CompressWrapMirrorLenient`:** factors the `"ix/compress-wrap/v1\0"` preimage hash explicitly from
the inner `RecursionEntryMirrorLenient`. -/
def CompressWrapMirrorByDigests (reserved stmtDig : Digest8) : Prop :=
  (∀ i : Fin 8, reserved i = 0) ∧
  ∃ (kd cd : ByteArray),
    kd.size = 32 ∧ cd.size = 32 ∧
    packDigest8V05 (_root_.AddressV05.blake3Pure (compressWrapStatementDomain ++ kd ++ cd)) = stmtDig ∧
    RecursionEntryMirrorLenient (packDigest8V05 ⟨kd⟩) (packDigest8V05 ⟨cd⟩)

/-- **Exact equivalence between `CompressWrapMirrorLenient` and `CompressWrapMirrorByDigests`:**
enables 1-line plug-in of both direct `computeStatementDigest` refinements (e.g.
`CompressWrap::verify_root`) and `RecursionEntryMirrorLenient`-factored refinements (e.g.
`FixedHop::verify_root`). -/
theorem compressWrapMirrorLenient_iff_byDigests {reserved stmtDig : Digest8} :
    CompressWrapMirrorLenient reserved stmtDig ↔
      CompressWrapMirrorByDigests reserved stmtDig := by
  constructor
  · rintro ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩
    refine ⟨hres, (_root_.AddressV05.blake3Pure kb).hash, (_root_.AddressV05.blake3Pure cb).hash,
      addressV05_blake3Pure_size kb, addressV05_blake3Pure_size cb, ?_, ?_⟩
    · rw [← digest8OfWords_computeStatementDigest_eq kb cb hkb hcb]
      exact hstmt
    · refine ⟨kb, cb, sd, cd, hkb, hcb, hsd, rfl, ?_, hcd, rfl, ?_, hsys, hcl, hcr, hacc⟩
      · rw [← hsd]; exact (WireBridge.packDigest8_blake3Pure_eq kb hkb).symm
      · rw [← hcd]; exact (WireBridge.packDigest8_blake3Pure_eq cb hcb).symm
  · rintro ⟨hres, kd, cdB, hkd, hcdB, hstmt, kb, cb, sd, cd, hkb, hcb, hsd, hka, -, hcd, hcbB, -,
      hsys, hcl, hcr, hacc⟩
    have hkd_eq : (_root_.AddressV05.blake3Pure kb).hash = kd := by
      have ha : _root_.AddressV05.blake3Pure kb = ⟨kd⟩ :=
        packDigest8V05_inj (addressV05_blake3Pure_size kb) hkd hka
      exact congrArg _root_.AddressV05.hash ha
    have hcd_eq : (_root_.AddressV05.blake3Pure cb).hash = cdB := by
      have hb : _root_.AddressV05.blake3Pure cb = ⟨cdB⟩ :=
        packDigest8V05_inj (addressV05_blake3Pure_size cb) hcdB hcbB
      exact congrArg _root_.AddressV05.hash hb
    refine ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, ?_, hsys, hcl, hcr, hacc⟩
    rw [digest8OfWords_computeStatementDigest_eq kb cb hkb hcb, hkd_eq, hcd_eq]
    exact hstmt

/-- **Exact word-for-word parity with shipped `OuterCompact.compressWrapStatementArgs`:**
mapping the 16 public Goldilocks arguments of `compressWrapStatementArgs vkDig (Cryptix.CertiFRI.P3.blake3 cb)`
into `Fp` equals `List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest vkDig cb)`. -/
theorem compressWrapStatementArgs_map_fp (vkDig cb : ByteArray) :
    (compressWrapStatementArgs vkDig (Cryptix.CertiFRI.P3.blake3 cb)).map (fun w : Nat => (w : Fp)) =
      List.ofFn zeroDigest8 ++ List.ofFn (compressWrapStmtDigest vkDig cb) := by
  unfold compressWrapStatementArgs compressWrapStmtDigest
  dsimp only
  rw [certifri_blake3_eq_address_blake3Pure cb, certifri_blake3_eq_address_blake3Pure]
  rw [List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp [zeroDigest8, List.ofFn_succ, List.ofFn_zero]
  · set pre := compressWrapStatementDomain ++ vkDig ++ (_root_.AddressV05.blake3Pure cb).hash
    have hword : ∀ i : Fin 8,
        (((digestWords (_root_.AddressV05.blake3Pure pre).hash).getD i.val 0 : Nat) : Fp) =
          packDigest8V05 (_root_.AddressV05.blake3Pure pre) i := by
      have hbang : ∀ (a : Array UInt8) (k : Nat), a[k]! = a.getD k 0 := by
        intro a k
        by_cases hk : k < a.size
        · simp [Array.getD, hk]
        · simp [Array.getD, hk]; rfl
      intro i
      fin_cases i <;>
        simp only [digestWords, packDigest8V05, ByteArray.get!, hbang, List.range, List.range.loop,
          List.map, List.foldr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] <;>
        push_cast <;> ring
    have hlen : (digestWords (_root_.AddressV05.blake3Pure pre).hash).length = 8 := by
      simp [digestWords]
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    have hk8 : k < 8 := by simpa [hlen] using hk1
    have hget := hword ⟨k, hk8⟩
    simp only [List.getElem_map, List.getElem_ofFn]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk8)] using hget

/-- **Single-hop `"ix/compress-wrap/v1\0"` known-target unchaining (`compressWrapMirror_knownTarget`):**
Given `CompressWrapMirrorLenient reserved (compressWrapStmtDigest vkDig₀ cb₀)` with `vkDig₀.size = 32`
and `cb₀.size < 2 ^ 35`:
- **Either** concrete `(kb, pb)` pass `verifyMultiStarkProofPureF` on `cb₀` with exact 32-byte VK
  digest `(AddressV05.blake3Pure kb).hash = vkDig₀`,
- **Or** there exists a target-scoped 256-bit BLAKE3 second-preimage collision
  `CompressWrapStatementSecondPreimage vkDig₀ cb₀` (either against the 84-byte
  `"ix/compress-wrap/v1\0"` statement preimage or against `cb₀`). -/
theorem compressWrapMirror_knownTarget {reserved : Digest8} {vkDig₀ cb₀ : ByteArray}
    (hvk32 : vkDig₀.size = 32) (hcb₀ : cb₀.size < 2 ^ 35)
    (hMir : CompressWrapMirrorLenient reserved (compressWrapStmtDigest vkDig₀ cb₀)) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      (_root_.AddressV05.blake3Pure kb).hash = vkDig₀ ∧
      digest8OfWords sd = packDigest8V05 ⟨vkDig₀⟩ ∧
      digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    CompressWrapStatementSecondPreimage vkDig₀ cb₀ := by
  obtain ⟨-, kd, cdB, hkd32, hcd32, hstmt, hRec⟩ :=
    compressWrapMirrorLenient_iff_byDigests.mp hMir
  let p' := compressWrapStatementDomain ++ kd ++ cdB
  let p₀ := compressWrapStatementDomain ++ vkDig₀ ++ (_root_.AddressV05.blake3Pure cb₀).hash
  have hpHash : _root_.AddressV05.blake3Pure p' = _root_.AddressV05.blake3Pure p₀ :=
    packDigest8V05_inj (addressV05_blake3Pure_size p') (addressV05_blake3Pure_size p₀) hstmt
  by_cases hpEq : p' = p₀
  · have hlist :
        Ix.Cert.AiurCompression.compressWrapPreimage kd.data.toList cdB.data.toList =
        Ix.Cert.AiurCompression.compressWrapPreimage vkDig₀.data.toList
          (_root_.AddressV05.blake3Pure cb₀).hash.data.toList := by
      have h := congrArg (fun b : ByteArray => b.data.toList) hpEq
      simpa only [p', p₀, byteArray_append_toList, compressWrapStatementDomain_toList,
        Ix.Cert.AiurCompression.compressWrapPreimage] using h
    have hkdLen : kd.data.toList.length = 32 := by rw [Array.length_toList]; exact hkd32
    have hvkLen : vkDig₀.data.toList.length = 32 := by rw [Array.length_toList]; exact hvk32
    obtain ⟨hkList, hcList⟩ :=
      Ix.Cert.AiurCompression.compressWrapPreimage_injective hkdLen hvkLen hlist
    have hkdEq : kd = vkDig₀ := by
      cases kd with | mk a => cases vkDig₀ with | mk b =>
      congr 1; exact Array.toList_inj.mp hkList
    have hcdEq : cdB = (_root_.AddressV05.blake3Pure cb₀).hash := by
      cases cdB with | mk a => cases h : _root_.AddressV05.blake3Pure cb₀ with | mk b =>
      cases b with | mk bdata =>
      simp only [h] at hcList
      congr 1; exact Array.toList_inj.mp hcList
    rw [hkdEq, hcdEq] at hRec
    rcases knownClaims_of_lenient hRec cb₀ hcb₀ rfl with
      ⟨kb, pb, fuel, sd, cd, hkb64, hka, hsda, hcdb, hPureF⟩ | ⟨cb', hne, hcol⟩
    · have hkbDig : (_root_.AddressV05.blake3Pure kb).hash = vkDig₀ :=
        congrArg _root_.AddressV05.hash
          (packDigest8V05_inj (addressV05_blake3Pure_size kb) hvk32 hka)
      exact Or.inl ⟨kb, pb, fuel, sd, cd, hkb64, hkbDig, hsda, hcdb, hPureF⟩
    · exact Or.inr (Or.inr ⟨cb', hne, hcol⟩)
  · exact Or.inr (Or.inl ⟨p', hpEq, hpHash⟩)

/-- **Fuel-preserving single-hop `"ix/compress-wrap/v1\0"` known-target unchaining:**
given `CompressWrapMirrorF fuel reserved (compressWrapStmtDigest vkDig₀ cb₀)` at concrete sampler
fuel `fuel`, preserves that concrete `fuel` or exhibits a target-scoped 256-bit BLAKE3
second-preimage collision `CompressWrapStatementSecondPreimage vkDig₀ cb₀`. -/
theorem compressWrapMirrorF_knownTarget {fuel : Nat} {reserved : Digest8} {vkDig₀ cb₀ : ByteArray}
    (hvk32 : vkDig₀.size = 32) (hcb₀ : cb₀.size < 2 ^ 35)
    (hMir : CompressWrapMirrorF fuel reserved (compressWrapStmtDigest vkDig₀ cb₀)) :
    (∃ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      (_root_.AddressV05.blake3Pure kb).hash = vkDig₀ ∧
      digest8OfWords sd = packDigest8V05 ⟨vkDig₀⟩ ∧
      digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    CompressWrapStatementSecondPreimage vkDig₀ cb₀ :=
  Refine.Outer.compressWrapMirrorF_knownStatement hMir vkDig₀ hvk32 cb₀ hcb₀ rfl

/-- **Polymorphic Statement-Root Mirror Provider (`StatementRootMirrorProvider`):**
Any prepared `Aiur.Modules.Program Fp`, entrypoint `extName`, and retained function list `retained`
whose observed executions on `[digestValue reserved, digestValue stmtDig]` under
`FieldArgsBoundedOn (· ∈ retained) calls (2 ^ 39)` constructively discharge
`CompressWrapMirrorLenient reserved stmtDig`.

Plugs straight into BOTH `MultiStark.StarkShrinkNarrow.compressWrapProgram`
(`CompressWrap::verify_root`) AND `MultiStark.StarkShrinkNarrow.FixedHopKey.program`
(`FixedHop::verify_root`)! -/
structure StatementRootMirrorProvider (prog : Aiur.Modules.Program Fp)
    (prep : Aiur.Modules.Prepared prog) (extName : String) (retained : List String) : Prop where
  refines :
    ∀ {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp}
      {calls : List (Call Fp)},
      prep.ObsFn extName
        [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
        value heap calls →
      FieldArgsBoundedOn (· ∈ retained) calls (2 ^ 39) →
      CompressWrapMirrorLenient reserved stmtDig

/-- Smart constructor plugging any `CompressWrapMirrorByDigests`-style refinement directly into
`StatementRootMirrorProvider`. -/
theorem StatementRootMirrorProvider.ofByDigests {prog : Aiur.Modules.Program Fp}
    {prep : Aiur.Modules.Prepared prog} {extName : String} {retained : List String}
    (h : ∀ {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp}
      {calls : List (Call Fp)},
      prep.ObsFn extName
        [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
        value heap calls →
      FieldArgsBoundedOn (· ∈ retained) calls (2 ^ 39) →
      CompressWrapMirrorByDigests reserved stmtDig) :
    StatementRootMirrorProvider prog prep extName retained :=
  ⟨fun ob hb => compressWrapMirrorLenient_iff_byDigests.mpr (h ob hb)⟩

private theorem fieldArgsAt_refine_eq_ss (name : String) (j : Nat) (cs : List (Call Fp)) :
    Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
  unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
  congr 1; funext c
  split_ifs
  · cases c.args[j]? with
    | none => rfl
    | some v => cases v <;> rfl
  · rfl

/-- **Concrete `StatementRootMirrorProvider` for shipped `MultiStark.StarkShrinkNarrow.compressWrapProgram`**
(`CompressWrap::verify_root`), wired directly from `Refine.Outer.NarrowCW.Matches` via
`Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient`. -/
theorem StatementRootMirrorProvider.ofNarrowCW
    {prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (hm : Refine.Outer.NarrowCW.Matches prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry) :
    StatementRootMirrorProvider _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry retainedNamesRec :=
  ⟨fun ob hb => Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient hm hres ob hb⟩

/-- **Concrete `StatementRootMirrorProvider` for shipped
`MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`** (`FixedHop::verify_root`,
arbitrary `predKey.size < 2 ^ 64`), wired directly from `Refine.Outer.NarrowFixedHop.Matches`
via `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` and
`Refine.Outer.FixedHopRootMirrorLenient.to_compressWrapStmt`. -/
theorem StatementRootMirrorProvider.ofNarrowFixedHop {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    {prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) :
    StatementRootMirrorProvider (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry Refine.retainedNames := by
  refine ⟨fun {reserved stmtDig value heap calls} ob hb => ?_⟩
  have hbRet : Refine.FieldArgsBounded calls Refine.callBound := by
    intro name hn j
    rw [fieldArgsAt_refine_eq_ss]
    exact hb name hn j
  obtain ⟨hresZero, kb, cb, sd, cd, -, rest⟩ :=
    (Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient hsz hm hres ob hbRet).to_compressWrapStmt
  exact ⟨fun i => congrFun hresZero i, kb, cb, sd, cd, rest⟩

/-- Convenience overload of `StatementRootMirrorProvider.ofNarrowFixedHop` accepting the full
`retainedNamesRec` bound (`Refine.retainedNames ⊆ retainedNamesRec`). -/
theorem StatementRootMirrorProvider.ofNarrowFixedHop_rec {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    {prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) :
    StatementRootMirrorProvider (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry retainedNamesRec := by
  refine ⟨fun ob hb => ?_⟩
  exact (StatementRootMirrorProvider.ofNarrowFixedHop hsz hm hres).refines ob
    (fun name hn j => hb name (by have := (List.mem_filter.mp hn).2; simpa using this) j)

/-- **Constructive statement-root outer preamble mirror statement
(`OuterTiling2CompressWrapMirrorLenientHolds`):**
For every `(reserved, stmtDig)` and every `Tiling2RootSpec` of `base` targeting `extName` on
`[digestValue reserved, digestValue stmtDig]` whose narrow-sharded claim rows match
`batchClaimsFp pre`, the full `"ix/compress-wrap/v1\0"` lenient mirror
`CompressWrapMirrorLenient reserved stmtDig` holds constructively. -/
def OuterTiling2CompressWrapMirrorLenientHolds (extName : String) (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (reserved stmtDig : Digest8) (R : Tiling2RootSpec base),
    R.name = extName →
    R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    CompressWrapMirrorLenient reserved stmtDig

/-- **Constructive bridge-free Option C (`SingleCircuit`) statement-root mirror discharge:**
discharges `OuterTiling2CompressWrapMirrorLenientHolds extName LO.base pre` directly from
`OuterTiling2SingleSourceObsHolds LO pre`, `modules_obsFn_of_tiling2Single`, and any
`StatementRootMirrorProvider` (ZERO `OuterTiling2SingleMirrorBridge`!). -/
theorem outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
    {prog : Aiur.Modules.Program Fp} (prep : Aiur.Modules.Prepared prog)
    {extName : String} {retained : List String}
    (prov : StatementRootMirrorProvider prog prep extName retained)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel) (hres : sel.resolved.name = extName)
    (hret : tiling2RetainedOkB retained LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceObsHolds LO pre) :
    OuterTiling2CompressWrapMirrorLenientHolds extName LO.base pre := by
  intro reserved stmtDig R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Single prep LO hsrc hholds hfind R (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact prov.refines hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Constructive bridge-free Option B (`MixedCompact`) statement-root mirror discharge:**
discharges `OuterTiling2CompressWrapMirrorLenientHolds extName LO.base pre` directly from
`OuterTiling2MixedSourceObsHolds LO pre`, `modules_obsFn_of_tiling2Mixed`, and any
`StatementRootMirrorProvider` (ZERO `OuterTiling2MixedMirrorBridge`!). -/
theorem outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
    {prog : Aiur.Modules.Program Fp} (prep : Aiur.Modules.Prepared prog)
    {extName : String} {retained : List String}
    (prov : StatementRootMirrorProvider prog prep extName retained)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection prog prep.environment.assembly.instances}
    (hfind : prep.find? extName = some sel) (hres : sel.resolved.name = extName)
    (hret : tiling2RetainedOkB retained LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceObsHolds LO pre) :
    OuterTiling2CompressWrapMirrorLenientHolds extName LO.base pre := by
  intro reserved stmtDig R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Mixed prep LO hsrc hholds hfind R (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact prov.refines hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Multi-hop constructive `"ix/compress-wrap/v1\0"` statement-root mirror predicate:**
every hop `i : Fin k` (independently choosing `CompressWrap::verify_root` or
`FixedHop::verify_root` via `extNames i`) satisfies
`OuterTiling2CompressWrapMirrorLenientHolds (extNames i) (bases i) (pres i)` with ZERO external
`MirrorBridge` hypothesis. -/
def CompressWrapMultiHopMirrorHolds {k : ℕ}
    (extNames : Fin k → String)
    (bases : Fin k → Tiling2ExportBase)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, OuterTiling2CompressWrapMirrorLenientHolds (extNames i) (bases i) (pres i)

/-- **Fuel-parameterized statement-root outer preamble mirror statement
(`OuterTiling2CompressWrapMirrorFHolds`):**
same as `OuterTiling2CompressWrapMirrorLenientHolds`, preserving the concrete accepting execution's
sampler fuel `fuel`. -/
def OuterTiling2CompressWrapMirrorFHolds (fuel : Nat) (extName : String) (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (reserved stmtDig : Digest8) (R : Tiling2RootSpec base),
    R.name = extName →
    R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    CompressWrapMirrorF fuel reserved stmtDig

/-- **Multi-hop fuel-parameterized `"ix/compress-wrap/v1\0"` statement-root mirror predicate:**
every hop `i : Fin k` satisfies `OuterTiling2CompressWrapMirrorFHolds (fuels i) (extNames i) (bases i) (pres i)`
at its concrete accepting execution's sampler fuel `fuels i`. -/
def CompressWrapMultiHopMirrorFHolds {k : ℕ}
    (fuels : Fin k → Nat)
    (extNames : Fin k → String)
    (bases : Fin k → Tiling2ExportBase)
    (pres : Fin k → BatchPreamble Goldilocks Digest) : Prop :=
  ∀ i : Fin k, OuterTiling2CompressWrapMirrorFHolds (fuels i) (extNames i) (bases i) (pres i)

/-- Single-hop claims-byte reconstruction matching `OuterCompact.chainHopStatementsChecked`
(`crates/stark-shrinker/src/aiur_shrinker.rs::chain_hop_statements_checked`). -/
def outerHopPinClaimsBytes (pin : OuterHopPin) (curVk curClaimsDig : ByteArray) :
    Option ByteArray :=
  let args := compressWrapStatementArgs curVk curClaimsDig
  match pin.tiling2Spec? with
  | none =>
    if Goldilocks.order ≤ pin.entryCallChannel || Goldilocks.order ≤ pin.entryFnIndex then none
    else some (serializeSingleClaimWords ([pin.entryCallChannel, pin.entryFnIndex] ++ args))
  | some spec =>
    if spec.requestTemplate.isEmpty then none
    else
      let row0 := spec.requestTemplate.getD 0 #[]
      let w0 := row0.getD 0 0
      let w1 := row0.getD 1 0
      let wordsCanonical := spec.requestTemplate.all fun row =>
        row.all fun w => w < Goldilocks.order
      if !wordsCanonical || pin.entryCallChannel != w0 || pin.entryFnIndex != w1 then none
      else (tiling2EncodeClaims spec args).map serializeMultiClaimWords

/-- **One-step parity between `OuterCompact.chainHopStatementsChecked` and
`outerHopPinClaimsBytes`:** stepping `chainHopStatementsChecked` by `pin :: rest` succeeds with
`(pin.vkDigest, Cryptix.CertiFRI.P3.blake3 cbNext)` whenever `outerHopPinClaimsBytes pin curVk curClaimsDig = some cbNext`. -/
theorem chainHopStatementsChecked_step_eq (pin : OuterHopPin) (rest : List OuterHopPin)
    (curVk curClaimsDig cbNext : ByteArray)
    (hstep : outerHopPinClaimsBytes pin curVk curClaimsDig = some cbNext) :
    chainHopStatementsChecked (pin :: rest) curVk curClaimsDig =
      chainHopStatementsChecked rest pin.vkDigest (Cryptix.CertiFRI.P3.blake3 cbNext) := by
  unfold chainHopStatementsChecked
  rw [List.foldlM_cons]
  refine Eq.trans (congrArg (fun o => o >>= fun init => List.foldlM _ init rest)
    (?_ : _ = some (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 cbNext))) rfl
  dsimp only
  unfold outerHopPinClaimsBytes at hstep
  dsimp only at hstep
  cases hspec : pin.tiling2Spec? with
  | none =>
    simp only [hspec] at hstep ⊢
    generalize hb : (decide (Goldilocks.order ≤ pin.entryCallChannel) ||
      decide (Goldilocks.order ≤ pin.entryFnIndex)) = b at hstep ⊢
    cases b with
    | true => simp only [↓reduceIte] at hstep; nomatch hstep
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      exact congrArg (fun cb => some (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 cb))
        (Option.some.inj hstep)
  | some spec =>
    simp only [hspec] at hstep ⊢
    generalize hemp : spec.requestTemplate.isEmpty = e at hstep ⊢
    cases e with
    | true => simp only [↓reduceIte] at hstep; nomatch hstep
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      generalize hbad :
          (!(spec.requestTemplate.all fun row => row.all fun w => decide (w < Goldilocks.order)) ||
            pin.entryCallChannel != (spec.requestTemplate.getD 0 #[]).getD 0 0 ||
            pin.entryFnIndex != (spec.requestTemplate.getD 0 #[]).getD 1 0) = bad at hstep ⊢
      cases bad with
      | true => simp only [↓reduceIte] at hstep; nomatch hstep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        generalize henc : tiling2EncodeClaims spec (compressWrapStatementArgs curVk curClaimsDig) = enc at hstep ⊢
        cases enc with
        | none =>
          dsimp only [Option.map] at hstep
          nomatch hstep
        | some rows =>
          dsimp only [Option.map] at hstep ⊢
          exact congrArg (fun cb => some (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 cb))
            (Option.some.inj hstep)

/-- **Inductive `m`-step `OuterCompact.chainHopStatementsChecked` equality:**
for any `(m + 1)`-hop statement-root chain driven by `pins : Fin m → OuterHopPin`,
`chainHopStatementsChecked (List.ofFn pins) innerVk (Cryptix.CertiFRI.P3.blake3 innerClaims)` evaluates to
`some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))`. -/
theorem chainHopStatementsChecked_ofFn_eq :
    ∀ {m : ℕ} (pins : Fin m → OuterHopPin) (vkDig cb : Fin (m + 1) → ByteArray),
      (∀ i : Fin m, vkDig i.succ = (pins i).vkDigest) →
      (∀ i : Fin m,
        outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
          some (cb i.succ)) →
      chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
        some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))
  | 0, _, _, _, _, _ => rfl
  | m + 1, pins, vkDig, cb, hvk, hcb => by
    rw [List.ofFn_succ,
      chainHopStatementsChecked_step_eq (pins 0) _ (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
        (cb (Fin.succ 0)) (hcb 0),
      ← hvk 0]
    exact chainHopStatementsChecked_ofFn_eq (fun i => pins i.succ)
      (fun i => vkDig i.succ) (fun i => cb i.succ)
      (fun i => hvk i.succ) (fun i => hcb i.succ)

/-- **Exact `OuterCompact.tiling2ExpectedArgs true` parity for an `(m + 1)`-hop `OuterHopPin` chain:**
connects the shipped Rust/Lean verifier's `tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))`
directly to the outermost hop's `compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))`. -/
theorem tiling2ExpectedArgs_ofFn_eq {m : ℕ} (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (hvk0 : (vkDig 0).size = 32)
    (hpinSizes : ∀ i : Fin m, (pins i).vkDigest.size = 32)
    (hvk : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcb : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ)) :
    tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
      some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))) := by
  unfold tiling2ExpectedArgs
  have hcb0 : (Cryptix.CertiFRI.P3.blake3 (cb 0)).size = 32 := by
    rw [certifri_blake3_eq_address_blake3Pure]
    exact addressV05_blake3Pure_size (cb 0)
  have hall : (List.ofFn pins).all (fun p => p.vkDigest.size == 32) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    simp [hpinSizes i]
  simp only [hvk0, hcb0, hall, bne_self_eq_false, Bool.false_or, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, chainHopStatementsChecked_ofFn_eq pins vkDig cb hvk hcb,
    Option.map_some]

/-- **Deterministic `k`-hop `"ix/compress-wrap/v1\0"` lenient mirror chain soundness:**
Given `CompressWrapMultiHopMirrorHolds extNames bases pres`, pinned 32-byte stage VK digests
`vkDig : Fin k → ByteArray`, known stage claims `cb : Fin k → ByteArray` (`< 2 ^ 35`), and
per-hop `Tiling2RootSpec`s carrying `[digestValue zeroDigest8, digestValue (compressWrapStmtDigest (vkDig i) (cb i))]`:
- **Either** EVERY hop `i : Fin k` has concrete `(kb_i, pb_i)` accepted by
  `verifyMultiStarkProofPureF` on `cb i` with exact 32-byte digest `(AddressV05.blake3Pure kb_i).hash = vkDig i`,
- **Or** some hop `i : Fin k` exhibits a target-scoped 256-bit BLAKE3 second-preimage collision
  `CompressWrapStatementSecondPreimage (vkDig i) (cb i)`. -/
theorem compressWrapMultiHopMirror_chain_lenient {k : ℕ}
    {extNames : Fin k → String}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : CompressWrapMultiHopMirrorHolds extNames bases pres)
    (vkDig cb : Fin k → ByteArray)
    (hvkSize : ∀ i : Fin k, (vkDig i).size = 32)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = extNames i)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest (vkDig i) (cb i))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root) :
    (∀ i : Fin k,
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
        digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
  by_cases hCol :
      ∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases compressWrapMirror_knownTarget (hvkSize i) (hcbSize i)
      (hChain i zeroDigest8 (compressWrapStmtDigest (vkDig i) (cb i)) (R i)
        (hRname i) (hRargs i) (hclaims i)) with hAcc | hC
    · exact hAcc
    · exact absurd ⟨i, hC⟩ hCol

/-- **Fuel-preserving deterministic `k`-hop `"ix/compress-wrap/v1\0"` mirror chain soundness:**
given `CompressWrapMultiHopMirrorFHolds fuels extNames bases pres`, preserves the concrete
accepting execution fuel `fuels i` at every hop `i : Fin k` (or yields a target-scoped
256-bit BLAKE3 second-preimage collision `CompressWrapStatementSecondPreimage (vkDig i) (cb i)`). -/
theorem compressWrapMultiHopMirrorF_chain {k : ℕ}
    {fuels : Fin k → Nat}
    {extNames : Fin k → String}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : CompressWrapMultiHopMirrorFHolds fuels extNames bases pres)
    (vkDig cb : Fin k → ByteArray)
    (hvkSize : ∀ i : Fin k, (vkDig i).size = 32)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = extNames i)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest (vkDig i) (cb i))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root) :
    (∀ i : Fin k,
      ∃ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
        digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF (fuels i) sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
  by_cases hCol :
      ∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)
  · exact Or.inr hCol
  · refine Or.inl fun i => ?_
    rcases compressWrapMirrorF_knownTarget (hvkSize i) (hcbSize i)
      (hChain i zeroDigest8 (compressWrapStmtDigest (vkDig i) (cb i)) (R i)
        (hRname i) (hRargs i) (hclaims i)) with hAcc | hC
    · exact hAcc
    · exact absurd ⟨i, hC⟩ hCol

/-- **Deterministic `(m + 1)`-hop `OuterCompact.chainHopStatementsChecked` end-to-end chain soundness:**
ties an `(m + 1)`-hop `CompressWrapMultiHopMirrorHolds` chain directly to the shipped `OuterHopPin`
chaining relation `outerHopPinClaimsBytes`, simultaneously proving:
1. `chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))`,
2. `tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))))`, and
3. Either every hop `i : Fin (m + 1)` (from outermost hop `Fin.last m` down to inner `IXAGGR2`
   hop `0`) has concrete `(kb_i, pb_i)` accepted by `verifyMultiStarkProofPureF` with exact 32-byte
   VK digest `vkDig i`, or some hop `i : Fin (m + 1)` exhibits a target-scoped 256-bit BLAKE3
   second-preimage collision `CompressWrapStatementSecondPreimage (vkDig i) (cb i)`. -/
theorem compressWrapMultiHopMirror_chain_of_hopPins {m : ℕ}
    {extNames : Fin (m + 1) → String}
    {bases : Fin (m + 1) → Tiling2ExportBase}
    {pres : Fin (m + 1) → BatchPreamble Goldilocks Digest}
    (hChain : CompressWrapMultiHopMirrorHolds extNames bases pres)
    (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (hvk0 : (vkDig 0).size = 32)
    (hpinSizes : ∀ i : Fin m, (pins i).vkDigest.size = 32)
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    (hcbSize : ∀ i : Fin (m + 1), (cb i).size < 2 ^ 35)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin (m + 1), (R i).name = extNames i)
    (hRargs : ∀ i : Fin (m + 1), (R i).args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest (vkDig i) (cb i))])
    (hclaims : ∀ i : Fin (m + 1),
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root) :
    chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
      some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
    tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
      some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))) ∧
    ((∀ i : Fin (m + 1),
      ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        kb.size < 2 ^ 64 ∧
        (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
        digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i))) := by
  have hvkAll : ∀ i : Fin (m + 1), (vkDig i).size = 32 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hvk0
    · rw [hvkStep j]; exact hpinSizes j
  exact ⟨chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep,
    tiling2ExpectedArgs_ofFn_eq pins vkDig cb hvk0 hpinSizes hvkStep hcbStep,
    compressWrapMultiHopMirror_chain_lenient hChain vkDig cb hvkAll hcbSize R hRname hRargs hclaims⟩

/-- **Per-hop verifier acceptance in a `k`-hop `"ix/compress-wrap/v1\0"` chain (Finding 18C):**
- Hop `i = 0` (the innermost `IXAGGR2` / `IxVM` binary segmented-ROM proof): accepted by
  `Pinned.verifyBatchBytesPinnedWeak kb cb pb = true`;
- Hop `i ≥ 1` (each intermediate `LeanTiling2V1` multi-arity hop verified by `StarkVerifierOuterHop`):
  accepted by CertiFRI's 1-shard pinned multi-arity byte verifier
  `P.verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true` at a CertiFRI-proved pinned
  multi-arity preset (`pre = .balanced` at `L = 8` or `pre = .ultraZk` at `L = 10`,
  `Preset.pinned pre = true`, `P.stage1Pinning = true`, `P.bounds.shards = 1`, `P.bounds.messages = 0`).
  Crucially, 1-shard pinned outer hops do **NOT** require binary-only `Pinned.keyOk` or
  `Pinned.keyHasUnsegmentedRom = false`, because 1-shard batches cannot ROM-equivocate across
  shards, making `k ≥ 2` chains genuinely satisfiable for real `LeanTiling2V1` intermediate hops! -/
def CompressWrapHopVerifierAccepted (k : ℕ) (i : Fin k) (kb cb pb : ByteArray) : Prop :=
  if i.val = 0 then
    Pinned.verifyBatchBytesPinnedWeak kb cb pb = true
  else
    ∃ (P : Profile) (pre : Preset) (key : Key) (sys : System Goldilocks Digest),
      (pre = .balanced ∨ pre = .ultraZk) ∧
      pre.pinned = true ∧
      P.bounds.shards = 1 ∧
      P.bounds.messages = 0 ∧
      decodeKey kb = some key ∧
      key.toPinnedSystem = some sys ∧
      KeyChecks.pinnedSysOk P pre sys false true = true ∧
      KeyChecks.pinnedGateOk P sys = true ∧
      P.verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true

/-- **Deterministic `k`-hop fuel-64 upgrade (non-vacuous accepting-run fuel bound, matching
`Refine.Lenient.verifyBatchBytesPinnedWeak_of_childAcceptedF`):**
given concrete per-hop execution fuels `fuels : Fin k → Nat` with `hfuel0 : ∀ i, i.val = 0 → fuels i ≤ 64`
(bounding ONLY the accepting run at hop `0`, avoiding the vacuous universal `∀ fuel, ... → fuel ≤ 64`
contradicted by `verifyMultiStarkProofPureF_mono`), upgrades hop `i = 0` (inner binary segmented-ROM
`IXAGGR2`/`IxVM` proof) to `Pinned.verifyBatchBytesPinnedWeak kb_0 (cb 0) pb_0 = true`, and every
hop `i ≥ 1` (intermediate `LeanTiling2V1` multi-arity 1-shard pinned hop with `stage1Pinning = true`
and `pre ∈ {.balanced, .ultraZk}`, allowing `Periodic.Compact` / `SingleCircuit.pack` unsegmented
ROMs!) to CertiFRI's 1-shard pinned multi-arity byte verifier `P.verifyBytesPinned`, with exact
32-byte VK digest `(AddressV05.blake3Pure kb_i).hash = vkDig i`, or exhibits a target-scoped 256-bit
BLAKE3 second-preimage collision `CompressWrapStatementSecondPreimage (vkDig i) (cb i)`. -/
theorem compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64 {k : ℕ}
    {fuels : Fin k → Nat}
    {extNames : Fin k → String}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : CompressWrapMultiHopMirrorFHolds fuels extNames bases pres)
    (hfuel0 : ∀ i : Fin k, i.val = 0 → fuels i ≤ 64)
    (vkDig cb : Fin k → ByteArray)
    (hvkSize : ∀ i : Fin k, (vkDig i).size = 32)
    (hcbSize : ∀ i : Fin k, (cb i).size < 2 ^ 35)
    (R : (i : Fin k) → Tiling2RootSpec (bases i))
    (hRname : ∀ i : Fin k, (R i).name = extNames i)
    (hRargs : ∀ i : Fin k, (R i).args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest (vkDig i) (cb i))])
    (hclaims : ∀ i : Fin k,
      batchClaimsFp (pres i) = requestClaimRows (bases i).S (bases i).idOf (R i).root)
    (hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      (_root_.AddressV05.blake3Pure kb).hash = vkDig i →
      verifyMultiStarkProofPureF (fuels i) sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      if i.val = 0 then
        VerifierEntries.streamsFit
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes (cb i).data.toList)
          (WireBridge.ofBytes pb.data.toList) = true ∧
        WireBridge.claimsAtMostOneOk
          (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
          (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧
        ∃ key : Key, decodeKey kb = some key ∧ Pinned.keyOk key = true ∧
          Pinned.keyHasUnsegmentedRom key = false ∧
          WireBridge.keyRowWeightsMirrorOk key = true ∧
          FixedTables.programKeyBoundsOk kb = true
      else
        ∃ (P : Profile) (pre : Preset) (key : Key) (sys : System Goldilocks Digest),
          (pre = .balanced ∨ pre = .ultraZk) ∧
          pre.pinned = true ∧
          P.bounds.shards = 1 ∧
          P.bounds.messages = 0 ∧
          decodeKey kb = some key ∧
          key.toPinnedSystem = some sys ∧
          KeyChecks.pinnedSysOk P pre sys false true = true ∧
          KeyChecks.pinnedGateOk P sys = true ∧
          P.verifyBytesPinned kb (cb i) (Wire.encodeMessages #[]) pb = true) :
    (∀ i : Fin k, ∃ (kb pb : ByteArray),
      (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
      CompressWrapHopVerifierAccepted k i kb (cb i) pb) ∨
    (∃ i : Fin k, CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
  rcases compressWrapMultiHopMirrorF_chain hChain vkDig cb hvkSize hcbSize R hRname hRargs
    hclaims with hAll | hCol
  · refine Or.inl fun i => ?_
    obtain ⟨kb, pb, sd, cd, -, hkbDig, -, -, hPureF⟩ := hAll i
    have hCi := hClose i kb pb sd cd hkbDig hPureF
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at hCi
      obtain ⟨hfit, hone, key, hk, hkey, hunseg, hwt, hbounds⟩ := hCi
      obtain ⟨hweak, _, _⟩ :=
        verifyMultiStarkProofPureF_to_pinnedWeak (hfuel0 i hi0) hPureF hfit hone hk hkey hunseg hwt hbounds
      refine ⟨kb, pb, hkbDig, ?_⟩
      simp only [CompressWrapHopVerifierAccepted, hi0, ↓reduceIte]
      exact hweak
    · simp only [hi0, ↓reduceIte] at hCi
      refine ⟨kb, pb, hkbDig, ?_⟩
      simp only [CompressWrapHopVerifierAccepted, hi0, ↓reduceIte]
      exact hCi
  · exact Or.inr hCol

/-- **Innermost-root extraction from any non-empty (`k ≥ 1`) `CompressWrap` multi-hop chain:**
extracts `CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest innerVk innerClaims)` at
hop `0`, directly connecting the `k`-hop outer chain to the inner `IXAGGR2` root `(innerVk, innerClaims)`. -/
theorem compressWrapMultiHopMirror_chain_innerRoot {k : ℕ} (hk : 0 < k)
    {extNames : Fin k → String}
    {bases : Fin k → Tiling2ExportBase}
    {pres : Fin k → BatchPreamble Goldilocks Digest}
    (hChain : CompressWrapMultiHopMirrorHolds extNames bases pres)
    {innerVk innerClaims : ByteArray}
    (R₀ : Tiling2RootSpec (bases ⟨0, hk⟩))
    (hRname : R₀.name = extNames ⟨0, hk⟩)
    (hRargs : R₀.args =
      [IxVM.Refinement.digestValue zeroDigest8,
       IxVM.Refinement.digestValue (compressWrapStmtDigest innerVk innerClaims)])
    (hclaims : batchClaimsFp (pres ⟨0, hk⟩) =
      requestClaimRows (bases ⟨0, hk⟩).S (bases ⟨0, hk⟩).idOf R₀.root) :
    CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest innerVk innerClaims) :=
  hChain ⟨0, hk⟩ zeroDigest8 (compressWrapStmtDigest innerVk innerClaims) R₀ hRname hRargs hclaims

end StatementRootChaining

/-! ## Section 2: Constructive Statement-Root Per-Hop Packages (Pinned Intermediate + Terminal Modes) -/

section ConstructiveCompressWrapHops

/-- **Unified per-query transcript load for heterogeneous outer hops (`outerHopLoad`):**
takes the pointwise maximum of `.v6Single` load (unpinned compact terminal hops) and `.v6Batch`
load (1-shard pinned multi-arity intermediate hops), capped at `2` per query. -/
def outerHopLoad (x : DomainSep.KeyedInput) : ℕ :=
  max (transcriptLoad .v6Single 2 x) (transcriptLoad .v6Batch 2 x)

theorem outerHopLoad_le (x : DomainSep.KeyedInput) : outerHopLoad x ≤ 2 :=
  max_le (transcriptLoad_le .v6Single 2 x) (transcriptLoad_le .v6Batch 2 x)

theorem transcriptLoad_v6Single_le_outerHopLoad (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Single 2 x ≤ outerHopLoad x := le_max_left _ _

theorem transcriptLoad_v6Batch_le_outerHopLoad (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Batch 2 x ≤ outerHopLoad x := le_max_right _ _

/-- **1-shard pinned multi-arity intermediate-hop profile** (`stage1Pinning = true`, `zk = false`,
`shards = 1`, `messages = 0`, `claims = 4`, `len = 64`), admitting ONLY the two CertiFRI-proved
pinned multi-arity presets (`balanced` at `L = 8` and `compact` = `.ultraZk` at `L = 10`,
`Preset.pinned = true`; explicitly rejecting `fast`). -/
def outerPinnedIntermediateProfile (balance rejectInactive : Bool) (rows lookupRows : Nat)
    (profile : String) : Option Profile :=
  match profile with
  | "balanced" => some {
      fri := FriParams.compact400KBBalanced
      bounds := { outerBounds with rows := rows, lookupRows := lookupRows }
      listSize := Preset.balanced.listBound
      zk := false
      stage1Pinning := true
      statementChecks := balance
      rejectInactivePreprocessed := rejectInactive }
  | "compact" => some {
      fri := FriParams.ultraCompact400KBZk
      bounds := { outerBounds with rows := rows, lookupRows := lookupRows }
      listSize := Preset.ultraZk.listBound
      zk := false
      stage1Pinning := true
      statementChecks := balance
      rejectInactivePreprocessed := rejectInactive }
  | _ => none

/-- CertiFRI preset corresponding to `outerPinnedIntermediateProfile` (only `Preset.pinned = true`
multi-arity presets `.balanced` and `.ultraZk`). -/
def outerPinnedIntermediatePreset : String → Option Preset
  | "balanced" => some .balanced
  | "compact" => some .ultraZk
  | _ => none

/-- Constructive `ThreeStageOuterSpec` for a **1-shard pinned multi-arity intermediate hop**
(`stage1Pinning = true`, `P.bounds.shards = 1`, `P.bounds.messages = 0`, `key.toPinnedSystem = some sysO`). -/
noncomputable def outerPinnedImportedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedCheckOf P kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) where
  setupO := keygenRoot sysO TO
  queryBoundSetupO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_keygenRootComp .v6Batch sysO TO
  vkBytesO := fun dO => encodeKey (keyWith kO dO)
  attemptO := fun dO cp => (dO, pinnedBatchOf cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueries GoldilocksExt3.starkModel sysO TO +
      ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyBytesPinnedOf G (encodeKey (keyWith kO dO)) cp.1 (Wire.encodeMessages #[]) cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (pinnedBatchOf cp.2).batch.preamble

private theorem outerPinnedAccept_facts_with_fixedActive {P : Profile}
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hsys : (keyWith k d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {claimsBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) claimsBytes
      (Wire.encodeMessages #[]) proofBytes = true) :
    let pb := pinnedBatchOf proofBytes
    ∃ hdr : ShardHeader Goldilocks Digest, pb.batch.preamble.headers = #[hdr] ∧
      pb.batch.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pb.batch.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pb.batch.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true →
        Admissible.fixedActiveOk sys pb.batch.preamble = true) := by
  intro pb
  obtain ⟨-, -, key', sys', expected, msgs, pb', hk', hs', -, -, -, hbp, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'; cases hk'
  rw [hsys] at hs'; cases hs'
  have hpbEq : pb = pb' := by simp [pb, pinnedBatchOf, hbp]
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨⟨hpreChk, -⟩, hvb⟩ := hchk
  unfold ByteOracle.verifyBatchPinnedOf at hvb
  have hheights' : ∀ q ∈ shardPairs pb'.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    simpa [System.withFixedCommit] using
      Cryptix.CertiFRI.Exec.Stark.heights_of_verifyBatchPinned (sys := sys.withFixedCommit d) hvb
  obtain ⟨hcov, hfa, -⟩ := Profile.preambleChecks_spec hpreChk
  have hcov' := Admissible.batchCoveredOk_sound hcov
  have hshLe : pb'.batch.preamble.headers.size ≤ 1 := by
    have h1 : pb'.batch.preamble.headers.size ≤ P.bounds.toBounds.shards := hcov'.shards
    have h2 : P.bounds.toBounds.shards = 1 := hS1
    omega
  have hmsgLe : pb'.batch.preamble.messages.size ≤ 0 := by
    have h1 : pb'.batch.preamble.messages.size ≤ P.bounds.toBounds.messages := hcov'.messages
    have h2 : P.bounds.toBounds.messages = 0 := hM0
    omega
  have hmsgsEmpty : pb'.batch.preamble.messages = #[] := by
    rcases hm : pb'.batch.preamble.messages with ⟨ml⟩
    rw [hm] at hmsgLe
    cases ml with
    | nil => rfl
    | cons _ _ => simp at hmsgLe
  simp only [Stark.verifyBatchPinned, Bool.and_eq_true] at hvb
  have hne0 : pb'.batch.preamble.headers.size ≠ 0 := by
    have h := hvb.1.1.1
    simpa [bne_iff_ne] using h
  have hszEq : pb'.batch.preamble.headers.size = pb'.batch.proofs.size :=
    beq_iff_eq.mp hvb.1.1.2
  have hhdr1 : ∃ hdr : ShardHeader Goldilocks Digest, pb'.batch.preamble.headers = #[hdr] := by
    rcases hh : pb'.batch.preamble.headers with ⟨hl⟩
    rw [hh] at hshLe hne0
    cases hl with
    | nil => simp at hne0
    | cons hdr tl =>
      cases tl with
      | nil => exact ⟨hdr, rfl⟩
      | cons _ _ => simp at hshLe
  obtain ⟨hdr, hhdrEq⟩ := hhdr1
  have hprf1 : ∃ prf : Wire.ShardProof, pb'.batch.proofs = #[prf] := by
    rcases hp : pb'.batch.proofs with ⟨pl⟩
    rw [hhdrEq, hp] at hszEq
    cases pl with
    | nil => simp at hszEq
    | cons prf tl =>
      cases tl with
      | nil => exact ⟨prf, rfl⟩
      | cons _ _ => simp at hszEq
  obtain ⟨prf, hprfEq⟩ := hprf1
  have hall0 := List.all_eq_true.mp hvb.2.1.2 ((hdr, prf), 0) (by
    rw [hhdrEq, hprfEq]; exact List.Mem.head _)
  simp only [Stark.shardOkPinned, Bool.and_eq_true] at hall0
  have hshape : Stark.shapeOk (sys.withFixedCommit d) prf = true := hall0.1.1.1.1
  have hactEq : hdr.active = prf.active := beq_iff_eq.mp hall0.1.1.1.2
  have hdegEq : hdr.logDegrees = prf.logDegrees := beq_iff_eq.mp hall0.1.2
  have hactSz : hdr.active.size = sys.circuits.size := by
    rw [hactEq]
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    exact beq_iff_eq.mp h0.1.1.1.1.1.1.1.1.1.1.2
  have hdegLe : ∀ q ∈ shardPairs pb'.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree := by
    intro q hq
    obtain ⟨hhdrMem, hpair⟩ := header_mem_of_mem_shardPairs hq
    rw [hhdrEq] at hhdrMem
    have hqHdr : q.2.1 = hdr := by simpa using hhdrMem
    rw [hqHdr, hdegEq]
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    have hpair' : q.2.2 ∈ (activeIndices prf.active).zipIdx := by
      rwa [← hactEq, ← hqHdr]
    have hcheck := List.all_eq_true.mp h0.2 q.2.2 hpair'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.1.1.1.1
  rw [hpbEq]
  refine ⟨hdr, hhdrEq, hmsgsEmpty, hactSz, hheights', hdegLe, fun hrej => ?_⟩
  simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit] using hfa hrej

/-- **124-bit classical ROM soundness for a 1-shard pinned multi-arity Option C (`SingleCircuit`)
intermediate hop (`stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`, `shards = 1`, `messages = 0`):**
backed directly by CertiFRI's `verifyBytesPinned_soundness_ep1{Balanced,UltraZk}_keyed_plain_field_base_tight`.
Does NOT require `keyHasUnsegmentedRom = false` (1-shard batches cannot ROM-equivocate across shards). -/
theorem outerVerify_pinned_tiling2Single_obs_sound_bits_124
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (LO : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds LO
                (pinnedBatchOf (output out.1.2).2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hgate : KeyChecks.pinnedGateOk P sys = true := by
    unfold Profile.keyChecksPinnedImported at hkc
    rw [hdec] at hkc; dsimp only at hkc
    rw [hsys] at hkc; dsimp only at hkc
    simp only [Bool.and_eq_true] at hkc
    exact hkc.2
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  have hplainC := hpl rfl
  have hkd : keyWith key (FixedKeygen.fixedRoot sys T) = key :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hsysW := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hck' : (keyWith key default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check key default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck'
  have hcore :
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key (sys.withFixedCommit default) T)
          (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel (sys.withFixedCommit default) T
                    Goldilocks.toZMod P.bounds
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              tightBound P.bounds.shards NT N
                (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default)
                  P.bounds.toBounds 32) Q W := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri) hadm hpinOk hmainOk hplainC default
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri) hadm hpinOk hmainOk hplainC default
  obtain ⟨verifyM, hvM, hbound⟩ := hcore
  have hvM' : ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM := by
    have hfeq : fixedCheckOf P key (sys.withFixedCommit default) T = fixedCheckOf P key sys T := by
      funext G p; rfl
    rwa [← hfeq]
  refine ⟨verifyM, hvM', fun A adv Q W hQ hW output => ?_⟩
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W := fun vk =>
    (hW vk).of_le fun x => by
      rw [hS1]; exact transcriptLoad_v6Batch_le_outerHopLoad x
  have hB := hbound A adv Q W hQ hW' (fun a => ((output a).1, Wire.encodeMessages #[], (output a).2))
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hqLt : sys.fri.numQueries < 2 ^ 16 := by
    have hfr : sys.fri = P.fri := of_decide_eq_true
      ((Bool.and_eq_true _ _).mp hgate).2
    rw [hfr]
    rcases hpre with rfl | rfl
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri]; decide
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri]; decide
  have hN48 := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16 hqLt
  have hSQ := pinnedSQ_le_two_mul_16 (sys.withFixedCommit default) P.bounds NT hS16
  have h124 := tightBound_bits_124 P.bounds.shards NT N
    (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default) P.bounds.toBounds 32)
    Q W (by omega) hN48 hSQ
  have hMono :
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ OuterTiling2SingleSourceObsHolds LO (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel (sys.withFixedCommit default) T
              Goldilocks.toZMod P.bounds (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] := by
    have hKeyEq : keyedAdversary key (sys.withFixedCommit default) T adv =
        keyedAdversary key sys T adv := rfl
    rw [hKeyEq]
    refine prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ => ⟨⟨G, hG, hacc⟩, fun hFPB => hnot ?_⟩) _ _
    obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, -⟩ :=
      outerPinnedAccept_facts_with_fixedActive hS1 hM0 (hdecK out.1.1) (hsysW out.1.1) hacc
    intro R hclaims
    obtain ⟨w, t, hW', hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW'
    exact outerTiling2Single_obsFn_of_tables LO R hhdrEq hmsgs hact hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact (le_min (prob_le_one _ _ _) (hMono.trans hB)).trans (by simpa [NT, N] using h124)

/-- **124-bit classical ROM soundness for a 1-shard pinned multi-arity Option B strict
(`MixedCompact`, `P.rejectInactivePreprocessed = true`) intermediate hop (`stage1Pinning = true`,
`pre ∈ {.balanced, .ultraZk}`, `shards = 1`, `messages = 0`).** -/
theorem outerVerify_pinned_tiling2Mixed_obs_sound_bits_124
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    (hrej : P.rejectInactivePreprocessed = true)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (LO : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds LO
                (pinnedBatchOf (output out.1.2).2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hgate : KeyChecks.pinnedGateOk P sys = true := by
    unfold Profile.keyChecksPinnedImported at hkc
    rw [hdec] at hkc; dsimp only at hkc
    rw [hsys] at hkc; dsimp only at hkc
    simp only [Bool.and_eq_true] at hkc
    exact hkc.2
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  have hplainC := hpl rfl
  have hkd : keyWith key (FixedKeygen.fixedRoot sys T) = key :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hsysW := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hck' : (keyWith key default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check key default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck'
  have hcore :
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key (sys.withFixedCommit default) T)
          (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel (sys.withFixedCommit default) T
                    Goldilocks.toZMod P.bounds
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              tightBound P.bounds.shards NT N
                (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default)
                  P.bounds.toBounds 32) Q W := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri) hadm hpinOk hmainOk hplainC default
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri) hadm hpinOk hmainOk hplainC default
  obtain ⟨verifyM, hvM, hbound⟩ := hcore
  have hvM' : ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM := by
    have hfeq : fixedCheckOf P key (sys.withFixedCommit default) T = fixedCheckOf P key sys T := by
      funext G p; rfl
    rwa [← hfeq]
  refine ⟨verifyM, hvM', fun A adv Q W hQ hW output => ?_⟩
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W := fun vk =>
    (hW vk).of_le fun x => by
      rw [hS1]; exact transcriptLoad_v6Batch_le_outerHopLoad x
  have hB := hbound A adv Q W hQ hW' (fun a => ((output a).1, Wire.encodeMessages #[], (output a).2))
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hqLt : sys.fri.numQueries < 2 ^ 16 := by
    have hfr : sys.fri = P.fri := of_decide_eq_true
      ((Bool.and_eq_true _ _).mp hgate).2
    rw [hfr]
    rcases hpre with rfl | rfl
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri]; decide
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri]; decide
  have hN48 := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16 hqLt
  have hSQ := pinnedSQ_le_two_mul_16 (sys.withFixedCommit default) P.bounds NT hS16
  have h124 := tightBound_bits_124 P.bounds.shards NT N
    (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default) P.bounds.toBounds 32)
    Q W (by omega) hN48 hSQ
  have hMono :
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ OuterTiling2MixedSourceObsHolds LO (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel (sys.withFixedCommit default) T
              Goldilocks.toZMod P.bounds (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] := by
    have hKeyEq : keyedAdversary key (sys.withFixedCommit default) T adv =
        keyedAdversary key sys T adv := rfl
    rw [hKeyEq]
    refine prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ => ⟨⟨G, hG, hacc⟩, fun hFPB => hnot ?_⟩) _ _
    obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hfa⟩ :=
      outerPinnedAccept_facts_with_fixedActive hS1 hM0 (hdecK out.1.1) (hsysW out.1.1) hacc
    intro R hclaims
    obtain ⟨w, t, hW', hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW'
    exact outerTiling2Mixed_obsFn_of_tables LO R hhdrEq hmsgs hact (hfa hrej) hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact (le_min (prob_le_one _ _ _) (hMono.trans hB)).trans (by simpa [NT, N] using h124)

/-- **Constructive Option C (`SingleCircuit`, 1-shard pinned multi-arity) intermediate statement-root hop**
(`stage1Pinning = true`, `key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`,
`P.bounds.shards = 1`, `P.bounds.messages = 0`). Matches production intermediate hops verified by
`StarkVerifierOuterHop` (`SystemDeserialize.lean:350-355`, `tiling2_backend.rs:3774-3776`). -/
structure CompressWrapSinglePinnedHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **Constructive Option B (`MixedCompact`, 1-shard pinned multi-arity strict) intermediate
statement-root hop** (`stage1Pinning = true`, `key.toPinnedSystem = some sys`,
`pre ∈ {.balanced, .ultraZk}`, `P.rejectInactivePreprocessed = true`, `P.bounds.shards = 1`,
`P.bounds.messages = 0`). -/
structure CompressWrapMixedStrictPinnedHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  hrej : Pf.rejectInactivePreprocessed = true
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **Constructive Option C (`SingleCircuit`, transparent, unguarded) statement-root hop** for any
`StatementRootMirrorProvider` (`CompressWrap::verify_root` or `FixedHop::verify_root`). -/
structure CompressWrapSingleTransparentHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  balance : Bool
  rejectInactive : Bool
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerTiling2Profile balance rejectInactive profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- **Constructive Option B (`MixedCompact`, transparent, strict unguarded) statement-root hop**
for any `StatementRootMirrorProvider` (`CompressWrap::verify_root` or `FixedHop::verify_root`). -/
structure CompressWrapMixedStrictTransparentHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerProfileStrict false profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- **Constructive Option C (`SingleCircuit`, pinned-VK hiding `--stark-zk`, unguarded)
statement-root hop** for any `StatementRootMirrorProvider` (`CompressWrap::verify_root` or
`FixedHop::verify_root`). -/
structure CompressWrapSingleZkPinnedVkHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hacc : outerAccepts true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- **Constructive Option B (`MixedCompact`, pinned-VK hiding `--stark-zk`, strict unguarded)
statement-root hop** for any `StatementRootMirrorProvider` (`CompressWrap::verify_root` or
`FixedHop::verify_root`). -/
structure CompressWrapMixedStrictZkPinnedVkHop where
  prog : Aiur.Modules.Program Fp
  prep : Aiur.Modules.Prepared prog
  extName : String
  retained : List String
  prov : StatementRootMirrorProvider prog prep extName retained
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection prog prep.environment.assembly.instances
  hfind : prep.find? extName = some sel
  hres : sel.resolved.name = extName
  hret : tiling2RetainedOkB retained LO.base = true
  hacc : outerAcceptsStrict true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- **Unified constructive statement-root narrow hop (`CompressWrapNarrowHop`):**
each hop `i : Fin k` independently chooses ANY of the 6 bridge-free `LeanTiling2V1` modes
(2 pinned multi-arity 1-shard intermediate modes with `stage1Pinning = true` and `pre ∈ {.balanced, .ultraZk}`,
or 4 terminal unpinned transparent / pinned-VK `--stark-zk` modes × Option B strict / Option C)
AND ANY `StatementRootMirrorProvider` (e.g. Hop `0` = `CompressWrap::verify_root` pinned,
Hops `1..6` = `FixedHop::verify_root` pinned, Hop `7` = `FixedHop::verify_root` unpinned/ZK!). -/
inductive CompressWrapNarrowHop where
  | singleTransparent (h : CompressWrapSingleTransparentHop)
  | mixedStrictTransparent (h : CompressWrapMixedStrictTransparentHop)
  | singleZkPinnedVk (h : CompressWrapSingleZkPinnedVkHop)
  | mixedStrictZkPinnedVk (h : CompressWrapMixedStrictZkPinnedVkHop)
  | singlePinnedMultiArity (h : CompressWrapSinglePinnedHop)
  | mixedStrictPinnedMultiArity (h : CompressWrapMixedStrictPinnedHop)

namespace CompressWrapNarrowHop

def extName : CompressWrapNarrowHop → String
  | .singleTransparent h => h.extName
  | .mixedStrictTransparent h => h.extName
  | .singleZkPinnedVk h => h.extName
  | .mixedStrictZkPinnedVk h => h.extName
  | .singlePinnedMultiArity h => h.extName
  | .mixedStrictPinnedMultiArity h => h.extName

def base : CompressWrapNarrowHop → Tiling2ExportBase
  | .singleTransparent h => h.LO.base
  | .mixedStrictTransparent h => h.LO.base
  | .singleZkPinnedVk h => h.LO.base
  | .mixedStrictZkPinnedVk h => h.LO.base
  | .singlePinnedMultiArity h => h.LO.base
  | .mixedStrictPinnedMultiArity h => h.LO.base

def vkBytes : CompressWrapNarrowHop → ByteArray
  | .singleTransparent h => h.vkBytes
  | .mixedStrictTransparent h => h.vkBytes
  | .singleZkPinnedVk h => h.vkBytes
  | .mixedStrictZkPinnedVk h => h.vkBytes
  | .singlePinnedMultiArity h => h.vkBytes
  | .mixedStrictPinnedMultiArity h => h.vkBytes

def isPinned : CompressWrapNarrowHop → Bool
  | .singlePinnedMultiArity _ => true
  | .mixedStrictPinnedMultiArity _ => true
  | _ => false

def AttO : CompressWrapNarrowHop → Type
  | .singleTransparent _ =>
      Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .mixedStrictTransparent _ =>
      Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest
  | .singleZkPinnedVk _ => Digest × ZkSingleAttempt
  | .mixedStrictZkPinnedVk _ => Digest × ZkSingleAttempt
  | .singlePinnedMultiArity _ => Digest × PinnedBatch
  | .mixedStrictPinnedMultiArity _ => Digest × PinnedBatch

def preambleOf : CompressWrapNarrowHop → ByteArray × ByteArray → BatchPreamble Goldilocks Digest
  | .singleTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictTransparent h, cp =>
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble
  | .singleZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble
  | .mixedStrictZkPinnedVk h, cp =>
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble
  | .singlePinnedMultiArity _, cp =>
      (pinnedBatchOf cp.2).batch.preamble
  | .mixedStrictPinnedMultiArity _, cp =>
      (pinnedBatchOf cp.2).batch.preamble

noncomputable def setupQueries : CompressWrapNarrowHop → ℕ
  | .singleTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictTransparent h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .singleZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictZkPinnedVk h => fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T
  | .singlePinnedMultiArity h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
  | .mixedStrictPinnedMultiArity h => fixedRootQueries GoldilocksExt3.starkModel h.sys h.T

noncomputable def verifyQueries : CompressWrapNarrowHop → ℕ
  | .singleTransparent h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .mixedStrictTransparent h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .singleZkPinnedVk h =>
      fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1
  | .mixedStrictZkPinnedVk h =>
      fixedRootQueriesZk GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1
  | .singlePinnedMultiArity h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
  | .mixedStrictPinnedMultiArity h =>
      fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards

def isTransparent : CompressWrapNarrowHop → Bool
  | .singleTransparent _ => true
  | .mixedStrictTransparent _ => true
  | .singleZkPinnedVk _ => false
  | .mixedStrictZkPinnedVk _ => false
  | .singlePinnedMultiArity _ => true
  | .mixedStrictPinnedMultiArity _ => true

/-- Verified `ThreeStageOuterSpec` + per-hop soundness package extracted constructively from any
`CompressWrapNarrowHop` (ZERO `OuterTiling2*MirrorBridge`!). -/
structure Bound (h : CompressWrapNarrowHop) where
  spec : ThreeStageOuterSpec Digest h.AttO
  setupQ_eq : spec.queryBoundSetupO = h.setupQueries
  verifyQ_eq : spec.queryBoundVerifyO = h.verifyQueries
  stmt_eq : spec.OuterStmt = fun _ cp =>
    OuterTiling2CompressWrapMirrorLenientHolds h.extName h.base (h.preambleOf cp)
  sound_124_of_transparent :
    h.isTransparent = true →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost outerHopLoad W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124
  sound_123_7 :
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost outerHopLoad W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            spec.OuterAccepts out.1.1 (output out.1.2) l ∧
            ¬ spec.OuterStmt out.1.1 (output out.1.2))
          (byteExperiment spec.verifyO
            (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => spec.attemptO p.1 (output p.2))) [] ≤
          (((h.setupQueries + Q) + h.verifyQueries +
            (if h.isTransparent then W else 0) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

private theorem div_pow124_le_rpow123_7 {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ (124 : ℕ) ≤ x / (2 : ℝ) ^ (123.7 : ℝ) := by
  have hpow : (2 : ℝ) ^ (123.7 : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 124]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-- Constructive per-hop discharge for Option C transparent statement-root hop. -/
theorem toBound_singleTransparent (h : CompressWrapSingleTransparentHop) :
    Nonempty (Bound (.singleTransparent h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.singleTransparent h) + Q) +
              verifyQueries (.singleTransparent h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ
      (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_outerHopLoad) output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
        h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option B strict transparent statement-root hop. -/
theorem toBound_mixedStrictTransparent (h : CompressWrapMixedStrictTransparentHop) :
    Nonempty (Bound (.mixedStrictTransparent h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let specO := (outerTransparentImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.mixedStrictTransparent h) + Q) +
              verifyQueries (.mixedStrictTransparent h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ
      (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_outerHopLoad) output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
        h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option C 1-shard pinned multi-arity intermediate hop. -/
theorem toBound_singlePinnedMultiArity (h : CompressWrapSinglePinnedHop) :
    Nonempty (Bound (.singlePinnedMultiArity h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_tiling2Single_obs_sound_bits_124 h.hpre h.hS1 h.hM0 h.LO h.hdec h.hsys h.hkc
  let specO := (outerPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (pinnedBatchOf cp.2).batch.preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.singlePinnedMultiArity h) + Q) +
              verifyQueries (.singlePinnedMultiArity h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ hW output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
        h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option B strict 1-shard pinned multi-arity intermediate hop. -/
theorem toBound_mixedStrictPinnedMultiArity (h : CompressWrapMixedStrictPinnedHop) :
    Nonempty (Bound (.mixedStrictPinnedMultiArity h)) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_tiling2Mixed_obs_sound_bits_124
      h.hpre h.hS1 h.hM0 h.hrej h.LO h.hdec h.hsys h.hkc
  let specO := (outerPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (pinnedBatchOf cp.2).batch.preamble)
  have h124 :
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost outerHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤
            (((setupQueries (.mixedStrictPinnedMultiArity h) + Q) +
              verifyQueries (.mixedStrictPinnedMultiArity h) + W : ℕ) : ℝ) / 2 ^ 124 := by
    intro A adv Q W hQ hW output
    dsimp only [specO, outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
      setupQueries, verifyQueries]
    refine le_trans ?_ (hObs A adv Q W hQ hW output)
    exact prob_mono (fun out l hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
        h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  exact ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun _ => h124
    sound_123_7 := fun A adv Q W hQ hW output =>
      le_trans (h124 A adv Q W hQ hW output) (div_pow124_le_rpow123_7 (Nat.cast_nonneg _))
  }⟩

/-- Constructive per-hop discharge for Option C pinned-VK hiding `--stark-zk` statement-root hop. -/
theorem toBound_singleZkPinnedVk (h : CompressWrapSingleZkPinnedVkHop) :
    ∃ Pf, outerProfile true h.profile = some Pf ∧
      Pf.verifyCompactZkBytes h.vkBytes h.claims h.proof = true ∧
      Nonempty (Bound (.singleZkPinnedVk h)) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
  refine ⟨Pf, hP, hv, ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun ht => by simp [isTransparent] at ht
    sound_123_7 := fun A adv Q _ hQ _ output => by
      dsimp only [specO, outerZkImportedSpec, ThreeStageOuterSpec.withStmt,
        setupQueries, verifyQueries, isTransparent]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (hObs A adv Q hQ output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
          h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  }⟩⟩

/-- Constructive per-hop discharge for Option B strict pinned-VK hiding `--stark-zk` statement-root hop. -/
theorem toBound_mixedStrictZkPinnedVk (h : CompressWrapMixedStrictZkPinnedVkHop) :
    ∃ Pf, outerProfileStrict true h.profile = some Pf ∧
      Pf.verifyCompactZkBytes h.vkBytes h.claims h.proof = true ∧
      Nonempty (Bound (.mixedStrictZkPinnedVk h)) := by
  obtain ⟨Pf, hP, hv, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  let specO := (outerZkImportedSpec Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
      (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble)
  refine ⟨Pf, hP, hv, ⟨{
    spec := specO
    setupQ_eq := rfl
    verifyQ_eq := rfl
    stmt_eq := rfl
    sound_124_of_transparent := fun ht => by simp [isTransparent] at ht
    sound_123_7 := fun A adv Q _ hQ _ output => by
      dsimp only [specO, outerZkImportedSpec, ThreeStageOuterSpec.withStmt,
        setupQueries, verifyQueries, isTransparent]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine le_trans ?_ (hObs A adv Q hQ output)
      exact prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
          h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _
  }⟩⟩

/-- Every `CompressWrapNarrowHop` constructively admits a bridge-free `Bound h`. -/
theorem toBound (h : CompressWrapNarrowHop) : Nonempty (Bound h) := by
  cases h with
  | singleTransparent h => exact toBound_singleTransparent h
  | mixedStrictTransparent h => exact toBound_mixedStrictTransparent h
  | singleZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_singleZkPinnedVk h
    exact hb
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, _, _, hb⟩ := toBound_mixedStrictZkPinnedVk h
    exact hb
  | singlePinnedMultiArity h => exact toBound_singlePinnedMultiArity h
  | mixedStrictPinnedMultiArity h => exact toBound_mixedStrictPinnedMultiArity h

end CompressWrapNarrowHop

/-- **Concrete shipped outer-hop program (`ShippedOuterProgram`):**
either shipped `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`,
verified via `Refine.Outer.NarrowCW.Matches`) or shipped
`MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey` (`FixedHop::verify_root`, verified via
`Refine.Outer.NarrowFixedHop.Matches predKey` for arbitrary `predKey.size < 2 ^ 64`). Carries
**ZERO abstract `StatementRootMirrorProvider`**! -/
inductive ShippedOuterProgram where
  | narrowCW
      (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram)
      (hm : Refine.Outer.NarrowCW.Matches prep)
      (sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
        prep.environment.assembly.instances)
      (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel)
      (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry)
  | narrowFixedHop
      (predKey : ByteArray)
      (hsz : predKey.size < 2 ^ 64)
      (prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
      (hm : Refine.Outer.NarrowFixedHop.Matches predKey prep)
      (sel : Aiur.Modules.Selection (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
        prep.environment.assembly.instances)
      (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel)
      (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry)

namespace ShippedOuterProgram

def prog : ShippedOuterProgram → Aiur.Modules.Program Fp
  | .narrowCW .. => _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
  | .narrowFixedHop predKey .. => _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey

def prep : (p : ShippedOuterProgram) → Aiur.Modules.Prepared p.prog
  | .narrowCW prep .. => prep
  | .narrowFixedHop _ _ prep .. => prep

def extName : ShippedOuterProgram → String
  | .narrowCW .. => _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry
  | .narrowFixedHop .. => _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry

def retained : ShippedOuterProgram → List String
  | .narrowCW .. => retainedNamesRec
  | .narrowFixedHop .. => Refine.retainedNames

def sel : (p : ShippedOuterProgram) →
    Aiur.Modules.Selection p.prog p.prep.environment.assembly.instances
  | .narrowCW _ _ sel .. => sel
  | .narrowFixedHop _ _ _ _ sel .. => sel

theorem hfind : (p : ShippedOuterProgram) → p.prep.find? p.extName = some p.sel
  | .narrowCW _ _ _ hfind _ => hfind
  | .narrowFixedHop _ _ _ _ _ hfind _ => hfind

theorem hres : (p : ShippedOuterProgram) → p.sel.resolved.name = p.extName
  | .narrowCW _ _ _ _ hres => hres
  | .narrowFixedHop _ _ _ _ _ _ hres => hres

/-- Constructive concrete `StatementRootMirrorProvider` for any `ShippedOuterProgram`,
discharged directly from `NarrowCW.Matches` or `NarrowFixedHop.Matches` (ZERO abstract provider!). -/
theorem provider : (p : ShippedOuterProgram) →
    StatementRootMirrorProvider p.prog p.prep p.extName p.retained
  | .narrowCW _ hm _ hfind hres =>
      StatementRootMirrorProvider.ofNarrowCW hm
        (fun entry hf => by dsimp only [ShippedOuterProgram.prep] at hf; rw [hfind] at hf; cases hf; exact hres)
  | .narrowFixedHop _ hsz _ hm _ hfind hres =>
      StatementRootMirrorProvider.ofNarrowFixedHop hsz hm
        (fun entry hf => by dsimp only [ShippedOuterProgram.prep] at hf; rw [hfind] at hf; cases hf; exact hres)

end ShippedOuterProgram

/-- **Concrete shipped `NarrowCW`/`NarrowFixedHop`-wired outer hop (`ShippedCompressWrapHop`):**
each hop independently picks `NarrowCW` (`CompressWrap::verify_root`) or `NarrowFixedHop predKey`
(`FixedHop::verify_root`) and ANY of the 4 bridge-free `LeanTiling2V1` modes (Option C / Option B
strict × transparent / pinned-VK `--stark-zk`), with **ZERO abstract `StatementRootMirrorProvider`**
and **ZERO `OuterTiling2*MirrorBridge`**. -/
inductive ShippedCompressWrapHop where
  | singleTransparent (shipped : ShippedOuterProgram)
      (balance rejectInactive : Bool) (profile : String) (Pf : Profile) (pre : Preset)
      (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
      (hpre : outerPreset profile = some pre)
      (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
      (T : FixedTrace Goldilocks) (LO : OuterTiling2SingleLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
      (hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true)
      (hT : KeyChecks.fixedTraceOk sys T = true)
      (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
  | mixedStrictTransparent (shipped : ShippedOuterProgram)
      (profile : String) (Pf : Profile) (pre : Preset)
      (hP : outerProfileStrict false profile = some Pf)
      (hpre : outerPreset profile = some pre)
      (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
      (T : FixedTrace Goldilocks) (LO : OuterTiling2MixedLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
      (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
      (hT : KeyChecks.fixedTraceOk sys T = true)
      (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
  | singleZkPinnedVk (shipped : ShippedOuterProgram)
      (profile : String) (vkBytes claims proof : ByteArray)
      (key : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (LO : OuterTiling2SingleLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hacc : outerAccepts true profile vkBytes claims proof = true)
      (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
      (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
      (hT : fixedTraceOkZk sys T = true)
      (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
  | mixedStrictZkPinnedVk (shipped : ShippedOuterProgram)
      (profile : String) (vkBytes claims proof : ByteArray)
      (key : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (LO : OuterTiling2MixedLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
      (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
      (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
      (hT : fixedTraceOkZk sys T = true)
      (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
  | singlePinnedMultiArity (shipped : ShippedOuterProgram)
      (balance : Bool) (Pf : Profile) (pre : Preset)
      (hpre : pre = .balanced ∨ pre = .ultraZk)
      (hS1 : Pf.bounds.shards = 1) (hM0 : Pf.bounds.messages = 0)
      (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
      (T : FixedTrace Goldilocks) (LO : OuterTiling2SingleLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
      (hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true)
  | mixedStrictPinnedMultiArity (shipped : ShippedOuterProgram)
      (balance : Bool) (Pf : Profile) (pre : Preset)
      (hpre : pre = .balanced ∨ pre = .ultraZk)
      (hS1 : Pf.bounds.shards = 1) (hM0 : Pf.bounds.messages = 0)
      (hrej : Pf.rejectInactivePreprocessed = true)
      (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
      (T : FixedTrace Goldilocks) (LO : OuterTiling2MixedLink sys T)
      (hsrc : LO.base.source = shipped.prep.environment.source)
      (hret : tiling2RetainedOkB shipped.retained LO.base = true)
      (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
      (hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true)

namespace ShippedCompressWrapHop

def isTransparent : ShippedCompressWrapHop → Bool
  | .singleTransparent .. => true
  | .mixedStrictTransparent .. => true
  | .singleZkPinnedVk .. => false
  | .mixedStrictZkPinnedVk .. => false
  | .singlePinnedMultiArity .. => true
  | .mixedStrictPinnedMultiArity .. => true

def isPinned : ShippedCompressWrapHop → Bool
  | .singlePinnedMultiArity .. => true
  | .mixedStrictPinnedMultiArity .. => true
  | _ => false

def vkBytes : ShippedCompressWrapHop → ByteArray
  | .singleTransparent _ _ _ _ _ _ _ _ vk .. => vk
  | .mixedStrictTransparent _ _ _ _ _ _ vk .. => vk
  | .singleZkPinnedVk _ _ vk .. => vk
  | .mixedStrictZkPinnedVk _ _ vk .. => vk
  | .singlePinnedMultiArity _ _ _ _ _ _ _ vk .. => vk
  | .mixedStrictPinnedMultiArity _ _ _ _ _ _ _ _ vk .. => vk

/-- Wire any concrete `ShippedCompressWrapHop` (`NarrowCW` or `NarrowFixedHop`) into
`CompressWrapNarrowHop` by plugging `shipped.provider`. -/
def toNarrowHop : ShippedCompressWrapHop → CompressWrapNarrowHop
  | .singleTransparent shipped balance rejectInactive profile Pf pre hP hpre vkBytes key sys T LO
      hsrc hret hdec hsys hk hT hRoot =>
    .singleTransparent {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, balance, rejectInactive, profile,
      Pf, pre, hP, hpre, vkBytes, key, sys, T, LO, hsrc, sel := shipped.sel,
      hfind := shipped.hfind, hres := shipped.hres, hret, hdec, hsys, hk, hT, hRoot }
  | .mixedStrictTransparent shipped profile Pf pre hP hpre vkBytes key sys T LO
      hsrc hret hdec hsys hk hT hRoot =>
    .mixedStrictTransparent {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, profile, Pf, pre, hP, hpre,
      vkBytes, key, sys, T, LO, hsrc, sel := shipped.sel, hfind := shipped.hfind,
      hres := shipped.hres, hret, hdec, hsys, hk, hT, hRoot }
  | .singleZkPinnedVk shipped profile vkBytes claims proof key sys T LO
      hsrc hret hacc hk hdec hsys hT hRoot =>
    .singleZkPinnedVk {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, profile, vkBytes, claims, proof,
      key, sys, T, LO, hsrc, sel := shipped.sel, hfind := shipped.hfind, hres := shipped.hres,
      hret, hacc, hk, hdec, hsys, hT, hRoot }
  | .mixedStrictZkPinnedVk shipped profile vkBytes claims proof key sys T LO
      hsrc hret hacc hk hdec hsys hT hRoot =>
    .mixedStrictZkPinnedVk {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, profile, vkBytes, claims, proof,
      key, sys, T, LO, hsrc, sel := shipped.sel, hfind := shipped.hfind, hres := shipped.hres,
      hret, hacc, hk, hdec, hsys, hT, hRoot }
  | .singlePinnedMultiArity shipped balance Pf pre hpre hS1 hM0 vkBytes key sys T LO
      hsrc hret hdec hsys hkc =>
    .singlePinnedMultiArity {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, balance, Pf, pre, hpre, hS1, hM0,
      vkBytes, key, sys, T, LO, hsrc, sel := shipped.sel, hfind := shipped.hfind,
      hres := shipped.hres, hret, hdec, hsys, hkc }
  | .mixedStrictPinnedMultiArity shipped balance Pf pre hpre hS1 hM0 hrej vkBytes key sys T LO
      hsrc hret hdec hsys hkc =>
    .mixedStrictPinnedMultiArity {
      prog := shipped.prog, prep := shipped.prep, extName := shipped.extName,
      retained := shipped.retained, prov := shipped.provider, balance, Pf, pre, hpre, hS1, hM0, hrej,
      vkBytes, key, sys, T, LO, hsrc, sel := shipped.sel, hfind := shipped.hfind,
      hres := shipped.hres, hret, hdec, hsys, hkc }

theorem toNarrowHop_isTransparent (h : ShippedCompressWrapHop) :
    h.toNarrowHop.isTransparent = h.isTransparent := by
  cases h <;> rfl

/-- Every concrete `ShippedCompressWrapHop` (`NarrowCW` or `NarrowFixedHop`) constructively admits
a bridge-free `CompressWrapNarrowHop.Bound h.toNarrowHop`. -/
theorem toBound (h : ShippedCompressWrapHop) : Nonempty (CompressWrapNarrowHop.Bound h.toNarrowHop) :=
  CompressWrapNarrowHop.toBound h.toNarrowHop

end ShippedCompressWrapHop

end ConstructiveCompressWrapHops

/-! ## Section 3: Inner-Agnostic 3-Stage & 4-Stage Shared-Oracle `CompressWrap` Multi-Hop Master Combinators -/

section CompressWrapMasterCombinators

private theorem multiHopOuterAdv_queryCost_outerHopLoad {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type} (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost outerHopLoad WO) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryCost outerHopLoad
      ((NSAV + ∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) * 2 + WO) := by
  unfold multiHopOuterAdv
  have hRest := (runFinComp_queryBound (fun i : Fin m =>
    (specs (j.succAbove i)).setupO_queryBound)).queryCost outerHopLoad_le
  refine ((hSAV.queryCost outerHopLoad_le).bind fun kAV =>
    hRest.bind fun ksRest =>
      (hWO _).bind fun _ => queryCost_pure _ 0).mono ?_
  omega

private theorem frontendMultiHopOuterAdv_queryCost_outerHopLoad {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type} (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost outerHopLoad WO)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkj : ByteArray) :
    (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF vkj).QueryCost
      outerHopLoad
      ((NSAV + NTF + (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) + NDF) * 2 + WO) := by
  unfold frontendMultiHopOuterAdv
  have h1 := hSAV.queryCost outerHopLoad_le
  have h2 := hSF.queryCost outerHopLoad_le
  have h3 := (runFinComp_queryBound (fun i : Fin m => (specs (j.succAbove i)).setupO_queryBound)).queryCost
    outerHopLoad_le
  have h4 := fun x => (hVF x).queryCost outerHopLoad_le
  refine (h1.bind fun kAV =>
    h2.bind fun rF =>
      h3.bind fun ksRest =>
        (hWO _).bind fun a =>
          (h4 _).bind fun okF => queryCost_pure _ 0).mono ?_
  omega

/-- **3-Stage Shared-Oracle Transparent `(m + 1)`-Hop `CompressWrap`/`FixedHop` × Production
Aggregator × Compiled IxVM Conclusion:** `workO / 2^124 + workI / 2^123 + ∑ κ` (`≤ 123`-bit sum /
`≤ 122`-bit max + `∑ κ`) over ONE shared `ByteAns` random oracle with ZERO `MirrorBridge`. -/
def CompressWrapMultiHopTransparentPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost outerHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **3-Stage Shared-Oracle Heterogeneous `(m + 1)`-Hop `CompressWrap`/`FixedHop` × Production
Aggregator × Compiled IxVM Conclusion:** `workO / 2^123.7 + workI / 2^123 + ∑ κ` (`≤ 123`-bit sum /
`≤ 122`-bit max + `∑ κ`) over ONE shared `ByteAns` random oracle with ZERO `MirrorBridge`. -/
def CompressWrapMultiHopHeterogeneousPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost outerHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **3-Stage Shared-Oracle Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop `CompressWrap`/`FixedHop` ×
Production Aggregator × Compiled IxVM Conclusion:** eliminates `WO` entirely (`123.7 + 123 → 123 / 122`
bits + `∑ κ`) with ZERO `MirrorBridge`. -/
def CompressWrapMultiHopZkPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

private theorem cw_multiHop_prob_union_of_perHop
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (bounds : (i : Fin (m + 1)) → CompressWrapNarrowHop.Bound (hops i))
    {KAV A Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (verI : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → Node)
    (BadI : Node → Log ByteAns → Prop)
    {denom innerBound : ℝ} {workHop : Fin (m + 1) → ℝ}
    (hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
              ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / denom)
    (hInnerProb :
      prob (fun r l => r.2 = true ∧ BadI (rootI r.1) l)
        (experiment verI
          (afterSetup setupAV (multiHopInnerAdv (fun i => (bounds i).spec) adv hopOut))
          rootI) [] ≤ innerBound) :
    prob (fun out l =>
        (∀ i : Fin (m + 1),
          (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
            (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
          BadI (rootI out.1) l))
      (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
    (∑ j : Fin (m + 1), workHop j) / denom + innerBound := by
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (bounds j).spec.verifyO
            ((bounds j).spec.setupO.bind fun kj =>
              (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
                ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) []) ≤
      (∑ j : Fin (m + 1), workHop j) / denom := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / denom := Finset.sum_le_sum fun j _ => hPerHop j
      _ = (∑ j : Fin (m + 1), workHop j) / denom := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : KAV) (a : A),
      ¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
          (fun i => (hops i).preambleOf (hopOut i (kAV, a))) →
      ∃ j : Fin (m + 1), ¬ (bounds j).spec.OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a hNot
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hNot
    refine ⟨j, ?_⟩
    rw [(bounds j).stmt_eq]
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (bounds j).spec.OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _) id⟩) _ _
  have hU := prob_multiHopJoint_union_le
    setupAV (fun i => (bounds i).spec) adv hopOut verI rootI BadI
  exact (hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)

/-- **Master 3-Stage Transparent `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
`124 + 123 → 123 / 122` bits + `∑ κ` over ONE shared `ByteAns` random oracle. -/
theorem compressWrap_threeStage_multihop_transparent_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i, (hops i).isTransparent = true)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → CompressWrapNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (CompressWrapNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / 2 ^ 124 := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_outerHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_124_of_transparent (hTrans j) ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (cw_multiHop_prob_union_of_perHop hops bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ⟨h123, h122⟩ := outer124_add_aggr123_le (wA := workI) hWorkO_nn (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master 3-Stage Heterogeneous `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
`123.7 + 123 → 123 / 122` bits + `∑ κ` over ONE shared `ByteAns` random oracle. -/
theorem compressWrap_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → CompressWrapNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (CompressWrapNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_outerHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_123_7 ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (cw_multiHop_prob_union_of_perHop hops bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le hWorkO_nn
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master 3-Stage Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
eliminates the `WO` outer transcript-load hypothesis entirely (`123.7 + 123 → 123 / 122` bits + `∑ κ`). -/
theorem compressWrap_threeStage_multihop_zk_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨specs, vA, hvA, vV, hvV, hSpecs, hHet⟩ :=
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner
  refine ⟨specs, vA, hvA, vV, hvV, hSpecs, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ hopOut rootI
    hCl WI hWI d
  have hWO : ∀ p, (adv p).QueryCost outerHopLoad (Q * 2) :=
    fun p => (hQ p).queryCost outerHopLoad_le
  have hRes := hHet preparedA argsOf execChildren children calls Class κ hK A adv Q (Q * 2)
    hQ hWO hopOut rootI hCl WI hWI d
  simpa only [hZk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hRes

/-- **4-Stage Shared-Oracle Transparent `(m + 1)`-Hop `CompressWrap`/`FixedHop` Conclusion:**
`workF / 2^124 + workO / 2^124 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 122`-bit max
(**zero bit loss** relative to 3-stage!). -/
def CompressWrapFourStageMultiHopTransparentPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type)
        (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WF WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
        (∀ p, (adv p).QueryCost outerHopLoad WO) →
        ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
          (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
        Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
          (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specs adv outF hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NDF := NTF + NF
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTF + NTO + Q + NDF + NVO
        let W_in : Bool → ℕ := fun b =>
          (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b
        let workF : ℝ :=
          (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + NTF + Q + NDF) + (hops j).verifyQueries +
            ((NS + NTF + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendMultiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Heterogeneous `(m + 1)`-Hop `CompressWrap`/`FixedHop` Conclusion:**
`workF / 2^124 + workO / 2^123.7 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 121`-bit max. -/
def CompressWrapFourStageMultiHopHeterogeneousPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type)
        (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WF WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
        (∀ p, (adv p).QueryCost outerHopLoad WO) →
        ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
          (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
        Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
          (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specs adv outF hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NDF := NTF + NF
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTF + NTO + Q + NDF + NVO
        let W_in : Bool → ℕ := fun b =>
          (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b
        let workF : ℝ :=
          (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + NTF + Q + NDF) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + NTF + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendMultiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop `CompressWrap`/`FixedHop`
Conclusion:** eliminates `WO` entirely (`124 + 123.7 + 123 → 123 / 121` bits + `∑ κ`). -/
def CompressWrapFourStageMultiHopZkPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2CompressWrapMirrorLenientHolds (hops i).extName (hops i).base
          ((hops i).preambleOf cp)) ∧
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type)
        (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WF : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
        ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
          (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
        Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
          (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specs adv outF hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NDF := NTF + NF
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTF + NTO + Q + NDF + NVO
        let W_in : Bool → ℕ := fun b =>
          (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b
        let workF : ℝ :=
          (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + NTF + Q + NDF) + (hops j).verifyQueries : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendMultiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in

/-- **Master 4-Stage Transparent `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
`124 + 124 + 123 → 123 / 122` bits (zero bit loss!) over ONE shared `ByteAns` random oracle. -/
theorem compressWrap_fourStage_multihop_transparent_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFrontProb⟩ := hFront
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → CompressWrapNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (CompressWrapNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WF WO hQ hWF hWO
    outF hopOut rootI hCl WI hWI d NS NDF NTO NVO Q_in W_in workF workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hSF : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hVF : ∀ x, (verifyMF x).QueryBound NDF := hvF.2
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerQB :
      ∀ k, (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut k).QueryBound Q_in := by
    intro k
    have hB := frontendMultiHopInnerAdv_queryBound hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs hQ outF hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
        (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut) rootI := by
    have hL := frontendMultiHopInnerAdv_loadBounded hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs (aiurProfile kA) (aiurProfile kV) hWI outF hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
      (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontQ : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryBound (NS + NTO + Q) := by
    intro vkF
    simpa only [hNTO_eq] using frontendMultiHopFrontAdv_queryBound hNS_QB specs hQ vkF
  have hFrontW : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryCost (transcriptLoad .v6Batch ((aiurProfile keyF).bounds.shards + 1))
        ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF) := by
    intro vkF
    simpa only [hNTO_eq] using
      frontendMultiHopFrontAdv_queryCost_v6Batch hNS_QB specs
        ((aiurProfile keyF).bounds.shards + 1) hWF vkF
  have hFProb :=
    (hFrontProb ((Digest × Digest) × ((Fin (m + 1) → Digest) × A))
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv)
      (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
      hFrontQ hFrontW (fun p => outF (p.1, p.2.2))).1
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (frontendMultiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] ≤
      workHop j / 2 ^ 124 := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hAdvQ : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryBound
          (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryBound j hNS_QB hSF (fun r => encodeKey (keyWith keyF r))
          hVF specs hQ outF vkj
    have hAdvW : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryCost
          outerHopLoad
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryCost_outerHopLoad j hNS_QB hSF
          (fun r => encodeKey (keyWith keyF r)) hVF specs hWO outF vkj
    have hBnd := (bounds j).sound_124_of_transparent (hTrans j)
      (((Digest × Digest) × Digest) × (A × Bool))
      (frontendMultiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF)
      _ _ hAdvQ hAdvW (fun p => hopOut j (p.1.1, p.2.1))
    have hSum : (hops j).setupQueries + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hNum :
        ((hops j).setupQueries +
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF)) +
          (hops j).verifyQueries +
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) =
        (NTO + NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q + NDF) +
          (hops j).verifyQueries +
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      omega
    refine le_trans hBnd ?_
    dsimp only [workHop]
    rw [hNum]
  have hMapEvent :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ i : Fin (m + 1),
              ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] := by
    refine prob_mono (fun out l ⟨hFacc, hOacc, hIacc, hDisj⟩ =>
      ⟨hFacc, hOacc, hIacc, ?_⟩) _ _
    rcases hDisj with hNotM | hFBad | hTreeBad
    · left
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hNotM
      refine ⟨j, ?_⟩
      dsimp only [specs]
      rw [(bounds j).stmt_eq]
      exact hj
    · exact Or.inr (Or.inl hFBad)
    · exact Or.inr (Or.inr hTreeBad)
  have hUnion := prob_frontendMultiHopJoint_compose_union_le hΩ rowCapF keyF sysF TF
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    verifyMF specs adv outF hopOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
    (fun n₀ l => hFullImp ch n₀ d l)
  have hSumO :
      (∑ j : Fin (m + 1), workHop j / (2 : ℝ) ^ 124) = workO / (2 : ℝ) ^ 124 :=
    (Finset.sum_div Finset.univ workHop ((2 : ℝ) ^ 124)).symm
  have hMain :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have h1 := (hMapEvent.trans hUnion).trans
      (add_le_add (add_le_add hFProb ((Finset.sum_le_sum fun j _ => hPerHop j).trans_eq hSumO))
        hInnerProb)
    linarith
  have hwF : 0 ≤ workF := Nat.cast_nonneg _
  have hwO : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwI : 0 ≤ workI := Nat.cast_nonneg _
  have ⟨hSum123, hMax122⟩ := front124_outer124_aggr123_le hwF hwO hwI
  refine ⟨hMain, ?_, ?_⟩
  · linarith
  · linarith

/-- **Master 4-Stage Heterogeneous `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
`124 + 123.7 + 123 → 123 / 121` bits over ONE shared `ByteAns` random oracle. -/
theorem compressWrap_fourStage_multihop_heterogeneous_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFrontProb⟩ := hFront
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → CompressWrapNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (CompressWrapNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WF WO hQ hWF hWO
    outF hopOut rootI hCl WI hWI d NS NDF NTO NVO Q_in W_in workF workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hSF : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hVF : ∀ x, (verifyMF x).QueryBound NDF := hvF.2
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerQB :
      ∀ k, (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut k).QueryBound Q_in := by
    intro k
    have hB := frontendMultiHopInnerAdv_queryBound hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs hQ outF hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
        (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut) rootI := by
    have hL := frontendMultiHopInnerAdv_loadBounded hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs (aiurProfile kA) (aiurProfile kV) hWI outF hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
      (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontQ : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryBound (NS + NTO + Q) := by
    intro vkF
    simpa only [hNTO_eq] using frontendMultiHopFrontAdv_queryBound hNS_QB specs hQ vkF
  have hFrontW : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryCost (transcriptLoad .v6Batch ((aiurProfile keyF).bounds.shards + 1))
        ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF) := by
    intro vkF
    simpa only [hNTO_eq] using
      frontendMultiHopFrontAdv_queryCost_v6Batch hNS_QB specs
        ((aiurProfile keyF).bounds.shards + 1) hWF vkF
  have hFProb :=
    (hFrontProb ((Digest × Digest) × ((Fin (m + 1) → Digest) × A))
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv)
      (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
      hFrontQ hFrontW (fun p => outF (p.1, p.2.2))).1
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (frontendMultiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hAdvQ : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryBound
          (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryBound j hNS_QB hSF (fun r => encodeKey (keyWith keyF r))
          hVF specs hQ outF vkj
    have hAdvW : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryCost
          outerHopLoad
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryCost_outerHopLoad j hNS_QB hSF
          (fun r => encodeKey (keyWith keyF r)) hVF specs hWO outF vkj
    have hBnd := (bounds j).sound_123_7
      (((Digest × Digest) × Digest) × (A × Bool))
      (frontendMultiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF)
      _ _ hAdvQ hAdvW (fun p => hopOut j (p.1.1, p.2.1))
    have hSum : (hops j).setupQueries + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hNum :
        ((hops j).setupQueries +
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
          else 0) =
        (NTO + NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q + NDF) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
          else 0) := by
      omega
    refine le_trans hBnd ?_
    dsimp only [workHop]
    rw [hNum]
  have hMapEvent :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ i : Fin (m + 1),
              ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] := by
    refine prob_mono (fun out l ⟨hFacc, hOacc, hIacc, hDisj⟩ =>
      ⟨hFacc, hOacc, hIacc, ?_⟩) _ _
    rcases hDisj with hNotM | hFBad | hTreeBad
    · left
      obtain ⟨j, hj⟩ := Classical.not_forall.mp hNotM
      refine ⟨j, ?_⟩
      dsimp only [specs]
      rw [(bounds j).stmt_eq]
      exact hj
    · exact Or.inr (Or.inl hFBad)
    · exact Or.inr (Or.inr hTreeBad)
  have hUnion := prob_frontendMultiHopJoint_compose_union_le hΩ rowCapF keyF sysF TF
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    verifyMF specs adv outF hopOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
    (fun n₀ l => hFullImp ch n₀ d l)
  have hSumO :
      (∑ j : Fin (m + 1), workHop j / (2 : ℝ) ^ (123.7 : ℝ)) = workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    (Finset.sum_div Finset.univ workHop ((2 : ℝ) ^ (123.7 : ℝ))).symm
  have hMain :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds (fun i => (hops i).extName) (fun i => (hops i).base)
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have h1 := (hMapEvent.trans hUnion).trans
      (add_le_add (add_le_add hFProb ((Finset.sum_le_sum fun j _ => hPerHop j).trans_eq hSumO))
        hInnerProb)
    linarith
  have hwF : 0 ≤ workF := Nat.cast_nonneg _
  have hwO : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwI : 0 ≤ workI := Nat.cast_nonneg _
  have ⟨hSum123, hMax121⟩ := front124_outer123_7_aggr123_le hwF hwO hwI
  refine ⟨hMain, ?_, ?_⟩
  · linarith
  · linarith

/-- **Master 4-Stage Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop `CompressWrap`/`FixedHop` Combinator:**
eliminates `WO` entirely (`124 + 123.7 + 123 → 123 / 121` bits + `∑ κ`). -/
theorem compressWrap_fourStage_multihop_zk_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV, hSpecs, hHet⟩ :=
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner hFullImp
  refine ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV, hSpecs, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WF hQ hWF
    outF hopOut rootI hCl WI hWI d
  have hWO : ∀ p, (adv p).QueryCost outerHopLoad (Q * 2) :=
    fun p => (hQ p).queryCost outerHopLoad_le
  have hRes := hHet preparedA argsOf execChildren children calls Class κ hK A adv Q WF (Q * 2)
    hQ hWF hWO outF hopOut rootI hCl WI hWI d
  simpa only [hZk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hRes

end CompressWrapMasterCombinators


/-! ## Section 4: Complete 3-Stage `CompressWrap`/`FixedHop` Multi-Hop E2E Matrix (72 Capstones) -/

section ThreeStageCompressWrapMatrix

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric false rowCap fuelEraseMin
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      0 constFold = true)
  (s₀ : Digest)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀


section Catalog3

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
    (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)

include hWf hStep

/-! ### 3-Stage Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops

/-! ### 3-Stage Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops

end FixedIxvm

end Catalog3


section DynamicLink3

variable
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

include hDLTrace

/-! ### 3-Stage Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops

/-! ### 3-Stage Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops

end FixedIxvm

end DynamicLink3


section LinkedCheckEnv3

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidLinked : _root_.Address → (_root_.Address → Prop) →
    (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
    (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

include hWf hStep

/-! ### 3-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops

/-! ### 3-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops

end FixedIxvm

end LinkedCheckEnv3


section ShardedTopo3

variable
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)

/-! ### 3-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops

/-! ### 3-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_transparent_pcd_compose hops hTrans hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hTrans

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopTransparentPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hTrans

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_zk_pcd_compose hops hZk hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hZk

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopZkPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hZk

/-- **3-Stage Arbitrary `(m + 1)`-Hop `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    compressWrap_threeStage_multihop_heterogeneous_pcd_compose hops hInner⟩

/-- **3-Stage 4-Hop (`compactFourHops = 4`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops

/-- **3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops

/-- **Concrete Shipped 3-Stage Arbitrary `(m + 1)`-Hop `NarrowCW`/`NarrowFixedHop` Heterogeneous
(Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits) (`TopoShardOrdered`
Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator):**
wired directly from `Refine.Outer.NarrowCW.Matches` and `Refine.Outer.NarrowFixedHop.Matches`
with **ZERO abstract `StatementRootMirrorProvider`** and **ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_ixvm_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (fun i => (hops i).toNarrowHop) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog (fun i => (hops i).toNarrowHop)

/-- **Concrete Shipped 3-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) `NarrowCW`/`NarrowFixedHop`
Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `122` to `123` bits)
(`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten
Aggregator):** wired directly from `Refine.Outer.NarrowCW.Matches` and
`Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract `StatementRootMirrorProvider`** and
**ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) (fun i => (hops i).toNarrowHop) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog (fun i => (hops i).toNarrowHop)

end FixedIxvm

end ShardedTopo3

end ThreeStageCompressWrapMatrix


/-! ## Section 5: Complete 4-Stage `Frontend → IxonLite → Compiled IxVM → Aggregation → CompressWrap`/`FixedHop` Multi-Hop E2E Matrix (72 Capstones) -/

section FourStageCompressWrapMatrix

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric false rowCap fuelEraseMin
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      0 constFold = true)
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hbaseF : Pinned.keyedBaseOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
  (hTF : KeyChecks.fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
  (hqpowF : keyF.params.queryPowBits = 20)
  (s₀ : Digest)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hblF hqnF hqpowF s₀


section Catalog4

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
    (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)

include hWf hStep

/-! ### 4-Stage Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops

/-! ### 4-Stage Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops

end FixedIxvm

end Catalog4


section DynamicLink4

variable
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

include hDLTrace

/-! ### 4-Stage Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops

/-! ### 4-Stage Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops

end FixedIxvm

end DynamicLink4


section LinkedCheckEnv4

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidLinked : _root_.Address → (_root_.Address → Prop) →
    (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
    (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

include hWf hStep

/-! ### 4-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops

/-- **Concrete Shipped 4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite →
Compiled IxVM → `NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production
Handwritten Aggregator (`MultiStark.aggregateProgram`)):** wired directly from
`Refine.Outer.NarrowCW.Matches` and `Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract
`StatementRootMirrorProvider`** and **ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
    (fun i => (hops i).toNarrowHop)

/-! ### 4-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops

/-- **Concrete Shipped 4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite →
Compiled IxVM → `NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C, `121` to `123` bits) (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production
Fixed-Leaf-VK Handwritten Aggregator):** wired directly from `Refine.Outer.NarrowCW.Matches` and
`Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract `StatementRootMirrorProvider`** and
**ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (fun i => (hops i).toNarrowHop)

end FixedIxvm

end LinkedCheckEnv4


section ShardedTopo4

variable
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)

/-! ### 4-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hops

/-- **Concrete Shipped 4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM →
`NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C,
`121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production
Handwritten Aggregator (`MultiStark.aggregateProgram`)):** wired directly from
`Refine.Outer.NarrowCW.Matches` and `Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract
`StatementRootMirrorProvider`** and **ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep (fun i => (hops i).toNarrowHop)

/-- **Concrete Shipped 4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite →
Compiled IxVM → `NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` ×
Production Handwritten Aggregator (`MultiStark.aggregateProgram`)):** wired directly from
`Refine.Outer.NarrowCW.Matches` and `Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract
`StatementRootMirrorProvider`** and **ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep (fun i => (hops i).toNarrowHop)

/-! ### 4-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront hops hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hTrans

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Transparent (Options B & C, `122` to `123` bits, zero bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hTrans

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront hops hZk hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin compactFourHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hZk

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Pure Pinned-VK `--stark-zk` (Options B & C, zero `WO`, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop)
    (hZk : ∀ i : Fin maxAiurHops, (hops i).isTransparent = false) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hZk

/-- **4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage 4-Hop (`compactFourHops = 4`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops

/-- **4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite → Compiled IxVM → `CompressWrap`/`FixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)):** ZERO `OuterTiling2*MirrorBridge`. -/
theorem compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → CompressWrapNarrowHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops

/-- **Concrete Shipped 4-Stage Arbitrary `(m + 1)`-Hop Frontend → IxonLite → Compiled IxVM →
`NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C,
`121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production
Fixed-Leaf-VK Handwritten Aggregator):** wired directly from `Refine.Outer.NarrowCW.Matches` and
`Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract `StatementRootMirrorProvider`** and
**ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog (fun i => (hops i).toNarrowHop)

/-- **Concrete Shipped 4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite →
Compiled IxVM → `NarrowCW`/`NarrowFixedHop` Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C, `121` to `123` bits) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` ×
Production Fixed-Leaf-VK Handwritten Aggregator):** wired directly from
`Refine.Outer.NarrowCW.Matches` and `Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract
`StatementRootMirrorProvider`** and **ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog (fun i => (hops i).toNarrowHop)

/-- **Concrete Shipped 4-Stage 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Frontend → IxonLite →
Compiled IxVM → `NarrowCW`/`NarrowFixedHop` Transparent (Options B & C, `122` to `123` bits, zero
bit loss) (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK
Handwritten Aggregator):** wired directly from `Refine.Outer.NarrowCW.Matches` and
`Refine.Outer.NarrowFixedHop.Matches` with **ZERO abstract `StatementRootMirrorProvider`** and
**ZERO `OuterTiling2*MirrorBridge`**. -/
theorem compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ShippedCompressWrapHop)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (fun i => (hops i).toNarrowHop)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (fun i => (hops i).toNarrowHop)
    (fun i => (hops i).toNarrowHop_isTransparent.trans (hTrans i))

end FixedIxvm

end ShardedTopo4

end FourStageCompressWrapMatrix


/-! ## Section 5B: Kernel-Checked Non-Vacuity Inhabitation Witnesses (`k = 2` `hClose` & Pinned Multi-Arity Unsegmented-ROM Keys)

Proves unconditionally (zero hypotheses) that a concrete `k = 2` chain satisfies BOTH branches of
`compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64`'s `hClose` key hypotheses:
- Hop `0` (`i.val = 0`): a concrete inner binary segmented-ROM key (`nonvacuousInnerBinaryKey`)
  passing `Pinned.keyOk = true`, `Pinned.keyHasUnsegmentedRom = false`, and
  `FixedTables.programKeyBoundsOk = true`;
- Hop `1` (`0 < i.val`): a concrete `Periodic.Compact`-like unsegmented-ROM pinned multi-arity
  intermediate key (`nonvacuousPinnedOuterKey`, for BOTH `.balanced` at `L = 8` and `.ultraZk` at
  `L = 10`) with `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`, `toSystem = none`
  (`stage1Pinning = true`), `toPinnedSystem = some sys`, `P.bounds.shards = 1`,
  `P.bounds.messages = 0`, `KeyChecks.pinnedSysOk = true`, `KeyChecks.pinnedGateOk = true`, and
  `P.keyChecksPinnedImported = true`, plus explicit BLAKE3 VK-hash chaining
  `(_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i`. -/

section NonVacuityK2

private theorem nat_log2_two_pow_cw (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => rw [Nat.log2_def]; simp
  | succ k ih =>
    rw [Nat.log2_def]
    have hge : 2 ^ (k + 1) ≥ 2 := by
      have := Nat.one_le_two_pow (n := k)
      rw [Nat.pow_succ]; omega
    simp only [hge, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

private theorem nat_log2_16_cw : Nat.log2 16 = 4 := by
  simpa only [Nat.reducePow] using nat_log2_two_pow_cw 4

private theorem securityOk_of_le_roundBudget_cw {x : ℕ} (hx : x ≤ Pinned.roundBudget) :
    Cryptix.CertiFRI.Stark.Admissible.securityOk Goldilocks.order 3 x = true := by
  unfold Cryptix.CertiFRI.Stark.Admissible.securityOk
  have h1 : 4 * 2 ^ 128 * x ≤ 4 * 2 ^ 128 * Pinned.roundBudget := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 128 * Pinned.roundBudget ≤ 3 * Goldilocks.order ^ 3 := by decide
  simp only [decide_eq_true_eq]
  exact h1.trans h2

private theorem foldr_max_le_of_forall_cw {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le M
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Concrete `Periodic.Compact`-like unsegmented-ROM circuit (`preprocessedHeight = 16`,
`mainWidth = 2`, and a lookup whose `args` reference a `Main` column), so
`Pinned.keyHasUnsegmentedRom = true`. -/
def nonvacuousCompactKeyCircuit : Cryptix.CertiFRI.P3.Wire.KeyCircuit where
  mainWidth := 2
  preprocessedWidth := 1
  preprocessedHeight := 16
  maxConstraintDegree := 2
  lookupGroupSize := 1
  lookupPrefixLen := 2
  graph := {
    nodes := #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 1),
      Cryptix.CertiFRI.Stark.Node.var ⟨.main, false, 0⟩]
    zeros := #[]
    lookups := #[{ multiplicity := 0, args := #[0, 1] }]
  }

/-- Concrete fixed trace for `nonvacuousCompactKeyCircuit` (`16` rows × `1` preprocessed column). -/
def nonvacuousCompactFixedTrace : FixedTrace Goldilocks :=
  #[Array.replicate 16 #[Goldilocks.ofNat 0]]

/-- Concrete pinned (`stage1Pinning = true`) header parameters for any EP1 `FriParams`. -/
def nonvacuousPinnedParams (fri : FriParams) : Cryptix.CertiFRI.P3.Wire.KeyParams where
  logBlowup := fri.logBlowup
  capHeight := 0
  logFinalPolyLen := fri.logFinalPolyLen
  maxLogArity := fri.maxLogArity
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  stage1Pinning := true

/-- Concrete pinned system for `nonvacuousCompactKeyCircuit`. -/
def nonvacuousPinnedSystem (fri : FriParams) (c : Option Digest := some default) :
    System Goldilocks Digest where
  circuits := #[nonvacuousCompactKeyCircuit.toCircuit]
  preprocessedCommit := c
  preprocessedIndices := #[some 0]
  fri := fri
  maxLogDegree := 32 - fri.logBlowup

/-- Concrete pinned multi-arity intermediate-hop wire key (`stage1Pinning = true`,
unsegmented-ROM circuit, exact recomputed fixed root). -/
def nonvacuousPinnedOuterKey (fri : FriParams) : Key where
  vkDigest := Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0]
  params := nonvacuousPinnedParams fri
  circuits := #[nonvacuousCompactKeyCircuit]
  preprocessedCommit := some #[FixedKeygen.fixedRoot (nonvacuousPinnedSystem fri) nonvacuousCompactFixedTrace]
  preprocessedIndices := #[some 0]

/-- Concrete 1-shard pinned intermediate-hop `Profile` (`shards = 1`, `messages = 0`,
`stage1Pinning = true`, `zk = false`, `rejectInactivePreprocessed = true`). -/
def nonvacuousPinnedOuterProfile (fri : FriParams) (listSize : ℕ) : Profile where
  fri := fri
  bounds := { outerBounds with rows := 256, lookupRows := 256 }
  listSize := listSize
  zk := false
  stage1Pinning := true
  statementChecks := false
  rejectInactivePreprocessed := true

theorem nonvacuousCompactKeyCircuit_hasUnsegmentedRom :
    Pinned.keyCircuitHasUnsegmentedRomPull nonvacuousCompactKeyCircuit = true := by
  decide +kernel

theorem nonvacuousPinnedOuterKey_hasUnsegmentedRom (fri : FriParams) :
    Pinned.keyHasUnsegmentedRom (nonvacuousPinnedOuterKey fri) = true := by
  simp [Pinned.keyHasUnsegmentedRom, nonvacuousPinnedOuterKey,
    nonvacuousCompactKeyCircuit_hasUnsegmentedRom]

theorem nonvacuousPinnedOuterKey_not_keyOk_balanced :
    Pinned.keyOk (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced) = false := by
  simp [Pinned.keyOk, Pinned.keyFloorOk, Aiur.meetsInnerProvedPreset, nonvacuousPinnedOuterKey,
    nonvacuousPinnedParams, FriParams.compact400KBBalanced]

theorem nonvacuousPinnedOuterKey_not_keyOk_ultraZk :
    Pinned.keyOk (nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk) = false := by
  simp [Pinned.keyOk, Pinned.keyFloorOk, Aiur.meetsInnerProvedPreset, nonvacuousPinnedOuterKey,
    nonvacuousPinnedParams, FriParams.ultraCompact400KBZk]

theorem nonvacuousPinnedOuterKey_toSystem_none (fri : FriParams) :
    (nonvacuousPinnedOuterKey fri).toSystem = none := by
  simp [Key.toSystem, nonvacuousPinnedOuterKey, nonvacuousPinnedParams]

theorem nonvacuousPinnedOuterKey_toPinnedSystem (fri : FriParams) :
    (nonvacuousPinnedOuterKey fri).toPinnedSystem =
      some (nonvacuousPinnedSystem fri
        (some (FixedKeygen.fixedRoot (nonvacuousPinnedSystem fri) nonvacuousCompactFixedTrace))) := by
  simp [Key.toPinnedSystem, Key.buildSystem, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams,
    nonvacuousPinnedOuterKey, nonvacuousPinnedParams, nonvacuousPinnedSystem,
    Cryptix.CertiFRI.P3.Wire.twoAdicity]

theorem nonvacuousCompactKeyCircuit_wireOk : nonvacuousCompactKeyCircuit.wireOk = true := by
  simp [Cryptix.CertiFRI.P3.Wire.KeyCircuit.wireOk, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.nodeWireOk, Cryptix.CertiFRI.P3.Wire.lookupWireOk]

theorem nonvacuousCompactKeyCircuit_validate :
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate 4 nonvacuousCompactKeyCircuit = some 0 := by
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hqf : ∀ k, nonvacuousCompactKeyCircuit.graph.quotientFitsAt 1 1 k = true := by
    intro k
    have hsweep : Cryptix.CertiFRI.Stark.Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1)
        nonvacuousCompactKeyCircuit.graph.nodes = #[0, 2 ^ k - 1] := by
      unfold Cryptix.CertiFRI.Stark.Admissible.sweepDeg
      rw [← Array.foldl_toList]
      simp [nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.Stark.Admissible.nodeDeg]
    have harg : Cryptix.CertiFRI.Stark.Model.lookupArgDeg #[0, 2 ^ k - 1]
        { multiplicity := 0, args := #[0, 1] } = 2 ^ k - 1 := by
      unfold Cryptix.CertiFRI.Stark.Model.lookupArgDeg
      rw [← Array.foldl_toList]
      simp
    unfold Cryptix.CertiFRI.Stark.Graph.quotientFitsAt
    dsimp only
    rw [hsweep]
    simp [nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.Stark.lookupGroups,
      Cryptix.CertiFRI.Stark.Model.lookupGroupFits, harg]
    have := Nat.two_pow_pos k; omega
  have hrec : Cryptix.CertiFRI.P3.Wire.recomputeDegrees? nonvacuousCompactKeyCircuit.graph.nodes =
      some #[0, 1] := rfl
  have hctx : nonvacuousCompactKeyCircuit.contextsOk = true := by
    simp [Cryptix.CertiFRI.P3.Wire.KeyCircuit.contextsOk, nonvacuousCompactKeyCircuit, List.range']
  have hld : nonvacuousCompactKeyCircuit.lookupDegree #[0, 1] = 2 := by
    simp [Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupDegree, nonvacuousCompactKeyCircuit]
  unfold Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate
  rw [hrec, hctx]
  simp [nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.nodeBoundsOk,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.quotientDegree, Cryptix.CertiFRI.Stark.Graph.quotientFits,
    Cryptix.CertiFRI.P3.Wire.maxLookupGroup, Cryptix.CertiFRI.P3.Wire.twoAdicity, hnp1]
  refine ⟨by decide, hld, fun k _ => ?_⟩
  simpa [nonvacuousCompactKeyCircuit] using hqf k

theorem nonvacuousPinnedOuterKey_wireOk (fri : FriParams)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536) :
    (nonvacuousPinnedOuterKey fri).wireOk = true := by
  simp [Key.wireOk, Cryptix.CertiFRI.P3.Wire.KeyParams.wireOk, nonvacuousPinnedOuterKey,
    nonvacuousPinnedParams, nonvacuousCompactKeyCircuit_wireOk, h1, h2, h3, h4, h5, h6]

theorem nonvacuousPinnedOuterKey_check (fri : FriParams) (hlb : fri.logBlowup = 4)
    (hok : (nonvacuousPinnedParams fri).ok = true) :
    (nonvacuousPinnedOuterKey fri).check = true := by
  unfold Key.check
  have hmap : (nonvacuousPinnedOuterKey fri).circuits.mapM
      (Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate (nonvacuousPinnedOuterKey fri).params.logBlowup) =
      some #[0] := by
    simp [nonvacuousPinnedOuterKey, nonvacuousPinnedParams, hlb, nonvacuousCompactKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨hok, ?_, ?_⟩
  · change (Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0] ==
      Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0]) = true
    exact beq_self_eq_true _
  · unfold Key.trailerOk
    simp [nonvacuousPinnedOuterKey, nonvacuousPinnedParams, nonvacuousCompactKeyCircuit, hlb,
      nat_log2_16_cw]

theorem nonvacuousPinnedSystem_fixedTraceOk (fri : FriParams) (hlb : fri.logBlowup = 4)
    (c : Option Digest) :
    KeyChecks.fixedTraceOk (nonvacuousPinnedSystem fri c) nonvacuousCompactFixedTrace = true := by
  unfold KeyChecks.fixedTraceOk
  simp [nonvacuousPinnedSystem, nonvacuousCompactFixedTrace, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, hlb, nat_log2_16_cw, FixedKeygen.fixedRows]
  refine ⟨by decide, ?_⟩
  change (Array.replicate 16 #[Goldilocks.ofNat 0]).all (fun a => a.size == 1) = true
  rw [Array.all_eq_true]
  intro i _
  simp

theorem nonvacuousPinnedSystem_admissible (fri : FriParams) (hlb : fri.logBlowup = 4)
    (c : Option Digest) :
    (nonvacuousPinnedSystem fri c).admissible = true := by
  have hpref : Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen
      #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 1),
        Cryptix.CertiFRI.Stark.Node.var ⟨.main, false, 0⟩] = 2 := by
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp [Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain]
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp [Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain]
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp
  unfold System.admissible Cryptix.CertiFRI.Stark.Admissible.fixedOk Cryptix.CertiFRI.Stark.Admissible.heightOk
    Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk
  simp [nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, hlb, nat_log2_16_cw, hpref]

theorem nonvacuousPinnedSystem_constraintsPlainOk (fri : FriParams) (c : Option Digest) :
    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (nonvacuousPinnedSystem fri c) = true := by
  unfold Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk
  simp [nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.Stark.Admissible.circuitZerosPlainOk]

theorem nonvacuousPinnedSystem_mainWidthOk (fri : FriParams) (c : Option Digest) :
    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (nonvacuousPinnedSystem fri c) = true := by
  unfold Cryptix.CertiFRI.Stark.Admissible.mainWidthOk
  simp [nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit]

theorem nonvacuousPinnedSystem_zetaBound_le (fri : FriParams) (hlb : fri.logBlowup = 4)
    (c : Option Digest) :
    Cryptix.CertiFRI.Stark.Admissible.zetaBound (nonvacuousPinnedSystem fri c) ≤ 2 ^ 30 := by
  unfold Cryptix.CertiFRI.Stark.Admissible.zetaBound
  simp only [nonvacuousPinnedSystem, hlb, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Nat.max_zero]
  refine foldr_max_le_of_forall_cw fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  have hkle : k ≤ 28 := by
    have := List.mem_range.mp hk; omega
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hmax : ∀ d1 d2, Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg d1 d2
      #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 1),
        Cryptix.CertiFRI.Stark.Node.var ⟨.main, false, 0⟩] = d1 := by
    intro d1 d2
    unfold Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg Cryptix.CertiFRI.Stark.Admissible.sweepDeg
    rw [← Array.foldl_toList]
    simp [Cryptix.CertiFRI.Stark.Admissible.nodeDeg]
  simp [Cryptix.CertiFRI.Stark.Admissible.zetaDegree, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.Stark.Circuit.quotientDegree, hmax, hnp1]
  have hpow : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) hkle
  have : 2 ^ 30 = 4 * 2 ^ 28 := by ring
  omega

theorem nonvacuousPinnedSystem_pinningOk (fri : FriParams) (hlb : fri.logBlowup = 4)
    (L : ℕ) (hL : L ≤ 10) (c : Option Digest) :
    Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 L
      (nonvacuousPinnedOuterProfile fri L).bounds (nonvacuousPinnedSystem fri c) = true := by
  have hz : Cryptix.CertiFRI.Stark.Admissible.zetaBound (nonvacuousPinnedSystem fri c) ≤ 2 ^ 30 :=
    nonvacuousPinnedSystem_zetaBound_le fri hlb c
  have hitem : Cryptix.CertiFRI.Stark.Admissible.rowItemBound
      (nonvacuousPinnedOuterProfile fri L).bounds = 260 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.rowItemBound, nonvacuousPinnedOuterProfile, outerBounds]
  have hlen : Cryptix.CertiFRI.Stark.Admissible.lenBound (nonvacuousPinnedSystem fri c)
      (nonvacuousPinnedOuterProfile fri L).bounds = 64 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.lenBound, nonvacuousPinnedSystem, nonvacuousPinnedOuterProfile,
      outerBounds, nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit]
  have hcon : Cryptix.CertiFRI.Stark.Admissible.constraintBound (nonvacuousPinnedSystem fri c) 3 = 3 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.constraintBound, nonvacuousPinnedSystem,
      nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
      Cryptix.CertiFRI.P3.Wire.KeyCircuit.constraintCount, Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupGroups,
      Cryptix.CertiFRI.Stark.lookupGroups]
  have hcos : Cryptix.CertiFRI.Stark.Admissible.cosetBound (nonvacuousPinnedSystem fri c) = 8 * 2 ^ 32 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.cosetBound, nonvacuousPinnedSystem, hlb]
  have hbmax : Cryptix.CertiFRI.Stark.Admissible.boundsMax (nonvacuousPinnedSystem fri c)
      (nonvacuousPinnedOuterProfile fri L).bounds = 64 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, nonvacuousPinnedSystem, nonvacuousPinnedOuterProfile,
      outerBounds, hlb]
  have hch : L * (L - 1) / 2 ≤ 45 := by
    have : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨
           L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold Cryptix.CertiFRI.Stark.Admissible.pinningOk
  rw [hitem, hlen, hcon, hcos, hbmax]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by decide⟩
  · exact securityOk_of_le_roundBudget_cw (by
      have h1 : L * (3 - 1) ≤ 10 * 2 := by nlinarith
      exact h1.trans (show 10 * 2 ≤ Pinned.roundBudget by decide))
  · exact securityOk_of_le_roundBudget_cw (by
      have h1 : L * Cryptix.CertiFRI.Stark.Admissible.zetaBound (nonvacuousPinnedSystem fri c) +
          8 * 2 ^ 32 ≤ 10 * 2 ^ 30 + 8 * 2 ^ 32 := by nlinarith
      exact h1.trans (show 10 * 2 ^ 30 + 8 * 2 ^ 32 ≤ Pinned.roundBudget by decide))
  · exact securityOk_of_le_roundBudget_cw (by
      have hrows : (nonvacuousPinnedOuterProfile fri L).bounds.rows = 256 := rfl
      rw [hrows]
      have h1 : L * (L - 1) / 2 * 256 ≤ 45 * 256 := by nlinarith
      exact h1.trans (show 45 * 256 ≤ Pinned.roundBudget by decide))
  · exact securityOk_of_le_roundBudget_cw (by decide)
  · exact securityOk_of_le_roundBudget_cw (by decide)

theorem nonvacuousPinnedOuterKey_keyChecksPinnedImported (fri : FriParams) (pre : Preset) (L : ℕ)
    (hlb : fri.logBlowup = 4) (hok : (nonvacuousPinnedParams fri).ok = true)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536)
    (hpin : pre.pinned = true) (hfri : pre.friOk (nonvacuousPinnedOuterProfile fri L) = true)
    (hL : pre.listBound = L) (hLle : L ≤ 10) :
    (nonvacuousPinnedOuterProfile fri L).keyChecksPinnedImported
      pre (Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey fri))
      nonvacuousCompactFixedTrace false true = true := by
  have hwire : (nonvacuousPinnedOuterKey fri).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk fri h1 h2 h3 h4 h5 h6
  have hchk : (nonvacuousPinnedOuterKey fri).check = true :=
    nonvacuousPinnedOuterKey_check fri hlb hok
  have hdec : decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey fri)) =
      some (nonvacuousPinnedOuterKey fri) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey (nonvacuousPinnedOuterKey fri)
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire) hchk
  have hsys := nonvacuousPinnedOuterKey_toPinnedSystem fri
  set d := FixedKeygen.fixedRoot (nonvacuousPinnedSystem fri) nonvacuousCompactFixedTrace
  have hfr : FixedKeygen.fixedRoot (nonvacuousPinnedSystem fri (some d))
      nonvacuousCompactFixedTrace = d := rfl
  unfold Profile.keyChecksPinnedImported
  rw [hdec]
  dsimp only
  rw [hsys]
  dsimp only
  simp only [hwire, hchk, nonvacuousPinnedSystem_fixedTraceOk fri hlb (some d),
    Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [nonvacuousPinnedOuterKey, hfr, d]
  · unfold KeyChecks.pinnedSysOk
    rw [hpin, hfri, hL, nonvacuousPinnedSystem_admissible fri hlb (some d),
      nonvacuousPinnedSystem_pinningOk fri hlb L hLle (some d),
      nonvacuousPinnedSystem_mainWidthOk fri (some d),
      nonvacuousPinnedSystem_constraintsPlainOk fri (some d)]
    rfl
  · simp [KeyChecks.pinnedGateOk, nonvacuousPinnedOuterProfile, nonvacuousPinnedSystem]

theorem nonvacuousPinnedOuterKey_keyChecksPinnedImported_balanced :
    (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8).keyChecksPinnedImported
      .balanced (Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced))
      nonvacuousCompactFixedTrace false true = true :=
  nonvacuousPinnedOuterKey_keyChecksPinnedImported FriParams.compact400KBBalanced .balanced 8
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by simp [Preset.friOk, nonvacuousPinnedOuterProfile]) rfl (by omega)

theorem nonvacuousPinnedOuterKey_keyChecksPinnedImported_ultraZk :
    (nonvacuousPinnedOuterProfile FriParams.ultraCompact400KBZk 10).keyChecksPinnedImported
      .ultraZk (Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk))
      nonvacuousCompactFixedTrace false true = true :=
  nonvacuousPinnedOuterKey_keyChecksPinnedImported FriParams.ultraCompact400KBZk .ultraZk 10
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by simp [Preset.friOk, nonvacuousPinnedOuterProfile]) rfl (by omega)

/-- Concrete inner binary segmented-ROM circuit (`Pinned.keyOk = true`,
`Pinned.keyHasUnsegmentedRom = false`, `FixedTables.programKeyBoundsOk = true`). -/
def nonvacuousInnerBinaryKeyCircuit : Cryptix.CertiFRI.P3.Wire.KeyCircuit where
  mainWidth := 1
  preprocessedWidth := 1
  preprocessedHeight := 16
  maxConstraintDegree := 1
  lookupGroupSize := 1
  lookupPrefixLen := 1
  graph := {
    nodes := #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 0)]
    zeros := #[0]
    lookups := #[]
  }

def nonvacuousInnerBinaryParams : Cryptix.CertiFRI.P3.Wire.KeyParams where
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20
  stage1Pinning := true

def nonvacuousInnerBinaryKey : Key where
  vkDigest := Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousInnerBinaryKeyCircuit] #[0]
  params := nonvacuousInnerBinaryParams
  circuits := #[nonvacuousInnerBinaryKeyCircuit]
  preprocessedCommit := some #[default]
  preprocessedIndices := #[some 0]

theorem nonvacuousInnerBinaryKey_hasNoUnsegmentedRom :
    Pinned.keyHasUnsegmentedRom nonvacuousInnerBinaryKey = false := by
  simp only [Pinned.keyHasUnsegmentedRom, nonvacuousInnerBinaryKey]
  decide +kernel

theorem nonvacuousInnerBinaryKey_keyRowWeightsMirrorOk :
    WireBridge.keyRowWeightsMirrorOk nonvacuousInnerBinaryKey = true :=
  WireBridge.keyRowWeightsMirrorOk_of_lookups_empty (by
    simp [nonvacuousInnerBinaryKey, nonvacuousInnerBinaryKeyCircuit])

theorem nonvacuousInnerBinaryKey_wireOk : nonvacuousInnerBinaryKey.wireOk = true := by
  simp [Key.wireOk, Cryptix.CertiFRI.P3.Wire.KeyParams.wireOk, Cryptix.CertiFRI.P3.Wire.KeyCircuit.wireOk,
    Cryptix.CertiFRI.P3.Wire.nodeWireOk, nonvacuousInnerBinaryKey, nonvacuousInnerBinaryParams,
    nonvacuousInnerBinaryKeyCircuit]

theorem nonvacuousInnerBinaryKey_check : nonvacuousInnerBinaryKey.check = true := by
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hqf : ∀ k, nonvacuousInnerBinaryKeyCircuit.graph.quotientFitsAt 1 1 k = true := by
    intro k
    simp [nonvacuousInnerBinaryKeyCircuit, Cryptix.CertiFRI.Stark.Graph.quotientFitsAt,
      Cryptix.CertiFRI.Stark.Admissible.sweepDeg, Cryptix.CertiFRI.Stark.Admissible.nodeDeg,
      Cryptix.CertiFRI.Stark.lookupGroups, Cryptix.CertiFRI.Stark.Model.lookupGroupFits]
    have := Nat.two_pow_pos k; omega
  have hval : Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate 2 nonvacuousInnerBinaryKeyCircuit = some 0 := by
    unfold Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate
    simp [nonvacuousInnerBinaryKeyCircuit, Cryptix.CertiFRI.P3.Wire.recomputeDegrees?,
      Cryptix.CertiFRI.P3.Wire.KeyCircuit.nodeBoundsOk, Cryptix.CertiFRI.P3.Wire.KeyCircuit.contextsOk,
      Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupDegree, Cryptix.CertiFRI.P3.Wire.KeyCircuit.quotientDegree,
      Cryptix.CertiFRI.Stark.Graph.quotientFits, Cryptix.CertiFRI.P3.Wire.maxLookupGroup,
      Cryptix.CertiFRI.P3.Wire.twoAdicity, hnp1]
    intro k _
    simpa [nonvacuousInnerBinaryKeyCircuit] using hqf k
  unfold Key.check
  have hmap : nonvacuousInnerBinaryKey.circuits.mapM
      (Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate nonvacuousInnerBinaryKey.params.logBlowup) =
      some #[0] := by
    simp [nonvacuousInnerBinaryKey, nonvacuousInnerBinaryParams, hval]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, ?_, ?_⟩
  · change (Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousInnerBinaryKeyCircuit] #[0] ==
      Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousInnerBinaryKeyCircuit] #[0]) = true
    exact beq_self_eq_true _
  · unfold Key.trailerOk
    simp [nonvacuousInnerBinaryKey, nonvacuousInnerBinaryParams, nonvacuousInnerBinaryKeyCircuit,
      nat_log2_16_cw]

theorem nonvacuousInnerBinaryKey_keyOk : Pinned.keyOk nonvacuousInnerBinaryKey = true := by
  have hfloor : Pinned.keyFloorOk nonvacuousInnerBinaryKey.params = true := by decide
  have hadm : Pinned.keyAdmissionOk nonvacuousInnerBinaryKey = true := by
    let sys0 : System Goldilocks Digest :=
      { circuits := #[nonvacuousInnerBinaryKeyCircuit.toCircuit]
        preprocessedCommit := some default
        preprocessedIndices := #[some 0]
        fri := nonvacuousInnerBinaryParams.toFriParams
        maxLogDegree := 30 }
    have hbuild : Pinned.pinnedBuild nonvacuousInnerBinaryKey = some sys0 := by
      simp [Pinned.pinnedBuild, Key.buildSystem, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams,
        nonvacuousInnerBinaryKey, nonvacuousInnerBinaryParams, Cryptix.CertiFRI.P3.Wire.twoAdicity, sys0]
    unfold Pinned.keyAdmissionOk
    rw [hbuild]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold System.admissible Cryptix.CertiFRI.Stark.Admissible.fixedOk
        Cryptix.CertiFRI.Stark.Admissible.heightOk Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk
      simp [sys0, nonvacuousInnerBinaryKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
        Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk, nat_log2_16_cw,
        nonvacuousInnerBinaryParams, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams]
    · have hcon : Cryptix.CertiFRI.Stark.Admissible.constraintBound sys0 3 = 4 := by
        simp [Cryptix.CertiFRI.Stark.Admissible.constraintBound, sys0, nonvacuousInnerBinaryKeyCircuit,
          Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.constraintCount,
          Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupGroups, Cryptix.CertiFRI.Stark.lookupGroups]
      have hcos : Cryptix.CertiFRI.Stark.Admissible.cosetBound sys0 = 8 * 2 ^ 32 := by
        simp [Cryptix.CertiFRI.Stark.Admissible.cosetBound, sys0, nonvacuousInnerBinaryParams,
          Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams]
      have hz : Cryptix.CertiFRI.Stark.Admissible.zetaBound sys0 ≤ 2 ^ 32 := by
        unfold Cryptix.CertiFRI.Stark.Admissible.zetaBound
        simp only [sys0, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
        refine foldr_max_le_of_forall_cw fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
        have hkle : k ≤ 30 := by have := List.mem_range.mp hk; omega
        have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
        have hmax : ∀ d1 d2, Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg d1 d2
            #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 0)] = 0 := by
          intro d1 d2
          unfold Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg Cryptix.CertiFRI.Stark.Admissible.sweepDeg
          rw [← Array.foldl_toList]
          simp [Cryptix.CertiFRI.Stark.Admissible.nodeDeg]
        simp [Cryptix.CertiFRI.Stark.Admissible.zetaDegree, nonvacuousInnerBinaryKeyCircuit,
          Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.Stark.Circuit.quotientDegree, hmax, hnp1]
        have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkle
        have : 2 ^ 32 = 4 * 2 ^ 30 := by ring
        omega
      have hfix0 : Pinned.fixedItems (Pinned.aiurSizeBounds nonvacuousInnerBinaryKey) ≤
          Pinned.itemsBudget sys0 (Pinned.aiurSizeBounds nonvacuousInnerBinaryKey) := by
        have hl : Cryptix.CertiFRI.Stark.Admissible.lenBound sys0
            (Pinned.aiurSizeBounds nonvacuousInnerBinaryKey) = 3 := by
          simp [Cryptix.CertiFRI.Stark.Admissible.lenBound, Pinned.aiurSizeBounds, Pinned.maxLookupLen,
            sys0, nonvacuousInnerBinaryKey, nonvacuousInnerBinaryKeyCircuit,
            Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit]
        rw [Pinned.itemsBudget, hl]
        unfold Pinned.fixedItems Pinned.aiurSizeBounds
        decide
      have hrows := Pinned.rowRounds_aiurBoundsOf hfix0
      have hbmax : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys0
          (Pinned.aiurBoundsOf nonvacuousInnerBinaryKey sys0) < Goldilocks.order := by
        have : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys0
            (Pinned.aiurBoundsOf nonvacuousInnerBinaryKey sys0) =
            max 30 (max MAX_BATCH_SHARDS (max Pinned.MAX_SHARD_CLAIMS
              (max (2 * MAX_CLOSURE_PAIRS) 3))) := by
          simp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, Pinned.aiurBoundsOf, Pinned.aiurSizeBounds,
            Pinned.maxLookupLen, sys0, nonvacuousInnerBinaryKey, nonvacuousInnerBinaryKeyCircuit]
        rw [this]
        decide
      unfold Cryptix.CertiFRI.Stark.Admissible.pinningOk
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, decide_eq_true hbmax⟩
      · rw [hcon]; exact securityOk_of_le_roundBudget_cw (by decide)
      · rw [hcos]
        exact securityOk_of_le_roundBudget_cw
          ((show 5 * Cryptix.CertiFRI.Stark.Admissible.zetaBound sys0 + 8 * 2 ^ 32 ≤
              5 * 2 ^ 32 + 8 * 2 ^ 32 by omega).trans (by decide))
      · exact securityOk_of_le_roundBudget_cw hrows.1
      · exact securityOk_of_le_roundBudget_cw hrows.2.1
      · exact securityOk_of_le_roundBudget_cw hrows.2.2
    · unfold Cryptix.CertiFRI.Stark.Admissible.mainWidthOk
      simp [sys0, nonvacuousInnerBinaryKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit]
  have hfm : Pinned.keyHasForbiddenMemseg nonvacuousInnerBinaryKey = false := by
    simp only [Pinned.keyHasForbiddenMemseg, nonvacuousInnerBinaryKey]
    decide +kernel
  unfold Pinned.keyOk
  rw [show nonvacuousInnerBinaryKey.params.stage1Pinning = true from rfl,
    hfloor, hadm, nonvacuousInnerBinaryKey_wireOk, hfm]
  rfl

theorem nonvacuousInnerBinaryKey_programKeyBoundsOk :
    FixedTables.programKeyBoundsOk (Cryptix.CertiFRI.P3.Wire.encodeKey nonvacuousInnerBinaryKey) = true := by
  have hdec : decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey nonvacuousInnerBinaryKey) =
      some nonvacuousInnerBinaryKey :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey nonvacuousInnerBinaryKey
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec nonvacuousInnerBinaryKey_wireOk)
      nonvacuousInnerBinaryKey_check
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  unfold FixedTables.programKeyBoundsOk
  rw [hdec]
  simp [Key.toPinnedSystem, Key.buildSystem, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams,
    nonvacuousInnerBinaryKey, nonvacuousInnerBinaryParams, nonvacuousInnerBinaryKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.stage2Width,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupGroups, Cryptix.CertiFRI.P3.Wire.KeyCircuit.constraintCount,
    Cryptix.CertiFRI.Stark.Circuit.quotientDegree, KeyBounds.tensorKeyOk,
    Cryptix.CertiFRI.Stark.Admissible.maxWidthBound, Cryptix.CertiFRI.P3.Wire.twoAdicity, hnp1]
  decide

/-- **Unconditional `k = 2` non-vacuity inhabitation witness for Finding 18C (`balanced`, `L = 8`):**
explicitly constructs concrete `(kb0, key0)` for hop `i = 0` (`Pinned.keyOk = true`,
`Pinned.keyHasUnsegmentedRom = false`, `FixedTables.programKeyBoundsOk = true`) AND concrete
`(P1, .balanced, kb1, key1, sys1, T1)` for hop `i = 1` (`stage1Pinning = true`, `toSystem = none`,
`toPinnedSystem = some sys1`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
`P1.bounds.shards = 1`, `P1.bounds.messages = 0`, `KeyChecks.pinnedSysOk = true`,
`KeyChecks.pinnedGateOk = true`, `P1.keyChecksPinnedImported .balanced = true`), plus explicit
BLAKE3 VK-hash chaining `(_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i`. -/
theorem nonvacuous_compressWrap_k2_hClose_keys_balanced :
    ∃ (kb : Fin 2 → ByteArray) (vkDig : Fin 2 → ByteArray)
      (key0 : Key)
      (P1 : Profile) (pre1 : Preset) (key1 : Key) (sys1 : System Goldilocks Digest)
      (T1 : FixedTrace Goldilocks),
      (∀ i : Fin 2, (_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i) ∧
      decodeKey (kb 0) = some key0 ∧
      Pinned.keyOk key0 = true ∧
      Pinned.keyHasUnsegmentedRom key0 = false ∧
      WireBridge.keyRowWeightsMirrorOk key0 = true ∧
      FixedTables.programKeyBoundsOk (kb 0) = true ∧
      pre1 = .balanced ∧
      pre1.pinned = true ∧
      P1.bounds.shards = 1 ∧
      P1.bounds.messages = 0 ∧
      decodeKey (kb 1) = some key1 ∧
      key1.toSystem = none ∧
      key1.toPinnedSystem = some sys1 ∧
      Pinned.keyOk key1 = false ∧
      Pinned.keyHasUnsegmentedRom key1 = true ∧
      KeyChecks.pinnedSysOk P1 pre1 sys1 false true = true ∧
      KeyChecks.pinnedGateOk P1 sys1 = true ∧
      P1.keyChecksPinnedImported pre1 (kb 1) T1 false true = true := by
  let kb0 := Cryptix.CertiFRI.P3.Wire.encodeKey nonvacuousInnerBinaryKey
  let kb1 := Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced)
  let kb : Fin 2 → ByteArray := ![kb0, kb1]
  let vkDig : Fin 2 → ByteArray := fun i => (_root_.AddressV05.blake3Pure (kb i)).hash
  have hdec0 : decodeKey kb0 = some nonvacuousInnerBinaryKey :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey nonvacuousInnerBinaryKey
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec nonvacuousInnerBinaryKey_wireOk)
      nonvacuousInnerBinaryKey_check
  have hchk1 := nonvacuousPinnedOuterKey_keyChecksPinnedImported_balanced
  have hwire1 : (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdec1 : decodeKey kb1 = some (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire1)
      (nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide))
  set d1 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  refine ⟨kb, vkDig, nonvacuousInnerBinaryKey,
    nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8,
    .balanced,
    nonvacuousPinnedOuterKey FriParams.compact400KBBalanced,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d1),
    nonvacuousCompactFixedTrace,
    fun _ => rfl, hdec0, nonvacuousInnerBinaryKey_keyOk,
    nonvacuousInnerBinaryKey_hasNoUnsegmentedRom,
    nonvacuousInnerBinaryKey_keyRowWeightsMirrorOk, nonvacuousInnerBinaryKey_programKeyBoundsOk,
    rfl, rfl, rfl, rfl, hdec1,
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced, ?_, ?_, hchk1⟩
  · unfold KeyChecks.pinnedSysOk
    rw [show Preset.pinned .balanced = true from rfl,
      show Preset.friOk .balanced (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8) = true by
        simp [Preset.friOk, nonvacuousPinnedOuterProfile],
      show Preset.listBound .balanced = 8 from rfl,
      nonvacuousPinnedSystem_admissible FriParams.compact400KBBalanced rfl (some d1),
      nonvacuousPinnedSystem_pinningOk FriParams.compact400KBBalanced rfl 8 (by omega) (some d1),
      nonvacuousPinnedSystem_mainWidthOk FriParams.compact400KBBalanced (some d1),
      nonvacuousPinnedSystem_constraintsPlainOk FriParams.compact400KBBalanced (some d1)]
    rfl
  · simp [KeyChecks.pinnedGateOk, nonvacuousPinnedOuterProfile, nonvacuousPinnedSystem]

/-- **Unconditional `k = 2` non-vacuity inhabitation witness for Finding 18C (`ultraZk`, `L = 10`).** -/
theorem nonvacuous_compressWrap_k2_hClose_keys_ultraZk :
    ∃ (kb : Fin 2 → ByteArray) (vkDig : Fin 2 → ByteArray)
      (key0 : Key)
      (P1 : Profile) (pre1 : Preset) (key1 : Key) (sys1 : System Goldilocks Digest)
      (T1 : FixedTrace Goldilocks),
      (∀ i : Fin 2, (_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i) ∧
      decodeKey (kb 0) = some key0 ∧
      Pinned.keyOk key0 = true ∧
      Pinned.keyHasUnsegmentedRom key0 = false ∧
      WireBridge.keyRowWeightsMirrorOk key0 = true ∧
      FixedTables.programKeyBoundsOk (kb 0) = true ∧
      pre1 = .ultraZk ∧
      pre1.pinned = true ∧
      P1.bounds.shards = 1 ∧
      P1.bounds.messages = 0 ∧
      decodeKey (kb 1) = some key1 ∧
      key1.toSystem = none ∧
      key1.toPinnedSystem = some sys1 ∧
      Pinned.keyOk key1 = false ∧
      Pinned.keyHasUnsegmentedRom key1 = true ∧
      KeyChecks.pinnedSysOk P1 pre1 sys1 false true = true ∧
      KeyChecks.pinnedGateOk P1 sys1 = true ∧
      P1.keyChecksPinnedImported pre1 (kb 1) T1 false true = true := by
  let kb0 := Cryptix.CertiFRI.P3.Wire.encodeKey nonvacuousInnerBinaryKey
  let kb1 := Cryptix.CertiFRI.P3.Wire.encodeKey (nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk)
  let kb : Fin 2 → ByteArray := ![kb0, kb1]
  let vkDig : Fin 2 → ByteArray := fun i => (_root_.AddressV05.blake3Pure (kb i)).hash
  have hdec0 : decodeKey kb0 = some nonvacuousInnerBinaryKey :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey nonvacuousInnerBinaryKey
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec nonvacuousInnerBinaryKey_wireOk)
      nonvacuousInnerBinaryKey_check
  have hchk1 := nonvacuousPinnedOuterKey_keyChecksPinnedImported_ultraZk
  have hwire1 : (nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk FriParams.ultraCompact400KBZk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdec1 : decodeKey kb1 = some (nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire1)
      (nonvacuousPinnedOuterKey_check FriParams.ultraCompact400KBZk rfl (by decide))
  set d1 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.ultraCompact400KBZk)
    nonvacuousCompactFixedTrace
  refine ⟨kb, vkDig, nonvacuousInnerBinaryKey,
    nonvacuousPinnedOuterProfile FriParams.ultraCompact400KBZk 10,
    .ultraZk,
    nonvacuousPinnedOuterKey FriParams.ultraCompact400KBZk,
    nonvacuousPinnedSystem FriParams.ultraCompact400KBZk (some d1),
    nonvacuousCompactFixedTrace,
    fun _ => rfl, hdec0, nonvacuousInnerBinaryKey_keyOk,
    nonvacuousInnerBinaryKey_hasNoUnsegmentedRom,
    nonvacuousInnerBinaryKey_keyRowWeightsMirrorOk, nonvacuousInnerBinaryKey_programKeyBoundsOk,
    rfl, rfl, rfl, rfl, hdec1,
    nonvacuousPinnedOuterKey_toSystem_none FriParams.ultraCompact400KBZk,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.ultraCompact400KBZk,
    nonvacuousPinnedOuterKey_not_keyOk_ultraZk,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.ultraCompact400KBZk, ?_, ?_, hchk1⟩
  · unfold KeyChecks.pinnedSysOk
    rw [show Preset.pinned .ultraZk = true from rfl,
      show Preset.friOk .ultraZk (nonvacuousPinnedOuterProfile FriParams.ultraCompact400KBZk 10) = true by
        simp [Preset.friOk, nonvacuousPinnedOuterProfile],
      show Preset.listBound .ultraZk = 10 from rfl,
      nonvacuousPinnedSystem_admissible FriParams.ultraCompact400KBZk rfl (some d1),
      nonvacuousPinnedSystem_pinningOk FriParams.ultraCompact400KBZk rfl 10 (by omega) (some d1),
      nonvacuousPinnedSystem_mainWidthOk FriParams.ultraCompact400KBZk (some d1),
      nonvacuousPinnedSystem_constraintsPlainOk FriParams.ultraCompact400KBZk (some d1)]
    rfl
  · simp [KeyChecks.pinnedGateOk, nonvacuousPinnedOuterProfile, nonvacuousPinnedSystem]

/-- **Anti-vacuity negative control (`IX-4`):** for ANY proof `(kb, cb, pb)` accepted by
`verifyMultiStarkProofPureF` at any `fuel`, the old universal hypothesis
`∀ f, verifyMultiStarkProofPureF f ... = 1 → f ≤ 64` is provably `False` by monotonicity
(`verifyMultiStarkProofPureF_mono`), certifying why bounding ONLY the accepting run's fuel
(`hfuel0 : ∀ i, i.val = 0 → fuels i ≤ 64`) is strictly necessary for non-vacuity. -/
theorem old_forall_fuel_le_64_vacuous_negative_control
    {sd cd : StarkWire.Digest32Words} {kb cb pb : ByteArray} {fuel : Nat}
    (hAcc : verifyMultiStarkProofPureF fuel sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hOld : ∀ f : Nat,
      verifyMultiStarkProofPureF f sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 → f ≤ 64) : False := by
  have hge : fuel ≤ max fuel 65 := Nat.le_max_left fuel 65
  have h65 : verifyMultiStarkProofPureF (max fuel 65) sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1 := by
    rw [Refine.Lenient.verifyMultiStarkProofPureF_mono hge (by rw [hAcc]; decide), hAcc]
  have hle := hOld (max fuel 65) h65
  omega

/-- **Anti-pigeonhole negative control (`IX-4`):** for arbitrary concrete targets `(vkDig₀, cb₀)`,
there exists a 32-byte-digest hash function `H : ByteArray → _root_.Address` (taking only 3 distinct
values) for which the closed collision existential `∃ x y, x ≠ y ∧ H x = H y` holds unconditionally,
yet the target-scoped second-preimage event against `(compressWrapStatementDomain ++ vkDig₀ ++ (H cb₀).hash)`
and `cb₀` is `False` — proving that `CompressWrapStatementSecondPreimage` cannot be discharged by
pigeonhole alone without using circuit acceptance. -/
theorem secondPreimage_not_pigeonhole_negative_control (vkDig₀ cb₀ : ByteArray) :
    ∃ H : ByteArray → _root_.Address,
      (∀ b : ByteArray, (H b).hash.size = 32) ∧
      (∃ x y : ByteArray, x ≠ y ∧ H x = H y) ∧
      ¬ ((∃ x : ByteArray,
            x ≠ compressWrapStatementDomain ++ vkDig₀ ++ (H cb₀).hash ∧
            H x = H (compressWrapStatementDomain ++ vkDig₀ ++ (H cb₀).hash)) ∨
         (∃ cb : ByteArray, cb ≠ cb₀ ∧ H cb = H cb₀)) := by
  let a0 : _root_.Address := ⟨ByteArray.mk (Array.replicate 32 0)⟩
  let a1 : _root_.Address := ⟨ByteArray.mk (Array.replicate 32 1)⟩
  let a2 : _root_.Address := ⟨ByteArray.mk (Array.replicate 32 2)⟩
  have h01 : a0 ≠ a1 := by
    intro h
    have h0 : a0.hash.get! 0 = a1.hash.get! 0 := congrArg (fun a : _root_.Address => a.hash.get! 0) h
    have hne : a0.hash.get! 0 ≠ a1.hash.get! 0 := by decide
    exact hne h0
  have h02 : a0 ≠ a2 := by
    intro h
    have h0 : a0.hash.get! 0 = a2.hash.get! 0 := congrArg (fun a : _root_.Address => a.hash.get! 0) h
    have hne : a0.hash.get! 0 ≠ a2.hash.get! 0 := by decide
    exact hne h0
  have h12 : a1 ≠ a2 := by
    intro h
    have h0 : a1.hash.get! 0 = a2.hash.get! 0 := congrArg (fun a : _root_.Address => a.hash.get! 0) h
    have hne : a1.hash.get! 0 ≠ a2.hash.get! 0 := by decide
    exact hne h0
  let target : ByteArray := compressWrapStatementDomain ++ vkDig₀ ++ a0.hash
  let H : ByteArray → _root_.Address := fun x =>
    if x = cb₀ then a0 else if x = target then a1 else a2
  have hHcb : H cb₀ = a0 := by simp only [H, ↓reduceIte]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro b
    dsimp only [H]
    split_ifs <;> rfl
  · let n := max cb₀.size target.size
    let x : ByteArray := ⟨Array.replicate (n + 1) 0⟩
    let y : ByteArray := ⟨Array.replicate (n + 2) 0⟩
    have hxSize : x.size = n + 1 := Array.size_replicate
    have hySize : y.size = n + 2 := Array.size_replicate
    have hxy : x ≠ y := fun h => by
      have := congrArg ByteArray.size h
      omega
    have hxcb : x ≠ cb₀ := fun h => by
      have := congrArg ByteArray.size h
      have : cb₀.size ≤ n := Nat.le_max_left _ _
      omega
    have hxt : x ≠ target := fun h => by
      have := congrArg ByteArray.size h
      have : target.size ≤ n := Nat.le_max_right _ _
      omega
    have hycb : y ≠ cb₀ := fun h => by
      have := congrArg ByteArray.size h
      have : cb₀.size ≤ n := Nat.le_max_left _ _
      omega
    have hyt : y ≠ target := fun h => by
      have := congrArg ByteArray.size h
      have : target.size ≤ n := Nat.le_max_right _ _
      omega
    refine ⟨x, y, hxy, ?_⟩
    simp only [H, hxcb, hxt, hycb, hyt, ↓reduceIte]
  · rintro (⟨x, hne, heq⟩ | ⟨cb, hne, heq⟩)
    · rw [hHcb] at hne heq
      change x ≠ target at hne
      change H x = H target at heq
      by_cases htc : target = cb₀
      · have hne' : x ≠ cb₀ := by rwa [← htc]
        simp only [H, htc, hne', ↓reduceIte] at heq
        exact h02 heq.symm
      · simp only [H, htc, ↓reduceIte] at heq
        by_cases hxc : x = cb₀
        · simp only [hxc, ↓reduceIte] at heq
          exact h01 heq
        · simp only [hxc, hne, ↓reduceIte] at heq
          exact h12 heq.symm
    · rw [hHcb] at heq
      by_cases hxt : cb = target
      · have htc : target ≠ cb₀ := fun h => hne (hxt.trans h)
        simp only [H, hxt, htc, ↓reduceIte] at heq
        exact h01 heq.symm
      · simp only [H, hne, hxt, ↓reduceIte] at heq
        exact h02 heq.symm

end NonVacuityK2


/-! ## Section 6: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.outerVerify_pinned_tiling2Single_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_pinned_tiling2Single_obs_sound_bits_124

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.outerVerify_pinned_tiling2Mixed_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_pinned_tiling2Mixed_obs_sound_bits_124

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_singlePinnedMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_singlePinnedMultiArity

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_mixedStrictPinnedMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_mixedStrictPinnedMultiArity

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuous_compressWrap_k2_hClose_keys_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_compressWrap_k2_hClose_keys_balanced

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuous_compressWrap_k2_hClose_keys_ultraZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_compressWrap_k2_hClose_keys_ultraZk

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStatementDomain_toList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapStatementDomain_toList

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStatementDomain_size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapStatementDomain_size

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.digest8OfWords_computeStatementDigest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digest8OfWords_computeStatementDigest_eq

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMirrorLenient_iff_byDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMirrorLenient_iff_byDigests

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStatementArgs_map_fp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapStatementArgs_map_fp

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMirror_knownTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMirror_knownTarget

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.StatementRootMirrorProvider.ofByDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementRootMirrorProvider.ofByDigests

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.StatementRootMirrorProvider.ofNarrowCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementRootMirrorProvider.ofNarrowCW

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.StatementRootMirrorProvider.ofNarrowFixedHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementRootMirrorProvider.ofNarrowFixedHop

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.StatementRootMirrorProvider.ofNarrowFixedHop_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StatementRootMirrorProvider.ofNarrowFixedHop_rec

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.outerTiling2SingleSourceObsHolds_to_compressWrap_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleSourceObsHolds_to_compressWrap_lenient

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.outerTiling2MixedSourceObsHolds_to_compressWrap_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedSourceObsHolds_to_compressWrap_lenient

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.chainHopStatementsChecked_step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chainHopStatementsChecked_step_eq

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.chainHopStatementsChecked_ofFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chainHopStatementsChecked_ofFn_eq

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.tiling2ExpectedArgs_ofFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2ExpectedArgs_ofFn_eq

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMultiHopMirror_chain_lenient

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMultiHopMirror_chain_of_hopPins

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMirrorF_knownTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMirrorF_knownTarget

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirrorF_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMultiHopMirrorF_chain

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.old_forall_fuel_le_64_vacuous_negative_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms old_forall_fuel_le_64_vacuous_negative_control

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.secondPreimage_not_pigeonhole_negative_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondPreimage_not_pigeonhole_negative_control

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_innerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMultiHopMirror_chain_innerRoot

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_singleTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_singleTransparent

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_mixedStrictTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_mixedStrictTransparent

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_singleZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_singleZkPinnedVk

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound_mixedStrictZkPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound_mixedStrictZkPinnedVk

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapNarrowHop.toBound

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedOuterProgram.provider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedOuterProgram.provider

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedCompressWrapHop.toBound

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_threeStage_multihop_transparent_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_threeStage_multihop_transparent_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_threeStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_threeStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_threeStage_multihop_zk_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_threeStage_multihop_zk_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_fourStage_multihop_transparent_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_fourStage_multihop_transparent_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_fourStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_fourStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrap_fourStage_multihop_zk_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_fourStage_multihop_zk_pcd_compose

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_zk_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

end AxiomFences


end Refine.EndToEnd.CompressWrapMultiHopE2E
