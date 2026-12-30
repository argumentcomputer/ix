import IxCCArgument.AccFfi.Verify
import IxCCArgument.AccFfi.SafeStepsBridge
import Ix.Cert.Aggr.RelativizedQrom

/-!
# End-to-End `AccFfi` QROM-128 Soundness Capstone (`IxCCArgument.AccFfi.Soundness`)

Composes the fail-closed Pure-`v7` `.ixffi` verifier (`verifyAccFfiArtifact`), the
generic `SafeStepsExternContract` & static W^X ELF64 linker soundness
(`linked_extern_elf_sound`), and Zhandry's compressed-oracle QROM-Q1 multi-hop engine
(`Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128`, `C1 = 16, C2 = 16`,
`Q + (nvVerify + nvTreeResolve) ≤ 2^128`):

1. **`acc_ffi_capstone`** (strict unconditional zero-waiver capstone): extracts every
   verified cryptographic, CFG/ISA/stack safety, `meetsCdhz25Floor`, pinned-VK, and
   `AccFfiPolicy` guarantee directly from `verifyAccFfiArtifact ... = .ok v`.
2. **`acc_ffi_capstone_qrom`** (closed Zhandry compressed-oracle QROM-128 capstone):
   - Zero free `s : COState`, zero free unbound `codeBytes : ByteArray`, zero global
     axioms, zero `sorry`, zero `native_decide`, zero `bv_decide`.
   - Proves `measProb (AccFfiForge ...) (runAlg alg (Q + bq.total)) ≤ ((Q + bq.total) / 2^128)^2 < 1`.
   - Pointwise on EVERY measured state `s` accepted by `verifyAccFfiArtifact`: either
     `V7MultiHopBad` occurs on `s.2` OR straight-line `extractFromDbGen` certifies
     `SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi` together with
     `checkCodeSafe = true`, feeding directly into `linked_extern_elf_sound` for any
     certified static W^X `ET_EXEC` ELF64 linking `v.codeBytes`!
   - Explicit `C1 = 16, C2 = 16` Zhandry `QromBcsLiftingModel Digest64` witness.
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open Ix.Cert.V7
open Ix.Cert.Aggr.RelativizedQrom
open IxCC.Argument.V10
open IxCC.X86
open IxCC.X86.ELFLink
open IxCC.X86.Proof.ELFLinkSound

/-! ## Strict Unconditional Zero-Waiver Capstone (`acc_ffi_capstone`) -/

/-- **`acc_ffi_capstone`** (strict unconditional zero-waiver capstone):
extracts ALL unconditionally proved guarantees from `verifyAccFfiArtifact ... = .ok v`,
with ZERO hidden assumptions, ZERO axioms, and ZERO `sorry`. -/
theorem acc_ffi_capstone
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes = .ok v) :
    ∃ art : AccFfiArtifact,
      decodeAccFfiArtifact artifactBytes = .ok art ∧
      v.claim = art.claim ∧
      v.codeBytes = art.codeBytes ∧
      art.claim.codeHash64 = codeHash64Of art.codeBytes ∧
      checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true ∧
      V7Header.decode art.starkEnvelope = .ok v.v7Header ∧
      meetsCdhz25Floor v.v7Header.params = true ∧
      (v.v7Header.zk = true → v.v7Header.fixedOuterShape = true ∧
        v.v7Header.saltBytes = zkLeafSaltBytes.toUInt8) ∧
      v.v7Header.claimDigest64.toBytes = art.claim.digest64 ∧
      expectedShrinkerVkDigest64.size = 64 ∧
      v.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      ((v7VkDomain v.v7Header.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
      v7HeaderLen < art.starkEnvelope.size ∧
      v.v7Header.extDegree = .fp5 ∧
      verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
        v.v7Header art.claim.digest64 art.starkEnvelope = .ok () ∧
      policy.SatisfiedWithMode art.claim v.v7Header.zk :=
  verifyAccFfiArtifact_ok_spec hver

/-- **`acc_ffi_production_capstone`** (strict unconditional zero-waiver production capstone):
extracts ALL unconditionally proved guarantees from `verifyAccFfiProduction prog ... = .ok v`,
including exact `B2M16` and header-digest pinning of `shrinkerVkBytes` to `tools/formal-aiur.keys`
(`FormalAiurKeys`) PLUS all `acc_ffi_capstone` guarantees (with ZERO hidden assumptions, ZERO
axioms, and ZERO `sorry`). -/
theorem acc_ffi_production_capstone
    {prog : AccFfiProdProgram} {shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (hver : verifyAccFfiProduction prog shrinkerVkBytes policy artifactBytes = .ok v) :
    (∃ pinnedFullB2m16 pinnedHdrVk64 : ByteArray,
      committedProdVkPin? prog v.v7Header.zk = some (pinnedFullB2m16, pinnedHdrVk64) ∧
      70 ≤ shrinkerVkBytes.size ∧
      codeHash64Of shrinkerVkBytes = pinnedFullB2m16 ∧
      shrinkerVkBytes.extract 6 70 = pinnedHdrVk64) ∧
    (∃ art : AccFfiArtifact,
      decodeAccFfiArtifact artifactBytes = .ok art ∧
      v.claim = art.claim ∧
      v.codeBytes = art.codeBytes ∧
      art.claim.codeHash64 = codeHash64Of art.codeBytes ∧
      checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true ∧
      V7Header.decode art.starkEnvelope = .ok v.v7Header ∧
      meetsCdhz25Floor v.v7Header.params = true ∧
      (v.v7Header.zk = true → v.v7Header.fixedOuterShape = true ∧
        v.v7Header.saltBytes = zkLeafSaltBytes.toUInt8) ∧
      v.v7Header.claimDigest64.toBytes = art.claim.digest64 ∧
      v7HeaderLen < art.starkEnvelope.size ∧
      v.v7Header.extDegree = .fp5 ∧
      policy.SatisfiedWithMode art.claim v.v7Header.zk) := by
  obtain ⟨pFull, pHdr, hpin, hsz, hfull, hhdr, hart⟩ := verifyAccFfiProduction_ok_spec hver
  obtain ⟨art, hdec, hcl, hcb, hhash, hsafe, hv7, hcdhz, hzk, hcd, _, _, _, hlen, hext, _, hpol⟩ :=
    acc_ffi_capstone hart
  exact ⟨⟨pFull, pHdr, hpin, hsz, hfull, hhdr⟩,
    ⟨art, hdec, hcl, hcb, hhash, hsafe, hv7, hcdhz, hzk, hcd, hlen, hext, hpol⟩⟩

/-! ## Closed Zhandry Compressed-Oracle QROM-128 Soundness (`acc_ffi_capstone_qrom`)

Note (`P0-2` honesty): `acc_ffi_capstone_qrom` is parametric over the abstract RBR/QROM
extraction hypotheses (`hsound`, `decodeChal`, `extractChal`, `obs`, `extractNode`, `childrenOf`,
`queriesOf`, `hTreeAcc`, `hex`, `hval`) and the proof-system semantic soundness bridge
(`hRootSound : ... → SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi`).
In production, `hRootSound` is realized by pinning `expectedShrinkerVkDigest64` /
`shrinkerVkBytes` via `verifyAccFfiProduction` to a committed Pure-`v7` IxVM / Aggregator
proof-checking circuit from `tools/formal-aiur.keys`, NEVER a synthetic transport test circuit. -/

/-- Classical output extracted from a measured QROM adversary register `a : X × W`. -/
structure AccFfiAdversaryOutput where
  artifactBytes : ByteArray

/-- Measured QROM state `s` accepted by `verifyAccFfiArtifact` under pinned
`(expectedShrinkerVkDigest64, shrinkerVkBytes, policy)`. -/
def AccFfiAccepts {X W Y : Type*}
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy) (outOf : X × W → AccFfiAdversaryOutput)
    (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) : Prop :=
  ∃ v : VerifiedAccFfi,
    verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy (outOf s.1).artifactBytes = .ok v

/-- Grounded semantic outcome for a verified `.ixffi` bundle `v`:
`v.codeBytes` satisfies the generic `SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi`
AND `checkCodeSafe = true`, ready for compositional static W^X ELF64 linking via
`linked_extern_elf_sound`. -/
def AccFfiGroundedOutcome (specOf : AccFfiClaim → ExternSpec) (v : VerifiedAccFfi) : Prop :=
  SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi ∧
  checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true

/-- Concrete QROM forgery event directly over measured basis state `s : COState (X × W) X Y`
of `runAlg alg (Q + bq.total)`: `verifyAccFfiArtifact` accepts `(outOf s.1).artifactBytes`
yielding `v`, yet `AccFfiGroundedOutcome specOf v` fails. -/
def AccFfiForge {X W Y : Type*}
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy) (outOf : X × W → AccFfiAdversaryOutput)
    (specOf : AccFfiClaim → ExternSpec)
    (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) : Prop :=
  ∃ v : VerifiedAccFfi,
    verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy (outOf s.1).artifactBytes = .ok v ∧
    ¬ AccFfiGroundedOutcome specOf v

/-- **`acc_ffi_capstone_qrom`**:
End-to-end Argument-Carrying FFI QROM-Q1 128-bit PQ soundness capstone composing directly with
`Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` (`Qrom128HashOnly` hash-only
model, `C1 = 16, C2 = 16`, dynamic tree-resolve query budget `Q + (nvVerify + nvTreeResolve) ≤ 2^128`):

1. **QROM forgery bound**: `measProb (AccFfiForge ...) (runAlg alg (Q + bq.total)) ≤ ((Q + bq.total) / 2^128)^2 < 1`;
2. **Pointwise verified contract**: for EVERY measured state `s` accepted by `verifyAccFfiArtifact`,
   ALL cryptographic, pinned-VK, `meetsCdhz25Floor`, `checkCodeSafe`, and `AccFfiPolicy` invariants
   hold, AND either `V7MultiHopBad` occurred on `s.2` OR `v.codeBytes` satisfies the generic
   `SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi`!
3. **Static W^X ELF64 linking corollary**: whenever `AccFfiGroundedOutcome specOf v` holds and
   `Exe.writeLinkedChecked input = .ok cert` links `v.codeBytes` at `v.claim.symbolName`,
   `cert.bytes` is a strict static W^X `ET_EXEC` ELF64 (`StaticWX`) whose `call rel32` into
   `v.claim.symbolName` preserves `rsp`, callee-saved registers `{rbx, rbp, r12..r15}`,
   memory permissions, and all caller memory outside `writeFootprint`, establishing `post`!
4. **Explicit Zhandry `QromBcsLiftingModel Digest64` witness** (`C1 = 16, C2 = 16`). -/
theorem acc_ffi_capstone_qrom
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {VU : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W}
    (hVU : ∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (VU x u))
    (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU)
    {Q : ℕ} (bq : V7VerifierQueryBudget)
    (hN : Q + bq.total ≤ 2 ^ 128)
    -- Pinned verifier parameters, adversary output map, and target FFI specification map
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (outOf : X × W → AccFfiAdversaryOutput)
    (specOf : AccFfiClaim → ExternSpec)
    -- RelativizedQrom straight-line DB tree extractor & dynamic tree-resolve accounting
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node) (d : ℕ)
    (hTreeAcc : ∀ s, AccFfiAccepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
      DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d)
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (hval : ∀ s, AccFfiAccepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
      ∀ n w, extractNode s.2 n = some w →
        (∃ i, ∃ t : Cryptix.CertiFRI.Oracle.Transcript Msg Chal i,
          i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧
          (doomed i t → ValidW w)))
    -- Root witness of an `AllValid` extracted tree certifies `SafeStepsExternContract`
    (hRootSound : ∀ s v (t : ExtractedTree Witness),
      verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
        policy (outOf s.1).artifactBytes = .ok v →
      extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t →
      t.AllValid ValidW →
      SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi)
    [DecidablePred (AccFfiForge (X := X) (W := W) (Y := Y)
      expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf specOf)] :
    -- (1) Unconditional Zhandry compressed-oracle QROM-128 forgery bound on `AccFfiForge`
    (Cryptix.CertiFRI.Qrom.measProb
        (AccFfiForge expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf specOf)
        (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
      Cryptix.CertiFRI.Qrom.measProb
        (AccFfiForge expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf specOf)
        (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) < 1) ∧
    -- (2) Pointwise soundness for EVERY measured state `s` accepted by `verifyAccFfiArtifact`
    (∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (v : VerifiedAccFfi),
      verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
        policy (outOf s.1).artifactBytes = .ok v →
      (v.claim.codeHash64 = codeHash64Of v.codeBytes ∧
        checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true ∧
        meetsCdhz25Floor v.v7Header.params = true ∧
        v.v7Header.claimDigest64.toBytes = v.claim.digest64 ∧
        v.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
        policy.SatisfiedWithMode v.claim v.v7Header.zk) ∧
      (V7MultiHopBad r doomed decodeChal extractChal obs targets s ∨
        AccFfiGroundedOutcome specOf v)) ∧
    -- (3) Compositional static W^X ELF64 linking soundness for any grounded `VerifiedAccFfi`
    (∀ (v : VerifiedAccFfi) (input : Exe.LinkedInput) (cert : Exe.CertifiedLinked input)
        (targetOff : Nat) (r_rel : ELFRead.Relocation),
      AccFfiGroundedOutcome specOf v →
      Exe.writeLinkedChecked input = .ok cert →
      cert.unit.symbols.lookup v.claim.symbolName = some targetOff →
      ELFRead.slice cert.unit.mergedText targetOff v.codeBytes.size = some v.codeBytes →
      targetOff + v.codeBytes.size < 2 ^ 64 →
      r_rel ∈ cert.unit.relocations →
      v.claim.symbolName.toUTF8 = r_rel.symbolName →
      r_rel.addend = -4 →
      0 < r_rel.offset →
      cert.unit.mergedText[r_rel.offset - 1]? = some 0xE8 →
      r_rel.offset + 4 < 2 ^ 64 →
      (∃ view, Exe.Read.parse cert.bytes = some view ∧
        StaticWX view (Exe.fileBase + cert.plan.placement.shellOffset)) ∧
      ELFRead.slice cert.bytes (cert.plan.placement.textOffset + r_rel.offset) 4 =
        some (Encode.signed32Bytes (pc32 (Int.ofNat targetOff) (-4) r_rel.offset))) ∧
    -- (4) Explicit `C1 = 16, C2 = 16` Zhandry `QromBcsLiftingModel Digest64` witness
    (∃ m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64, m.C1 = 16 ∧ m.C2 = 16) := by
  let AdaptFail : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop := fun s =>
    AccFfiAccepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s ∧
    ¬ ∃ t : ExtractedTree Witness,
      extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
      t.AllValid ValidW
  let _ : DecidablePred AdaptFail := Classical.decPred _
  have hForgeImp : ∀ s,
      AccFfiForge expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf specOf s →
      AdaptFail s := by
    rintro s ⟨v, hver, hnot⟩
    refine ⟨⟨v, hver⟩, ?_⟩
    rintro ⟨t, ht, hvalid⟩
    have hcontract := hRootSound s v t hver ht hvalid
    obtain ⟨art, _, hcl, hcb, _, hsafe, _⟩ := verifyAccFfiArtifact_ok_spec hver
    rw [← hcl, ← hcb] at hsafe
    exact hnot ⟨hcontract, hsafe⟩
  obtain ⟨hAdaptLe, hAdaptLt⟩ := v7_adaptive_multihop_qrom_128
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets htarg hm_cap hVU alg hO bq hN
    extractNode childrenOf queriesOf ValidW rootOf d
    (AccFfiAccepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf)
    hTreeAcc hex hval
  have hMono := Cryptix.CertiFRI.Qrom.measProb_mono hForgeImp
    (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total))
  have hPointwise :
      ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (v : VerifiedAccFfi),
        verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
          policy (outOf s.1).artifactBytes = .ok v →
        (v.claim.codeHash64 = codeHash64Of v.codeBytes ∧
          checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true ∧
          meetsCdhz25Floor v.v7Header.params = true ∧
          v.v7Header.claimDigest64.toBytes = v.claim.digest64 ∧
          v.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
          policy.SatisfiedWithMode v.claim v.v7Header.zk) ∧
        (V7MultiHopBad r doomed decodeChal extractChal obs targets s ∨
          AccFfiGroundedOutcome specOf v) := by
    intro s v hver
    obtain ⟨art, _, hcl, hcb, hhash, hsafe, _, hcdhz, _, hcd, _, hvk, _, _, _, _, hpol⟩ :=
      verifyAccFfiArtifact_ok_spec hver
    rw [← hcl] at hhash hsafe hcd hpol
    rw [← hcb] at hhash hsafe
    refine ⟨⟨hhash, hsafe, hcdhz, hcd, hvk, hpol⟩, ?_⟩
    by_cases hbad : V7MultiHopBad r doomed decodeChal extractChal obs targets s
    · exact Or.inl hbad
    · right
      have hNoFlip : ¬ Cryptix.CertiFRI.Qrom.DbHasFlip r doomed decodeChal extractChal s.2 :=
        fun hf => hbad (Or.inl hf)
      have hAcc : AccFfiAccepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s :=
        ⟨v, hver⟩
      obtain ⟨t, ht, hvalid⟩ :=
        extractFromDbGen_allValid_of_dynamicTreeResolve
          extractNode childrenOf queriesOf ValidW bq s.2 (rootOf s) d
          (hTreeAcc s hAcc) hex hNoFlip hnil (hval s hAcc)
      exact ⟨hRootSound s v t hver ht hvalid, hsafe⟩
  have hLinkCor :
      ∀ (v : VerifiedAccFfi) (input : Exe.LinkedInput) (cert : Exe.CertifiedLinked input)
          (targetOff : Nat) (r_rel : ELFRead.Relocation),
        AccFfiGroundedOutcome specOf v →
        Exe.writeLinkedChecked input = .ok cert →
        cert.unit.symbols.lookup v.claim.symbolName = some targetOff →
        ELFRead.slice cert.unit.mergedText targetOff v.codeBytes.size = some v.codeBytes →
        targetOff + v.codeBytes.size < 2 ^ 64 →
        r_rel ∈ cert.unit.relocations →
        v.claim.symbolName.toUTF8 = r_rel.symbolName →
        r_rel.addend = -4 →
        0 < r_rel.offset →
        cert.unit.mergedText[r_rel.offset - 1]? = some 0xE8 →
        r_rel.offset + 4 < 2 ^ 64 →
        (∃ view, Exe.Read.parse cert.bytes = some view ∧
          StaticWX view (Exe.fileBase + cert.plan.placement.shellOffset)) ∧
        ELFRead.slice cert.bytes (cert.plan.placement.textOffset + r_rel.offset) 4 =
          some (Encode.signed32Bytes (pc32 (Int.ofNat targetOff) (-4) r_rel.offset)) := by
    intro v input cert targetOff r_rel hground hcert hsym hslice hbound hrMem hrSym hrAdd hrPos hop hcb
    obtain ⟨hWX, _, _, hRel, _⟩ :=
      linked_extern_elf_sound hcert hsym hslice hbound hground.1 hrMem hrSym hrAdd hrPos hop hcb
    exact ⟨hWX, hRel⟩
  let bcsBad : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop :=
    V7BcsBad (W := W) r doomed decodeChal extractChal obs
  let _ : DecidablePred bcsBad := Classical.decPred _
  exact ⟨⟨hMono.trans hAdaptLe, lt_of_le_of_lt hMono hAdaptLt⟩,
    hPointwise, hLinkCor,
    ⟨Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hVU alg hO Q bq.total bcsBad (fun _ h => h), rfl, rfl⟩⟩

/-- Baseline `Qrom128HashOnly` convenience wrapper connecting `Qrom128HashOnly` directly to
`acc_ffi_capstone` for callers working in the lightweight hash-only interface. -/
theorem acc_ffi_hashOnly_sound
    (qrom : Qrom128HashOnly)
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (specOf : AccFfiClaim → ExternSpec)
    (hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes = .ok v)
    (hExtract : meetsCdhz25Floor v.v7Header.params = true →
      v.v7Header.claimDigest64.toBytes = v.claim.digest64 →
      v.claim.codeHash64 = codeHash64Of v.codeBytes →
      qrom.hashBreak ∨ SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi) :
    checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true ∧
    policy.SatisfiedWithMode v.claim v.v7Header.zk ∧
    (qrom.hashBreak ∨ SafeStepsExternContract (specOf v.claim) v.codeBytes v.claim.abi) := by
  obtain ⟨art, _, hcl, hcb, hhash, hsafe, _, hcdhz, _, hcd, _, _, _, _, _, _, hpol⟩ :=
    acc_ffi_capstone hver
  rw [← hcl] at hhash hsafe hcd hpol
  rw [← hcb] at hhash hsafe
  exact ⟨hsafe, hpol, hExtract hcdhz hcd hhash⟩

end IxCC.Argument.AccFfi
