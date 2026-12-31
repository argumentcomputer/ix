import IxCCAiur.IxVM.PinChecks
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.Fidelity
import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCK.Kernel.SetTheory.FiniteChain
import Aiur.Memory.Cells
import Ix.Cert.ProgramBridge.ModulesBridge
import Ix.Cert.ProgramBridge.CompiledPackage
import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.IxVMBridge.Imported
import Ix.Cert.IxVMBridge.TwoRun
import Ix.Cert.IxVMBridge.ClaimsBytes
import Ix.Cert.IxVMBridge.Budget

/-! # End-to-End Probabilistic & Semantic Chain for Compiled IxVM (`IxCCAiur.IxVM.CompiledChain`)

Composes the pure certified IxVM kernel soundness stack (`VerifySemantics`, `ConditionalSound`,
`AxiomsTreeSemantics`), the serialized `.ixa` / pinned-key / modules bridge (`CompiledPackage`,
`ModulesBridge`), and CertiFRI probabilistic random-oracle extraction + two-run composition
(`ProgramBridge.Consumer`, `IxVMBridge.Imported`, `IxVMBridge.TwoRun`) over any compiled IxVM
program satisfying either:
- the call-depth- and ROM-bounded contract `VerifiedIxVMProgramBoundedArgs` (instantiated for
  both the tuple-digest ABI `VerifiedIxVMProgramBounded` and the 16-scalar-field `--params-entry`
  ABI `VerifiedIxVMProgramFields16Bounded`, preserving the exact `depthCallBound cert rows.length`,
  `rom.Valid`, `rom.entries.length ≤ 2^39`, `rows.length ≤ 2^39`, and `HeapInROM` guarantees
  extracted by `evalFnBoundedCells_of_fieldPlainBase` so downstream theorems eliminate `hDepth`), OR
- the backward-compatible unbounded contract `VerifiedIxVMProgram`.

Key deliverables:
1. **Bounded & Unbounded Compiler-to-Semantics Interfaces:**
   - `VerifiedIxVMProgramBoundedArgs`, `VerifiedIxVMProgramBounded`,
     `VerifiedIxVMProgramFields16Bounded`, and `VerifiedIxVMProgram` (with `.toBounded`).
   - `evalFnBoundedCells_of_fieldPlainBase`: extracts `EvalFnBounded` at
     `depthCallBound L.cert rows.length`, `Represents`, `Aiur.HeapInROM`, and decoded trace ROM
     validity directly from `BatchStatementHoldsFieldPlainBase` with zero deterministic extraction.
   - `rootChecksFields16B` / `rootFactsFields16_of_checks`: runnable root checks for the 16-scalar
     `.field` ABI (`IxVM::verify_claim(d0..d15 : G) -> ()`) emitted by `--params-entry`.
2. **Unified Non-Vacuous Kernel Conclusion (`IxVMCompiledConclusion`), Two-Run Composition
   (`IxVMTwoRunConclusion`), and Run-Tied `VSet.{u}` `no-False` Bridge (`IxVMNoFalseRunCollision`):**
   - Covers self-contained and sharded `Check`, `CheckEnv`, `Eval`, `Binding`, `Contains`,
     validator `10`/`11` Merkle-authenticated non-empty `eval_root`, strictly non-empty certified
     environments (`env.consts ≠ []`), and two-run `Binding + Check` composition.
   - `ixvmNoFalseRunCollision_of_compiledConclusion_VSet`: under `VSet.OmegaUniverses.{u}`, any
     accepted self-contained `False`-typed `Check` claim witnesses a run-tied `p` satisfying
     `ParamsByteListOk p ∧ verify p d = 1 ∧ b2m16PureAddr64 p.claim = d` together with a
     pure 3-way run-hashed BLAKE3 collision (for arbitrary `p.advice`, zero
     `ModelAdviceRemapsAddr` escape).
3. **Probabilistic Single-Run, Two-Run, `ModulesArtifact`, & Random-Oracle `no-False` Headlines:**
   - Bounded and unbounded single-run, two-run, and `ModulesArtifact` soundness theorems for BOTH
     the tuple-digest (`[16]`) and 16-scalar-field (`--params-entry`) ABIs.
   - `compiled_ixvm_single_run_no_False_prob`, `compiled_ixvm_fields16_single_run_no_False_prob`,
     `compiled_ixvm_two_run_no_False_prob`, and `compiled_ixvm_fields16_two_run_no_False_prob`.
4. **Concrete Fixture Controls & Axiom Locks:**
   - Positive and negative-mutation `#guard` checks on `IxCCAiur.IxVM.verify`, plus
     `#guard_msgs #print axioms` pinning standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (DigestWords Addr64 ByteList parseAddr64 addr64ToByteList)
open IxCCAiur.IxVM.IxonWire (WRoleTable allRolesBoundB)
open IxCCAiur.IxVM.ClaimVerify (parseClaimContext validatorAllowsNativePrims)
open IxCCAiur.IxVM.VerifySemantics
open IxCCAiur.IxVM.ConditionalSound
open IxCCAiur.IxVM.AxiomsTreeSemantics
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)

universe w u

/-! ## Section 1: Compiler-to-PureVerify Interfaces (Bounded & Unbounded) -/

/-- Embed a 16-word Goldilocks digest as a `TuplePub [16]` public input. -/
def tuplePubOfDigest16 (d : Digest16) : TuplePub [16] :=
  ⟨[List.ofFn d], by simp⟩

/-- The source value of a `[Field; 16]` digest argument, definitionally equal to
`IxVM.Refinement.digestValue`. -/
def digest16Value (d : Digest16) : SourceValue Fp :=
  .tuple (List.ofFn fun i => .field (d i))

theorem tupleArgs_tuplePubOfDigest16 (d : Digest16) :
    tupleArgs (tuplePubOfDigest16 d) = [digest16Value d] := by
  simp [tupleArgs, tuplePubOfDigest16, digest16Value]

theorem tupleWords_tuplePubOfDigest16 (d : Digest16) :
    tupleWords (tuplePubOfDigest16 d) = List.ofFn d := by
  simp [tupleWords, tuplePubOfDigest16]

/-- Decode a 16-word Goldilocks public digest `Digest16` into `Wire.Addr64`,
definitionally equal to `CompiledVerifyBridge.addr64OfFields16`. -/
def addr64OfDigest16 (d : Digest16) : Addr64 :=
  { lo := ⟨(d 0).val, (d 1).val, (d 2).val, (d 3).val,
           (d 4).val, (d 5).val, (d 6).val, (d 7).val⟩
    hi := ⟨(d 8).val, (d 9).val, (d 10).val, (d 11).val,
           (d 12).val, (d 13).val, (d 14).val, (d 15).val⟩ }

/-- Unbounded compiler-side soundness contract satisfied by any certified compiled IxVM program
(backward-compatible interface): every accepted Aiur source execution at `(entry, [digest16Value d16])`
yields a byte-valid `VerifyParams` accepted by `IxCCAiur.IxVM.verify` at `addr64OfDigest16 d16`. -/
def VerifiedIxVMProgram (source : Generic.Source Fp) (entry : String) : Prop :=
  ∀ (d16 : Digest16) (h' : Heap Fp),
    EvalFn source.world entry [digest16Value d16] [] (.tuple []) h' →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := addr64OfDigest16 d16
      ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1

/-- Depth- and ROM-bounded compiler-side soundness contract at an explicit verifier-enforced
row cap `rowCap` (with `rowCap ≤ 2^39` enforced by `Pinned.batchRowsOkWithCap rowCap`):
preserves `rom.Valid`, `rom.entries.length ≤ rowCap`, `rows.length ≤ rowCap`,
`Aiur.HeapInROM (cert.compiled.traceROM rom) heap`, `(cert.compiled.traceROM rom).Valid`, and
`EvalFnBounded` at `depthCallBound cert rows.length`, allowing instantiation on any shipped
certified row cap (e.g. `rowCap = 2^30` with `fuelEraseMin = 2^55`). -/
def VerifiedIxVMProgramBoundedArgsWithCap (rowCap : Nat)
    (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  ∀ (d16 : Digest16) (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
    (heap : Heap Fp),
    rom.Valid →
    rom.entries.length ≤ rowCap →
    rows.length ≤ rowCap →
    Aiur.HeapInROM (cert.compiled.traceROM rom) heap →
    (cert.compiled.traceROM rom).Valid →
    Generic.OpenSource.EvalFnBounded source.world
      (depthCallBound cert rows.length) entry (argsOf d16) [] (.tuple []) heap →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := addr64OfDigest16 d16
      ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1

/-- Depth- and ROM-bounded compiler-side soundness contract for an arbitrary digest argument
encoding `argsOf : Digest16 → List (SourceValue Fp)` and certified compilation `cert` at the
Goldilocks ceiling `rowCap = 2^39`. -/
abbrev VerifiedIxVMProgramBoundedArgs (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedIxVMProgramBoundedArgsWithCap (2 ^ 39) source entry argsOf cert

/-- Depth- and ROM-bounded compiler-side soundness contract for the `[Field; 16]` tuple-digest ABI
(`[digest16Value d16]`). -/
abbrev VerifiedIxVMProgramBounded (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedIxVMProgramBoundedArgs source entry (fun d => [digest16Value d]) cert

/-- Depth- and ROM-bounded compiler-side soundness contract for the 16-scalar-field `--params-entry`
ABI at an explicit row cap `rowCap`. -/
abbrev VerifiedIxVMProgramFields16BoundedWithCap (rowCap : Nat)
    (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry (fun d => (List.ofFn d).map .field) cert

/-- Depth- and ROM-bounded compiler-side soundness contract for the 16-scalar-field `--params-entry`
ABI (`(List.ofFn d16).map .field`, matching `IxVM::verify_claim(d0..d15 : G) -> ()`). -/
abbrev VerifiedIxVMProgramFields16Bounded (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedIxVMProgramBoundedArgs source entry (fun d => (List.ofFn d).map .field) cert

/-- Every unbounded `VerifiedIxVMProgram` immediately satisfies `VerifiedIxVMProgramBounded`
for any compilation certificate `cert`. -/
theorem VerifiedIxVMProgram.toBounded {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (h : VerifiedIxVMProgram source entry) :
    VerifiedIxVMProgramBounded source entry cert :=
  fun d16 _ _ heap _ _ _ _ _ hevalB => h d16 heap hevalB.toEvalFn

/-! ## Section 2: Unified Non-Vacuous Kernel Conclusion, Two-Run Composition & `no-False` Bridge -/

/-- Unified non-vacuous semantic conclusion for an accepted compiled IxVM execution on public
digest `d16 : Digest16`, covering:
- digest authentication `b2m16PureAddr64 p.claim = addr64OfDigest16 d16` and valid claim header;
- all four kernel claim variants (`Check`, `CheckEnv`, `Eval`, `Binding`) in BOTH self-contained
  (`claimStoreFrontier = none`, no sharded assumption needed) and sharded
  (`claimStoreFrontier = some (rt, st)`, parameterized by `ShardedLeafContract`) modes, with a
  strictly non-empty certified kernel environment (`env.consts ≠ []`, never satisfied by `Env.empty`);
- `Contains` claims (`ContainsSemantic`);
- validator `10`/`11` Merkle-authenticated non-empty `eval_root` trees (`AxiomsTreeSemantics`). -/
def IxVMCompiledConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    (Wire.parseClaimHeader p.claim).ok = true ∧
    ((let hdr := Wire.parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding) →
     (∀ rt st,
       claimStoreFrontier p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some (rt, st) →
       ShardedLeafContract V
         (validatorAllowsNativePrims (Wire.parseClaimHeader p.claim).validator) rt st) →
     VerifyKernelSemantic V p d ∧
     ∃ env : Ix.Kernel.Env .anon,
       env.consts ≠ [] ∧
       IxCCAiur.IxVM.Soundness.KernelModelBundle V env ∧
       Nonempty (Ix.Kernel.Model V env) ∧
       Ix.Kernel.Consistent env) ∧
    ((Wire.parseClaimHeader p.claim).kind = .contains →
     ContainsSemantic p d) ∧
    ((Wire.parseClaimHeader p.claim).kind = .check →
     ((Wire.parseClaimHeader p.claim).validator = 10 ∨
      (Wire.parseClaimHeader p.claim).validator = 11) →
     ClaimBytesSelfContained p.claim →
     CheckEvalAssumedSemantic V p d) ∧
    ((Wire.parseClaimHeader p.claim).kind = .checkEnv →
     ((Wire.parseClaimHeader p.claim).validator = 10 ∨
      (Wire.parseClaimHeader p.claim).validator = 11) →
     ClaimBytesSelfContained p.claim →
     CheckEnvEvalAssumedSemantic V p d)

/-- Derive `IxVMCompiledConclusion V d16` directly from `ParamsByteListOk p` and
`IxCCAiur.IxVM.verify p d.lo.w0..d.hi.w7 = 1`. -/
theorem ixvmCompiledConclusion_of_verify_eq_one (V : Type w) [Ix.Kernel.SetTheory V]
    {p : IxCCAiur.IxVM.VerifyParams} {d16 : Digest16}
    (hOk : ParamsByteListOk p)
    (hv : IxCCAiur.IxVM.verify p
      (addr64OfDigest16 d16).lo.w0 (addr64OfDigest16 d16).lo.w1
      (addr64OfDigest16 d16).lo.w2 (addr64OfDigest16 d16).lo.w3
      (addr64OfDigest16 d16).lo.w4 (addr64OfDigest16 d16).lo.w5
      (addr64OfDigest16 d16).lo.w6 (addr64OfDigest16 d16).lo.w7
      (addr64OfDigest16 d16).hi.w0 (addr64OfDigest16 d16).hi.w1
      (addr64OfDigest16 d16).hi.w2 (addr64OfDigest16 d16).hi.w3
      (addr64OfDigest16 d16).hi.w4 (addr64OfDigest16 d16).hi.w5
      (addr64OfDigest16 d16).hi.w6 (addr64OfDigest16 d16).hi.w7 = 1) :
    IxVMCompiledConclusion V d16 := by
  unfold IxVMCompiledConclusion
  dsimp only
  generalize addr64OfDigest16 d16 = d at hv ⊢
  rcases d with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
  have hread : ∃ bs,
      p.index.readClaim
        (Wire.addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) = some bs ∧
      (Wire.parseClaimHeader bs).ok = true := by
    have hv' : verifyClaimStore p.index
        w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 = 1 := hv
    unfold verifyClaimStore at hv'
    cases hrc : p.index.readClaim
        (Wire.addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) with
    | none => rw [hrc] at hv'; exact False.elim (Nat.zero_ne_one hv')
    | some bs =>
      rw [hrc] at hv'; dsimp only at hv'
      cases hok : (Wire.parseClaimHeader bs).ok with
      | false => rw [hok] at hv'; exact False.elim (Nat.zero_ne_one hv')
      | true => exact ⟨bs, rfl, hok⟩
  obtain ⟨bs, hrc, hok⟩ := hread
  obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
  have hclaimEq : p.index.claim = p.claim := rfl
  rw [hclaimEq] at hcb
  subst hcb
  refine ⟨p, hOk, hv, hhash, hok, ?_, ?_, ?_, ?_⟩
  · intro hKind hSharded
    have hSem := verify_kernel_semantic V hv hKind hSharded
    obtain ⟨_, env, hNe, hB, hMod, hCons⟩ := verifyKernelSemantic_nonempty_env hSem
    exact ⟨hSem, env, hNe, hB, hMod, hCons⟩
  · intro hCont
    exact verify_contains_semantic hv hCont
  · intro hChk hVal hSC
    exact verify_check_v10_11_selfContained_semantic V hv hChk hVal hSC
  · intro hChkE hVal hSC
    exact verify_checkEnv_v10_11_selfContained_semantic V hv hChkE hVal hSC

/-- Two-run (Binding + Typing) semantic conclusion for compiled IxVM: combines an accepted
`Binding` execution on `dB` and an accepted typing execution on `dA` into BOTH individual
non-vacuous conclusions AND, whenever `pB` is a byte-valid `Binding` claim and `pA` is a
byte-valid self-contained `Check` claim sharing `bindingAddr`, the composed `PrimEqnEnv` +
`EnvExt` transport + authenticated role-table agreement (or concrete run-hashed BLAKE3
role-table collision). -/
def IxVMTwoRunConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (dA dB : Digest16) : Prop :=
  IxVMCompiledConclusion V dB ∧
  IxVMCompiledConclusion V dA ∧
  ∀ (pB pA : IxCCAiur.IxVM.VerifyParams),
    let dBw := addr64OfDigest16 dB
    let dAw := addr64OfDigest16 dA
    ParamsByteListOk pB →
    ParamsByteListOk pA →
    IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1 →
    IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1 →
    (Wire.parseClaimHeader pB.claim).kind = .binding →
    (Wire.parseClaimHeader pA.claim).kind = .check →
    ClaimBytesSelfContained pA.claim →
    (parseAddr64 (parseAddr64 (Wire.parseClaimHeader pB.claim).rest).rest).addr =
      (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr →
    let bindAddr := (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr
    let targetAddr := (parseAddr64 (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).rest).addr
    BindingSemantic V pB dBw ∧
    CheckSelfContainedSemantic V pA dAw ∧
    (GenuineRoleTableCollisionAt pB pA bindAddr ∨
      ∃ (rt : WRoleTable) (envB envT : Ix.Kernel.Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pA bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        (∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe envB) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
          ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        VerifySemantics.SeedStoredInEnv rt pA envT targetAddr)

/-- Compose any two accepted compiled IxVM runs (`dB` and `dA`) into `IxVMTwoRunConclusion`. -/
theorem ixvmTwoRunConclusion_of_conclusions (V : Type w) [Ix.Kernel.SetTheory V]
    {dA dB : Digest16}
    (hB : IxVMCompiledConclusion V dB) (hA : IxVMCompiledConclusion V dA) :
    IxVMTwoRunConclusion V dA dB := by
  refine ⟨hB, hA, fun pB pA hOkB hOkA hvB hvA hkB hkA hSC hBindEq => ?_⟩
  have hComp := verify_binding_and_check_composed_runHashed V hOkB hOkA hvB hkB hvA hkA hSC hBindEq
  refine ⟨hComp.1, hComp.2.1, ?_⟩
  rcases hComp.2.2 with hCol | ⟨rt, _, _, envB, envT, authB, authT, roles, eqns, shapes,
    primEqns, _, enabled, extend, _, modelB, consistentB, modelT, consistentT, _, _, _, _, seed⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rt, envB, envT, authB, authT, roles, eqns, shapes, primEqns,
      fun pe => (enabled pe).1, extend, modelB, consistentB, modelT, consistentT, seed⟩

/-- Consumer-side specification that `(refClaim, refRoleBytes, refConstBytes, rt, falseAddr)`
describes a self-contained `Check` claim hashed to `d16` whose target constant has literal
`False` type (`IsRefFalseConst rt refConstBytes falseAddr`). -/
def IsFalseCheckClaimFor (d16 : Digest16)
    (refClaim refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) (falseAddr : Addr64) : Prop :=
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
    addr64OfDigest16 d16 ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).kind = .check ∧
  ClaimBytesSelfContained (Wire.byteListOfByteArray refClaim) ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).bindingAddr ∧
  IxonWire.parseWRoleTableExact (Wire.byteListOfByteArray refRoleBytes) = some rt ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
    (parseAddr64 (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).rest).addr ∧
  IsRefFalseConst rt refConstBytes falseAddr

/-- Run-tied `no-False` conclusion for an accepted compiled IxVM execution on `d16`:
exhibits a witness `p` accepted by `IxCCAiur.IxVM.verify` at `addr64OfDigest16 d16`
(with `ParamsByteListOk p` and `b2m16PureAddr64 p.claim = addr64OfDigest16 d16`) together
with a pure 3-way run-hashed BLAKE3 collision against `(refClaim, refRoleBytes, refConstBytes)`
(for arbitrary `p.advice`, zero `ModelAdviceRemapsAddr` escape). -/
def IxVMNoFalseRunCollision (d16 : Digest16)
    (refClaim refRoleBytes refConstBytes : ByteArray) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    (ClaimBytesCollision p refClaim ∨
     RoleTableBytesCollision p
       (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).bindingAddr
       refRoleBytes ∨
     ConstBytesCollision p refConstBytes)

/-- Under `Ix.Kernel.VSet.OmegaUniverses.{u}`, any accepted `IxVMCompiledConclusion VSet.{u} d16`
for a self-contained `False`-typed `Check` claim implies `IxVMNoFalseRunCollision`. -/
theorem ixvmNoFalseRunCollision_of_compiledConclusion_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {d16 : Digest16} {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16)
    (hFalse : IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr) :
    IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes := by
  obtain ⟨p, hOk, hv, hHash, _⟩ := hConc
  obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hConstHash, hFalseConst⟩ := hFalse
  let d := addr64OfDigest16 d16
  have hCol := @verify_check_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
    p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 refClaim refRoleBytes refConstBytes rt falseAddr
    hv hOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst
  exact ⟨p, hOk, hv, hHash, hCol⟩

/-- Consumer-side specification that `(refClaim, refRoleBytes, refConstBytes, rt, falseAddr)`
describes a self-contained `CheckEnv` claim hashed to `d16` whose role table `rt` classifies
`refConstBytes` as having literal `False` type (`IsRefFalseConst rt refConstBytes falseAddr`). -/
def IsFalseCheckEnvClaimFor (d16 : Digest16)
    (refClaim refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) (falseAddr : Addr64) : Prop :=
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
    addr64OfDigest16 d16 ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).kind = .checkEnv ∧
  ClaimBytesSelfContained (Wire.byteListOfByteArray refClaim) ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaim)).rest).bindingAddr ∧
  IxonWire.parseWRoleTableExact (Wire.byteListOfByteArray refRoleBytes) = some rt ∧
  IsRefFalseConst rt refConstBytes falseAddr

/-- Run-tied `CheckEnv` `no-False` conclusion for an accepted compiled IxVM execution on `d16`:
exhibits a witness `p` accepted by `IxCCAiur.IxVM.verify` at `addr64OfDigest16 d16`
(with `ParamsByteListOk p` and `b2m16PureAddr64 p.claim = addr64OfDigest16 d16`) such that
whenever `refConstBytes` lies in the authenticated `CheckEnv` seed tree of `p`, `p` forces a
pure 3-way run-hashed BLAKE3 collision against `(refClaim, refRoleBytes, refConstBytes)`
(arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`, zero `∀ p` quantifier). -/
def IxVMNoFalseCheckEnvRunCollision (d16 : Digest16)
    (refClaim refRoleBytes refConstBytes : ByteArray) : Prop :=
  let d := addr64OfDigest16 d16
  let bs := Wire.byteListOfByteArray refClaim
  let ctx := parseClaimContext (Wire.parseClaimHeader bs).rest
  let rootAddr := (parseAddr64 ctx.rest).addr
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    ((∀ seeds,
        AuthATreeIn p rootAddr seeds →
        WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
     ClaimBytesCollision p refClaim ∨
     RoleTableBytesCollision p ctx.bindingAddr refRoleBytes ∨
     ConstBytesCollision p refConstBytes)

/-- Under `Ix.Kernel.VSet.OmegaUniverses.{u}`, any accepted `IxVMCompiledConclusion VSet.{u} d16`
for a self-contained `False`-typed `CheckEnv` claim implies `IxVMNoFalseCheckEnvRunCollision`. -/
theorem ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {d16 : Digest16} {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16)
    (hFalse : IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr) :
    IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes := by
  obtain ⟨p, hOk, hv, hHash, _⟩ := hConc
  obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hFalseConst⟩ := hFalse
  let d := addr64OfDigest16 d16
  exact ⟨p, hOk, hv, hHash, fun hSeedMem =>
    @verify_checkEnv_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst⟩

/-- Two-run (`Binding` + `CheckEnv`) semantic conclusion for compiled IxVM: combines an accepted
`Binding` execution on `dB` and an accepted `CheckEnv` execution on `dA` into BOTH individual
non-vacuous conclusions AND, whenever `pB` is a byte-valid `Binding` claim and `pA` is a
byte-valid self-contained `CheckEnv` claim sharing `bindingAddr`, the composed `PrimEqnEnv` +
`EnvExt` / `EnvExtThmBlind` transport + authenticated role-table agreement + non-empty
authenticated seed tree (or concrete run-hashed BLAKE3 role-table collision). -/
def IxVMTwoRunCheckEnvConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (dA dB : Digest16) : Prop :=
  IxVMCompiledConclusion V dB ∧
  IxVMCompiledConclusion V dA ∧
  ∀ (pB pA : IxCCAiur.IxVM.VerifyParams),
    let dBw := addr64OfDigest16 dB
    let dAw := addr64OfDigest16 dA
    ParamsByteListOk pB →
    ParamsByteListOk pA →
    IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1 →
    IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1 →
    (Wire.parseClaimHeader pB.claim).kind = .binding →
    (Wire.parseClaimHeader pA.claim).kind = .checkEnv →
    ClaimBytesSelfContained pA.claim →
    (parseAddr64 (parseAddr64 (Wire.parseClaimHeader pB.claim).rest).rest).addr =
      (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr →
    let bindAddr := (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).bindingAddr
    let rootAddr := (parseAddr64 (parseClaimContext (Wire.parseClaimHeader pA.claim).rest).rest).addr
    BindingSemantic V pB dBw ∧
    CheckEnvSelfContainedSemantic V pA dAw ∧
    (GenuineRoleTableCollisionAt pB pA bindAddr ∨
      ∃ (rt : WRoleTable) (seeds : List Addr64) (envB envT : Ix.Kernel.Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pA bindAddr rt ∧
        AuthATreeIn pA rootAddr seeds ∧
        seeds ≠ [] ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : Ix.Kernel.PrimEnable,
          Ix.Kernel.PrimEnableValid pe envB ∧ Ix.Kernel.PrimEnableValidND pe envB) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
          ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExtThmBlind envB X →
          ∀ pe : Ix.Kernel.PrimEnable,
            Ix.Kernel.PrimEnableValid pe X ∧ Ix.Kernel.PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        (∀ a ∈ seeds, VerifySemantics.SeedStoredInEnv rt pA envT a))

/-- Compose any two accepted compiled IxVM runs (`dB` and `dA`) into
`IxVMTwoRunCheckEnvConclusion`. -/
theorem ixvmTwoRunCheckEnvConclusion_of_conclusions (V : Type w) [Ix.Kernel.SetTheory V]
    {dA dB : Digest16}
    (hB : IxVMCompiledConclusion V dB) (hA : IxVMCompiledConclusion V dA) :
    IxVMTwoRunCheckEnvConclusion V dA dB := by
  refine ⟨hB, hA, fun pB pA hOkB hOkA hvB hvA hkB hkA hSC hBindEq => ?_⟩
  have hComp := verify_binding_and_checkEnv_composed_runHashed V hOkB hOkA hvB hkB hvA hkA hSC hBindEq
  refine ⟨hComp.1, hComp.2.1, ?_⟩
  rcases hComp.2.2 with hCol | ⟨rt, _, _, seeds, envB, envT, authB, authT, authTree, hne,
    roles, eqns, shapes, primEqns, primEqnsErase, enabled, extend, extendThmBlind,
    modelB, consistentB, modelT, consistentT, _, _, _, _, seedAll⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rt, seeds, envB, envT, authB, authT, authTree, hne, roles, eqns, shapes,
      primEqns, primEqnsErase, enabled, extend, extendThmBlind,
      modelB, consistentB, modelT, consistentT, seedAll⟩

/-- Consumer-side specification for a true two-run `Binding` (`dB`) + self-contained `Check` (`dA`)
pair sharing `bindingAddr` (`refRoleBytes`, parsed to `rt`), where `dA` targets a literal
`False`-typed constant `refConstBytes` under `rt`. -/
def IsFalseBindingAndCheckClaimFor (dB dA : Digest16)
    (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) (falseAddr : Addr64) : Prop :=
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
    addr64OfDigest16 dB ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimB)).kind = .binding ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
    addr64OfDigest16 dA ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).kind = .check ∧
  ClaimBytesSelfContained (Wire.byteListOfByteArray refClaimT) ∧
  (parseAddr64 (parseAddr64
    (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimB)).rest).rest).addr =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).bindingAddr ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).bindingAddr ∧
  IxonWire.parseWRoleTableExact (Wire.byteListOfByteArray refRoleBytes) = some rt ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
    (parseAddr64 (parseClaimContext
      (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).rest).addr ∧
  IsRefFalseConst rt refConstBytes falseAddr

/-- Run-tied two-run `Binding + Check` `no-False` conclusion on `(dB, dA)`:
exhibits BOTH run-tied witnesses `pB` (for `dB`) and `pT` (for `dA`) accepted by
`IxCCAiur.IxVM.verify`, such that:
1. `pB` certifies `rt` (`allRolesBoundB`, `AllEqnsBound`, `PrimEqnEnv`, `EnvExt`/`EnvExtThmBlind`
   transport, concrete model & consistency in `V`) unless `pB` collides on `refClaimB` or
   `refRoleBytes`; AND
2. `pT` forces a pure 3-way run-hashed BLAKE3 collision against `(refClaimT, refRoleBytes,
   refConstBytes)` (arbitrary `pB.advice`/`pT.advice`, zero `ModelAdviceRemapsAddr`). -/
def IxVMNoFalseBindingAndCheckCollision (V : Type w) [Ix.Kernel.SetTheory V]
    (dB dA : Digest16)
    (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) : Prop :=
  let dBw := addr64OfDigest16 dB
  let dAw := addr64OfDigest16 dA
  let bindAddr :=
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).bindingAddr
  ∃ pB pT : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk pB ∧
    IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1 ∧
    b2m16PureAddr64 pB.claim = dBw ∧
    ParamsByteListOk pT ∧
    IxCCAiur.IxVM.verify pT dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1 ∧
    b2m16PureAddr64 pT.claim = dAw ∧
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Ix.Kernel.Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : Ix.Kernel.PrimEnable,
          Ix.Kernel.PrimEnableValid pe envB ∧ Ix.Kernel.PrimEnableValidND pe envB) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
          ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExtThmBlind envB X →
          ∀ pe : Ix.Kernel.PrimEnable,
            Ix.Kernel.PrimEnableValid pe X ∧ Ix.Kernel.PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes)

/-- Under `Ix.Kernel.VSet.OmegaUniverses.{u}`, any accepted `IxVMTwoRunConclusion VSet.{u} dA dB`
for a `Binding + Check` pair targeting a literal `False`-typed constant implies
`IxVMNoFalseBindingAndCheckCollision`. -/
theorem ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {dB dA : Digest16} {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hTwo : @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB)
    (hFalse : IsFalseBindingAndCheckClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr) :
    @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      dB dA refClaimB refClaimT refRoleBytes refConstBytes rt := by
  obtain ⟨pB, hBOk, hvB, hHashB, _⟩ := hTwo.1
  obtain ⟨pT, hTOk, hvT, hHashT, _⟩ := hTwo.2.1
  obtain ⟨hRefB, hKindB, hRefT, hKindT, hSC, hBindEq, hRoleHash, hRoleParse,
    hConstHash, hFalseConst⟩ := hFalse
  let dBw := addr64OfDigest16 dB
  let dAw := addr64OfDigest16 dA
  obtain ⟨hBindRes, hCheckCol⟩ :=
    @verify_binding_and_check_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      pB pT dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7
      dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
      hBOk hTOk hvB hRefB hKindB hvT hRefT hKindT hSC hBindEq
      hRoleHash hRoleParse hConstHash hFalseConst
  exact ⟨pB, pT, hBOk, hvB, hHashB, hTOk, hvT, hHashT, hBindRes, hCheckCol⟩

/-- Consumer-side specification for a true two-run `Binding` (`dB`) + self-contained `CheckEnv`
(`dA`) pair sharing `bindingAddr` (`refRoleBytes`, parsed to `rt`), where `refConstBytes` has
literal `False` type under `rt`. -/
def IsFalseBindingAndCheckEnvClaimFor (dB dA : Digest16)
    (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) (falseAddr : Addr64) : Prop :=
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
    addr64OfDigest16 dB ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimB)).kind = .binding ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
    addr64OfDigest16 dA ∧
  (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).kind = .checkEnv ∧
  ClaimBytesSelfContained (Wire.byteListOfByteArray refClaimT) ∧
  (parseAddr64 (parseAddr64
    (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimB)).rest).rest).addr =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).bindingAddr ∧
  WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
    (parseClaimContext (Wire.parseClaimHeader (Wire.byteListOfByteArray refClaimT)).rest).bindingAddr ∧
  IxonWire.parseWRoleTableExact (Wire.byteListOfByteArray refRoleBytes) = some rt ∧
  IsRefFalseConst rt refConstBytes falseAddr

/-- Run-tied two-run `Binding + CheckEnv` `no-False` conclusion on `(dB, dA)`:
exhibits BOTH run-tied witnesses `pB` (for `dB`) and `pT` (for `dA`) accepted by
`IxCCAiur.IxVM.verify`, such that:
1. `pB` certifies `rt` (`allRolesBoundB`, `AllEqnsBound`, `PrimEqnEnv`, `EnvExt`/`EnvExtThmBlind`
   transport, concrete model & consistency in `V`) unless `pB` collides on `refClaimB` or
   `refRoleBytes`; AND
2. whenever `refConstBytes` lies in the authenticated `CheckEnv` seed tree of `pT`, `pT` forces
   a pure 3-way run-hashed BLAKE3 collision against `(refClaimT, refRoleBytes, refConstBytes)`
   (arbitrary `pB.advice`/`pT.advice`, zero `ModelAdviceRemapsAddr`, zero `∀ p` quantifier). -/
def IxVMNoFalseBindingAndCheckEnvCollision (V : Type w) [Ix.Kernel.SetTheory V]
    (dB dA : Digest16)
    (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
    (rt : WRoleTable) : Prop :=
  let dBw := addr64OfDigest16 dB
  let dAw := addr64OfDigest16 dA
  let bsT := Wire.byteListOfByteArray refClaimT
  let ctxT := parseClaimContext (Wire.parseClaimHeader bsT).rest
  let bindAddr := ctxT.bindingAddr
  let rootAddr := (parseAddr64 ctxT.rest).addr
  ∃ pB pT : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk pB ∧
    IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1 ∧
    b2m16PureAddr64 pB.claim = dBw ∧
    ParamsByteListOk pT ∧
    IxCCAiur.IxVM.verify pT dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1 ∧
    b2m16PureAddr64 pT.claim = dAw ∧
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Ix.Kernel.Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : Ix.Kernel.PrimEnable,
          Ix.Kernel.PrimEnableValid pe envB ∧ Ix.Kernel.PrimEnableValidND pe envB) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExt envB X →
          ∀ pe : Ix.Kernel.PrimEnable, Ix.Kernel.PrimEnableValid pe X) ∧
        (∀ X : Ix.Kernel.Env .anon, Ix.Kernel.EnvExtThmBlind envB X →
          ∀ pe : Ix.Kernel.PrimEnable,
            Ix.Kernel.PrimEnableValid pe X ∧ Ix.Kernel.PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    ((∀ seeds,
        AuthATreeIn pT rootAddr seeds →
        WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
     ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes)

/-- Under `Ix.Kernel.VSet.OmegaUniverses.{u}`, any accepted
`IxVMTwoRunCheckEnvConclusion VSet.{u} dA dB` for a `Binding + CheckEnv` pair targeting a
literal `False`-typed constant implies `IxVMNoFalseBindingAndCheckEnvCollision`. -/
theorem ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {dB dA : Digest16} {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hTwo : @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB)
    (hFalse : IsFalseBindingAndCheckEnvClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr) :
    @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      dB dA refClaimB refClaimT refRoleBytes refConstBytes rt := by
  obtain ⟨pB, hBOk, hvB, hHashB, _⟩ := hTwo.1
  obtain ⟨pT, hTOk, hvT, hHashT, _⟩ := hTwo.2.1
  obtain ⟨hRefB, hKindB, hRefT, hKindT, hSC, hBindEq, hRoleHash, hRoleParse, hFalseConst⟩ := hFalse
  let dBw := addr64OfDigest16 dB
  let dAw := addr64OfDigest16 dA
  have hBindRes := @verify_binding_refRole_runHashed.{u + 1} Ix.Kernel.VSet.{u}
    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
    pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7
    refClaimB refRoleBytes rt hvB hBOk hRefB hKindB (hRoleHash.trans hBindEq.symm) hRoleParse
  rw [hBindEq] at hBindRes
  exact ⟨pB, pT, hBOk, hvB, hHashB, hTOk, hvT, hHashT, hBindRes, fun hSeedMem =>
    (@verify_binding_and_checkEnv_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      pB pT dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7
      dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
      hBOk hTOk hvB hRefB hKindB hvT hRefT hKindT hSC hBindEq
      hRoleHash hRoleParse hSeedMem hFalseConst).2⟩

/-! ## Section 3: Bounded Cells Extraction & 16-Scalar-Field Root Checks -/

section BoundedCellsExtraction

private theorem option_rel_some_c {α β : Type} {R : α → β → Prop} {source : Option α} {target : β}
    (related : Option.Rel R source (some target)) :
    ∃ value, source = some value ∧ R value target := by
  cases related with
  | some relation => exact ⟨_, rfl, relation⟩

private theorem romEvalExprWith_realizeCells_c {F : Type} [Field F] [DecidableEq F]
    {rom : Aiur.ROM F} (valid : rom.Valid)
    {program : Aiur.Program F} {calls : Aiur.CallRelation F}
    {sourceCalls : Aiur.Generic.CallRelation F}
    (realizeCall : ∀ name targets result, calls name targets result →
      ∀ heap sources, Aiur.RepresentsArgs rom heap sources targets →
        ∃ source after, sourceCalls name sources heap source after ∧ heap <+: after ∧
          Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after)
    {locals : Aiur.Environment F} {expr : Aiur.Expr F} {target : Aiur.Value F}
    (evaluated : Aiur.ROMEvalExprWith program.enums rom calls locals expr target) :
    ∀ heap sourceLocals, Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ source after,
        Aiur.Generic.OpenCore.EvalExpr (.ofProgram program) sourceCalls sourceLocals expr heap source after ∧
        heap <+: after ∧ Aiur.Represents rom after source target ∧ Aiur.CellsInROM rom heap.length after := by
  induction evaluated using Aiur.ROMEvalExprWith.rec
    (motive_2 := fun locals exprs targets _ => ∀ heap sourceLocals,
      Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ sources after,
        Aiur.Generic.OpenCore.EvalArgs (.ofProgram program) sourceCalls sourceLocals exprs heap sources after ∧
        heap <+: after ∧ Aiur.RepresentsArgs rom after sources targets ∧
        Aiur.CellsInROM rom heap.length after) with
  | literal =>
    intro heap _ _
    exact ⟨_, heap, .literal, List.prefix_refl _, .field, Aiur.CellsInROM.empty heap⟩
  | var found =>
    intro heap locals related
    obtain ⟨source, lookup, related⟩ := related.lookup found
    exact ⟨source, heap, .var lookup, List.prefix_refl _, related, Aiur.CellsInROM.empty heap⟩
  | tuple _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨.tuple sources, after, .tuple evaluated, grows, .tuple results, cells⟩
  | construct _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨_, after, .construct evaluated, grows, .construct results, cells⟩
  | project _ projected ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, projected, result⟩ := result.project projected
    exact ⟨value, after, .project evaluated projected, grows, result, cells⟩
  | letValue _ matched _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨bindings, matchSource, bindingRep⟩ := option_rel_some_c
      (by rw [← matched]; exact Aiur.Pattern.represents _ input)
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .letValue valueEval matchSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | store _ cell ih =>
    intro heap locals related
    obtain ⟨source, middle, evaluated, grows, result, cells⟩ := ih heap locals related
    have appends : middle <+: middle ++ [source] := ⟨[source], rfl⟩
    exact ⟨.ptr source.type middle.length, middle ++ [source], .store evaluated,
      grows.trans appends, .ptr (by simp) cell (result.mono appends),
      cells.snoc cell (result.mono appends)⟩
  | load _ cell shape ih =>
    intro heap locals related
    obtain ⟨pointer, after, evaluated, grows, pointerRep, cells⟩ := ih heap locals related
    cases pointerRep with
    | ptr source stored content =>
      have same := Aiur.ROM.functional valid stored cell shape.symm
      subst_vars
      exact ⟨_, after, .load evaluated
        (by simp [Aiur.loadValue, source, Pure.pure, Bind.bind, Except.bind, Except.pure]),
        grows, content, cells⟩
  | neg _ operation ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, operation, result⟩ := result.neg operation
    exact ⟨value, after, .neg evaluated operation, grows, result, cells⟩
  | @hint _ _ _ _ _ _ constant typed ih =>
    intro heap sourceLocals related
    obtain ⟨_, after, keyEval, grows, _, cells⟩ := ih heap sourceLocals related
    refine ⟨constant.toValue, after, .hint keyEval typed, grows, ?_, cells⟩
    simpa only [Aiur.Constant.toValue_mapAddress] using
      (Aiur.Represents.of_pointerFree (rom := rom) (heap := after) constant.toValue
        (Aiur.Constant.toValue_pointerFree constant) (fun _ => (0 : F)))
  | assertEq _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).assertEq rightRep operation
    exact ⟨value, after, .assertEq leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | @ptrEq _ _ target a₁ _ a₂ _ _ leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    have leftRepAfter := leftRep.mono second
    generalize hw₁ : Aiur.Value.ptr target a₁ = w₁ at leftRepAfter
    cases leftRepAfter with
    | field => cases hw₁
    | tuple => cases hw₁
    | construct => cases hw₁
    | @ptr l₁ s₁ _ _ h₁ cell₁ c₁ =>
      obtain ⟨hty₁, rfl⟩ := Aiur.Value.ptr.inj hw₁
      generalize hw₂ : Aiur.Value.ptr target a₂ = w₂ at rightRep
      cases rightRep with
      | field => cases hw₂
      | tuple => cases hw₂
      | construct => cases hw₂
      | @ptr l₂ s₂ _ _ h₂ cell₂ c₂ =>
        obtain ⟨hty₂, rfl⟩ := Aiur.Value.ptr.inj hw₂
        have hts₁ : s₁.type = target := c₁.type.trans hty₁.symm
        have hts₂ : s₂.type = target := c₂.type.trans hty₂.symm
        have h1 : l₁ < after.length := (List.getElem?_eq_some_iff.mp h₁).1
        have h2 : l₂ < after.length := (List.getElem?_eq_some_iff.mp h₂).1
        have hsound : decide (a₁ = a₂) = true → Aiur.HeapValueEq after (.ptr target l₁) (.ptr target l₂) := by
          intro hdec
          have haeq : a₁ = a₂ := of_decide_eq_true hdec
          subst haeq
          have hsame := Aiur.ROM.functional valid cell₁ cell₂ (hty₁.symm.trans hty₂)
          subst hsame
          exact .ptr h₁ h₂ hts₁ hts₂ (Aiur.Represents.heapValueEq valid c₁ c₂)
        have hres : (if decide (a₁ = a₂) then (1 : F) else 0) = (if a₁ = a₂ then 1 else 0) := by
          by_cases h : a₁ = a₂ <;> simp [h]
        refine ⟨.field (if decide (a₁ = a₂) then 1 else 0), after,
          .ptrEq (hts₁ ▸ leftEval) (hts₂ ▸ rightEval) h1 h2 hsound,
          first.trans second, ?_, cells₁.trans cells₂ second⟩
        rw [hres]
        exact .field
  | binary _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).binary rightRep operation
    exact ⟨value, after, .binary leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | call _ callee argsIH =>
    intro heap locals related
    obtain ⟨args, middle, argsEval, first, argsRep, cells₁⟩ := argsIH heap locals related
    obtain ⟨value, after, callEval, second, result, cells₂⟩ :=
      realizeCall _ _ _ callee middle args argsRep
    exact ⟨value, after, .call argsEval callEval, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | matchValue _ selected _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨⟨bindings, body⟩, selectedSource, bindingRep, same⟩ := option_rel_some_c
      (by rw [← selected]; exact Aiur.selectArm_represents input _)
    dsimp at same
    subst body
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .matchValue valueEval selectedSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | nil =>
    rename_i heap _ _
    exact ⟨[], heap, .nil, List.prefix_refl _, .nil, Aiur.CellsInROM.empty heap⟩
  | cons _ _ headIH tailIH =>
    rename_i heap locals related
    obtain ⟨head, middle, headEval, first, headRep, cells₁⟩ := headIH heap locals related
    obtain ⟨tail, after, tailEval, second, tailRep, cells₂⟩ :=
      tailIH middle locals (related.mono first)
    exact ⟨head :: tail, after, .cons headEval tailEval, first.trans second,
      .cons (headRep.mono second) tailRep, cells₁.trans cells₂ second⟩

private theorem romEvalCallN_realizeCells_c {F : Type} [Field F] [DecidableEq F]
    {rom : Aiur.ROM F} (valid : rom.Valid) {program : Aiur.Program F} :
    ∀ {d name args result}, Aiur.ROMEvalCallN rom program d name args result →
      ∀ {heap sources}, Aiur.RepresentsArgs rom heap sources args →
        ∃ source after, Aiur.Generic.OpenCore.CoreEvalFnN program d name sources heap source after ∧
          heap <+: after ∧ Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after
  | 0, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells_c valid (fun _ _ _ h => False.elim h) body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩
  | d + 1, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells_c (calls := Aiur.ROMEvalCallN rom program d)
        (sourceCalls := Aiur.Generic.OpenCore.CoreEvalFnN program d) valid
        (fun _ _ _ h _ _ hr => romEvalCallN_realizeCells_c valid h hr)
        body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩

private theorem genericArtifact_heap_sound_of_romEvalCallN_cells_c
    {F : Type} [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String}
    {prepared : Generic.Specialized source entries}
    (compiled : Aiur.Optimized.GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : Aiur.WireROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Aiur.Value F}
    (evaluated : Aiur.ROMEvalCallN (rom.decode prepared.program.enums) compiled.inlined.program
      bound name (Aiur.entryValues args) result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Aiur.Represents (rom.decode prepared.program.enums) heap value result ∧
      Aiur.HeapInROM (rom.decode prepared.program.enums) heap := by
  have entry := (compiled.inlined.valid.2.2 name selected).2
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have formed := evaluated.toROMEvalCall.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Aiur.Value.pointerFree_of_type (by simpa using formed.1) (by simpa using formed.2)
  have relatedArgs : Aiur.RepresentsArgs (rom.decode prepared.program.enums) [] args (Aiur.entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Aiur.Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, coreEval, _, related, cells⟩ :=
    romEvalCallN_realizeCells_c (Aiur.WireROM.decode_valid valid) evaluated relatedArgs
  exact ⟨value, heap,
    prepared.native_entry_sound_bounded selected (compiled.inlined.entry_sound_bounded selected coreEval),
    related, cells⟩

/-- **Parametric `rowCap` Memo-Row Extraction from CertiFRI Base-Field Statement:**
Parameterizes `Ix.Cert.ProgramBridge.memoFacts_of_fieldPlainBase` by any verifier-enforced
`rowCap ≤ 2^39` (`Pinned.batchRowsOkWithCap rowCap key pre = true`), tightening both
`rom.entries.length ≤ rowCap` and `rows.length ≤ rowCap`. -/
theorem memoFacts_of_fieldPlainBase_withCap {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOkWithCap rowCap key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ rowCap ∧ rows.length ≤ rowCap ∧ rowCap ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) (L.rootOf p) rows = .ok () := by
  set lowered := loweredOfCert L.cert L.callableId L.fixedMaps L.romWidths with hlowered
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainBase L.callableId L.cert.plan
    L.fixedMaps L.romWidths 2 true 3 .vectorized (L.rootOf p) L.sem L.fixedSem hheights htwo
    hclaims (L.rootEncode p).symm L.enables (msgLedger_boundaryOk hmsg) h
  obtain ⟨ivlsOf, hEq, hdisj⟩ := msgLedger_eq_memsegPreambleLedger hmsg L.romNodup L.keyRom
  rw [hEq] at hsat
  set traces := shardTraces sys pre t lowered.length with htraces
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hn : lowered.length = (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered L.callableId L.cert.plan).length +
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) L.fixedMaps 2).length + L.romWidths.length := by
    simp [hlowered, loweredOfCert, Aiur.MultiStarkBridge.lowerFullSystem_eq_map,
      Aiur.MultiStarkBridge.lowerRomCircuitsWithLayout_eq]
    omega
  have hromCnt := romEntries_romShardsOf_forall₂_withCap sys pre t L.callableId L.cert.plan L.fixedMaps
    2 key lowered.length L.romWidths .vectorized Aiur.Library.U32.Goldilocks.modulus
    (by norm_num [Aiur.Library.U32.Goldilocks.modulus]) hn L.romLanes hrows
  have hvalid := Ix.Cert.IxVMBridge.extractWidthROMSharded_valid_segmented_zmod hp16 L.callableId
    L.idOk L.cert.plan L.fixedMaps L.romWidths L.romNodup
    (fun w hw => lt_trans (L.romWidthsLt w hw) h63lt) 2 3 .vectorized (L.rootOf p) ivlsOf
    (fun w _ => hdisj w) traces hsat hromCnt
  have hctx : (Aiur.Optimized.Depth.system L.cert.cfg L.cert.prepared.system).checkContext
      (Aiur.Circuit.Erasure.rawROM (Ix.Cert.IxVMBridge.extractWidthROMSharded L.romWidths .vectorized
        (Ix.Cert.IxVMBridge.romShardsOf L.callableId L.cert.plan L.fixedMaps 2 traces)))
      (L.rootOf p) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp (L.ctxEmpty p)
    exact Aiur.Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Aiur.Circuit.Erasure.rawROM_valid hvalid, hwf⟩
  have hlen : ∀ ci (hci : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size := by
    intro ci hci
    have := (L.sem.lookups ci hci (RingHom.id Fp)
      ⟨#[], #[], #[], #[], #[], #[], #[], 0, 0, 0⟩).length_eq
    simpa using this.symm
  have hbud : Ix.Cert.IxVMBridge.shardedBudget lowered traces < 2 ^ 63 := by
    have := shardedBudget_shardTraces_le sys pre t lowered hlen
    rw [htraces]
    omega
  obtain ⟨wrows, hwlen, hmemo⟩ := Ix.Cert.IxVMBridge.lowerFullSystem_satisfied_implies_checkMemo_sharded
    L.callableId L.idOk L.cert.plan L.cert.wellFormedActivation L.names L.fixedMaps L.romWidths
    2 true 3 .vectorized (L.rootOf p) _ traces hsat Aiur.MultiStarkBridge.goldilocks_smallCast_63
    Aiur.MultiStarkBridge.goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.shaped p) hctx
  have hcap : rowCap ≤ 2 ^ 39 := (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).1
  have hrowsLen : wrows.length ≤ rowCap :=
    hwlen.trans ((Ix.Cert.IxVMBridge.shardedRows_fnShardsOf_le _ _ _).trans
      (shardedRows_shardTraces_le_of_batchRowsOkWithCap key sys pre t _ hrows))
  have hromLen := romEntries_romShardsOf_le_withCap sys pre t L.callableId L.cert.plan L.fixedMaps 2 key
    lowered.length L.romWidths .vectorized L.romLanes hrows
  exact ⟨_, wrows, hvalid, hromLen, hrowsLen, hcap, hmemo⟩

/-- **Parametric `rowCap` Bounded Cells Extraction from CertiFRI Base-Field Statement:**
Tightens `evalFnBoundedCells_of_fieldPlainBase` to any verifier-enforced `rowCap ≤ 2^39`
(`Pinned.batchRowsOkWithCap rowCap`), preserving `rom.entries.length ≤ rowCap`,
`rows.length ≤ rowCap`, `Aiur.HeapInROM`, and `EvalFnBounded` at `depthCallBound L.cert rows.length`. -/
theorem evalFnBoundedCells_of_fieldPlainBase_withCap {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOkWithCap rowCap key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
      (value : SourceValue Fp) (heap : Heap Fp),
      rom.Valid ∧ rom.entries.length ≤ rowCap ∧ rows.length ≤ rowCap ∧ rowCap ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) (L.rootOf p) rows = .ok () ∧
      Generic.OpenSource.EvalFnBounded source.world
        (depthCallBound L.cert rows.length) entry (argsOf p) [] value heap ∧
      Aiur.Represents (L.cert.compiled.traceROM rom) heap value L.result ∧
      Aiur.HeapInROM (L.cert.compiled.traceROM rom) heap ∧
      (L.cert.compiled.traceROM rom).Valid := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hcap, hmemo⟩ :=
    memoFacts_of_fieldPlainBase_withCap L h hmsg hrows hheights htwo hlk hclaims
  have hwireValid : (Aiur.Circuit.Erasure.typedROM L.cert.compiled.system rom).Valid :=
    rom.toWireROM_valid hvalid _ _
  have hromEval := L.cert.prepared.depth_checkMemo_sound_bounded L.cert.compiled
    L.cert.depthCertified L.cert.bitsLe24 L.cert.plan L.cert.wellFormedActivation
    (List.mem_singleton.mpr rfl) hvalid (L.signed p) (L.rooted p) (L.outside p)
    (hrowsLen.trans hcap) Aiur.Optimized.Depth.goldilocks_characteristic hmemo (L.arguments p) L.decoded
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells_c L.cert.compiled
      (List.mem_singleton.mpr rfl) hwireValid hromEval
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hcap, hmemo, heval, hrep, hcells,
    Aiur.WireROM.decode_valid hwireValid⟩

/-- **Bounded Cells Extraction from CertiFRI Base-Field Statement:**
Upgrades `Ix.Cert.ProgramBridge.evalFnBounded_of_fieldPlainBase` to ALSO return
`Aiur.HeapInROM (L.cert.compiled.traceROM rom) heap` and `(L.cert.compiled.traceROM rom).Valid`,
enabling direct ROM-pigeonhole constructor depth discharge (`btvr_firValCtorDepth_le_romValDepthBound`)
with zero open `hDepth` hypothesis. -/
theorem evalFnBoundedCells_of_fieldPlainBase
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
      (value : SourceValue Fp) (heap : Heap Fp),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) (L.rootOf p) rows = .ok () ∧
      Generic.OpenSource.EvalFnBounded source.world
        (depthCallBound L.cert rows.length) entry (argsOf p) [] value heap ∧
      Aiur.Represents (L.cert.compiled.traceROM rom) heap value L.result ∧
      Aiur.HeapInROM (L.cert.compiled.traceROM rom) heap ∧
      (L.cert.compiled.traceROM rom).Valid := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  have hwireValid : (Aiur.Circuit.Erasure.typedROM L.cert.compiled.system rom).Valid :=
    rom.toWireROM_valid hvalid _ _
  have hromEval := L.cert.prepared.depth_checkMemo_sound_bounded L.cert.compiled
    L.cert.depthCertified L.cert.bitsLe24 L.cert.plan L.cert.wellFormedActivation
    (List.mem_singleton.mpr rfl) hvalid (L.signed p) (L.rooted p) (L.outside p)
    hrowsLen Aiur.Optimized.Depth.goldilocks_characteristic hmemo (L.arguments p) L.decoded
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells_c L.cert.compiled
      (List.mem_singleton.mpr rfl) hwireValid hromEval
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, heval, hrep, hcells,
    Aiur.WireROM.decode_valid hwireValid⟩

/-- **Bounded Cells Extraction directly from a `CompiledVectorizedCertOf` `VectorizedPlan.checkMemo`:**
lifts any certified horizontally vectorized plan check `vcert.vplan.checkMemo` (at
`weightedRowCount ≤ rowCap ≤ 2^39`) directly into `EvalFnBounded` at
`depthCallBound vcert.base rows.length`, `Represents`, `Aiur.HeapInROM`, and
`(vcert.base.compiled.traceROM rom).Valid`, enabling zero-`hDepth` Protocol `v7` vectorized
soundness across both `IxVM` and `Frontend` circuits. -/
theorem evalFnBoundedCells_of_vectorizedCheckMemo
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (vcert : CompiledVectorizedCertOf source entry id)
    {rom : Aiur.WidthROM Fp} (hvalid : rom.Valid)
    {args : List (SourceValue Fp)} {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system ⟨entry, wires, output⟩)
    {root : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root =
      Aiur.Circuit.Erasure.message vcert.base.compiled.system ⟨entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    {vrows : List (Aiur.Optimized.Vectorize.VecPlanRow Fp)}
    (hwt : vcert.vplan.weightedRowCount vrows ≤ rowCap)
    (hcap : rowCap ≤ 2 ^ 39)
    (hchecked : vcert.vplan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root vrows = .ok ())
    (arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode vcert.base.specialized.program.enums = some result) :
    ∃ (rows : List (Aiur.Circuit.WeightedRow Fp)) (value : SourceValue Fp) (heap : Heap Fp),
      rows.length ≤ rowCap ∧
      vcert.base.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () ∧
      Generic.OpenSource.EvalFnBounded source.world
        (depthCallBound vcert.base rows.length) entry args [] value heap ∧
      Aiur.Represents (vcert.base.compiled.traceROM rom) heap value result ∧
      Aiur.HeapInROM (vcert.base.compiled.traceROM rom) heap ∧
      (vcert.base.compiled.traceROM rom).Valid := by
  let rows := vcert.vplan.liftWeightedRows vrows
  have hrowsLen : rows.length ≤ rowCap :=
    (vcert.vplan.liftWeightedRows_length_le vrows).trans hwt
  have hmemo : vcert.base.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () :=
    vcert.vplan.checkMemo_sound vcert.valid hchecked
  have hwireValid : (Aiur.Circuit.Erasure.typedROM vcert.base.compiled.system rom).Valid :=
    rom.toWireROM_valid hvalid _ _
  have hromEval := vcert.base.prepared.depth_checkMemo_sound_bounded vcert.base.compiled
    vcert.base.depthCertified vcert.base.bitsLe24 vcert.base.plan vcert.base.wellFormedActivation
    (List.mem_singleton.mpr rfl) hvalid signed rooted outside
    (hrowsLen.trans hcap) Aiur.Optimized.Depth.goldilocks_characteristic hmemo arguments decoded
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells_c vcert.base.compiled
      (List.mem_singleton.mpr rfl) hwireValid hromEval
  exact ⟨rows, value, heap, hrowsLen, hmemo, heval, hrep, hcells,
    Aiur.WireROM.decode_valid hwireValid⟩

end BoundedCellsExtraction

section Fields16RootChecks

open Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling (trimZeros)
open Aiur.Tiling.Bridge (encode Shaped)
open Aiur.Tiling.Grouped (allChips)

private theorem layout_field (decls : Aiur.Declarations) :
    decls.layout .field = .ok .field := by
  unfold Aiur.Declarations.layout
  rw [Aiur.Ty.checkNames]
  show Aiur.Declarations.expand decls (decls.length + 1) .field = _
  rw [Aiur.Declarations.expand, Aiur.Ty.layoutWith]

private theorem decode_field_wire (decls : Aiur.Declarations) (x : Fp) :
    Aiur.WireValue.decode decls ⟨.field, [x]⟩ = some (.field x) := by
  unfold Aiur.WireValue.decode
  simp only [layout_field, Except.toOption]
  show (do
    let decoded ← Aiur.Layout.decode .field [x]
    if decoded.hasType decls .field then some decoded else none) = _
  simp [Aiur.Layout.decode, Aiur.Value.hasType, Aiur.Value.type]

private theorem pointerFree_field (decls : Aiur.Declarations) :
    Aiur.Ty.field.pointerFree decls = true := by
  unfold Aiur.Ty.pointerFree
  rw [layout_field]
  simp [Aiur.Layout.pointerFree]

private theorem digestFieldWires_shape (d : Digest16) :
    (digestFieldWires d).map Erasure.shape = List.replicate 16 (.field, 1) := by
  unfold digestFieldWires
  rw [List.map_map]
  refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
  intro s hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
  rfl

private theorem digestFieldWires_words (d : Digest16) :
    (digestFieldWires d).flatMap Aiur.WireValue.words = List.ofFn d := by
  unfold digestFieldWires
  rw [List.flatMap_map]
  simp

private theorem messageShape_fields16EntryMessage (entry : String) (d d' : Digest16) :
    Erasure.messageShape (fields16EntryMessage entry d) =
      Erasure.messageShape (fields16EntryMessage entry d') := by
  simp [Erasure.messageShape, fields16EntryMessage, digestFieldWires_shape]

private theorem fields16RootMessage_channel {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (d : Digest16) :
    (fields16RootMessage cert d).channel = entry := by
  unfold fields16RootMessage Erasure.message
  split <;> rfl

private theorem messageShape_fields16RootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (d d' : Digest16) :
    Erasure.messageShape (fields16RootMessage cert d) =
      Erasure.messageShape (fields16RootMessage cert d') := by
  simp only [fields16RootMessage, Erasure.message, fields16EntryMessage]
  by_cases h : Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, Erasure.pack, unitWireFp,
      digestFieldWires_words, digestFieldWires_shape]

private theorem encode_fields16RootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (d : Digest16) :
    encode callableId (fields16RootMessage cert d) =
      (1 : Fp) :: (callableId entry : Fp) :: List.ofFn d := by
  unfold fields16RootMessage Erasure.message
  split <;>
    simp [encode, Erasure.flatten, fields16EntryMessage, unitWireFp, digestFieldWires_words,
      Aiur.Tiling.Bridge.CALL]

private theorem wellFormed_fields16RootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Aiur.Declarations) (d : Digest16) :
    (fields16RootMessage cert d).WellFormed decls := by
  unfold fields16RootMessage Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls ((fields16EntryMessage entry d).args.flatMap Aiur.WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls ((fields16EntryMessage entry d).result.words)⟩
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [fields16EntryMessage, digestFieldWires, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact ⟨_, decode_field_wire decls x⟩
    · exact ⟨_, by simpa [fields16EntryMessage, unitWireFp] using decode_fieldTuple decls []⟩

private theorem publicArguments_fields16RootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Aiur.Declarations) (d : Digest16) :
    (fields16RootMessage cert d).PublicArguments decls := by
  intro a ha
  unfold fields16RootMessage Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [fields16EntryMessage, digestFieldWires, List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact pointerFree_field decls

private theorem decodesValues_fields16 (decls : Aiur.Declarations) (d : Digest16) :
    Aiur.DecodesValues decls (digestFieldWires d) (Aiur.entryValues ((List.ofFn d).map .field)) := by
  unfold Aiur.DecodesValues digestFieldWires Aiur.entryValues
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun x _ => ?_
  rw [decode_field_wire]
  simp [Aiur.Value.mapAddress]

private theorem rootChecksFields16B_parts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {idx : ℕ}
    (h : rootChecksFields16B cert callableId idx = true) :
    cert.cfg.recursive entry = false ∧
    entry ∉ cert.cfg.names ∧
    Erasure.Signed cert.compiled.system (fields16EntryMessage entry zeroDigest) ∧
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
      callableId (fields16RootMessage cert zeroDigest) (2 ^ 63) = true ∧
    (Depth.system cert.cfg cert.prepared.system).checkContext
      (Erasure.rawROM ⟨[]⟩) (fields16RootMessage cert zeroDigest) = .ok () ∧
    callableId entry = idx := by
  simp only [rootChecksFields16B, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (fields16EntryMessage entry zeroDigest).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
        (fields16RootMessage cert zeroDigest) with
    | ok u => intro _; cases u; rfl
    | error e => intro hc; cases hc

/-- Construct `ProgramBridge.RootFactsOf` for the 16-scalar-field ABI directly from
`rootChecksFields16B cert callableId idx = true`. -/
def rootFactsFields16_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {idx : ℕ}
    (h : rootChecksFields16B cert callableId idx = true) :
    RootFactsOf cert callableId idx (fun d : Digest16 => (List.ofFn d).map .field)
      (fun d : Digest16 => List.ofFn d) where
  rootOf := fields16RootMessage cert
  wiresOf := digestFieldWires
  output := unitWireFp
  result := .tuple []
  signed := fun d target ht => by
    show Erasure.messageShape (fields16EntryMessage entry d) = _
    rw [messageShape_fields16EntryMessage entry d zeroDigest]
    exact (rootChecksFields16B_parts h).2.2.1 target ht
  rooted := fun d => by
    unfold Depth.erase
    rw [fields16RootMessage_channel, (rootChecksFields16B_parts h).1]
    rfl
  outside := fun d => by
    rw [fields16RootMessage_channel]
    exact (rootChecksFields16B_parts h).2.1
  arguments := fun d => decodesValues_fields16 _ d
  decoded := by
    simpa [unitWireFp] using decode_fieldTuple cert.specialized.program.enums []
  rootEncode := fun d => by
    rw [encode_fields16RootMessage, (rootChecksFields16B_parts h).2.2.2.2.2]
    rfl
  shaped := fun d => by
    rw [shaped_congr ((fields16RootMessage_channel cert d).trans
        (fields16RootMessage_channel cert zeroDigest).symm)
      (messageShape_fields16RootMessage cert d zeroDigest)]
    exact (rootChecksFields16B_parts h).2.2.2.1
  ctxEmpty := fun d => by
    obtain ⟨-, -, hrom, hwf⟩ :=
      Aiur.Circuit.System.checkContext_iff.mp (rootChecksFields16B_parts h).2.2.2.2.1
    exact Aiur.Circuit.System.checkContext_iff.mpr ⟨wellFormed_fields16RootMessage cert _ d,
      publicArguments_fields16RootMessage cert _ d, hrom, hwf⟩

/-- `rootFactsFields16_of_checks` produces the unit result `.tuple []`. -/
theorem rootFactsFields16_of_checks_result {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {idx : ℕ}
    (h : rootChecksFields16B cert callableId idx = true) :
    (rootFactsFields16_of_checks h).result = .tuple [] := rfl

end Fields16RootChecks

/-! ## Section 4: Probabilistic Single-Run, Two-Run, `ModulesArtifact` & `no-False` Headlines -/

/-- A batch accepted in the random-oracle experiment under the key's Aiur profile and an explicit
row-cap batch policy (`batchPolicyOkWithCap rowCap`, enforcing `rowCap ≤ 2^39` and weighted shard
trace rows `≤ rowCap`). -/
def AcceptedBatchInWithCap (rowCap : Nat) (key : Key) (l : Log ByteAns)
    (d : Digest) (o : ByteArray × ByteArray × ByteArray) : Prop :=
  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
    (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true) ∧
  Pinned.batchPolicyOkWithCap rowCap key o.2.1 o.2.2 = true

/-- A batch accepted in the random-oracle experiment under the key's Aiur profile and batch
policy (`batchPolicyOk`), matching `Ix.Cert.IxVMBridge.AcceptedIn` definitionally. -/
def AcceptedBatchIn (key : Key) (l : Log ByteAns)
    (d : Digest) (o : ByteArray × ByteArray × ByteArray) : Prop :=
  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
    (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true) ∧
  Pinned.batchPolicyOk key o.2.1 o.2.2 = true

theorem acceptedBatchInWithCap_max (key : Key) (l : Log ByteAns)
    (d : Digest) (o : ByteArray × ByteArray × ByteArray) :
    AcceptedBatchInWithCap Ix.Cert.MultiStark.MAX_BATCH_ROWS key l d o =
      AcceptedBatchIn key l d o := by
  simp only [AcceptedBatchInWithCap, AcceptedBatchIn, Pinned.batchPolicyOkWithCap_max]

private theorem facts_of_accepted_batch_withCap {rowCap : Nat} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOkWithCap rowCap key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOkWithCap rowCap key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOkWithCap, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

private theorem facts_of_accepted_batch {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

private theorem compiledIxVMKeyPin_facts_of_checks
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

private theorem programLink_of_cert_exact
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

/-- **Parametric `rowCap` Bounded CertiFRI Base-Field Lift:**
Lifts `BatchStatementHoldsFieldPlainBase` under `Pinned.batchRowsOkWithCap rowCap` through
`evalFnBoundedCells_of_fieldPlainBase_withCap` and `VerifiedIxVMProgramBoundedArgsWithCap rowCap`
directly into `IxVMCompiledConclusion V d`. -/
theorem compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {d : Digest16}
    (hS : BatchStatementHoldsFieldPlainBase
      GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOkWithCap rowCap key pre = true)
    (hh : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Goldilocks)
    (hl : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    IxVMCompiledConclusion V d := by
  obtain ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, _, _, hevalB, hrep, hcells, hromValid⟩ :=
    evalFnBoundedCells_of_fieldPlainBase_withCap L hS hm hr hh ht hl hc
  rw [hUnit] at hrep
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOk, hv⟩ := hProg d rom rows heap hvalid hromLen hrowsLen hcells hromValid hevalB
  exact ixvmCompiledConclusion_of_verify_eq_one V hOk hv

private theorem verifiedIxVMProgramBoundedArgsWithCap_cast {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

/-- **Parametric `rowCap` Core Bounded Single-Run Soundness over Arbitrary `argsOf` and `RootFactsOf`:**
Parameterizes `compiled_ixvm_package_args_single_run_soundness_bounded` by any verifier-enforced
`rowCap ≤ 2^39` (`AcceptedBatchInWithCap rowCap`), allowing instantiation directly on the shipped
`2^55`-fuel / `rowCap = 2^30` IxVM artifact. -/
theorem compiled_ixvm_package_args_single_run_soundness_bounded_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ := compiledIxVMKeyPin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ := programLink_of_cert_exact hb hex hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    hS hm hr hh ht hl (hcl entryIdx d hc))

/-- **Parametric `rowCap` Core Bounded Two-Run Soundness over Arbitrary `argsOf` and `RootFactsOf`:**
Parameterizes `compiled_ixvm_package_args_two_run_soundness_bounded` by any verifier-enforced
`rowCap ≤ 2^39` (`AcceptedBatchInWithCap rowCap`). -/
theorem compiled_ixvm_package_args_two_run_soundness_bounded_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ := compiledIxVMKeyPin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ := programLink_of_cert_exact hb hex hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (Pinned.aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        Goldilocks.toZMod (Pinned.aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (Pinned.aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
        ((Pinned.aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk haccA hpolA
  have eB := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    sB mB rB hhB htB lB (cB entryIdx dB hcB)
  have eA := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    sA mA rA hhA htA lA (cA entryIdx dA hcA)
  exact hnot (ixvmTwoRunConclusion_of_conclusions V eB eA)

/-- **Bounded CertiFRI Base-Field Lift:**
Lifts `BatchStatementHoldsFieldPlainBase` through `evalFnBoundedCells_of_fieldPlainBase` and
`VerifiedIxVMProgramBoundedArgs` (preserving exact `depthCallBound L.cert rows.length`,
`rom.Valid`, `rom.entries.length ≤ 2^39`, `rows.length ≤ 2^39`, and `HeapInROM`) directly into
`IxVMCompiledConclusion V d` for ANY digest argument encoding `argsOf`. -/
theorem compiledIxVMConclusion_of_fieldPlainBase_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedIxVMProgramBoundedArgs source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {d : Digest16}
    (hS : BatchStatementHoldsFieldPlainBase
      GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOk key pre = true)
    (hh : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Goldilocks)
    (hl : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    IxVMCompiledConclusion V d := by
  obtain ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, _, hevalB, hrep, hcells, hromValid⟩ :=
    evalFnBoundedCells_of_fieldPlainBase L hS hm hr hh ht hl hc
  rw [hUnit] at hrep
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOk, hv⟩ := hProg d rom rows heap hvalid hromLen hrowsLen hcells hromValid hevalB
  exact ixvmCompiledConclusion_of_verify_eq_one V hOk hv

/-- Lift a CertiFRI base-field statement (`BatchStatementHoldsFieldPlainBase`) through
`evalFnBoundedCells_of_fieldPlainBase` and `VerifiedIxVMProgram` directly into
`IxVMCompiledConclusion V d`, with ZERO deterministic `CompiledLeafCircuitWitness.extract`. -/
theorem compiledIxVMConclusion_of_fieldPlainBase (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks} {entryIdx : Nat}
    (L : ProgramLink source entry key sys T entryIdx (fun d => [digest16Value d]) (fun d => List.ofFn d))
    (hUnit : L.result = .tuple [])
    {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {d : Digest16}
    (hS : Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase
      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOk key pre = true)
    (hh : ∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Goldilocks)
    (hl : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    IxVMCompiledConclusion V d :=
  compiledIxVMConclusion_of_fieldPlainBase_bounded V L (hProg.toBounded L.cert) hUnit
    hS hm hr hh ht hl hc

private theorem verifiedIxVMProgramBoundedArgs_cast
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgs source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgs source entry argsOf c₁ := by
  cases hEq
  exact h

/-- **Core Bounded Single-Run Soundness over Arbitrary `argsOf` and `RootFactsOf`:**
Shared engine behind both tuple-digest (`[16]`) and 16-scalar-field (`--params-entry`)
probabilistic single-run soundness theorems. -/
theorem compiled_ixvm_package_args_single_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgs source entry argsOf cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ := compiledIxVMKeyPin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ := programLink_of_cert_exact hb hex hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgs source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgs_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (compiledIxVMConclusion_of_fieldPlainBase_bounded V L hProgL hLUnit
    hS hm hr hh ht hl (hcl entryIdx d hc))

/-- **Core Bounded Two-Run Soundness over Arbitrary `argsOf` and `RootFactsOf`:**
Shared engine behind both tuple-digest (`[16]`) and 16-scalar-field (`--params-entry`)
probabilistic two-run soundness theorems. -/
theorem compiled_ixvm_package_args_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgs source entry argsOf cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ := compiledIxVMKeyPin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ := programLink_of_cert_exact hb hex hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgs source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgs_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (Pinned.aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        Goldilocks.toZMod (Pinned.aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (Pinned.aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
        ((Pinned.aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted_batch hsys hcommit hdecK hfixedOk haccA hpolA
  have eB := compiledIxVMConclusion_of_fieldPlainBase_bounded V L hProgL hLUnit
    sB mB rB hhB htB lB (cB entryIdx dB hcB)
  have eA := compiledIxVMConclusion_of_fieldPlainBase_bounded V L hProgL hLUnit
    sA mA rA hhA htA lA (cA entryIdx dA hcA)
  exact hnot (ixvmTwoRunConclusion_of_conclusions V eB eA)

/-- Construct `ProgramBridge.RootFactsOf` for the `[Field; 16]` tuple-digest ABI directly from
`rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true`. -/
def rootFactsTuple16_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true) :
    RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx (fun d : Digest16 => [digest16Value d]) (fun d : Digest16 => List.ofFn d) := by
  rw [callableIndexFast_eq] at hroot
  let R := rootFactsOf_of_checks (rootChecksOfB_spec hroot)
  exact {
    rootOf := fun d => R.rootOf (tuplePubOfDigest16 d)
    wiresOf := fun d => R.wiresOf (tuplePubOfDigest16 d)
    output := R.output
    result := R.result
    signed := fun d => R.signed (tuplePubOfDigest16 d)
    rooted := fun d => R.rooted (tuplePubOfDigest16 d)
    outside := fun d => R.outside (tuplePubOfDigest16 d)
    arguments := fun d => by
      rw [← tupleArgs_tuplePubOfDigest16]
      exact R.arguments (tuplePubOfDigest16 d)
    decoded := R.decoded
    rootEncode := fun d => by
      rw [← tupleWords_tuplePubOfDigest16]
      exact R.rootEncode (tuplePubOfDigest16 d)
    shaped := fun d => R.shaped (tuplePubOfDigest16 d)
    ctxEmpty := fun d => R.ctxEmpty (tuplePubOfDigest16 d)
  }

/-- **Bounded Single-Run Compiled IxVM Soundness (Tuple-Digest `[16]` ABI + `.ixa`/VK Pinning):**
Takes `VerifiedIxVMProgramBounded` (preserving `depthCallBound`, `rom.Valid`, `≤ 2^39` bounds,
and `HeapInROM`). -/
theorem compiled_ixvm_package_single_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_args_single_run_soundness_bounded V hProg hb hex hk hsys hdec hkey hbase
    hplain hfixed (rootFactsTuple16_of_checks hroot) rfl hpin hT hbl hqn hqpow s₀

/-- **Bounded Single-Run Compiled IxVM Soundness (16-Scalar-Field `--params-entry` ABI + `.ixa`/VK Pinning):**
Matches the exact `IxVM::verify_claim(d0..d15 : G) -> ()` ABI generated by `Driver.linkTypedWithEnv`. -/
theorem compiled_ixvm_package_fields16_single_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_single_run_soundness_bounded V hProg hb hex hk hsys hdec hkey
    hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **End-to-End Probabilistic Single-Run Compiled IxVM Soundness (with `.ixa` + VK Pinning):**
from runnable compilation, root, `.ixa` package-pin, and consumer key checks (`ixvmClaimLength = 10`)
together with CertiFRI pinned-keyed soundness, bounds the adversary's probability of producing
an accepted proof for `d` without `IxVMCompiledConclusion V d` by `min 1 (tightBound ...)`. -/
theorem compiled_ixvm_package_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_single_run_soundness_bounded V (hProg.toBounded cert)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Bounded Two-Run Compiled IxVM Soundness (Tuple-Digest `[16]` ABI + `.ixa`/VK Pinning).** -/
theorem compiled_ixvm_package_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_package_args_two_run_soundness_bounded V hProg hb hex hk hsys hdec hkey hbase
    hplain hfixed (rootFactsTuple16_of_checks hroot) rfl hpin hT hbl hqn hqpow s₀

/-- **Bounded Two-Run Compiled IxVM Soundness (16-Scalar-Field `--params-entry` ABI + `.ixa`/VK Pinning).** -/
theorem compiled_ixvm_package_fields16_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_two_run_soundness_bounded V hProg hb hex hk hsys hdec hkey
    hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **End-to-End Probabilistic Two-Run Compiled IxVM Soundness (with `.ixa` + VK Pinning):**
from runnable compilation, root, `.ixa` package-pin, and consumer key checks (`ixvmClaimLength = 10`)
together with CertiFRI pinned-keyed soundness and `TwoRun.prob_twoBatch_le`, bounds the
adversary's probability of producing accepted proofs for `(dB, dA)` without
`IxVMTwoRunConclusion V dA dB` by the two-run tight Johnson bound. -/
theorem compiled_ixvm_package_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedIxVMProgram source entry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_package_two_run_soundness_bounded V (hProg.toBounded cert)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- Bounded `ModulesArtifact` + two-run soundness (tuple-digest `[16]` ABI). -/
theorem compiled_ixvm_modules_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgramBounded prepared.environment.source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_package_two_run_soundness_bounded V hProg hb hex hk hsys hdec hkey hbase hplain
      hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- Bounded `ModulesArtifact` + two-run soundness (16-scalar-field `--params-entry` ABI). -/
theorem compiled_ixvm_modules_fields16_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded prepared.environment.source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_package_fields16_two_run_soundness_bounded V hProg hb hex hk hsys hdec hkey hbase
      hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- Lift a single-entry `Aiur.Modules.Prepared prog` (`prepared.entries = [entry]`) directly into
`compiled_ixvm_package_two_run_soundness` together with its `Aiur.Optimized.ModulesArtifact prepared`
(via `ModulesBridge.CompiledCertOf.toModulesArtifact`). -/
theorem compiled_ixvm_modules_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgram prepared.environment.source entry)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_two_run_soundness_bounded V prepared hentries (hProg.toBounded cert)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-! ### Probabilistic Random-Oracle `no-False` Corollaries in `VSet.{u}` -/

/-- **Probabilistic Random-Oracle Single-Run `no-False` Corollary (`VSet.{u}`, Tuple-Digest ABI):**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`, bounds the probability that a bounded-query
byte-ROM adversary produces an accepted proof of ANY self-contained `False`-typed `Check` claim
under a pinned compiled IxVM VK without triggering a run-tied BLAKE3 collision (or channel-7
model-advice remap) by `min 1 (tightBound ...)`. -/
theorem compiled_ixvm_single_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_single_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNoCol⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNoCol (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Probabilistic Random-Oracle Single-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI):**
Same as `compiled_ixvm_single_run_no_False_prob` for the 16-scalar-field `--params-entry` ABI. -/
theorem compiled_ixvm_fields16_single_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNoCol⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNoCol (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Probabilistic Random-Oracle Two-Run `no-False` Corollary (`VSet.{u}`, Tuple-Digest ABI):**
In `twoBatchExperiment`, bounds the probability that a bounded-query byte-ROM adversary produces
accepted proofs for `(dB, dA)` where `dA` is ANY self-contained `False`-typed `Check` claim
without BOTH `IxVMTwoRunConclusion VSet.{u} dA dB` AND `IxVMNoFalseRunCollision dA ...`. -/
theorem compiled_ixvm_two_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramBounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_two_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hTwo.2.1 hFalse⟩⟩

/-- **Probabilistic Random-Oracle Two-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_two_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hTwo.2.1 hFalse⟩⟩

/-- **Parametric `rowCap` Bounded Single-Run Soundness (16-scalar-field `--params-entry` ABI).** -/
theorem compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_single_run_soundness_bounded_withCap V hProg hb hex hk hsys hdec
    hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Bounded Two-Run Soundness (16-scalar-field `--params-entry` ABI).** -/
theorem compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_two_run_soundness_bounded_withCap V hProg hb hex hk hsys hdec
    hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Bounded `ModulesArtifact` + Two-Run Soundness (16-scalar-field ABI).** -/
theorem compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap prepared.environment.source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf prepared.environment.source entry groups = .ok ⟨id, cert⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap V hProg hb hex hk hsys hdec
      hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Parametric `rowCap` Probabilistic Single-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_single_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNot⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Parametric `rowCap` Probabilistic Two-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_two_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hTwo.2.1 hFalse⟩⟩

/-! ### Probabilistic Byte-ROM `CheckEnv` & True Two-Run `Binding + Check` / `Binding + CheckEnv` `no-False` -/

/-- **Probabilistic Random-Oracle Single-Run `CheckEnv` `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI, `rowCap = 2^39`):**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`, bounds the probability that a bounded-query
byte-ROM adversary produces an accepted proof of ANY self-contained `False`-typed `CheckEnv`
claim without `IxVMNoFalseCheckEnvRunCollision` (pure 3-way run-hashed BLAKE3 collision whenever
`refConstBytes` lies in the authenticated seed tree of `p`, zero `ModelAdviceRemapsAddr`). -/
theorem compiled_ixvm_fields16_single_run_checkEnv_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNoCol⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNoCol (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Parametric `rowCap` Probabilistic Single-Run `CheckEnv` `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNoCol⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNoCol (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Probabilistic Random-Oracle True Two-Run `Binding + Check` `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI, `rowCap = 2^39`):**
Genuinely ties `dB`'s `Binding` run and `dA`'s self-contained `Check` run sharing `bindingAddr`
(`IsFalseBindingAndCheckClaimFor`) into BOTH `IxVMTwoRunConclusion VSet.{u} dA dB` AND
`IxVMNoFalseBindingAndCheckCollision VSet.{u} dB dA ...` (pure 3-way run-hashed collision,
zero `ModelAdviceRemapsAddr`). -/
theorem compiled_ixvm_fields16_two_run_binding_check_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Parametric `rowCap` Probabilistic True Two-Run `Binding + Check` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Probabilistic Random-Oracle True Two-Run `Binding + CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI, `rowCap = 2^39`):**
Genuinely ties `dB`'s `Binding` run and `dA`'s self-contained `CheckEnv` run sharing `bindingAddr`
(`IsFalseBindingAndCheckEnvClaimFor`) into BOTH `IxVMTwoRunCheckEnvConclusion VSet.{u} dA dB`
AND `IxVMNoFalseBindingAndCheckEnvCollision VSet.{u} dB dA ...`. -/
theorem compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16Bounded source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  refine ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo => ?_⟩
  have hTwoEnv := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u}
    hTwo.1 hTwo.2.1
  exact hNot ⟨hTwoEnv, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoEnv hFalse⟩

/-- **Parametric `rowCap` Probabilistic True Two-Run `Binding + CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hProg hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  refine ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo => ?_⟩
  have hTwoEnv := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u}
    hTwo.1 hTwo.2.1
  exact hNot ⟨hTwoEnv, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoEnv hFalse⟩

/-! ### Per-Chip Quotient-Aware Degree-Budget Soundness (`CompiledCertOfPerChip`, Shipped `IxVM-C`) -/

/-- Any `buildExportedOfPerChip` certificate together with `source.exportExecution [entry] = .ok ex`
immediately yields `buildFromExportPerChip` over `ex`. -/
theorem buildFromExportPerChip_of_buildExportedOfPerChip
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex) :
    buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩ := by
  unfold buildExportedOfPerChip at hb
  simp only [bind, Except.bind, hex] at hb
  exact hb

/-- **Per-Chip Parametric `rowCap` Core Bounded Single-Run Soundness over Arbitrary `ex` & `argsOf`:**
Supports shipped `IxVM-C` per-chip degree-budget builds (`buildFromExportPerChip` over
`l.prepared.exportExecutionFromInlined` or `source.exportExecution [entry]`, checked by
`checkCompiledIxVMKeyPinPerChip`). -/
theorem compiled_ixvm_package_args_single_run_soundness_bounded_withCap_fromExport_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_formalKey_exact_fromExport_perChip hb hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    hS hm hr hh ht hl (hcl entryIdx d hc))

/-- **Per-Chip Parametric `rowCap` Core Bounded Two-Run Soundness over Arbitrary `ex` & `argsOf`.** -/
theorem compiled_ixvm_package_args_two_run_soundness_bounded_withCap_fromExport_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_formalKey_exact_fromExport_perChip hb hk hsys R
  have hLUnit : L.result = .tuple [] := hLres.trans hUnit
  have hProgL : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf L.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (Pinned.aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
        Goldilocks.toZMod (Pinned.aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (Pinned.aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables))
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
        ((Pinned.aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (Pinned.aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ :=
    facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk haccA hpolA
  have eB := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    sB mB rB hhB htB lB (cB entryIdx dB hcB)
  have eA := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    sA mA rA hhA htA lA (cA entryIdx dA hcA)
  exact hnot (ixvmTwoRunConclusion_of_conclusions V eB eA)

/-- **Per-Chip Parametric `rowCap` Bounded Single-Run Soundness (16-scalar-field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_single_run_soundness_bounded_withCap_fromExport_perChip V hProg
    hb hk hsys hdec hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Parametric `rowCap` Bounded Single-Run Soundness (16-scalar-field ABI, `buildExportedOfPerChip`).** -/
theorem compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip V hProg
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey hbase hplain
    hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Parametric `rowCap` Bounded Two-Run Soundness (16-scalar-field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_ixvm_package_args_two_run_soundness_bounded_withCap_fromExport_perChip V hProg
    hb hk hsys hdec hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Parametric `rowCap` Bounded Two-Run Soundness (16-scalar-field ABI, `buildExportedOfPerChip`).** -/
theorem compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V hProg
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey hbase hplain
    hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Parametric `rowCap` Bounded `ModulesArtifact` + Two-Run Soundness (16-scalar-field ABI,
`buildFromExportPerChip`).** -/
theorem compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap prepared.environment.source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip prepared.environment.source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨pc.cert.toModulesArtifact prepared hentries⟩,
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V hProg hb
      hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Per-Chip Parametric `rowCap` Bounded `ModulesArtifact` + Two-Run Soundness (16-scalar-field ABI,
`buildExportedOfPerChip`).** -/
theorem compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_perChip
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {prog : Aiur.Modules.Program Fp} (prepared : Aiur.Modules.Prepared prog)
    {entry : String} (hentries : prepared.entries = [entry])
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip prepared.environment.source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap prepared.environment.source entry pc.cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip prepared.environment.source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : prepared.environment.source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V prepared
    hentries hProg (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey
    hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Parametric `rowCap` Probabilistic Single-Run `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNot⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNot (ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic Single-Run `CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, refClaim, refRoleBytes, refConstBytes, rt, falseAddr, hClm, hFalse, hNoCol⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNoCol (ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse)⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic Two-Run `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_two_run_no_False_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hTwo.2.1 hFalse⟩⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic True Two-Run `Binding + Check` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  exact ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo =>
    hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic True Two-Run `Binding + CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_two_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans (hbound A adv Q W hQ hW outB outA)
  obtain ⟨hAccB, hAccA, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
    hClmB, hClmA, hFalse, hNot⟩ := hE
  refine ⟨hAccB, hAccA, dB, dA, hClmB, hClmA, fun hTwo => ?_⟩
  have hTwoEnv := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u}
    hTwo.1 hTwo.2.1
  exact hNot ⟨hTwoEnv, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoEnv hFalse⟩

/-! ## Section 5: Concrete Non-Vacuity & Fixture Controls -/

-- Concrete positive & negative `IxCCAiur.IxVM.verify` fixture control: a `Contains` claim
-- accepted at its true BLAKE3 digest and rejected when the claimed digest word is mutated.
private def fixtureContainsLeaf : Wire.ByteList :=
  Wire.byteListOfUInt8List [1, 2, 3, 4]

private def fixtureContainsLeafAddr : Addr64 :=
  b2m16PureAddr64 fixtureContainsLeaf

private def fixtureContainsTreeBytes : Wire.ByteList :=
  Wire.byteListAppend (Wire.byteListOfNatList [226, 0])
    (addr64ToByteList fixtureContainsLeafAddr)

private def fixtureContainsTreeAddr : Addr64 :=
  hashLeaf65Pure fixtureContainsLeafAddr

private def fixtureContainsClaim : Wire.ByteList :=
  Wire.byteListAppend (Wire.byteListOfNatList [231, 4, 0])
    (Wire.byteListAppend (addr64ToByteList fixtureContainsTreeAddr)
      (addr64ToByteList fixtureContainsLeafAddr))

private def fixtureContainsDigest : Addr64 :=
  b2m16PureAddr64 fixtureContainsClaim

private def fixtureContainsParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := fixtureContainsClaim
    consts := []
    blobs := []
    roles := []
    trees := [(fixtureContainsTreeAddr.lo, fixtureContainsTreeBytes)]
    hints := []
    advice := [] }

#guard IxCCAiur.IxVM.verify fixtureContainsParams
  fixtureContainsDigest.lo.w0 fixtureContainsDigest.lo.w1 fixtureContainsDigest.lo.w2 fixtureContainsDigest.lo.w3
  fixtureContainsDigest.lo.w4 fixtureContainsDigest.lo.w5 fixtureContainsDigest.lo.w6 fixtureContainsDigest.lo.w7
  fixtureContainsDigest.hi.w0 fixtureContainsDigest.hi.w1 fixtureContainsDigest.hi.w2 fixtureContainsDigest.hi.w3
  fixtureContainsDigest.hi.w4 fixtureContainsDigest.hi.w5 fixtureContainsDigest.hi.w6 fixtureContainsDigest.hi.w7 == 1

#guard IxCCAiur.IxVM.verify fixtureContainsParams
  (fixtureContainsDigest.lo.w0 + 1) fixtureContainsDigest.lo.w1 fixtureContainsDigest.lo.w2 fixtureContainsDigest.lo.w3
  fixtureContainsDigest.lo.w4 fixtureContainsDigest.lo.w5 fixtureContainsDigest.lo.w6 fixtureContainsDigest.lo.w7
  fixtureContainsDigest.hi.w0 fixtureContainsDigest.hi.w1 fixtureContainsDigest.hi.w2 fixtureContainsDigest.hi.w3
  fixtureContainsDigest.hi.w4 fixtureContainsDigest.hi.w5 fixtureContainsDigest.hi.w6 fixtureContainsDigest.hi.w7 == 0

#guard IxCCAiur.IxVM.verify fixtureContainsParams
  fixtureContainsDigest.lo.w0 fixtureContainsDigest.lo.w1 fixtureContainsDigest.lo.w2 fixtureContainsDigest.lo.w3
  fixtureContainsDigest.lo.w4 fixtureContainsDigest.lo.w5 fixtureContainsDigest.lo.w6 fixtureContainsDigest.lo.w7
  (fixtureContainsDigest.hi.w0 + 1) fixtureContainsDigest.hi.w1 fixtureContainsDigest.hi.w2 fixtureContainsDigest.hi.w3
  fixtureContainsDigest.hi.w4 fixtureContainsDigest.hi.w5 fixtureContainsDigest.hi.w6 fixtureContainsDigest.hi.w7 == 0

/-! ## Section 6: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledConclusion_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledConclusion_of_verify_eq_one

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmTwoRunConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmTwoRunConclusion_of_conclusions

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmNoFalseRunCollision_of_compiledConclusion_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmNoFalseRunCollision_of_compiledConclusion_VSet

/-- info: 'IxCCAiur.IxVM.CompiledChain.evalFnBoundedCells_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnBoundedCells_of_fieldPlainBase

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiledIxVMConclusion_of_fieldPlainBase_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConclusion_of_fieldPlainBase_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiledIxVMConclusion_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConclusion_of_fieldPlainBase

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_single_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_single_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_fields16_single_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_fields16_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_fields16_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_fields16_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.memoFacts_of_fieldPlainBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memoFacts_of_fieldPlainBase_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.evalFnBoundedCells_of_fieldPlainBase_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnBoundedCells_of_fieldPlainBase_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmTwoRunCheckEnvConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmTwoRunCheckEnvConclusion_of_conclusions

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_checkEnv_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_checkEnv_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_check_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_check_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_no_False_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_no_False_prob_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip

/-! ## Section 5: Advice-Free Content-Fidelity Adapter (`IxCCAiur.IxVM.Fidelity`) -/

/-- Advice-free content-fidelity conclusion for an accepted compiled IxVM execution on public
digest `d16 : Digest16`, upgrading `IxVMCompiledConclusion` with `Fidelity.verify_leaf_fidelity`
(covering singletons, mutual defs, and uniform single/mutual/nested inductive blocks with zero
`PartitionChannelConsistent` or channel-7 advice hypotheses). -/
def IxVMCompiledFidelityConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    ((let hdr := Wire.parseClaimHeader p.claim
      hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .eval ∨ hdr.kind = .binding) →
     ∃ r : IxCCAiur.IxVM.ConditionalSound.LeafRunSpec,
       IxCCAiur.IxVM.Fidelity.leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r ∧
       (∀ k, Ix.Kernel.finalFind? r.fin.trie k = r.env.find? k) ∧
       (∀ a ∈ r.seeds, IxCCAiur.IxVM.Fidelity.LeafSeedStored r a) ∧
       (∀ X₀, IxCCAiur.IxVM.Fidelity.LeafBase V r X₀ →
         let X := Ix.Kernel.installIdempSpec X₀ r.env.consts.reverse
         Ix.Kernel.EnvExt X₀ X ∧
         Ix.Kernel.Model.EnvModelTU V .verified X ∧
         Ix.Kernel.Model.EnvModelT V .verified X ∧
         Ix.Kernel.Semantics.NoProjFnNames X ∧
         IxCCAiur.IxVM.PartitionGlue.AuxOwnedByInd X ∧
         IxCCAiur.IxVM.PartitionGlue.BasisClosed X ∧
         Ix.Kernel.EnvExtCoherent r.env X ∧
         IxCCAiur.IxVM.Fidelity.PublicFidelityFull r ∧
         (∀ k ci, X.find? k = some ci → X₀.find? k = none → k.isAux = false →
           IxCCAiur.IxVM.VerifySemantics.PinnedBasis ci ∨
           ∃ c₀, IxCCAiur.IxVM.Fidelity.PlainDecodedFrom r.rt b2m16PureAddr64 r.st c₀ ∧
             c₀.name = k ∧ IxCCAiur.IxVM.Fidelity.InstallsOwned r.env c₀ ci)) ∧
       (r.kind = .eval → IxCCAiur.IxVM.Fidelity.LeafEvalMeaning V r) ∧
       (r.kind = .binding → IxCCAiur.IxVM.Fidelity.LeafBindingMeaning V r))

theorem ixvmCompiledFidelityConclusion_of_verify_eq_one (V : Type w) [Ix.Kernel.SetTheory V]
    {d16 : Digest16} {p : IxCCAiur.IxVM.VerifyParams}
    (hok : ParamsByteListOk p)
    (hver : let d := addr64OfDigest16 d16
      IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    IxVMCompiledFidelityConclusion V d16 := by
  let d := addr64OfDigest16 d16
  have hHash : b2m16PureAddr64 p.claim = d := by
    have hv := hver
    dsimp only at hv
    unfold IxCCAiur.IxVM.verify IxCCAiur.IxVM.verifyClaimStore at hv
    cases hrc : p.index.readClaim
        (Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
    | none => rw [hrc] at hv; exact nomatch hv
    | some _ =>
      obtain ⟨rfl, hH⟩ := IxCCAiur.IxVM.readClaim_sound hrc
      have hdEq : Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = d := by
        rcases d with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩; rfl
      exact hH.trans hdEq
  refine ⟨p, hok, hver, hHash, fun hKind => ?_⟩
  obtain ⟨r, hRun, _, _, _, _, _, hFindEq, _, hSeeds, hExtAll, hEval, hBind⟩ :=
    IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity V hver hKind
  refine ⟨r, hRun, hFindEq, hSeeds, fun X₀ hBase => ?_, hEval, hBind⟩
  obtain ⟨_, hExt, hMU, hMT, hnpf, hAux, hBas, hx, hPub, hNew⟩ := hExtAll X₀ hBase
  exact ⟨hExt, hMU, hMT, hnpf, hAux, hBas, hx, hPub, hNew⟩

theorem ixvmCompiledFidelityConclusion_of_compiledConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    {d16 : Digest16} (h : IxVMCompiledConclusion V d16) :
    IxVMCompiledFidelityConclusion V d16 := by
  obtain ⟨p, hok, hver, _⟩ := h
  exact ixvmCompiledFidelityConclusion_of_verify_eq_one V hok hver

/-- **Concrete `VSet.{u}` self-contained content-fidelity conclusion (IX-19):**
upgrades `IxVMCompiledFidelityConclusion` with `Fidelity.verify_leaf_fidelity_selfContained_VSet`
and `Fidelity.verify_leaf_fidelity_no_False_VSet`, establishing `OwnedPublicFidelity r` (exact
plain-decoded installation fidelity across singletons, mutual defs, and single/mutual/nested
uniform inductive blocks), `Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} r.env)`, and
`no-False` / `no-Empty` / `no-alias-False` across all declarations in `r.env` with zero advice
hypotheses. -/
def IxVMCompiledSelfContainedFidelityVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (d16 : Digest16) : Prop :=
  letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let d := addr64OfDigest16 d16
  IxVMCompiledFidelityConclusion Ix.Kernel.VSet.{u} d16 ∧
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    ∀ (r : IxCCAiur.IxVM.ConditionalSound.LeafRunSpec),
      IxCCAiur.IxVM.Fidelity.leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r →
      (∀ cis, IxCCAiur.IxVM.ClaimVerify.InterleavedStep.assumed cis ∉ r.steps) →
      r.fin.prim = Ix.Kernel.PrimEnable.none →
      (∀ k, Ix.Kernel.finalFind? r.fin.trie k = r.env.find? k) ∧
      (∀ a ∈ r.seeds, IxCCAiur.IxVM.Fidelity.LeafSeedStored r a) ∧
      IxCCAiur.IxVM.Fidelity.OwnedPublicFidelity r ∧
      Ix.Kernel.Model.EnvModelTU Ix.Kernel.VSet.{u} .verified r.env ∧
      Ix.Kernel.Model.EnvModelT Ix.Kernel.VSet.{u} .verified r.env ∧
      Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} r.env) ∧
      ((∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False) ∧
       (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
       (∀ pName cvP hint ciT,
         r.env.find? pName = some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint) →
         cvP.levelParams = [] →
         ciT ∈ r.env.consts →
         ciT.toConstantVal.type = .const pName [] → False)) ∧
      Ix.Kernel.Semantics.NoProjFnNames r.env ∧
      IxCCAiur.IxVM.PartitionGlue.AuxOwnedByInd r.env ∧
      IxCCAiur.IxVM.PartitionGlue.BasisClosed r.env ∧
      (r.kind = .eval → IxCCAiur.IxVM.Fidelity.LeafEvalMeaning Ix.Kernel.VSet.{u} r) ∧
      (r.kind = .binding → IxCCAiur.IxVM.Fidelity.LeafBindingMeaning Ix.Kernel.VSet.{u} r)

/-- **Concrete `VSet.{u}` all-declaration `no-False` / `no-Empty` / `no-alias-False` fidelity
conclusion (IX-19):** covers every constant in every accepted self-contained leaf environment
(including mutual defs and single/mutual/nested uniform inductive blocks) together with
`OwnedPublicFidelity r`. -/
def IxVMNoFalseAllDeclsVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (d16 : Digest16) : Prop :=
  letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    ∀ (r : IxCCAiur.IxVM.ConditionalSound.LeafRunSpec),
      IxCCAiur.IxVM.Fidelity.leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r →
      (∀ cis, IxCCAiur.IxVM.ClaimVerify.InterleavedStep.assumed cis ∉ r.steps) →
      r.fin.prim = Ix.Kernel.PrimEnable.none →
      IxCCAiur.IxVM.Fidelity.OwnedPublicFidelity r ∧
      Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} r.env) ∧
      (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False) ∧
      (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
      (∀ pName cvP hint ciT,
        r.env.find? pName = some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint) →
        cvP.levelParams = [] →
        ciT ∈ r.env.consts →
        ciT.toConstantVal.type = .const pName [] → False)

theorem ixvmCompiledSelfContainedFidelityVSet_of_verify_eq_one
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {d16 : Digest16} {p : IxCCAiur.IxVM.VerifyParams}
    (hok : ParamsByteListOk p)
    (hver : let d := addr64OfDigest16 d16
      IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    IxVMCompiledSelfContainedFidelityVSet hΩ d16 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hFid := ixvmCompiledFidelityConclusion_of_verify_eq_one Ix.Kernel.VSet.{u} hok hver
  let d := addr64OfDigest16 d16
  have hHash : b2m16PureAddr64 p.claim = d := by
    have hv := hver
    dsimp only at hv
    unfold IxCCAiur.IxVM.verify IxCCAiur.IxVM.verifyClaimStore at hv
    cases hrc : p.index.readClaim
        (Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
    | none => rw [hrc] at hv; exact nomatch hv
    | some _ =>
      obtain ⟨rfl, hH⟩ := IxCCAiur.IxVM.readClaim_sound hrc
      have hdEq : Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = d := by
        rcases d with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩; rfl
      exact hH.trans hdEq
  refine ⟨hFid, p, hok, hver, hHash, fun r hRun hNoAsm hPrim => ?_⟩
  obtain ⟨_, hFindEq, hSeeds, hOwned, hMU, hMT, hMod, _, hnpf, hAux, hBas, hEval, hBind⟩ :=
    IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_selfContained_VSet hΩ hver hRun hNoAsm hPrim
  obtain ⟨hNoFalse, hNoEmpty, hNoAlias⟩ :=
    IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_no_False_VSet hΩ hver hRun hNoAsm hPrim
  exact ⟨hFindEq, hSeeds, hOwned, hMU, hMT, hMod, ⟨hNoFalse, hNoEmpty, hNoAlias⟩,
    hnpf, hAux, hBas, hEval, hBind⟩

theorem ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (h : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMCompiledSelfContainedFidelityVSet hΩ d16 := by
  obtain ⟨p, hok, hver, _⟩ := h
  exact ixvmCompiledSelfContainedFidelityVSet_of_verify_eq_one hΩ hok hver

theorem ixvmNoFalseAllDeclsVSet_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (h : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMNoFalseAllDeclsVSet hΩ d16 := by
  obtain ⟨_, p, hok, hver, hHash, hAll⟩ :=
    ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ h
  refine ⟨p, hok, hver, hHash, fun r hRun hNoAsm hPrim => ?_⟩
  obtain ⟨_, _, hOwned, _, _, hMod, ⟨hNF, hNE, hNA⟩, _, _, _, _, _⟩ := hAll r hRun hNoAsm hPrim
  exact ⟨hOwned, hMod, hNF, hNE, hNA⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic Single-Run Self-Contained Fidelity Capstone
(`VSet.{u}`, IX-19, 16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_single_run_fidelity_VSet_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledSelfContainedFidelityVSet hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, hClm, hNot⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNot (ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ hConc)⟩

/-- **Per-Chip Parametric `rowCap` Probabilistic Single-Run All-Declaration `no-False` Fidelity
Capstone (`VSet.{u}`, IX-19, 16-Scalar-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_fields16_single_run_no_False_allDecls_VSet_prob_withCap_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry pc.cert)
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMNoFalseAllDeclsVSet hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfacts, hcl, himp, verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip.{u + 1}
      Ix.Kernel.VSet.{u} hProg hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hfacts, hcl, himp, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, hClm, hNot⟩ := hE
  exact ⟨hAcc, d, hClm, fun hConc =>
    hNot (ixvmNoFalseAllDeclsVSet_of_compiledConclusion hΩ hConc)⟩

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledFidelityConclusion_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledFidelityConclusion_of_verify_eq_one

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledFidelityConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledFidelityConclusion_of_compiledConclusion

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledSelfContainedFidelityVSet_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledSelfContainedFidelityVSet_of_verify_eq_one

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion

/-- info: 'IxCCAiur.IxVM.CompiledChain.ixvmNoFalseAllDeclsVSet_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmNoFalseAllDeclsVSet_of_compiledConclusion

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_fidelity_VSet_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_fidelity_VSet_prob_withCap_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledChain.compiled_ixvm_fields16_single_run_no_False_allDecls_VSet_prob_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_fields16_single_run_no_False_allDecls_VSet_prob_withCap_fromExport_perChip

end IxCCAiur.IxVM.CompiledChain
