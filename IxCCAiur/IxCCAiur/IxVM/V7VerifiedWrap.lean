import IxCCAiur.IxVM.CompiledChain
import Ix.Cert.Aggr.V7Child

/-! A bounded compiled VM evaluation and the observed v7 leaf wrap.

The evaluation, the child observation and both envelope checks are explicit.
No legacy proof transport, oracle bound or extraction assumption is used here. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace IxCCAiur.IxVM.V7VerifiedWrap

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.Aggr.V7Child
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.Wire

private def oct (a : Address) (i : Nat) : UInt8 := a.hash.data.getD i 0

private theorem word (a : Address) (i : Fin 16) (rest : ByteList) :
    prependWordLE (packDigest a i).val rest =
      .cons (oct a (4*i.val)).toNat (.cons (oct a (4*i.val+1)).toNat
        (.cons (oct a (4*i.val+2)).toNat (.cons (oct a (4*i.val+3)).toNat rest))) := by
  have bound : ∀ j, (oct a j).toNat < 256 := fun _ => UInt8.toNat_lt _
  have h0 := bound (4*i.val)
  have h1 := bound (4*i.val+1)
  have h2 := bound (4*i.val+2)
  have h3 := bound (4*i.val+3)
  rw [← WireLift.prependWordLE_packWordLE _ _ _ _ h0 h1 h2 h3 rest]
  have heq : (packDigest a i).val = packWordLE (oct a (4*i.val)).toNat
      (oct a (4*i.val+1)).toNat (oct a (4*i.val+2)).toNat (oct a (4*i.val+3)).toNat := by
    unfold packDigest
    dsimp only
    rw [ZMod.val_natCast]
    unfold oct at *
    unfold packWordLE
    rw [Nat.mod_eq_of_lt]
    · omega
    · unfold Aiur.Library.U32.Goldilocks.modulus
      omega
  exact congrArg (fun w => prependWordLE w rest) heq

/-- The sixteen field arguments carried by a verified leaf recover the
original 64-byte address under the compiled VM's own byte conversion. -/
theorem unpack (a : Address) (size : a.hash.size = 64) :
    addressOfAddr64 (addr64OfDigest16 (packDigest a)) = a := by
  have h : List.ofFn (fun i : Fin 64 => oct a i.val) = a.hash.data.toList := by
    apply List.ext_getElem
    · simp [show a.hash.data.size = 64 from size]
    · intro i hi hj
      rw [List.getElem_ofFn, Array.getElem_toList]
      have lt : i < a.hash.data.size := by simpa using hj
      simp only [oct, Array.getD, lt, ↓reduceDIte]
      rfl
  have bytes : byteListToUInt8List (addr64ToByteList (addr64OfDigest16 (packDigest a))) =
      List.ofFn (fun i : Fin 64 => oct a i.val) := by
    simp only [addr64OfDigest16, addr64ToByteList, prependAddr64, prependDigestWords,
      word, byteListToUInt8List, UInt8.ofNat_toNat]
    rfl
  unfold addressOfAddr64 addressOfByteList byteArrayOfByteList
  rw [bytes, h]

/-- The accepted VM statement has the complete B2M16 address of the bytes
read from the VM's actual parameters. The two byte arrays need not be equal. -/
theorem authenticated_input {statement : ByteArray} {p : VerifyParams}
    (h : b2m16PureAddr64 p.claim =
      addr64OfDigest16 (packDigest (Address.b2m16 statement))) :
    Address.b2m16 (byteArrayOfByteList p.claim) = Address.b2m16 statement := by
  change Address.b2m16Pure _ = _
  rw [← addressOfAddr64_b2m16PureAddr64, h]
  exact unpack (Address.b2m16 statement) (Address.b2m16Pure_size statement)

universe w

/-- Compose the compiled VM's 16-scalar ABI with a verified shape-0 wrapper.
The certificate and bounded VM execution justify the semantic conclusion
at the leaf. The successful observed wrapper transfers it to the root's
independently supplied statement. In particular, the VM's authenticated
bytes have the same complete address as that statement.

Both verification results, the actual evaluations and the checked heap
correspondence are required. This theorem does not infer the evaluations
from proof acceptance or certify a probability bound. -/
theorem compiled_leaf_wrap (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id} {cap : Nat}
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert)
    {rom : WidthROM Fp} {rows : List (Circuit.WeightedRow Fp)} {heap : Heap Fp}
    (valid : rom.Valid) (romBound : rom.entries.length ≤ cap) (rowBound : rows.length ≤ cap)
    (cells : HeapInROM (cert.compiled.traceROM rom) heap)
    (trace : (cert.compiled.traceROM rom).Valid)
    {claim : Ix.Claim}
    (vm : Generic.OpenSource.EvalFnBounded source.world (depthCallBound cert rows.length)
      entry ((List.ofFn (packDigest (Address.b2m16 (Ix.Claim.ser claim)))).map .field)
      [] (.tuple []) heap)
    {vmKey selfKey zkKey childEnv rootEnv statement : ByteArray}
    {zk : Bool} {vmIdx aggrIdx : Nat}
    (childOk : v7Backend.verifyV7Envelope false vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else selfKey)
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes
        (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = .ok ())
    {s : Checked} {h h' : Heap Fp} {cs : Calls} {r vmAddr selfAddr : Val}
    (wire : carriesBody cs childEnv = true)
    (wrap : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx
        (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx)))
        (packDigest (Address.b2m16 statement))) h r h' cs) :
    Address.b2m16 (Ix.Claim.ser claim) = Address.b2m16 statement ∧
    IxVMCompiledFidelityConclusion V (packDigest (Address.b2m16 statement)) ∧
    ∃ p : VerifyParams,
      let d := addr64OfDigest16 (packDigest (Address.b2m16 statement))
      PartitionGlue.ParamsByteListOk p ∧
      verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      Address.b2m16 (byteArrayOfByteList p.claim) = Address.b2m16 statement := by
  have same := (leafWrap (zk := zk) (zkKey := zkKey) childOk rootOk wire wrap).1
  rw [same] at vm
  obtain ⟨p, hp, hv⟩ := program (packDigest (Address.b2m16 statement))
    rom rows heap valid romBound rowBound cells trace vm
  have fidelity := ixvmCompiledFidelityConclusion_of_verify_eq_one V
    (d16 := packDigest (Address.b2m16 statement)) hp hv
  refine ⟨same, fidelity, ?_⟩
  obtain ⟨q, hq, hverify, hhash, _⟩ := fidelity
  exact ⟨q, hq, hverify, authenticated_input hhash⟩

end IxCCAiur.IxVM.V7VerifiedWrap
