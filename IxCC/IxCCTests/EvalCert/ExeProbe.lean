import IxCCTests.EvalCert.VerifierProbe

/-! # The executable writer's check, piece by piece, in a kernel (lane-owned, manual)

`VerifierProbe.pCheckWith` (`X86.Exe.checkWith`, the structural ELF check of the assembled file)
gives no verdict in Lean's kernel within 1500 s. Each probe here is one conjunct of `checkFor`
(IxCC/X86/Exe/Validate.lean) on the fib artifact's plan and assembled bytes, so the cost of each
is the difference from `pAssemble`. For `KernelProbe`. -/

namespace IxCCTests.EvalCert.ExeProbe

set_option autoImplicit false

open IxCC IxCC.X86 IxCC.X86.Exe IxCCTests.EvalCert.VerifierProbe

/-- The plan and the assembled bytes. -/
noncomputable def built : Option (Input × ObjectParts × Plan × ByteArray) :=
  planned.map fun (i, parts, pl) => (i, parts, pl, assemble i parts pl)

/-- One conjunct, on the built file. -/
noncomputable def on (f : Input → Plan → ByteArray → Bool) : Bool :=
  match built with
  | some (i, _, pl, bytes) => f i pl bytes
  | none => false

noncomputable def pObjectParts : Bool :=
  match exeIn with
  | some i => (objectParts i.object i.root).toBool
  | none => false

noncomputable def pReadParse : Bool := on fun _ _ bytes => (Read.parse bytes).isSome
noncomputable def pElfParse : Bool := on fun i _ _ => (ELFRead.parse i.object).isSome
noncomputable def pHeader : Bool := on fun i pl bytes =>
  match Read.parse bytes with
  | some view => view.header == expectedHeaderFor (programCount i.frame.segments.length) pl.placement &&
      view.programs == expectedProgramsFor i.frame.segments pl.placement
  | none => false
noncomputable def pSize : Bool := on fun _ pl bytes => bytes.size == pl.placement.fileSize
noncomputable def pGaps : Bool := on fun _ pl bytes => gapsZero bytes pl.placement
noncomputable def pText : Bool := on fun i pl bytes =>
  match ELFRead.parse i.object with
  | some parsed => ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize == some parsed.text
  | none => false
noncomputable def pData : Bool := on fun i pl bytes =>
  ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize ==
    some (i.frame.data (fileBase + pl.placement.dataOffset))
noncomputable def pDataBytes : Bool := on fun i pl _ =>
  (i.frame.data (fileBase + pl.placement.dataOffset)).size == pl.placement.dataSize
noncomputable def pShellSlice : Bool := on fun _ pl bytes =>
  ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize == some pl.shell
noncomputable def pCalls : Bool := on fun i pl bytes => pl.calls.all (callLands i.object bytes pl.placement)

/-! The kernel-evaluable twins (`IxCC/X86/Exe/ValidateK.lean`), on the same inputs. -/

noncomputable def pObjectPartsK : Bool :=
  match exeIn with
  | some i => (objectPartsK i.object i.root).toBool
  | none => false

noncomputable def pCheckWithK : Bool := on fun i pl bytes => checkWithK i pl bytes
noncomputable def pShellOkK : Bool := on fun i pl bytes => shellOkK i.frame i.object pl bytes

end IxCCTests.EvalCert.ExeProbe
