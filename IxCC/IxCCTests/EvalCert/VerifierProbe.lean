import IxCCCorrect.CompileCertified
import IxCCCorrect.GroundShape
import IxCCCorrect.Reading
import IxCCTests.Recheck.Artifacts.Fib
import IxCCTests.EvalCert.AdmittedFib

/-! # Reduction probes for the soundness verifier's pieces on fib (Phase 7, lane-owned)

The soundness theorems (`tier1Check_sound`, `plain_exe_tier1Stdout_shaped`,
`compileCertified_sound`) need, besides the environment's admission, only the certificate
checker on untrusted producer outputs (`Recheck.run cfg P cert` for any `cfg`, `P`, `cert`), the
executable writer (`Exe.build`), the shape decision (`certOk`, `rootOk` on any shape certificate)
and the grounding decision (`groundOkB`). Each probe is one piece on the committed fib artifact
(`IxCCTests.Recheck.Artifacts.Fib`: the producer's program, configuration and certificate) or on
the decoded fib environment (`AdmittedFib.env`), for `KernelProbe` (Lean's kernel) and IxVM's
`Eval(p, yes)`. Manual; not imported by any library. -/

namespace IxCCTests.EvalCert.VerifierProbe

set_option autoImplicit false

open IxCC IxCC.Correct IxCCTests.Recheck.Artifacts.Fib

/-- The checker's artifact (`none` if it refuses). -/
noncomputable def art : Option Recheck.Artifact := (Recheck.run cfg program cert).toOption

/-- The certificate checker (the `RecheckFibCheck` claim's run). -/
noncomputable def pRun : Bool := art.isSome

/-- The executable writer after the checker (`Exe.build a {}`: layout, ELF, the executable's own
certificate check). -/
noncomputable def pBuild : Bool :=
  match art with
  | some a => (IxCC.Exe.build a {}).toBool
  | none => false

/-- The untrusted shape producer (not part of a verifier: its certificate would be data). -/
noncomputable def pShapeProd : Bool :=
  match art with
  | some a => (shapeCertOf a.src).insts.length < maxShapeInsts
  | none => false

/-- The shape decision with the producer's certificate (`shapeZero a 1`: producer, `certOk`,
`rootOk`). -/
noncomputable def pShape : Bool :=
  match art with
  | some a => (shapeZero a 1).toBool
  | none => false

/-- IxCK's reader on the decoded fib environment (`readEnv`: the order, byte admission, the role
table, the prelude, the decode, the reader, the install half of the fold). -/
noncomputable def pReadEnv : Bool := (readEnv AdmittedFib.env Src.KernelFront.defaultLimits).toBool

/-- The entry's inputs alone (`KernelFront.prepare`: the binding section, the admitted table, the
prelude, the records in check order). -/
noncomputable def pPrepare : Bool :=
  (Src.KernelFront.prepare AdmittedFib.env Src.KernelFront.defaultLimits).toBool

/-! The executable writer's stages (`X86.Exe.writeChecked`), each after the checker. -/

/-- The writer's input (`Exe.input`: the root's fragment and the layout check). -/
noncomputable def exeIn : Option X86.Exe.Input :=
  match art with
  | some a => (IxCC.Exe.input a {}).toOption
  | none => none

noncomputable def pExeInput : Bool := exeIn.isSome

/-- The object's parts and the plan. -/
noncomputable def planned : Option (X86.Exe.Input × X86.Exe.ObjectParts × X86.Exe.Plan) :=
  match exeIn with
  | some i =>
    match X86.Exe.objectParts i.object i.root with
    | .ok parts =>
      match X86.Exe.plan i parts with
      | .ok pl => some (i, parts, pl)
      | .error _ => none
    | .error _ => none
  | none => none

noncomputable def pPlan : Bool := planned.isSome

/-- The assembled bytes (3122 for fib). -/
noncomputable def pAssemble : Bool :=
  match planned with
  | some (i, parts, pl) => (X86.Exe.assemble i parts pl).size == 3122
  | none => false

/-- The structural ELF check of the assembled bytes. -/
noncomputable def pCheckWith : Bool :=
  match planned with
  | some (i, parts, pl) => X86.Exe.checkWith i pl (X86.Exe.assemble i parts pl)
  | none => false

/-- The shell's independent byte decoder (`Shell.check`). -/
noncomputable def pShellOk : Bool :=
  match planned with
  | some (i, parts, pl) => X86.Exe.shellOk i.frame i.object pl (X86.Exe.assemble i parts pl)
  | none => false

def yes : Bool := true

end IxCCTests.EvalCert.VerifierProbe
