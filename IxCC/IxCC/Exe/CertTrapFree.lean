import IxCC.Compile
import IxCC.Exe.CertShaped
import IxCC.Ground.PipelineT

/-!
# The trap-free array grounding hooks (`IxCC.Exe.CertTrapFree`)

The array route's HOOK (b) (`Compile.checkGroundReplayT`, `Exe.Cert.checkArtifactGroundedT`) with
the trap-free decisions added (`groundShapeCheckSrcATB`): the array grounding on the claim's
kernel `k`, and `groundShapeCheckSrcAT` on a second kernel `k'`, both about the same source
program and root. Acceptance gives the claim's grounding on `k` and that the source never traps
at root 0 (`IxCC.Correct.groundShapeCheckSrcATB_sound`). Reached only under
`ixcc compile --trap-free`.

**The in-range record is untrusted data.** `k'` is the kernel's acceptance (`KernelFront.accept`)
of the closure's environment with the records of an extra Ixon environment added
(`trapFreeKernel`): every record, the extra ones included, is checked by the kernel again. The
soundness theorem holds for every kernel `k'`, so nothing about the extra bytes is assumed: a
truncated or extended record (any byte outside its decoded anonymous sections), or a corrupted
or ill-typed one, is refused (`trapFree.blob`), and a record whose
statement is not the in-range statement makes `arrayLtStmtOkB` refuse (`trapFree.arrayLt`). The
address of the in-range theorem is likewise only a hint: `ltKeysOf` maps every `getInternal`
entry to it, and the gate checks the record found there.
-/

set_option autoImplicit false

namespace IxCC.Correct

/-- `env` with the records, blobs and hints of `extra` it lacks. -/
def mergeEnv (env extra : Ixon.V3.Env) : Ixon.V3.Env :=
  { env with
    consts := extra.consts.fold (fun m a x => if m.contains a then m else m.insert a x) env.consts
    blobs := extra.blobs.fold (fun m a x => if m.contains a then m else m.insert a x) env.blobs
    hints := env.hints ++ extra.hints.filter fun h => !env.consts.contains h.1 }

/-- **The second kernel**: the kernel's acceptance of `env` with the records of the Ixon
environment `extraBytes`, and the program read against it. -/
def trapFreeKernel (env : Ixon.V3.Env) (p : Src.Program) (extraBytes : ByteArray)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except String Src.KernelFront.Kernel := do
  let extra ← (Ixon.V3.decodeAnonymousEnv extraBytes).mapError
    fun m => s!"trapFree.blob: the in-range record does not decode: {m}"
  unless extra.metadata.size == 0 do
    throw s!"trapFree.blob: the in-range record has {extra.metadata.size} bytes after its anonymous \
      sections (a truncated or extended record)"
  let acc ← (Src.KernelFront.accept (mergeEnv env extra) limits).mapError
    fun r => s!"trapFree.blob: the kernel refuses the closure with the in-range record: {r.report}"
  let rd ← (Src.KernelFront.Reading.build acc p).mapError
    fun m => s!"trapFree.blob: the program does not read against the extended environment: {m}"
  pure { acc, rd, fe := Ix.Kernel.mkFEnv acc.env }

/-- Every `getInternal` entry of `src`, mapped to the address `thm`. -/
def ltKeysOf (src : Src.Program) (thm : Ixon.Address) : List (Src.CId × Ixon.Address) :=
  (List.range src.size).filterMap fun c =>
    match src.table.resolveOf c with
    | some (.array .getInternal _) => some (c, thm)
    | _ => none

/-- **The array grounding on `k`, trap-free on `k'`**, for the same source program and root:
`groundShapeCheckSrcA` on `k` (whose ABI is returned), then `groundShapeCheckSrcAT` on `k'`. -/
def groundShapeCheckSrcATB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (sc : SrcShape.Cert) (thm : Ixon.Address) (target : Ixon.Address) :
    Except String Abi :=
  match groundShapeCheckSrcA k src checked ann view sc target with
  | .error e => .error e
  | .ok abi =>
    match groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | .ok _ => .ok abi
    | .error e => .error e

/-- `groundShapeCheckSrcATB` on a zero-RC / immortal artifact (`groundShapeCheckA`'s arguments). -/
def groundShapeCheckAT (k' : Src.KernelFront.Kernel) (thm : Ixon.Address)
    (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact) (sc : SrcShape.Cert)
    (target : Ixon.Address) : Except String Abi :=
  groundShapeCheckSrcATB inp.kernel k' a.src a.checked c.relevance (a.front.view 0) sc thm target

/-- `groundShapeCheckSrcATB` on a replayed RC front (`groundShapeCheckRcFrontA`'s arguments). -/
def groundShapeCheckRcFrontAT (k' : Src.KernelFront.Kernel)
    (thm : Ixon.Address) (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  groundShapeCheckSrcATB inp.kernel k' f.src f.checked c.base.relevance (f.view 0) sc thm target

end IxCC.Correct

namespace IxCC.Compile

/-- `checkGroundReplayT` with the trap-free decisions on the second kernel `k'`. -/
def checkGroundReplayAT (k' : Src.KernelFront.Kernel) (thm : Ixon.Address)
    (inp : Recheck.Input) (rep : Replay) (kind : X86.Exe.Cert.ExeKind) (target : Ixon.Address)
    (sc : SrcShape.Cert) : Except Recheck.Err IxCC.Correct.Abi :=
  match kind, rep with
  | .plain, .zero cert a =>
    match IxCC.Correct.groundShapeCheckAT k' thm inp cert a sc target with
    | .ok abi => .ok abi
    | .error msg => .error { stage := .cert, code := "ground.trapFree", message := msg }
  | .plain, .plain cert rc _ =>
    match IxCC.Correct.groundShapeCheckRcFrontAT k' thm inp cert rc.front sc target with
    | .ok abi => .ok abi
    | .error msg => .error { stage := .cert, code := "ground.trapFree", message := msg }
  | .machine, _ =>
    .error { stage := .cert, code := "ground.kind",
             message := "grounding covers plain executables only (use --shape-only for machines)" }
  | .bytes, _ =>
    .error { stage := .cert, code := "ground.kind",
             message := "--trap-free does not cover standard-input executables" }

end IxCC.Compile

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-- `checkArtifactGroundedT` with the trap-free decisions on the second kernel `k'`. -/
def checkArtifactGroundedAT (k' : Src.KernelFront.Kernel)
    (thm : Ixon.Address) (cfg : Recheck.Config)
    (inp : Recheck.Input) (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind)
    (certText : String) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Recheck.Err IxCC.Correct.Abi :=
  checkArtifactGroundedWith (IxCC.Correct.groundShapeCheckAT k' thm)
    (fun inp c rc => IxCC.Correct.groundShapeCheckRcFrontAT k' thm inp c rc.front)
    (IxCC.Correct.groundShapeCheckRcFrontAT k' thm) cfg inp policy target kind certText a sc

end IxCC.Exe.Cert

namespace IxCC.Compile

/-- `trapFreeKernel` on the checked input's environment and table-free program, its refusal as
`ground.trapFree`. -/
def trapFreeKernelOf (inp : Recheck.Input) (extraBytes : ByteArray) :
    Except Recheck.Err Src.KernelFront.Kernel :=
  (IxCC.Correct.trapFreeKernel inp.env inp.program extraBytes).mapError
    fun m => { stage := .cert, code := "ground.trapFree", message := m }

end IxCC.Compile
