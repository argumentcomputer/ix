import IxCC.Compile
import IxCC.Exe.CertShaped
import IxCC.Ground.PipelineT
import IxCC.Exe.CertGrounded
import IxCC.Ground.ArrayLtRecord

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

namespace IxCC.Correct

/-- The zero-RC / immortal grounding hook with the trap-free decisions, on the kernel's acceptance
of the replayed input's environment with the records of `record` added (`trapFreeKernel`). -/
def trapFreeZ (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (c : Recheck.Cert) (a : Recheck.Artifact) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundShapeCheckAT k' thm inp c a sc target

/-- The plain-RC front grounding hook with the trap-free decisions (`trapFreeZ`'s kernel). -/
def trapFreeRcF (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (c : Recheck.RcReplay.Cert) (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert)
    (target : Ixon.Address) : Except String Abi := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundShapeCheckRcFrontAT k' thm inp c f sc target

end IxCC.Correct

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-- **The array route's grounded verifier with the trap-free decisions**:
`verifyExeBytesGroundedWith` at the trap-allowing shape check and the trap-free hooks
(`trapFreeZ`, `trapFreeRcF`), reading the in-range theorem at `thm` in `record`. -/
def verifyExeBytesGroundedAT (record : ByteArray) (thm : Ixon.Address) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShapeT (IxCC.Correct.trapFreeZ record thm)
    (fun inp c rc => IxCC.Correct.trapFreeRcF record thm inp c rc.front)
    (IxCC.Correct.trapFreeRcF record thm) exeBytes extEnv? extEq? limits

/-- **The executable verifier with the trailer's trap-free claim re-checked** (what `verify-exe`
and `compile --embed-cert` run): `verifyExeBytesCertified`, then, when the payload records a
trap-free claim (`trailerTrapFree`), the decisions of the route it names: a grounded plain
executable accepted on the scalar shape route (whose shape check already excludes a trap), or on
the array route with the trap-free decisions re-run on the kernel's acceptance of the closure with
the in-range record `IxCC.Correct.arrayLtRecord` added, reading the theorem at the claim's address
(`verifyExeBytesGroundedAT`). A claim that does not re-check is refused by name (`trapFree.*`). -/
def verifyExeBytesTrapFree (minLevel : CertLevel) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) : Except Err VerifiedExeCertified := do
  let vc ← verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust
  match ← trailerTrapFree exeBytes with
  | none => pure { vc with trapFree := none }
  | some claim =>
    if vc.enforcedLevel = .grounded ∧ vc.verified.exeKind = .plain then
      match claim with
      | .scalar =>
        if vc.trapAllowed = true then
          .error (Exe.err "trapFree.route"
            "the trailer claims trap-free on the scalar shape route, which refuses the program \
            (only the trap-allowing array route accepts it)")
        else pure { vc with trapFree := some .scalar }
      | .array thm =>
        if vc.trapAllowed = true then do
          let _ ← verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord thm exeBytes extEnv? extEq?
            limits
          pure { vc with trapAllowed := false, trapFree := some (.array thm) }
        else
          .error (Exe.err "trapFree.route"
            "the trailer claims trap-free on the array route, but the scalar shape route accepts \
            the program")
    else
      .error (Exe.err "trapFree.level"
        s!"the trailer claims trap-free on a {vc.enforcedLevel.render} executable; the claim \
          covers grounded plain executables only")

/-- `verifyExeBytesTrapFree` accepts only what `verifyExeBytesCertified` accepts. -/
theorem verifyExeBytesTrapFree_certified {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : verifyExeBytesTrapFree minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc) :
    ∃ vc', verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc' := by
  unfold verifyExeBytesTrapFree at h
  cases hv : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust with
  | error e => rw [hv] at h; cases h
  | ok vc' => exact ⟨vc', rfl⟩

/-- **A re-checked array-route claim**: `verifyExeBytesTrapFree` reports `.array thm` only when
`verifyExeBytesGroundedAT` accepted the same bytes with the in-range record at `thm`. -/
theorem verifyExeBytesTrapFree_array {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified} {thm : Ixon.Address}
    (h : verifyExeBytesTrapFree minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc)
    (hc : vc.trapFree = some (.array thm)) :
    ∃ vg, verifyExeBytesGroundedAT IxCC.Correct.arrayLtRecord thm exeBytes extEnv? extEq?
      limits = .ok vg := by
  unfold verifyExeBytesTrapFree at h
  cases hv : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust with
  | error e => simp [hv, bind, Except.bind] at h
  | ok v =>
    cases ht : trailerTrapFree exeBytes with
    | error e => simp [hv, ht, bind, Except.bind] at h
    | ok claim? =>
      simp only [hv, ht, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; cases hc; done)
        | (cases h; cases hc; exact ⟨_, by assumption⟩)

/-- **A re-checked scalar-route claim**: `verifyExeBytesTrapFree` reports `.scalar` only when the
scalar grounded verifier (`verifyExeBytesGrounded`) accepted the same bytes with the same verified
record. Its shape check is `checkArtifactShape`, whose acceptance empties `GoesWrong` (a trap
included) at root 0 (`checkArtifactShape_immortal_notWrong`, `checkArtifactShape_plainRc_notWrong`). -/
theorem verifyExeBytesTrapFree_scalar {minLevel : CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {vc : VerifiedExeCertified}
    (h : verifyExeBytesTrapFree minLevel exeBytes extEnv? extEq? limits bigNatTrust = .ok vc)
    (hc : vc.trapFree = some .scalar) :
    ∃ vg : VerifiedExeGrounded, vg.verified = vc.verified ∧
      verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg := by
  unfold verifyExeBytesTrapFree at h
  cases hv : verifyExeBytesCertified minLevel exeBytes extEnv? extEq? limits bigNatTrust with
  | error e => simp [hv, bind, Except.bind] at h
  | ok v =>
    cases ht : trailerTrapFree exeBytes with
    | error e => simp [hv, ht, bind, Except.bind] at h
    | ok claim? =>
      simp only [hv, ht, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; cases hc; done)
        | (cases h
           obtain ⟨vg, hvg, hg⟩ := verifyExeBytesCertified_grounded_scalar (vc := v) hv
             (‹v.enforcedLevel = .grounded ∧ v.verified.exeKind = .plain›).1
             (by simpa using ‹¬v.trapAllowed = true›)
           exact ⟨vg, hvg, hg⟩)

end IxCC.Exe.Cert
