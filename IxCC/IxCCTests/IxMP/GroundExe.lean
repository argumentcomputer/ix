import IxCCTests.IxMP.Ground

/-! # `ixmp-ground --exe`: the grounded verifier on a shipped executable (lane R, E6)

Runs the grounded verifier `IxCC.Correct.verifySoundShipped` (`verifySoundShipped_sound`: `Tier1 ∧
Tier2`, relative to the kernel's meaning) on an executable file as `ixcc compile … --embed-cert
--cert-mode 01` writes it, with its `--opt` certificate when it was built with `--opt`:

1. the file's trailer and payload (`extractTrailer`, `Payload.decode`), the embedded claim, closure,
   equations and certificate file, and ingress exactly as `ixcc verify-exe` does
   (`Exe.Cert.verifyExeBytes`);
2. the certificate in the verifier's form (`ZeroOrRcRawCert`): a certificate of the rc-opt route
   becomes `.rcOpt` with its ownership part in the algebraic form, built from the replayed
   ownership program (untrusted: the verifier replays it); one of the opt route `.opt`; the
   plain-RC (rc route) and zero-RC (plain route) certificates `.plainRc` and `.zero`;
3. the witnesses its producers compute (the core rebuilt from the replay, the key map, the
   closure, the instance walk, the shape certificates of `produceAllT` and `shapeCertOf`), then
   `verifySoundShipped` on the file's bytes: the verdict is the verifier's answer about the file,
   since it checks the file's assembly (`checkTrailer core payload file`) against the core it
   rebuilds itself; when it refuses, the array route's verifier `Exe.Cert.verifyExeBytesGroundedT`
   (`correctGroundedShippedA_of_verifyExeBytesGroundedT`) on the same file, closure and
   equations;
4. three negative controls, which must be refused: the certificate with one immediate operand of a
   validated replacement in its optimisation trace changed (`tamperTrace`), the file with one byte of its core changed, and
   certificate with one array entry made theorem-free (`theoremFreeCert`, the array-entry review's
   hostile certificate; absent when the table has no array entry but `Array.mk`).

Exit `0`: accepted, and every control refused; `1`: refused; `2`: not read; `3`: a control accepted
(a failure of the verifier). This is a test program; it proves nothing. -/

namespace IxCCTests.IxMP.GroundExe

open IxCC IxCC.Correct
open IxCCTests.IxMP.Ground (Verdict keyMapOf)

/-! ## The negative control: a tampered optimised program -/

/-- An assignment's right-hand side with its immediate operand changed, if it has one. -/
def tamperRhs : Lir.Rhs → Option Lir.Rhs
  | .arg (.imm k) => some (.arg (.imm (k + 1)))
  | .bin o w a (.imm k) => some (.bin o w a (.imm (k + 1)))
  | _ => none

/-- A block body with its first immediate assignment operand changed. -/
def tamperBody (body : Array Lir.Stmt) : Option (Array Lir.Stmt) := Id.run do
  for i in [0:body.size] do
    if let some (.assign x r) := body[i]? then
      if let some r' := tamperRhs r then
        return some (body.modify i fun _ => .assign x r')
  return none

/-- Patch blocks with the first immediate assignment operand of any of them changed. -/
def tamperBlocks : List (Nat × Lir.Block) → Option (List (Nat × Lir.Block))
  | [] => none
  | (l, b) :: rest =>
      match tamperBody b.body with
      | some body' => some ((l, { b with body := body' }) :: rest)
      | none => (tamperBlocks rest).map ((l, b) :: ·)

/-- The trace with the patch of its first tamperable validated replacement changed, so that the
replacement is no longer the candidate its plan validates. -/
def tamperTrace : Lir.Opt.Trace → Option Lir.Opt.Trace
  | [] => none
  | s :: t =>
      match s with
      | .check fi pt pl =>
          match tamperBlocks pt.blocks with
          | some bs => some (.check fi { pt with blocks := bs } pl :: t)
          | none => (tamperTrace t).map (s :: ·)
      | _ => (tamperTrace t).map (s :: ·)

/-- The certificate with its optimisation trace tampered (the `--opt` kinds only). -/
def tamperCert : ZeroOrRcRawCert → Option ZeroOrRcRawCert
  | .rcOpt c => (tamperTrace c.trace).map fun t => .rcOpt { c with trace := t }
  | .opt c => (tamperTrace c.trace).map fun t => .opt { c with trace := t }
  | _ => none

/-! ## The negative control: a theorem-free array entry (array-entry review)

The certificate's first `Array` entry other than `Array.mk` with its theorem replaced by the
constant itself (`thm == f`, the form `Table.Array.checkArrayPrim` admits for the nine pinned
constants): the table's replay accepts it, the code is the same, and the grounded verifier must
refuse it, because `arrayB` asks for a stored equation theorem (`ArrayFire.lean`, `arrayStmtOkB`). -/

/-- The resolve column with its first non-`mk` array entry made theorem-free, and that entry. -/
def theoremFreeResolve (rs : List (Src.CId × Src.Table.Entry)) :
    Option (List (Src.CId × Src.Table.Entry) × Src.CId) :=
  match rs.findIdx? (fun e => match e.2 with
      | .array op thm => op != .mk && thm != e.1
      | _ => false) with
  | some i =>
    let f := (rs.getD i default).1
    match (rs.getD i default).2 with
    | .array op _ => some (rs.set i (f, .array op f), f)
    | _ => none
  | none => none

/-- The certificate with one array entry made theorem-free (the kinds whose table is at hand). -/
def theoremFreeCert : ZeroOrRcRawCert → Option (ZeroOrRcRawCert × Src.CId)
  | .rcOpt c => (theoremFreeResolve c.rc.base.table.resolve).map fun (rs, f) =>
      (.rcOpt { c with rc := { c.rc with base := { c.rc.base with
        table := { c.rc.base.table with resolve := rs } } } }, f)
  | .plainRc c => (theoremFreeResolve c.base.table.resolve).map fun (rs, f) =>
      (.plainRc { c with base := { c.base with table := { c.base.table with resolve := rs } } }, f)
  | .zero c => (theoremFreeResolve c.table.resolve).map fun (rs, f) =>
      (.zero { c with table := { c.table with resolve := rs } }, f)
  | .opt _ => none

/-! ## The verifier's certificate for the embedded file -/

/-- The grounded verifier's certificate for an embedded certificate file, read along the route its
header names, with its kind. The algebraic ownership certificates are built from the replayed
ownership program (untrusted; the verifier replays them). -/
def rawCertOf (cfg : Recheck.Config) (P : Src.Program) (certBytes : ByteArray) :
    Except String (String × ZeroOrRcRawCert) := do
  match ← (Recheck.RouteCert.ofBytes certBytes).mapError (·.render) with
  | .rcOpt c =>
    let a ← (Recheck.OptReplay.runOptRc cfg P c).mapError (·.render)
    pure ("plain-RC --opt", .rcOpt
      { rc := Recheck.RcReplay.RcRawCert.ofOwned c.rc.base a.front.fir a.front.own.bodies
          a.front.own.borrows a.front.own.uniqs
        trace := c.trace })
  | .opt c => pure ("immortal/zero-RC --opt", .opt c)
  | .rc c =>
    let a ← (Recheck.RcReplay.runUnified cfg P c).mapError (·.render)
    pure ("plain-RC", .plainRc (Recheck.RcReplay.RcRawCert.ofOwned c.base a.front.fir
      a.front.own.bodies a.front.own.borrows a.front.own.uniqs))
  | .plain c => pure ("immortal/zero-RC", .zero c)

/-! ## The run -/

/-- What the run found: the verdict, and the negative controls (name, accepted?). -/
structure Result where
  verdict : Verdict
  controls : List (String × Bool) := []

/-- A refusal before the verifier's run. -/
def refused (stage detail : String) : Result :=
  { verdict := { accepted := false, stage, detail } }

/-- The verdict of `verifySoundShipped` on the executable file `exePath` (closure and equations
from the file, else from `ixe`, `eqs`). -/
def runExe (exePath ixe eqs : String) : IO (Option Result) := do
  let exeBytes ← IO.FS.readBinFile exePath
  let (_coreSz, payloadBytes) ← match X86.Exe.Cert.extractTrailer exeBytes with
    | .ok p => pure p
    | .error e => IO.println s!"trailer: {e.render}"; return none
  let payload ← match X86.Exe.Cert.Payload.decode payloadBytes with
    | .ok p => pure p
    | .error e => IO.println s!"payload: {e.render}"; return none
  let some cclaim := CompileClaim.ofClaimBytes payload.claimBytes
    | IO.println "claim: malformed CompileClaim bytes"; return none
  let extEnv? ← if payload.envBytes.isEmpty then some <$> IO.FS.readBinFile ixe else pure none
  let envBytes := extEnv?.getD payload.envBytes
  let hints? ← if payload.eqBytes.isEmpty then Src.Hints.ofK1String <$> IO.FS.readFile eqs
    else pure ((Src.Hints.ofBytes payload.eqBytes).mapError (·.render))
  let hints ← match hints? with
    | .ok h => pure h
    | .error e => IO.println s!"equations: {e}"; return none
  -- ingress as `verify-exe` does it
  let selCfg : Recheck.Config := { names := payload.rootNames }
  let roots := CompileClaim.selectTargetRootsH selCfg hints cclaim.target
  let inp ← match Recheck.ingressHints envBytes hints roots Src.KernelFront.defaultLimits with
    | .ok i => pure i
    | .error e => IO.println s!"ingress: {e.render}"; return none
  let extEq? := if payload.eqBytes.isEmpty then some hints.encode else none
  let cfg := Recheck.Config.forInput selCfg inp
  let (kind, cert) ← match rawCertOf cfg inp.program payload.certBytes with
    | .ok p => pure p
    | .error m => IO.println s!"certificate: {m}"; return none
  let some rep := replayOne cfg inp.program cert
    | return some (refused "replay" s!"replayOne refused the {kind} certificate")
  let src := rep.src
  let some (target, root) := src.roots.head?
    | IO.println "replay: no root"; return none
  let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
  let some ⟨_, ce⟩ := buildExeK rep.artifact layout
    | return some (refused "build" "buildExeK refused")
  let core := ce.bytes
  let env ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv envBytes).mapError fun m => IO.userError m)
  let some roleTable := env.bindingAddress
    | IO.println "ingress: the environment is not role-bound"; return none
  let r ← match readEnv env Src.KernelFront.defaultLimits with
    | .ok r => pure r
    | .error e => IO.println s!"readEnv: {e.report}"; return none
  let I := Lam.Erase.Input.ofProgram src rep.checked
  let res? := resTy src root
  let abi : Abi := match res? with
    | some res => abiOf src I rep.view0 root res
    | none => { params := List.replicate (arityOf src root) .nat, result := .nat }
  let claim : Claim :=
    { env := env.root, roleTable, target, exeCore := Ixon.Address.blake3Pure core
      platform := .x86_64Linux, abi, policy := cclaim.policy
      resources := { stack := payload.stack, region := payload.region,
                     stackBound := none, heapBound := none }
      kernelLimits := Src.KernelFront.defaultLimits, checker := default
      tiers := { functional := true, safety := true, total := false } }
  let κ := keyMapOf inp.kernel.rd src
  let Sl := closureOf src root
  let Inst := (IxCC.Grounding.instWalk src [root] instFuel).getD []
  let scT := SrcShape.Produce.produceAllT src (src.roots.map (·.2))
  let sc := shapeCertOf src
  -- the verifier, with each producer's shape certificate (it takes one; either may serve)
  let verify (c : ZeroOrRcRawCert) (shipped : ByteArray) : Bool :=
    (verifySoundShipped claim r core payloadBytes shipped cfg inp.program c scT κ Sl Inst).isSome ||
    (verifySoundShipped claim r core payloadBytes shipped cfg inp.program c sc κ Sl Inst).isSome
  let verifyA (file : ByteArray) : Bool :=
    match Exe.Cert.verifyExeBytesGroundedT file extEnv? extEq? with
    | .ok _ => true
    | .error _ => false
  let viaScalar := verify cert exeBytes
  let viaA := !viaScalar && verifyA exeBytes
  let accepted := viaScalar || viaA
  -- the conjuncts, for the account
  let trailer := X86.Exe.Cert.checkTrailer core payloadBytes exeBytes
  let shapeT := SrcShape.certOkT src scT
  let predA := match groundShapeCheckSrcA inp.kernel src rep.checked rep.ann rep.view0 scT target with
    | .ok _ => true
    | .error _ => false
  let shape := SrcShape.certOk src sc
  let pred := groundShapePred claim r sc κ Sl Inst src rep.checked rep.ann rep.view0
  let κFn := keyFnOfMap κ
  let tab := IxCC.Grounding.KTab.of r.kenv
  let env' := IxCC.Grounding.selEnv src r.kenv κFn Sl
  let badProj := Sl.filter fun c => !IxCC.Grounding.projGB src env' κFn Sl c
  let names := (Src.AutoHints.extractNamedMap env).toOption.getD {}
  let route := if viaA then "array (certOkT, NeverStuck; verifyExeBytesGroundedT)"
    else if accepted then "existing (certOk, NeverWrong; groundOkB)" else "none"
  -- the trace length, and whether the checked trace's output differs from `Lir.Opt.run`'s
  let optNote := match rep with
    | .rcOpt c a => s!"optimisation trace: {c.trace.length} steps; differs from \
        Lir.Opt.run's output {!(a.optLir == Lir.Opt.run a.front.lowered.program)}"
    | .opt c a => s!"optimisation trace: {c.trace.length} steps; differs from \
        Lir.Opt.run's output {!(a.optLir == Lir.Opt.run a.front.lowered.program)}"
    | _ => "not an --opt certificate"
  let notes := [s!"certificate: {kind}; claim policy {repr cclaim.policy}; target matches the claim \
      {target == cclaim.target}", optNote,
    s!"checkTrailer {trailer}; array route: certOkT {shapeT}, groundShapeCheckSrcA {predA}; \
      existing route: certOk {shape}, groundShapePred {pred}; budget {budgetBK src tab κFn Sl}",
    s!"route: {route}"] ++
    (badProj.take 8).map fun c =>
      let via := (IxCCTests.IxMP.Ground.projReachers src Sl c).map (IxCCTests.IxMP.Ground.nameOf names src)
      s!"ground: proj refuses {IxCCTests.IxMP.Ground.nameOf names src c} (constructor reached from {via})"
  -- the negative controls
  let tampered := match tamperCert cert with
    | some c' =>
      let rep' := (replayOne cfg inp.program c').isSome
      [(s!"tampered optimised program (replay {if rep' then "accepted it" else "refused it"})",
        verify c' exeBytes)]
    | none => []
  let flipAt := core.size / 2
  let flipped := exeBytes.set! flipAt (exeBytes.get! flipAt ^^^ 0x01)
  let theoremFree := match theoremFreeCert cert with
    | some (c', f) =>
      let rep' := (replayOne cfg inp.program c').isSome
      [(s!"array entry {IxCCTests.IxMP.Ground.nameOf names src f} made theorem-free (replay \
          {if rep' then "accepted it" else "refused it"})", verify c' exeBytes)]
    | none => []
  let controls := tampered ++ [(s!"one byte of the file's core changed (offset {flipAt})",
    verify cert flipped || verifyA flipped)] ++ theoremFree
  let verdict : Verdict :=
    if accepted then { accepted := true, stage := "none", detail := "", notes }
    else
      let stage := if !trailer then "trailer"
        else if !shapeT && !shape then "shape"
        else "ground"
      { accepted := false
        stage
        detail := s!"verifySoundShipped refused ({kind} certificate)"
        notes }
  return some { verdict, controls }

end IxCCTests.IxMP.GroundExe
