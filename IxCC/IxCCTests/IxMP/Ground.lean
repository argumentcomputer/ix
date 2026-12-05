import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.CompileCertified
import IxCCCorrect.GroundCheck
import IxCCCorrect.GroundShape
import IxCC.Compile
import IxCC.Src.AutoHints

/-! # `ixmp-ground`: the grounded verifier's verdict on a compiled program (lane R, harness mode)

For lane S's coverage table (the column "grounded"): compiles a closure on the certified plain-RC
route exactly as the command line's certified path does (ingress with the `ix compile` sidecar,
`Compile.certify .on` under `withRetry`, `Compile.build`), then runs the grounded verifier
`IxCC.Correct.verifySound` (and, when it accepts, `verifySoundShipped` on the file with an
attached trailer) with the witnesses its producer side computes (`shapeCertOf`, the reading's key
map, `closureOf`, `instWalk`), as `IxCCTests/EvalCert/VerifySoundProbe.lean` does for `fib`.

An accepted program is **accepted by the grounded verifier** (`verifySoundShipped_sound`: `Tier1 ∧
Tier2`, relative to the kernel's meaning). A refused one gets the first refusing stage, in
`verifySoundCore`'s order, and the conjunct that refuses: `replay`, `build`, `bytes`, `shape`
(`SrcShape.certOk`, with the first instances `entryOk` refuses), `ground` (`budget`, then
`groundOkB`'s first refusal by name, `groundRefusal`, then `shapeRoot`, then `abi`). The word
conjunct's view of the closure (how many entries of each kind, and which `.array`/`.limb` entries
`wordB` refuses) is printed under `ground` refusals.

This is a test program: it reports and asserts nothing; its exit code is `0` (accepted), `1`
(refused) or `2` (did not compile). -/

namespace IxCCTests.IxMP.Ground

open IxCC IxCC.Correct

/-- The reading's key map as the grounded verifier takes it (`verifySound`'s `κ`). -/
def keyMapOf (rd : Src.KernelFront.Reading) (src : Src.Program) : Src.NatMap IxCC.Grounding.KKey :=
  src.consts.toList.foldl (fun m (c, _) =>
    match rd.key? c with
    | some k => m.insert c k
    | none => m) .leaf

/-- A constant's name from the closure's metadata, else its address. -/
def nameOf (names : Std.HashMap String Ixon.Address) (p : Src.Program) (c : Src.CId) : String :=
  let a := p.addr c
  match names.toList.find? (fun (_, b) => b == a) with
  | some (n, _) => n
  | none => s!"#{((toString a).take 10).toString}"

/-- The kind of a table resolution. -/
def kindOf : Option Src.Resolve → String
  | some (.prim op) => s!"prim {op.name}"
  | some (.csimp ..) => "csimp"
  | some (.eqn ..) => "eqn"
  | some (.case _) => "case"
  | some (.word w op _) => s!"word {op.leanName w}"
  | some (.array op _) => s!"array {repr op}"
  | some (.limb op _) => s!"limb {op.leanName}"
  | none => "body"

/-- What the tool found. -/
structure Verdict where
  accepted : Bool
  stage : String
  detail : String
  notes : List String := []

def Verdict.render (label : String) (v : Verdict) : List String :=
  let head := if v.accepted then
      s!"ground {label}: accepted by the grounded verifier (Tier1 ∧ Tier2, relative to the kernel's meaning)"
    else s!"ground {label}: refused at {v.stage}: {v.detail}"
  head :: v.notes.map ("  " ++ ·)

/-- The tool's run on one closure. -/
def run (ixe eqs rootName : String) : IO (Option Verdict) := do
  let bytes ← IO.FS.readBinFile ixe
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  -- as the command line's certified path: an `ix/compile-equations/2` sidecar is normalized
  -- against the closure's names, and ingress then takes its roots
  let env0 ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv bytes).mapError fun m => IO.userError m)
  let (json, roots) ← match Src.AutoHints.normalizeEquationsJson env0 json [rootName] with
    | .ok (k1, true) => pure (k1, ([] : List String))
    | .ok (j, false) => pure (j, [rootName])
    | .error m => IO.println s!"hints: {m}"; return none
  let inp ← match Recheck.ingress bytes json roots with
    | .ok i => pure i
    | .error e => IO.println s!"ingress: {e.render}"; return none
  let some (target, root) := inp.program.roots.head?
    | IO.println "ingress: no root"; return none
  let some roleTable := inp.env.bindingAddress
    | IO.println "ingress: the environment is not role-bound"; return none
  let cfg : Recheck.Config := ({} : Recheck.Config).forInput inp
  let certified ← match Compile.withRetry cfg (fun cfg => Compile.certify .on cfg inp) with
    | .ok c => pure c
    | .error e => IO.println s!"compile: {e.stage.name}: {e.code}: {e.message}"; return none
  let checked : Compile.Checked := { certified with inp, roleTable }
  let opts : Compile.Options := { rc := .on, name := some rootName }
  let out ← match Compile.build target opts checked with
    | .ok o => pure o
    | .error e => IO.println s!"build: {e.stage.name}: {e.code}: {e.message}"; return none
  let tup : ZeroOrRcRawCert × Src.Program × Src.Relevance.Checked ×
      Src.Relevance.Ann × (Option Sem.Obs → Option (Option Sem.Obs)) :=
    match checked.replay with
    | .zero c a => (.zero c, a.src, a.checked, c.relevance, a.front.view 0)
    | .plain c rc _ =>
      (.plainRc (Recheck.RcReplay.RcRawCert.ofOwned c.base rc.front.fir rc.front.own.bodies
          rc.front.own.borrows rc.front.own.uniqs),
        rc.front.src, rc.front.checked, c.base.relevance, rc.front.view 0)
  let (cert, src, srcChecked, ann, view0) := tup
  let env ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv bytes).mapError fun m => IO.userError m)
  let r ← match readEnv env opts.kernelLimits with
    | .ok r => pure r
    | .error e => IO.println s!"readEnv: {e.report}"; return none
  let names := (Src.AutoHints.extractNamedMap env).toOption.getD {}
  let κ := keyMapOf inp.kernel.rd src
  let Sl := closureOf src root
  let walk := IxCC.Grounding.instWalk src [root] instFuel
  let Inst := walk.getD []
  let sc := shapeCertOf src
  let I := Lam.Erase.Input.ofProgram src srcChecked
  let κFn := keyFnOfMap κ
  let tab := IxCC.Grounding.KTab.of r.kenv
  let lpsOf := lpsMapK tab κFn
  let env' := IxCC.Grounding.selEnv src r.kenv κFn Sl
  let res? := resTy src root
  let abi : Abi := match res? with
    | some res => abiOf src I view0 root res
    | none => { params := List.replicate (arityOf src root) .nat, result := .nat }
  let claim : Claim :=
    { env := env.root, roleTable, target, exeCore := Ixon.Address.blake3Pure out.exe
      platform := .x86_64Linux, abi, policy := checked.policy
      resources := { stack := opts.layout.stack, region := opts.layout.region,
                     stackBound := none, heapBound := none }
      kernelLimits := opts.kernelLimits, checker := default
      tiers := { functional := true, safety := true, total := false } }
  let kinds := Sl.foldl (fun acc c =>
    let k := (kindOf (src.table.resolveOf c)).splitOn " " |>.head!
    match acc.find? (·.1 == k) with
    | some _ => acc.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
    | none => acc ++ [(k, 1)]) ([] : List (String × Nat))
  -- the stored helper theorems the array firing reads (`IxCCGrounding.ArrayFire.ArrayAuxKeys`, as
  -- `IxCCTests/Grounding/BigNat.lean` names them), present in the closure or not
  let auxNames := ["Array", "Array.mk", "Array.toList", "List.rec", "List.length", "List.concat",
    "List.dropLast", "List.set", "List.getD", "IxCC.BigNat.Bootstrap.list_id_eq",
    "IxCC.BigNat.Bootstrap.list_length_nil", "IxCC.BigNat.Bootstrap.list_getD_succ"]
  let missing := auxNames.filter fun n => (names.get? n).isNone
  let thmOf : Src.CId → String := fun c => match src.table.resolveOf c with
    | some (.array _ thm) | some (.word _ _ thm) | some (.limb _ thm) => nameOf names src thm
    | _ => ""
  let wordEntries := (Sl.filter fun c => match src.table.resolveOf c with
    | some (.word ..) => true
    | _ => false).map fun c => s!"{nameOf names src c} ({kindOf (src.table.resolveOf c)}, {thmOf c})"
  let wordNotes : List String :=
    s!"array firing helpers missing from the closure: {missing}" ::
    s!"word entries: {wordEntries}" ::
    s!"closure: {Sl.length} constants; entries {kinds.map fun (k, n) => s!"{k} {n}"}" ::
    ((Sl.filter fun c => match src.table.resolveOf c with
        | some (.array ..) | some (.limb ..) => true
        | _ => false).take 12 |>.map fun c =>
      s!"word conjunct (wordB) refuses {nameOf names src c} ({kindOf (src.table.resolveOf c)}, {thmOf c})")
  match verifySound claim r out.exe cfg inp.program cert sc κ Sl Inst with
  | some m =>
    let payload := X86.Exe.Cert.encodeMode02Payload
      { coreHash := Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr out.exe)
        claimEnvAddr := claim.env, roleTableAddr := claim.roleTable, targetAddr := claim.target
        layout := claim.layout, metrics := m, certKind := .soundness
        proofProtocol := .bn254Plonk, proofBytes := ByteArray.empty, bundleBytes := ByteArray.empty }
    let shipped? := (X86.Exe.Cert.attachTrailer out.exe payload).toOption
    let shippedOk := match shipped? with
      | some shipped =>
        (verifySoundShipped claim r out.exe payload shipped cfg inp.program cert sc κ Sl Inst).isSome
      | none => false
    return some { accepted := shippedOk, stage := if shippedOk then "none" else "shipped"
                  detail := if shippedOk then "" else "verifySound accepted the core, verifySoundShipped refused the trailered file"
                  notes := [s!"metrics: {repr m}"] }
  | none =>
    let some rep := replayOne cfg inp.program cert
      | return some { accepted := false, stage := "replay", detail := "replayOne refused the certificate" }
    if (buildExeK rep.artifact claim.layout).isNone then
      return some { accepted := false, stage := "build", detail := "buildExeK refused" }
    -- every conjunct of `verifySoundCore` after the rebuild, so the account sees all refusals
    let mut notes : List String := []
    let mut first : Option (String × String) := none
    let bad := sc.insts.filter fun e => !SrcShape.entryOk rep.src sc e.1 e.2.1 e.2.2
    let badEnums := sc.enums.filter fun e => !SrcShape.enumOk rep.src e.1 0 e.2
    notes := notes ++ [s!"shape: certOk {SrcShape.certOk rep.src sc}: {sc.insts.length} instances \
      ({bad.length} refused), {sc.enums.length} enumerations ({badEnums.length} refused), \
      {sc.datas.length} data entries, {sc.words.length} word entries"] ++
      ((bad.take 12).map fun e =>
        s!"shape: entryOk refuses {nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)}) at {repr e.2.2}")
    if !SrcShape.certOk rep.src sc then
      first := some ("shape", s!"SrcShape.certOk false: {bad.length} of {sc.insts.length} instances refused")
    match res? with
    | none =>
      first := first <|> some ("ground", "resultType: the root's type does not end in a constant")
    | some res =>
      let budget := budgetBK src tab κFn Sl
      let gok := groundOkB src ann I view0 r.keyAt claim.target target root res κFn lpsOf Sl env' Inst
      let sroot := shapeRootB src sc root (arityOf src root) res
      let abiOk := decide (abiOf src I view0 root res = claim.abi)
      let refusal := if gok then "none"
        else groundRefusal src ann I view0 r.keyAt claim.target target root res κFn lpsOf Sl env' Inst walk.isSome
      notes := notes ++ [s!"ground: budget {budget}, groundOkB {gok} (first refusal: {refusal}), \
        shapeRoot {sroot}, abi {abiOk}"]
      let parts := IxCC.Grounding.checkPartsWP src env' κFn lpsOf ann Sl
      notes := notes ++ [s!"ground: false parts of the check: {(parts.filter (!·.2)).map (·.1)}"]
      let badProj := Sl.filter fun c => !IxCC.Grounding.projB src env' κFn Sl c
      notes := notes ++ (badProj.take 8).map fun c =>
        s!"ground: proj refuses {nameOf names src c}"
      notes := notes ++ wordNotes
      if !budget then first := first <|> some ("ground", "budget")
      if !gok then first := first <|> some ("ground", s!"groundOkB: {refusal}")
      if !sroot then first := first <|> some ("ground", "shapeRoot")
      if !abiOk then first := first <|> some ("ground", "abi")
    let (stage, detail) := first.getD ("bytes", "the rebuilt executable is not the compiled one")
    return some { accepted := false, stage, detail, notes }

end IxCCTests.IxMP.Ground
