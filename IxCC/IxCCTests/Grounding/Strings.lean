import IxCCTests.Grounding.Pipeline
import IxCC.Cli
import IxCCTests.Rt.Native

/-! # `tests-grounding strings`: string literals on the grounding routes

On `fixtures/corpus/strings05`, each root checked alone (as `tests-grounding pipeline` does):
1. on the roots whose closure holds a string literal and whose signature is first-order
   (`Nat`/`Bool` arguments and result), the array route's (`groundCheckA`) `strLits` part, which
   checks every literal's constructor form, holds (their other refusals are the recursors of
   `String`'s library, not literals), and `Strings.size` (`("é" ++ toString n).utf8ByteSize`) is
   accepted;
2. the default route (`groundCheck`) refuses them by name (`strs`: E9 is not stuck there);
3. a closure whose E9 pins are not the constructors `strPinsB` asks for (`List.cons` read as
   `List.nil`) is refused by name at `strLits`;
4. `ixcc compile` at the default level, root by root (`defaultVerdicts`, the rows of `expected`).
   The four roots with a `String` result are accepted by the `String`-result gate
   (`Compile.checkGroundReplayAStr`, `Exe.Cert.checkArtifactGroundedAStr`, both through the
   trap-free decisions of `trapFreeAStr`) and `strResShapeB`, with its status line
   (`Cli.strResultStatusLine`); `Strings.size` is grounded, and so are `Strings.stringLength` and
   `Strings.eq` through the sidecar's `String.length` and `String.decEq` equations; `Strings.len`
   is refused under the codes its row lists;
5. `ixcc compile --shape-only` on `Strings.lit` (`shapedVerdicts`): shaped, its `String` result
   read at `.arr .nat` through its byte field (`SrcShape.strReads`);
6. a negative control on that reading (`strReadingControl`), on the default route's replayed
   artifact and trap-allowing shape certificate: `Strings.lit`'s `String` entry is read at
   `.arr .nat`, and refused at another readback type and on a certificate whose `String` entry's
   field 0 is not the `ByteArray` entry;
7. the run-time bytes of `Strings.lit` and `Strings.push` (`strBytesControl`): on the default
   route's artifact, SrcEval's value has the byte field of the UTF-8 encoding of the Lean value,
   the plain-RC front's view of its erasure (`rcView`, the view the object theorems name) is
   those bytes, the gate accepts the root, its reading (`foValExtRPB … .byteArray`) holds of the
   bytes' kernel term and refuses one with a wrong byte and one with a wrong length; the gate
   refuses a root whose result is not a `String` by name (`strResIds`); the gate's decision that
   the bytes determine the `String` (`strUtf8StoredPB`) holds, and with `String.ofByteArray`'s
   proof field rebound the gate refuses by name (`strUtf8Stored`, `strUtf8Control`);
8. the objects themselves (`strRunControl`): `Strings.lit`, `push`, and `app` and `repr` on 0, 42
   and 123, compiled at the default level and run natively (`IxCCTests.Rt.Native`): the bytes
   read back from the object area are the UTF-8 encoding of the Lean value and the view
   `rcView` of SrcEval's value on the same arguments;
9. the scalar roots (`scalarRunControl`): `Strings.stringLength` and `Strings.eq` (equal, unequal,
   prefix and extension arguments) run natively, their results equal to Lean's values and to the
   view `rcView` of SrcEval's value;
10. the string equations (`equationTamperControl`): with the `String.length` or `String.decEq` row
   dropped from the sidecar, or naming another definition, the root that reads it is refused by
   name. -/

namespace IxCCTests.Grounding.Strings

open IxCC IxCC.Src IxCC.Correct IxCCTests.Grounding.Pipeline

def dir : String := "fixtures/corpus/strings05"

/-- The literal roots with a first-order signature. -/
def literalRoots : List String :=
  ["Strings.len", "Strings.size", "Strings.eq", "Strings.stringLength"]

/-- Counts a failed expectation, printing it. -/
def check (fails : IO.Ref Nat) (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    IO.println s!"FAIL: {msg}"
    fails.modify (· + 1)

def errOf : Except String Abi → String
  | .ok _ => "accept"
  | .error e => e

/-- A root's expected verdict at the default level: grounded, or refused with an error naming one
of the codes. -/
inductive Verdict where
  | grounded
  /-- Accepted by the `String`-result gate, with its status line. -/
  | strResult
  | refused (codes : List String)

/-- The verdict of each root at the default level, with the codes a refusal may name.

* `Strings.lit`, `Strings.app`, `Strings.push`, `Strings.repr`: grounded by the `String`-result
  gate with `strResShapeB` (`Cli.strResultStatusLine`), through the trap-free decisions
  (`trapFreeAStr`); each decision of
  `groundOkBALStr` and `strResShapeB` holds of each of them on the default route's artifact;
* `Strings.size`, and `Strings.stringLength` and `Strings.eq` through the sidecar's equations for
  `String.length` and `String.decEq` (`IxStringEquations`): grounded;
* `Strings.len`: refused by the array grounding check (`recShape`, `caseRecP` on `String`'s
  library recursors), without the table entry for the `String.length` equation, which the axiom
  walk (`Src.Table.checkAxiomClosure`) refuses for this root. -/
def expected : List (String × Verdict) :=
  [("Strings.lit", .strResult),
   ("Strings.app", .strResult),
   ("Strings.push", .strResult),
   ("Strings.repr", .strResult),
   ("Strings.size", .grounded),
   ("Strings.len", .refused ["recShape", "caseRecP"]),
   ("Strings.stringLength", .grounded),
   ("Strings.eq", .grounded)]

/-- **The default level**, through the command line (in process): each root of `strings05`
compiled alone, as `ixcc compile <closure> --equations <sidecar> --root <root>` runs it. -/
def defaultVerdicts (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  for (root, v) in expected do
    let obj := work / s!"{root}.o"
    let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["compile",
      s!"{dir}/strings05.ixe", "--equations", s!"{dir}/strings05.equations.json", "--root", root,
      "-o", obj.toString])
    let line := ((out.splitOn "\n").find? fun l => (l.splitOn "certification:").length > 1).getD ""
    IO.println s!"  {root} (default level): exit {code}; {if line.isEmpty then out.take 300 else line}"
    match v with
    | .grounded =>
      check fails (code == 0 && (out.splitOn "certification: grounded").length > 1)
        s!"{root}: expected grounded at the default level, got exit {code}: {out.take 400}"
    | .strResult =>
      check fails (code == 0 &&
          (out.splitOn "certification: grounded, data result: String result, read \
            through its byte field").length > 1)
        s!"{root}: expected the String-result gate's status line, got exit {code}: {out.take 400}"
    | .refused codes =>
      check fails (code != 0 && (out.splitOn "certification:").length == 1 &&
          codes.any fun c => (out.splitOn c).length > 1)
        s!"{root}: expected a refusal naming one of {codes}, got exit {code}: {out.take 400}"

/-- The roots with a `String` result the shaped level is asserted on. -/
def strResultRoots : List String := ["Strings.lit"]

/-- **The shaped level**, through the command line (in process): each root with a `String` result
compiled alone with `--shape-only` is shaped. -/
def shapedVerdicts (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  for root in strResultRoots do
    let obj := work / s!"{root}.o"
    let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["compile",
      s!"{dir}/strings05.ixe", "--equations", s!"{dir}/strings05.equations.json", "--root", root,
      "--shape-only", "-o", obj.toString])
    let line := ((out.splitOn "\n").find? fun l => (l.splitOn "certification:").length > 1).getD ""
    IO.println s!"  {root} (--shape-only): exit {code}; {if line.isEmpty then out.take 300 else line}"
    check fails (code == 0 && (out.splitOn "certification: shaped").length > 1)
      s!"{root}: expected shaped with --shape-only, got exit {code}: {out.take 400}"

/-- `root` of `strings05` as `ixcc compile <closure> --equations <sidecar> --root <root>` compiles
it at the default options (`Cli.compileCore`'s producer and verifier): the sidecar converted for
this root alone, ingress, `Cli.produceTextWith` under `--rc auto` with the optimizer, and
`Cli.checkText`. Returns the verified certificate, the replayed artifact and the input. -/
def cliArtifact (root : String) : IO (Cli.CliCert × Recheck.Artifact × Recheck.Input) := do
  let bytes ← IO.FS.readBinFile s!"{dir}/strings05.ixe"
  let json ← readEquations bytes s!"{dir}/strings05.equations.json" [root]
  let inp ← IO.ofExcept ((Recheck.ingress bytes json []).mapError (·.render))
  let cfg := { Recheck.Config.forInput {} inp with isa := some .base, requireIsa := none }
  let (text, _, _, _) ← IO.ofExcept ((Cli.produceTextWith true .auto cfg inp).mapError (·.render))
  let (cc, a) ← IO.ofExcept ((Cli.checkText cfg inp text).mapError (·.render))
  return (cc, a, inp)

/-- **Negative control on the `String` reading** (`SrcShape.strReads`), on the inputs the default
route reads: `Strings.lit`'s replayed plain-RC artifact (`cliArtifact`), its erasure input, and
the trap-allowing shape certificate `Exe.Cert.checkArtifactShapeT` accepts. The `String` entry is
read at `.arr .nat`. With the pins checked to be erasure's (`strPinsOk`), the two refusals are
each the conjunct they name: at `.arr (.arr .nat)` the readback type, and on a certificate whose
`String` entry's field 0 is `Nat` the entry's field. -/
def strReadingControl (fails : IO.Ref Nat) : IO Unit := do
  let (cc, a, _) ← cliArtifact "Strings.lit"
  check fails cc.isPlainRc "Strings.lit: the default route should replay a plain-RC certificate"
  let src := a.src
  let I := Lam.Erase.Input.ofProgram src a.checked
  let sc := Exe.Cert.produceShapeT a
  check fails (Exe.Cert.checkArtifactShapeT .plainRc .plain 0 (Shape.Codec.encode sc) a).toBool
    "Strings.lit: the trap-allowing shape check should accept the produced certificate"
  check fails (SrcShape.strPinsOk src I) "Strings.lit: the string pins should be erasure's"
  let isStr := fun (cs : List (CId × List IxCC.Shape.Shape)) => match cs with
    | [(c, _)] => src.known.stringOfByteArray == some c
    | _ => false
  let some d := sc.datas.findIdx? (fun D => isStr D.ctors)
    | check fails false "Strings.lit: the shape certificate has no String entry"
  check fails (SrcShape.strReads src I sc.datas [] d (.arr .nat))
    "Strings.lit: the String entry should be read at .arr .nat"
  check fails (!SrcShape.strReads src I sc.datas [] d (.arr (.arr .nat)))
    "Strings.lit: the String entry should be refused at .arr (.arr .nat)"
  let tampered := sc.datas.mapIdx fun j D =>
    if j == d then { D with ctors := D.ctors.map fun (c, fl) => (c, fl.set 0 .nat) } else D
  check fails (!SrcShape.strReads src I tampered [] d (.arr .nat))
    "Strings.lit: a String entry whose field 0 is Nat should be refused"

/-- The bytes of a `String` value's byte field, read from its constructor form
`String.ofByteArray (ByteArray.mk (Array.mk [b₀, …])) …`, each byte a `UInt8` tower. -/
def strValueBytes? (p : Program) (v : Value) : Option (List Nat) :=
  match p.ctorForm v with
  | .con c _ _ (.con _ [] [] [arr] :: _) =>
    if p.known.stringOfByteArray == some c then
      (p.asArray? arr).bind fun xs => xs.mapM (p.asWord? .w8)
    else none
  | _ => none

/-- The kernel term of the byte array `bytes` at the schema `sch`, the form
`foValExtRPB … .byteArray` reads: `ByteArray.mk (Array.mk UInt8 l)`, `l` the list of the bytes'
`UInt8.ofNat` terms. -/
def byteArrayTerm (sch : ExtSchemaP) (κ : CId → IxCC.Grounding.KKey) (bytes : List Nat) :
    IxCC.Grounding.KExpr :=
  let te := (FoTyExtP.word .w8).kexpr sch κ
  let byte := fun (n : Nat) =>
    Ix.Kernel.Expr.app (.const (κ (sch.word .w8).ofNat) []) (.lit (.natVal n))
  let l := bytes.foldr
    (fun n t => Ix.Kernel.Expr.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) te) (byte n)) t)
    (Ix.Kernel.Expr.app (.const (κ sch.list.nilCtor) [.zero]) te)
  .app (.const (κ sch.byteArray.mkCtor) [])
    (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (.const (κ (sch.word .w8).ind) [])) l)

/-- The view the plain-RC object theorems relate a returned value to (`RcReplay.Front.view`:
`treeViewOf` over the Anf constructor table at the roots' readback types), on the replayed
artifact's levels, applied at root 0 to the observation of the erasure of the SrcEval value
`sv`. -/
def rcView (a : Recheck.Artifact) (sv : Value) : Option (Option Sem.Obs) :=
  Recheck.RcReplay.treeViewOf a.anf.ctors (SrcShape.artTys a) 0
    ((Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram a.src a.checked) sv).bind
      Lam.Erase.Proof.obsV)

/-- The `String`-result roots run natively, with their arguments and the Lean values they
return. -/
def strRuns : List (String × List (List Nat × String)) :=
  [("Strings.lit", [([], "héllo")]),
   ("Strings.push", [([], "x".push 'é')]),
   ("Strings.app", [0, 42, 123].map fun n => ([n], "a" ++ toString n)),
   ("Strings.repr", [0, 42, 123].map fun n => ([n], Nat.repr n))]

/-- **What the grounded object returns** (`strRuns`): each root compiled at the default level
(`cliArtifact`: the `String`-result gate accepts it and `strResShapeB` holds), its object run
natively as a test executable (`IxCCTests.Rt.Native`), and the result read back at the root's
readback type twice, by `Rt.readback` from the dumped object area and by the independent
decoder `IxCCTests.Rt.Decoder` (which `IxCCTests.Rt.Native.run` requires to agree). The bytes read back are the UTF-8 encoding of the Lean value, and are the view the object
theorems name (`rcView`) of SrcEval's value on the same arguments. -/
def strRunControl (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  let region := (({} : IxCCTests.Rt.Native.Options).region)
  for (root, cases) in strRuns do
    let (cc, a, inp) ← cliArtifact root
    let some (target, r) := a.src.roots.head? | check fails false s!"{root}: no root"
    let some rcert := cc.routeCert? | check fails false s!"{root}: no route certificate"
    let pol : CompilePolicy := if cc.isPlainRc then .plainRc else .immortal
    let ann ← IO.ofExcept ((Exe.Cert.relevanceOfRouteCert pol rcert).mapError (·.render))
    let n := (cases.head?.map fun c => c.1.length).getD 0
    check fails (groundCheckAStrRes inp.kernel a.src ann n target).isOk
      s!"{root}: the String-result gate should accept"
    let some r0 := a.roots.head? | check fails false s!"{root}: the artifact has no root"
    let some (sig, ty) := r0.ty | check fails false s!"{root}: no readback type"
    check fails (ty == .arr .nat) s!"{root}: the readback type should be .arr .nat, got {repr ty}"
    let exe ← IxCCTests.Rt.Native.link { work } root a.object r0.symbol
    let lines ← IxCCTests.Rt.Native.run exe { ty := some (sig, ty), dump := true }
      (cases.map (·.1))
    for ((args, s), l) in cases.zip lines do
      let want := s.toUTF8.toList.map fun b => Sem.Obs.nat b.toNat
      let native := l.readback region sig ty
      IO.println s!"  {root} {args}: native status {l.status}, read back {repr native}"
      check fails (l.status == 0 && l.ok)
        s!"{root} {args}: native status {l.status}, registers restored {l.ok}"
      check fails (native == some (.arr want))
        s!"{root} {args}: the object returned {repr native}, the UTF-8 bytes of {repr s} are {repr want}"
      check fails (l.obs == some (IxCC.Rt.renderObs (.arr want)))
        s!"{root} {args}: the independent decoder read {l.obs}"
      match IxCC.Src.run a.src 100000 r (args.map .lit) with
      | .ok sv =>
        check fails (rcView a sv == some native)
          s!"{root} {args}: the view of SrcEval's value is {repr (rcView a sv)}, the object returned \
            {repr native}"
      | _ => check fails false s!"{root} {args}: SrcEval does not return a value"
    check fails (lines.length == cases.length) s!"{root}: {lines.length} native lines run"

/-- The roots with a `Nat` or `Bool` result run natively, with their arguments and Lean's values:
`stringLength` across small and large arguments; `eq` on the equal string (`42`), an unequal one
of the same length (`17`), a proper prefix (`4`) and an extension (`420`). A `Bool` is observed as
its constructor index. -/
def scalarRuns : List (String × List (List Nat × Sem.Obs)) :=
  [("Strings.stringLength", [0, 7, 1000, 2 ^ 40].map fun n => ([n], .nat ("abc".length + n))),
   ("Strings.eq", [42, 17, 4, 420].map fun n =>
     ([n], .ctor (if toString n == "42" then 1 else 0) []))]

/-- **What the grounded scalar roots return** (`scalarRuns`): each root compiled at the default
level (`cliArtifact`), its object run natively as a test executable (`IxCCTests.Rt.Native`), the
result read back at the root's readback type by `Rt.readback` and by the independent decoder, and
compared with Lean's value and with the view the object theorems name (`rcView`) of SrcEval's
value on the same arguments. -/
def scalarRunControl (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  let region := (({} : IxCCTests.Rt.Native.Options).region)
  for (root, cases) in scalarRuns do
    let (_, a, _) ← cliArtifact root
    let some (_, r) := a.src.roots.head? | check fails false s!"{root}: no root"
    let some r0 := a.roots.head? | check fails false s!"{root}: the artifact has no root"
    let some (sig, ty) := r0.ty | check fails false s!"{root}: no readback type"
    let exe ← IxCCTests.Rt.Native.link { work } root a.object r0.symbol
    let lines ← IxCCTests.Rt.Native.run exe { ty := some (sig, ty), dump := true }
      (cases.map (·.1))
    for ((args, want), l) in cases.zip lines do
      let native := l.readback region sig ty
      IO.println s!"  {root} {args}: native status {l.status}, read back {repr native}"
      check fails (l.status == 0 && l.ok)
        s!"{root} {args}: native status {l.status}, registers restored {l.ok}"
      check fails (native == some want)
        s!"{root} {args}: the object returned {repr native}, Lean's value is {repr want}"
      check fails (l.obs == some (IxCC.Rt.renderObs want))
        s!"{root} {args}: the independent decoder read {l.obs}"
      match IxCC.Src.run a.src 100000 r (args.map .lit) with
      | .ok sv =>
        check fails (rcView a sv == some native)
          s!"{root} {args}: the view of SrcEval's value is {repr (rcView a sv)}, the object returned \
            {repr native}"
      | _ => check fails false s!"{root} {args}: SrcEval does not return a value"
    check fails (lines.length == cases.length) s!"{root}: {lines.length} native lines run"

/-- The sidecar of `strings05` with the equation row naming `equation` dropped (`subject = none`)
or rebound to the definition `subject`. -/
def tamperedSidecar (equation : String) (subject : Option String) : IO Lean.Json := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{dir}/strings05.equations.json"))
  let rows ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "equations")
  let hit := fun (e : Lean.Json) => (e.getObjValAs? String "equation").toOption == some equation
  let rows' := match subject with
    | none => rows.filter (!hit ·)
    | some s => rows.map fun e => if hit e then e.setObjVal! "definition" (.str s) else e
  return j.setObjVal! "equations" (.arr rows')

/-- The equation rows the two grounded roots rely on, each tampered two ways, with the root that
reads it and the codes its refusal may name. -/
def equationTampers : List (String × String × List String) :=
  [("IxStringEquations.String_length", "Strings.stringLength", ["recShape", "caseRecP"]),
   ("IxStringEquations.String_decEq", "Strings.eq", ["shape.root"])]

/-- **The string equations carry the verdicts**: for each row of `equationTampers`, the sidecar
holds it, and with the row dropped, or naming `String.utf8EncodeChar` as its definition, the root
compiled at the default level is refused under one of its codes. -/
def equationTamperControl (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  for (equation, root, codes) in equationTampers do
    let rows ← IO.ofExcept (((← IO.ofExcept (Lean.Json.parse
      (← IO.FS.readFile s!"{dir}/strings05.equations.json"))).getObjValAs? (Array Lean.Json)
      "equations"))
    check fails (rows.any fun e => (e.getObjValAs? String "equation").toOption == some equation)
      s!"{root}: the sidecar should hold the row {equation}"
    for (tag, subject) in [("dropped", none), ("rebound", some "String.utf8EncodeChar")] do
      let side := work / s!"{root}.{tag}.json"
      IO.FS.writeFile side (← tamperedSidecar equation subject).compress
      let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["compile",
        s!"{dir}/strings05.ixe", "--equations", side.toString, "--root", root,
        "-o", (work / s!"{root}.{tag}.o").toString])
      IO.println s!"  {root}, {equation} {tag}: exit {code}; {out.take 160}"
      check fails (code != 0 && (out.splitOn "certification:").length == 1 &&
          codes.any fun c => (out.splitOn c).length > 1)
        s!"{root}: with {equation} {tag}, expected a refusal naming one of {codes}, got exit \
          {code}: {out.take 400}"

/-- `env` with the second binder of the constructor stored at `key` rebound from
`kv (bvar 0)` to `kv (bvar 1)`: a proof field that no longer speaks of the byte field. -/
def tamperUtf8 (env : IxCC.Grounding.KEnv) (key : IxCC.Grounding.KKey) : IxCC.Grounding.KEnv :=
  { consts := env.consts.map fun ci =>
      if ci.name == key then
        match ci with
        | .ctorInfo cv np nf =>
          match cv.type with
          | .forallE d (.forallE (.app f _) B m2) m1 =>
            .ctorInfo { cv with type := .forallE d (.forallE (.app f (.bvar 1)) B m2) m1 } np nf
          | _ => ci
        | _ => ci
      else ci }

/-- **The bytes determine the `String`** (`strUtf8StoredPB`, a conjunct of `groundOkBALStr`), on
the kernel environment the gate reads: the decision holds of `String.ofByteArray`; with its
second binder tampered (`tamperUtf8`) the decision fails, and on the closure and environment the
gate reads its conjunction (`groundOkBALStr`) fails and is refused by name (`strUtf8Stored`). -/
def strUtf8Control (fails : IO.Ref Nat) (root : String) (k : Src.KernelFront.Kernel)
    (src : Program) (ann : Relevance.Ann) (target : IxCC.Ixon.Address) : IO Unit := do
  let some (_, r) := src.roots.head? | check fails false s!"{root}: no root"
  let some (_, ofBA, baTy) := strResIds? src r | check fails false s!"{root}: no String result"
  let some sch := extSchemaOf? src baTy | check fails false s!"{root}: no ByteArray schema"
  let κ := keyMap k.rd
  let env := k.acc.env
  check fails (strUtf8StoredPB env sch κ ofBA)
    s!"{root}: strUtf8StoredPB should hold of String.ofByteArray"
  let bad := tamperUtf8 env (κ ofBA)
  check fails (!strUtf8StoredPB bad sch κ ofBA)
    s!"{root}: strUtf8StoredPB should fail with the proof field rebound"
  let some (addr, _) := src.roots.head? | check fails false s!"{root}: no root"
  let some (str, _, _) := strResIds? src r | check fails false s!"{root}: no String result"
  let Sl := IxCC.Grounding.slWithArraysP src
    (closureOfExt src r (ofBA :: resultSeeds src sch .byteArray))
  let lpsOf := lpsMap env κ
  let Inst := IxCC.Grounding.instWithArraysP src ((IxCC.Grounding.instWalk src [r] instFuel).getD [])
  let keyAt : Ixon.Address → Option IxCC.Grounding.KKey :=
    fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
  let some aux := IxCC.Grounding.arrayAuxOfEnv? env keyAt | check fails false s!"{root}: no Array keys"
  let envOk := IxCC.Grounding.selEnv src env κ Sl
  let envBad := IxCC.Grounding.selEnv src bad κ Sl
  check fails (groundOkBALStr src sch ann keyAt target addr r str ofBA 0 κ lpsOf Sl envOk Inst aux)
    s!"{root}: the gate's decision should hold on the environment it reads"
  check fails (!groundOkBALStr src sch ann keyAt target addr r str ofBA 0 κ lpsOf Sl envBad Inst aux)
    s!"{root}: the gate's decision should fail with the proof field rebound"
  let g := groundRefusalStr src sch ann keyAt target addr r str ofBA 0 κ lpsOf Sl envBad Inst aux
  IO.println s!"  {root}: gate with the proof field rebound: {g}"
  check fails (g == "strUtf8Stored")
    s!"{root}: the gate should refuse the tampered environment at strUtf8Stored, got {g}"

/-- **The run-time bytes of `Strings.lit` and `Strings.push`**, on the default route's artifact
(`cliArtifact`): SrcEval's value of the root has the constructor form the `String`-result gate's
reading takes (`String.ofByteArray b …`) and its byte field is the UTF-8 encoding of the Lean
value; the view of its erasure (`a.front.view 0`, what the object returns by the replay's
refinement theorem) is those bytes; the gate (`groundCheckAStrRes`) accepts the root and
`strResShapeB` holds of the trap-allowing shape certificate; its
reading (`foValExtRPB … .byteArray`) holds of the bytes' kernel term and is refused with a
wrong first byte and with the last byte dropped. The gate refuses `Strings.size`, whose result
is a `Nat`, by name (`strResIds`), and `strResShapeB` does not hold of its certificate. -/
def strBytesControl (fails : IO.Ref Nat) : IO Unit := do
  for (root, s) in [("Strings.lit", "héllo"), ("Strings.push", "x".push 'é')] do
    let (cc, a, inp) ← cliArtifact root
    let some (target, r) := a.src.roots.head? | check fails false s!"{root}: no root"
    let want := s.toUTF8.toList.map (·.toNat)
    let some rcert := cc.routeCert? | check fails false s!"{root}: no route certificate"
    let pol : CompilePolicy := if cc.isPlainRc then .plainRc else .immortal
    let ann ← IO.ofExcept ((Exe.Cert.relevanceOfRouteCert pol rcert).mapError (·.render))
    let g := groundCheckAStrRes inp.kernel a.src ann 0 target
    let gErr := match g with
      | .ok _ => "accept"
      | .error e => e
    check fails g.isOk s!"{root}: the String-result gate should accept, got {gErr}"
    strUtf8Control fails root inp.kernel a.src ann target
    let scS := (Exe.Cert.checkArtifactShapeT .plainRc .plain 0
      (Shape.Codec.encode (Exe.Cert.produceShapeT a)) a).toOption
    check fails (scS.any fun sc => strResShapeB a.src sc 0)
      s!"{root}: strResShapeB should hold of the trap-allowing shape certificate"
    let some (_, _, baTy) := strResIds? a.src r | check fails false s!"{root}: no String result"
    let some sch := extSchemaOf? a.src baTy | check fails false s!"{root}: no ByteArray schema"
    let κ := keyMap inp.kernel.rd
    match IxCC.Src.run a.src 100000 r [] with
    | .ok sv =>
      let got := strValueBytes? a.src sv
      IO.println s!"  {root}: source bytes {got}, UTF-8 of the Lean value {want}"
      check fails (got == some want) s!"{root}: the source value's bytes should be {want}, got {got}"
      let obs := rcView a sv
      IO.println s!"  {root}: object view {repr obs}"
      check fails (obs == some (some (.arr (want.map Sem.Obs.nat))))
        s!"{root}: the view of the erased value should be the bytes {want}, got {repr obs}"
      match a.src.ctorForm sv with
      | .con _ _ _ (b :: _) =>
        let reads := fun (bs : List Nat) => foValExtRPB a.src sch κ .byteArray b (byteArrayTerm sch κ bs)
        check fails (reads want) s!"{root}: the reading should hold of the bytes' kernel term"
        check fails (!reads (want.modifyHead (· + 1)))
          s!"{root}: the reading should refuse a kernel term with a wrong byte"
        check fails (!reads want.dropLast)
          s!"{root}: the reading should refuse a kernel term with a wrong length"
      | _ => check fails false s!"{root}: the value is not a constructor"
    | _ => check fails false s!"{root}: SrcEval does not return a value"
  let (cc, a, inp) ← cliArtifact "Strings.size"
  let some (target, _) := a.src.roots.head? | check fails false "Strings.size: no root"
  let some rcert := cc.routeCert? | check fails false "Strings.size: no route certificate"
  let pol : CompilePolicy := if cc.isPlainRc then .plainRc else .immortal
  let ann ← IO.ofExcept ((Exe.Cert.relevanceOfRouteCert pol rcert).mapError (·.render))
  let gSize := match groundCheckAStrRes inp.kernel a.src ann 1 target with
    | .ok _ => "accept"
    | .error e => e
  check fails (gSize.startsWith "strResIds")
    s!"Strings.size: the String-result gate should refuse at strResIds, got {gSize}"
  let scSize := (Exe.Cert.checkArtifactShapeT .plainRc .plain 1
    (Shape.Codec.encode (Exe.Cert.produceShapeT a)) a).toOption
  check fails (!scSize.any fun sc => strResShapeB a.src sc 1)
    "Strings.size: strResShapeB should not hold of a Nat result"

def run : IO Bool := do
  let a ← IO.mkRef 0
  try
    let some (_, ixe, eqs) := (← closuresOf dir).head? | throw (IO.userError "strings05: no closure")
    let ld ← load ixe eqs (sidecarRoots "strings05")
    IO.println s!"strings05: {ld.mode}"
    for (name, i) in ld.names.zipIdx do
      let some r := ld.src.roots[i]? | continue
      let srcI := { ld.src with roots := [r] }
      let lits := !(IxCC.Grounding.closureStrs srcI (closureOf srcI r.2)).isEmpty
      let rA := groundCheckA ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      let rD := groundCheck ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      IO.println s!"  {name}: literals {lits}; groundCheckA {errOf rA}; groundCheck {errOf rD}"
      if literalRoots.contains name then
        check a lits s!"{name}: its closure should hold a string literal"
        check a (((errOf rA).splitOn "strLits").length == 1)
          s!"{name}: groundCheckA's strLits part should hold, got {errOf rA}"
        check a ((errOf rD).startsWith "check: " && ((errOf rD).splitOn "strs").length > 1)
          s!"{name}: groundCheck should refuse at strs, got {errOf rD}"
        if name == "Strings.size" then
          check a rA.isOk s!"{name}: groundCheckA should accept, got {errOf rA}"
        let k := srcI.known
        let hostile := { srcI with known := { k with listCons := k.listNil } }
        let rH := groundCheckA ld.kernel hostile ld.checked ld.ann (ld.view i) r.1
        check a (((errOf rH).splitOn "strLits").length > 1)
          s!"{name}: groundCheckA should refuse mismatched E9 pins at strLits, got {errOf rH}"
    strReadingControl a
    strBytesControl a
    strRunControl a
    scalarRunControl a
    defaultVerdicts a
    equationTamperControl a
    shapedVerdicts a
  catch e =>
    IO.println s!"FAIL: {e}"
    a.modify (· + 1)
  let fails ← a.get
  IO.println s!"tests-grounding strings: {fails} failure(s)"
  return fails == 0

/-- Whether a relevance error is `checkCanonical`'s string-literal clause (`dropsProofB` at
`String.ofByteArray` and `Fin.mk`). -/
def strClauseErr (e : Relevance.RelError) : Bool :=
  e.message.startsWith "a string literal's constructor form"

/-- **The string-literal clause's coverage**, per root of every committed closure
(`GROUND_ONLY=<family>` runs one): the front end the default route runs (table with `autoArrays`,
the kernel annotator, `install`, `check`), then `checkCanonical` with and without that clause's
error. It prints every root the clause alone refuses, every root the annotator or `check` refuses,
and the totals; it asserts nothing. -/
def canonProbe : IO Unit := do
  let only ← IO.getEnv "GROUND_ONLY"
  let mut total := 0
  let mut accepted := 0
  let mut lost : List String := []
  let mut other := 0
  for (family, dir) in families do
    if only.isSome && only != some family then continue
    for (stem, ixe, eqs) in ← closuresOf dir do
      let label := s!"{family} {stem}"
      let k? ← try
          let bytes ← IO.FS.readBinFile ixe
          let json ← readEquations bytes eqs (sidecarRoots family)
          pure (Recheck.ingress bytes json []).toOption
        catch _ => pure none
      let some k := k? | IO.println s!"{label}: not loaded"; continue
      let cfg : Recheck.Config := ({} : Recheck.Config).forInput k
      for (name, r) in k.names.zip k.program.roots do
        total := total + 1
        let P := { k.program with roots := [r] }
        let (table, _, _) := Src.Table.build { cfg.table with autoArrays := true } P k.hints.proposals
        let p0 := { P with table }
        match k.kernel.annotateChecked p0 with
        | .error e =>
          other := other + 1
          IO.println s!"{label} {name}: annotator refuses: {e.take 200}"
        | .ok ann =>
          match Relevance.install p0 ann with
          | .error e =>
            other := other + 1
            IO.println s!"{label} {name}: install refuses: {e.take 200}"
          | .ok p1 =>
            match Relevance.check p1 ann with
            | .error _ => other := other + 1
            | .ok ch =>
              let errs := Relevance.checkCanonical p1 ann ch
              if errs.isEmpty then accepted := accepted + 1
              else if errs.all strClauseErr then
                lost := lost ++ [s!"{label} {name}"]
                IO.println s!"{label} {name}: LOST to the string-literal clause"
              else other := other + 1
  IO.println s!"canonical (string-literal clause): {total} roots, {accepted} pass, \
    {lost.length} refused by the clause alone, {other} refused elsewhere; lost: {lost}"
/-- **The literal part's own cost**, per closure of every committed family (`GROUND_ONLY=<family>`
runs one): for each root whose check closure holds a literal, the time of `strLitsB` alone on the
closure and environment `groundCheckA` gives it, with the closure's literal count and UTF-8 bytes.
The clock brackets `strLitsB` alone; closure and environment are formed before. -/
def cost : IO Unit := do
  let only ← IO.getEnv "GROUND_ONLY"
  for (family, dir) in families do
    if only.isSome && only != some family then continue
    for (stem, ixe, eqs) in ← closuresOf dir do
      let ld ← try pure (some (← load ixe eqs (sidecarRoots family)))
        catch e => do
          IO.println s!"{family} {stem}: not loaded: {(toString e).take 200}"
          pure none
      let some ld := ld | continue
      let κ := keyMap ld.kernel.rd
      let lpsOf := lpsMap ld.kernel.acc.env κ
      let mut worst := 0
      let mut timed := 0
      for (name, i) in ld.names.zipIdx do
        let some r := ld.src.roots[i]? | continue
        let srcI := { ld.src with roots := [r] }
        let Sl := IxCC.Grounding.slWithArraysP srcI (closureOf srcI r.2)
        let lits := IxCC.Grounding.closureStrs srcI Sl
        if lits.isEmpty then continue
        let env' := IxCC.Grounding.selEnv srcI ld.kernel.acc.env κ Sl
        let t0 ← IO.monoNanosNow
        let ok ← IO.lazyPure fun _ => IxCC.Grounding.strLitsB srcI env' κ lpsOf Sl
        let t1 ← IO.monoNanosNow
        let ms := (t1 - t0) / 1000000
        worst := max worst ms
        timed := timed + 1
        IO.println s!"{family} {stem} {name}: strLits {ok}, {lits.length} literals, \
          {(lits.map (·.utf8ByteSize)).sum} bytes, {ms} ms"
      if timed > 0 then
        IO.println s!"{family} {stem}: {timed} literal roots, worst strLits {worst} ms"

end IxCCTests.Grounding.Strings
