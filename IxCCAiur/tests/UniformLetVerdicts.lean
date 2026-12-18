import Ix.IxVM.ClaimHarness
import Ix.LeanExport
import Ix.IndFlags
import Ix.CanonM
import Ix.SemanticContract
import IxCCAiur.IxVM.PureVerify
import Tests.Ix.Kernel.LeanDivergence

/-! # Non-uniform occurrences inside a `let`, through the circuit's own entry

Lean refuses `T (α : Type) | mk : (let x : (fun _ => Type) (T Nat) := Nat; x) → T α`
("invalid occurrence of datatype"): its uniform-occurrence check reads the constructor type as
declared, before any `let` is ζ-reduced. After ζ-reduction the field is plain `Nat`, so a
checker that annotates (and so ζ-reduces) a block before its occurrence gate accepts it.

For the fixture `uniform-let` of `Tests.Ix.Kernel.LeanDivergence`, a variant with the
non-uniform occurrence in the `let`'s value (`let x : Type := T Nat; Nat`), and two controls
Lean accepts (a plain field `Nat`, and `let x : Type := Nat; x`), this file prints
Lean's verdict (live, by `addDecl`) and the verdict of `IxCCAiur.IxVM.verify` on the `Check`
claim of `T` (witness with recursor heads, closure owned), with the first declaration the
verifier's planner refuses.

Run from the repository root, after `lake build Tests.Ix.Kernel.LeanDivergence`:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/UniformLetVerdicts.lean
```
-/

namespace UniformLetVerdicts

open Lean Tests.Ix.Kernel.LeanDivergence
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify Ix.Kernel

def sortType : Expr := .sort (.succ .zero)
def natConst : Expr := .const ``Nat []

/-- The non-uniform occurrence `T Nat` in the value of a `let` whose body is `Nat`. -/
def uniformLetValue : Fixture where
  id := "uniform-let-value"
  summary := "T (α : Type) | mk : (let x : Type := T Nat; Nat) → T α"
  refs := ""
  closes := ""
  lean := .reject ""
  build := uniformParam (`UniformLetVerdicts.UniformLetValue) fun T =>
    .letE `x sortType (.app T natConst) natConst false
  subjects := #[`UniformLetVerdicts.UniformLetValue.T]

/-- Control: a `let` with no occurrence of `T` (`let x : Type := Nat; x`). -/
def letControl : Fixture where
  id := "let-control"
  summary := "T (α : Type) | mk : (let x : Type := Nat; x) → T α"
  refs := ""
  closes := ""
  lean := .accept
  build := uniformParam (`UniformLetVerdicts.LetControl) fun _ =>
    .letE `x sortType natConst (.bvar 0) false
  subjects := #[`UniformLetVerdicts.LetControl.T]

/-- Control: the same family with a plain field `Nat`. -/
def plainControl : Fixture where
  id := "plain-control"
  summary := "T (α : Type) | mk : Nat → T α"
  refs := ""
  closes := ""
  lean := .accept
  build := uniformParam (`UniformLetVerdicts.PlainControl) fun _ => natConst
  subjects := #[`UniformLetVerdicts.PlainControl.T]

/-- Whether `e` contains a `let`. -/
def hasLet : Ix.Kernel.Expr .anon → Bool
  | .letE .. => true
  | .app f a => hasLet f || hasLet a
  | .lam t b _ => hasLet t || hasLet b
  | .forallE t b _ => hasLet t || hasLet b
  | .proj _ _ x => hasLet x
  | _ => false

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) : VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  ({ claim := ((channelEntries io 0).head?.map fun (_, v) => bytesOfGs v).getD .nil
     trees := blobCh 1, consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4, roles := blobCh 6, advice := blobCh 7 },
   w.input.toList.map (·.val.toNat))

def runVerify (p : VerifyParams) (d : List Nat) : Nat :=
  IxCCAiur.IxVM.verify p (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0)
    (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)

/-- The first declaration the planner refuses, for a self-contained claim. -/
def planFailure (p : VerifyParams) (d : List Nat) : String :=
  let s := p.index
  match s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0, d.getD 5 0,
      d.getD 6 0, d.getD 7 0⟩ with
  | none => "claim not read"
  | some cb =>
    let hdr := parseClaimHeader cb
    match prepareCheckStore s hdr.validator hdr.rest with
    | none => "prepare failed"
    | some (.compositional ..) => "compositional"
    | some (.selfContained _ _ _ ds _ preOk) =>
      let rec go (i : Nat) (acc : PlanAcc) : List DeclRec → String
        | [] => "every declaration plans"
        | (dl, r) :: rest =>
          match planDeclCisFinal preOk acc dl r with
          | some acc' => go (i + 1) acc' rest
          | none =>
            match dl with
            | .indDecl block nP =>
              let lets := block.any fun ci => hasLet (Ix.Kernel.constantInfoToConstantValFO ci).type
              let shape := indShapeOkIdx acc.trie 0 block
              let pins := (basisPinHitFO block).isSome
              let params := indParamsOkFO nP block
              let parts := blockParts?FO nP block
              let run := match parts with
                | some p₀ => match Ix.Kernel.checkBlockFO r acc.natOps acc.env block p₀ with
                  | .ok _ => "ok" | .error _ => "refuses"
                | none => "not reached"
              s!"declaration {i} of {ds.length} refused (inductive; block terms carry a let: {lets}; \
                shape {shape}, basis pin {pins}, params {params}, parts {parts.isSome}, \
                records {r.isSome}, checkBlockFO {run})"
            | _ => s!"declaration {i} of {ds.length} refused (not inductive)"
      go 0 { trie := Ix.Kernel.KeyTrie.empty, env := Ix.Kernel.Env.empty, revPlanned := [] } ds

def insertConsts (env : Lean.Environment) (cs : Array Lean.ConstantInfo) : IO Lean.Environment := do
  let names : Std.HashSet Lean.Name := cs.foldl (fun s ci => s.insert ci.name) {}
  let kept := env.constants.fold (init := #[]) fun acc n ci =>
    if names.contains n then acc else acc.push (n, ci)
  Ix.LeanExport.environment (kept ++ cs.map fun ci => (ci.name, ci))

/-- `cs` with every inductive group's `isRec`, `isReflexive` and `numNested` set to the values
Lean computes from the stored types (`Ix.IndFlags.computeLeanIndFlags`). A fixture whose
constructor types were rewritten after Lean generated the block keeps the flags of the
original types. Lean's replay recomputes the flags and never reads the stored ones, while
the producer refuses a group whose stored flags differ from Lean's, so the flags an honest
encoder of the rewritten types would store are the ones that reach the verifiers. -/
def withLeanFlags (env : Lean.Environment) (cs : Array Lean.ConstantInfo) :
    IO (Array Lean.ConstantInfo) := do
  let canon (c : Lean.ConstantInfo) : Ix.ConstantInfo := ((Ix.CanonM.canonConst c).run {}).1
  let fixture : Std.HashMap Ix.Name Ix.ConstantInfo :=
    cs.foldl (fun m c => m.insert (Ix.Name.fromLeanName c.name) (canon c)) {}
  let fallback (n : Ix.Name) : Option Ix.ConstantInfo :=
    (env.find? (Ix.SemanticContract.toLeanName n)).map canon
  let cenv := Ix.CompileM.CompileEnv.new { consts := fixture, fallback? := some fallback }
  let mut out := cs
  let mut seen : Std.HashSet Lean.Name := {}
  for c in cs do
    let .inductInfo v := c | continue
    let some first := v.all.head? | continue
    if seen.contains first then continue
    seen := seen.insert first
    let all := v.all.toArray.map Ix.Name.fromLeanName
    let blockEnv : Ix.CompileM.BlockEnv :=
      { all := {}, current := Ix.Name.fromLeanName first, mutCtx := default, univCtx := [] }
    match Ix.CompileM.CompileM.run cenv blockEnv {} (Ix.IndFlags.computeLeanIndFlags all) with
    | .error e => throw (IO.userError s!"flags of {first}: {e}")
    | .ok (flags, _) =>
      out := out.map fun
        | .inductInfo w =>
          if v.all.contains w.name then
            .inductInfo { w with isRec := flags.isRec, isReflexive := flags.isReflexive,
                                 numNested := flags.numNested }
          else .inductInfo w
        | d => d
  return out

/-- Lean's verdict on the fixture's inductive group, replayed as an `inductDecl`. -/
def leanVerdict (env : Lean.Environment) (cs : Array Lean.ConstantInfo) : IO String := do
  let types := cs.filterMap fun c => match c with | .inductInfo v => some v | _ => none
  let some v := types[0]? | return "no inductive"
  let ctorsOf (t : InductiveVal) : List Constructor := t.ctors.filterMap fun n =>
    cs.findSome? fun c => match c with
      | .ctorInfo cv => if cv.name == n then some { name := n, type := cv.type } else none
      | _ => none
  let d : Lean.Declaration := .inductDecl v.levelParams v.numParams
    (types.toList.map fun t => { name := t.name, type := t.type, ctors := ctorsOf t }) v.isUnsafe
  match env.toKernelEnv.addDecl {} d with
  | .ok _ => return "accept"
  | .error e => return s!"reject: {(((← (e.toMessageData {}).toString).replace "\n" " ").take 120).toString}"

/-- The verdicts of one fixture: Lean's (`accept` or `reject`), IxVM-C's, and the line. -/
def runOne (env : Lean.Environment) (fx : Fixture) : IO (String × String × String) := do
  let cs ← withLeanFlags env (← fx.build env.toKernelEnv)
  let lv ← leanVerdict env cs
  let env' ← insertConsts env cs
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv fx.subjects env'
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let mut cells := #[]
  for n in fx.subjects do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon n
    match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly) with
    | .error e => cells := cells.push s!"no witness: {e}"
    | .ok w =>
      let (p, d) := paramsOfWitness w
      let v ← IO.lazyPure fun _ => runVerify p d
      cells := cells.push (if v == 1 then "ACCEPT" else s!"reject ({planFailure p d})")
  let vm := if cells.all (·.startsWith "ACCEPT") then "accept" else "reject"
  return ((lv.take 6).toString, vm, s!"{fx.id}: Lean {lv}; IxVM-C {", ".intercalate cells.toList}")

/-- The fixtures with the verdict both Lean and IxVM-C must give. -/
def expected : List (Fixture × String) :=
  [(plainControl, "accept"), (letControl, "accept"), (uniformLet, "reject"),
   (uniformLetValue, "reject")]

def run (env : Lean.Environment) : IO (List String) := do
  let mut out := []
  let mut ok := true
  for (fx, want) in expected do
    let (lv, vm, line) ← try runOne env fx
      catch e => pure ("error", "error", s!"{fx.id}: harness error {e}")
    let pass := lv == want && vm == want
    if !pass then ok := false
    out := out ++ [s!"{line}; {if pass then "as expected" else s!"FAIL: expected {want} from both"}"]
  return out ++ [if ok then "all four verdicts as expected" else "FAIL"]

end UniformLetVerdicts

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rows ← liftCoreM do
    let env ← getEnv
    UniformLetVerdicts.run env
  for r in rows do logInfo r
