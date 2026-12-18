import Ix.IxVM.ClaimHarness
import Ix.LeanExport
import IxCCAiur.IxVM.PureVerify

/-! # Forged recursors through the IxCK kernel and the shipped IxVM-C verifier

Each case puts declarations Lean's `addDecl` would never produce into a copy of the Lean
environment, inserted without checking: a recursor with a forged type or forged rules. It then
compiles the subjects with the shipped producer (`IxVM.ClaimHarness.loadSharedIxonEnv`),
builds a `Check` claim for each subject (`buildClaimWitness`), and reports two verdicts on it:

* `IxCCAiur.IxVM.verify` on the witness's channels, converted to `VerifyParams` as in
  `ParamsOfEnv.lean`;
* the IxCK reference fold `Ix.Kernel.Cached.checkDecls .verified`, run on the declaration list
  the verifier prepares for a self-contained claim, which reports the kernel's error.

The cases:

* `Foo` (`inductive Foo (α : Sort u) : Sort u | mk : α → Foo α`): Lean gives `Foo.rec` a motive
  into `Prop`. The forged recursor has motive `Foo α → Sort v` and level parameters `[v, u]`.
  The definitions `Foo.big` and `Foo.atProp` use it at `Sort 1`, at `u` and at `u = 0`.
* `Color`, the upstream fixture `tests/e2e/corner_rule_selfref.ndjson` of
  `con-leche` (`lean4export` 3.1.0, read with `Ix.LeanExport.importFile`). Its rules' right-hand
  sides are `fun motive r b => Color.rec motive r b Color.r` (and `… Color.b`), so its single
  inductive goes the native route. `corner_rule_selfref_reduce.ndjson` adds
  `Color.loop : Color.rec (motive := fun _ => Type) Color Color Color.r := Color.r`.
* `MColor`/`MOther`: the same self-referential rules on a two-inductive mutual block, which goes
  the modeled route. `MColor.loop` is the analogue of `Color.loop`.
* `N` (`z | s : N → N`): a native single inductive whose forged recursor has motive
  `N → (fun x : Sort (u+1) => x) (Sort u)`, which is definitionally equal to the generated
  `N → Sort u` but not syntactically equal to it.
* the upstream fixtures `mutual_rec_motive_redex`, `corner_recpos_merge_defeq`,
  `corner_recpos_perm_names` and `corner_recpos_split_copy`. Their recursor types or recursor
  families differ from the generated ones only up to definitional equality, or by renaming.
  Upstream's file `tests/e2e-expected.txt` records Lean's verdict on each as 1 (reject).

Fixture constants whose names the environment already holds (their own `Nat`, `Eq`, `List`,
`Quot`) are not inserted; the file reports, for each one, whether the fixture's type is
the same expression.

`E1_DRY=1` elaborates without running. `E1_CL_CASES` (comma-separated: `foo`, `color`, `mcolor`,
`n`, `mutredex`, `recpos`, `fixtures`) selects cases. The `color` and `fixtures` cases require
`E1_FIXTURE_DIR` to point to `con-leche`'s `tests/e2e/` directory. Run from the repository root:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/ConLecheCases.lean
```
-/

universe u

namespace E1CL


mutual
  inductive MColor where
    | r | b
  inductive MOther where
    | o : MColor → MOther
end

inductive N where
  | z | s : N → N

inductive Color where
  | r | b

mutual
  inductive MutA where
    | a | mk : MutB → MutA
  inductive MutB where
    | b | mk : MutA → MutB
end

inductive TL where
  | leaf | node : List TL → List (List TL) → TL

/-- Print `s`, and append it to the file `$E1_LOG` when that is set. -/
def say (s : String) : IO Unit := do
  IO.println s
  if let some path ← IO.getEnv "E1_LOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s
    h.flush

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

/-- The entries of channel `ch` of `io` (as in `ParamsOfEnv.lean`). -/
def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

/-- The witness's channels as `VerifyParams`, and its digest words (as in `ParamsOfEnv.lean`). -/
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

/-- Where the shipped route stops, and the reference fold's verdict on the prepared
declarations of a self-contained claim. -/
def kernelReport (p : VerifyParams) (d : List Nat) : String := Id.run do
  let s := p.index
  let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return "readClaim: none"
  let hdr := parseClaimHeader claimBytes
  match prepareCheckStore s hdr.validator hdr.rest with
  | none => return "prepare: none"
  | some (.compositional ..) => return "compositional"
  | some (.selfContained _ _ _ ds ev preOk) =>
    let trie := match runCertifiedKernelTrie preOk ev ds with
      | some _ => "trie kernel ok"
      | none => "trie kernel rejects"
    let reference := match Ix.Kernel.Cached.checkDecls .verified ev ds.toArray with
      | .ok _ => "reference fold ok"
      | .error (e, i) => s!"reference fold rejects decl {i}/{ds.length}: {((toString e).replace "\n" " ").take 220}"
    return s!"{ds.length} decls, preOk {preOk}; {trie}; {reference}"

/-- `inductive Foo (α : Sort u) : Sort u | mk : α → Foo α`, as a kernel declaration (the
elaborator refuses a resulting universe that may be `Prop`; the kernel does not). -/
def fooDecl : Lean.Declaration :=
  let u : Lean.Level := .param (Lean.Name.mkSimple "u")
  let foo := Lean.Name.mkStr2 "E1CL" "Foo"
  let fooTy := Lean.mkForall (Lean.Name.mkSimple "α") .default (.sort u) (.sort u)
  let mkTy := Lean.mkForall (Lean.Name.mkSimple "α") .implicit (.sort u)
    (Lean.mkForall (Lean.Name.mkSimple "a") .default (.bvar 0) (Lean.mkApp (Lean.mkConst foo [u]) (.bvar 1)))
  .inductDecl [Lean.Name.mkSimple "u"] 1
    [{ name := foo, type := fooTy, ctors := [{ name := foo ++ Lean.Name.mkSimple "mk", type := mkTy }] }] false
/-- An environment holding the constants of `env` and `cs`, inserted without checking (`cs` replaces any constant of
the same name). -/
def insertConsts (env : Lean.Environment) (cs : Array (Lean.Name × Lean.ConstantInfo)) :
    IO Lean.Environment := do
  let names : Std.HashSet Lean.Name := cs.foldl (fun s (n, _) => s.insert n) {}
  let kept := env.constants.fold (init := #[]) fun acc n ci =>
    if names.contains n then acc else acc.push (n, ci)
  Ix.LeanExport.environment (kept ++ cs)

/-- `env` with `d` added by Lean's checking `addDecl`, or `none` with the error. -/
def addChecked (env : Lean.Environment) (d : Lean.Declaration) : IO (Option Lean.Environment) := do
  match env.toKernelEnv.addDecl {} d with
  | .ok k => return some (Lean.Environment.ofKernelEnv k)
  | .error e =>
    say s!"    Lean addDecl rejects: {((← (e.toMessageData {}).toString).replace "\n" " ").take 200}"
    return none

def addUnchecked (env : Lean.Environment) (d : Lean.Declaration) : IO Lean.Environment := do
  match env.toKernelEnv.addDeclWithoutChecking d with
  | .ok k => return Lean.Environment.ofKernelEnv k
  | .error e => throw (IO.userError s!"addDeclWithoutChecking: {← (e.toMessageData {}).toString}")

/-- Compile `roots` from `env` with the producer and report each `Check` claim. -/
def runChecks (label : String) (env : Lean.Environment) (roots : Array Lean.Name)
    (claims : Array Lean.Name := roots) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ixon ← try
      pure (some (← _root_.IxVM.ClaimHarness.loadSharedIxonEnv roots env))
    catch e => say s!"| {label} | producer error: {((toString e).replace "\n" " ").take 700} | | |"; pure none
  let t1 ← IO.monoMsNow
  let some ixon := ixon | return
  say s!"    {label}: producer {t1 - t0} ms, consts {ixon.consts.size}, payloads {ixon.models.size}"
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  for n in claims do
    let a ← try pure (some (← _root_.IxVM.ClaimHarness.lookupAddr ixon n))
      catch e => say s!"| {label} | Check {n} | lookup: {e} | |"; pure none
    let some a := a | continue
    say s!"    (building the witness for {n})"
    match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) with
    | .error e => say s!"| {label} | Check {n} | producer error: {(e.replace "\n" " ").take 300} | |"
    | .ok w =>
      let (p, d) := paramsOfWitness w
      say s!"    (witness built; running verify on {n})"
      let s0 ← IO.monoMsNow
      let v ← IO.lazyPure fun _ => runVerify p d
      let s1 ← IO.monoMsNow
      say s!"| {label} | Check {n} @{(toString a).take 12} | {if v == 1 then "ACCEPT" else "reject"} ({s1 - s0} ms) | {kernelReport p d} |"

/-! ## Expression surgery -/

/-- `e` with the codomain of the motive binder (the binder after `nParams` leading binders,
`∀`s or `λ`s) replaced by `f` of it. -/
partial def mapMotiveCod (f : Lean.Expr → Lean.Expr) (nParams : Nat) (e : Lean.Expr) : Lean.Expr :=
  let rec cod : Lean.Expr → Lean.Expr
    | .forallE n t b bi => .forallE n t (cod b) bi
    | e => f e
  match nParams, e with
  | 0, .forallE n t b bi => .forallE n (cod t) b bi
  | 0, .lam n t b bi => .lam n (cod t) b bi
  | k + 1, .forallE n t b bi => .forallE n t (mapMotiveCod f k b) bi
  | k + 1, .lam n t b bi => .lam n t (mapMotiveCod f k b) bi
  | _, e => e

/-- A rule right-hand side `fun x₁ … xₖ => _` (no fields) with body `rec x₁ … xₖ major`. -/
def selfRefRhs (rec : Lean.Expr) (k : Nat) (major : Lean.Expr) (rhs : Lean.Expr) : Lean.Expr :=
  let rec go : Nat → Lean.Expr → Lean.Expr
    | 0, _ => Lean.mkApp (Lean.mkAppN rec ((List.range k).reverse.map Lean.mkBVar |>.toArray)) major
    | j + 1, .lam n t b bi => .lam n t (go j b) bi
    | _, e => e
  go k rhs

/-! ## Cases -/

def runFoo (env : Lean.Environment) : IO Unit := do
  say "Foo: Lean's kernel on the inductive declaration:"
  let some env ← addChecked env fooDecl | return
  say "    accepted"
  let fooN := Lean.Name.mkStr2 "E1CL" "Foo"
  let fooRecN := Lean.Name.mkStr3 "E1CL" "Foo" "rec"
  let some (.recInfo rv) := env.constants.find? fooRecN
    | throw (IO.userError s!"no Foo.rec; E1CL constants: {env.constants.toList.filterMap fun (n, _) => if (toString n).startsWith "E1CL.Foo" then some n else none}")
  say s!"Foo.rec as Lean generates it: levels {rv.levelParams}, type {(rv.type).dbgToString}"
  if rv.levelParams.length > 1 then say "Foo.rec already eliminates into Sort; nothing to forge"; return
  let v : Lean.Name := `v
  let toSortV (e : Lean.Expr) : Lean.Expr := match e with
    | .sort _ => .sort (.param v)
    | e => e
  let rv' : Lean.RecursorVal := { rv with
    levelParams := v :: rv.levelParams
    type := mapMotiveCod toSortV rv.numParams rv.type
    rules := rv.rules.map fun r => { r with rhs := mapMotiveCod toSortV rv.numParams r.rhs } }
  let env1 ← insertConsts env #[(fooRecN, .recInfo rv')]
  let uP : Lean.Level := .param `u
  let fooRec (lv : Lean.Level) (lu : Lean.Level) := Lean.mkConst fooRecN [lv, lu]
  -- Foo.big.{u} (α : Sort u) (x : Foo α) : Nat := Foo.rec.{1,u} (motive := fun _ => Nat) (fun _ => 0) x
  let natE := Lean.mkConst ``Nat
  let zero := Lean.mkConst ``Nat.zero
  let fooA (α : Lean.Expr) (l : Lean.Level) := Lean.mkApp (Lean.mkConst fooN [l]) α
  let bigTy := Lean.mkForall `α .default (.sort uP) (Lean.mkForall `x .default (fooA (.bvar 0) uP) natE)
  let bigVal := Lean.mkLambda `α .default (.sort uP) (Lean.mkLambda `x .default (fooA (.bvar 0) uP)
    (Lean.mkAppN (fooRec (.succ .zero) uP)
      #[.bvar 1, Lean.mkLambda `t .default (fooA (.bvar 1) uP) natE,
        Lean.mkLambda `a .default (.bvar 1) zero, .bvar 0]))
  let big : Lean.Declaration := .defnDecl (Lean.mkDefinitionValEx (Lean.Name.mkStr3 "E1CL" "Foo" "big")
    [Lean.Name.mkSimple "u"] bigTy bigVal .abbrev .safe [])
  -- Foo.atProp (p : Prop) (x : Foo p) : Bool := Foo.rec.{1,0} (motive := fun _ => Bool) (fun _ => true) x
  let boolE := Lean.mkConst ``Bool
  let atPropTy := Lean.mkForall `p .default (.sort .zero) (Lean.mkForall `x .default (fooA (.bvar 0) .zero) boolE)
  let atPropVal := Lean.mkLambda `p .default (.sort .zero) (Lean.mkLambda `x .default (fooA (.bvar 0) .zero)
    (Lean.mkAppN (fooRec (.succ .zero) .zero)
      #[.bvar 1, Lean.mkLambda `t .default (fooA (.bvar 1) .zero) boolE,
        Lean.mkLambda `a .default (.bvar 1) (Lean.mkConst ``Bool.true), .bvar 0]))
  let atProp : Lean.Declaration := .defnDecl (Lean.mkDefinitionValEx (Lean.Name.mkStr3 "E1CL" "Foo" "atProp")
    [] atPropTy atPropVal .abbrev .safe [])
  say "Foo: Lean's kernel on the uses, over the forged environment (it trusts the stored recursor):"
  let env2 ← match ← addChecked env1 big with
    | some e => pure e
    | none => addUnchecked env1 big
  let env3 ← match ← addChecked env2 atProp with
    | some e => pure e
    | none => addUnchecked env2 atProp
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  runChecks "Foo, Lean's recursor (control)" env #[fooN]
  runChecks "Foo, large recursor" env3 #[fooN, `E1CL.Foo.big, `E1CL.Foo.atProp]

/-- Constants of an export, split into the ones `env` lacks and a report on the ones it has. -/
def fixtureConsts (env : Lean.Environment) (path : String) :
    IO (Array (Lean.Name × Lean.ConstantInfo)) := do
  let im ← try Ix.LeanExport.importFile path
    catch e => say s!"    {path.splitOn "/" |>.getLast!}: Ix.LeanExport refuses it: {e}"; return #[]
  let mut fresh := #[]
  let mut same := #[]
  let mut differ := #[]
  for (n, ci) in im.constants do
    match env.constants.find? n with
    | none => fresh := fresh.push (n, ci)
    | some ci0 => if ci0.type == ci.type then same := same.push n else differ := differ.push n
  say s!"    {path.splitOn "/" |>.getLast!}: {im.constants.size} constants, new {fresh.map (·.1)}, \
    already present with the same type {same.size}, with a different type {differ}"
  return fresh

/-- Resolve `E1_FIXTURE_DIR`, failing if unset, empty, or not an existing directory. -/
def conLecheDir : IO System.FilePath := do
  let some raw ← IO.getEnv "E1_FIXTURE_DIR"
    | throw (IO.userError "E1_FIXTURE_DIR is not set; set it to the con-leche tests/e2e fixture directory")
  if raw.isEmpty then
    throw (IO.userError "E1_FIXTURE_DIR is empty; set it to the con-leche tests/e2e fixture directory")
  let dir := System.FilePath.mk raw
  if !(← dir.pathExists) then
    throw (IO.userError s!"E1_FIXTURE_DIR does not exist: {raw}")
  if !(← dir.isDir) then
    throw (IO.userError s!"E1_FIXTURE_DIR is not a directory: {raw}")
  return dir

/-- `rv` with every field-free rule's right-hand side replaced by the recursor applied to the
rule's prefix and the rule's own constructor. -/
def selfRefRec (rv : Lean.RecursorVal) : Lean.RecursorVal :=
  let recE := Lean.mkConst rv.name (rv.levelParams.map Lean.Level.param)
  let k := rv.numParams + rv.numMotives + rv.numMinors
  { rv with rules := rv.rules.map fun r =>
      if r.nfields == 0 then { r with rhs := selfRefRhs recE k (Lean.mkConst r.ctor) r.rhs } else r }

def runColor (env : Lean.Environment) : IO Unit := do
  let dir ← conLecheDir
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  let cs ← fixtureConsts env (dir / "corner_rule_selfref.ndjson").toString
  if !cs.isEmpty then
    runChecks "Color fixture (native, self-referential rules)" (← insertConsts env cs) #[`Color, `Color.rec]
  let some (.recInfo rv) := env.constants.find? ``Color.rec | throw (IO.userError "no Color.rec")
  let rv' := selfRefRec rv
  for r in rv'.rules do
    say s!"    forged Color.rec rule {r.ctor}: {(r.rhs).dbgToString}"
  let env1 ← insertConsts env #[(``Color.rec, .recInfo rv')]
  -- Color.loop : Color.rec (motive := fun _ => Type) Color Color Color.r := Color.r
  let col := Lean.mkConst ``Color
  let loopTy := Lean.mkAppN (Lean.mkConst ``Color.rec [.succ (.succ .zero)])
    #[Lean.mkLambda `t .default col (Lean.mkSort (.succ .zero)), col, col, Lean.mkConst ``Color.r]
  let loop : Lean.Declaration := .defnDecl (Lean.mkDefinitionValEx (Lean.Name.mkStr3 "E1CL" "Color" "loop")
    [] loopTy (Lean.mkConst ``Color.r) .abbrev .safe [])
  let env2 ← addUnchecked env1 loop
  runChecks "Color (native, Lean's rules: control)" env #[``Color]
  runChecks "Color (native, self-referential rules)" env2 #[``Color, ``Color.rec, `E1CL.Color.loop]

/-- `MutB.rec` with its own motive's codomain `Sort u` written `(fun x : Sort (u+1) => x) (Sort u)`
(the reconstruction of `mutual_rec_motive_redex`). -/
def runMutRedex (env : Lean.Environment) : IO Unit := do
  let some (.recInfo rv) := env.constants.find? ``MutB.rec | throw (IO.userError "no MutB.rec")
  let redex (e : Lean.Expr) : Lean.Expr := match e with
    | .sort l => Lean.mkApp (Lean.mkLambda `x .default (.sort (.succ l)) (.bvar 0)) (.sort l)
    | e => e
  let rv' := { rv with type := mapMotiveCod redex (rv.numParams + 1) rv.type }
  say s!"    forged MutB.rec type: {(rv'.type).dbgToString}"
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  runChecks "MutA/MutB (modeled, Lean's recursors: control)" env #[``MutA]
  runChecks "MutA/MutB (modeled, MutB.rec motive a beta-redex)"
    (← insertConsts env #[(``MutB.rec, .recInfo rv')]) #[``MutA, ``MutB.rec]

/-- `TL`'s auxiliary recursor family forged two ways: `TL.rec_1` and `TL.rec_2` renamed into each
other, every reference included (the reconstruction of `corner_recpos_perm_names`), and an
extra `TL.rec_3`, a copy of `TL.rec_1` (`corner_recpos_split_copy`). -/
def runRecpos (env : Lean.Environment) : IO Unit := do
  let r0 := ``TL.rec
  let r1 := ``TL.rec_1
  let r2 := ``TL.rec_2
  let some (.recInfo v0) := env.constants.find? r0 | throw (IO.userError "no TL.rec")
  let some (.recInfo v1) := env.constants.find? r1 | throw (IO.userError "no TL.rec_1")
  let some (.recInfo v2) := env.constants.find? r2 | throw (IO.userError "no TL.rec_2")
  say s!"    TL recursors: rec motives {v0.numMotives}, rec_1 major {v1.getMajorInduct}, rec_2 major {v2.getMajorInduct}"
  let swapN (n : Lean.Name) : Lean.Name := if n == r1 then r2 else if n == r2 then r1 else n
  let swapE (e : Lean.Expr) : Lean.Expr := e.replace fun
    | .const n us => if n == r1 || n == r2 then some (.const (swapN n) us) else none
    | _ => none
  let swapV (v : Lean.RecursorVal) (newName : Lean.Name) : Lean.RecursorVal :=
    { v with name := newName, type := swapE v.type,
             rules := v.rules.map fun r => { r with rhs := swapE r.rhs } }
  let perm := #[(r0, .recInfo (swapV v0 r0)), (r1, .recInfo (swapV v2 r1)), (r2, .recInfo (swapV v1 r2))]
  let r3 := Lean.Name.mkStr3 "E1CL" "TL" "rec_3"
  let copy := #[(r3, Lean.ConstantInfo.recInfo { v1 with name := r3 })]
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  runChecks "TL (nested, Lean's recursors: control)" env #[``TL]
  runChecks "TL (rec_1/rec_2 renamed into each other)" (← insertConsts env perm) #[``TL, r1, r2]
  runChecks "TL (extra rec_3 copy of rec_1)" (← insertConsts env copy) #[``TL, r3]

def runMColor (env : Lean.Environment) : IO Unit := do
  let some (.recInfo rv) := env.constants.find? ``MColor.rec | throw (IO.userError "no MColor.rec")
  let lvls := rv.levelParams.map Lean.Level.param
  let recE := Lean.mkConst ``MColor.rec lvls
  let k := rv.numParams + rv.numMotives + rv.numMinors
  let rules := rv.rules.map fun r =>
    if r.nfields == 0 then { r with rhs := selfRefRhs recE k (Lean.mkConst r.ctor) r.rhs } else r
  let rv' := { rv with rules := rules }
  for r in rules do
    say s!"    forged MColor.rec rule {r.ctor}: {(r.rhs).dbgToString}"
  let env1 ← insertConsts env #[(``MColor.rec, .recInfo rv')]
  -- MColor.loop : MColor.rec (motive_1 := fun _ => Type) (motive_2 := fun _ => Type)
  --   MColor MColor (fun _ _ => MColor) MColor.r := MColor.r
  let ty1 := Lean.mkSort (.succ .zero)
  let mc := Lean.mkConst ``MColor
  let mo := Lean.mkConst ``MOther
  let loopTy := Lean.mkAppN (Lean.mkConst ``MColor.rec [.succ (.succ .zero)])
    #[Lean.mkLambda `t .default mc ty1, Lean.mkLambda `t .default mo ty1, mc, mc,
      Lean.mkLambda `c .default mc (Lean.mkLambda `ih .default ty1 mc), Lean.mkConst ``MColor.r]
  let loop : Lean.Declaration := .defnDecl (Lean.mkDefinitionValEx (Lean.Name.mkStr3 "E1CL" "MColor" "loop")
    [] loopTy (Lean.mkConst ``MColor.r) .abbrev .safe [])
  let env2 ← addUnchecked env1 loop
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  if (← IO.getEnv "E1_CL_LOOP_ONLY") == some "1" then
    runChecks "MColor (modeled, self-referential rules)" env2 #[``MColor, `E1CL.MColor.loop] #[`E1CL.MColor.loop]
    return
  runChecks "MColor (modeled, Lean's rules: control)" env #[``MColor]
  runChecks "MColor (modeled, self-referential rules)" env2 #[``MColor, ``MColor.rec, `E1CL.MColor.loop]

def runN (env : Lean.Environment) : IO Unit := do
  let some (.recInfo rv) := env.constants.find? ``N.rec | throw (IO.userError "no N.rec")
  -- `Sort u` ↦ `(fun x : Sort (u+1) => x) (Sort u)`
  let redex (e : Lean.Expr) : Lean.Expr := match e with
    | .sort l => Lean.mkApp (Lean.mkLambda `x .default (.sort (.succ l)) (.bvar 0)) (.sort l)
    | e => e
  let rv' := { rv with type := mapMotiveCod redex rv.numParams rv.type }
  say s!"    forged N.rec type: {(rv'.type).dbgToString}"
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  runChecks "N (native, Lean's recursor: control)" env #[``N]
  runChecks "N (native, motive codomain a beta-redex)" (← insertConsts env #[(``N.rec, .recInfo rv')]) #[``N, ``N.rec]

def runFixtures (env : Lean.Environment) : IO Unit := do
  let dir ← conLecheDir
  say "| case | claim | IxVM-C verify | kernel |"
  say "| --- | --- | --- | --- |"
  for f in ["mutual_rec_motive_redex", "corner_recpos_merge_defeq", "corner_recpos_perm_names",
            "corner_recpos_split_copy"] do
    let cs ← fixtureConsts env (dir / s!"{f}.ndjson").toString
    let inds := cs.filterMap fun (n, ci) => match ci with
      | .inductInfo _ => some n
      | _ => none
    let recs := cs.filterMap fun (n, ci) => match ci with
      | .recInfo _ => some n
      | _ => none
    let others := cs.filterMap fun (n, ci) => match ci with
      | .inductInfo _ | .recInfo _ | .ctorInfo _ => none
      | _ => some n
    if !cs.isEmpty then
      runChecks f (← insertConsts env cs) (inds ++ others) (inds ++ recs ++ others)

end E1CL

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  if (← IO.getEnv "E1_DRY") == some "1" then return
  let sel := (← IO.getEnv "E1_CL_CASES").map (·.splitOn ",")
  let on (c : String) : Bool := match sel with
    | some l => l.contains c
    | none => true
  if on "foo" then E1CL.runFoo env
  if on "n" then E1CL.runN env
  if on "color" then E1CL.runColor env
  if on "mcolor" then E1CL.runMColor env
  if on "mutredex" then E1CL.runMutRedex env
  if on "recpos" then E1CL.runRecpos env
  if on "fixtures" then E1CL.runFixtures env
