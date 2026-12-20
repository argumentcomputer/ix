import Ix.Cli.FormalAiur
import Ix.IxVM.ClaimHarness
import Ix.Aiur.Invocation
import Tests.FormalPins
import Tests.Ix.IxVMFixtures
import Batteries.Data.Char.Basic
import Ix.IxVM.RecordSections
import Ix.Meta

/-! `formal-aiur-tests [PATH]` writes the real claim fixtures, plus
independently specified evaluation inputs, which run through the Rust host.
`formal-aiur-tests pins ROOT` checks acceptance against the pinned verifying
keys (`Tests/FormalPins.lean`). -/
open Lean IxVM.ClaimHarness

private def claimCase (label : String) (w : ClaimWitness) (accept : Bool := true) :
    Ix.AiurInvocation.Case :=
  { label := label, accept := accept,
    invocation := Ix.Cli.FormalAiur.invocation w.input w.inputIOBuffer }

private def evalCases : Except String (Array Ix.AiurInvocation.Case) := do
  let ty : Ixon.Expr := .leanAll (.sort 0) (.leanAll (.var 0) (.var 1))
  let value : Ixon.Expr := .leanLam (.sort 0) (.leanLam (.var 0) (.var 0))
  let beta : Ixon.Expr := .app (.leanLam ty (.var 0)) value
  let constant v : Ixon.Constant := ⟨.defn ⟨.defn, .safe, {}, 0, ty, v⟩, #[], #[], #[.zero], #[]⟩
  -- hand-built records carry the binder data a compile would write (IxCK's pass)
  let input ← IxVM.RecordSections.withSection {} (constant beta)
  let output ← IxVM.RecordSections.withSection {} (constant value)
  let ia := Address.blake3 (Ixon.ser input)
  let oa := Address.blake3 (Ixon.ser output)
  let env := ({} : Ixon.Env).storeConst ia input |>.storeConst oa output
  let env := { env with anonHints := env.anonHints.insert ia (.regular 0) |>.insert oa (.regular 0) }
  let ctx ← Ix.ClaimContext.ofDefaultTable
  let good ← buildClaimWitness env (.eval ctx ia oa none)
  let unreduced ← buildClaimWitness env (.eval ctx ia ia none)
  return #[claimCase "Eval beta normal form" good,
    claimCase "Eval rejects an unreduced claimed result" unreduced false]

/-- Small, dependency-bearing environment for the orchestration gate. This
exercises real IxVM checking and cross-record calls without importing Init.
Its role binding is the default role table, under which `ix verify` admits a
typing claim by default; its three definitions use no role, so it carries no
role records. (An empty table is refused: the kernel admits no table that
leaves the prelude's roles unbound.) -/
private def controllerEnv : Except String Ixon.Env := do
  let ty : Ixon.Expr := .leanAll (.sort 0) (.leanAll (.var 0) (.var 1))
  let value : Ixon.Expr := .leanLam (.sort 0) (.leanLam (.var 0) (.var 0))
  let mut env : Ixon.Env := {}
  let mut prior : Option Address := none
  for i in [:3] do
    let body := if i == 0 then value else if i == 1 then .ref 0 #[]
      else .app (.leanLam ty (.var 0)) (.ref 0 #[])
    let c : Ixon.Constant := ⟨.defn ⟨.defn, .safe, {}, 0, ty, body⟩,
      #[], prior.toArray, #[.zero], #[]⟩
    let c ← IxVM.RecordSections.withSection env c
    let addr := Address.blake3 (Ixon.ser c)
    env := env.storeConst addr c
    env := { env with anonHints := env.anonHints.insert addr (.regular 0) }
    prior := some addr
  let bytes ← Ix.Kernel.Reader.defaultTableBytes
  let address ← Ix.Kernel.Reader.defaultTableAddress
  return { env with roleBinding := some { address, bytes } }

private def findConstWithOrThrow (ixonEnv : Ixon.Env) (label : String)
    (pred : Ixon.ConstantInfo → Bool) : IO (Address × Ixon.ConstantInfo) := do
  for (addr, lc) in ixonEnv.consts do
    if let some c := lc.get? then
      if pred c.info then return (addr, c.info)
  throw <| IO.userError s!"no {label} const found in shared smoke env"

private def singletonTrees (tree : Ix.AssumptionTree) :
    Std.HashMap Address Ix.AssumptionTree :=
  ({} : Std.HashMap _ _).insert tree.root tree

/-- No claim assumes its own subject, and a `CheckEnv` claim owns at least one
constant. Each case pairs the ill-typed `Prop : Prop` with an assumption tree
that would let the circuit skip checking it; the control shows the circuit
rejects it when it is checked. -/
private def assumptionCases : Except String (Array Ix.AiurInvocation.Case) := do
  let prop : Ixon.Expr := .sort 0
  let bad : Ixon.Constant := ⟨.defn ⟨.defn, .safe, {}, 0, prop, prop⟩, #[], #[], #[.zero], #[]⟩
  let ba := Address.blake3 (Ixon.ser bad)
  let env := ({} : Ixon.Env).storeConst ba bad
  let env := { env with anonHints := env.anonHints.insert ba (.regular 0) }
  let ctx ← Ix.ClaimContext.ofDefaultTable
  let some self := Ix.AssumptionTree.canonical #[ba]
    | .error "assumptionCases: no tree for the ill-typed constant"
  let empty : Ix.AssumptionTree := .node .padding .padding
  let control ← buildClaimWitness env (.check ctx ba none)
  let selfCheck ← buildClaimWitness env (.check ctx ba (some self.root)) (singletonTrees self)
  let selfEnv ← buildClaimWitness env (.checkEnv ctx self.root (some self.root))
    (singletonTrees self)
  let emptyEnv ← buildClaimWitness env (.checkEnv ctx empty.root none) (singletonTrees empty)
  return #[claimCase "Check rejects the ill-typed constant (control)" control false,
    claimCase "Check rejects a target in its own assumption set" selfCheck false,
    claimCase "CheckEnv rejects an owned subject in its own assumption set" selfEnv false,
    claimCase "CheckEnv rejects an owned tree with no leaves" emptyEnv false]

private def claimCheckWithAsm (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let target ← lookupAddr ixonEnv ``Nat.zero
  let closure := closureFrom ixonEnv target
  let depLeaves : Array Address :=
    closure.fold (init := #[]) fun acc a =>
      if a == target then acc else acc.push a
  let some tree := Ix.AssumptionTree.canonical depLeaves
    | throw <| IO.userError "deps unexpectedly empty for Nat.zero"
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.check (← IO.ofExcept (Ix.ClaimContext.ofEnv ixonEnv)) target (some tree.root))
    (singletonTrees tree)
  pure ("Claim Check with-asm (Nat.zero)", witness)

private def claimCheckEnvFull (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let some tree := envCanonicalTree ixonEnv
    | throw <| IO.userError "envCanonicalTree empty"
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.checkEnv (← IO.ofExcept (Ix.ClaimContext.ofEnv ixonEnv)) tree.root none)
    (singletonTrees tree)
  pure ("CheckEnv self-contained (shared smoke env)", witness)

private def claimCheckEnvFrontier (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let target ← lookupAddr ixonEnv ``Nat.add_comm
  let some c := ixonEnv.getConst? target
    | throw <| IO.userError "Nat.add_comm constant missing"
  let some ownedTree := Ix.AssumptionTree.canonical #[target]
    | throw <| IO.userError "owned tree build failed"
  let some asmTree := Ix.AssumptionTree.canonical c.refs
    | throw <| IO.userError "asm (frontier) tree build failed"
  let trees := (singletonTrees ownedTree).insert asmTree.root asmTree
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.checkEnv (← IO.ofExcept (Ix.ClaimContext.ofEnv ixonEnv)) ownedTree.root
      (some asmTree.root)) trees
  pure ("CheckEnv frontier-asm (Nat.add_comm)", witness)

private def claimRevealDefnFields (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let (comm, info) ← findConstWithOrThrow ixonEnv "Defn"
    fun ci => match ci with | .defn _ => true | _ => false
  let .defn d := info
    | throw <| IO.userError "findConstWith returned non-Defn"
  let revealInfo : Ix.RevealConstantInfo :=
    .defn (some d.kind) (some d.safety) none none none (some d.asserts)
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.reveal comm revealInfo none) {}
  pure ("Claim Reveal Defn (kind+safety+asserts)", witness)

private def claimRevealDefnExpr (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let (comm, info) ← findConstWithOrThrow ixonEnv "Defn"
    fun ci => match ci with | .defn _ => true | _ => false
  let .defn d := info
    | throw <| IO.userError "findConstWith returned non-Defn"
  let typAddr := Address.blake3 (Ixon.runPut (Ixon.putExpr d.typ))
  let revealInfo : Ix.RevealConstantInfo :=
    .defn none none none (some typAddr) none none
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.reveal comm revealInfo none) {}
  pure ("Claim Reveal Defn (typ Expr addr)", witness)

private def claimRevealBinderModes : IO (String × ClaimWitness) := do
  let typ : Ixon.Expr := .all (.sort 0) (.lam (.sort 0) (.all (.sort 0) (.var 0)))
  -- the binders' modes, in the record's section
  let modes : Array Ixon.AllMode := #[⟨.unique, .unique⟩, ⟨.once, .shared⟩, ⟨.erased, .borrowed⟩]
  let binders : Array Ixon.BinderBlock := #[⟨false, 0, 0, modes.map Ixon.BinderNode.never⟩]
  let c : Ixon.Constant := ⟨.axio ⟨false, 0, typ⟩, #[], #[], #[.zero], binders⟩
  let addr := Address.blake3 (Ixon.ser c)
  let ixonEnv := ({} : Ixon.Env).storeConst addr c
  let typAddr := Address.blake3 (Ixon.runPut (Ixon.putExpr typ))
  let secAddr := Address.blake3 (Ixon.runPut (Ixon.putBinders binders))
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.reveal addr (.axio none none (some typAddr)) (some secAddr)) {}
  pure ("Claim Reveal Expr + binder sectionAddr", witness)

private def revealModeCommitmentCases : Except String (Array Ix.AiurInvocation.Case) := do
  let binders : Array Ixon.BinderBlock := #[
    ⟨false, 0, 0, #[.zero ⟨.unique, .unique⟩]⟩,
    ⟨false, 1, 0, #[.zero ⟨.once, .shared⟩]⟩]
  let defConst : Ixon.Constant :=
    ⟨.defn ⟨.defn, .safe, { alloc := .noAlloc, boundedStack := true }, 0, .all (.sort 0) (.var 0), .lam (.sort 0) (.var 0)⟩,
     #[], #[], #[.zero], binders⟩
  let defAddr := Address.blake3 (Ixon.ser defConst)
  let secAddr := Address.blake3 (Ixon.runPut (Ixon.putBinders binders))
  let wrongSecAddr := Address.blake3 "wrong-binders".toUTF8

  let ctor0 : Ixon.Constructor :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 2
      fieldModes := .inherited, typ := .sort 0 }
  let ctor1 : Ixon.Constructor :=
    { isUnsafe := false, lvls := 0, cidx := 1, params := 0, fields := 2
      fieldModes := Ixon.FieldModes.ofArray #[.inherited, .shared], typ := .sort 0 }
  let indInfo : Ixon.Inductive :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0
      typ := .sort 0, ctors := #[ctor0, ctor1] }
  let mutConst : Ixon.Constant :=
    ⟨.muts #[.indc indInfo, .defn ⟨.defn, .safe, { alloc := .noRc, boundedStack := true }, 0, .sort 0, .sort 0⟩],
     #[], #[], #[.zero], #[]⟩
  let mutAddr := Address.blake3 (Ixon.ser mutConst)
  let env := ({} : Ixon.Env).storeConst defAddr defConst |>.storeConst mutAddr mutConst

  let okDef ← buildClaimWitness env
    (.reveal defAddr (.defn none none none none none (some { alloc := .noAlloc, boundedStack := true })) (some secAddr))
  let okDefNoBinders ← buildClaimWitness env
    (.reveal defAddr (.defn none none none none none (some { alloc := .noAlloc, boundedStack := true })) none)
  let badDefAsserts ← buildClaimWitness env
    (.reveal defAddr (.defn none none none none none (some { alloc := .noRc, boundedStack := true })) none)
  let badBinders ← buildClaimWitness env
    (.reveal defAddr (.defn none none none none none none) (some wrongSecAddr))
  let okMutModes ← buildClaimWitness env (.reveal mutAddr
    (.muts #[(0, .indc none none none none none
      (some #[(0, { fieldModes := some #[] }),
              (1, { fieldModes := some #[.inherited, .shared] })])),
      (1, .defn none none none none none (some { alloc := .noRc, boundedStack := true }))])
    (some (Address.blake3 (Ixon.runPut (Ixon.putBinders #[])))))
  let badCtorInherited ← buildClaimWitness env (.reveal mutAddr
    (.muts #[(0, .indc none none none none none
      (some #[(0, { fieldModes := some #[.inherited, .inherited] })]))]) none)
  let badCtorListed ← buildClaimWitness env (.reveal mutAddr
    (.muts #[(0, .indc none none none none none
      (some #[(1, { fieldModes := some #[.shared, .inherited] })]))]) none)
  return #[
    claimCase "Reveal Defn asserts + binders=some" okDef,
    claimCase "Reveal Defn asserts + binders=none" okDefNoBinders,
    claimCase "Reveal rejects mismatched DefAsserts" badDefAsserts false,
    claimCase "Reveal rejects mismatched binder sectionAddr" badBinders false,
    claimCase "Reveal Muts constructor fieldModes + MutDefn asserts + empty binders" okMutModes,
    claimCase "Reveal rejects non-empty array for all-inherited constructor fieldModes" badCtorInherited false,
    claimCase "Reveal rejects mismatched constructor fieldModes" badCtorListed false]

private def claimRevealCPrj (ixonEnv : Ixon.Env) : IO (String × ClaimWitness) := do
  let (comm, info) ← findConstWithOrThrow ixonEnv "CPrj"
    fun ci => match ci with | .cPrj _ => true | _ => false
  let .cPrj p := info
    | throw <| IO.userError "findConstWith returned non-CPrj"
  let revealInfo : Ix.RevealConstantInfo :=
    .cPrj (some p.idx) (some p.cidx) (some p.block)
  let witness ← IO.ofExcept <| buildClaimWitness ixonEnv
    (Ix.Claim.reveal comm revealInfo none) {}
  pure ("Claim Reveal CPrj (all fields)", witness)

private def claimContains : IO (String × ClaimWitness) := do
  let a : Address := ⟨⟨Array.replicate 32 0x11⟩⟩
  let b : Address := ⟨⟨Array.replicate 32 0x22⟩⟩
  let c : Address := ⟨⟨Array.replicate 32 0x33⟩⟩
  let some tree := Ix.AssumptionTree.canonical #[a, b, c]
    | throw <| IO.userError "Contains tree build failed"
  let witness ← IO.ofExcept <| buildClaimWitness ({} : Ixon.Env)
    (Ix.Claim.contains tree.root b) (singletonTrees tree)
  pure ("Claim Contains (synthetic 3-leaf)", witness)

/-- Checks `name` under its compiled closure's default role binding. -/
private def checkCase (leanEnv : Lean.Environment) (name : Lean.Name) : IO Ix.AiurInvocation.Case := do
  let env ← loadIxonEnv name leanEnv
  let target ← lookupAddr env name
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env)
  let witness ← IO.ofExcept (buildClaimWitness env (.check ctx target none))
  return claimCase s!"Check {name}" witness

/-- Both backends check the same ordinary recursor record. The
handwritten checker gets a 32-byte address hint under a separate key. -/
private def checkWitnessForms (env : Ixon.Env) : IO Unit := do
  let noModels (e : Ixon.Env) := !e.modelsAttached && e.models.isEmpty &&
    e.modelRecords.isEmpty && e.modelDeps.isEmpty && e.modelHints.isEmpty && e.modelBlobs.isEmpty
  unless noModels env && noModels (← IO.ofExcept (withDefaultRoleBinding env .locators)) &&
      noModels (← IO.ofExcept (withDefaultRoleBinding env .recordsOnly)) do
    throw (IO.userError "ordinary records must not carry model advice")
  for name in [``IxVMInd.Even, ``IxVMInd.Tree] do
    let target ← lookupAddr env name
    let some (Ixon.ConstantInfo.iPrj p) := (env.getConst? target).map (·.info)
      | throw (IO.userError s!"{name} has no inductive projection")
    let block := p.block
    let owners := (recursorOwnersByBlock env).getD block #[]
    let some recBlock := owners.find? (fun a => familyOwner? env a == some block)
      | throw (IO.userError s!"{name} has no ordinary recursor record")
    let a ← Ix.Check.mkWitness target env (form := Ix.Cli.FormalAiur.witnessModelForm false)
    let c ← Ix.Check.mkWitness target env (form := Ix.Cli.FormalAiur.witnessModelForm true)
    unless a.input == c.input do
      throw (IO.userError s!"{name} has different claim digests across backends")
    let locator (io : Aiur.IOBuffer) : Option (Array Aiur.G) := do
      let slice ← io.map.get? (3, locatorKey block)
      return (io.data.getD 3 #[]).extract slice.idx (slice.idx + slice.len)
    unless locator a.inputIOBuffer == some (recBlock.hash.data.map .ofUInt8) &&
        (locator c.inputIOBuffer).isNone do
      throw (IO.userError s!"{name} has the wrong locator")
    for witness in [a,c] do
      unless (witness.inputIOBuffer.data.getD 7 #[]).isEmpty &&
          witness.inputIOBuffer.map.contains (2, recBlock.hash.data.map .ofUInt8) do
        throw (IO.userError s!"{name} must supply the ordinary recursor record without channel 7")

def main (args : List String) : IO Unit := do
  if let ["pins-fixed-a", root] := args then return ← FormalPins.run root true true
  if let ["pins-fixed", root] := args then return ← FormalPins.run root true
  if let ["pins", root] := args then return ← FormalPins.run root
  if let ["pins"] := args then
    let _ ← FormalPins.checkAcceptance
    return
  -- Without an argument, write into a fresh temporary directory, not a fixed
  -- /tmp path that concurrent runs would share.
  let path ← match args.head? with
    | some path => pure path
    | none => do
      let dir ← IO.FS.createTempDir
      pure (dir / "claims.ixt").toString
  IO.eprintln s!"[formal-aiur-tests] writing {path}"
  let env ← getCompileEnv #[`Init, `Tests.Ix.IxVMFixtures, `Batteries.Data.Char.Basic]
  let fixture ← loadIxonEnv ``Nat.add_comm env
  IO.FS.writeBinFile (path ++ ".ixe") (← IO.ofExcept (Ixon.serEnv fixture))
  IO.FS.writeBinFile (path ++ ".controller.ixe") (← IO.ofExcept (Ixon.serEnv (← IO.ofExcept controllerEnv)))
  let blocks ← loadSharedIxonEnv #[``IxVMInd.Even, ``IxVMInd.Tree, ``IxVMInd.DedupM] env .recordsOnly
  checkWitnessForms blocks
  IO.FS.writeBinFile (path ++ ".modeled.ixe") (← IO.ofExcept (Ixon.serEnv blocks))
  let mut cases := (← IO.ofExcept evalCases) ++ (← IO.ofExcept assumptionCases)
    ++ (← IO.ofExcept revealModeCommitmentCases)
  for build in [claimCheckWithAsm,
      claimCheckEnvFull, claimCheckEnvFrontier,
      claimRevealDefnFields, claimRevealDefnExpr,
      claimRevealCPrj] do
    let (label, witness) ← build fixture
    cases := cases.push (claimCase label witness)
  for (label, witness) in [← claimContains, ← claimRevealBinderModes] do
    cases := cases.push (claimCase label witness)
  -- `Nat.gcd_comm`'s recursor rules compare open bodies that are identical
  -- to their canonical reconstruction; checking must not need their binder
  -- types.
  cases := cases.push (← checkCase env ``Nat.gcd_comm)
  -- `Char.all.eq_1` compares two identical terms whose unfolding reaches
  -- `Nat.all 1056767 …`. Def-eq must accept them by structural identity
  -- rather than evaluate that loop, which exhausts memory.
  cases := cases.push (← checkCase env ``Char.all.eq_1)
  IO.FS.writeBinFile path (Ix.AiurInvocation.encodeCases cases)
  IO.println s!"Wrote {cases.size} production claim cases and .ixe fixture to {path}"
