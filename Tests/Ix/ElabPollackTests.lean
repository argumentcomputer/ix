/-
  Tests/Ix/ElabPollackTests.lean: End-to-End Test Suite for Sub-Wave 5B.1 Track III:
  1. `ClaimV1.elab` (`ElabClaimV1`, `0xE8 0x0B | 00 06 03`) round-trip & reject matrix.
  2. Multi-module `Mathlib.ixe` `importsAddr` (`ImportManifestV1`):
     - `MerkleV1` sorted symbol directory inclusion proofs.
     - Adjacent-leaf sorted-Merkle non-membership proofs (`empty`, `beforeFirst`, `between`, `afterLast`).
     - Authenticated `(global, scoped, local)` `IxParserEnv`.
     - Canonical sorted TC & `default_instance` buckets `(priority desc, local-before-imported, name asc)`.
     - `RoleTableV6` (`0xE8 0x0C`) binding (31 mandatory Tier 0 roles).
  3. Exact `64 B` `B2M16` `ConstantV6` hash parity (`IxonLiteV6`):
     - Statement-level `FermatLastTheorem`-style claim with `importsAddr`.
     - Mutual SCCs (`even`/`odd`), nested/reflexive inductive (`RoseTree`),
       advice `canonUniv` verified against `CanonUnivMeaning`, moded `.lam`/`.all`/`.letE`/`.field`/`.defAsserts`.
     - Retirement of `FLAG_FULL_COMPILER` (`0x10`).
  4. All 5 Pollack spoofing negative controls:
     (1) `autoImplicit = true` / `relaxedAutoImplicit = true` / unbound auto-implicit var.
     (2) UTF-8 bidi overrides (`U+202E`, `U+2066`), invisibles (`U+200B`, `U+FEFF`), C0/DEL + unauthenticated `IxParserEnv`.
     (3) Bogus/shadowed TC instance or coercion witness (missing/invalid higher-priority non-membership proof, non-adjacent pair, equality at boundary).
     (4) Non-exhaustive `match`, wrong ctor arity, overlapping/shadowed duplicate arm, mismatched binder type.
     (5) `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `_Ix.decideCert`, `unsafe`, `partial`.
  5. Pure `R24` (`verifyStandaloneElabV1`) and `R26` (`verifyPairedElabV1`) verification.
-/
import Ix.Claim
import Ix.Address.Pure
import Ix.Merkle
import Ix.IxonV6.RoleTableV6
import Ix.Frontend.Sym
import Ix.Frontend.Parser.Command
import Ix.Frontend.Elab.CorePure
import Ix.Frontend.ImportManifest
import Ix.Frontend.Circuit.IxonLiteV6
import Ix.Frontend.VerifyElabV1

set_option autoImplicit false

namespace Tests.Ix.ElabPollackTests

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.IxonV6.RoleTableV6

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw <| IO.userError s!"FAIL: {label}"

private def assertOk {α : Type} (label : String) (r : Except String α) : IO α := do
  match r with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"FAIL ({label}): unexpected error: {e}"

private def assertErr {α : Type} (label : String) (r : Except String α) : IO Unit := do
  match r with
  | .ok _ => throw <| IO.userError s!"FAIL ({label}): expected error, got ok"
  | .error _ => pure ()

private def a64 (tag : String) : AddressV1 :=
  AddressV1.b2m16Pure tag.toUTF8

/-- Construct a valid minimal `RoleTableV6` (`0xE8 0x0C`) binding all 31 Tier 0 core roles. -/
private def mkCoreRoleTableV6 : Except String (RoleTableV6 × ByteArray × AddressV1) := do
  let bound : Array (Nat × Ixon.V6.Addr64) :=
    (List.range tier0Count).toArray.map fun i =>
      (i, ⟨(a64 s!"ix/test/role/{i}").hash⟩)
  let rt : RoleTableV6 := {
    version := IxVersion.current
    bound
    evidence := #[]
  }
  let bytes ← rt.encode
  let (decoded, dig) ← validateRoleTableV6Bytes bytes
  pure (decoded, bytes, dig)

/-- Build a positive `Mathlib.ixe`-style `ImportManifestV1` containing `Eq`, `Nat`, `Nat.add`, `Nat.pow`,
    and TC/coercion buckets (using authentic `constTypeDigestV1` / `constPayloadDigestV1` digests!). -/
private def mkTestImportBundle : IO (ImportBundleV1 × Array ImportSymEntry × Array TcBucketEntry) := do
  let (_, rtBytes, rtDigest) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let boolTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Bool") #[]
  let addNatTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Add") #[]) natTy
  let addBoolTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Add") #[]) boolTy
  let coeNatIntTy := _root_.Ix.Frontend.Expr.mkAppN (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Coe") #[])
    #[natTy, _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Int") #[]]
  let rawSyms : Array ImportSymEntry := #[
    { fullName := "Eq", addr := a64 "sym/Eq", kind := .induct, lvlParamCount := 1, typeDigest := a64 "ty/Eq" },
    { fullName := "Nat", addr := a64 "sym/Nat", kind := .induct, lvlParamCount := 0, typeDigest := a64 "ty/Nat" },
    { fullName := "Nat.add", addr := a64 "sym/Nat.add", kind := .defn, lvlParamCount := 0, typeDigest := a64 "ty/Nat.add" },
    { fullName := "Nat.pow", addr := a64 "sym/Nat.pow", kind := .defn, lvlParamCount := 0, typeDigest := a64 "ty/Nat.pow" },
    { fullName := "instAddNat", addr := a64 "sym/instAddNat", kind := .defn, lvlParamCount := 0,
      typeDigest := constTypeDigestV1 addNatTy, attrs := { isInstance := true, tcPriority := 1000 } }
  ]
  let (sortedSyms, dirRoot) ← assertOk "buildSortedDir" (buildSortedDir rawSyms)
  let rawTc : Array TcBucketEntry := #[
    { key := { className := "Add", priority := 1000, isDefault := false, isLocal := true, instName := "instAddNat" },
      addr := a64 "sym/instAddNat", typeDigest := constTypeDigestV1 addNatTy },
    { key := { className := "Add", priority := 500, isDefault := true, isLocal := false, instName := "instAddDefault" },
      addr := a64 "sym/instAddDefault", typeDigest := constTypeDigestV1 addBoolTy },
    { key := { className := "Coe", priority := 900, isDefault := false, isLocal := false, instName := "instCoeNatInt" },
      addr := a64 "sym/instCoeNatInt", typeDigest := constTypeDigestV1 coeNatIntTy }
  ]
  let (sortedTc, tcRoot) ← assertOk "buildSortedTcBucket" (buildSortedTcBucket rawTc)
  let pspec : AuthParserSpecV1 := {
    entries := [
      { layer := .globalLayer, symbol := s% "+", kind := .operator .infixl 65, targetFn := some (fn% "Nat.add") },
      { layer := .scopedLayer, symbol := s% "^", kind := .operator .infixr 80, targetFn := some (fn% "Nat.pow") },
      { layer := .localLayer,  symbol := s% "==", kind := .operator .infixn 50, targetFn := some (fn% "BEq.beq") }
    ]
  }
  let penvRoot := authParserEnvDigest pspec
  let manifest : ImportManifestV1 := {
    version := IxVersion.current
    dirRoot
    entryCount := sortedSyms.size
    parserEnvRoot := penvRoot
    tcRoot
    tcEntryCount := sortedTc.size
    roleTableDigest := rtDigest
    autoImplicitAllowed := false
    relaxedAutoImplicitAllowed := false
  }
  -- Build inclusion proofs for all imported symbols.
  let leaves := sortedSyms.map entryLeafDigest
  let mut incs : Array VerifiedSymInclusion := #[]
  for i in [0:sortedSyms.size] do
    let some p := orderedMerkleProofV1 leaves i
      | throw <| IO.userError "failed building inclusion proof"
    incs := incs.push { entry := sortedSyms[i]!, path := p, constInfo? := none }
  -- Build a valid contiguous-prefix TC selection witness for `instAddNat` (index 0, highest priority!).
  let some chosenIdx := sortedTc.findIdx? (·.key.instName == "instAddNat")
    | throw <| IO.userError "missing instAddNat"
  let tcWit ← assertOk "proveTcSelectionWitness instAddNat"
    (proveTcSelectionWitness sortedTc chosenIdx #[] none false)
  let bundle : ImportBundleV1 := {
    manifest
    parserSpec := pspec
    roleTableBytes := rtBytes
    tcWitnesses := #[tcWit]
    symInclusions := incs
  }
  pure (bundle, sortedSyms, sortedTc)

private def testImportManifestAndNonMembership : IO Unit := do
  let (bundle, sortedSyms, sortedTc) ← mkTestImportBundle
  let m := bundle.manifest
  let impAddr := m.computeImportsAddr
  assertOk "validateManifestV1" (validateManifestV1 m impAddr)
  -- Wrong importsAddr rejected.
  assertErr "bad importsAddr" (validateManifestV1 m (a64 "wrong/imp"))

  -- Adjacent-leaf non-membership: beforeFirst ("AAA" < "Eq"), between ("Nat" < "Nat.Z" < "Nat.add"),
  -- afterLast ("instAddNat" < "zzz"), and empty tree.
  let some pBefore := proveSymNonMembership sortedSyms "AAA"
    | throw <| IO.userError "proveSymNonMembership beforeFirst failed"
  assertTrue "verifySymNonMembership beforeFirst" (verifySymNonMembership m.dirRoot m.entryCount "AAA" pBefore)
  assertTrue "beforeFirst rejects existing key" (!verifySymNonMembership m.dirRoot m.entryCount "Nat" pBefore)

  let some pBetween := proveSymNonMembership sortedSyms "Nat.Z"
    | throw <| IO.userError "proveSymNonMembership between failed"
  assertTrue "verifySymNonMembership between" (verifySymNonMembership m.dirRoot m.entryCount "Nat.Z" pBetween)
  assertTrue "between rejects lo boundary" (!verifySymNonMembership m.dirRoot m.entryCount "Nat" pBetween)
  assertTrue "between rejects hi boundary" (!verifySymNonMembership m.dirRoot m.entryCount "Nat.add" pBetween)

  let some pAfter := proveSymNonMembership sortedSyms "zzz"
    | throw <| IO.userError "proveSymNonMembership afterLast failed"
  assertTrue "verifySymNonMembership afterLast" (verifySymNonMembership m.dirRoot m.entryCount "zzz" pAfter)

  assertTrue "empty non-membership" (verifySymNonMembership zeroAddressV1 0 "Nat" .empty)
  assertTrue "empty rejects non-empty root" (!verifySymNonMembership m.dirRoot m.entryCount "Nat" .empty)

  -- Existing key cannot produce non-membership proof.
  assertTrue "existing key returns none" (proveSymNonMembership sortedSyms "Nat.pow").isNone

  -- Forged non-adjacent between pair (idx 0 and idx 2) must fail!
  let leaves := sortedSyms.map entryLeafDigest
  let some p0 := orderedMerkleProofV1 leaves 0 | throw <| IO.userError "missing p0"
  let some p2 := orderedMerkleProofV1 leaves 2 | throw <| IO.userError "missing p2"
  let forgedGap : NonMembershipProofV1 := .between sortedSyms[0]! p0 sortedSyms[2]! p2
  assertTrue "forged non-adjacent between rejected"
    (!verifySymNonMembership m.dirRoot m.entryCount sortedSyms[1]!.fullName forgedGap)

  -- Verify canonical TC ordering: (priority desc, isDefault false<true, isLocal true<false, name asc).
  assertTrue "TC bucket sorted" (tcEntriesStrictlySorted sortedTc)
  assertTrue "higher priority first in Add"
    (sortedTc[0]!.key.priority > sortedTc[1]!.key.priority)

private def testIxonLiteV6ParityAndFeatures : IO Unit := do
  let (rt, _, _) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  -- 1. Statement-level FermatLastTheorem-style declaration + RoleTableV6 + Exact B2M16 ConstantV6 hash parity!
  let fltSrc := "def FermatLastTheorem : Prop := ∀ (x y z n : Nat), n = n → x = x"
  let (stx, _) ← assertOk "parse FLT" (parseModuleBytesStrict (Sym.ofString fltSrc) defaultParserEnv)
  let elabEnv ← assertOk "elab FLT" (elabModuleSyntaxCorePure stx IxElabEnv.empty true)
  let liteV6 ← assertOk "compileClosedEnvV6 FLT" (compileClosedEnvV6 elabEnv (some rt))
  let some rootV6 := canonicalMerkleRootV6 liteV6
    | throw <| IO.userError "FLT produced empty claimable V6 root"
  assertTrue "FLT root is 64B B2M16" (rootV6.hash.size == 64)
  for (addr64, c, bytes) in liteV6.consts do
    let (decoded, roots) ← assertOk "verifyConstantV6Parity" (verifyConstantV6Parity (addrV1Of64 addr64) bytes)
    assertTrue "decoded == original ConstantV6" (decoded == c)
    assertTrue "roots count == hdr.nRoots" (roots.size == c.hdr.nRoots)

  -- 2. Mutual SCCs (`even`/`odd`), emitted as `0xC` `.muts` block + `.dPrj` projections!
  let boolTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Bool") #[]
  let evenNm := _root_.Ix.Frontend.Name.simple "myEven"
  let oddNm := _root_.Ix.Frontend.Name.simple "myOdd"
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let defEven : Ix.Def := {
    name := evenNm, levelParams := #[], kind := .defn, safety := .safe, hints := .regular 1,
    all := #[evenNm, oddNm],
    type := _root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "n") natTy boolTy .default,
    value := _root_.Ix.Frontend.Expr.mkLam (_root_.Ix.Frontend.Name.simple "n") natTy
      (_root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst oddNm #[]) (_root_.Ix.Frontend.Expr.mkBVar 0)) .default
  }
  let defOdd : Ix.Def := {
    name := oddNm, levelParams := #[], kind := .defn, safety := .safe, hints := .regular 1,
    all := #[evenNm, oddNm],
    type := _root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "n") natTy boolTy .default,
    value := _root_.Ix.Frontend.Expr.mkLam (_root_.Ix.Frontend.Name.simple "n") natTy
      (_root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst evenNm #[]) (_root_.Ix.Frontend.Expr.mkBVar 0)) .default
  }
  let mutEnv := elabEnv
    |>.addConst (.defnInfo {
      cnst := { name := evenNm, levelParams := #[], type := defEven.type }
      value := defEven.value, hints := defEven.hints, safety := .safe, all := #[evenNm, oddNm] })
    |>.addConst (.defnInfo {
      cnst := { name := oddNm, levelParams := #[], type := defOdd.type }
      value := defOdd.value, hints := defOdd.hints, safety := .safe, all := #[evenNm, oddNm] })
  let mutLite ← assertOk "compile mutual SCC" (compileClosedEnvV6 mutEnv (some rt))
  assertTrue "mutual block emitted"
    (mutLite.consts.any fun (_, c, _) => match c.hdr with | .muts ms => ms.size == 2 | _ => false)
  assertTrue "mutual dPrj emitted"
    (mutLite.consts.any fun (_, c, _) => match c.hdr with | .dPrj _ _ => true | _ => false)

  -- 3. Nested / reflexive inductive (`RoseTree` with `numNested = 1`, `isReflexive = true`)!
  let roseNm := _root_.Ix.Frontend.Name.simple "RoseTree"
  let roseMk := _root_.Ix.Frontend.Name.mkStr2 "RoseTree" "mk"
  let type0 := _root_.Ix.Frontend.Expr.mkSort (_root_.Ix.Frontend.Level.mkSucc _root_.Ix.Frontend.Level.mkZero)
  let roseIv : Ix.InductiveVal := {
    cnst := { name := roseNm, levelParams := #[], type := type0 }
    numParams := 0, numIndices := 0, all := #[roseNm], ctors := #[roseMk]
    numNested := 1, isRec := true, isUnsafe := false, isReflexive := true
  }
  let roseCv : Ix.ConstructorVal := {
    cnst := { name := roseMk, levelParams := #[],
              type := _root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "f")
                (_root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "n") natTy (_root_.Ix.Frontend.Expr.mkConst roseNm #[]) .default)
                (_root_.Ix.Frontend.Expr.mkConst roseNm #[]) .default }
    induct := roseNm, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
  }
  let roseEnv := elabEnv.addConst (.inductInfo roseIv) |>.addConst (.ctorInfo roseCv)
  let roseLite ← assertOk "compile nested/reflexive RoseTree" (compileClosedEnvV6 roseEnv (some rt))
  assertTrue "RoseTree iPrj emitted" (roseLite.named.contains roseNm)
  assertTrue "RoseTree cPrj emitted" (roseLite.named.contains roseMk)

  -- 4. Advice `canonUniv` validated against `CanonUnivMeaning`!
  let rawU : Ixon.Univ := .max (.var 1) (.max (.succ .zero) (.var 0))
  let goodAdv := Ixon.canonUniv rawU
  let badAdv : Ixon.Univ := rawU
  let checkedU ← assertOk "good advice canonUniv" (checkAdviceCanonUniv rawU goodAdv)
  assertTrue "advice canonUniv matches" (checkedU == goodAdv)
  assertErr "bad advice canonUniv rejected" (checkAdviceCanonUniv rawU badAdv)

  -- 5. Moded `.lam` / `.all` / `.letE` / `.field` / `.defAsserts` contracts & `.thm` ban!
  let mkContractMeta (k c : Nat) (inner : Ix.Expr) : Ix.Expr :=
    _root_.Ix.Frontend.Expr.mkMData #[
      (_root_.Ix.Frontend.Name.mkStr2 "ix" "contract", .ofNat 4),
      (_root_.Ix.Frontend.Name.mkStr (_root_.Ix.Frontend.Name.mkStr2 "ix" "contract") "kind", .ofNat k),
      (_root_.Ix.Frontend.Name.mkStr (_root_.Ix.Frontend.Name.mkStr2 "ix" "contract") "code", .ofNat c)
    ] inner
  let modedDefVal := mkContractMeta 0 1 (_root_.Ix.Frontend.Expr.mkLam (_root_.Ix.Frontend.Name.simple "x") natTy (_root_.Ix.Frontend.Expr.mkBVar 0) .default)
  let modedEnv := elabEnv.addConst (.defnInfo {
    cnst := { name := _root_.Ix.Frontend.Name.simple "modedId", levelParams := #[],
              type := _root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "x") natTy natTy .default }
    value := modedDefVal, hints := .regular 1, safety := .safe, all := #[_root_.Ix.Frontend.Name.simple "modedId"]
  })
  let modedLite ← assertOk "compile moded lam def" (compileClosedEnvV6 modedEnv (some rt))
  assertTrue "moded lam emits lamModed"
    (modedLite.consts.any fun (_, c, _) =>
      c.nodes.any fun nd => match nd with | .lamModed .. => true | _ => false)
  let badThmVal := mkContractMeta 0 1 (_root_.Ix.Frontend.Expr.mkLam (_root_.Ix.Frontend.Name.simple "x") _root_.Ix.Frontend.Expr.mkProp (_root_.Ix.Frontend.Expr.mkBVar 0) .default)
  let badThmEnv := elabEnv.addConst (.thmInfo {
    cnst := { name := _root_.Ix.Frontend.Name.simple "badModedThm", levelParams := #[],
              type := _root_.Ix.Frontend.Expr.mkForallE (_root_.Ix.Frontend.Name.simple "x") _root_.Ix.Frontend.Expr.mkProp _root_.Ix.Frontend.Expr.mkProp .default }
    value := badThmVal, all := #[_root_.Ix.Frontend.Name.simple "badModedThm"]
  })
  assertErr "theorem with non-default AllMode rejected" (compileClosedEnvV6 badThmEnv (some rt))

  -- 6. `FLAG_FULL_COMPILER` (`0x10`) retired & rejected!
  assertErr "FLAG_FULL_COMPILER 0x10 rejected" (rejectFullCompilerFlags 0x10)
  assertOk "clean flags 0x0F accepted" (rejectFullCompilerFlags 0x0F)

private def testAll5PollackDefensesNegativeControls : IO Unit := do
  let (bundle, _, sortedTc) ← mkTestImportBundle
  let m := bundle.manifest

  -- Defense 1: autoImplicit = true / relaxedAutoImplicit = true / unbound auto-implicit var.
  let badManifest1 := { m with autoImplicitAllowed := true }
  let badManifest2 := { m with relaxedAutoImplicitAllowed := true }
  assertErr "D1 autoImplicitAllowed=true"
    (validateManifestV1 badManifest1 badManifest1.computeImportsAddr)
  assertErr "D1 relaxedAutoImplicitAllowed=true"
    (validateManifestV1 badManifest2 badManifest2.computeImportsAddr)
  assertErr "D1 set_option autoImplicit true"
    (checkNoBannedAutoImplicitOption "set_option autoImplicit true\ndef f : Nat := 0")
  assertErr "D1 set_option relaxedAutoImplicit true"
    (checkNoBannedAutoImplicitOption "set_option  relaxedAutoImplicit  true\ndef f : Nat := 0")
  let autoSrc := "def polyId (x : α) : α := x"
  let (autoStx, _) ← assertOk "parse polyId" (parseModuleBytesWithEnv (Sym.ofString autoSrc) defaultParserEnv)
  assertErr "D1 unbound auto-implicit rejected"
    (checkDefense1NoAutoImplicit autoSrc m autoStx NameSet.empty)

  -- Defense 2: UTF-8 bidi override (U+202E RLO), bidi isolate (U+2066 LRI), ZWSP (U+200B),
  -- BOM (U+FEFF), NUL (0x00), DEL (0x7F), and unauthenticated IxParserEnv.
  for badStr in #["def f\u202E : Nat := 0", "def f\u2066 : Nat := 0",
                  "def f\u200B : Nat := 0", "\uFEFFdef f : Nat := 0",
                  "def f\x00 : Nat := 0", "def f\x7F : Nat := 0"] do
    assertTrue s!"D2 Sym.validateUtf8SourceSafe rejects banned cp"
      (!Sym.validateUtf8SourceSafe (Sym.ofString badStr))
    assertErr "D2 parseModuleBytesStrict rejects banned cp"
      (parseModuleBytesStrict (Sym.ofString badStr) defaultParserEnv)
  -- Unauthenticated IxParserEnv spoof rejected!
  let spoofedPspec : AuthParserSpecV1 := {
    entries := bundle.parserSpec.entries ++ [{ layer := .localLayer, symbol := s% "++", kind := .operator .infixr 99, targetFn := some (fn% "List.append") }]
  }
  assertErr "D2 spoofed IxParserEnv rejected"
    (verifyAuthParserEnv spoofedPspec m.parserEnvRoot)

  -- Defense 3 (P0-2.4): contiguous higher-priority prefix range opening!
  let tcLeaves := sortedTc.map tcEntryLeafDigest
  let some defIdx := sortedTc.findIdx? (·.key.instName == "instAddDefault")
    | throw <| IO.userError "missing instAddDefault"
  let some defPath := orderedMerkleProofV1 tcLeaves defIdx
    | throw <| IO.userError "missing defPath"
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let boolTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Bool") #[]
  let addNatTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Add") #[]) natTy
  let addBoolTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Add") #[]) boolTy
  -- P0-2.4 Exploit 1: prover sets `higherPrefix := #[]` (the old `excludedHigher := #[]` bypass!)
  -- when picking lower-priority `instAddDefault` (idx 1) to hide `instAddNat` (idx 0): REJECTED!
  let emptyHigherBypass : TcSelectionWitness := {
    chosen := sortedTc[defIdx]!
    chosenPath := defPath
    leftBoundary? := none
    higherPrefix := #[]
    goalType? := some addNatTy
    isCoercion := false
  }
  assertErr "D3 (P0-2.4) empty higherPrefix bypass on instAddDefault rejected"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount emptyHigherBypass)
  -- P0-2.4 Exploit 2: prover tries to pass `instAddNat` (same class `"Add"`) as `leftBoundary?`: REJECTED!
  let sameClassBoundaryBypass : TcSelectionWitness := {
    chosen := sortedTc[defIdx]!
    chosenPath := defPath
    leftBoundary? := some (sortedTc[0]!, (orderedMerkleProofV1 tcLeaves 0).getD #[])
    higherPrefix := #[]
    goalType? := some addNatTy
    isCoercion := false
  }
  assertErr "D3 (P0-2.4) same-class leftBoundary bypass rejected"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount sameClassBoundaryBypass)
  -- P0-2.4 Exploit 3: prover opens `instAddNat` in `higherPrefix` against goal `Add Nat` —
  -- `instAddNat : Add Nat` UNIFIES with `Add Nat` and shadows `instAddDefault`: REJECTED!
  let shadowedWit ← assertOk "build shadowed witness"
    (proveTcSelectionWitness sortedTc defIdx #[addNatTy] (some addNatTy) false)
  assertErr "D3 (P0-2.4) higher-priority matching instance shadows chosen (rejected)"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount shadowedWit)
  -- P0-2.4 Positive control: selecting `instAddDefault` for `Add Bool` with contiguous opening
  -- of `instAddNat : Add Nat` (non-unifiable with `Add Bool`!) succeeds!
  let validLowerWit ← assertOk "build valid non-overlapping witness"
    (proveTcSelectionWitness sortedTc defIdx #[addNatTy] (some addBoolTy) false)
  assertOk "D3 (P0-2.4) valid contiguous higher-priority opening accepted"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount validLowerWit)
  -- P0-2.4 Positive control: selecting `instCoeNatInt` (idx 2, first entry of `"Coe"`) anchored by
  -- `leftBoundary? = instAddDefault` (idx 1, `"Add" < "Coe"`) succeeds!
  let some coeIdx := sortedTc.findIdx? (·.key.instName == "instCoeNatInt")
    | throw <| IO.userError "missing instCoeNatInt"
  let validCoeWit ← assertOk "build valid Coe witness with leftBoundary"
    (proveTcSelectionWitness sortedTc coeIdx #[] none true)
  assertOk "D3 (P0-2.4) Coe witness anchored by leftBoundary accepted"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount validCoeWit)

  -- Defense 4: non-exhaustive match, wrong ctor arity, overlapping arm, mismatched binder type.
  let natSrc := "def idNat (n : Nat) : Nat := n"
  let (natStx, _) ← assertOk "parse natSrc" (parseModuleBytesStrict (Sym.ofString natSrc) defaultParserEnv)
  let baseEnv ← assertOk "elab natSrc" (elabModuleSyntaxCorePure natStx IxElabEnv.empty true)
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let boolTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Bool") #[]
  -- Valid exhaustive disjoint match with matching binder type passes!
  assertOk "D4 valid Nat match" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) },
    { ctorPat? := some (Name.mkStr2 "Nat" "succ", #[Name.simple "k"], #[natTy]) }
  ])
  -- Missing constructor -> non-exhaustive!
  assertErr "D4 non-exhaustive match rejected" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) }
  ])
  -- Duplicate constructor arm -> overlapping!
  assertErr "D4 duplicate overlapping arm rejected" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) },
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) },
    { ctorPat? := some (Name.mkStr2 "Nat" "succ", #[Name.simple "k"], #[natTy]) }
  ])
  -- Arm after catch-all -> unreachable/overlapping!
  assertErr "D4 arm after catch-all rejected" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := none },
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) }
  ])
  -- Wrong constructor arity!
  assertErr "D4 wrong arity rejected" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) },
    { ctorPat? := some (Name.mkStr2 "Nat" "succ", #[], #[]) }
  ])
  -- Mismatched binder type!
  assertErr "D4 mismatched binder type rejected" (checkDefense4SurfaceMatch baseEnv (Name.simple "Nat") #[
    { ctorPat? := some (Name.mkStr2 "Nat" "zero", #[], #[]) },
    { ctorPat? := some (Name.mkStr2 "Nat" "succ", #[Name.simple "k"], #[boolTy]) }
  ])

  -- Defense 5: sorryAx, Lean.trustCompiler, Lean.ofReduceBool, Lean.ofReduceNat, _Ix.decideCert, unsafe, partial.
  for badAx in #[Name.simple "sorryAx",
                 Name.mkStr2 "Lean" "trustCompiler",
                 Name.mkStr2 "Lean" "ofReduceBool",
                 Name.mkStr2 "Lean" "ofReduceNat",
                 Name.mkStr2 "_Ix" "decideCert"] do
    let badEnv := baseEnv.addConst (.axiomInfo {
      cnst := { name := badAx, levelParams := #[], type := Expr.mkProp }, isUnsafe := false })
    assertErr s!"D5 banned axiom {badAx} rejected" (checkDefense5NoSorryUnsafePartial badEnv)
  let unsafeEnv := baseEnv.addConst (.defnInfo {
    cnst := { name := Name.simple "evilUnsafe", levelParams := #[], type := natTy }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.mkStr2 "Nat" "zero") #[]
    hints := .opaque, safety := .unsafe, all := #[_root_.Ix.Frontend.Name.simple "evilUnsafe"]
  })
  assertErr "D5 unsafe def rejected" (checkDefense5NoSorryUnsafePartial unsafeEnv)
  let partialEnv := baseEnv.addConst (.defnInfo {
    cnst := { name := _root_.Ix.Frontend.Name.simple "evilPartial", levelParams := #[], type := natTy }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.mkStr2 "Nat" "zero") #[]
    hints := .opaque, safety := .partial, all := #[_root_.Ix.Frontend.Name.simple "evilPartial"]
  })
  assertErr "D5 partial def rejected" (checkDefense5NoSorryUnsafePartial partialEnv)

private def testVerifyElabV1R24AndR26 : IO Unit := do
  let (bundle, _, _) ← mkTestImportBundle
  let impAddr := bundle.manifest.computeImportsAddr
  let src := "def FermatLastTheorem : Prop := ∀ (x y z n : Nat), n = n → x = x"
  let srcBytes := src.toUTF8
  let srcAddr := AddressV1.b2m16Pure srcBytes
  let (stx, _) ← assertOk "parse FLT" (parseModuleBytesStrict (Sym.ofString src) defaultParserEnv)
  let elabEnv ← assertOk "elab FLT" (elabModuleSyntaxCorePure stx IxElabEnv.empty true)
  let (rt, _, _) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let liteV6 ← assertOk "compile FLT" (compileClosedEnvV6 elabEnv (some rt))
  let some rootAddr := canonicalMerkleRootV6 liteV6
    | throw <| IO.userError "missing FLT root"

  -- R24 standalone `ElabClaimV1` (`kind = .ixonEnv`, `importsAddr = some impAddr`).
  let ecEnv : ElabClaimV1 := {
    kind := .ixonEnv
    seedPrelude := true
    sourceAddr := srcAddr
    outputAddr := rootAddr
    importsAddr := some impAddr
  }
  let ecEnvBytes := Ix.ClaimV1.ser (.elab ecEnv)
  let verified ← assertOk "R24 verifyStandaloneElabV1 (ixonEnv + importsAddr)"
    (verifyStandaloneElabV1 ecEnvBytes srcBytes (some bundle))
  assertTrue "R24 verified output matches root" (verified.outputAddr == rootAddr)
  assertTrue "R24 verified importsAddr matches" (verified.importsAddr? == some impAddr)

  -- R26 paired `ElabClaimV1` linked against `ClaimV1.checkEnv` (exact RoleTableV6 binding!).
  let rtDig := bundle.manifest.roleTableDigest
  let checkEnvClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := rtDig, axioms := none, bindingAssumed := false, literalClass := false }
    rootAddr none
  let paired ← assertOk "R26 verifyPairedElabV1 (ixonEnv <-> checkEnv)"
    (verifyPairedElabV1 ecEnvBytes (Ix.ClaimV1.ser checkEnvClaim) srcBytes (some bundle))
  assertTrue "R26 linked addr matches root" (paired.linkedAddr == rootAddr)

  -- R26 negative: mismatched checkEnv root rejected!
  let badCheckEnv : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := rtDig, axioms := none }
    (a64 "wrong/root") none
  assertErr "R26 mismatched checkEnv root rejected"
    (verifyPairedElabV1 ecEnvBytes (Ix.ClaimV1.ser badCheckEnv) srcBytes (some bundle))

  -- R24/R26 singleConst linked against `ClaimV1.check`.
  let some targetAddr64 := liteV6.named.get? (Name.simple "FermatLastTheorem")
    | throw <| IO.userError "missing FermatLastTheorem"
  let targetAddr := addrV1Of64 targetAddr64
  let ecSingle : ElabClaimV1 := {
    kind := .singleConst
    seedPrelude := true
    sourceAddr := srcAddr
    outputAddr := targetAddr
    importsAddr := some impAddr
  }
  let checkClaim : ClaimV1 := .check
    { spec := a64 "spec/v6", binding := rtDig, axioms := none }
    targetAddr none
  let pairedSingle ← assertOk "R26 verifyPairedElabV1 (singleConst <-> check)"
    (verifyPairedElabV1 (Ix.ClaimV1.ser (.elab ecSingle)) (Ix.ClaimV1.ser checkClaim)
      srcBytes (some bundle) (some (Name.simple "FermatLastTheorem")))
  assertTrue "R26 singleConst linked addr matches" (pairedSingle.linkedAddr == targetAddr)

  -- Missing ImportBundleV1 when importsAddr is set must fail closed!
  assertErr "R24 missing ImportBundleV1 rejected"
    (verifyStandaloneElabV1 ecEnvBytes srcBytes none)

  -- Tampered source byte must fail closed!
  assertErr "R24 tampered source rejected"
    (verifyStandaloneElabV1 ecEnvBytes (srcBytes.push 0x20) (some bundle))

  -- Retired FLAG_FULL_COMPILER (0x10) in wire bytes must fail closed!
  let badFlagBytes := ecEnvBytes.set! 6 (ecEnvBytes[6]! ||| 0x10)
  assertErr "R24 FLAG_FULL_COMPILER wire byte rejected"
    (verifyStandaloneElabV1 badFlagBytes srcBytes (some bundle))

/-- Concrete exploit regression tests for Carbon audit `P0-2.3`, `P0-2.4`, `P0-2.5`, and `P1-2.2`! -/
private def testCarbonAuditExploitRegressions : IO Unit := do
  let (bundle, sortedSyms, _) ← mkTestImportBundle
  let (_, rtBytes, rtDigest) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let m := bundle.manifest
  let impAddr := m.computeImportsAddr

  -- =========================================================================
  -- 1. P0-2.3 REGRESSION: Forged `def FermatLastTheorem := True` payload in
  --    `symInclusions` / forged `baseEnv` MUST be rejected!
  -- =========================================================================
  let fltName := Name.simple "FermatLastTheorem"
  let realFltCi : Ix.ConstantInfo := .defnInfo {
    cnst := { name := fltName, levelParams := #[], type := _root_.Ix.Frontend.Expr.mkProp }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "False") #[]
    hints := .abbrev, safety := .safe, all := #[fltName]
  }
  let forgedFltCi : Ix.ConstantInfo := .defnInfo {
    cnst := { name := fltName, levelParams := #[], type := _root_.Ix.Frontend.Expr.mkProp }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "True") #[]
    hints := .abbrev, safety := .safe, all := #[fltName]
  }
  let realFltEntry := mkImportSymEntryOfConstInfo realFltCi
  let (fltDir, fltDirRoot) ← assertOk "buildSortedDir FLT" (buildSortedDir (sortedSyms.push realFltEntry))
  let fltManifest : ImportManifestV1 := { m with dirRoot := fltDirRoot, entryCount := fltDir.size }
  let fltImpAddr := fltManifest.computeImportsAddr
  let fltLeaves := fltDir.map entryLeafDigest
  let some fltIdx := fltDir.findIdx? (·.fullName == "FermatLastTheorem")
    | throw <| IO.userError "missing FermatLastTheorem entry"
  let some fltPath := orderedMerkleProofV1 fltLeaves fltIdx
    | throw <| IO.userError "missing fltPath"
  -- Prover swaps `realFltCi` for `forgedFltCi` (`def FermatLastTheorem := True`) under genuine `dirRoot`:
  let forgedBundle : ImportBundleV1 := {
    bundle with
    manifest := fltManifest
    symInclusions := #[{ entry := fltDir[fltIdx]!, path := fltPath, constInfo? := some forgedFltCi }]
  }
  assertErr "P0-2.3 forged `def FermatLastTheorem := True` payload rejected"
    (validateImportBundleV1 forgedBundle fltImpAddr)
  -- And supplying a forged entry NOT in `dirRoot` (wrong path / wrong entry) is also rejected:
  let forgedEntryBundle : ImportBundleV1 := {
    bundle with
    manifest := fltManifest
    symInclusions := #[{ entry := mkImportSymEntryOfConstInfo forgedFltCi, path := fltPath, constInfo? := some forgedFltCi }]
  }
  assertErr "P0-2.3 forged Merkle entry for `FermatLastTheorem := True` rejected"
    (validateImportBundleV1 forgedEntryBundle fltImpAddr)
  -- Positive control: authentic `realFltCi` passes deterministic reconstruction into `baseEnv`!
  let authenticBundle : ImportBundleV1 := {
    bundle with
    manifest := fltManifest
    symInclusions := #[{ entry := fltDir[fltIdx]!, path := fltPath, constInfo? := some realFltCi }]
  }
  let validated ← assertOk "P0-2.3 authentic ConstantInfo reconstructed"
    (validateImportBundleV1 authenticBundle fltImpAddr)
  assertTrue "P0-2.3 reconstructed baseEnv contains FermatLastTheorem"
    (validated.baseEnv.contains fltName)

  -- =========================================================================
  -- 2. P0-2.3 REGRESSION: `importsAddr = none` paired with `some bundle` REJECTED!
  -- =========================================================================
  let simpleSrc := "def idNat (n : Nat) : Nat := n"
  let simpleBytes := simpleSrc.toUTF8
  let (simpleStx, _) ← assertOk "parse simple" (parseModuleBytesStrict (Sym.ofString simpleSrc) defaultParserEnv)
  let simpleEnv ← assertOk "elab simple" (elabModuleSyntaxCorePure simpleStx IxElabEnv.empty true)
  let simpleLite ← assertOk "compile simple" (compileClosedEnvV6 simpleEnv none)
  let some simpleRoot := canonicalMerkleRootV6 simpleLite
    | throw <| IO.userError "missing simpleRoot"
  let ecNoImports : ElabClaimV1 := {
    kind := .ixonEnv
    seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure simpleBytes
    outputAddr := simpleRoot
    importsAddr := none
  }
  assertErr "P0-2.3 importsAddr=none + some bundle rejected (fail closed)"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab ecNoImports)) simpleBytes (some bundle))

  -- =========================================================================
  -- 3. P0-2.3 REGRESSION: Unhashed `targetFn` spoof REJECTED!
  --    Mutating `"+"`'s `targetFn` from `Nat.add` to `Nat.mul` changes
  --    `authParserEnvDigest` and fails `verifyAuthParserEnv` / `validateImportBundleV1`!
  -- =========================================================================
  let spoofTargetFnSpec : AuthParserSpecV1 := {
    entries := [
      { layer := .globalLayer, symbol := s% "+", kind := .operator .infixl 65, targetFn := some (fn% "Nat.mul") },
      { layer := .scopedLayer, symbol := s% "^", kind := .operator .infixr 80, targetFn := some (fn% "Nat.pow") },
      { layer := .localLayer,  symbol := s% "==", kind := .operator .infixn 50, targetFn := some (fn% "BEq.beq") }
    ]
  }
  assertTrue "P0-2.3 targetFn changes authParserEnvDigest"
    (authParserEnvDigest spoofTargetFnSpec != m.parserEnvRoot)
  assertErr "P0-2.3 targetFn spoof rejected by verifyAuthParserEnv"
    (verifyAuthParserEnv spoofTargetFnSpec m.parserEnvRoot)
  assertErr "P0-2.3 targetFn spoof rejected by validateImportBundleV1"
    (validateImportBundleV1 { bundle with parserSpec := spoofTargetFnSpec } impAddr)

  -- =========================================================================
  -- 4. P0-2.4 REGRESSION: Omitted `tcWitnesses := #[]` on elaborated TC lookup
  --    REJECTED end-to-end inside `verifyStandaloneElabV1`!
  -- =========================================================================
  let tcSrc := "def defaultNat : Nat := default"
  let tcBytes := tcSrc.toUTF8
  let (tcStx, _) ← assertOk "parse tcSrc" (parseModuleBytesStrict (Sym.ofString tcSrc) defaultParserEnv)
  let tcElabEnv ← assertOk "elab tcSrc" (elabModuleSyntaxCorePure tcStx IxElabEnv.empty true)
  let (rt, _, _) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let tcLite ← assertOk "compile tcSrc" (compileClosedEnvV6 tcElabEnv (some rt))
  let some tcOutRoot := canonicalMerkleRootV6 tcLite
    | throw <| IO.userError "missing tcOutRoot"
  let inhNatTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Inhabited") #[_root_.Ix.Frontend.Level.mkZero]) (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[])
  let inhBoolTy := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Inhabited") #[_root_.Ix.Frontend.Level.mkZero]) (_root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Bool") #[])
  let inhTcRaw : Array TcBucketEntry := #[
    { key := { className := "Inhabited", priority := 1000, isDefault := false, isLocal := false, instName := "instInhabitedNat" },
      addr := a64 "sym/instInhabitedNat", typeDigest := constTypeDigestV1 inhNatTy },
    { key := { className := "Inhabited", priority := 500, isDefault := true, isLocal := false, instName := "instInhabitedBool" },
      addr := a64 "sym/instInhabitedBool", typeDigest := constTypeDigestV1 inhBoolTy }
  ]
  let (inhSortedTc, inhTcRoot) ← assertOk "buildSortedTcBucket Inhabited" (buildSortedTcBucket inhTcRaw)
  let inhManifest : ImportManifestV1 := {
    m with tcRoot := inhTcRoot, tcEntryCount := inhSortedTc.size
  }
  let inhImpAddr := inhManifest.computeImportsAddr
  let ecTc : ElabClaimV1 := {
    kind := .ixonEnv
    seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure tcBytes
    outputAddr := tcOutRoot
    importsAddr := some inhImpAddr
  }
  -- Exploit: prover omits `tcWitnesses := #[]` while module elaborates `default : Nat` (using `instInhabitedNat`):
  let omittedTcBundle : ImportBundleV1 := {
    bundle with
    manifest := inhManifest
    tcWitnesses := #[]
  }
  assertErr "P0-2.4 omitted tcWitnesses := #[] on TC lookup rejected"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab ecTc)) tcBytes (some omittedTcBundle))
  -- Positive control: supplying the contiguous-prefix witness for `instInhabitedNat` passes!
  let some inhNatIdx := inhSortedTc.findIdx? (·.key.instName == "instInhabitedNat")
    | throw <| IO.userError "missing instInhabitedNat"
  let inhNatWit ← assertOk "proveTcSelectionWitness instInhabitedNat"
    (proveTcSelectionWitness inhSortedTc inhNatIdx #[] (some inhNatTy) false)
  let witnessedTcBundle : ImportBundleV1 := {
    omittedTcBundle with
    tcWitnesses := #[inhNatWit]
  }
  let _ ← assertOk "P0-2.4 witnessed TC lookup accepted"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab ecTc)) tcBytes (some witnessedTcBundle))

  -- =========================================================================
  -- 5. P0-2.5 REGRESSIONS: Self-assuming `assumptions = some root`,
  --    `bindingAssumed = true`, unapproved `axioms = some _`, wrong `ctx.binding`,
  --    `singleConst` without `targetConstName?`, and automatic Defense 4 on
  --    `match` with `surfaceMatches := #[]` ALL REJECTED!
  -- =========================================================================
  let fltSrc := "def FermatLastTheorem : Prop := ∀ (x y z n : Nat), n = n → x = x"
  let fltBytes := fltSrc.toUTF8
  let (fltStx, _) ← assertOk "parse fltSrc" (parseModuleBytesStrict (Sym.ofString fltSrc) defaultParserEnv)
  let fltElabEnv ← assertOk "elab fltSrc" (elabModuleSyntaxCorePure fltStx IxElabEnv.empty true)
  let fltLite ← assertOk "compile fltSrc" (compileClosedEnvV6 fltElabEnv (some rt))
  let some fltRoot := canonicalMerkleRootV6 fltLite
    | throw <| IO.userError "missing fltRoot"
  let ecFltBytes := Ix.ClaimV1.ser (.elab {
    kind := .ixonEnv, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := fltRoot, importsAddr := some impAddr
  })
  -- 5a. Self-assuming `ClaimV1.checkEnv ctx root (some root)` (`A ⊢ A`) REJECTED!
  let selfAssumingClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := rtDigest, axioms := none, bindingAssumed := false }
    fltRoot (some fltRoot)
  assertErr "P0-2.5 self-assuming assumptions=some root rejected"
    (verifyPairedElabV1 ecFltBytes (Ix.ClaimV1.ser selfAssumingClaim) fltBytes (some bundle))
  -- 5b. `bindingAssumed = true` REJECTED!
  let assumedBindingClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := rtDigest, axioms := none, bindingAssumed := true }
    fltRoot none
  assertErr "P0-2.5 bindingAssumed=true rejected"
    (verifyPairedElabV1 ecFltBytes (Ix.ClaimV1.ser assumedBindingClaim) fltBytes (some bundle))
  -- 5c. Unapproved non-standard `axioms = some _` REJECTED!
  let unsoundAxiomClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := rtDigest, axioms := some (a64 "evil/axioms"), bindingAssumed := false }
    fltRoot none
  assertErr "P0-2.5 unapproved axioms=some _ rejected"
    (verifyPairedElabV1 ecFltBytes (Ix.ClaimV1.ser unsoundAxiomClaim) fltBytes (some bundle))
  -- 5d. Mismatched `ctx.binding` vs `RoleTableV6` digest REJECTED!
  let wrongBindingClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := a64 "wrong/roleTable", axioms := none, bindingAssumed := false }
    fltRoot none
  assertErr "P0-2.5 mismatched ctx.binding vs RoleTableV6 rejected"
    (verifyPairedElabV1 ecFltBytes (Ix.ClaimV1.ser wrongBindingClaim) fltBytes (some bundle))
  -- 5e. `singleConst` without explicit `targetConstName?` (silent `decls.back?` spoof) REJECTED!
  let some fltConst64 := fltLite.named.get? (Name.simple "FermatLastTheorem")
    | throw <| IO.userError "missing FermatLastTheorem addr"
  let ecSingleBytes := Ix.ClaimV1.ser (.elab {
    kind := .singleConst, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := addrV1Of64 fltConst64, importsAddr := some impAddr
  })
  assertErr "P0-2.5 singleConst without targetConstName? rejected"
    (verifyStandaloneElabV1 ecSingleBytes fltBytes (some bundle) none)
  -- 5f. Non-bypassable Defense 4: overlapping duplicate `match` arm in source REJECTED even when
  --     caller passes `surfaceMatches := #[]`!
  let badMatchSrc := "def spoofMatch (n : Nat) : Nat := match n with | Nat.zero => 0 | Nat.zero => 1 | Nat.succ k => k"
  let badMatchBytes := badMatchSrc.toUTF8
  let (badMatchStx, _) ← assertOk "parse badMatch" (parseModuleBytesStrict (Sym.ofString badMatchSrc) defaultParserEnv)
  let badMatchEnv ← assertOk "elab badMatch" (elabModuleSyntaxCorePure badMatchStx IxElabEnv.empty true)
  let badMatchAlpha ← assertOk "alpha badMatch" (alphaEnvAddrV1 badMatchEnv)
  let ecBadMatch := Ix.ClaimV1.ser (.elab {
    kind := .alphaEnv, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure badMatchBytes, outputAddr := badMatchAlpha, importsAddr := none
  })
  assertErr "P0-2.5 automatic Defense 4 rejects overlapping match even with surfaceMatches=#[]"
    (verifyStandaloneElabV1 ecBadMatch badMatchBytes none none #[])

  -- =========================================================================
  -- 6. P1-2.2 REGRESSIONS: Plane-14 `U+E0001` & Variation Selectors `U+FE0F` /
  --    `U+E0100`, comment-interleaved `set_option /-c-/ autoImplicit true`,
  --    AND `inductive` / `structure` unbound autoImplicits ALL REJECTED!
  -- =========================================================================
  -- 6a. Plane-14 Tag U+E0001 (UTF-8: 0xF3 0xA0 0x80 0x81) rejected by `Sym.validateUtf8SourceSafe`!
  let plane14TagBytes : List UInt8 := "def x".toUTF8.data.toList ++ [0xF3, 0xA0, 0x80, 0x81] ++ " : Nat := 0".toUTF8.data.toList
  assertTrue "P1-2.2 Plane-14 U+E0001 rejected by validateUtf8SourceSafe"
    (!Sym.validateUtf8SourceSafe (Sym.ofUInt8List plane14TagBytes))
  assertErr "P1-2.2 Plane-14 U+E0001 rejected by parseModuleBytesStrict"
    (parseModuleBytesStrict (Sym.ofUInt8List plane14TagBytes) defaultParserEnv)
  -- 6b. Plane-14 Supplementary Variation Selector U+E0100 (UTF-8: 0xF3 0xA0 0x84 0x80) rejected!
  let plane14VsBytes : List UInt8 := "def x".toUTF8.data.toList ++ [0xF3, 0xA0, 0x84, 0x80] ++ " : Nat := 0".toUTF8.data.toList
  assertTrue "P1-2.2 Plane-14 Variation Selector U+E0100 rejected"
    (!Sym.validateUtf8SourceSafe (Sym.ofUInt8List plane14VsBytes))
  -- 6c. BMP Variation Selector U+FE0F (UTF-8: 0xEF 0xB8 0x8F) rejected!
  let bmpVsBytes : List UInt8 := "def x".toUTF8.data.toList ++ [0xEF, 0xB8, 0x8F] ++ " : Nat := 0".toUTF8.data.toList
  assertTrue "P1-2.2 BMP Variation Selector U+FE0F rejected"
    (!Sym.validateUtf8SourceSafe (Sym.ofUInt8List bmpVsBytes))
  assertErr "P1-2.2 BMP Variation Selector U+FE0F rejected by parseModuleBytesStrict"
    (parseModuleBytesStrict (Sym.ofUInt8List bmpVsBytes) defaultParserEnv)
  -- 6d. Comment-interleaved `set_option /-c-/ autoImplicit true` rejected!
  assertErr "P1-2.2 comment-interleaved set_option autoImplicit true rejected"
    (checkNoBannedAutoImplicitOptionStrict "set_option /-bypass-/ autoImplicit true\ndef f : Nat := 0")
  assertErr "P1-2.2 line-comment set_option relaxedAutoImplicit true rejected"
    (checkNoBannedAutoImplicitOptionStrict "set_option -- bypass\n relaxedAutoImplicit true\ndef f : Nat := 0")
  -- 6e. `inductive` with unbound autoImplicit rejected!
  let indAutoSrc := "inductive BadInd (x : α) : Type where | mk : BadInd x"
  let (indAutoStx, _) ← assertOk "parse indAutoSrc" (parseModuleBytesWithEnv (Sym.ofString indAutoSrc) defaultParserEnv)
  assertErr "P1-2.2 inductive unbound autoImplicit rejected"
    (checkDefense1NoAutoImplicit indAutoSrc m indAutoStx NameSet.empty)
  let indCtorAutoSrc := "inductive BadIndCtor (α : Type) : Type where | mk (y : β) : BadIndCtor α"
  let (indCtorAutoStx, _) ← assertOk "parse indCtorAutoSrc" (parseModuleBytesWithEnv (Sym.ofString indCtorAutoSrc) defaultParserEnv)
  assertErr "P1-2.2 inductive constructor unbound autoImplicit rejected"
    (checkDefense1NoAutoImplicit indCtorAutoSrc m indCtorAutoStx NameSet.empty)
  -- 6f. `structure` with unbound autoImplicit (header OR field) rejected!
  let structAutoSrc := "structure BadStruct (x : α) where\n  val : Nat"
  let (structAutoStx, _) ← assertOk "parse structAutoSrc" (parseModuleBytesWithEnv (Sym.ofString structAutoSrc) defaultParserEnv)
  assertErr "P1-2.2 structure header unbound autoImplicit rejected"
    (checkDefense1NoAutoImplicit structAutoSrc m structAutoStx NameSet.empty)
  let structFieldAutoSrc := "structure BadStructField (α : Type) where\n  val : β"
  let (structFieldAutoStx, _) ← assertOk "parse structFieldAutoSrc" (parseModuleBytesWithEnv (Sym.ofString structFieldAutoSrc) defaultParserEnv)
  assertErr "P1-2.2 structure field unbound autoImplicit rejected"
    (checkDefense1NoAutoImplicit structFieldAutoSrc m structFieldAutoStx NameSet.empty)
  -- Positive control: well-scoped `structure` and `inductive` pass Defense 1!
  let goodStructSrc := "structure GoodPair (α : Type) where\n  fst : α\n  snd : α"
  let (goodStructStx, _) ← assertOk "parse goodStructSrc" (parseModuleBytesWithEnv (Sym.ofString goodStructSrc) defaultParserEnv)
  assertOk "P1-2.2 well-scoped structure passes Defense 1"
    (checkDefense1NoAutoImplicit goodStructSrc m goodStructStx NameSet.empty)

  -- =========================================================================
  -- 7. Fail-closed Defense 1 indexing, forged `exportsAddr` rejection on
  --    `.alphaEnv` and `.ixonEnv`, and pinned `verifyPairedElabV1Pinned` gates.
  -- =========================================================================
  -- 7a. Defense 1 fails closed when `buildModuleIndex` errors (e.g. unmatched `end`).
  let badIdxSrc := "def polyId (x : α) : α := x\nend Foo"
  let (badIdxStx, _) ← assertOk "parse badIdxSrc" (parseModuleBytesWithEnv (Sym.ofString badIdxSrc) defaultParserEnv)
  assertErr "D1 fails closed on buildModuleIndex error"
    (checkDefense1NoAutoImplicit badIdxSrc m badIdxStx NameSet.empty)

  -- 7b. Forged `exportsAddr = some _` rejected on `.alphaEnv` and `.ixonEnv` (plus `.parseOnly` / `.singleConst`).
  let fltAlpha ← assertOk "alphaEnvAddrV1 flt" (alphaEnvAddrV1 fltElabEnv)
  let validAlphaClaim : ElabClaimV1 := {
    kind := .alphaEnv, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := fltAlpha
    importsAddr := some impAddr, exportsAddr := none
  }
  let _ ← assertOk "alphaEnv with exportsAddr = none accepted"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab validAlphaClaim)) fltBytes (some bundle))
  let forgedAlphaExportsClaim : ElabClaimV1 := {
    validAlphaClaim with exportsAddr := some (a64 "forged/alpha/exports")
  }
  assertErr "forged exportsAddr on .alphaEnv rejected"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab forgedAlphaExportsClaim)) fltBytes (some bundle))

  let forgedIxonExportsClaim : ElabClaimV1 := {
    kind := .ixonEnv, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := fltRoot
    importsAddr := some impAddr, exportsAddr := some (a64 "forged/ixon/exports")
  }
  assertErr "forged exportsAddr on .ixonEnv rejected"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab forgedIxonExportsClaim)) fltBytes (some bundle))

  let forgedParseExportsClaim : ElabClaimV1 := {
    kind := .parseOnly, seedPrelude := false
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := syntaxAddrV1 fltStx
    importsAddr := none, exportsAddr := some (a64 "forged/parse/exports")
  }
  assertErr "forged exportsAddr on .parseOnly rejected"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab forgedParseExportsClaim)) fltBytes none)

  let forgedSingleExportsClaim : ElabClaimV1 := {
    kind := .singleConst, seedPrelude := true
    sourceAddr := AddressV1.b2m16Pure fltBytes, outputAddr := addrV1Of64 fltConst64
    importsAddr := some impAddr, exportsAddr := some (a64 "forged/single/exports")
  }
  assertErr "forged exportsAddr on .singleConst rejected"
    (verifyStandaloneElabV1 (Ix.ClaimV1.ser (.elab forgedSingleExportsClaim)) fltBytes
      (some bundle) (some (Name.simple "FermatLastTheorem")))

  -- 7c. Strict pinned `verifyPairedElabV1Pinned` positive & negative controls,
  --     plus rejection of unpinned `importsAddr = none` paired verification.
  let pinnedSpec := a64 "spec/v6"
  let validPairedTarget : ClaimV1 := .checkEnv
    { spec := pinnedSpec, binding := rtDigest, axioms := none, bindingAssumed := false, literalClass := false }
    fltRoot none
  let pinnedLink ← assertOk "verifyPairedElabV1Pinned with importsAddr=some accepted"
    (verifyPairedElabV1Pinned ecFltBytes (Ix.ClaimV1.ser validPairedTarget) fltBytes
      pinnedSpec rtDigest (some bundle))
  assertTrue "verifyPairedElabV1Pinned linkedAddr matches fltRoot" (pinnedLink.linkedAddr == fltRoot)
  assertErr "verifyPairedElabV1Pinned wrong expectedSpec rejected"
    (verifyPairedElabV1Pinned ecFltBytes (Ix.ClaimV1.ser validPairedTarget) fltBytes
      (a64 "spec/wrong") rtDigest (some bundle))
  assertErr "verifyPairedElabV1Pinned wrong expectedBinding rejected"
    (verifyPairedElabV1Pinned ecFltBytes (Ix.ClaimV1.ser validPairedTarget) fltBytes
      pinnedSpec (a64 "binding/wrong") (some bundle))

  let noImpTarget : ClaimV1 := .checkEnv
    { spec := pinnedSpec, binding := rtDigest, axioms := none, bindingAssumed := false, literalClass := false }
    simpleRoot none
  let ecNoImpBytes := Ix.ClaimV1.ser (.elab ecNoImports)
  assertErr "verifyPairedElabV1 rejects importsAddr=none with unpinned spec & binding"
    (verifyPairedElabV1 ecNoImpBytes (Ix.ClaimV1.ser noImpTarget) simpleBytes none)
  assertErr "verifyPairedElabV1 rejects importsAddr=none with only expectedBinding? set"
    (verifyPairedElabV1 ecNoImpBytes (Ix.ClaimV1.ser noImpTarget) simpleBytes none none #[] [] none (some rtDigest) none)
  assertErr "verifyPairedElabV1 rejects importsAddr=none with only expectedSpec? set"
    (verifyPairedElabV1 ecNoImpBytes (Ix.ClaimV1.ser noImpTarget) simpleBytes none none #[] [] none none (some pinnedSpec))
  let pinnedNoImp ← assertOk "verifyPairedElabV1Pinned accepts importsAddr=none when both spec and binding are pinned"
    (verifyPairedElabV1Pinned ecNoImpBytes (Ix.ClaimV1.ser noImpTarget) simpleBytes
      pinnedSpec rtDigest none)
  assertTrue "verifyPairedElabV1Pinned (no imports) linkedAddr matches simpleRoot"
    (pinnedNoImp.linkedAddr == simpleRoot)
  let _ := rtBytes

def runAll : IO Unit := do
  testImportManifestAndNonMembership
  testIxonLiteV6ParityAndFeatures
  testAll5PollackDefensesNegativeControls
  testVerifyElabV1R24AndR26
  testCarbonAuditExploitRegressions
  IO.println "OK Tests.Ix.ElabPollackTests: all positive, importsAddr, IxonLiteV6, R24/R26, 5 Pollack defenses, and Carbon P0-2.3/P0-2.4/P0-2.5/P1-2.2 exploit regressions passed"

end Tests.Ix.ElabPollackTests

#print axioms Ix.ClaimV1.ElabClaimV1.ser_base_size
#print axioms Ix.ClaimV1.ElabClaimV1.commitV1_size
#print axioms Ix.Frontend.Sym.validateUtf8SourceSafe_isValidUTF8
#print axioms Ix.Frontend.ImportManifest.leafIndexOfPath_lt_pow
#print axioms Ix.Frontend.ImportManifest.verifySymNonMembership_between_rejects_eq_lo
#print axioms Ix.Frontend.ImportManifest.verifySymNonMembership_between_rejects_eq_hi
#print axioms Ix.Frontend.ImportManifest.verifyTcSelectionWitness_rejects_empty_prefix_without_boundary
#print axioms Ix.Frontend.Circuit.IxonLiteV6.checkAdviceCanonUniv_eval
