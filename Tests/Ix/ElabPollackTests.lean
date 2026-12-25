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
    and TC/coercion buckets. -/
private def mkTestImportBundle : IO (ImportBundleV1 × Array ImportSymEntry × Array TcBucketEntry) := do
  let (_, rtBytes, rtDigest) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let rawSyms : Array ImportSymEntry := #[
    { fullName := "Eq", addr := a64 "sym/Eq", kind := .induct, lvlParamCount := 1, typeDigest := a64 "ty/Eq" },
    { fullName := "Nat", addr := a64 "sym/Nat", kind := .induct, lvlParamCount := 0, typeDigest := a64 "ty/Nat" },
    { fullName := "Nat.add", addr := a64 "sym/Nat.add", kind := .defn, lvlParamCount := 0, typeDigest := a64 "ty/Nat.add" },
    { fullName := "Nat.pow", addr := a64 "sym/Nat.pow", kind := .defn, lvlParamCount := 0, typeDigest := a64 "ty/Nat.pow" },
    { fullName := "instAddNat", addr := a64 "sym/instAddNat", kind := .defn, lvlParamCount := 0,
      typeDigest := a64 "ty/instAddNat", attrs := { isInstance := true, tcPriority := 1000 } }
  ]
  let (sortedSyms, dirRoot) ← assertOk "buildSortedDir" (buildSortedDir rawSyms)
  let rawTc : Array TcBucketEntry := #[
    { key := { className := "Add", priority := 1000, isDefault := false, isLocal := true, instName := "instAddNat" },
      addr := a64 "sym/instAddNat", typeDigest := a64 "ty/instAddNat" },
    { key := { className := "Add", priority := 500, isDefault := true, isLocal := false, instName := "instAddDefault" },
      addr := a64 "sym/instAddDefault", typeDigest := a64 "ty/instAddDefault" },
    { key := { className := "Coe", priority := 900, isDefault := false, isLocal := false, instName := "instCoeNatInt" },
      addr := a64 "sym/instCoeNatInt", typeDigest := a64 "ty/instCoeNatInt" }
  ]
  let (sortedTc, tcRoot) ← assertOk "buildSortedTcBucket" (buildSortedTcBucket rawTc)
  let penv : LayeredParserEnv := {
    globalEnv := defaultParserEnv
    scopedEnv := { tokens := Trie.empty, keywords := Trie.empty }
    localEnv := { tokens := Trie.empty, keywords := Trie.empty }
    entries := [
      { layer := .globalLayer, symbol := s% "+", kind := .operator .infixl 65 },
      { layer := .scopedLayer, symbol := s% "^", kind := .operator .infixr 80 },
      { layer := .localLayer,  symbol := s% "==", kind := .operator .infixn 50 }
    ]
  }
  let penvRoot := authParserEnvDigest penv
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
  let mut incs : Array (ImportSymEntry × MerklePathV1) := #[]
  for i in [0:sortedSyms.size] do
    let some p := orderedMerkleProofV1 leaves i
      | throw <| IO.userError "failed building inclusion proof"
    incs := incs.push (sortedSyms[i]!, p)
  -- Build a valid TC selection witness for `instAddDefault` excluding higher-priority `instAddNat`?
  -- Here `instAddNat` IS present, so selecting `instAddNat` (highest priority) excludes `priority=2000` (absent!).
  let tcLeaves := sortedTc.map tcEntryLeafDigest
  let some chosenIdx := sortedTc.findIdx? (·.key.instName == "instAddNat")
    | throw <| IO.userError "missing instAddNat"
  let some chosenPath := orderedMerkleProofV1 tcLeaves chosenIdx
    | throw <| IO.userError "missing chosenPath"
  let absentHigherKey : TcBucketKey :=
    { className := "Add", priority := 2000, isDefault := false, isLocal := true, instName := "instAddSuper" }
  let some absentNmProof := proveTcNonMembership sortedTc absentHigherKey
    | throw <| IO.userError "missing non-membership proof for absentHigherKey"
  let tcWit : TcSelectionWitness := {
    chosen := sortedTc[chosenIdx]!
    chosenPath
    excludedHigher := #[(absentHigherKey, absentNmProof)]
    isCoercion := false
  }
  let bundle : ImportBundleV1 := {
    manifest
    parserEnv := penv
    roleTableBytes := rtBytes
    tcWitnesses := #[tcWit]
    knownNames := NameSet.empty
    baseEnv := IxElabEnv.empty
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
  let spoofedPenv : LayeredParserEnv := {
    bundle.parserEnv with
    entries := bundle.parserEnv.entries ++ [{ layer := .localLayer, symbol := s% "++", kind := .operator .infixr 99 }]
  }
  assertErr "D2 spoofed IxParserEnv rejected"
    (verifyAuthParserEnv spoofedPenv m.parserEnvRoot)

  -- Defense 3: bogus/shadowed TC instance or coercion witness!
  let tcLeaves := sortedTc.map tcEntryLeafDigest
  let some defIdx := sortedTc.findIdx? (·.key.instName == "instAddDefault")
    | throw <| IO.userError "missing instAddDefault"
  let some defPath := orderedMerkleProofV1 tcLeaves defIdx
    | throw <| IO.userError "missing defPath"
  -- Prover tries to claim `instAddNat` (which EXISTS at higher priority 1000!) is absent while picking `instAddDefault` (500):
  let spoofWit : TcSelectionWitness := {
    chosen := sortedTc[defIdx]!
    chosenPath := defPath
    excludedHigher := #[(sortedTc[0]!.key, .empty)]
    isCoercion := false
  }
  assertErr "D3 bogus non-membership for existing higher-priority TC rejected"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount spoofWit)
  -- Prover tries to exclude a lower-priority key as if it were higher:
  let fakeOrderWit : TcSelectionWitness := {
    chosen := sortedTc[0]!
    chosenPath := (orderedMerkleProofV1 tcLeaves 0).getD #[]
    excludedHigher := #[(sortedTc[defIdx]!.key, .empty)]
    isCoercion := true
  }
  assertErr "D3 non-preceding excluded key rejected"
    (verifyTcSelectionWitness m.tcRoot m.tcEntryCount fakeOrderWit)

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

  -- R26 paired `ElabClaimV1` linked against `ClaimV1.checkEnv`.
  let checkEnvClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := a64 "bind/v6", axioms := none }
    rootAddr none
  let paired ← assertOk "R26 verifyPairedElabV1 (ixonEnv <-> checkEnv)"
    (verifyPairedElabV1 ecEnvBytes (Ix.ClaimV1.ser checkEnvClaim) srcBytes (some bundle))
  assertTrue "R26 linked addr matches root" (paired.linkedAddr == rootAddr)

  -- R26 negative: mismatched checkEnv root rejected!
  let badCheckEnv : ClaimV1 := .checkEnv
    { spec := a64 "spec/v6", binding := a64 "bind/v6", axioms := none }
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
    { spec := a64 "spec/v6", binding := a64 "bind/v6", axioms := none }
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

def runAll : IO Unit := do
  testImportManifestAndNonMembership
  testIxonLiteV6ParityAndFeatures
  testAll5PollackDefensesNegativeControls
  testVerifyElabV1R24AndR26
  IO.println "OK Tests.Ix.ElabPollackTests: all positive, importsAddr, IxonLiteV6, R24/R26, and 5 Pollack defenses passed"

end Tests.Ix.ElabPollackTests

#print axioms Ix.ClaimV1.ElabClaimV1.ser_base_size
#print axioms Ix.ClaimV1.ElabClaimV1.commitV1_size
#print axioms Ix.Frontend.Sym.validateUtf8SourceSafe_isValidUTF8
#print axioms Ix.Frontend.ImportManifest.leafIndexOfPath_lt_pow
#print axioms Ix.Frontend.ImportManifest.verifySymNonMembership_between_rejects_eq_lo
#print axioms Ix.Frontend.ImportManifest.verifySymNonMembership_between_rejects_eq_hi
#print axioms Ix.Frontend.Circuit.IxonLiteV6.checkAdviceCanonUniv_eval
