import IxCC.Nat.Bootstrap
import IxCC.Recheck.Produce
import IxCCGrounding.LetTyped
import IxCCGrounding.Direct.Check
import IxCCGrounding.GradedHead
import IxCCTests.Grounding.Words

/-! Live grounding and execution test for the frozen `NatLib` grounding fixture
(`fixtures/natlib/natlib-ground.ixe`), exercising `IxCC.Nat.Bootstrap`, `Array`, and `LimbOps`:

1. **Ingress + `Src.Table.build` + `validate` + `annotation`**: verifies that
   `AutoHints.discoverWithLimbs` discovers and `Table.build` accepts all 7 `Resolve.array` entries
   (`emptyWithCapacity`, `size`, `push`, `pop`, `setIfInBounds`, `getD`, `set`) and all 5
   `Resolve.limb` entries (`clz64`, `mulWide64`, `divWide64`, `addCarry64`, `subBorrow64`).
2. **Ground check (`groundCheckNatLibL`)**: checks every conjunct of `checkPartsNatLibL`
   (including `wordOnly`, `array`, `limb`, `listCtors`, `letTyped`) plus `punitSortB`, `noCanonAB`,
   `litDefsB`, `strBasisB`, `headRegimeSBL`, `instCheckB`, and `natLibOkB` on `selEnv`.
3. **`NatLibBridge` & `LimbWord` decidable checks**: checks `falseBasisB`, `boolBasisB`,
   `boolTrueNeFalseB`, `natBeqStoredB`, `boolToNatB`, `condNatB`, `log2StoredB`, `prodBasisB`,
   `limbStmtB` × 5, `listBasisB`, `arrayBasisB`, `listCanonB`, `listOpsStoredB`, and
   `arrayStmtOkB` × 7.
4. **Live `IxCC.Src.run` with F6a + F6l firing**: executes `limbSmoke` on a multi-limb
   `Array UInt64` input via `mkLimbArrayVal?` / `readLimbArrayVal?` and checks exact agreement.
5. **Planted negative controls (6)**: mutating `array_push_eqn`, `array_set_eqn`, `mulWide64_eqn`,
   `divWide64`'s proof binder type, `list_id_eq`, and `list_concat_cons` each causes its targeted
   decidable check to flip to `false`. -/

namespace IxCCTests.Grounding.NatLib

open IxCC IxCC.Src IxCC.Grounding IxCC.NatLib.Bootstrap
open Ix.Kernel (ConstantInfo)
open IxCCTests.Src (Assert expect)

def ixePath : String := "fixtures/natlib/natlib-ground.ixe"

def natLibRoots : List String :=
  [ "IxCC.NatLib.Bootstrap.limbSmoke" ]

def opSeeds : List String :=
  [ "Array.emptyWithCapacity"
  , "Array.size"
  , "Array.push"
  , "Array.pop"
  , "Array.setIfInBounds"
  , "Array.getD"
  , "Array.set"
  , "IxCC.NatLib.clz64"
  , "IxCC.NatLib.mulWide64"
  , "IxCC.NatLib.divWide64"
  , "IxCC.NatLib.addCarry64"
  , "IxCC.NatLib.subBorrow64" ]

def auxSeeds : List String :=
  [ "IxCC.NatLib.Bootstrap.boolToNat_false"
  , "IxCC.NatLib.Bootstrap.boolToNat_true"
  , "IxCC.NatLib.Bootstrap.condNat_true"
  , "IxCC.NatLib.Bootstrap.condNat_false"
  , "IxCC.NatLib.Bootstrap.natLog2_eqn"
  , "IxCC.NatLib.Bootstrap.bool_true_ne_false"
  , "IxCC.NatLib.Bootstrap.list_id_eq"
  , "IxCC.NatLib.Bootstrap.list_length_nil"
  , "IxCC.NatLib.Bootstrap.list_length_cons"
  , "IxCC.NatLib.Bootstrap.list_concat_nil"
  , "IxCC.NatLib.Bootstrap.list_concat_cons"
  , "IxCC.NatLib.Bootstrap.list_dropLast_nil"
  , "IxCC.NatLib.Bootstrap.list_dropLast_single"
  , "IxCC.NatLib.Bootstrap.list_dropLast_cons2"
  , "IxCC.NatLib.Bootstrap.list_set_nil"
  , "IxCC.NatLib.Bootstrap.list_set_zero"
  , "IxCC.NatLib.Bootstrap.list_set_succ"
  , "IxCC.NatLib.Bootstrap.list_getD_nil"
  , "IxCC.NatLib.Bootstrap.list_getD_zero"
  , "IxCC.NatLib.Bootstrap.list_getD_succ"
  , "IxCC.NatLib.Bootstrap.clz64_eqn"
  , "IxCC.NatLib.Bootstrap.mulWide64_eqn"
  , "IxCC.NatLib.Bootstrap.divWide64_eqn"
  , "IxCC.NatLib.Bootstrap.addCarry64_eqn"
  , "IxCC.NatLib.Bootstrap.subBorrow64_eqn"
  , "IxCC.NatLib.Bootstrap.array_emptyWithCapacity_eqn"
  , "IxCC.NatLib.Bootstrap.array_size_eqn"
  , "IxCC.NatLib.Bootstrap.array_push_eqn"
  , "IxCC.NatLib.Bootstrap.array_pop_eqn"
  , "IxCC.NatLib.Bootstrap.array_setIfInBounds_eqn"
  , "IxCC.NatLib.Bootstrap.array_getD_eqn"
  , "IxCC.NatLib.Bootstrap.array_set_eqn"
  , "String"
  , "String.ofList"
  , "List.rec"
  , "Prod"
  , "Prod.mk"
  , "Array"
  , "Array.mk"
  , "Array.toList"
  , "List.nil"
  , "List.cons"
  , "List.length"
  , "List.concat"
  , "List.dropLast"
  , "List.set"
  , "List.getD"
  , "Nat.log2"
  , "Bool.toNat"
  , "cond"
  , "UInt64.toNat" ]

def allRootNames : List String := natLibRoots ++ opSeeds ++ auxSeeds

private def addrNatOf (namedMap : Std.HashMap String String) (nm : String) : IO Nat := do
  let some hex := namedMap[nm]? | throw (IO.userError s!"natlib: missing name {nm} in .ixe")
  let some a := hexToAddr? hex | throw (IO.userError s!"natlib: bad hex for {nm}: {hex}")
  pure (Pinned.addrNat a)

private def buildLimbPins (namedMap : Std.HashMap String String) : IO Pinned.LimbPins := do
  let ops ← LimbOp.all.mapM fun op => do
    pure (op, ← addrNatOf namedMap op.leanName)
  pure
    { ops
    , prodType := some (← addrNatOf namedMap "Prod")
    , prodMk := some (← addrNatOf namedMap "Prod.mk")
    , natLog2 := some (← addrNatOf namedMap "Nat.log2")
    , boolToNat := some (← addrNatOf namedMap "Bool.toNat")
    , cond := some (← addrNatOf namedMap "cond") }

private def reachClosure (src : Program) (seeds : List CId) : List CId := Id.run do
  let mut sl : List CId := []
  for s in seeds do
    if !sl.contains s then sl := sl ++ [s]
  let mut todo : List CId := sl
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    for t in runTerms src c do
      for d in constsOf t do
        if !sl.contains d then
          sl := sl ++ [d]
          todo := todo ++ [d]
  return sl

def run : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    let bytes ← IO.FS.readBinFile ixePath
    let namedMap ← IO.ofExcept (extractNamedMap bytes)
    let limbPins ← buildLimbPins namedMap
    let env0 ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes)
    let allRoots ← allRootNames.toArray.mapM fun nm => do
      let some hex := namedMap[nm]? | throw (IO.userError s!"natlib: missing name {nm} in .ixe")
      let some a := hexToAddr? hex | throw (IO.userError s!"natlib: bad hex for {nm}: {hex}")
      pure (a, some nm)
    let accepted ← match Src.KernelFront.accept env0 with
      | .ok accepted => pure accepted
      | .error e => throw (IO.userError s!"natlib: kernel: {e.render}")
    let pins := Src.KernelFront.pinsOfTable accepted.table
    let sidecar : Src.Hints :=
      { roots := allRoots, proposals := Src.AutoHints.discoverWithLimbs env0 pins limbPins }
    let k ← match Recheck.ingressHints bytes sidecar natLibRoots with
      | .ok k => pure k
      | .error e => throw (IO.userError s!"natlib: ingress: {e.render}")
    let P := k.program
    let idx := Src.Table.addrIndex P
    let findC (nm : String) : IO CId := do
      let some hex := namedMap[nm]? | throw (IO.userError s!"natlib: missing name {nm}")
      let some addr := hexToAddr? hex | throw (IO.userError s!"natlib: bad hex {hex}")
      let some c := idx.get? addr | throw (IO.userError s!"natlib: missing CId for {nm}")
      pure c
    let findK (nm : String) : IO KKey := do
      let c ← findC nm
      let some key := k.kernel.rd.key? c | throw (IO.userError s!"natlib: missing KKey for {nm}")
      pure key

    let cfg0 : Recheck.Config := { names := natLibRoots }
    let cfg0 := cfg0.forInput k
    let tblCfg : Src.Table.Config := { cfg0.table with limbPins, arrayHints := true }
    let (table, diags, stats) := Src.Table.build tblCfg P k.hints.proposals
    if stats.arrayAccepted.size != 7 || stats.limbAccepted.size != 5 then
      for d in diags do
        IO.eprintln s!"  diag [{d.name.getD ""}]: {d.message}"
    expect a (stats.arrayAccepted.size == 7)
      s!"natlib: expected 7 array entries accepted, got {stats.arrayAccepted.size} (limb={stats.limbAccepted.size}, diags={diags.size})"
    expect a (stats.limbAccepted.size == 5)
      s!"natlib: expected 5 limb entries accepted, got {stats.limbAccepted.size}"
    let p0 := { P with table }
    match Src.Table.validate tblCfg p0 with
    | .ok () => expect a true "natlib: Table.validate ok"
    | .error e => throw (IO.userError s!"natlib: Table.validate failed: {e}")

    let ann ← IO.ofExcept (k.kernel.annotateChecked p0)
    let (src, _) ← match Src.Recheck.annotation p0 ann with
      | .ok r => pure r
      | .error (.install m) => throw (IO.userError s!"natlib: annotation install: {m}")
      | .error (.relevance errs) =>
        throw (IO.userError s!"natlib: annotation relevance ({errs.size}): {(errs[0]?.map (·.render p0)).getD ""}")
      | .error (.table m) => throw (IO.userError s!"natlib: annotation table: {m}")

    let env := k.kernel.acc.env
    let κ : CId → KKey := fun c => (k.kernel.rd.key? c).getD Ix.Kernel.natName
    let lpsOf : CId → List Nat := fun c =>
      match env.find? (κ c) with
      | some ci => ci.toConstantVal.levelParams
      | none => []

    let arrAux : ArrayAuxKeys :=
      { ak := { array := ← findK "Array", arrayMk := ← findK "Array.mk",
                toList := ← findK "Array.toList", lvlParam := 0 }
      , lc := { listRec := ← findK "List.rec",
                listIdEq := ← findK "IxCC.NatLib.Bootstrap.list_id_eq" }
      , lo := { kLength := ← findK "List.length", kConcat := ← findK "List.concat",
                kDropLast := ← findK "List.dropLast", kSet := ← findK "List.set",
                kGetD := ← findK "List.getD",
                thmLengthNil := ← findK "IxCC.NatLib.Bootstrap.list_length_nil",
                thmLengthCons := ← findK "IxCC.NatLib.Bootstrap.list_length_cons",
                thmConcatNil := ← findK "IxCC.NatLib.Bootstrap.list_concat_nil",
                thmConcatCons := ← findK "IxCC.NatLib.Bootstrap.list_concat_cons",
                thmDropLastNil := ← findK "IxCC.NatLib.Bootstrap.list_dropLast_nil",
                thmDropLastSingle := ← findK "IxCC.NatLib.Bootstrap.list_dropLast_single",
                thmDropLastCons2 := ← findK "IxCC.NatLib.Bootstrap.list_dropLast_cons2",
                thmSetNil := ← findK "IxCC.NatLib.Bootstrap.list_set_nil",
                thmSetZero := ← findK "IxCC.NatLib.Bootstrap.list_set_zero",
                thmSetSucc := ← findK "IxCC.NatLib.Bootstrap.list_set_succ",
                thmGetDNil := ← findK "IxCC.NatLib.Bootstrap.list_getD_nil",
                thmGetDZero := ← findK "IxCC.NatLib.Bootstrap.list_getD_zero",
                thmGetDSucc := ← findK "IxCC.NatLib.Bootstrap.list_getD_succ" } }
    let limbAux : LimbAuxKeys :=
      { lk := { prodTy := ← findK "Prod", prodMk := ← findK "Prod.mk",
                natLog2 := ← findK "Nat.log2", boolToNat := ← findK "Bool.toNat",
                cond := ← findK "cond" }
      , kB2N_F := ← findK "IxCC.NatLib.Bootstrap.boolToNat_false"
      , kB2N_T := ← findK "IxCC.NatLib.Bootstrap.boolToNat_true"
      , kCond_T := ← findK "IxCC.NatLib.Bootstrap.condNat_true"
      , kCond_F := ← findK "IxCC.NatLib.Bootstrap.condNat_false"
      , kLog2Thm := ← findK "IxCC.NatLib.Bootstrap.natLog2_eqn" }
    let some tk64 := towKeys? src κ .w64 | throw (IO.userError "natlib: missing w64 towKeys")

    -- 1. Check NatLibBridge & LimbWord decidable checks on `env`
    let kNe ← findK "IxCC.NatLib.Bootstrap.bool_true_ne_false"
    expect a (falseBasisB env) "natlib: falseBasisB"
    expect a (boolBasisB env) "natlib: boolBasisB"
    expect a (boolTrueNeFalseB env kNe) "natlib: boolTrueNeFalseB"
    expect a (natBeqStoredB env) "natlib: natBeqStoredB"
    expect a (boolToNatB env limbAux.lk.boolToNat limbAux.kB2N_F limbAux.kB2N_T) "natlib: boolToNatB"
    expect a (condNatB env limbAux.lk.cond limbAux.kCond_T limbAux.kCond_F) "natlib: condNatB"
    expect a (log2StoredB env limbAux.lk limbAux.kLog2Thm) "natlib: log2StoredB"
    expect a (prodBasisB env limbAux.lk) "natlib: prodBasisB"
    expect a (listBasisB env) "natlib: listBasisB"
    expect a (arrayBasisB env arrAux.ak) "natlib: arrayBasisB"
    expect a (listCanonB env arrAux.lc) "natlib: listCanonB"
    expect a (listOpsStoredB env arrAux.lo) "natlib: listOpsStoredB"
    for (op, defNm, thmNm) in [
        (ArrayOp.emptyWithCapacity, "Array.emptyWithCapacity", "IxCC.NatLib.Bootstrap.array_emptyWithCapacity_eqn"),
        (ArrayOp.size, "Array.size", "IxCC.NatLib.Bootstrap.array_size_eqn"),
        (ArrayOp.push, "Array.push", "IxCC.NatLib.Bootstrap.array_push_eqn"),
        (ArrayOp.pop, "Array.pop", "IxCC.NatLib.Bootstrap.array_pop_eqn"),
        (ArrayOp.setIfInBounds, "Array.setIfInBounds", "IxCC.NatLib.Bootstrap.array_setIfInBounds_eqn"),
        (ArrayOp.getD, "Array.getD", "IxCC.NatLib.Bootstrap.array_getD_eqn"),
        (ArrayOp.set, "Array.set", "IxCC.NatLib.Bootstrap.array_set_eqn")] do
      expect a (arrayStmtOkB env arrAux.ak arrAux.lo (← findK defNm) (← findK thmNm) op)
        s!"natlib: arrayStmtOkB {defNm}"
    for (op, defNm, thmNm) in [
        (LimbOp.clz64, "IxCC.NatLib.clz64", "IxCC.NatLib.Bootstrap.clz64_eqn"),
        (LimbOp.mulWide64, "IxCC.NatLib.mulWide64", "IxCC.NatLib.Bootstrap.mulWide64_eqn"),
        (LimbOp.divWide64, "IxCC.NatLib.divWide64", "IxCC.NatLib.Bootstrap.divWide64_eqn"),
        (LimbOp.addCarry64, "IxCC.NatLib.addCarry64", "IxCC.NatLib.Bootstrap.addCarry64_eqn"),
        (LimbOp.subBorrow64, "IxCC.NatLib.subBorrow64", "IxCC.NatLib.Bootstrap.subBorrow64_eqn")] do
      expect a (limbStmtB env tk64 limbAux.lk (← findK defNm) (← findK thmNm) op)
        s!"natlib: limbStmtB {defNm}"

    -- 2. Check `groundCheckNatLibL` + `noCanonAB` + `litDefsB` + `strBasisB` + `headRegimeSBL` +
    -- `instCheckB` + `natLibOkB` on `limbSmoke`
    let basePins : List CId :=
      ([src.known.boolTrue, src.known.boolFalse, src.known.arrayMk, src.known.listNil,
        src.known.listCons, src.known.prodMk, src.known.uint64, src.known.bool,
        src.known.bitVecOfFin, src.known.finMk, src.wordCtor? .w64].filterMap id) ++
      (src.known.wordCtors.map (·.2))
    let extraInst : List (CId × Levels) :=
      ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).map (·, [0]) ++
      ([src.known.prodMk].filterMap id).map (·, [0, 0])
    let rtSmoke ← findC "IxCC.NatLib.Bootstrap.limbSmoke"
    let slSmoke := reachClosure src (rtSmoke :: basePins)
    let envSmoke := selEnv src env κ slSmoke
    let parts := checkPartsNatLibL src envSmoke κ lpsOf ann slSmoke arrAux limbAux
    let failing := parts.filterMap fun (n, b) => if b then none else some n
    let pu := slSmoke.all (punitSortB src envSmoke κ)
    let nc := noCanonAB src envSmoke κ slSmoke
    let ld := litDefsB envSmoke
    let sb := strBasisB envSmoke
    let hr := headRegimeSBL src envSmoke κ lpsOf ann slSmoke
    let (ic, bok) := match instWalk src [rtSmoke] 1000000 with
      | none => (false, false)
      | some inst0 =>
        let inst := extraInst.foldl (fun (acc : List (CId × Levels)) x =>
          if acc.contains x then acc else acc ++ [x]) inst0
        (instCheckB src envSmoke κ lpsOf [rtSmoke] inst, natLibOkB src ann inst)
    expect a (failing.isEmpty && pu && nc && ld && sb && hr && ic && bok)
      s!"natlib: root limbSmoke failed: failing={failing} pu={pu} nc={nc} ld={ld} sb={sb} hr={hr} inst={ic} bok={bok}"

    -- 3. Live `IxCC.Src.run` on multi-limb input exercising F6a + F6l firing
    let cU64 ← findC "UInt64"
    let xs : Array UInt64 := #[0x123456789ABCDEF0, 0xFEDCBA9876543211, 3]
    let expected := IxCC.NatLib.Bootstrap.limbSmoke xs
    let some va := mkLimbArrayVal? src cU64 xs | throw (IO.userError "natlib: mkLimbArrayVal? xs failed")
    match IxCC.Src.run src 500000 rtSmoke [va] with
    | .ok vr =>
      match readLimbArrayVal? src vr with
      | some zs =>
        expect a (zs == expected)
          s!"natlib Src.run limbSmoke: got {zs}, expected {expected}"
      | none => throw (IO.userError "natlib Src.run limbSmoke: readLimbArrayVal? returned none")
    | .timeout => throw (IO.userError "natlib Src.run limbSmoke: timeout")
    | .stuck => throw (IO.userError "natlib Src.run limbSmoke: stuck")
    | .trap => throw (IO.userError "natlib Src.run limbSmoke: trap")
    | .resource r => throw (IO.userError s!"natlib Src.run limbSmoke: resource {reprStr r}")

    -- 4. Planted negative controls (6)
    -- Plant 1: swap sides of array_push_eqn -> array conjunct alone flips
    let kPushEqn ← findK "IxCC.NatLib.Bootstrap.array_push_eqn"
    let envP1 := Words.mapType envSmoke kPushEqn Words.swapEq
    let failP1 := (checkPartsNatLibL src envP1 κ lpsOf ann slSmoke arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP1 == ["array"]) s!"natlib plant 1 (array_push_eqn): expected [array], got {failP1}"

    -- Plant 2: swap sides of array_set_eqn -> arrayStmtOkB .set flips
    let kSet ← findK "Array.set"
    let kSetEqn ← findK "IxCC.NatLib.Bootstrap.array_set_eqn"
    let envP2 := Words.mapType env kSetEqn Words.swapEq
    expect a (!arrayStmtOkB envP2 arrAux.ak arrAux.lo kSet kSetEqn .set)
      "natlib plant 2 (array_set_eqn): expected arrayStmtOkB .set = false"

    -- Plant 3: swap sides of mulWide64_eqn -> limb conjunct alone flips
    let kMulW ← findK "IxCC.NatLib.Bootstrap.mulWide64_eqn"
    let envP3 := Words.mapType envSmoke kMulW Words.swapEq
    let failP3 := (checkPartsNatLibL src envP3 κ lpsOf ann slSmoke arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP3 == ["limb"]) s!"natlib plant 3 (mulWide64_eqn): expected [limb], got {failP3}"

    -- Plant 4: corrupt divWide64 4th (proof) binder domain -> limb conjunct alone flips
    let kDivW ← findK "IxCC.NatLib.divWide64"
    let corrupt4th : KExpr → KExpr
      | .forallE A (.forallE B (.forallE C (.forallE _ R m4) m3) m2) m1 =>
        .forallE A (.forallE B (.forallE C (.forallE (.sort .zero) R m4) m3) m2) m1
      | e => e
    let envP4 := Words.mapType envSmoke kDivW corrupt4th
    let failP4 := (checkPartsNatLibL src envP4 κ lpsOf ann slSmoke arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP4 == ["limb"]) s!"natlib plant 4 (divWide64 proof binder): expected [limb], got {failP4}"

    -- Plant 5: corrupt list_id_eq -> array conjunct alone flips
    let kListId ← findK "IxCC.NatLib.Bootstrap.list_id_eq"
    let envP5 := Words.mapType envSmoke kListId Words.swapEq
    let failP5 := (checkPartsNatLibL src envP5 κ lpsOf ann slSmoke arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP5 == ["array"]) s!"natlib plant 5 (list_id_eq): expected [array], got {failP5}"

    -- Plant 6: corrupt list_concat_cons -> array conjunct alone flips
    let kConcatCons ← findK "IxCC.NatLib.Bootstrap.list_concat_cons"
    let envP6 := Words.mapType envSmoke kConcatCons Words.swapEq
    let failP6 := (checkPartsNatLibL src envP6 κ lpsOf ann slSmoke arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP6 == ["array"]) s!"natlib plant 6 (list_concat_cons): expected [array], got {failP6}"

    IO.println "natlib: F6a/F6l grounding verified on limbSmoke + live multi-limb Src.run + 6 planted controls"
    IO.println s!"tests-grounding (natlib): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (natlib): {error}"
    return false

end IxCCTests.Grounding.NatLib
