import IxCC.BigNat.Bootstrap
import IxCC.BigNat.Entry
import IxCC.Recheck.Produce
import IxCCGrounding.BigNatRoot
import IxCCGrounding.Direct.Check
import IxCCGrounding.GradedHead
import IxCCTests.Grounding.Words

/-! # `tests-grounding`: BigNat F6a (`Array`) + F6l (`LimbOps`) grounding suite

Exercises the complete Layer-1 × Layer-3 grounding stack (`ArrayFire`, `LimbFire`, `BigNatBridge`,
`LimbWord`, `BigNatRoot`) on the frozen pure-Lean `IxCC.BigNat` + `IxCC.BigNat.Entry` closure
(`fixtures/bignat/bignat-ground.ixe` + `fixtures/bignat/bignat-ground.equations.json`), retiring
the `bignat-layer3-src-array-fire` assumption:

1. **Ingress + Table admission**: `Recheck.ingress` reads all 7 `Array` and 5 `LimbOps`
   justification theorems with full proofs; `Src.Table.build` + `Src.Table.validate` accept all
   7 `Resolve.array` entries (`emptyWithCapacity`, `size`, `push`, `pop`, `setIfInBounds`,
   `getD`, `set`) and all 5 `Resolve.limb` entries (`clz64`, `mulWide64`, `divWide64`,
   `addCarry64`, `subBorrow64`) alongside the `word`/`eqn`/`case` entries.
2. **Ground check (`groundCheckBigNat`)**: checks every conjunct of `checkPartsBigNat` (including
   `wordOnly`, `array`, `limb`, `listCtors`) plus `punitSortB`, `noCanonAB`, `litDefsB`,
   `strBasisB`, `headRegimeSB`, `instCheckB`, and `bigNatOkB` on `selEnv` across frozen
   `IxCC.BigNat` and `IxCC.BigNat.Entry` roots.
3. **`BigNatBridge` & `LimbWord` decidable checks**: checks `falseBasisB`, `boolBasisB`,
   `boolTrueNeFalseB`, `natBeqStoredB`, `boolToNatB`, `condNatB`, `log2StoredB`, `prodBasisB`,
   `limbStmtB` × 5, `listBasisB`, `arrayBasisB`, `listCanonB`, `listOpsStoredB`,
   `arrayStmtOkB` × 7, `bigNatBinThmB` (`add`, `sub`, `land`, `lor`, `xor`), and
   `bigNatCmpThmB` (`beq`, `ble`).
4. **Live `IxCC.Src.run` with F6a + F6l firing**: executes frozen `BigNat` roots on multi-limb
   (`> 2^64`) `Array UInt64` inputs via `mkLimbArrayVal?` / `readLimbArrayVal?` and asserts
   exact mathematical agreement with Lean `Nat` / `Bool`.
5. **Planted negative controls (7)**: mutating `array_push_eqn`, `array_set_eqn`, `mulWide64_eqn`,
   `divWide64`'s proof binder type, `list_id_eq`, `list_concat_cons`, and `bignat_add_spec` each
   causes its targeted decidable check to flip to `false`. -/

namespace IxCCTests.Grounding.BigNat

open IxCC IxCC.Src IxCC.Grounding IxCC.BigNat.Bootstrap
open Ix.Kernel (ConstantInfo)
open IxCCTests.Src (Assert expect)

def ixePath : String := "fixtures/bignat/bignat-ground.ixe"
def rawEqPath : String := "fixtures/bignat/bignat-ground.raw.equations.json"
def eqPath : String := "fixtures/bignat/bignat-ground.equations.json"

def bigNatRoots : List String :=
  [ "IxCC.BigNat.add"
  , "IxCC.BigNat.sub"
  , "IxCC.BigNat.mul"
  , "IxCC.BigNat.div"
  , "IxCC.BigNat.mod"
  , "IxCC.BigNat.land"
  , "IxCC.BigNat.lor"
  , "IxCC.BigNat.xor"
  , "IxCC.BigNat.Bootstrap.bignatBeqNorm"
  , "IxCC.BigNat.Bootstrap.bignatBleNorm"
  , "IxCC.BigNat.Entry.add"
  , "IxCC.BigNat.Entry.sub"
  , "IxCC.BigNat.Entry.pred"
  , "IxCC.BigNat.Entry.mul"
  , "IxCC.BigNat.Entry.div"
  , "IxCC.BigNat.Entry.mod"
  , "IxCC.BigNat.Entry.beq"
  , "IxCC.BigNat.Entry.ble"
  , "IxCC.BigNat.Entry.blt"
  , "IxCC.BigNat.Entry.land"
  , "IxCC.BigNat.Entry.lor"
  , "IxCC.BigNat.Entry.xor" ]

def opSeeds : List String :=
  [ "Array.emptyWithCapacity"
  , "Array.size"
  , "Array.push"
  , "Array.pop"
  , "Array.setIfInBounds"
  , "Array.getD"
  , "Array.set"
  , "IxCC.BigNat.clz64"
  , "IxCC.BigNat.mulWide64"
  , "IxCC.BigNat.divWide64"
  , "IxCC.BigNat.addCarry64"
  , "IxCC.BigNat.subBorrow64" ]

def auxSeeds : List String :=
  [ "IxCC.BigNat.Bootstrap.boolToNat_false"
  , "IxCC.BigNat.Bootstrap.boolToNat_true"
  , "IxCC.BigNat.Bootstrap.condNat_true"
  , "IxCC.BigNat.Bootstrap.condNat_false"
  , "IxCC.BigNat.Bootstrap.natLog2_eqn"
  , "IxCC.BigNat.Bootstrap.bool_true_ne_false"
  , "IxCC.BigNat.Bootstrap.list_id_eq"
  , "IxCC.BigNat.Bootstrap.list_length_nil"
  , "IxCC.BigNat.Bootstrap.list_length_cons"
  , "IxCC.BigNat.Bootstrap.list_concat_nil"
  , "IxCC.BigNat.Bootstrap.list_concat_cons"
  , "IxCC.BigNat.Bootstrap.list_dropLast_nil"
  , "IxCC.BigNat.Bootstrap.list_dropLast_single"
  , "IxCC.BigNat.Bootstrap.list_dropLast_cons2"
  , "IxCC.BigNat.Bootstrap.list_set_nil"
  , "IxCC.BigNat.Bootstrap.list_set_zero"
  , "IxCC.BigNat.Bootstrap.list_set_succ"
  , "IxCC.BigNat.Bootstrap.list_getD_nil"
  , "IxCC.BigNat.Bootstrap.list_getD_zero"
  , "IxCC.BigNat.Bootstrap.list_getD_succ"
  , "IxCC.BigNat.Bootstrap.bignat_add_spec"
  , "IxCC.BigNat.Bootstrap.bignat_sub_spec"
  , "IxCC.BigNat.Bootstrap.bignat_land_spec"
  , "IxCC.BigNat.Bootstrap.bignat_lor_spec"
  , "IxCC.BigNat.Bootstrap.bignat_xor_spec"
  , "IxCC.BigNat.Bootstrap.bignat_beq_spec"
  , "IxCC.BigNat.Bootstrap.bignat_ble_spec"
  , "IxCC.BigNat.toNat"
  , "IxCC.BigNat.toNatPrefix"
  , "IxCC.BigNat.getLimb"
  , "IxCC.BigNat.WF"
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

def allRootNames : List String := bigNatRoots ++ opSeeds ++ auxSeeds

/-- One-shot generator for `fixtures/bignat/bignat-ground.equations.json` from the frozen
`.ixe` and raw `ix/compile-equations/2` sidecar. -/
def generateEquationsJson : IO Unit := do
  let bytes ← IO.FS.readBinFile ixePath
  let rawJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile rawEqPath))
  let namedMap ← IO.ofExcept (extractNamedMap bytes)
  let eqJson ← IO.ofExcept (convertIxEquations "IxCC/BigNat/Bootstrap.lean" allRootNames namedMap rawJson)
  IO.FS.writeFile eqPath (eqJson.pretty ++ "\n")
  IO.println s!"bignat-ground: wrote {eqPath} ({namedMap.size} named constants, {allRootNames.length} roots)"

private def addrNatOf (namedMap : Std.HashMap String String) (nm : String) : IO Nat := do
  let some hex := namedMap[nm]? | throw (IO.userError s!"bignat: missing name {nm} in .ixe")
  let some a := hexToAddr? hex | throw (IO.userError s!"bignat: bad hex for {nm}: {hex}")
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
    let eqText ← IO.FS.readFile eqPath
    let eqJson ← IO.ofExcept (Lean.Json.parse eqText)
    let k ← match Recheck.ingress bytes eqJson bigNatRoots with
      | .ok k => pure k
      | .error e => throw (IO.userError s!"bignat: ingress: {e.render}")
    let limbPins ← buildLimbPins namedMap
    let P := k.program
    let idx := Src.Table.addrIndex P
    let findC (nm : String) : IO CId := do
      let some hex := namedMap[nm]? | throw (IO.userError s!"bignat: missing name {nm}")
      let some addr := hexToAddr? hex | throw (IO.userError s!"bignat: bad hex {hex}")
      let some c := idx.get? addr | throw (IO.userError s!"bignat: missing CId for {nm}")
      pure c
    let findK (nm : String) : IO KKey := do
      let c ← findC nm
      let some key := k.kernel.rd.key? c | throw (IO.userError s!"bignat: missing KKey for {nm}")
      pure key

    let cfg0 : Recheck.Config := { names := bigNatRoots }
    let cfg0 := cfg0.forInput k
    let tblCfg : Src.Table.Config := { cfg0.table with limbPins, arrayHints := true }
    let (table, diags, stats) := Src.Table.build tblCfg P k.hints.proposals
    if stats.arrayAccepted.size != 7 || stats.limbAccepted.size != 5 then
      for d in diags do
        IO.eprintln s!"  diag [{d.name.getD ""}]: {d.message}"
    expect a (stats.arrayAccepted.size == 7)
      s!"bignat: expected 7 array entries accepted, got {stats.arrayAccepted.size} (limb={stats.limbAccepted.size}, diags={diags.size})"
    expect a (stats.limbAccepted.size == 5)
      s!"bignat: expected 5 limb entries accepted, got {stats.limbAccepted.size}"
    let p0 := { P with table }
    match Src.Table.validate tblCfg p0 with
    | .ok () => expect a true "bignat: Table.validate ok"
    | .error e => throw (IO.userError s!"bignat: Table.validate failed: {e}")

    let ann ← IO.ofExcept (k.kernel.annotateChecked p0)
    let (src, _) ← match Src.Recheck.annotation p0 ann with
      | .ok r => pure r
      | .error (.install m) => throw (IO.userError s!"bignat: annotation install: {m}")
      | .error (.relevance errs) =>
        throw (IO.userError s!"bignat: annotation relevance ({errs.size}): {(errs[0]?.map (·.render p0)).getD ""}")
      | .error (.table m) => throw (IO.userError s!"bignat: annotation table: {m}")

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
                listIdEq := ← findK "IxCC.BigNat.Bootstrap.list_id_eq" }
      , lo := { kLength := ← findK "List.length", kConcat := ← findK "List.concat",
                kDropLast := ← findK "List.dropLast", kSet := ← findK "List.set",
                kGetD := ← findK "List.getD",
                thmLengthNil := ← findK "IxCC.BigNat.Bootstrap.list_length_nil",
                thmLengthCons := ← findK "IxCC.BigNat.Bootstrap.list_length_cons",
                thmConcatNil := ← findK "IxCC.BigNat.Bootstrap.list_concat_nil",
                thmConcatCons := ← findK "IxCC.BigNat.Bootstrap.list_concat_cons",
                thmDropLastNil := ← findK "IxCC.BigNat.Bootstrap.list_dropLast_nil",
                thmDropLastSingle := ← findK "IxCC.BigNat.Bootstrap.list_dropLast_single",
                thmDropLastCons2 := ← findK "IxCC.BigNat.Bootstrap.list_dropLast_cons2",
                thmSetNil := ← findK "IxCC.BigNat.Bootstrap.list_set_nil",
                thmSetZero := ← findK "IxCC.BigNat.Bootstrap.list_set_zero",
                thmSetSucc := ← findK "IxCC.BigNat.Bootstrap.list_set_succ",
                thmGetDNil := ← findK "IxCC.BigNat.Bootstrap.list_getD_nil",
                thmGetDZero := ← findK "IxCC.BigNat.Bootstrap.list_getD_zero",
                thmGetDSucc := ← findK "IxCC.BigNat.Bootstrap.list_getD_succ" } }
    let limbAux : LimbAuxKeys :=
      { lk := { prodTy := ← findK "Prod", prodMk := ← findK "Prod.mk",
                natLog2 := ← findK "Nat.log2", boolToNat := ← findK "Bool.toNat",
                cond := ← findK "cond" }
      , kB2N_F := ← findK "IxCC.BigNat.Bootstrap.boolToNat_false"
      , kB2N_T := ← findK "IxCC.BigNat.Bootstrap.boolToNat_true"
      , kCond_T := ← findK "IxCC.BigNat.Bootstrap.condNat_true"
      , kCond_F := ← findK "IxCC.BigNat.Bootstrap.condNat_false"
      , kLog2Thm := ← findK "IxCC.BigNat.Bootstrap.natLog2_eqn" }
    let some tk64 := towKeys? src κ .w64 | throw (IO.userError "bignat: missing w64 towKeys")
    let bnKeys : BigNatSpecKeys :=
      { uint64ToNat := ← findK "UInt64.toNat"
      , getLimb := ← findK "IxCC.BigNat.getLimb"
      , toNatPrefix := ← findK "IxCC.BigNat.toNatPrefix"
      , toNat := ← findK "IxCC.BigNat.toNat"
      , wf := ← findK "IxCC.BigNat.WF" }

    -- 1. Check BigNatBridge & LimbWord decidable checks on `env`
    let kNe ← findK "IxCC.BigNat.Bootstrap.bool_true_ne_false"
    expect a (falseBasisB env) "bignat: falseBasisB"
    expect a (boolBasisB env) "bignat: boolBasisB"
    expect a (boolTrueNeFalseB env kNe) "bignat: boolTrueNeFalseB"
    expect a (natBeqStoredB env) "bignat: natBeqStoredB"
    expect a (boolToNatB env limbAux.lk.boolToNat limbAux.kB2N_F limbAux.kB2N_T) "bignat: boolToNatB"
    expect a (condNatB env limbAux.lk.cond limbAux.kCond_T limbAux.kCond_F) "bignat: condNatB"
    expect a (log2StoredB env limbAux.lk limbAux.kLog2Thm) "bignat: log2StoredB"
    expect a (prodBasisB env limbAux.lk) "bignat: prodBasisB"
    expect a (listBasisB env) "bignat: listBasisB"
    expect a (arrayBasisB env arrAux.ak) "bignat: arrayBasisB"
    expect a (listCanonB env arrAux.lc) "bignat: listCanonB"
    expect a (listOpsStoredB env arrAux.lo) "bignat: listOpsStoredB"
    for (op, defNm, thmNm) in [
        (ArrayOp.emptyWithCapacity, "Array.emptyWithCapacity", "IxCC.BigNat.Bootstrap.array_emptyWithCapacity_eqn"),
        (ArrayOp.size, "Array.size", "IxCC.BigNat.Bootstrap.array_size_eqn"),
        (ArrayOp.push, "Array.push", "IxCC.BigNat.Bootstrap.array_push_eqn"),
        (ArrayOp.pop, "Array.pop", "IxCC.BigNat.Bootstrap.array_pop_eqn"),
        (ArrayOp.setIfInBounds, "Array.setIfInBounds", "IxCC.BigNat.Bootstrap.array_setIfInBounds_eqn"),
        (ArrayOp.getD, "Array.getD", "IxCC.BigNat.Bootstrap.array_getD_eqn"),
        (ArrayOp.set, "Array.set", "IxCC.BigNat.Bootstrap.array_set_eqn")] do
      expect a (arrayStmtOkB env arrAux.ak arrAux.lo (← findK defNm) (← findK thmNm) op)
        s!"bignat: arrayStmtOkB {defNm}"
    for (op, defNm, thmNm) in [
        (LimbOp.clz64, "IxCC.BigNat.clz64", "IxCC.BigNat.Bootstrap.clz64_eqn"),
        (LimbOp.mulWide64, "IxCC.BigNat.mulWide64", "IxCC.BigNat.Bootstrap.mulWide64_eqn"),
        (LimbOp.divWide64, "IxCC.BigNat.divWide64", "IxCC.BigNat.Bootstrap.divWide64_eqn"),
        (LimbOp.addCarry64, "IxCC.BigNat.addCarry64", "IxCC.BigNat.Bootstrap.addCarry64_eqn"),
        (LimbOp.subBorrow64, "IxCC.BigNat.subBorrow64", "IxCC.BigNat.Bootstrap.subBorrow64_eqn")] do
      expect a (limbStmtB env tk64 limbAux.lk (← findK defNm) (← findK thmNm) op)
        s!"bignat: limbStmtB {defNm}"
    for (opNm, primOp, thmNm) in [
        ("IxCC.BigNat.add", PrimOp.add, "IxCC.BigNat.Bootstrap.bignat_add_spec"),
        ("IxCC.BigNat.land", PrimOp.land, "IxCC.BigNat.Bootstrap.bignat_land_spec"),
        ("IxCC.BigNat.lor", PrimOp.lor, "IxCC.BigNat.Bootstrap.bignat_lor_spec"),
        ("IxCC.BigNat.xor", PrimOp.xor, "IxCC.BigNat.Bootstrap.bignat_xor_spec")] do
      expect a (bigNatBinThmB env tk64 arrAux.ak bnKeys (← findK opNm) (primKey primOp) (← findK thmNm))
        s!"bignat: bigNatBinThmB {opNm}"
    expect a (bigNatBinWFThmB env tk64 arrAux.ak bnKeys (← findK "IxCC.BigNat.sub") (primKey .sub)
        (← findK "IxCC.BigNat.Bootstrap.bignat_sub_spec"))
      "bignat: bigNatBinWFThmB IxCC.BigNat.sub"
    for (opNm, primOp, thmNm) in [
        ("IxCC.BigNat.Bootstrap.bignatBeqNorm", PrimOp.beq, "IxCC.BigNat.Bootstrap.bignat_beq_spec"),
        ("IxCC.BigNat.Bootstrap.bignatBleNorm", PrimOp.ble, "IxCC.BigNat.Bootstrap.bignat_ble_spec")] do
      expect a (bigNatCmpThmB env tk64 arrAux.ak bnKeys (← findK opNm) (primKey primOp) (← findK thmNm))
        s!"bignat: bigNatCmpThmB {opNm}"

    -- 2. Check `groundCheckBigNat` + `noCanonAB` + `litDefsB` + `strBasisB` + `headRegimeSB` + `instCheckB` + `bigNatOkB` on frozen roots
    let basePins : List CId :=
      ([src.known.boolTrue, src.known.boolFalse, src.known.arrayMk, src.known.listNil,
        src.known.listCons, src.known.prodMk, src.known.uint64, src.known.bool,
        src.known.bitVecOfFin, src.known.finMk, src.wordCtor? .w64].filterMap id) ++
      (src.known.wordCtors.map (·.2))
    let extraInst : List (CId × Levels) :=
      ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).map (·, [0]) ++
      ([src.known.prodMk].filterMap id).map (·, [0, 0])
    let testedRoots :=
      [ "IxCC.BigNat.add"
      , "IxCC.BigNat.sub"
      , "IxCC.BigNat.mul"
      , "IxCC.BigNat.div"
      , "IxCC.BigNat.mod"
      , "IxCC.BigNat.land"
      , "IxCC.BigNat.lor"
      , "IxCC.BigNat.xor"
      , "IxCC.BigNat.Bootstrap.bignatBeqNorm"
      , "IxCC.BigNat.Bootstrap.bignatBleNorm"
      , "IxCC.BigNat.Entry.add"
      , "IxCC.BigNat.Entry.sub"
      , "IxCC.BigNat.Entry.mul"
      , "IxCC.BigNat.Entry.div"
      , "IxCC.BigNat.Entry.mod"
      , "IxCC.BigNat.Entry.beq"
      , "IxCC.BigNat.Entry.ble" ]
    for rnm in testedRoots do
      let rt ← findC rnm
      let sl := reachClosure src (rt :: basePins)
      let envS := selEnv src env κ sl
      let parts := checkPartsBigNat src envS κ lpsOf ann sl arrAux limbAux
      let failing := parts.filterMap fun (n, b) => if b then none else some n
      let pu := sl.all (punitSortB src envS κ)
      let nc := noCanonAB src envS κ sl
      let ld := litDefsB envS
      let sb := strBasisB envS
      let hr := headRegimeSB src envS κ lpsOf ann sl
      let (ic, bok) := match instWalk src [rt] 1000000 with
        | none => (false, false)
        | some inst0 =>
          let inst := extraInst.foldl (fun (acc : List (CId × Levels)) x =>
            if acc.contains x then acc else acc ++ [x]) inst0
          (instCheckB src envS κ lpsOf [rt] inst, bigNatOkB src ann inst)
      expect a (failing.isEmpty && pu && nc && ld && sb && hr && ic && bok)
        s!"bignat: root {rnm} failed: failing={failing} pu={pu} nc={nc} ld={ld} sb={sb} hr={hr} inst={ic} bok={bok}"

    -- 3. Live `IxCC.Src.run` on multi-limb (> 2^64) inputs exercising F6a + F6l firing
    let cU64 ← findC "UInt64"
    let xNat : Nat := 2 ^ 128 + 3 * 2 ^ 64 + 0x123456789ABCDEF0
    let yNat : Nat := 2 ^ 64 + 0xFEDCBA9876543211
    let xs := IxCC.BigNat.ofNat xNat
    let ys := IxCC.BigNat.ofNat yNat
    let some va := mkLimbArrayVal? src cU64 xs | throw (IO.userError "bignat: mkLimbArrayVal? xs failed")
    let some vb := mkLimbArrayVal? src cU64 ys | throw (IO.userError "bignat: mkLimbArrayVal? ys failed")
    for (opNm, expected) in [
        ("IxCC.BigNat.add", xNat + yNat),
        ("IxCC.BigNat.sub", xNat - yNat),
        ("IxCC.BigNat.mul", xNat * yNat),
        ("IxCC.BigNat.div", xNat / yNat),
        ("IxCC.BigNat.mod", xNat % yNat),
        ("IxCC.BigNat.land", xNat &&& yNat),
        ("IxCC.BigNat.lor", xNat ||| yNat),
        ("IxCC.BigNat.xor", xNat ^^^ yNat)] do
      let rt ← findC opNm
      match IxCC.Src.run src 500000 rt [va, vb] with
      | .ok vr =>
        match readLimbArrayVal? src vr with
        | some zs =>
          expect a (IxCC.BigNat.toNat zs == expected)
            s!"bignat Src.run {opNm}: got {IxCC.BigNat.toNat zs}, expected {expected}"
        | none => throw (IO.userError s!"bignat Src.run {opNm}: readLimbArrayVal? returned none")
      | .timeout => throw (IO.userError s!"bignat Src.run {opNm}: timeout")
      | .stuck => throw (IO.userError s!"bignat Src.run {opNm}: stuck")
      | .trap => throw (IO.userError s!"bignat Src.run {opNm}: trap")
      | .resource r => throw (IO.userError s!"bignat Src.run {opNm}: resource {reprStr r}")
    for (cmpNm, expected) in [
        ("IxCC.BigNat.Bootstrap.bignatBeqNorm", xNat == yNat),
        ("IxCC.BigNat.Bootstrap.bignatBleNorm", decide (xNat ≤ yNat))] do
      let rt ← findC cmpNm
      match IxCC.Src.run src 500000 rt [va, vb] with
      | .ok vr =>
        expect a (src.asBool? vr == some expected)
          s!"bignat Src.run {cmpNm}: got {src.asBool? vr}, expected {some expected}"
      | .timeout => throw (IO.userError s!"bignat Src.run {cmpNm}: timeout")
      | .stuck => throw (IO.userError s!"bignat Src.run {cmpNm}: stuck")
      | .trap => throw (IO.userError s!"bignat Src.run {cmpNm}: trap")
      | .resource r => throw (IO.userError s!"bignat Src.run {cmpNm}: resource {reprStr r}")

    -- 4. Planted negative controls (7)
    let rtAdd ← findC "IxCC.BigNat.add"
    let slAdd := reachClosure src (rtAdd :: basePins)
    let envAdd := selEnv src env κ slAdd
    let rtDiv ← findC "IxCC.BigNat.div"
    let slDiv := reachClosure src (rtDiv :: basePins)
    let envDiv := selEnv src env κ slDiv

    -- Plant 1: swap sides of array_push_eqn -> array conjunct alone flips
    let kPushEqn ← findK "IxCC.BigNat.Bootstrap.array_push_eqn"
    let envP1 := Words.mapType envAdd kPushEqn Words.swapEq
    let failP1 := (checkPartsBigNat src envP1 κ lpsOf ann slAdd arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP1 == ["array"]) s!"bignat plant 1 (array_push_eqn): expected [array], got {failP1}"

    -- Plant 2: swap sides of array_set_eqn -> arrayStmtOkB .set flips
    let kSet ← findK "Array.set"
    let kSetEqn ← findK "IxCC.BigNat.Bootstrap.array_set_eqn"
    let envP2 := Words.mapType env kSetEqn Words.swapEq
    expect a (!arrayStmtOkB envP2 arrAux.ak arrAux.lo kSet kSetEqn .set)
      "bignat plant 2 (array_set_eqn): expected arrayStmtOkB .set = false"

    -- Plant 3: swap sides of mulWide64_eqn -> limb conjunct alone flips on div/mul
    let rtMul ← findC "IxCC.BigNat.mul"
    let slMul := reachClosure src (rtMul :: basePins)
    let envMul := selEnv src env κ slMul
    let kMulW ← findK "IxCC.BigNat.Bootstrap.mulWide64_eqn"
    let envP3 := Words.mapType envMul kMulW Words.swapEq
    let failP3 := (checkPartsBigNat src envP3 κ lpsOf ann slMul arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP3 == ["limb"]) s!"bignat plant 3 (mulWide64_eqn): expected [limb], got {failP3}"

    -- Plant 4: corrupt divWide64 4th (proof) binder domain -> limb conjunct alone flips on div
    let kDivW ← findK "IxCC.BigNat.divWide64"
    let corrupt4th : KExpr → KExpr
      | .forallE A (.forallE B (.forallE C (.forallE _ R m4) m3) m2) m1 =>
        .forallE A (.forallE B (.forallE C (.forallE (.sort .zero) R m4) m3) m2) m1
      | e => e
    let envP4 := Words.mapType envDiv kDivW corrupt4th
    let failP4 := (checkPartsBigNat src envP4 κ lpsOf ann slDiv arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP4 == ["limb"]) s!"bignat plant 4 (divWide64 proof binder): expected [limb], got {failP4}"

    -- Plant 5: corrupt list_id_eq -> array conjunct alone flips
    let kListId ← findK "IxCC.BigNat.Bootstrap.list_id_eq"
    let envP5 := Words.mapType envAdd kListId Words.swapEq
    let failP5 := (checkPartsBigNat src envP5 κ lpsOf ann slAdd arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP5 == ["array"]) s!"bignat plant 5 (list_id_eq): expected [array], got {failP5}"

    -- Plant 6: corrupt list_concat_cons -> array conjunct alone flips
    let kConcatCons ← findK "IxCC.BigNat.Bootstrap.list_concat_cons"
    let envP6 := Words.mapType envAdd kConcatCons Words.swapEq
    let failP6 := (checkPartsBigNat src envP6 κ lpsOf ann slAdd arrAux limbAux).filterMap
      fun (n, b) => if b then none else some n
    expect a (failP6 == ["array"]) s!"bignat plant 6 (list_concat_cons): expected [array], got {failP6}"

    -- Plant 7: swap sides of bignat_add_spec -> bigNatBinThmB flips
    let kAddSpec ← findK "IxCC.BigNat.Bootstrap.bignat_add_spec"
    let envP7 := Words.mapType env kAddSpec Words.swapEq
    expect a (!bigNatBinThmB envP7 tk64 arrAux.ak bnKeys (← findK "IxCC.BigNat.add") (primKey .add) kAddSpec)
      "bignat plant 7 (bignat_add_spec): expected bigNatBinThmB = false"

    IO.println s!"bignat: F6a/F6l grounding verified on {testedRoots.length} frozen roots + 10 live multi-limb Src.run ops + 7 planted controls"
    IO.println s!"tests-grounding (bignat): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (bignat): {error}"
    return false

end IxCCTests.Grounding.BigNat
