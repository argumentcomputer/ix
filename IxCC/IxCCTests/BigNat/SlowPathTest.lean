import IxCC.BigNat.Entry
import IxCC.BigNat.Bootstrap
import IxCC.Rt.BigNat.Cell
import IxCC.Rt.BigNat.Dispatch
import IxCC.Rt.BigNat.LowerBig
import IxCC.Rt.BigNat.Link
import IxCC.Recheck.BigNatReplay
import IxCC.Fir.Rep
import IxCC.Rt.Procs.Nat
import IxCC.Rt.Rc.Array.Procs
import IxCC.Rt.Readback.Array
import IxCC.Lir.Semantics
import IxCC.Lir.WellFormed
import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Check
import IxCC.Xv.Select.Driver
import IxCC.Xv.Semantics
import IxCC.X86.ELFRodata
import IxCC.X86.ELFWriteK
import IxCC.X86.ELFValidate
import IxCC.X86.ELFCheckK

/-! # Phase 4 Arbitrary-Precision `Nat` Slow-Path & LIR Dispatch Tests (`IxCCTests.BigNat.SlowPathTest`)

Executable native test suite exercising:
1. **`IxCC.BigNat.Entry` boundary & mixed-width matrix:** all 19 slow-path entrypoints across
   `0, 1, 2, 3, 7, 63, 64, 2^32 - 1, 2^32, 2^62, 2^63 - 2, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1,
   2^64, 2^64 + 1, 10^19, 2^128 - 1, 2^128, 2^256 - 1, 2^256` (small-small, small-big,
   big-small, big-big), verifying exact `Nat` agreement, canonical promotion/demotion, and
   `pow?`/`shiftLeft?` OOM boundary guards.
2. **`IxCC.BigNat.Bootstrap` verifier & JSON codec:** `verifyInternalIndices`, `compileAnonArgs`,
   `compileNamedArgs`, `limbEquationSpecs`, `FrozenLibrary` JSON round-trip, and static
   `checkSrcNoBigNatLit` acceptance/rejection.
3. **Immortal static `.rodata` `≥ 2^63` literal cells:** `addBigNatLiteral` → `ELF.writeCheckedK`
   → `ELF.check`/`ELF.checkK` → `ELFRodata.mapRodata` → `readbackBigNat` + read-only `arrDec`
   immortal no-op across `2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^128 - 1, 2^128, 2^256 - 1, 2^256`.
4. **Live `Lir.eval` + `Lir.Program.check` + zero-`natOverflow` across every `Rt.BigNat.Dispatch`
   primitive and `Rt.Procs.natPowBig`/`natGcdBig`:**
   - Verifies `Lir.Program.check` (zero critical edges, strict SSA, matching arities) and
     `Bootstrap.checkLirHasNoNatOverflow` (zero `.fail .natOverflow` blocks) on every lowered program.
   - Verifies fast paths return exact tagged fixnum words with untouched slow-path canary.
   - Verifies overflow paths (`(2^63-1)+1`, `(2^63-1)*2`, `1<<<63`, `2^63`, `3^40`, ...) AND
     big-operand paths (real `.rodata`-mapped `2^63, 2^64, 2^128, 2^256` pointers) dispatch cleanly
     to the exact slow-path procedure with exact unmodified arguments and NEVER return
     `.resource .natOverflow`, then validates end-to-end readback + `BigNat.Entry` agreement. -/

set_option autoImplicit false

namespace IxCCTests.BigNat.SlowPathTest

open IxCC
open IxCC.BigNat
open IxCC.BigNat.Entry
open IxCC.BigNat.Bootstrap
open IxCC.Rt
open IxCC.Rt.BigNat
open IxCC.Rt.Readback
open IxCC.Rt.Rc.Array
open IxCC.X86
open IxCC.X86.ELF
open IxCC.X86.ELFRodata

private def renderOutcome : Lir.Outcome → String
  | .ok (ws, _) => s!"ok({ws.length} words)"
  | .resource r => s!"resource({reprStr r})"
  | .timeout => "timeout"
  | .stuck => "stuck"
  | .trap => "trap"

private def assertCheck (cond : Bool) (label : String) (cnt : IO.Ref Nat) : IO Unit := do
  cnt.modify (· + 1)
  unless cond do
    throw (IO.userError s!"FAIL SlowPathTest: {label}")

private def tagNat (n : Nat) : Word :=
  UInt64.ofNat (2 * n + 1)

private def boolTrueWord : Word := 3
private def boolFalseWord : Word := 1

private def slowSentinel (opIdx : Nat) : Word :=
  0x5100_0000_0000_0000 ||| UInt64.ofNat (opIdx * 2)

/-! ## Part 1: `IxCC.BigNat.Entry` Boundary & Mixed-Width Matrix -/

private def boundaryValues : List Nat :=
  [ 0, 1, 2, 3, 7, 63, 64
  , 2 ^ 32 - 1, 2 ^ 32
  , 2 ^ 62
  , 2 ^ 63 - 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1
  , 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1
  , 10 ^ 19
  , 2 ^ 128 - 1, 2 ^ 128
  , 2 ^ 256 - 1, 2 ^ 256 ]

private def checkSlowNat (label : String) (r : SlowNat) (expected : Nat) (cnt : IO.Ref Nat) : IO Unit := do
  assertCheck (isCanonical r) s!"{label}: canonical" cnt
  assertCheck (r.val == expected) s!"{label}: val {r.val} == {expected}" cnt
  if expected < Rt.natLimit then
    match r with
    | .small v => assertCheck (v.toNat == expected) s!"{label}: demoted .small" cnt
    | .big _ => throw (IO.userError s!"FAIL SlowPathTest: {label}: expected .small for {expected}")
  else
    match r with
    | .big _ => assertCheck true s!"{label}: promoted .big" cnt
    | .small _ => throw (IO.userError s!"FAIL SlowPathTest: {label}: expected .big for {expected}")

def testEntryMatrix (cnt : IO.Ref Nat) : IO Unit := do
  let n2_63 := Rt.natLimit
  -- Explicit promotion & demotion boundary transitions
  checkSlowNat "promote add (2^63-1)+1" (Entry.add (SlowNat.ofNat (n2_63 - 1)) (SlowNat.ofNat 1)) n2_63 cnt
  checkSlowNat "promote mul (2^63-1)*2" (Entry.mul (SlowNat.ofNat (n2_63 - 1)) (SlowNat.ofNat 2)) (2 * (n2_63 - 1)) cnt
  checkSlowNat "promote shl 1<<<63" (Entry.shiftLeft (SlowNat.ofNat 1) 63) n2_63 cnt
  checkSlowNat "promote pow 2^63" (Entry.pow (SlowNat.ofNat 2) 63) n2_63 cnt
  checkSlowNat "demote pred 2^63" (Entry.pred (SlowNat.ofNat n2_63)) (n2_63 - 1) cnt
  checkSlowNat "demote sub 2^63-1" (Entry.sub (SlowNat.ofNat n2_63) (SlowNat.ofNat 1)) (n2_63 - 1) cnt
  checkSlowNat "demote sub 2^128-2^128" (Entry.sub (SlowNat.ofNat (2 ^ 128)) (SlowNat.ofNat (2 ^ 128))) 0 cnt
  checkSlowNat "demote div 2^63/2" (Entry.div (SlowNat.ofNat n2_63) (SlowNat.ofNat 2)) (2 ^ 62) cnt
  checkSlowNat "demote mod 2^63%7" (Entry.mod (SlowNat.ofNat n2_63) (SlowNat.ofNat 7)) (n2_63 % 7) cnt
  checkSlowNat "demote shr 2^63>>>1" (Entry.shiftRight (SlowNat.ofNat n2_63) 1) (2 ^ 62) cnt
  checkSlowNat "demote land (2^63+5)&&&7" (Entry.land (SlowNat.ofNat (n2_63 + 5)) (SlowNat.ofNat 7)) 5 cnt
  checkSlowNat "demote xor 2^63^^^2^63" (Entry.xor (SlowNat.ofNat n2_63) (SlowNat.ofNat n2_63)) 0 cnt
  checkSlowNat "demote gcd 2^128 (2^63-1)" (Entry.gcd (SlowNat.ofNat (2 ^ 128)) (SlowNat.ofNat (n2_63 - 1))) 1 cnt

  -- `pow?` and `shiftLeft?` OOM boundary semantics
  let bigExp := SlowNat.ofNat (2 ^ 64)
  let hugeExp := SlowNat.ofNat (2 ^ 128)
  match Entry.pow? (SlowNat.ofNat 0) bigExp with
  | some r => checkSlowNat "pow? 0^(2^64)" r 0 cnt
  | none => throw (IO.userError "FAIL SlowPathTest: pow? 0^(2^64) returned none")
  match Entry.pow? (SlowNat.ofNat 1) hugeExp with
  | some r => checkSlowNat "pow? 1^(2^128)" r 1 cnt
  | none => throw (IO.userError "FAIL SlowPathTest: pow? 1^(2^128) returned none")
  assertCheck (Entry.pow? (SlowNat.ofNat 2) (SlowNat.ofNat n2_63) == none)
    "pow? 2^(2^63) returns none (OOM)" cnt
  assertCheck (Entry.pow? (SlowNat.ofNat (2 ^ 64)) bigExp == none)
    "pow? (2^64)^(2^64) returns none (OOM)" cnt
  match Entry.shiftLeft? (SlowNat.ofNat 0) hugeExp with
  | some r => checkSlowNat "shiftLeft? 0<<<(2^128)" r 0 cnt
  | none => throw (IO.userError "FAIL SlowPathTest: shiftLeft? 0<<<(2^128) returned none")
  assertCheck (Entry.shiftLeft? (SlowNat.ofNat 1) (SlowNat.ofNat n2_63) == none)
    "shiftLeft? 1<<<(2^63) returns none (OOM)" cnt

  -- Full boundary matrix across small-small, small-big, big-small, big-big
  for a in boundaryValues do
    let sa := SlowNat.ofNat a
    assertCheck (isCanonical sa) s!"ofNat {a} canonical" cnt
    checkSlowNat s!"pred {a}" (Entry.pred sa) (a - 1) cnt
    assertCheck (Entry.log2 sa == Nat.log2 a) s!"log2 {a}" cnt
    checkSlowNat s!"log2Slow {a}" (Entry.log2Slow sa) (Nat.log2 a) cnt
    let dec := Entry.toDecimal sa
    match Entry.ofDecimal dec with
    | some parsed => checkSlowNat s!"decimal round-trip {a}" parsed a cnt
    | none => throw (IO.userError s!"FAIL SlowPathTest: ofDecimal failed on {dec}")
    match toTaggedWord? sa with
    | some w =>
      assertCheck (a < n2_63 && w == tagNat a && ofTaggedWord w == sa)
        s!"toTaggedWord? round-trip {a}" cnt
    | none =>
      assertCheck (a ≥ n2_63) s!"toTaggedWord? none iff ≥ 2^63 ({a})" cnt
    for b in boundaryValues do
      let sb := SlowNat.ofNat b
      checkSlowNat s!"add {a} {b}" (Entry.add sa sb) (a + b) cnt
      checkSlowNat s!"sub {a} {b}" (Entry.sub sa sb) (a - b) cnt
      checkSlowNat s!"mul {a} {b}" (Entry.mul sa sb) (a * b) cnt
      checkSlowNat s!"div {a} {b}" (Entry.div sa sb) (a / b) cnt
      checkSlowNat s!"mod {a} {b}" (Entry.mod sa sb) (a % b) cnt
      checkSlowNat s!"gcd {a} {b}" (Entry.gcd sa sb) (Nat.gcd a b) cnt
      checkSlowNat s!"land {a} {b}" (Entry.land sa sb) (a &&& b) cnt
      checkSlowNat s!"lor {a} {b}" (Entry.lor sa sb) (a ||| b) cnt
      checkSlowNat s!"xor {a} {b}" (Entry.xor sa sb) (a ^^^ b) cnt
      checkSlowNat s!"shrSlow {a} {b}" (Entry.shiftRightSlow sa sb) (if b ≥ 512 then 0 else a / 2 ^ b) cnt
      assertCheck (Entry.cmp sa sb == compare a b) s!"cmp {a} {b}" cnt
      assertCheck (Entry.beq sa sb == (a == b)) s!"beq {a} {b}" cnt
      assertCheck (Entry.ble sa sb == decide (a ≤ b)) s!"ble {a} {b}" cnt
      assertCheck (Entry.blt sa sb == decide (a < b)) s!"blt {a} {b}" cnt
    for s in [0, 1, 7, 63, 64, 65, 128] do
      checkSlowNat s!"shl {a} {s}" (Entry.shiftLeft sa s) (a * 2 ^ s) cnt
    for e in [0, 1, 2, 3, 4] do
      checkSlowNat s!"pow {a} {e}" (Entry.pow sa e) (a ^ e) cnt

/-! ## Part 2: `IxCC.BigNat.Bootstrap` Verification & Serialization -/

def testBootstrap (cnt : IO.Ref Nat) : IO Unit := do
  -- Pure-Lean internal index verifier
  match Bootstrap.verifyInternalIndices with
  | .error e => throw (IO.userError s!"FAIL SlowPathTest: verifyInternalIndices: {e}")
  | .ok n => assertCheck (n > 5000) s!"verifyInternalIndices ran {n} checks" cnt

  -- Manifest completeness
  assertCheck (Bootstrap.SlowPathOp.all.length == 19) "SlowPathOp.all has 19 entries" cnt
  assertCheck (Bootstrap.limbEquationSpecs.length == 5) "limbEquationSpecs has 5 LimbOps" cnt
  assertCheck ((Bootstrap.allFreezeConsts true).length == 19 + 10) "allFreezeConsts includes entries + 5 ops + 5 eqns" cnt

  -- CLI arg builders
  let fcfg : FreezeConfig :=
    { ix := "ix", outDir := "/tmp/bignat-bootstrap-test" }
  let anonArgs := compileAnonArgs fcfg "/tmp/a.ixe" "/tmp/a.json"
  let namedArgs := compileNamedArgs fcfg "/tmp/n.ixe" "/tmp/n.json"
  assertCheck (anonArgs.contains "--anon" && anonArgs.contains "--consts" && anonArgs.contains "--equations")
    "compileAnonArgs flags" cnt
  assertCheck (!namedArgs.contains "--anon" && namedArgs.contains "--consts" && namedArgs.contains "--equations")
    "compileNamedArgs flags" cnt

  -- FrozenLibrary JSON round-trip
  let mkAddr (b : UInt8) : Ixon.Address := Ixon.Address.replicate b
  let synPins : Src.Pinned.LimbPins :=
    { ops := Src.LimbOp.all.zipIdx.map fun (op, i) => (op, Src.Pinned.addrNat (mkAddr (UInt8.ofNat (i + 1))))
    , prodType := some (Src.Pinned.addrNat (mkAddr 0x10))
    , prodMk := some (Src.Pinned.addrNat (mkAddr 0x11))
    , natLog2 := some (Src.Pinned.addrNat (mkAddr 0x12))
    , boolToNat := some (Src.Pinned.addrNat (mkAddr 0x13))
    , cond := some (Src.Pinned.addrNat (mkAddr 0x14)) }
  let synLib : FrozenLibrary :=
    { closureBytes := ByteArray.mk #[0x49, 0x58, 0x45, 0x01, 0xAB, 0xCD]
    , equationsJson := Lean.Json.mkObj [("equations", Lean.Json.arr #[])]
    , limbPins := synPins
    , entryAddrs := SlowPathOp.all.zipIdx.map fun (op, i) => (op, mkAddr (UInt8.ofNat (0x20 + i)))
    , limbEqnAddrs := Src.LimbOp.all.zipIdx.map fun (op, i) => (op, mkAddr (UInt8.ofNat (0x40 + i)))
    , ixVersion := "ix-test-0.1" }
  let j := synLib.toJson
  match FrozenLibrary.ofJson j with
  | .error e => throw (IO.userError s!"FAIL SlowPathTest: FrozenLibrary.ofJson: {e}")
  | .ok decoded =>
    assertCheck (decoded.closureBytes == synLib.closureBytes) "FrozenLibrary closureBytes round-trip" cnt
    assertCheck (decoded.ixVersion == synLib.ixVersion) "FrozenLibrary ixVersion round-trip" cnt
    assertCheck (decoded.entryAddrs.length == 19) "FrozenLibrary entryAddrs round-trip" cnt
    assertCheck (decoded.limbEqnAddrs.length == 5) "FrozenLibrary limbEqnAddrs round-trip" cnt
    assertCheck (decoded.limbPins.ops.length == 5) "FrozenLibrary limbPins.ops round-trip" cnt

  -- Static `checkSrcNoBigNatLit` acceptance & rejection
  let aGood := mkAddr 0xA1
  let aBad := mkAddr 0xA2
  let aLimb := mkAddr 0xA3
  let okConsts : Src.NatMap Src.ConstEntry :=
    (Src.NatMap.leaf.insert 0
      { ref := default, addr := aGood, decl := .defn .defn .safe 0 (.sort (.succ .zero)) (.natLit (2 ^ 63 - 1)) })
    |>.insert 1
      { ref := default, addr := aLimb, decl := .defn .defn .safe 0 (.sort (.succ .zero)) (.natLit (2 ^ 64)) }
  let okProg : Src.Program := { consts := okConsts, size := 2 }
  let pinsWithLimb : Src.Pinned.LimbPins :=
    { ops := [(.mulWide64, Src.Pinned.addrNat aLimb)] }
  match Bootstrap.checkSrcNoBigNatLit okProg pinsWithLimb with
  | .ok () => assertCheck true "checkSrcNoBigNatLit accepts < 2^63 + LimbOp body" cnt
  | .error e => throw (IO.userError s!"FAIL SlowPathTest: checkSrcNoBigNatLit false positive: {e}")

  let badConsts : Src.NatMap Src.ConstEntry :=
    Src.NatMap.leaf.insert 0
      { ref := default, addr := aBad, decl := .defn .defn .safe 0 (.sort (.succ .zero)) (.natLit (2 ^ 63)) }
  let badProg : Src.Program := { consts := badConsts, size := 1 }
  match Bootstrap.checkSrcNoBigNatLit badProg {} with
  | .error _ => assertCheck true "checkSrcNoBigNatLit rejects ≥ 2^63 literal outside LimbOps" cnt
  | .ok () => throw (IO.userError "FAIL SlowPathTest: checkSrcNoBigNatLit missed 2^63 literal")

/-! ## Part 3: Static `.rodata` `≥ 2^63` Literal Cells + Readback + Immortal `arrDec` -/

private structure MappedRodataBigs where
  mem : Memory
  addrs : List (Nat × Word)

private def buildRodataBigs (cnt : IO.Ref Nat) : IO MappedRodataBigs := do
  let bigVals : List Nat :=
    [ 2 ^ 63
    , 2 ^ 63 + 1
    , 2 ^ 64 - 1
    , 2 ^ 64
    , 2 ^ 128 - 1
    , 2 ^ 128
    , 2 ^ 256 - 1
    , 2 ^ 256 ]
  let mut tbl := RodataTable.empty
  let mut offs : List (Nat × Nat) := []
  let mut idx := 0
  for v in bigVals do
    let (tbl', off) := addBigNatLiteral tbl s!"cx_bignat_lit_{idx}" v
    tbl := tbl'
    offs := offs ++ [(v, off)]
    idx := idx + 1
  -- Emit ELF64 object and verify with both ELF.check and ELF.checkK
  let input : ELF.Input :=
    { encoded := { text := ByteArray.mk #[0xC3], blockOffsets := #[0], relocations := #[] }
    , entryBlock := 0
    , exportName := "cx_bignat_rodata_smoke"
    , provenance := .ixir2 (Ixon.Address.replicate 0x77)
    , rodata := some tbl.bytes
    , rodataExports := tbl.symbols }
  match ELF.writeCheckedK input with
  | .error e => throw (IO.userError s!"FAIL SlowPathTest: writeCheckedK: {reprStr e}")
  | .ok cert =>
    assertCheck (ELF.check input cert.bytes) "ELF.check accepts BigNat .rodata object" cnt
    assertCheck (ELF.checkK input cert.bytes) "ELF.checkK accepts BigNat .rodata object" cnt
  let base : Word := 0x400000
  let mem := mapRodata Memory.unmapped base tbl.bytes
  let mut addrs : List (Nat × Word) := []
  for (v, off) in offs do
    let w := base + UInt64.ofNat off
    assertCheck ((w &&& 1) == 0 && w.toNat % 8 == 0 && w != 0)
      s!"static BigNat pointer aligned & even ({v})" cnt
    assertCheck (readbackBigNat mem w == some v)
      s!"readbackBigNat static .rodata cell ({v})" cnt
    -- Immortal read-only `arrDec` must be a zero-write no-op on read-only `.rodata`
    match Lir.eval (arrayProgram fnDec) 20 [w] mem 0 with
    | .ok ([], _) => assertCheck true s!"arrDec immortal no-op on static BigNat ({v})" cnt
    | res => throw (IO.userError s!"FAIL SlowPathTest: arrDec on static BigNat ({v}): {renderOutcome res}")
    addrs := addrs ++ [(v, w)]
  pure { mem, addrs }

/-! ## Part 4: Live `Lir.eval` + `Lir.Program.check` + Zero-`natOverflow` Dispatch Tests -/

private def addScratchRegion (mem : Memory) (ctx : Word) : Memory :=
  { mem with
    readable := fun a => mem.readable a || (ctx ≤ a && a < ctx + 64)
    writable := fun a => mem.writable a || (ctx ≤ a && a < ctx + 64) }

/-- Unary slow-path stub: records `(v0, 1)` at `ctx + 0 / ctx + 16` and returns `slowSentinel opIdx`. -/
private def slowStub1 (opIdx : Nat) (name : String) : Lir.Func where
  name := s!"slow_{name}"
  params := [0]
  results := 1
  blocks := #[{
    body :=
      #[ .store .w64 { base := some .ctx, disp := 0 } (.v 0)
       , .store .w64 { base := some .ctx, disp := 16 } (.imm 1) ]
    term := .ret [.imm (slowSentinel opIdx)]
  }]

/-- Binary slow-path stub: records `(v0, v1, 2)` at `ctx + 0 / 8 / 16` and returns `slowSentinel opIdx`. -/
private def slowStub2 (opIdx : Nat) (name : String) : Lir.Func where
  name := s!"slow_{name}"
  params := [0, 1]
  results := 1
  blocks := #[{
    body :=
      #[ .store .w64 { base := some .ctx, disp := 0 } (.v 0)
       , .store .w64 { base := some .ctx, disp := 8 } (.v 1)
       , .store .w64 { base := some .ctx, disp := 16 } (.imm 2) ]
    term := .ret [.imm (slowSentinel opIdx)]
  }]

/-- Lower a single `Rt.Lower.M` action into a standalone `Lir.Func`. -/
private def lowerHarnessFunc (name : String) (params : List Lir.VReg) (resReg : Lir.VReg)
    (freshStart : Lir.VReg) (act : Rt.Lower.M Unit) : Except String Lir.Func := do
  let runAct : Rt.Lower.M Unit := do
    act
    Rt.Lower.close (.ret (.v resReg))
  match runAct.run { fresh := freshStart } with
  | .error e => throw s!"lowerHarnessFunc ({name}): {e}"
  | .ok ((), st) =>
    let mut blks : Array Lir.Block := #[]
    for l in List.range st.next do
      let some pb := st.done.get? l
        | throw s!"lowerHarnessFunc ({name}): missing block {l}"
      match Rt.Lower.resolveBlock 0 0 .leaf pb with
      | .error e => throw s!"lowerHarnessFunc ({name}) block {l}: {e}"
      | .ok b => blks := blks.push b
    pure { name, params, results := 1, blocks := blks }

/-- Concrete `BigNatProcs` layout used by the LIR dispatch test harness:
- `0`: wrapper main function (replaced per test op)
- `1..14`: direct slow-path stubs (`add, sub, pred, mul, div, mod, beq, ble, blt, land, lor, xor, shl, shr`)
- `15`: `slowStub2 15 "pow"` (slow target of `natPowBig`)
- `16`: `slowStub2 16 "gcd"` (slow target of `natGcdBig`)
- `17`: `Rt.Procs.natPowBig 15`
- `18`: `Rt.Procs.natGcdBig 16` -/
private def harnessProcs : BigNatProcs :=
  { add := 1, sub := 2, pred := 3, mul := 4, div := 5, mod := 6
  , beq := 7, ble := 8, blt := 9
  , land := 10, lor := 11, xor := 12, shl := 13, shr := 14
  , pow := 17, gcd := 18 }

private def harnessTables : BigNatTables :=
  { bools := some (boolTrueWord, boolFalseWord), procs := harnessProcs }

private def harnessCalleeFuncs : Array Lir.Func :=
  #[ slowStub2 1 "add"
   , slowStub2 2 "sub"
   , slowStub1 3 "pred"
   , slowStub2 4 "mul"
   , slowStub2 5 "div"
   , slowStub2 6 "mod"
   , slowStub2 7 "beq"
   , slowStub2 8 "ble"
   , slowStub2 9 "blt"
   , slowStub2 10 "land"
   , slowStub2 11 "lor"
   , slowStub2 12 "xor"
   , slowStub2 13 "shl"
   , slowStub2 14 "shr"
   , slowStub2 15 "pow"
   , slowStub2 16 "gcd"
   , Rt.Procs.natPowBig 15
   , Rt.Procs.natGcdBig 16 ]

private def mkHarnessProgram (mainFn : Lir.Func) : Lir.Program :=
  { funcs := #[mainFn] ++ harnessCalleeFuncs, main := 0 }

private def checkProgramWFAndNoOvf (label : String) (prog : Lir.Program) (cnt : IO.Ref Nat) : IO Unit := do
  match Lir.Program.check prog with
  | .ok () => assertCheck true s!"{label}: Lir.Program.check WF" cnt
  | .error e => throw (IO.userError s!"FAIL SlowPathTest: {label} Program.check failed: {e}")
  let ovfs := Bootstrap.checkLirHasNoNatOverflow prog
  assertCheck ovfs.isEmpty s!"{label}: zero .fail .natOverflow blocks (found {ovfs})" cnt

private def evalBinOp (label : String) (prog : Lir.Program) (opIdx : Nat)
    (mem : Memory) (ctx wa wb : Word) (expectSlow : Bool) (expectFastWord : Word)
    (cnt : IO.Ref Nat) : IO Unit := do
  match Lir.eval prog 500 [wa, wb] mem ctx with
  | .resource .natOverflow =>
    throw (IO.userError s!"FAIL SlowPathTest: {label}: returned .resource .natOverflow!")
  | .ok ([res], mem') =>
    let canary := mem'.read64 (ctx + 16)
    if expectSlow then
      assertCheck (res == slowSentinel opIdx) s!"{label}: returned slow sentinel" cnt
      assertCheck (canary == 2) s!"{label}: slow stub invoked (canary == 2)" cnt
      assertCheck (mem'.read64 ctx == wa && mem'.read64 (ctx + 8) == wb)
        s!"{label}: slow stub received exact unmodified (wa, wb)" cnt
    else
      assertCheck (canary == 0) s!"{label}: fast path bypassed slow stub (canary == 0)" cnt
      assertCheck (res == expectFastWord) s!"{label}: fast result {res} == {expectFastWord}" cnt
  | other =>
    throw (IO.userError s!"FAIL SlowPathTest: {label}: unexpected Lir.eval outcome {renderOutcome other}")

private def evalUnOp (label : String) (prog : Lir.Program) (opIdx : Nat)
    (mem : Memory) (ctx wa : Word) (expectSlow : Bool) (expectFastWord : Word)
    (cnt : IO.Ref Nat) : IO Unit := do
  match Lir.eval prog 200 [wa] mem ctx with
  | .resource .natOverflow =>
    throw (IO.userError s!"FAIL SlowPathTest: {label}: returned .resource .natOverflow!")
  | .ok ([res], mem') =>
    let canary := mem'.read64 (ctx + 16)
    if expectSlow then
      assertCheck (res == slowSentinel opIdx) s!"{label}: returned slow sentinel" cnt
      assertCheck (canary == 1) s!"{label}: slow stub invoked (canary == 1)" cnt
      assertCheck (mem'.read64 ctx == wa) s!"{label}: slow stub received exact unmodified wa" cnt
    else
      assertCheck (canary == 0) s!"{label}: fast path bypassed slow stub (canary == 0)" cnt
      assertCheck (res == expectFastWord) s!"{label}: fast result {res} == {expectFastWord}" cnt
  | other =>
    throw (IO.userError s!"FAIL SlowPathTest: {label}: unexpected Lir.eval outcome {renderOutcome other}")

def testLirDispatch (ro : MappedRodataBigs) (cnt : IO.Ref Nat) : IO Unit := do
  let ctx : Word := 0x800000
  let mem := addScratchRegion ro.mem ctx
  let maxSmall := Rt.natLimit - 1 -- 2^63 - 1
  let wBig63 := (ro.addrs.find? (·.1 == 2 ^ 63)).get!.2
  let wBig64 := (ro.addrs.find? (·.1 == 2 ^ 64)).get!.2
  let wBig128 := (ro.addrs.find? (·.1 == 2 ^ 128)).get!.2
  let wBig256 := (ro.addrs.find? (·.1 == 2 ^ 256)).get!.2
  let bigPairs : List (String × Word × Word) :=
    [ ("small-big63", tagNat 42, wBig63)
    , ("big63-small", wBig63, tagNat 7)
    , ("small0-big64", tagNat 0, wBig64)
    , ("big128-small0", wBig128, tagNat 0)
    , ("big63-big256", wBig63, wBig256)
    , ("big256-big128", wBig256, wBig128) ]

  -- Helper to lower any binary `Lam.Prim` via `primitiveBig`
  let lowerBin := fun (op : Lam.Prim) => do
    let fn ← IO.ofExcept <| lowerHarnessFunc op.name [0, 1] 2 3
      (primitiveBig 0 harnessTables 2 op [.v 0, .v 1])
    let prog := mkHarnessProgram fn
    checkProgramWFAndNoOvf op.name prog cnt
    pure prog

  -- 1. natAdd: fast + carry overflow + big operands
  let pAdd ← lowerBin .natAdd
  for (a, b) in [(0, 0), (0, 1), (1, 0), (42, 99), (maxSmall, 0), (2 ^ 62, 2 ^ 62 - 1)] do
    evalBinOp s!"natAdd fast {a}+{b}" pAdd 1 mem ctx (tagNat a) (tagNat b) false (tagNat (a + b)) cnt
  for (a, b) in [(maxSmall, 1), (1, maxSmall), (maxSmall, maxSmall), (2 ^ 62, 2 ^ 62)] do
    evalBinOp s!"natAdd ovf {a}+{b}" pAdd 1 mem ctx (tagNat a) (tagNat b) true 0 cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natAdd {lbl}" pAdd 1 mem ctx wa wb true 0 cnt

  -- 2. natSub: fast + big operands
  let pSub ← lowerBin .natSub
  for (a, b) in [(0, 0), (0, 1), (1, 0), (5, 9), (9, 5), (maxSmall, 1), (maxSmall, maxSmall)] do
    evalBinOp s!"natSub fast {a}-{b}" pSub 2 mem ctx (tagNat a) (tagNat b) false (tagNat (a - b)) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natSub {lbl}" pSub 2 mem ctx wa wb true 0 cnt

  -- 3. natPred & natSuccPeel: fast + big operands
  let fnPred ← IO.ofExcept <| lowerHarnessFunc "natPred" [0] 1 2
    (primitiveBig 0 harnessTables 1 .natPred [.v 0])
  let pPred := mkHarnessProgram fnPred
  checkProgramWFAndNoOvf "natPred" pPred cnt
  let fnPeel ← IO.ofExcept <| lowerHarnessFunc "natSuccPeel" [0] 1 2
    (natSuccPeelBig harnessProcs 1 0)
  let pPeel := mkHarnessProgram fnPeel
  checkProgramWFAndNoOvf "natSuccPeel" pPeel cnt
  for a in [0, 1, 2, 42, maxSmall] do
    evalUnOp s!"natPred fast {a}" pPred 3 mem ctx (tagNat a) false (tagNat (a - 1)) cnt
    evalUnOp s!"natSuccPeel fast {a}" pPeel 3 mem ctx (tagNat a) false (tagNat (a - 1)) cnt
  for (v, w) in ro.addrs do
    evalUnOp s!"natPred big {v}" pPred 3 mem ctx w true 0 cnt
    evalUnOp s!"natSuccPeel big {v}" pPeel 3 mem ctx w true 0 cnt

  -- 4. natMul: fast + widening overflow + big operands
  let pMul ← lowerBin .natMul
  for (a, b) in [(0, 0), (0, maxSmall), (maxSmall, 0), (1, maxSmall), (7, 9), (2 ^ 31, 2 ^ 31), (2 ^ 31, 2 ^ 32 - 1)] do
    evalBinOp s!"natMul fast {a}*{b}" pMul 4 mem ctx (tagNat a) (tagNat b) false (tagNat (a * b)) cnt
  for (a, b) in [(maxSmall, 2), (2, maxSmall), (2 ^ 32, 2 ^ 31), (2 ^ 32, 2 ^ 32), (maxSmall, maxSmall)] do
    evalBinOp s!"natMul ovf {a}*{b}" pMul 4 mem ctx (tagNat a) (tagNat b) true 0 cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natMul {lbl}" pMul 4 mem ctx wa wb true 0 cnt

  -- 5. natDiv & natMod: fast (including div/mod by 0) + big operands
  let pDiv ← lowerBin .natDiv
  let pMod ← lowerBin .natMod
  for (a, b) in [(0, 0), (42, 0), (maxSmall, 0), (0, 7), (42, 1), (42, 5), (maxSmall, 2), (maxSmall, maxSmall)] do
    evalBinOp s!"natDiv fast {a}/{b}" pDiv 5 mem ctx (tagNat a) (tagNat b) false (tagNat (a / b)) cnt
    evalBinOp s!"natMod fast {a}%{b}" pMod 6 mem ctx (tagNat a) (tagNat b) false (tagNat (a % b)) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natDiv {lbl}" pDiv 5 mem ctx wa wb true 0 cnt
    evalBinOp s!"natMod {lbl}" pMod 6 mem ctx wa wb true 0 cnt

  -- 6. Comparisons: natBeq, natBle, natBlt
  let pBeq ← lowerBin .natBeq
  let pBle ← lowerBin .natBle
  let pBlt ← lowerBin .natBlt
  let bWord := fun b => if b then boolTrueWord else boolFalseWord
  for (a, b) in [(0, 0), (0, 1), (1, 0), (42, 42), (42, 43), (maxSmall - 1, maxSmall), (maxSmall, maxSmall)] do
    evalBinOp s!"natBeq fast {a}=={b}" pBeq 7 mem ctx (tagNat a) (tagNat b) false (bWord (a == b)) cnt
    evalBinOp s!"natBle fast {a}<={b}" pBle 8 mem ctx (tagNat a) (tagNat b) false (bWord (decide (a ≤ b))) cnt
    evalBinOp s!"natBlt fast {a}<{b}" pBlt 9 mem ctx (tagNat a) (tagNat b) false (bWord (decide (a < b))) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natBeq {lbl}" pBeq 7 mem ctx wa wb true 0 cnt
    evalBinOp s!"natBle {lbl}" pBle 8 mem ctx wa wb true 0 cnt
    evalBinOp s!"natBlt {lbl}" pBlt 9 mem ctx wa wb true 0 cnt

  -- 7. Bitwise: natLand, natLor, natXor
  let pLand ← lowerBin .natLand
  let pLor ← lowerBin .natLor
  let pXor ← lowerBin .natXor
  for (a, b) in [(0, 0), (0, maxSmall), (0x5555, 0x3333), (maxSmall, 0xFF00FF), (maxSmall, maxSmall)] do
    evalBinOp s!"natLand fast {a}&&&{b}" pLand 10 mem ctx (tagNat a) (tagNat b) false (tagNat (a &&& b)) cnt
    evalBinOp s!"natLor fast {a}|||{b}" pLor 11 mem ctx (tagNat a) (tagNat b) false (tagNat (a ||| b)) cnt
    evalBinOp s!"natXor fast {a}^^^{b}" pXor 12 mem ctx (tagNat a) (tagNat b) false (tagNat (a ^^^ b)) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natLand {lbl}" pLand 10 mem ctx wa wb true 0 cnt
    evalBinOp s!"natLor {lbl}" pLor 11 mem ctx wa wb true 0 cnt
    evalBinOp s!"natXor {lbl}" pXor 12 mem ctx wa wb true 0 cnt

  -- 8. Shifts: natShl (fast + overflow + big) and natShr (fast + big)
  let pShl ← lowerBin .natShl
  let pShr ← lowerBin .natShr
  for (a, s) in [(0, 0), (0, 64), (0, maxSmall), (1, 0), (1, 62), (7, 10), (maxSmall, 0)] do
    let expShl := if a == 0 then 0 else a * 2 ^ s
    evalBinOp s!"natShl fast {a}<<<{s}" pShl 13 mem ctx (tagNat a) (tagNat s) false (tagNat expShl) cnt
  for (a, s) in [(1, 63), (1, 64), (1, 100), (2, 62), (maxSmall, 1), (3, 62)] do
    evalBinOp s!"natShl ovf {a}<<<{s}" pShl 13 mem ctx (tagNat a) (tagNat s) true 0 cnt
  for (a, s) in [(0, 0), (0, 100), (maxSmall, 0), (maxSmall, 1), (maxSmall, 62), (maxSmall, 63), (maxSmall, 64), (maxSmall, maxSmall)] do
    let expShr := if s ≥ 64 then 0 else a / 2 ^ s
    evalBinOp s!"natShr fast {a}>>>{s}" pShr 14 mem ctx (tagNat a) (tagNat s) false (tagNat expShr) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natShl {lbl}" pShl 13 mem ctx wa wb true 0 cnt
    evalBinOp s!"natShr {lbl}" pShr 14 mem ctx wa wb true 0 cnt

  -- 9. natPow (via `Rt.Procs.natPowBig 15`): fast + exponent/product overflow + big operands
  let pPow ← lowerBin .natPow
  for (a, e) in [(0, 0), (0, 1), (0, maxSmall), (1, 0), (1, maxSmall), (2, 0), (2, 1), (2, 62), (3, 39), (maxSmall, 0), (maxSmall, 1)] do
    let expPow := if e == 0 then 1 else if a ≤ 1 then a else a ^ e
    evalBinOp s!"natPow fast {a}^{e}" pPow 15 mem ctx (tagNat a) (tagNat e) false (tagNat expPow) cnt
  for (a, e) in [(2, 63), (2, 64), (3, 40), (2 ^ 32, 2), (maxSmall, 2), (2, maxSmall)] do
    evalBinOp s!"natPow ovf {a}^{e}" pPow 15 mem ctx (tagNat a) (tagNat e) true 0 cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natPow {lbl}" pPow 15 mem ctx wa wb true 0 cnt

  -- 10. natGcd (via `Rt.Procs.natGcdBig 16`): fast + big operands
  let pGcd ← lowerBin .natGcd
  for (a, b) in [(0, 0), (0, 42), (42, 0), (48, 18), (1071, 462), (maxSmall, maxSmall), (maxSmall, 7)] do
    evalBinOp s!"natGcd fast gcd({a},{b})" pGcd 16 mem ctx (tagNat a) (tagNat b) false (tagNat (Nat.gcd a b)) cnt
  for (lbl, wa, wb) in bigPairs do
    evalBinOp s!"natGcd {lbl}" pGcd 16 mem ctx wa wb true 0 cnt

  -- 11. End-to-end slow-path readback + `BigNat.Entry` semantic bridge check:
  -- For captured slow-path arguments `(wa, wb)`, decode via `readbackBigNat` and check `BigNat.Entry`
  for (lbl, wa, wb) in bigPairs do
    match Lir.eval pAdd 200 [wa, wb] mem ctx with
    | .ok ([res], mem') =>
      assertCheck (res == slowSentinel 1) s!"bridge add {lbl}: dispatched" cnt
      let some na := readbackBigNat mem' (mem'.read64 ctx)
        | throw (IO.userError s!"FAIL SlowPathTest: bridge readback wa failed ({lbl})")
      let some nb := readbackBigNat mem' (mem'.read64 (ctx + 8))
        | throw (IO.userError s!"FAIL SlowPathTest: bridge readback wb failed ({lbl})")
      let rAdd := Entry.add (SlowNat.ofNat na) (SlowNat.ofNat nb)
      let rMul := Entry.mul (SlowNat.ofNat na) (SlowNat.ofNat nb)
      let rGcd := Entry.gcd (SlowNat.ofNat na) (SlowNat.ofNat nb)
      assertCheck (isCanonical rAdd && rAdd.val == na + nb) s!"bridge add exact ({lbl})" cnt
      assertCheck (isCanonical rMul && rMul.val == na * nb) s!"bridge mul exact ({lbl})" cnt
      assertCheck (isCanonical rGcd && rGcd.val == Nat.gcd na nb) s!"bridge gcd exact ({lbl})" cnt
    | other => throw (IO.userError s!"FAIL SlowPathTest: bridge {lbl}: {renderOutcome other}")

/-! ## Part 5: Audit Remediation Regression Tests (C-2, C-3, C-4, M-16b, L-10) -/

private def addHeapRegion (mem : Memory) (regionBase : Word) (regionSize : Nat) : Memory :=
  let endAddr := regionBase + UInt64.ofNat regionSize
  let ctx := regionBase + UInt64.ofNat Rt.ctxOffset
  let mem1 : Memory :=
    { mem with
      readable := fun a => mem.readable a || (regionBase ≤ a && a < endAddr)
      writable := fun a => mem.writable a || (regionBase ≤ a && a < endAddr) }
  let mem2 := mem1.write64 (ctx - 40) (regionBase + UInt64.ofNat Rt.ctxBlockBytes)
  mem2.write64 (ctx - 32) endAddr

/-- Write an immortal 1-scalar-word `box64` cell (`tag = 0, nobj = 0, rc = 0x80000000`,
payload `v` at `+8`) at `addr` in `mem`. -/
private def writeBox64Cell (mem : Memory) (addr v : Word) : Memory :=
  let mem1 : Memory :=
    { mem with
      readable := fun a => mem.readable a || (addr ≤ a && a < addr + 16)
      writable := fun a => mem.writable a || (addr ≤ a && a < addr + 16) }
  let mem2 := mem1.write64 addr (Rt.immortalHeader 0 0)
  mem2.write64 (addr + 8) v

private def testAuditRegressions (cnt : IO.Ref Nat) : IO Unit := do
  -- Build static .rodata BigNats for C-2 / C-3 / C-4 regression boundaries
  let big63 : Nat := 2 ^ 63
  let big64 : Nat := 2 ^ 64
  let big64Plus1 : Nat := 2 ^ 64 + 1
  let big64Plus5 : Nat := 2 ^ 64 + 5
  let big64Plus63 : Nat := 2 ^ 64 + 2 ^ 63
  let tbl0 := RodataTable.empty
  let (tbl2, off64) := addBigNatLiteral tbl0 "reg_big64" big64
  let (tbl3, off64p1) := addBigNatLiteral tbl2 "reg_big64p1" big64Plus1
  let (tbl4, off64p5) := addBigNatLiteral tbl3 "reg_big64p5" big64Plus5
  let (tbl, off64p63) := addBigNatLiteral tbl4 "reg_big64p63" big64Plus63
  let roBase : Word := 0x400000
  let w64 := roBase + UInt64.ofNat off64
  let w64p1 := roBase + UInt64.ofNat off64p1
  let w64p5 := roBase + UInt64.ofNat off64p5
  let w64p63 := roBase + UInt64.ofNat off64p63
  let boxAddr63 : Word := 0x600000
  let boxAddr100 : Word := 0x600020
  let boxAddr63p5 : Word := 0x600040
  let regionBase : Word := 0x800000
  let ctx : Word := regionBase + UInt64.ofNat Rt.ctxOffset
  let baseMem :=
    let m0 := mapRodata Memory.unmapped roBase tbl.bytes
    let m1 := writeBox64Cell m0 boxAddr63 (UInt64.ofNat (2 ^ 63))
    let m2 := writeBox64Cell m1 boxAddr100 100
    let m3 := writeBox64Cell m2 boxAddr63p5 (UInt64.ofNat (2 ^ 63 + 5))
    addHeapRegion m3 regionBase 0x20000

  let rtTables : Rt.Lower.Tables :=
    { ctors := []
      known := default
      bools := some (boolTrueWord, boolFalseWord)
      natPow := harnessProcs.pow
      natGcd := harnessProcs.gcd }

  -- =========================================================================
  -- C-2: Strict `cmpIsStrictWord64` (NO silent mod-2^64 Nat comparison truncation!)
  -- =========================================================================
  let fcTobjWord : Fir.Rep.FunCert :=
    { params := [.tobj, .word], ret := .tobj
      vars := (Src.NatMap.leaf.insert 0 .tobj).insert 1 .word |>.insert 2 .tobj }
  let fcObjObj : Fir.Rep.FunCert :=
    { params := [.obj, .obj], ret := .tobj
      vars := (Src.NatMap.leaf.insert 0 .obj).insert 1 .obj |>.insert 2 .tobj }
  let fcWordWord : Fir.Rep.FunCert :=
    { params := [.word, .word], ret := .tobj
      vars := (Src.NatMap.leaf.insert 0 .word).insert 1 .word |>.insert 2 .tobj }

  assertCheck (!cmpIsStrictWord64 fcTobjWord (.var 0) (.var 1))
    "C-2: cmpIsStrictWord64 rejects (.tobj, .word)" cnt
  assertCheck (!cmpIsStrictWord64 fcObjObj (.var 0) (.var 1))
    "C-2: cmpIsStrictWord64 rejects (.obj, .obj)" cnt
  assertCheck (!cmpIsStrictWord64 fcTobjWord (.var 0) (.lit (.nat 0)))
    "C-2: cmpIsStrictWord64 rejects (.tobj, .lit 0)" cnt
  assertCheck (!cmpIsStrictWord64 fcWordWord (.var 0) (.lit (.nat (2 ^ 64))))
    "C-2: cmpIsStrictWord64 rejects (.word, .lit 2^64)" cnt
  assertCheck (cmpIsStrictWord64 fcWordWord (.var 0) (.var 1))
    "C-2: cmpIsStrictWord64 accepts (.word, .word)" cnt
  assertCheck (cmpIsStrictWord64 fcWordWord (.var 0) (.lit (.nat (2 ^ 63))))
    "C-2: cmpIsStrictWord64 accepts (.word, .lit 2^63)" cnt

  -- C-2 live LIR eval: (2^64 + 2^63) == 2^63 (.tobj vs .word) MUST dispatch slow beq (NOT true!)
  let fnBeqTW ← IO.ofExcept <| lowerHarnessFunc "c2_beq_tw" [0, 1] 2 3
    (primitiveRepBig 0 rtTables harnessProcs fcTobjWord {} {} 2 .natBeq [.var 0, .var 1])
  let pBeqTW := mkHarnessProgram fnBeqTW
  checkProgramWFAndNoOvf "c2_beq_tw" pBeqTW cnt
  match Lir.eval pBeqTW 500 [w64p63, UInt64.ofNat (2 ^ 63)] baseMem ctx with
  | .ok ([res], mem') =>
    assertCheck (res == slowSentinel 7) "C-2: (2^64+2^63)==2^63 (.tobj,.word) dispatches slow beq" cnt
    let some na := readbackBigNat mem' (mem'.read64 ctx)
      | throw (IO.userError "FAIL SlowPathTest: C-2 beq_tw readback arg0")
    let some nb := readbackBigNat mem' (mem'.read64 (ctx + 8))
      | throw (IO.userError "FAIL SlowPathTest: C-2 beq_tw readback arg1")
    assertCheck (na == big64Plus63 && nb == big63 && !Entry.beq (SlowNat.ofNat na) (SlowNat.ofNat nb))
      s!"C-2: (2^64+2^63)==2^63 exact args ({na}, {nb}) -> false" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-2 beq_tw: {renderOutcome other}")

  -- C-2 live LIR eval: (2^64 + 1) < 2^63 (.tobj vs .word) MUST dispatch slow blt (NOT true!)
  let fnBltTW ← IO.ofExcept <| lowerHarnessFunc "c2_blt_tw" [0, 1] 2 3
    (primitiveRepBig 0 rtTables harnessProcs fcTobjWord {} {} 2 .natBlt [.var 0, .var 1])
  let pBltTW := mkHarnessProgram fnBltTW
  checkProgramWFAndNoOvf "c2_blt_tw" pBltTW cnt
  match Lir.eval pBltTW 500 [w64p1, UInt64.ofNat (2 ^ 63)] baseMem ctx with
  | .ok ([res], mem') =>
    assertCheck (res == slowSentinel 9) "C-2: (2^64+1)<2^63 (.tobj,.word) dispatches slow blt" cnt
    let some na := readbackBigNat mem' (mem'.read64 ctx)
      | throw (IO.userError "FAIL SlowPathTest: C-2 blt_tw readback arg0")
    let some nb := readbackBigNat mem' (mem'.read64 (ctx + 8))
      | throw (IO.userError "FAIL SlowPathTest: C-2 blt_tw readback arg1")
    assertCheck (na == big64Plus1 && nb == big63 && !Entry.blt (SlowNat.ofNat na) (SlowNat.ofNat nb))
      s!"C-2: (2^64+1)<2^63 exact args ({na}, {nb}) -> false" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-2 blt_tw: {renderOutcome other}")

  -- C-2 live LIR eval: (2^64 + 2^63) == box64(2^63) (.obj vs .obj) normalizes box64 via objToNatVal
  let fnBeqOO ← IO.ofExcept <| lowerHarnessFunc "c2_beq_oo" [0, 1] 2 3
    (primitiveRepBig 0 rtTables harnessProcs fcObjObj {} {} 2 .natBeq [.var 0, .var 1])
  let pBeqOO := mkHarnessProgram fnBeqOO
  checkProgramWFAndNoOvf "c2_beq_oo" pBeqOO cnt
  match Lir.eval pBeqOO 500 [w64p63, boxAddr63] baseMem ctx with
  | .ok ([res], mem') =>
    assertCheck (res == slowSentinel 7) "C-2: (2^64+2^63)==box64(2^63) (.obj,.obj) dispatches slow beq" cnt
    let some na := readbackBigNat mem' (mem'.read64 ctx)
      | throw (IO.userError "FAIL SlowPathTest: C-2 beq_oo readback arg0")
    let some nb := readbackBigNat mem' (mem'.read64 (ctx + 8))
      | throw (IO.userError "FAIL SlowPathTest: C-2 beq_oo readback arg1")
    assertCheck (na == big64Plus63 && nb == big63 && !Entry.beq (SlowNat.ofNat na) (SlowNat.ofNat nb))
      s!"C-2: (.obj,.obj) exact args ({na}, {nb}) -> false" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-2 beq_oo: {renderOutcome other}")

  -- C-2 positive control: strict (.word, .word) still uses fast direct select (canary == 0)
  let fnBeqWW ← IO.ofExcept <| lowerHarnessFunc "c2_beq_ww" [0, 1] 2 3
    (primitiveRepBig 0 rtTables harnessProcs fcWordWord {} {} 2 .natBeq [.var 0, .var 1])
  let pBeqWW := mkHarnessProgram fnBeqWW
  checkProgramWFAndNoOvf "c2_beq_ww" pBeqWW cnt
  evalBinOp "C-2 strict (.word,.word) 2^63==2^63 fast" pBeqWW 7 baseMem ctx
    (UInt64.ofNat (2 ^ 63)) (UInt64.ofNat (2 ^ 63)) false boolTrueWord cnt

  -- =========================================================================
  -- C-3: `toRawIndexBig` BigNat index/slice/capacity saturation + L-10 getBang kind assert
  -- =========================================================================
  let arrBase : Lir.FunId := 1
  let arrFuncs := Rt.Rc.Array.extendedArrayRuntimeFuncs arrBase 0 1
  let mkArrProg (fn : Lir.Func) : Lir.Program :=
    { funcs := (#[fn] ++ arrFuncs.toArray), main := 0 }
  let mkDummyCfgFun (nparams : Nat) : Cfg.Fun :=
    { key := .const 0 []
      sig := default
      vars := nparams
      blocks := [{ params := (List.range nparams).map fun i => (i, Own.PSig.plain .obj)
                   term := .trap }] }
  -- Allocate a 3-element boxed array #[10, 20, 30] and 3-byte ByteArray #[10, 20, 30]
  let arrRtProg : Lir.Program :=
    { funcs := (Rt.Rc.Array.extendedArrayRuntimeFuncs 0 0 1).toArray, main := 0 }
  let evalRt (fid : Lir.FunId) (args : List Word) (m : Memory) : IO (Word × Memory) := do
    match Lir.eval { arrRtProg with main := fid } 5000 args m ctx with
    | .ok ([r], m') => pure (r, m')
    | other => throw (IO.userError s!"FAIL SlowPathTest: evalRt({fid}): {renderOutcome other}")
  let (a0, mA) ← evalRt Rt.Rc.Array.fnEmptyCapBoxed [4] baseMem
  let (a1, mA) ← evalRt Rt.Rc.Array.fnPushBoxed [a0, tagNat 10] mA
  let (a2, mA) ← evalRt Rt.Rc.Array.fnPushBoxed [a1, tagNat 20] mA
  let (arrPtr, mArr) ← evalRt Rt.Rc.Array.fnPushBoxed [a2, tagNat 30] mA

  let (b0, mB) ← evalRt Rt.Rc.Array.fnByteEmptyCap [4] mArr
  let (b1, mB) ← evalRt Rt.Rc.Array.fnBytePush [b0, 10] mB
  let (b2, mB) ← evalRt Rt.Rc.Array.fnBytePush [b1, 20] mB
  let (baPtr, mArr) ← evalRt Rt.Rc.Array.fnBytePush [b2, 30] mB

  -- C-3a: arr.get (2^64) MUST trap (OOB), NOT return arr[0] = 10!
  let fcGet : Fir.Rep.FunCert := { params := [.obj, .tobj], ret := .tobj }
  let fnGet ← IO.ofExcept <| (arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 2) fcGet
    { op := .get, kind := .boxed, argIdx := [0, 1] } .internal).mapError (·.render)
  let pGet := mkArrProg fnGet
  checkProgramWFAndNoOvf "c3_arr_get" pGet cnt
  match Lir.eval pGet 5000 [arrPtr, w64] mArr ctx with
  | .trap => assertCheck true "C-3: arr.get (2^64) traps OOB" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-3 arr.get (2^64) expected trap, got {renderOutcome other}")

  -- C-3b: arr.set (2^64 + 1) 999 MUST be a no-op (NOT overwrite arr[1] = 20)!
  let fcSet : Fir.Rep.FunCert := { params := [.obj, .tobj, .tobj], ret := .obj }
  let fnSet ← IO.ofExcept <| (arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 3) fcSet
    { op := .set, kind := .boxed, argIdx := [0, 1, 2] } .internal).mapError (·.render)
  let pSet := mkArrProg fnSet
  checkProgramWFAndNoOvf "c3_arr_set" pSet cnt
  match Lir.eval pSet 5000 [arrPtr, w64p1, tagNat 999] mArr ctx with
  | .ok ([arrAfter], mAfter) =>
    let (v1, _) ← evalRt Rt.Rc.Array.fnGetWord [arrAfter, 1] mAfter
    assertCheck (v1 == tagNat 20)
      s!"C-3: arr.set (2^64+1) preserved arr[1]==20 (got {v1 >>> 1})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-3 arr.set (2^64+1): {renderOutcome other}")

  -- C-3c: arr.extract 0 (2^64) MUST return full 3-element array (NOT empty #[])!
  let fcExt : Fir.Rep.FunCert := { params := [.obj, .tobj, .tobj], ret := .obj }
  let fnExt ← IO.ofExcept <| (arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 3) fcExt
    { op := .extract, kind := .boxed, argIdx := [0, 1, 2] } .internal).mapError (·.render)
  let pExt := mkArrProg fnExt
  checkProgramWFAndNoOvf "c3_arr_extract" pExt cnt
  match Lir.eval pExt 5000 [arrPtr, tagNat 0, w64] mArr ctx with
  | .ok ([extArr], mExt) =>
    let (sz, _) ← evalRt Rt.Rc.Array.fnSize [extArr] mExt
    let (v0, _) ← evalRt Rt.Rc.Array.fnGetWord [extArr, 0] mExt
    let (v2, _) ← evalRt Rt.Rc.Array.fnGetWord [extArr, 2] mExt
    assertCheck (sz == 3 && v0 == tagNat 10 && v2 == tagNat 30)
      s!"C-3: arr.extract 0 (2^64) returned full 3-elem array (sz={sz})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-3 arr.extract 0 (2^64): {renderOutcome other}")

  -- C-3d: arr.emptyCap (2^64) MUST fail .heap (NOT allocate 0-cap array)!
  let fcCap : Fir.Rep.FunCert := { params := [.tobj], ret := .obj }
  let fnCap ← IO.ofExcept <| (arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 1) fcCap
    { op := .emptyCap, kind := .boxed, argIdx := [0] } .internal).mapError (·.render)
  let pCap := mkArrProg fnCap
  checkProgramWFAndNoOvf "c3_arr_emptyCap" pCap cnt
  match Lir.eval pCap 5000 [w64] mArr ctx with
  | .resource .heap => assertCheck true "C-3: arr.emptyCap (2^64) fails .heap" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-3 emptyCap (2^64) expected .resource .heap, got {renderOutcome other}")

  -- C-3e: ba.getBang (2^64) MUST return 0 (OOB default), NOT ba[0] = 10!
  let fnGB ← IO.ofExcept <| (arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 2) fcGet
    { op := .getBang, kind := .bytes, argIdx := [0, 1] } .internal).mapError (·.render)
  let pGB := mkArrProg fnGB
  checkProgramWFAndNoOvf "c3_ba_getBang" pGB cnt
  match Lir.eval pGB 5000 [baPtr, w64] mArr ctx with
  | .ok ([res], _) =>
    assertCheck (res == tagNat 0) s!"C-3: ba.getBang (2^64) returned 0 (got {res >>> 1})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-3 ba.getBang (2^64): {renderOutcome other}")

  -- L-10: getBang with non-.bytes kind MUST be rejected by both arrayPrimFuncBig & LowerRep.arrayPrimFunc
  assertCheck ((arrayPrimFuncBig arrBase 0 (mkDummyCfgFun 2) fcGet
    { op := .getBang, kind := .boxed, argIdx := [0, 1] } .internal).isOk == false)
    "L-10: arrayPrimFuncBig rejects .getBang on .boxed" cnt
  assertCheck ((Rt.LowerRep.arrayPrimFunc arrBase 0 (mkDummyCfgFun 2) fcGet
    { op := .getBang, kind := .limbs, argIdx := [0, 1] } .internal).isOk == false)
    "L-10: LowerRep.arrayPrimFunc rejects .getBang on .limbs" cnt

  -- =========================================================================
  -- C-4: Narrow-word (.w8) .word/.obj conversions & .word .w64 (.convert .w8) into .obj
  -- =========================================================================
  -- C-4a: UInt8.add on (.word 200, .obj box64(100)) -> tagNat 44 (no segfault / OOB read!)
  let fcWordObj : Fir.Rep.FunCert :=
    { params := [.word, .obj], ret := .tobj
      vars := (Src.NatMap.leaf.insert 0 .word).insert 1 .obj |>.insert 2 .tobj }
  let fnU8AddBig ← IO.ofExcept <| lowerHarnessFunc "c4_u8_add_big" [0, 1] 2 3
    (primitiveRepBig 0 rtTables harnessProcs fcWordObj {} {} 2 (.word .w8 .add) [.var 0, .var 1])
  let pU8AddBig := mkHarnessProgram fnU8AddBig
  checkProgramWFAndNoOvf "c4_u8_add_big" pU8AddBig cnt
  match Lir.eval pU8AddBig 500 [200, boxAddr100] baseMem ctx with
  | .ok ([res], _) =>
    assertCheck (res == tagNat 44) s!"C-4: LowerBig UInt8.add(.word 200, .obj 100) == 44 (got {res})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-4 LowerBig u8_add: {renderOutcome other}")

  let fnU8AddRep ← IO.ofExcept <| lowerHarnessFunc "c4_u8_add_rep" [0, 1] 2 3 do
    let _ ← Rt.LowerRep.primitiveRep 0 rtTables fcWordObj 2 (.word .w8 .add) [.var 0, .var 1]
    pure ()
  match Lir.eval { funcs := #[fnU8AddRep], main := 0 } 500 [200, boxAddr100] baseMem ctx with
  | .ok ([res], _) =>
    assertCheck (res == tagNat 44) s!"C-4: LowerRep UInt8.add(.word 200, .obj 100) == 44 (got {res})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-4 LowerRep u8_add: {renderOutcome other}")

  -- C-4b: UInt8.ofNat on .word (2^63+5), .obj box64(2^63+5), and .tobj BigNat(2^64+5) -> tagNat 5
  let fcOneW : Fir.Rep.FunCert :=
    { params := [.word], ret := .tobj, vars := (Src.NatMap.leaf.insert 0 .word).insert 1 .tobj }
  let fcOneO : Fir.Rep.FunCert :=
    { params := [.obj], ret := .tobj, vars := (Src.NatMap.leaf.insert 0 .obj).insert 1 .tobj }
  let fcOneT : Fir.Rep.FunCert :=
    { params := [.tobj], ret := .tobj, vars := (Src.NatMap.leaf.insert 0 .tobj).insert 1 .tobj }
  for (lbl, fc, arg) in [ ("word", fcOneW, UInt64.ofNat (2 ^ 63 + 5))
                        , ("obj-box64", fcOneO, boxAddr63p5)
                        , ("tobj-bignat", fcOneT, w64p5) ] do
    let fnOfN ← IO.ofExcept <| lowerHarnessFunc s!"c4_u8_ofNat_{lbl}" [0] 1 2
      (primitiveRepBig 0 rtTables harnessProcs fc {} {} 1 (.word .w8 .ofNat) [.var 0])
    let pOfN := mkHarnessProgram fnOfN
    checkProgramWFAndNoOvf s!"c4_u8_ofNat_{lbl}" pOfN cnt
    match Lir.eval pOfN 500 [arg] baseMem ctx with
    | .ok ([res], _) =>
      assertCheck (res == tagNat 5) s!"C-4: UInt8.ofNat ({lbl}) == 5 (got {res})" cnt
    | other => throw (IO.userError s!"FAIL SlowPathTest: C-4 u8_ofNat ({lbl}): {renderOutcome other}")

  -- C-4c: UInt64.toUInt8 (.word .w64 (.convert .w8)) into rx == .obj MUST emit odd retag, NEVER box64!
  let fcConvObj : Fir.Rep.FunCert :=
    { params := [.word], ret := .obj, vars := (Src.NatMap.leaf.insert 0 .word).insert 1 .obj }
  let fnConvBig ← IO.ofExcept <| lowerHarnessFunc "c4_conv_big" [0] 1 2
    (primitiveRepBig 0 rtTables harnessProcs fcConvObj {} {} 1 (.word .w64 (.convert .w8)) [.var 0])
  let pConvBig := mkHarnessProgram fnConvBig
  checkProgramWFAndNoOvf "c4_conv_big" pConvBig cnt
  let bumpBefore := baseMem.read64 (ctx - 40)
  match Lir.eval pConvBig 500 [0x123456789ABCDEF5] baseMem ctx with
  | .ok ([res], mem') =>
    assertCheck (res == tagNat 0xF5 && (res &&& 1) == 1 && mem'.read64 (ctx - 40) == bumpBefore)
      s!"C-4: LowerBig UInt64.toUInt8 -> .obj emits odd tagged immediate 0xF5 (zero alloc, got {res})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-4 LowerBig conv: {renderOutcome other}")

  let fnConvRep ← IO.ofExcept <| lowerHarnessFunc "c4_conv_rep" [0] 1 2 do
    let _ ← Rt.LowerRep.primitiveRep 0 rtTables fcConvObj 1 (.word .w64 (.convert .w8)) [.var 0]
    pure ()
  match Lir.eval { funcs := #[fnConvRep], main := 0 } 500 [0x123456789ABCDEF5] baseMem ctx with
  | .ok ([res], mem') =>
    assertCheck (res == tagNat 0xF5 && (res &&& 1) == 1 && mem'.read64 (ctx - 40) == bumpBefore)
      s!"C-4: LowerRep UInt64.toUInt8 -> .obj emits odd tagged immediate 0xF5 (zero alloc, got {res})" cnt
  | other => throw (IO.userError s!"FAIL SlowPathTest: C-4 LowerRep conv: {renderOutcome other}")

  -- =========================================================================
  -- M-16b: `Fir.Rep.inferWithArrays` must NOT assign `.word` to Nat literal >= 2^64
  -- =========================================================================
  let bigLitFun : Fir.Fun :=
    { key := .const 0 []
      params := []
      body := .ret (.lit (.nat (2 ^ 64))) }
  let bigLitFir : Fir.Program :=
    { funs := Src.NatMap.ofDense [bigLitFun]
      size := 1
      exports := [0]
      ctors := []
      known := default }
  let bigLitCert := Fir.Rep.inferWithArrays bigLitFir {}
  assertCheck ((bigLitCert.funCert 0).ret != .word)
    s!"M-16b: Nat literal 2^64 not assigned .word (got {reprStr (bigLitCert.funCert 0).ret})" cnt
  assertCheck (Fir.Rep.checkWithArrays bigLitFir bigLitCert)
    "M-16b: Fir.Rep.checkWithArrays accepts Nat literal 2^64 cert" cnt

  -- A literal can be passed directly as a word, but its stored copy here is
  -- tagged. The shared identity helper must accept both representations.
  let mixedCaller : Fir.Fun := {
    key := .const 0 [], params := [], vars := 3
    body := .bind 0 (.arg (.lit (.nat 1)))
      (.bind 1 (.call 1 [.lit (.nat (2 ^ 63))])
        (.bind 2 (.call 1 [.var 0]) (.ret (.var 2)))) }
  let identity : Fir.Fun := {
    key := .const 1 [], params := [(0, .tobj)], vars := 1, body := .ret (.var 0) }
  let mixed := { bigLitFir with funs := Src.NatMap.ofDense [mixedCaller, identity], size := 2 }
  let cert := Fir.Rep.inferWithArrays mixed { arrayKind := .limbs }
  assertCheck (Fir.Rep.checkWithArrays mixed cert && (cert.funCert 1).params == [.obj])
    "limb inference propagates tagged copies into a mixed word argument" cnt

  let wrappers : List Fir.Fun := (List.range 20).map fun i =>
    { key := .const i [], params := [], body := .tcall (i + 1) [] }
  let wordResult := { bigLitFun with key := .const 20 [], body := .ret (.lit (.nat (2 ^ 63))) }
  let chain := { bigLitFir with funs := Src.NatMap.ofDense (wrappers ++ [wordResult]), size := 21 }
  let cert := Fir.Rep.inferWithArrays chain { arrayKind := .limbs }
  assertCheck (Fir.Rep.checkWithArrays chain cert && (cert.funCert 0).ret == .word)
    "limb inference propagates a word result through twenty tail calls" cnt

/-! ## Part 6: Certified `Recheck.BigNatReplay` End-to-End, JSON Codec & Tamper Controls -/

private def mkTestCompiledBigNatLib : CompiledBigNatLib :=
  let coreOps : List (SlowPathOp × Nat) :=
    [ (.add, 2), (.sub, 2), (.pred, 1), (.mul, 2), (.div, 2), (.mod, 2)
    , (.pow, 2), (.gcd, 2), (.beq, 2), (.ble, 2), (.blt, 2)
    , (.land, 2), (.lor, 2), (.xor, 2), (.shiftLeft, 2), (.shiftRight, 2) ]
  let funcs : List Lir.Func := coreOps.map fun (op, arity) =>
    { name := s!"test_bn_{op.key}"
      params := List.range arity
      results := 1
      blocks := #[{ term := .ret [.imm 1] }]
      conv := .internal }
  let entries : List (SlowPathOp × Lir.FunId) :=
    coreOps.zipIdx.map fun ((op, _), i) => (op, i)
  { funcs
    entries
    smallTag := 0
    bigTag := 1
    smallFieldRep := .obj
    optNoneTag := 0
    optSomeTag := 1
    boolFalseTag := 0
    boolTrueTag := 1
    rawNatOverflowCount := 0 }

private def containsBytes (haystack needle : ByteArray) : Bool :=
  if needle.size == 0 then true
  else if haystack.size < needle.size then false
  else
    (List.range (haystack.size - needle.size + 1)).any fun off =>
      (List.range needle.size).all fun i => haystack[off + i]! == needle[i]!

def testCertifiedBigNatReplay (cnt : IO.Ref Nat) : IO Unit := do
  let lib := mkTestCompiledBigNatLib
  let d1 := Recheck.BigNatReplay.bigNatLibDigest lib
  let d2 := Recheck.BigNatReplay.bigNatLibDigest lib
  assertCheck (d1 == d2) "BigNatReplay: bigNatLibDigest deterministic" cnt
  let libDiffTag := { lib with smallTag := 2 }
  assertCheck (Recheck.BigNatReplay.bigNatLibDigest libDiffTag != d1)
    "BigNatReplay: bigNatLibDigest sensitive to tag change" cnt
  let libDiffFn := { lib with funcs := lib.funcs.map fun f => { f with name := f.name ++ "_mut" } }
  assertCheck (Recheck.BigNatReplay.bigNatLibDigest libDiffFn != d1)
    "BigNatReplay: bigNatLibDigest sensitive to function body change" cnt

  -- Load real K1 fixture (`Scalar.factorial`, `Scalar.tailfib`)
  let ixeBytes ← IO.FS.readBinFile "fixtures/corpus/phase1-scalar/scalar.ixe"
  let eqText ← IO.FS.readFile "fixtures/corpus/phase1-scalar/scalar.equations.json"
  let eqJson ← IO.ofExcept (Lean.Json.parse eqText)
  let inp ← IO.ofExcept <|
    (Recheck.ingress ixeBytes eqJson ["Scalar.factorial", "Scalar.tailfib"]).mapError (·.render)
  let cfg : Recheck.Config := { names := ["factorial", "tailfib"] }

  -- Mode A (unoptimized), Mode B (opt + explicit ProgPlan), Mode C (opt + validateCert)
  let modes : List (String × Bool × Bool × UInt32) :=
    [ ("unopt", false, false, 1)
    , ("opt-plan", true, true, Recheck.optPassPolicy)
    , ("opt-validate", true, false, Recheck.optPassPolicy) ]
  let mut savedOptCert? : Option Recheck.BigNatReplay.BigNatReplayCert := none
  let mut savedUnoptCert? : Option Recheck.BigNatReplay.BigNatReplayCert := none
  for (label, useOpt, withPlan, wantPolicy) in modes do
    let (cert, art) ← IO.ofExcept <|
      (Recheck.BigNatReplay.compile cfg lib inp useOpt withPlan).mapError (·.render)
    if useOpt && withPlan then savedOptCert? := some cert
    if !useOpt then savedUnoptCert? := some cert

    -- Zero natOverflow + LIR well-formed + hasArrays=false (front_fir_refines + front_rep_sound apply!)
    assertCheck (checkLirHasNoNatOverflow art.front.lowered.program).isEmpty
      s!"BigNatReplay[{label}]: zero .fail .natOverflow in lowered program" cnt
    assertCheck art.front.lowered.program.wellFormed
      s!"BigNatReplay[{label}]: lowered program wellFormed" cnt
    assertCheck (!cert.rep.hasArrays)
      s!"BigNatReplay[{label}]: cert.rep.hasArrays == false (front_fir_refines + front_rep_sound apply)" cnt
    assertCheck (Fir.Rep.check art.front.fir cert.rep)
      s!"BigNatReplay[{label}]: Fir.Rep.check passes" cnt
    assertCheck (cert.bigNatLibDigest == d1)
      s!"BigNatReplay[{label}]: cert pins exact bigNatLibDigest" cnt
    assertCheck (cert.optLir.isSome == useOpt)
      s!"BigNatReplay[{label}]: cert.optLir matches opt flag" cnt
    assertCheck (cert.optPlan.isSome == (useOpt && withPlan))
      s!"BigNatReplay[{label}]: cert.optPlan matches withPlan flag" cnt

    -- Honest partial-replay provenance (lowering = 4, passPolicy ∈ {1, 2} ||| uncertifiedPolicyBit)
    let prov := Recheck.BigNatReplay.bigNatProvenance cfg art.front cert.optLir.isSome
    assertCheck (!Recheck.provenanceCovered prov)
      s!"BigNatReplay[{label}]: partial-replay provenanceCovered == false (uncertifiedPolicyBit set)" cnt
    match prov with
    | .ixir1Policy _ low pol =>
      assertCheck (low == Recheck.bigNatLowering &&
          pol == (wantPolicy ||| Recheck.uncertifiedPolicyBit) &&
          (pol &&& Recheck.uncertifiedPolicyBit) == Recheck.uncertifiedPolicyBit)
        s!"BigNatReplay[{label}]: provenance lowering={low} policy={pol}" cnt
    | _ =>
      assertCheck false s!"BigNatReplay[{label}]: expected ixir1Policy provenance" cnt
    assertCheck (containsBytes art.object prov.bytes)
      s!"BigNatReplay[{label}]: ELF .note embeds partial-replay provenance bytes" cnt

    -- Independent ELF.check & ELF.checkK acceptance (with exact certified provenance!)
    let elfInp : ELF.Input :=
      { encoded := art.backend.encoded
        entryBlock := art.backend.program.entry
        exportName := art.backend.exportName
        exports := art.backend.exports.filter (·.1 != art.backend.exportName)
        provenance := prov }
    assertCheck (ELF.check elfInp art.object) s!"BigNatReplay[{label}]: ELF.check ok" cnt
    assertCheck (ELF.checkK elfInp art.object) s!"BigNatReplay[{label}]: ELF.checkK ok" cnt

    -- JSON codec round-trip + bit-for-bit identical ELF64 replay
    let text := cert.toText
    let cert2 ← IO.ofExcept <| (Recheck.BigNatReplay.BigNatReplayCert.parse text).mapError (·.render)
    assertCheck (cert2.toText == text)
      s!"BigNatReplay[{label}]: JSON codec round-trip canonical equality" cnt
    let art2 ← IO.ofExcept <|
      (Recheck.BigNatReplay.run cfg lib inp.program cert2).mapError (·.render)
    assertCheck (art2.object == art.object)
      s!"BigNatReplay[{label}]: JSON-decoded cert replays bit-for-bit identical ELF64" cnt

  -- 7 Planted Fail-Closed Tamper Negative Controls
  let some unoptCert := savedUnoptCert?
    | throw (IO.userError "FAIL SlowPathTest: missing unoptCert")
  let some optCert := savedOptCert?
    | throw (IO.userError "FAIL SlowPathTest: missing optCert")

  -- Tamper 1: 1-byte corrupted bigNatLibDigest in cert -> rejected ("bignat.digest")
  let badDigest : Ixon.Address := Ixon.Address.ofFn fun i =>
    if i.val == 0 then d1.get i ^^^ 1 else d1.get i
  match Recheck.BigNatReplay.run cfg lib inp.program { unoptCert with bigNatLibDigest := badDigest } with
  | .error e =>
    assertCheck (e.code == "bignat.digest")
      s!"BigNatReplay tamper 1 (digest): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 1 (digest): unexpectedly accepted" cnt

  -- Tamper 2: library changed at replay time -> rejected ("bignat.digest")
  match Recheck.BigNatReplay.run cfg libDiffTag inp.program unoptCert with
  | .error e =>
    assertCheck (e.code == "bignat.digest")
      s!"BigNatReplay tamper 2 (lib tag): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 2 (lib tag): unexpectedly accepted" cnt

  -- Tamper 3: bogus Fir.Rep.Cert ctorRep -> rejected ("fir.rep")
  let badRep : Fir.Rep.Cert :=
    { unoptCert.rep with
      ctors := [{ key := .src 999999, nobj := 99, nscalar := 99, objRep := .word }] }
  match Recheck.BigNatReplay.run cfg lib inp.program { unoptCert with rep := badRep } with
  | .error e =>
    assertCheck (e.code == "fir.rep")
      s!"BigNatReplay tamper 3 (rep): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 3 (rep): unexpectedly accepted" cnt

  -- Tamper 4: optPlan provided without optLir -> rejected ("bignat.opt" & parse)
  let badPlanCert : Recheck.BigNatReplay.BigNatReplayCert :=
    { unoptCert with optLir := none, optPlan := some { funcs := #[] } }
  match Recheck.BigNatReplay.run cfg lib inp.program badPlanCert with
  | .error e =>
    assertCheck (e.code == "bignat.opt")
      s!"BigNatReplay tamper 4 (orphan optPlan run): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 4 (orphan optPlan run): unexpectedly accepted" cnt
  assertCheck (!(Recheck.BigNatReplay.BigNatReplayCert.parse badPlanCert.toText).isOk)
    "BigNatReplay tamper 4b (orphan optPlan JSON parse rejected)" cnt

  -- Tamper 5: mutate an instruction/ret in optLir -> rejected ("lir.opt")
  let some q0 := optCert.optLir
    | throw (IO.userError "FAIL SlowPathTest: missing optCert.optLir")
  let mutFunc0 (f : Lir.Func) : Lir.Func :=
    { f with blocks := #[{ params := f.params, body := #[], term := .ret [.imm 0xDEAD] }] }
  let badOptLir : Lir.Program :=
    { q0 with funcs := q0.funcs.set! 0 (mutFunc0 q0.funcs[0]!) }
  match Recheck.BigNatReplay.run cfg lib inp.program { optCert with optLir := some badOptLir } with
  | .error e =>
    assertCheck (e.code == "lir.opt")
      s!"BigNatReplay tamper 5 (corrupted optLir): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 5 (corrupted optLir): unexpectedly accepted" cnt

  -- Tamper 6: drop register allocation entry in base.alloc -> rejected (.alloc)
  let badBase := { unoptCert.base with alloc := unoptCert.base.alloc.dropLast }
  match Recheck.BigNatReplay.run cfg lib inp.program { unoptCert with base := badBase } with
  | .error e =>
    assertCheck (e.stage == .alloc)
      s!"BigNatReplay tamper 6 (truncated alloc): got stage={reprStr e.stage}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 6 (truncated alloc): unexpectedly accepted" cnt

  -- Tamper 7: bad JSON format tag & hostile 40-digit number token -> rejected fail-closed
  let badFmtText := unoptCert.toText.replace "ixcc/bignat-cert/1" "ixcc/bignat-cert/999"
  assertCheck (!(Recheck.BigNatReplay.BigNatReplayCert.parse badFmtText).isOk)
    "BigNatReplay tamper 7a (bad JSON format tag rejected)" cnt
  assertCheck (!(Recheck.BigNatReplay.BigNatReplayCert.parse "{\"n\": 1234567890123456789012345678901234567890}").isOk)
    "BigNatReplay tamper 7b (hostile 40-digit JSON token rejected)" cnt

  -- Self-contained `embedLib := true` round-trip, `isBigNatCertText`, and embedded-lib tamper control
  let prodEmb ← IO.ofExcept <|
    (Recheck.BigNatReplay.produceWith cfg lib inp true true true).mapError (·.render)
  assertCheck (Recheck.BigNatReplay.isBigNatCertText prodEmb.text)
    "BigNatReplay: isBigNatCertText true on self-contained cert" cnt
  assertCheck (!Recheck.BigNatReplay.isBigNatCertText "[\"ixcc/opt-cert/1\",{}]")
    "BigNatReplay: isBigNatCertText false on opt-cert" cnt
  assertCheck (prodEmb.cert.lib.isSome)
    "BigNatReplay: produceWith embeds CompiledBigNatLib" cnt
  let some embLib := prodEmb.cert.lib
    | throw (IO.userError "FAIL SlowPathTest: missing embedded lib")
  assertCheck (Recheck.BigNatReplay.bigNatLibDigest embLib == d1)
    "BigNatReplay: JSON round-tripped embedded lib has exact same BLAKE3 digest" cnt
  let artEmb ← IO.ofExcept <|
    (Recheck.BigNatReplay.run cfg embLib inp.program prodEmb.cert).mapError (·.render)
  assertCheck (artEmb.object == (← IO.ofExcept <|
      (Recheck.BigNatReplay.run cfg lib inp.program prodEmb.cert).mapError (·.render)).object)
    "BigNatReplay: embedded lib replays bit-for-bit identical ELF64" cnt
  -- Tamper 8: mutate embedded lib inside cert while keeping digest -> rejected ("bignat.digest")
  let badEmbLib := { embLib with smallTag := embLib.smallTag + 1 }
  match Recheck.BigNatReplay.run cfg badEmbLib inp.program prodEmb.cert with
  | .error e =>
    assertCheck (e.code == "bignat.digest")
      s!"BigNatReplay tamper 8 (mutated embedded lib): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 8 (mutated embedded lib): unexpectedly accepted" cnt

  -- Tamper 9: CompiledBigNatLib containing `.fail .natOverflow` -> rejected ("bignat.no_ovf")
  let ovfFuncs := match lib.funcs with
    | f0 :: rest => { f0 with blocks := #[{ term := .fail .natOverflow }] } :: rest
    | [] => []
  let ovfLib := { lib with funcs := ovfFuncs }
  let ovfCert := { unoptCert with bigNatLibDigest := Recheck.BigNatReplay.bigNatLibDigest ovfLib }
  assertCheck (!Recheck.BigNatReplay.checkBigNatLibNoOvf ovfLib)
    "BigNatReplay tamper 9a (checkBigNatLibNoOvf detects .fail .natOverflow)" cnt
  match Recheck.BigNatReplay.run cfg ovfLib inp.program ovfCert with
  | .error e =>
    assertCheck (e.code == "bignat.no_ovf")
      s!"BigNatReplay tamper 9b (lib with .fail .natOverflow): got {e.code}" cnt
  | .ok _ =>
    assertCheck false "BigNatReplay tamper 9b (lib with .fail .natOverflow): unexpectedly accepted" cnt

  -- Tamper 10: `isBigNatCertText` rejects nested-field format spoofing (no raw substring bypass)
  assertCheck (!Recheck.BigNatReplay.isBigNatCertText
      "{\"nested\":{\"format\":\"ixcc/bignat-cert/1\"}}")
    "BigNatReplay tamper 10a (isBigNatCertText rejects nested object format field)" cnt
  assertCheck (!Recheck.BigNatReplay.isBigNatCertText
      "{\"note\":\"\\\"format\\\":\\\"ixcc/bignat-cert/1\\\"\"}")
    "BigNatReplay tamper 10b (isBigNatCertText rejects escaped string format substring)" cnt

/-! ## Part 6: Proved Fused `mulAddCarry64` (`Lir.eval`, `Gvn` Fusion, `Lir.Opt.check`, `Xv.Select`) -/

def testMulAddCarry64 (cnt : IO.Ref Nat) : IO Unit := do
  -- Helper: build a 1-function Lir.Program returning [lo, hi] from `.mulAddCarry64 a b acc carry`
  let mkMacProg (params : List Lir.VReg) (a b acc carry : Lir.Arg) : Lir.Program :=
    { funcs := #[
        { name := "mac", params, results := 2
          blocks := #[{
            body := #[.limb 10 11 (.mulAddCarry64 a b acc carry)]
            term := .ret [.v 10, .v 11] }]
          conv := .internal }]
      main := 0 }
  let max64 : Word := 0xFFFFFFFFFFFFFFFF
  let cases : List (Word × Word × Word × Word) :=
    [ (0, 0, 0, 0)
    , (7, 11, 0, 0)
    , (max64, 1, 1, 0)
    , (max64, 1, 0, 1)
    , (max64, 1, 1, 1)
    , (max64, 2, max64, max64)
    , (max64, max64, 0, 0)
    , (max64, max64, max64, 0)
    , (max64, max64, 0, max64)
    , (max64, max64, max64, max64)
    , (0x123456789ABCDEF0, 0xFEDCBA9876543210, 0xCAFEBABEDEADBEEF, 0x0123456789ABCDEF) ]
  let emptyMem : X86.Memory := { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }
  -- 1. General 4-register case (7-insn Xv lowering) + Lir.eval == Xv.eval == mathematical spec
  let pGen := mkMacProg [0, 1, 2, 3] (.v 0) (.v 1) (.v 2) (.v 3)
  assertCheck (pGen.check.isOk) "mulAddCarry64: pGen Lir.Program.check" cnt
  let vGen ← match Xv.Select.select pGen with
    | .ok vp => pure vp
    | .error e => throw (IO.userError s!"FAIL SlowPathTest: Xv.Select.select pGen: {reprStr e}")
  for (a, b, acc, carry) in cases do
    let total := a.toNat * b.toNat + acc.toNat + carry.toNat
    let expLo := UInt64.ofNat (total % 2 ^ 64)
    let expHi := UInt64.ofNat (total / 2 ^ 64)
    let lOut := Lir.eval pGen 100 [a, b, acc, carry] emptyMem 0
    let xOut := Xv.eval vGen 100 [a, b, acc, carry] emptyMem 0
    match lOut, xOut with
    | .ok ([lo, hi], _), .ok ([xlo, xhi], _) =>
      assertCheck (lo == expLo && hi == expHi)
        s!"mulAddCarry64 Lir.eval ({a},{b},{acc},{carry}): got ({lo},{hi}), exp ({expLo},{expHi})" cnt
      assertCheck (xlo == expLo && xhi == expHi)
        s!"mulAddCarry64 Xv.eval ({a},{b},{acc},{carry}): got ({xlo},{xhi}), exp ({expLo},{expHi})" cnt
    | _, _ =>
      throw (IO.userError s!"FAIL SlowPathTest: mulAddCarry64 unexpected outcome ({renderOutcome lOut}, {renderOutcome xOut})")
  -- 2. Specialized 4-insn (`carry = 0`) and 1-insn (`acc = 0, carry = 0`) shapes
  let pNoCarry := mkMacProg [0, 1, 2] (.v 0) (.v 1) (.v 2) (.imm 0)
  let pPureMul := mkMacProg [0, 1] (.v 0) (.v 1) (.imm 0) (.imm 0)
  let vNoCarry ← match Xv.Select.select pNoCarry with
    | .ok vp => pure vp
    | .error e => throw (IO.userError s!"FAIL SlowPathTest: Xv.Select.select pNoCarry: {reprStr e}")
  let vPureMul ← match Xv.Select.select pPureMul with
    | .ok vp => pure vp
    | .error e => throw (IO.userError s!"FAIL SlowPathTest: Xv.Select.select pPureMul: {reprStr e}")
  for (a, b, acc, _) in cases do
    let totalNC := a.toNat * b.toNat + acc.toNat
    let lNC := Lir.eval pNoCarry 100 [a, b, acc] emptyMem 0
    let xNC := Xv.eval vNoCarry 100 [a, b, acc] emptyMem 0
    match lNC, xNC with
    | .ok ([lo, hi], _), .ok ([xlo, xhi], _) =>
      assertCheck (lo == UInt64.ofNat (totalNC % 2 ^ 64) && hi == UInt64.ofNat (totalNC / 2 ^ 64) &&
          xlo == lo && xhi == hi) "mulAddCarry64 (carry=0) Lir==Xv==spec" cnt
    | _, _ => throw (IO.userError "FAIL SlowPathTest: mulAddCarry64 (carry=0) outcome")
    let totalPM := a.toNat * b.toNat
    let lPM := Lir.eval pPureMul 100 [a, b] emptyMem 0
    let xPM := Xv.eval vPureMul 100 [a, b] emptyMem 0
    match lPM, xPM with
    | .ok ([lo, hi], _), .ok ([xlo, xhi], _) =>
      assertCheck (lo == UInt64.ofNat (totalPM % 2 ^ 64) && hi == UInt64.ofNat (totalPM / 2 ^ 64) &&
          xlo == lo && xhi == hi) "mulAddCarry64 (acc=0,carry=0) Lir==Xv==spec" cnt
    | _, _ => throw (IO.userError "FAIL SlowPathTest: mulAddCarry64 (acc=0,carry=0) outcome")
  -- 3. Gvn fusion peephole (3-stmt carry=0 & 5-stmt full chain) + `Lir.Opt.check` acceptance!
  let f3 : Lir.Func :=
    { name := "mac_chain3", params := [0, 1, 2], results := 2
      blocks := #[{
        body := #[
          .limb 10 11 (.mulWide64 (.v 0) (.v 1)),
          .limb 12 13 (.addCarry64 (.v 10) (.v 2) (.imm 0)),
          .assign 14 (.bin .add .w64 (.v 11) (.v 13))]
        term := .ret [.v 12, .v 14] }]
      conv := .internal }
  let f5 : Lir.Func :=
    { name := "mac_chain5", params := [0, 1, 2, 3], results := 2
      blocks := #[{
        body := #[
          .limb 10 11 (.mulWide64 (.v 0) (.v 1)),
          .limb 12 13 (.addCarry64 (.v 10) (.v 2) (.imm 0)),
          .assign 14 (.bin .add .w64 (.v 11) (.v 13)),
          .limb 15 16 (.addCarry64 (.v 12) (.v 3) (.imm 0)),
          .assign 17 (.bin .add .w64 (.v 14) (.v 16))]
        term := .ret [.v 15, .v 17] }]
      conv := .internal }
  let hasMac (F : Lir.Func) : Bool :=
    F.blocks.any fun b => b.body.any fun
      | .limb _ _ (.mulAddCarry64 ..) => true
      | _ => false
  let f3' := Lir.Opt.fuseMulAddCarryFunc f3
  let f5' := Lir.Opt.fuseMulAddCarryFunc f5
  assertCheck (hasMac f3') "Gvn.fuseMulAddCarryFunc fuses 3-stmt chain into .mulAddCarry64" cnt
  assertCheck (hasMac f5') "Gvn.fuseMulAddCarryFunc fuses 5-stmt chain into .mulAddCarry64" cnt
  let p3 : Lir.Program := { funcs := #[f3], main := 0 }
  let p3' : Lir.Program := { funcs := #[f3'], main := 0 }
  let p5 : Lir.Program := { funcs := #[f5], main := 0 }
  let p5' : Lir.Program := { funcs := #[f5'], main := 0 }
  assertCheck (Lir.Opt.check p3 p3') "Lir.Opt.check accepts fused 3-stmt mulAddCarry64" cnt
  assertCheck (Lir.Opt.check p5 p5') "Lir.Opt.check accepts fused 5-stmt mulAddCarry64" cnt

/-- Regression test: `Fir.Rep.infer` populates join-point parameter reps and seeds
forward callees so pure-Nat programs with parameterized join points pass `Fir.Rep.check`. -/
private def testFirRepInferJoins (cnt : IO.Ref Nat) : IO Unit := do
  let f0 : Fir.Fun :=
    { key := .const 0 []
      params := [(0, .tobj)]
      body :=
        .jp 0 [1, 2] false
          (.bind 3 (.call 1 [.var 1, .var 2]) (.ret (.var 3)))
          (.jmp 0 [.var 0, .lit (.nat 1)])
      result := .shared
      vars := 4
      joins := 1 }
  let f1 : Fir.Fun :=
    { key := .const 1 []
      params := [(0, .tobj), (1, .tobj)]
      body := .bind 2 (.prim .natAdd [.var 0, .var 1]) (.ret (.var 2))
      result := .shared
      vars := 3
      joins := 0 }
  let P : Fir.Program :=
    { funs := (Src.NatMap.leaf.insert 0 f0).insert 1 f1
      size := 2
      exports := [0]
      ctors := []
      known := {} }
  let rep := Fir.Rep.infer P
  assertCheck (Fir.Rep.check P rep) "Fir.Rep.infer accepts parameterized join points and forward calls" cnt

/-- Regression test: Lean-lowered `BigNat.LimbOps.mulAddCarry64` carry-`Bool` diamonds
if-convert, collapse via `Rt.BigNat.collapseCarryBoolFunc`, fuse into a single hardware
`.mulAddCarry64` instruction, and preserve exact 128-bit `Lir.eval` semantics. -/
private def testBigNatCarryFusion (cnt : IO.Ref Nat) : IO Unit := do
  -- Exact LIR diamond emitted by `BigNat.LimbOps.mulAddCarry64` after inlining
  let fRaw : Lir.Func :=
    { name := "mac_bool_diamond", params := [0, 1, 2, 3], results := 2
      blocks := #[
        -- b0: mulWide + 2x addCarry + Bool tags + branch on c1
        { body := #[
            .limb 4 5 (.mulWide64 (.v 0) (.v 1)),
            .limb 6 7 (.addCarry64 (.v 4) (.v 2) (.imm 0)),
            .assign 8 (.select .ult .w64 (.imm 0) (.v 7) (.imm 3) (.imm 1)),
            .limb 9 10 (.addCarry64 (.v 6) (.v 3) (.imm 0)),
            .assign 11 (.select .ult .w64 (.imm 0) (.v 10) (.imm 3) (.imm 1))]
          term := .br .eq .w64 (.v 8) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
        -- b1: c1 == false -> 1 (tagged 0)
        { term := .jump ⟨3, [.imm 1]⟩ },
        -- b2: c1 == true -> 3 (tagged 1)
        { term := .jump ⟨3, [.imm 3]⟩ },
        -- b3(v12): branch on c2
        { params := [12]
          term := .br .eq .w64 (.v 11) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
        -- b4: c2 == false -> pHi + (v12 >>> 1) + 0
        { body := #[
            .assign 13 (.bin .shr .w64 (.v 12) (.imm 1)),
            .assign 14 (.bin .add .w64 (.v 5) (.v 13)),
            .assign 15 (.bin .add .w64 (.v 14) (.imm 0))]
          term := .jump ⟨6, [.v 9, .v 15]⟩ },
        -- b5: c2 == true -> pHi + (v12 >>> 1) + 1
        { body := #[
            .assign 16 (.bin .shr .w64 (.v 12) (.imm 1)),
            .assign 17 (.bin .add .w64 (.v 5) (.v 16)),
            .assign 18 (.bin .add .w64 (.v 17) (.imm 1))]
          term := .jump ⟨6, [.v 9, .v 18]⟩ },
        -- b6(v19, v20): return (lo, hi)
        { params := [19, 20]
          term := .ret [.v 19, .v 20] } ]
      conv := .internal }
  let p0 : Lir.Program := { funcs := #[fRaw], main := 0 }
  assertCheck p0.wellFormed "BigNatCarryFusion: raw diamond program wellFormed" cnt
  -- Step 1: collapse carry-Bool diamond (`b0 -> b1/b2 -> b3`), collapse carry selects, strip dead params & merge
  let mut p : Lir.Program := { p0 with funcs := #[Rt.BigNat.collapseCarryDiamondFunc p0.funcs[0]!] }
  p := Lir.Opt.runLocal { p with funcs := #[Rt.BigNat.collapseCarryBoolFunc p.funcs[0]!] }
  p := { p with funcs := #[Rt.BigNat.stripDeadParamsAndMergeFunc p.funcs[0]!] }
  p := { p with funcs := #[Rt.BigNat.collapseCarryBoolFunc p.funcs[0]!] }
  -- Step 2: merge carry-duplicated tails (`bT: hi = u+v` vs `bF: hi = u+v+1`), merge blocks, fuse `.mulAddCarry64`
  p := { p with funcs := #[Rt.BigNat.mergeCarryBranchFunc p.funcs[0]!] }
  p := { p with funcs := #[Rt.BigNat.stripDeadParamsAndMergeFunc p.funcs[0]!] }
  p := Lir.Opt.runLocal { p with funcs := #[Rt.BigNat.collapseCarryBoolFunc p.funcs[0]!] }
  assertCheck p.wellFormed "BigNatCarryFusion: fused program wellFormed" cnt
  let hasMac := p.funcs[0]!.blocks.any fun b => b.body.any fun
    | .limb _ _ (.mulAddCarry64 ..) => true
    | _ => false
  assertCheck hasMac
    s!"BigNatCarryFusion: Lean carry-Bool diamond fuses into .mulAddCarry64 (got {reprStr p.funcs[0]!.blocks})" cnt
  let max64 : Word := 0xFFFFFFFFFFFFFFFF
  let emptyMem : X86.Memory := { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }
  for (a, b, acc, carry) in
      [(0, 0, 0, 0), (max64, 1, 1, 1), (max64, max64, max64, max64),
       (0x123456789ABCDEF0, 0xFEDCBA9876543210, 0xCAFEBABEDEADBEEF, 0x0123456789ABCDEF)] do
    let total := a.toNat * b.toNat + acc.toNat + carry.toNat
    let expLo := UInt64.ofNat (total % 2 ^ 64)
    let expHi := UInt64.ofNat (total / 2 ^ 64)
    match Lir.eval p0 100 [a, b, acc, carry] emptyMem 0,
          Lir.eval p 100 [a, b, acc, carry] emptyMem 0 with
    | .ok ([lo0, hi0], _), .ok ([lo1, hi1], _) =>
      assertCheck (lo0 == expLo && hi0 == expHi && lo1 == expLo && hi1 == expHi)
        s!"BigNatCarryFusion Lir.eval exact match ({a},{b},{acc},{carry})" cnt
    | _, _ =>
      throw (IO.userError "FAIL SlowPathTest: BigNatCarryFusion unexpected Lir.eval outcome")

/-- Wave 3 regression tests for `compactLimbsFunc` (overlap-safe 4× compaction, zero-copy
`lp == mark`, read-only `.rodata` immunity, bump pointer reclamation), `elimDoubleBoundsCheckFunc`,
`hoistLoopUnbox64Func`, and `mkFastCmpNatWrapper`. -/
private def testWave3BigNatOpts (cnt : IO.Ref Nat) : IO Unit := do
  -- 1. `compactLimbsFunc` structural well-formedness & zero `.fail .natOverflow`
  let cProg : Lir.Program := { funcs := #[Rt.BigNat.compactLimbsFunc], main := 0 }
  assertCheck cProg.wellFormed "Wave3: compactLimbsFunc wellFormed" cnt
  assertCheck (IxCC.BigNat.Bootstrap.checkLirHasNoNatOverflow cProg).isEmpty
    "Wave3: compactLimbsFunc zero natOverflow" cnt
  -- Build a small writable heap memory `[0x10000, 0x12000)` + read-only `.rodata` `[0x40000, 0x40100)`
  let ctx : Word := 0x10040
  let bumpAddr : Word := ctx - 40
  let mkMem (bumpVal : Word) (writes : List (Word × Word)) (roCell : Word × List Word) : X86.Memory := Id.run do
    let mut mem : X86.Memory :=
      { bytes := fun _ => 0
        readable := fun a => (0x10000 ≤ a && a < 0x12000) || (0x40000 ≤ a && a < 0x40100)
        writable := fun a => 0x10000 ≤ a && a < 0x12000 }
    let write64 (m : X86.Memory) (addr val : Word) : X86.Memory :=
      match m.write? .w64 addr val with
      | .ok m' => m'
      | .error _ => m
    mem := write64 mem bumpAddr bumpVal
    for (a, v) in writes do
      mem := write64 mem a v
    -- Write `.rodata` cell bypassing writable check (read-only at LIR eval time!)
    let (roBase, roWords) := roCell
    let mut roBytes := mem.bytes
    for (w, wi) in roWords.zipIdx do
      let base := roBase + UInt64.ofNat (wi * 8)
      for bi in [0:8] do
        let byte : UInt8 := UInt8.ofNat ((w.toNat >>> (bi * 8)) &&& 0xFF)
        let addr := base + UInt64.ofNat bi
        let old := roBytes
        roBytes := fun a => if a == addr then byte else old a
    return { mem with bytes := roBytes }
  -- Case A: overlapping compaction `mark = 0x10400`, `lp = 0x10408` (only 8 bytes apart!), 5 limbs
  -- plus dirty free-list heads at `ctx + 8` and `ctx + 568` that MUST be zeroed!
  let markA : Word := 0x10400
  let lpA : Word := 0x10408
  let hdrA : Word := 0x7F030800 -- scan=0, cls=8, tag=0x7F03, rc=0
  let limbsA : List Word := [0x1111, 0x2222, 0x3333, 0x4444, 0x5555]
  let capA : Word := 5
  let bumpA : Word := lpA + 24 + capA * 8 + 64
  let writesA : List (Word × Word) :=
    [(ctx + 8, 0x10440), (ctx + 568, 0x10480),
     (lpA, hdrA), (lpA + 8, 5), (lpA + 16, capA)] ++
    (limbsA.zipIdx.map fun (w, i) => (lpA + 24 + UInt64.ofNat (i * 8), w))
  let memA := mkMem bumpA writesA (0x40000, [])
  match Lir.eval cProg 500 [markA, lpA, 1] memA ctx with
  | .ok ([retA], memA') =>
    assertCheck (retA == markA) "Wave3 compact overlap: returns mark" cnt
    assertCheck (Lir.loadWord memA' .w64 .zero (ctx + 8) == some 0)
      "Wave3 compact overlap: clears free-list class 1" cnt
    assertCheck (Lir.loadWord memA' .w64 .zero (ctx + 568) == some 0)
      "Wave3 compact overlap: clears free-list class 71" cnt
    assertCheck (Lir.loadWord memA' .w32 .zero markA == some hdrA)
      "Wave3 compact overlap: preserves headerLow" cnt
    assertCheck (Lir.loadWord memA' .w32 .zero (markA + 4) == some 1)
      "Wave3 compact overlap: sets rc=1" cnt
    assertCheck (Lir.loadWord memA' .w64 .zero (markA + 8) == some 5)
      "Wave3 compact overlap: preserves size=5" cnt
    assertCheck (Lir.loadWord memA' .w64 .zero (markA + 16) == some capA)
      "Wave3 compact overlap: preserves cap=5" cnt
    assertCheck (Lir.loadWord memA' .w64 .zero bumpAddr == some (markA + 24 + capA * 8))
      "Wave3 compact overlap: resets bump to mark+24+8*cap" cnt
    for (w, i) in limbsA.zipIdx do
      assertCheck (Lir.loadWord memA' .w64 .zero (markA + 24 + UInt64.ofNat (i * 8)) == some w)
        s!"Wave3 compact overlap: limb {i} exact" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave3 compact overlap unexpected outcome")
  -- Case B: read-only `.rodata` cell at `0x40000` (`rc = 0x80000000`) -> zero writes, bump reset!
  let roHdr : Word := ((0x80000000 : Word) <<< 32) ||| (0x7F030000 : Word)
  let memB := mkMem (markA + 512) [] (0x40000, [roHdr, 1, 1, 0x8000000000000000])
  match Lir.eval cProg 500 [markA, 0x40000, 1] memB ctx with
  | .ok ([retB], memB') =>
    assertCheck (retB == 0x40000) "Wave3 compact rodata: returns original rodata ptr" cnt
    assertCheck (Lir.loadWord memB' .w64 .zero bumpAddr == some markA)
      "Wave3 compact rodata: resets bump to mark" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave3 compact rodata unexpected outcome")
  -- Case C: zero-copy `lp == mark`
  let memC := mkMem (markA + 256)
    [(markA, hdrA), (markA + 8, 2), (markA + 16, 2), (markA + 24, 0xAA), (markA + 32, 0xBB)]
    (0x40000, [])
  match Lir.eval cProg 500 [markA, markA, 0] memC ctx with
  | .ok ([retC], memC') =>
    assertCheck (retC == markA) "Wave3 compact same-ptr: returns mark" cnt
    assertCheck (Lir.loadWord memC' .w32 .zero (markA + 4) == some 0)
      "Wave3 compact same-ptr: keeps rc=0 for internal call" cnt
    assertCheck (Lir.loadWord memC' .w64 .zero bumpAddr == some (markA + 24 + 16))
      "Wave3 compact same-ptr: reclaims scratch above mark" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave3 compact same-ptr unexpected outcome")
  -- Case D: `lp == 0` (small / cmp exit): clears free lists & resets bump := mark
  let memD := mkMem (markA + 512) [(ctx + 24, 0x10440)] (0x40000, [])
  match Lir.eval cProg 500 [markA, 0, 0] memD ctx with
  | .ok ([retD], memD') =>
    assertCheck (retD == 0) "Wave3 compact small-exit: returns 0" cnt
    assertCheck (Lir.loadWord memD' .w64 .zero (ctx + 24) == some 0)
      "Wave3 compact small-exit: clears free-list class 3" cnt
    assertCheck (Lir.loadWord memD' .w64 .zero bumpAddr == some markA)
      "Wave3 compact small-exit: resets bump to mark" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave3 compact small-exit unexpected outcome")
  -- Case E: immortal tight packing (`rcOut = 0x80000000`, `size = 5`, `cap = 16` -> `cap' = 5`, `24 + 40` bytes)
  let lpE : Word := 0x10500
  let writesE : List (Word × Word) :=
    [(lpE, hdrA), (lpE + 8, 5), (lpE + 16, 16)] ++
    (limbsA.zipIdx.map fun (w, i) => (lpE + 24 + UInt64.ofNat (i * 8), w))
  let memE := mkMem (lpE + 24 + 16 * 8) writesE (0x40000, [])
  match Lir.eval cProg 500 [markA, lpE, UInt64.ofNat Rt.immortalRc] memE ctx with
  | .ok ([retE], memE') =>
    assertCheck (retE == markA) "Wave3 compact immortal-pack: returns mark" cnt
    assertCheck (Lir.loadWord memE' .w32 .zero markA == some (UInt64.ofNat (Rt.headerLow 0 0 Rt.BigNat.bigNatTag)))
      "Wave3 compact immortal-pack: sets cls=0 static headerLow" cnt
    assertCheck (Lir.loadWord memE' .w32 .zero (markA + 4) == some (UInt64.ofNat Rt.immortalRc))
      "Wave3 compact immortal-pack: sets rc=immortalRc" cnt
    assertCheck (Lir.loadWord memE' .w64 .zero (markA + 16) == some 5)
      "Wave3 compact immortal-pack: shrinks cap to exact size=5" cnt
    assertCheck (Lir.loadWord memE' .w64 .zero bumpAddr == some (markA + 24 + 5 * 8))
      "Wave3 compact immortal-pack: resets bump to exact mark+24+8*size" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave3 compact immortal-pack unexpected outcome")
  -- 2. `elimDoubleBoundsCheckFunc` collapses tagged+raw double bounds check & preserves semantics
  let fDbl : Lir.Func :=
    { name := "test_dbl_bounds"
      params := [0, 1] -- 0 = arr, 1 = tagged idx
      results := 1
      blocks := #[
        { body := #[
            .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
            .assign 3 (.addr { base := some (.v 2), index := some (2, .one), disp := 1 })]
          term := .br .uge .w64 (.v 1) (.v 3) ⟨3, [.imm 0]⟩ ⟨1, []⟩ },
        { body := #[
            .assign 4 (.bin .shr .w64 (.v 1) (.imm 1)),
            .assign 5 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
          term := .br .ult .w64 (.v 4) (.v 5) ⟨2, []⟩ ⟨4, []⟩ },
        { body := #[
            .assign 6 (.load .w64 .zero { base := some (.v 0), index := some (4, .eight), disp := 24 })]
          term := .jump ⟨3, [.v 6]⟩ },
        { params := [7], term := .ret [.v 7] },
        { term := .trap, cold := true } ] }
  let fDblOpt := (Rt.BigNat.elimDoubleBoundsCheckFunc fDbl).splitCriticalEdges
  let pDblOpt : Lir.Program := { funcs := #[fDblOpt], main := 0 }
  assertCheck pDblOpt.wellFormed "Wave3: elimDoubleBoundsCheckFunc wellFormed" cnt
  assertCheck (fDblOpt.blocks.size < fDbl.blocks.size)
    "Wave3: elimDoubleBoundsCheckFunc reduces block count" cnt
  let memDbl := mkMem (markA + 128) [(markA + 8, 2), (markA + 24, 0xCAFE), (markA + 32, 0xBEEF)] (0x40000, [])
  for (idxTag, expVal) in [(1, 0xCAFE), (3, 0xBEEF), (5, 0)] do
    match Lir.eval pDblOpt 50 [markA, idxTag] memDbl ctx with
    | .ok ([v], _) =>
      assertCheck (v == expVal) s!"Wave3 elimDoubleBoundsCheck eval idx={idxTag}" cnt
    | _ => throw (IO.userError s!"FAIL SlowPathTest: elimDoubleBoundsCheck eval idx={idxTag}")
  -- 3. `hoistLoopUnbox64Func` hoists loop-invariant `unbox64` diamond out of loop & preserves eval
  let fHoist : Lir.Func :=
    { name := "test_hoist_unbox"
      params := [0, 1] -- 0 = loop-invariant obj UInt64, 1 = countdown
      results := 1
      blocks := #[
        { term := .jump ⟨1, [.v 0, .v 1, .imm 0]⟩ },
        { params := [2, 3, 4]
          term := .br .eq .w64 (.v 3) (.imm 0) ⟨5, []⟩ ⟨2, []⟩ },
        { term := .br .tz .w64 (.v 2) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
        { body := #[.assign 5 (.load .w64 .zero { base := some (.v 2), disp := 8 })]
          term := .jump ⟨6, [.v 5]⟩ },
        { body := #[.assign 6 (.bin .shr .w64 (.v 2) (.imm 1))]
          term := .jump ⟨6, [.v 6]⟩ },
        { term := .ret [.v 4] },
        { params := [7]
          body := #[
            .assign 8 (.bin .add .w64 (.v 4) (.v 7)),
            .assign 9 (.bin .sub .w64 (.v 3) (.imm 1))]
          term := .jump ⟨1, [.v 2, .v 9, .v 8]⟩ } ] }
  let fHoistOpt := (Rt.BigNat.hoistLoopUnbox64Func fHoist).splitCriticalEdges
  let pHoistOpt : Lir.Program := { funcs := #[fHoistOpt], main := 0 }
  assertCheck pHoistOpt.wellFormed "Wave3: hoistLoopUnbox64Func wellFormed" cnt
  let memH := mkMem (markA + 128) [(markA + 8, 0x9000000000000001)] (0x40000, [])
  match Lir.eval pHoistOpt 100 [15, 4] memH ctx,
        Lir.eval pHoistOpt 100 [markA, 3] memH ctx with
  | .ok ([vImm], _), .ok ([vBox], _) =>
    assertCheck (vImm == 28) "Wave3 hoistLoopUnbox64 eval imm (7*4=28)" cnt
    assertCheck (vBox == 0x9000000000000001 * 3) "Wave3 hoistLoopUnbox64 eval boxed" cnt
  | _, _ => throw (IO.userError "FAIL SlowPathTest: hoistLoopUnbox64 eval unexpected outcome")

  -- 4. Wave 5 fast direct `NatVal` LIR wrappers (`mul`, `add`, `sub`, `cmp`, `div`, `mod`, `land`, `shr`, `shl`)
  --    evaluated directly via `Lir.eval` across small/big/multi-limb/boundary operands!
  let dummyLib : CompiledBigNatLib :=
    { funcs := [], entries := [], smallTag := 0, bigTag := 1, smallFieldRep := .word }
  let dummyCallee : Lir.Func :=
    { name := "dummy_slow", params := [0, 1], results := 1, blocks := #[{ term := .trap }] }
  let mkNatValMem (base : Word) (vals : List Nat) : X86.Memory × List Word := Id.run do
    let mut ptr := base
    let mut writes : List (Word × Word) := [(ctx - 32, 0x11f00)]
    let mut words : List Word := []
    let hdr := X86.ELFRodata.staticHeader 0 X86.ELFRodata.tagLimbArray
    for n in vals do
      if n < Rt.natLimit then
        words := words ++ [tagNat n]
      else
        let ls := (IxCC.BigNat.ofNat n).toList
        writes := writes ++ [(ptr, hdr), (ptr + 8, UInt64.ofNat ls.length), (ptr + 16, UInt64.ofNat ls.length)]
        for (w, j) in ls.zipIdx do
          writes := writes ++ [(ptr + 24 + UInt64.ofNat (j * 8), w)]
        words := words ++ [ptr]
        ptr := ptr + UInt64.ofNat (24 + 8 * ls.length)
    return (mkMem (ptr + 64) writes (0x40000, []), words)
  let evalWrap (label : String) (fn : Lir.Func) (a b : Nat) (exp : Nat) : IO Unit := do
    let prog : Lir.Program := { funcs := #[fn, dummyCallee], main := 0 }
    assertCheck prog.wellFormed s!"Wave5 {label}: wellFormed" cnt
    let (mem0, ws) := mkNatValMem 0x10400 [a, b]
    match ws with
    | [wa, wb] =>
      match Lir.eval prog 4000 [wa, wb] mem0 ctx with
      | .ok ([res], mem') =>
        match readbackBigNat mem' res with
        | some got =>
          assertCheck (got == exp) s!"Wave5 {label}({a}, {b}): got {got} == {exp}" cnt
        | none => throw (IO.userError s!"FAIL SlowPathTest: Wave5 {label} readback failed on res={res}")
      | other => throw (IO.userError s!"FAIL SlowPathTest: Wave5 {label}({a}, {b}) -> {renderOutcome other}")
    | _ => throw (IO.userError "internal")
  let evalCmpWrap (label : String) (fn : Lir.Func) (a b : Nat) (exp : Bool) : IO Unit := do
    let prog : Lir.Program := { funcs := #[fn], main := 0 }
    assertCheck prog.wellFormed s!"Wave5 {label}: wellFormed" cnt
    let (mem0, ws) := mkNatValMem 0x10400 [a, b]
    match ws with
    | [wa, wb] =>
      match Lir.eval prog 2000 [wa, wb] mem0 ctx with
      | .ok ([res], _) =>
        let expW := if exp then boolTrueWord else boolFalseWord
        assertCheck (res == expW) s!"Wave5 {label}({a}, {b}): got {res} == {expW}" cnt
      | other => throw (IO.userError s!"FAIL SlowPathTest: Wave5 {label} -> {renderOutcome other}")
    | _ => throw (IO.userError "internal")
  let okF (e : Except Rt.Error Lir.Func) : IO Lir.Func :=
    match e with
    | .ok f => pure f
    | .error err => throw (IO.userError s!"FAIL SlowPathTest: wrapper build error: {err.render}")
  let fMul ← okF (mkFastMulWrapper dummyLib "rt_bignat_mul" 1 .internal none)
  let fAdd ← okF (mkFastAddWrapper "rt_bignat_add" .internal)
  let fSub ← okF (mkFastSubWrapper "rt_bignat_sub" .internal)
  let fBeq ← okF (mkFastCmpWrapper "rt_bignat_beq" boolTrueWord boolFalseWord boolFalseWord .internal)
  let fBle ← okF (mkFastCmpWrapper "rt_bignat_ble" boolTrueWord boolTrueWord boolFalseWord .internal)
  let fBlt ← okF (mkFastCmpWrapper "rt_bignat_blt" boolFalseWord boolTrueWord boolFalseWord .internal)
  let fDiv ← okF (mkFastDivWrapper dummyLib "rt_bignat_div" 1 .internal none)
  let fMod ← okF (mkFastModWrapper dummyLib "rt_bignat_mod" 1 .internal none)
  let fLand ← okF (mkFastLandWrapper "rt_bignat_land" .internal)
  let fLor ← okF (mkFastOrXorWrapper .or "rt_bignat_lor" .internal)
  let fXor ← okF (mkFastOrXorWrapper .xor "rt_bignat_xor" .internal)
  let fShr ← okF (mkFastShrWrapper "rt_bignat_shr" .internal)
  let fShl ← okF (mkFastShlWrapper dummyLib "rt_bignat_shl" 1 .internal none)
  let big5 : Nat := (2 ^ 320 - 1) - 123456789012345
  let big6 : Nat := 7 * 2 ^ 320 + 0xDEADBEEFCAFEBABE * 2 ^ 128 + 42
  -- mul: small*small (fit, 1-limb, 2-limb), big*0, big*1, big*small (1..5+ limbs, carry/no-carry), small*big
  for (a, b) in [
      (7, 9), (2 ^ 63 - 1, 2), (2 ^ 63 - 1, 2 ^ 63 - 1),
      (2 ^ 63, 0), (2 ^ 63, 1), (2 ^ 63, 2), (2 ^ 63, 10),
      (0, big5), (1, big5), (3, big5), (big5, 10), (big5, 2 ^ 63 - 1), (big6, 1000000007) ] do
    evalWrap "mul" fMul a b (a * b)
  -- add: small+small, big+small, small+big, big+big (carry cascades, equal/unequal lengths)
  for (a, b) in [
      (2 ^ 63 - 1, 1), (2 ^ 63 - 1, 2 ^ 63 - 1), (2 ^ 64 - 1, 0), (2 ^ 64 - 1, 1),
      (1, 2 ^ 256 - 1), (big5, 123456789012346), (big5, big6), (big6, big5),
      (2 ^ 320 - 1, 2 ^ 320 - 1), (2 ^ 320 - 1, 2 ^ 64) ] do
    evalWrap "add" fAdd a b (a + b)
  -- sub: small-big, small-small, big-small (demote, 1-limb, borrow cascade), big-big (eq, lt, gt, demote)
  for (a, b) in [
      (5, 2 ^ 63), (2 ^ 63 - 1, 2 ^ 63), (10, 3), (3, 10),
      (2 ^ 63, 0), (2 ^ 63, 1), (2 ^ 64 - 1, 1), (2 ^ 64, 1), (2 ^ 256, 1), (2 ^ 320, 1),
      (big5, big5), (big5, big6), (big6, big5), (2 ^ 256 + 7, 2 ^ 256), (2 ^ 320 + 5, 2 ^ 320 + 6) ] do
    evalWrap "sub" fSub a b (a - b)
  -- cmp: beq, ble, blt across small/big/equal/multi-limb
  for (a, b) in [
      (0, 0), (5, 7), (7, 5), (2 ^ 63 - 1, 2 ^ 63), (2 ^ 63, 2 ^ 63 - 1),
      (2 ^ 63, 2 ^ 63), (big5, big5), (big5, big6), (big6, big5),
      (big5, big5 + 1), (big5 + 1, big5) ] do
    evalCmpWrap "beq" fBeq a b (a == b)
    evalCmpWrap "ble" fBle a b (a ≤ b)
    evalCmpWrap "blt" fBlt a b (a < b)
  -- div & mod: 0, 1, small/big, big/small (div1/mod1), O(1) divQuick1 (`3*num+acc / den`)
  for (a, b) in [
      (2 ^ 128, 0), (2 ^ 128, 1), (42, 2 ^ 63), (2 ^ 63, 2), (2 ^ 64, 2),
      (big5, 10), (big5, 1000000007), (big6, 65537), (big6, 2 ^ 63 - 1),
      (3 * big5 + big6, big6), (4 * big5 + big6, big6), (big5, big6) ] do
    evalWrap "div" fDiv a b (a / b)
  for (a, b) in [
      (2 ^ 128, 0), (2 ^ 128, 1), (42, 2 ^ 63), (2 ^ 63, 2), (2 ^ 63, 7),
      (big5, 10), (big5, 1000000007), (big6, 65537), (big6, 2 ^ 63 - 1),
      (big5, big6) ] do
    evalWrap "mod" fMod a b (a % b)
  -- Pointer-equal `mod(p, p) == 0` fast path (zero allocation)
  let (memEqMod, wsEqMod) := mkNatValMem 0x10400 [big5]
  match wsEqMod with
  | [wBig5] =>
    match Lir.eval { funcs := #[fMod, dummyCallee], main := 0 } 500 [wBig5, wBig5] memEqMod ctx with
    | .ok ([res], _) => assertCheck (res == 1) "Wave5 mod(p, p) == 0 fast path" cnt
    | other => throw (IO.userError s!"FAIL SlowPathTest: Wave5 mod(p, p) -> {renderOutcome other}")
  | _ => throw (IO.userError "internal")
  -- land, lor, xor, shr, shl
  for (a, b) in [
      (big5, 0xFFFF), (0xFFFF, big6), (big5, big6), (2 ^ 256, 2 ^ 256 - 1), (2 ^ 256, 2 ^ 256) ] do
    evalWrap "land" fLand a b (a &&& b)
    evalWrap "lor" fLor a b (a ||| b)
    evalWrap "xor" fXor a b (a ^^^ b)
  for (a, s) in [
      (big5, 0), (big5, 1), (big5, 13), (big5, 64), (big5, 128), (big5, 319), (big5, 320), (big5, 2 ^ 63) ] do
    evalWrap "shr" fShr a s (a >>> s)
  for (a, s) in [
      (0, 100), (big5, 0), (1, 63), (1, 64), (1, 128), (7, 62), (7, 65),
      (big5, 1), (big5, 17), (big5, 64), (big5, 128), (big5, 131) ] do
    evalWrap "shl" fShl a s (a <<< s)
  -- 5. Wave 5 `elimDoubleBoundsCheckFunc` with hoisted `shr` + `markOobBlocksColdFunc`
  let fDblHoist : Lir.Func :=
    { name := "test_dbl_hoisted_shr"
      params := [0, 1]
      results := 1
      blocks := #[
        { body := #[
            .assign 4 (.bin .shr .w64 (.v 1) (.imm 1)),
            .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
            .assign 3 (.addr { base := some (.v 2), index := some (2, .one), disp := 1 })]
          term := .br .uge .w64 (.v 1) (.v 3) ⟨3, [.imm 0]⟩ ⟨1, []⟩ },
        { body := #[.assign 5 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
          term := .br .ult .w64 (.v 4) (.v 5) ⟨2, []⟩ ⟨4, []⟩ },
        { body := #[.assign 6 (.load .w64 .zero { base := some (.v 0), index := some (4, .eight), disp := 24 })]
          term := .jump ⟨3, [.v 6]⟩ },
        { params := [7], term := .ret [.v 7] },
        { term := .trap, cold := true } ] }
  let fDblHoistOpt := (Rt.BigNat.markOobBlocksColdFunc (Rt.BigNat.elimDoubleBoundsCheckFunc fDblHoist)).splitCriticalEdges
  let pDblH : Lir.Program := { funcs := #[fDblHoistOpt], main := 0 }
  assertCheck pDblH.wellFormed "Wave5: hoisted-shr elimDoubleBoundsCheckFunc wellFormed" cnt
  assertCheck (fDblHoistOpt.blocks.size < fDblHoist.blocks.size)
    "Wave5: hoisted-shr elimDoubleBoundsCheckFunc collapses double check" cnt
  for (idxTag, expVal) in [(1, 0xCAFE), (3, 0xBEEF), (5, 0)] do
    match Lir.eval pDblH 50 [markA, idxTag] memDbl ctx with
    | .ok ([v], _) =>
      assertCheck (v == expVal) s!"Wave5 hoisted-shr elimDoubleBoundsCheck eval idx={idxTag}" cnt
    | _ => throw (IO.userError s!"FAIL SlowPathTest: Wave5 hoisted-shr eval idx={idxTag}")
  -- 6. Wave 5 `compactLimbsFunc` tag-guard fail-safe on non-LimbArray cells & odd immediates
  let nonLimbHdr : Word := ((0 : Word) <<< 32) ||| (0x00010002 : Word) -- tag = 1 ≠ 0x7F03
  let lpNonLimb : Word := 0x10440
  let memNonLimb := mkMem (lpNonLimb + 64) [(lpNonLimb, nonLimbHdr), (lpNonLimb + 8, 99)] (0x40000, [])
  match Lir.eval cProg 500 [markA, lpNonLimb, 0] memNonLimb ctx with
  | .ok ([retNL], memNL') =>
    assertCheck (retNL == lpNonLimb) "Wave5 compact tag-guard: non-LimbArray returned untouched" cnt
    assertCheck (Lir.loadWord memNL' .w64 .zero bumpAddr == some (lpNonLimb + 64))
      "Wave5 compact tag-guard: non-LimbArray preserves bumpNow" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 compact tag-guard unexpected outcome")
  match Lir.eval cProg 500 [markA, 15, 0] memNonLimb ctx with
  | .ok ([retOdd], _) =>
    assertCheck (retOdd == 15) "Wave5 compact odd-guard: odd immediate returned untouched" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 compact odd-guard unexpected outcome")
  -- 7. Wave 5 pure tail-loop BigNat compaction helpers (`checkLimb`, `stageLimb`, `commitStage`)
  let fCheck ← okF (mkLoopCheckLimbFunc "rt_bignat_loop_check_limb" .internal)
  let fStage ← okF (mkLoopStageLimbFunc "rt_bignat_loop_stage_limb" .internal)
  let fCommit ← okF (mkLoopCommitStageFunc "rt_bignat_loop_commit_stage" .internal)
  let chkProg : Lir.Program := { funcs := #[fCheck], main := 0 }
  let stgProg : Lir.Program := { funcs := #[fStage], main := 0 }
  let cmtProg : Lir.Program := { funcs := #[fCommit], main := 0 }
  let lMark : Word := 0x10400
  let lPtr : Word := 0x10500
  let lBump : Word := 0x10700
  let lLimbHdr := X86.ELFRodata.staticHeader 0 X86.ELFRodata.tagLimbArray
  let lMem := mkMem lBump
    [ (lPtr, lLimbHdr), (lPtr + 8, 2), (lPtr + 16, 4),
      (lPtr + 24, 0x1122334455667788), (lPtr + 32, 0x99AABBCCDDEEFF00),
      (0x10600, nonLimbHdr) ]
    (0x40000, [])
  match Lir.eval chkProg 500 [lMark, lBump, 7] lMem ctx with
  | .ok ([b], _) => assertCheck (b == 0) "Wave5 loop checkLimb: odd immediate -> 0" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop checkLimb odd")
  match Lir.eval chkProg 500 [lMark, lBump, 0x10300] lMem ctx with
  | .ok ([b], _) => assertCheck (b == 0) "Wave5 loop checkLimb: ptr < mark -> 0" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop checkLimb pre-mark")
  match Lir.eval chkProg 500 [lMark, lBump, 0x10600] lMem ctx with
  | .ok ([b], _) => assertCheck (b == 0xFFFFFFFFFFFFFFFF) "Wave5 loop checkLimb: non-LimbArray -> -1" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop checkLimb non-LimbArray")
  match Lir.eval chkProg 500 [lMark, lBump, lPtr] lMem ctx with
  | .ok ([b], _) => assertCheck (b == 40) "Wave5 loop checkLimb: 2-limb LimbArray -> 40 bytes" cnt
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop checkLimb valid")
  match Lir.eval stgProg 500 [lBump, lPtr, 40] lMem ctx with
  | .ok ([dst'], lMem1) =>
    assertCheck (dst' == lBump + 40) "Wave5 loop stageLimb: advances dst by 40" cnt
    assertCheck (Lir.loadWord lMem1 .w64 .zero (lBump + 16) == some 2)
      "Wave5 loop stageLimb: tightens cap := size" cnt
    match Lir.eval cmtProg 500 [lMark, lBump, 40] lMem1 ctx with
    | .ok ([0], lMem2) =>
      assertCheck (Lir.loadWord lMem2 .w64 .zero bumpAddr == some (lMark + 40))
        "Wave5 loop commitStage: resets bump := mark + totalBytes" cnt
      assertCheck (Lir.loadWord lMem2 .w64 .zero (lMark + 24) == some 0x1122334455667788)
        "Wave5 loop commitStage: preserves limb 0" cnt
      assertCheck (Lir.loadWord lMem2 .w64 .zero (lMark + 32) == some 0x99AABBCCDDEEFF00)
        "Wave5 loop commitStage: preserves limb 1" cnt
    | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop commitStage")
  | _ => throw (IO.userError "FAIL SlowPathTest: Wave5 loop stageLimb")

def run : IO Nat := do
  let cnt ← IO.mkRef 0
  testEntryMatrix cnt
  testBootstrap cnt
  let ro ← buildRodataBigs cnt
  testLirDispatch ro cnt
  testAuditRegressions cnt
  testCertifiedBigNatReplay cnt
  testMulAddCarry64 cnt
  testFirRepInferJoins cnt
  testBigNatCarryFusion cnt
  testWave3BigNatOpts cnt
  cnt.get

end IxCCTests.BigNat.SlowPathTest

def main : IO Unit := do
  let n ← IxCCTests.BigNat.SlowPathTest.run
  IO.println s!"SlowPathTest: PASS ({n} checks)"
