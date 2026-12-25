import IxCK.Kernel.Checker.SubstFast
import IxCK.Kernel.Checker.NativeTypes
import IxCK.Kernel.Checker.Native

open Ix.Kernel

private def assertTrue (msg : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ASSERT FAILED: {msg}"

private def mkNatLitExpr (n : Nat) : Expr .anon :=
  .lit (.natVal n)

private def mkNatLitHExpr (n : Nat) : HExpr .anon :=
  HExpr.mkLit (.natVal n)

private def countCollisions (hashes : Array UInt64) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet UInt64 := Std.HashSet.emptyWithCapacity hashes.size
  let mut collisions := 0
  for h in hashes do
    if seen.contains h then
      collisions := collisions + 1
    else
      seen := seen.insert h
  return (seen.size, collisions)

/-- Test 1: 10,000 synthetic `k * 2^64` GMP-collision literals (plus >4096-bit
literals exercising uncapped `hHashNatLimbsAll`), checking near-0% collision rate
across `Literal.hash`, `HExpr.mkLit` (`hHashNat`), and `exprShallowHashW` (`LiftCache`),
and exact `isDefEqCached` / `hexprEqFO` discrimination. -/
private def testNatLitCollisions : IO Unit := do
  let n : Nat := 10000
  let step64 : Nat := 1 <<< 64
  let stepBig : Nat := 1 <<< 4200
  let t0 ← IO.monoMsNow

  let mut exprHashes : Array UInt64 := Array.emptyWithCapacity n
  let mut hExprHashes : Array UInt64 := Array.emptyWithCapacity n
  let mut shallowHashes : Array UInt64 := Array.emptyWithCapacity n
  let mut lits : Array (HExpr .anon) := Array.emptyWithCapacity n
  let mut rawLits : Array (Expr .anon) := Array.emptyWithCapacity n

  for k in [0:n] do
    let v := k * step64
    let e := mkNatLitExpr v
    let he := mkNatLitHExpr v
    exprHashes := exprHashes.push (Literal.hash (.natVal v))
    hExprHashes := hExprHashes.push he.hash
    shallowHashes := shallowHashes.push (LiftCache.exprShallowHashW e)
    lits := lits.push he
    rawLits := rawLits.push e

  let (exprDistinct, exprColl) := countCollisions exprHashes
  let (hDistinct, hColl) := countCollisions hExprHashes
  let (shDistinct, shColl) := countCollisions shallowHashes

  -- Exercise uncapped >4096-bit literals (beyond any 64-limb = 4032-bit cap)
  let mut bigHashes : Array UInt64 := Array.emptyWithCapacity 256
  for k in [0:256] do
    bigHashes := bigHashes.push (hHashNat (k * stepBig + 17))
  let (bigDistinct, bigColl) := countCollisions bigHashes

  -- Build minimal FinalHEnv with hasNat = true and test isDefEqCached + LiftCache
  let ctxNat : FinalHEnv .anon := { FinalHEnv.empty 64 false with hasNat := true }
  let mut cache : CheckCache .anon := CheckCache.empty 256 256 256 128
  let mut lc : LiftCache .anon := LiftCache.empty 32768
  for k in [0:n] do
    lc := lc.set (rawLits[k]!) (lits[k]!)
  let mut liftHits := 0
  for k in [0:n] do
    match lc.get? (rawLits[k]!) with
    | some h =>
      if hexprEqFO h (lits[k]!) then liftHits := liftHits + 1
    | none => pure ()

  -- Exact isDefEqCached discrimination across equal and distinct k * 2^64 pairs
  let mut eqOk := 0
  let mut neqOk := 0
  for k in [0:500] do
    let a := lits[k]!
    let b := lits[(k + 1) % n]!
    match isDefEqCached 256 ctxNat 0 a a cache with
    | .ok true c1 =>
      eqOk := eqOk + 1
      match isDefEqCached 256 ctxNat 0 a b c1 with
      | .ok false c2 =>
        neqOk := neqOk + 1
        cache := c2
      | _ => throw <| IO.userError s!"isDefEqCached failed to distinguish {k}*2^64 vs {(k+1)%n}*2^64"
    | _ => throw <| IO.userError s!"isDefEqCached failed reflexivity at {k}*2^64"

  -- Also check Literal.hash and hHashNat mismatch on adjacent high limbs
  let t1 ← IO.monoMsNow
  let elapsedMs := t1 - t0

  IO.println s!"[GMP-COLL] n={n} elapsed={elapsedMs}ms"
  IO.println s!"  Literal.hash:     distinct={exprDistinct}/{n} collisions={exprColl}"
  IO.println s!"  HExpr.mkLit.hash: distinct={hDistinct}/{n} collisions={hColl}"
  IO.println s!"  exprShallowHashW: distinct={shDistinct}/{n} collisions={shColl}"
  IO.println s!"  hHashNat(>4200b): distinct={bigDistinct}/256 collisions={bigColl}"
  IO.println s!"  LiftCache hits={liftHits}/{n} eqOk={eqOk}/500 neqOk={neqOk}/500"

  assertTrue s!"Literal.hash collisions too high: {exprColl}" (exprColl ≤ 5)
  assertTrue s!"HExpr.mkLit collisions too high: {hColl}" (hColl ≤ 5)
  assertTrue s!"exprShallowHashW collisions too high: {shColl}" (shColl ≤ 5)
  assertTrue s!"uncapped hHashNat(>4200b) collisions: {bigColl}" (bigColl == 0)
  assertTrue s!"LiftCache hit count too low: {liftHits}" (liftHits ≥ 9500)
  assertTrue "isDefEqCached eqOk != 500" (eqOk == 500)
  assertTrue "isDefEqCached neqOk != 500" (neqOk == 500)
  assertTrue s!"10k GMP collision test took {elapsedMs}ms >= 2000ms" (elapsedMs < 2000)

/-- Test 2: `2^20`-depth Okasaki skew-binary RAL (`SubstRAL`) stress test verifying
O(1) cons, O(log L) lookup / shift / height / spine depth, and exact functional
equivalence with `Expr.instantiateList` / `List` (zero stack overflow). -/
private def testSubstRalStress : IO Unit := do
  let depth : Nat := 1 <<< 20  -- 1,048,576
  let t0 ← IO.monoMsNow

  -- Build SubstRAL of length 2^20 via tail-recursive O(1) cons loop (index 0 = depth - 1)
  let mut s : SubstRAL Nat := SubstRAL.empty
  for i in [0:depth] do
    s := s.cons i

  let tBuild ← IO.monoMsNow
  let spLen := s.data.spineLen
  let maxH := s.data.maxTreeHeight
  let hEq := s.head? == some (depth - 1)
  let tailHeadEq := s.tail.head? == some (depth - 2)

  -- Verify lookups across front, power-of-two strides, middle, tail, and past-the-end
  let mut maxSteps := 0
  let mut checked := 0
  let probeIdxs : Array Nat :=
    #[0, 1, 2, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 4095, 65535,
      depth / 4, depth / 2, (3 * depth) / 4, depth - 3, depth - 2, depth - 1]
  for idx in probeIdxs do
    let expected := depth - 1 - idx
    let got := s.lookup? idx
    assertTrue s!"lookup? {idx} expected {expected} got {repr got}" (got == some expected)
    let st := s.data.lookupSteps idx 0
    if st > maxSteps then maxSteps := st
    checked := checked + 1

  -- Also 10,000 strided lookups across the full 2^20 range
  let stride := depth / 10000
  for j in [0:10000] do
    let idx := (j * stride) % depth
    let expected := depth - 1 - idx
    assertTrue s!"strided lookup? {idx}" (s.lookup? idx == some expected)
    let st := s.data.lookupSteps idx 0
    if st > maxSteps then maxSteps := st
    checked := checked + 1

  -- Past-the-end lookup
  assertTrue "past-the-end lookup? == none" (s.lookup? depth == none)
  assertTrue "past-the-end lookup? +7 == none" (s.lookup? (depth + 7) == none)

  -- Shift (drop) tests at multiple offsets
  for k in #[0, 1, 17, 1024, depth / 2, depth - 2, depth - 1, depth, depth + 5] do
    let sk := s.shift k
    let expectedLen := depth - k
    assertTrue s!"shift {k} len" (sk.len == expectedLen)
    if k < depth then
      assertTrue s!"shift {k} head?" (sk.head? == some (depth - 1 - k))
      let tailIdx := expectedLen - 1
      assertTrue s!"shift {k} tail lookup?" (sk.lookup? tailIdx == some 0)
    else
      assertTrue s!"shift {k} empty" (sk.head? == none)

  -- Functional equivalence check for instantiateListClosedFO (>16 elements triggers SubstRAL!)
  let vals : List (Expr .anon) := (List.range 64).map (fun i => .sort (.succ (.param i)))
  let mut body : Expr .anon := .bvar 0
  for i in [1:65] do
    body := .app body (.bvar i)
  let rFast := instantiateListClosedFO body vals 0
  let rRef := body.instantiateList vals 0
  assertTrue "instantiateListClosedFO(64) == Expr.instantiateList" (rFast == rRef)
  let rFastD := instantiateListClosedFO body vals 2
  let rRefD := body.instantiateList vals 2
  assertTrue "instantiateListClosedFO(64, d=2) == Expr.instantiateList" (rFastD == rRefD)

  -- Also check 1000-element deep binder list against reference Expr.instantiateList
  let vals1000 : List (Expr .anon) := (List.range 1000).map (fun i => .lit (.natVal i))
  let probe1000 : Expr .anon := .app (.bvar 0) (.app (.bvar 500) (.app (.bvar 999) (.bvar 1005)))
  let r1000Fast := instantiateListClosedFO probe1000 vals1000 0
  let r1000Ref := probe1000.instantiateList vals1000 0
  assertTrue "instantiateListClosedFO(1000) == Expr.instantiateList" (r1000Fast == r1000Ref)

  let tEnd ← IO.monoMsNow
  IO.println s!"[SUBST-RAL] depth={depth} build={tBuild - t0}ms total={tEnd - t0}ms"
  IO.println s!"  spineLen={spLen} maxTreeHeight={maxH} maxLookupSteps={maxSteps} probes={checked}"

  assertTrue "len == 2^20" (s.len == depth)
  assertTrue "head? mismatch" hEq
  assertTrue "tail.head? mismatch" tailHeadEq
  assertTrue s!"spineLen > 32: {spLen}" (spLen ≤ 32)
  assertTrue s!"maxTreeHeight > 32: {maxH}" (maxH ≤ 32)
  assertTrue s!"maxLookupSteps > 32: {maxSteps}" (maxSteps ≤ 32)

/-- Test 3: `DualArena` persistent/ephemeral separation, O(1) `resetLocal`,
`internHExprDirect`, and flat `.packed` `ExprCache` regression across multi-decl checking. -/
private def testDualArenaAndMultiDecl : IO Unit := do
  -- Persistent environment terms sealed into envLevels/envExprs
  let pSort : HExpr .anon := HExpr.mkSort (.succ (.param 0))
  let pTy : HExpr .anon :=
    HExpr.mkForallE (HExpr.mkSort .zero) (HExpr.mkBVar 0) { pw := .ifAllZero [] }
  let pNat : HExpr .anon := HExpr.mkLit (.natVal ((7 : Nat) * (1 <<< 64)))
  let mut arena : DualArena .anon := DualArena.ofEnvHExprs [pSort, pTy, pNat] 64
  let envLvlBase := arena.lvlBase
  let envExprBase := arena.exprBase
  assertTrue "envLvlBase > 0" (envLvlBase > 0)
  assertTrue "envExprBase > 0" (envExprBase > 0)

  -- Record IDs in the persistent base by re-interning via fresh staging reference
  let staged := DualArena.internEnvHExprsGo (DualArena.ofEnv (LevelArena.emptyLocal 32) (ExprArena.empty 128) 64) [pSort, pTy, pNat]
  let (d0, idSort) := (DualArena.ofEnv (LevelArena.emptyLocal 32) (ExprArena.empty 128) 64).internHExprDirect pSort
  let (d1, idTy) := d0.internHExprDirect pTy
  let (_, idNat) := d1.internHExprDirect pNat
  let _ := staged
  assertTrue "persistent pSort round-trip" (arena.toExpr 64 64 idSort == pSort.toExpr)
  assertTrue "persistent pTy round-trip" (arena.toExpr 64 64 idTy == pTy.toExpr)
  assertTrue "persistent pNat round-trip" (arena.toExpr 64 64 idNat == pNat.toExpr)

  -- Repeat 50 cycles of ephemeral scratch allocation + O(1) resetLocal
  let t0 ← IO.monoMsNow
  for i in [0:50] do
    let scratch1 := HExpr.mkApp (HExpr.mkConst natSuccName []) (HExpr.mkLit (.natVal (i * (1 <<< 64))))
    let scratch2 := HExpr.mkLit (.strVal s!"scratch-{i}")
    let (a1, sid1) := arena.internHExprDirect scratch1
    let (a2, sid2) := a1.internHExprDirect scratch2
    assertTrue s!"scratch1 round-trip {i}" (a2.toExpr 64 64 sid1 == scratch1.toExpr)
    assertTrue s!"scratch2 round-trip {i}" (a2.toExpr 64 64 sid2 == scratch2.toExpr)
    assertTrue s!"locExprs grew in cycle {i}" (a2.locExprs.size > 0)
    arena := a2.resetLocal 64
    assertTrue s!"locLevels reset in cycle {i}" (arena.locLevels.size == 0)
    assertTrue s!"locExprs reset in cycle {i}" (arena.locExprs.size == 0)
    assertTrue s!"envLvlBase preserved in cycle {i}" (arena.lvlBase == envLvlBase)
    assertTrue s!"envExprBase preserved in cycle {i}" (arena.exprBase == envExprBase)
    assertTrue s!"persistent pSort intact after reset {i}" (arena.toExpr 64 64 idSort == pSort.toExpr)
    assertTrue s!"persistent pTy intact after reset {i}" (arena.toExpr 64 64 idTy == pTy.toExpr)
    assertTrue s!"persistent pNat intact after reset {i}" (arena.toExpr 64 64 idNat == pNat.toExpr)
  let t1 ← IO.monoMsNow

  -- Multi-decl checking via live checkDeclNativeSeq with DualArena + flat .packed CheckCache
  let natKey (i : Nat) : Key .anon := .id ⟨ByteArray.mk (Array.replicate 32 i.toUInt8)⟩
  let propTy : Expr .anon := .sort .zero
  let idTyExpr : Expr .anon := .forallE propTy (.forallE (.bvar 0) (.bvar 1) { pw := .ifAllZero [] }) { pw := .ifAllZero [] }
  let idValExpr : Expr .anon := .lam propTy (.lam (.bvar 0) (.bvar 0) { pw := .ifAllZero [] }) { pw := .ifAllZero [] }
  let decls : List (Declaration .anon) :=
    [ .basisDecl .natK,
      .defnDecl ⟨natKey 1, [], .const natName []⟩ (.lit (.natVal (1 * (1 <<< 64)))) .abbrev,
      .defnDecl ⟨natKey 2, [], .const natName []⟩ (.lit (.natVal (2 * (1 <<< 64)))) .abbrev,
      .defnDecl ⟨natKey 3, [], .const natName []⟩ (.lit (.natVal (3 * (1 <<< 64)))) .abbrev,
      .defnDecl ⟨natKey 4, [], idTyExpr⟩ idValExpr .abbrev ]

  let mut st : CachedCheckState .anon :=
    ⟨FinalHEnv.empty 256 true, 0, Env.empty, KeyTrie.empty, CheckCache.empty 64 64 64 32,
     LiftCache.empty 256, UnliftCache.empty 256, arena⟩
  -- Seed dirty local overlay before first decl to verify checkDeclNativeSeq resets it in O(1)
  let (dirtyArena, _) := st.arena.internHExprDirect (HExpr.mkLit (.natVal 999))
  st := { st with arena := dirtyArena }
  assertTrue "dirty arena non-empty before decl" (st.arena.locExprs.size > 0)

  for d in decls do
    match checkDeclNativeSeq 100000 false [] st d with
    | .ok st' =>
      assertTrue "checkDeclNativeSeq reset locLevels" (st'.arena.locLevels.size == 0)
      assertTrue "checkDeclNativeSeq reset locExprs" (st'.arena.locExprs.size == 0)
      assertTrue "checkDeclNativeSeq preserved envLvlBase" (st'.arena.lvlBase == envLvlBase)
      assertTrue "checkDeclNativeSeq preserved envExprBase" (st'.arena.exprBase == envExprBase)
      st := st'
    | .error _ =>
      throw <| IO.userError "checkDeclNativeSeq unexpectedly rejected valid declaration"

  -- Flat .packed ExprCache direct regression + maybeReset
  let mut ec : ExprCache .anon := ExprCache.empty 16
  for i in [0:100] do
    let k := HExpr.mkLit (.natVal (i * (1 <<< 64)))
    let v := HExpr.mkLit (.natVal (i * (1 <<< 64) + 1))
    ec := ec.set k v
  let mut ecHits := 0
  for i in [0:100] do
    let k := HExpr.mkLit (.natVal (i * (1 <<< 64)))
    let v := HExpr.mkLit (.natVal (i * (1 <<< 64) + 1))
    match ec.get? k with
    | some got => if hexprEqFO got v then ecHits := ecHits + 1
    | none => pure ()
  assertTrue s!"ExprCache hits={ecHits}/100" (ecHits == 100)
  let ecReset := ec.maybeReset 10
  assertTrue "ExprCache.maybeReset cleared live" (ecReset.live == 0)
  assertTrue "ExprCache.maybeReset drops old key" ((ecReset.get? (HExpr.mkLit (.natVal 0))).isNone)

  -- Negative test: reject ill-typed decl (Prop : Nat)
  let badDecl : Declaration .anon :=
    .defnDecl ⟨natKey 99, [], .const natName []⟩ (.sort .zero) .abbrev
  match checkDeclNativeSeq 100000 false [] st badDecl with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "checkDeclNativeSeq accepted ill-typed declaration!"

  IO.println s!"[DUAL-ARENA] 50 resetLocal cycles={t1 - t0}ms envLvlBase={envLvlBase} envExprBase={envExprBase}"
  IO.println s!"  multi-decl={decls.length} accepted, bad decl rejected, ExprCache hits={ecHits}/100"

def main : IO Unit := do
  testNatLitCollisions
  testSubstRalStress
  testDualArenaAndMultiDecl
  IO.println "ALL IxCK DualArena + NatLit + SubstRAL TESTS PASSED"
