import IxCC.Anf.Defun
import IxCC.Anf.Defun.Flow
import IxCC.Anf.Defun.Narrow
import IxCC.Anf.DeadParam
import IxCC.Anf.DictSpec
import IxCC.Anf.Pipeline.Closures
import IxCC.Cfg.Rc.NatCells
import IxCC.Recheck.Codec.Cert
import IxCC.Fir.Lower
import IxCCTests.Anf.Defun

/-! # Tests for Wave 1 Tracks C1+C2: known-dispatch shrink, P9 flow narrowing, P5 dead-param stripping

Covers:
1. Post-P8 known-dispatch shrink (`Walk.Fires.knownDispatch > 0`, dead-`con`
   elimination, and `Prune` removing the dead dispatcher + lifted lambdas).
2. P9 flow analysis (`Flow.analyse`) and dispatch narrowing (`Narrow.run`):
   - multi-closure program with 6 closure keys where sites only receive 1–2 keys;
   - no default arms (`Rt.checkSwitches`-compatible), `Fir.lower` accepts;
   - dishonest / wrong / out-of-bounds certificates fall back safely to `P` unchanged.
3. P5 erased/dead-parameter stripping (`DeadParam.run`):
   - 8-parameter helper with 4 erased/unused slots (`StateT.bind` shape) shrinks
     to a 4-parameter worker (`≤ 7` tail-call register limit);
   - transitive dead parameters over 2 rounds;
   - all-dead parameters keep ≥ 1 parameter; roots and dispatchers stay untouched.
4. `PostCert` + the binary middle-end codec (`Recheck.Codec.putMid` / `getMid`): round-trip,
   plain omission, and refusal of truncated, trailing and over-budget bytes. -/

namespace IxCCTests.Anf.ClosuresOpt

open IxCC.Anf
open IxCCTests.Src (Assert expect)
open IxCCTests.Anf (runAnf anfOutcome)
open IxCCTests.Anf.Defun (prog gd b x lit add mul fn checkOutput)

private def isDisp (gd : GDef) : Bool :=
  match gd.key with | .dispatch _ => true | _ => false

private def countDisps (P : Program) : Nat :=
  (P.globalList.filter fun (_, g) => isDisp g).length

mutual

private def hasDefaultCase : Exp → Bool
  | .bind _ _ e => hasDefaultCase e
  | .join _ _ b e => hasDefaultCase b || hasDefaultCase e
  | .case _ alts d => d.isSome || hasDefaultAlts alts
  | .tick e => hasDefaultCase e
  | _ => false

private def hasDefaultAlts : List Alt → Bool
  | [] => false
  | .mk _ _ b :: rest => hasDefaultCase b || hasDefaultAlts rest

end

/-! ## 1. Known-dispatch shrink + dead-con + prune -/

def testKnownDispatch (a : Assert) : IO String := do
  -- root(n) = let f = fn [x] => add x n in app f [7]
  -- After P8: root constructs clo(lam, [n]) and calls dispatch 1.
  -- Post-P8 shrink fires `knownDispatch`, inlines/shrinks the arm, eliminates dead `con`,
  -- and `Prune` removes the dispatcher.
  let p := prog [
    gd 0 1 (b (fn 1 (b (add (x 0) (x 1)) (.ret (x 0))))
            (b (.app (x 0) [lit 7]) (.ret (x 0))))
  ] [0]
  let q8 ← IO.ofExcept (IxCC.Anf.defun p)
  expect a (countDisps q8 == 1) s!"known-dispatch: expected 1 dispatcher after P8, got {countDisps q8}"
  let (cert, _, fires) ← IO.ofExcept (IxCC.Anf.Shrink.produce {} q8)
  expect a (fires.knownDispatch > 0)
    s!"known-dispatch: expected fires.knownDispatch > 0, got {fires.render}"
  let q2r ← IO.ofExcept (IxCC.Anf.Shrink.run {} cert q8)
  let qp := IxCC.Anf.Prune.run q2r
  expect a (countDisps qp == 0)
    s!"known-dispatch: expected 0 dispatchers after shrink+prune, got {countDisps qp}\n{qp.render}"
  checkOutput a p qp "known-dispatch"
  for n in [0, 5, 42] do
    let r1 ← runAnf p 100 0 [n]
    let r2 ← runAnf qp 100 0 [n]
    expect a (anfOutcome r1 == anfOutcome r2)
      s!"known-dispatch({n}): {anfOutcome r1} vs {anfOutcome r2}"
    expect a (anfOutcome r2 == s!"ok lit {n + 7}")
      s!"known-dispatch({n}): expected ok lit {n + 7}, got {anfOutcome r2}"
  -- Also test via full `Anf.Pipeline.closures`: collapses to 0 dispatchers.
  let qc ← IO.ofExcept (IxCC.Anf.Pipeline.closures [1] p)
  expect a (countDisps qc == 0)
    s!"known-dispatch closures: expected 0 dispatchers, got {countDisps qc}"
  let rc ← runAnf qc 100 (qc.roots.headD 0) [13]
  expect a (anfOutcome rc == "ok lit 20") s!"known-dispatch closures(13): {anfOutcome rc}"
  return s!"known-dispatch: fires={fires.knownDispatch}, dispatchers 1→0 (shrink+prune & closures)"

/-! ## 2. P9 flow-directed dispatch narrowing (honest + dishonest certs) -/

/-- Build a program with 6 distinct 1-arg closures in `dispatch 1`, where helper
`applyPair` only ever receives 2 of them (selected dynamically by a Nat arg `k`),
and helper `applyOther` only receives 4 of them — so `Flow.analyse P 2` narrows
`applyPair`'s dispatch site from 6 arms to 2 arms while keeping `applyOther` on
the dispatcher (or `Flow.analyse P 4` narrows both!). -/
private def mkMultiCloProg : Program :=
  -- g0(sel, v): if sel == 0 then fn y => y + 1 else fn y => y + 2
  -- g1(sel, v): chooses among 4 more closures (y + 3, y + 4, y + 5, y + 6)
  -- g2(f, v): app f [v]   (not inlined into g0/g1 if we make g2 recursive or call via P8 directly)
  -- To prevent P2 from folding `f` statically at `g2`, `g0` passes the dynamically chosen `f` to `g2`.
  let mkAdd (k : Nat) : Bind := fn 1 (b (add (x 0) (lit k)) (.ret (x 0)))
  let body0 : Exp :=
    .case (x 1)
      [.mk Defun.natZ 0 (b (mkAdd 1) (b (.call 2 [x 0, x 1]) (.ret (x 0)))),
       .mk Defun.natS 1 (b (mkAdd 2) (b (.call 2 [x 0, x 2]) (.ret (x 0))))]
      none
  let body1 : Exp :=
    .case (x 1)
      [.mk Defun.natZ 0 (b (mkAdd 3) (b (.call 3 [x 0, x 1]) (.ret (x 0)))),
       .mk Defun.natS 1
         (.case (x 0)
           [.mk Defun.natZ 0 (b (mkAdd 4) (b (.call 3 [x 0, x 2]) (.ret (x 0)))),
            .mk Defun.natS 1
              (.case (x 0)
                [.mk Defun.natZ 0 (b (mkAdd 5) (b (.call 3 [x 0, x 3]) (.ret (x 0)))),
                 .mk Defun.natS 1 (b (mkAdd 6) (b (.call 3 [x 0, x 4]) (.ret (x 0))))]
                none)]
           none)]
      none
  -- g2(f, v) = app f [v]; g3(f, v) = app f [v]
  let bodyApply : Exp := b (.app (x 1) [x 0]) (.ret (x 0))
  -- root(sel, v) = let a = call g0 [sel, v]; let b = call g1 [sel, v]; add a b
  let bodyRoot : Exp :=
    b (.call 0 [x 1, x 0])
      (b (.call 1 [x 2, x 1])
        (b (add (x 1) (x 0)) (.ret (x 0))))
  prog [
    gd 0 2 body0,
    gd 1 2 body1,
    gd 2 2 bodyApply,
    gd 3 2 bodyApply,
    gd 4 2 bodyRoot
  ] [4]

def testNarrowing (a : Assert) : IO String := do
  let p := mkMultiCloProg
  let q8 ← IO.ofExcept (IxCC.Anf.defun p)
  expect a (countDisps q8 == 1) s!"P9: expected 1 mega-dispatcher after P8, got {countDisps q8}"
  -- Analyze with maxArms = 4: both g2 (2 keys) and g3 (4 keys) narrow from 6 arms!
  let some cert := IxCC.Anf.Defun.Flow.analyse q8 4
    | do expect a false "P9: Flow.analyse returned none on 6-closure multi-site program"; return ""
  expect a (IxCC.Anf.Defun.Narrow.checkCert cert) "P9: Flow.analyse produced cert failing checkCert"
  let qn := IxCC.Anf.Defun.Narrow.run cert q8
  -- Verify no default arms were introduced (Rt.checkSwitches compatibility!)
  expect a (qn.globalList.all fun (_, g) => !hasDefaultCase g.body)
    "P9: Narrow.run introduced a case default arm"
  let qp := IxCC.Anf.Prune.run qn
  expect a (countDisps qp == 0)
    s!"P9: expected mega-dispatcher eliminated after narrow+prune, got {countDisps qp}\n{qp.render}"
  checkOutput a p qp "P9 narrowed"
  -- Check semantic agreement on all 4 selector branches
  for (sel, v, want) in [(0, 10, 24), (1, 10, 26), (2, 10, 27), (3, 10, 28)] do
    let r8 ← runAnf q8 200 4 [sel, v]
    let rn ← runAnf qp 200 (qp.roots.headD 0) [sel, v]
    expect a (anfOutcome r8 == s!"ok lit {want}") s!"P9 q8({sel},{v}): {anfOutcome r8}"
    expect a (anfOutcome rn == s!"ok lit {want}") s!"P9 qp({sel},{v}): {anfOutcome rn}"
  -- Dishonest / adversarial certificates must fail validation and leave q8 unchanged!
  let bogusEmpty : IxCC.Anf.Defun.Narrow.Cert :=
    { maxArms := 4, params := [(2, [some [], some []]), (3, [some [], some []])] }
  let qBad1 := IxCC.Anf.Defun.Narrow.run bogusEmpty q8
  expect a (qBad1.beq q8) "P9: bogus empty-flow cert should be rejected and return P unchanged"
  let bogusWrongKey : IxCC.Anf.Defun.Narrow.Cert :=
    { cert with params := cert.params.map fun (g, ps) =>
        if g == 2 then (g, [some [0], some []]) else (g, ps) }
  let qBad2 := IxCC.Anf.Defun.Narrow.run bogusWrongKey q8
  expect a (qBad2.beq q8) "P9: bogus missing-key cert should be rejected and return P unchanged"
  let bogusOob : IxCC.Anf.Defun.Narrow.Cert :=
    { cert with params := [(2, [some [9999], some []])] }
  let qBad3 := IxCC.Anf.Defun.Narrow.run bogusOob q8
  -- Out-of-bounds index decodes to `none` (⊤), which is sound and does not narrow site 2.
  checkOutput a p qBad3 "P9 oob cert"
  for (sel, v, want) in [(0, 10, 24), (1, 10, 26)] do
    let r ← runAnf qBad3 200 4 [sel, v]
    expect a (anfOutcome r == s!"ok lit {want}") s!"P9 qBad3({sel},{v}): {anfOutcome r}"
  return "P9 flow narrowing: 6-arm mega-dispatcher narrowed (2+4 arms) and pruned to 0; dishonest certs safely refused"

/-! ## 3. P5 erased/dead-parameter stripping -/

def testDeadParam (a : Assert) : IO String := do
  -- `helper` has 8 params [p0..p7] (like StateT.bind): only p2, p4, p6, p7 are used;
  -- p0, p1, p3, p5 are erased `□` slots (occ == 0).
  -- In de Bruijn indices (param i of 8 is var (7 - i)):
  --   p2 = var 5, p4 = var 3, p6 = var 1, p7 = var 0
  let helperBody : Exp :=
    b (add (x 5) (x 3))
      (b (add (x 0) (x 2))
        (b (add (x 0) (x 2)) (.ret (x 0))))
  -- `caller` has 5 params [a, dead1, b, c, d]; passes dead1 only to helper's erased slot p1!
  -- Round 1 strips helper (8 → 4 params) and rewrites caller's call to drop dead1.
  -- Round 2 sees dead1 now has occ == 0 in caller and strips caller (5 → 4 params)!
  -- In caller (5 params): a=x4, dead1=x3, b=x2, c=x1, d=x0
  let callerBody : Exp :=
    b (.call 0 [.box, x 3, x 4, .box, x 2, .box, x 1, x 0]) (.ret (x 0))
  -- `allDead` has 3 params, uses none (returns lit 99): keeps 1 param (arity stays > 0).
  let allDeadBody : Exp := .ret (lit 99)
  -- `root` has 2 params [u, v] where u is unused: roots MUST NOT be stripped!
  let rootBody : Exp :=
    b (.call 1 [x 0, lit 777, lit 10, lit 20, lit 30])
      (b (.call 2 [lit 1, lit 2, lit 3])
        (b (add (x 1) (x 0)) (.ret (x 0))))
  let p := prog [
    gd 0 8 helperBody,
    gd 1 5 callerBody,
    gd 2 3 allDeadBody,
    gd 3 2 rootBody
  ] [3]
  -- Round 1 + prune
  let p1 := IxCC.Anf.Prune.run (IxCC.Anf.DeadParam.run p)
  checkOutput a p p1 "P5 round 1"
  -- Helper (was 8 params) is now pruned; its worker has 4 params (≤ 7)!
  expect a (p1.globalList.all fun (_, g) => g.ps.length ≤ 5)
    s!"P5 round 1: expected all globals ≤ 5 params, got {p1.globalList.map fun (i, g) => (i, g.ps.length)}"
  -- Root stays at arity 2!
  expect a (p1.arity? (p1.roots.headD 0) == some 2)
    s!"P5 round 1: root arity changed to {p1.arity? (p1.roots.headD 0)}"
  -- Round 2 + prune: `caller` (5 params, with `dead1` now unused) shrinks 5 → 4!
  let p2 := IxCC.Anf.Prune.run (IxCC.Anf.DeadParam.run p1)
  checkOutput a p p2 "P5 round 2"
  expect a (p2.globalList.all fun (_, g) => g.ps.length ≤ 4)
    s!"P5 round 2: expected all globals ≤ 4 params (transitive strip), got {p2.globalList.map fun (i, g) => (i, g.ps.length)}"
  -- All-dead helper kept ≥ 1 param (never drops to 0-arity CAF)
  expect a (p2.globalList.all fun (_, g) => g.ps.length ≥ 1)
    s!"P5 round 2: a function global dropped to arity 0"
  -- Semantic agreement
  for (u, v) in [(0, 1), (5, 7), (100, 25)] do
    let r0 ← runAnf p 100 3 [u, v]
    let r2 ← runAnf p2 100 (p2.roots.headD 0) [u, v]
    expect a (anfOutcome r0 == s!"ok lit {v + 10 + 20 + 30 + 99}")
      s!"P5 source({u},{v}): {anfOutcome r0}"
    expect a (anfOutcome r2 == anfOutcome r0)
      s!"P5 stripped({u},{v}): {anfOutcome r2} vs {anfOutcome r0}"
  return "P5 dead-param stripping: 8→4 worker, transitive 5→4 in round 2, all-dead≥1, root preserved"

/-! ## 4. `PostCert` + the binary `putMid` / `getMid` round-trip -/

def midBytes (c : IxCC.Anf.Pipeline.Cert) : ByteArray :=
  ⟨(IxCC.Recheck.Codec.putMid c).toArray⟩

def midOf? (bytes : ByteArray) : Option IxCC.Anf.Pipeline.Cert :=
  IxCC.Recheck.Codec.decodeAll IxCC.Recheck.Codec.getMid bytes

def testMidCodec (a : Assert) : IO String := do
  -- Plain cert (`post = none`): its encoding ends with the empty-option byte
  let plainCert : IxCC.Anf.Pipeline.Cert := { shrink := {}, steps := [.prune], post := none }
  let plainBytes := midBytes plainCert
  expect a (plainBytes.data.back? == some 0) "putMid: plain cert should end with an absent 'post'"
  match midOf? plainBytes with
  | some plainBack =>
    expect a (plainBack.post.isNone) "getMid: plain cert did not round-trip post=none"
  | none => expect a false "getMid: refused the plain cert"
  -- Non-empty post cert with all 5 PostStep kinds round-trips identically
  let nc : IxCC.Anf.Defun.Narrow.Cert :=
    { maxArms := 4
      params := [(1, [some [0, 2], none])]
      rets := [(1, some [0])]
      fields := [(0, [some [], some [2]])]
      joins := [(1, [[some [0]]])]
      siteRets := [(1, [some []])] }
  let pc : IxCC.Anf.Pipeline.PostCert :=
    { baseSize := 12
      shrink := { caseOfCase := 256, smallJoin := 16 }
      steps := [.shrink [2, 1, 0], .inline [(0, [1, 2])], .prune, .narrow nc, .deadParam] }
  let fullCert : IxCC.Anf.Pipeline.Cert := { shrink := {}, steps := [.prune], post := some pc }
  let b1 := midBytes fullCert
  match midOf? b1 with
  | some back =>
    let b2 := midBytes back
    expect a (b1.data == b2.data)
      s!"putMid/getMid round-trip mismatch:\n  {b1.data}\n  {b2.data}"
    expect a back.post.isSome "getMid: full cert lost its 'post'"
  | none => expect a false "getMid: refused the full cert"
  -- Hostile bytes: every proper prefix and a trailing byte are refused
  expect a ((List.range b1.size).all fun n => (midOf? (b1.extract 0 n)).isNone)
    "getMid: accepted a truncated cert"
  expect a (midOf? (b1.push 0)).isNone "getMid: accepted a cert with a trailing byte"
  -- Over-budget P9 cert (maxArms > 16) is refused by `getMid`
  let badNc : IxCC.Anf.Defun.Narrow.Cert := { maxArms := 99 }
  let badCert : IxCC.Anf.Pipeline.Cert :=
    { shrink := {}, steps := [], post := some { baseSize := 1, steps := [.narrow badNc] } }
  expect a (midOf? (midBytes badCert)).isNone
    "getMid: accepted over-budget P9 cert (maxArms=99)"
  return "post-P8 binary codec: plain has no 'post'; all 5 PostStep kinds round-trip; truncation, trailing byte and over-budget refused"

/-! ## 5. Post-P8 root-group separation (`DictSpec.separateRootGroupsPost`) -/

private def reachAnf (P : Program) (roots : List GlobalId) : IxCC.Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  IxCC.Anf.Prune.reach P (P.size + total + roots.length + 1) roots .leaf

private def countSharedAnf (P : Program) (nUser : Nat) : Nat :=
  let uR := reachAnf P (P.roots.take nUser)
  let lR := reachAnf P (P.roots.drop nUser)
  (P.globalList.filter fun (g, _) => uR.contains g && lR.contains g).length

def testSeparateRootGroupsPost (a : Assert) : IO String := do
  -- Case A: recursive library loop (`g4`) calls a shared dictionary wrapper (`g2`, `app f [a, b]`)
  -- with a known primitive wrapper (`g1`), while user code (`g3`) partially applies `g2` so
  -- `dispatch 2` contains a closure arm for `g2` (`g2 <-> dispatch 2` spurious cycle).
  -- `Inline.recursive` falsely flags `g2` as recursive; `Inline.directRecursive` does not.
  let g0UserHelper := gd 0 2 (b (mul (x 1) (x 0)) (b (add (x 0) (lit 1)) (.ret (x 0))))
  let g1AddWrap : GDef :=
    { key := .wrapper (.prim .add) [], ps := [.many, .many], body := b (add (x 1) (x 0)) (.ret (x 0)) }
  let g2Apply2 := gd 2 3 (b (.app (x 2) [x 1, x 0]) (.ret (x 0)))
  let g3UserRoot := gd 3 2
    (b (fn 2 (b (.call 0 [x 1, x 0]) (.ret (x 0))))
      (b (.glob 2)
        (b (.app (x 0) [x 1])
          (b (.app (x 0) [x 4, x 3]) (.ret (x 0))))))
  let g4LibLoop := gd 4 2
    (.case (x 1)
      [.mk Defun.natZ 0 (.ret (x 0)),
       .mk Defun.natS 1
         (b (.glob 1)
           (b (.call 2 [x 0, x 2, lit 1])
             (b (.call 4 [x 2, x 0]) (.ret (x 0)))))]
      none)
  let g5LibRoot := gd 5 2 (b (.call 4 [x 1, x 0]) (.ret (x 0)))
  let pA := prog [g0UserHelper, g1AddWrap, g2Apply2, g3UserRoot, g4LibLoop, g5LibRoot] [3, 5]
  let q8A ← IO.ofExcept (IxCC.Anf.defun pA)
  -- Pre-fix regression invariant: `g2` is in `Inline.recursive q8A` (spurious dispatcher cycle)
  -- and NOT in `Inline.directRecursive q8A`, and `g0UserHelper` is falsely pulled into `libReach`.
  expect a ((IxCC.Anf.Inline.recursive q8A).contains 2)
    "separateRootGroupsPost(A): expected g2 to cycle through dispatch 2 under Inline.recursive"
  expect a (!(IxCC.Anf.Inline.directRecursive q8A).contains 2)
    "separateRootGroupsPost(A): g2 should not be directly recursive"
  expect a (countSharedAnf q8A 1 > 0)
    "separateRootGroupsPost(A): expected shared globals before separation"
  let trA0 : IxCC.Anf.Pipeline.Trace :=
    { cert := { post := some { baseSize := pA.size, steps := [] } }
      stages := [("P1", pA)]
      fires := {}
      postOut := some q8A }
  let trA := IxCC.Anf.DictSpec.separateRootGroupsPost {} trA0 1
  let some pcA := trA.cert.post | do
    expect a false "separateRootGroupsPost(A): lost post cert"; return ""
  expect a (IxCC.Anf.Pipeline.checkPostCert pcA)
    "separateRootGroupsPost(A): checkPostCert rejected extended post cert"
  let qRepA ← IO.ofExcept (IxCC.Anf.Pipeline.runPost pcA q8A)
  expect a (countSharedAnf qRepA 1 == 0)
    s!"separateRootGroupsPost(A): expected 0 shared globals after replay, got {countSharedAnf qRepA 1}\n{qRepA.render}"
  let libReachA := reachAnf qRepA (qRepA.roots.drop 1)
  expect a (qRepA.globalList.all fun (g, gd) => !(libReachA.contains g && isDisp gd))
    "separateRootGroupsPost(A): library still reaches a dispatcher after separation"
  let firA ← IO.ofExcept ((IxCC.Fir.lower qRepA).mapError (·.render))
  let libExpA := firA.exports.drop 1
  expect a (IxCC.Cfg.Rc.NatCells.librarySharing firA
      (IxCC.Cfg.Rc.NatCells.reachFrom firA libExpA) libExpA |>.isNone)
    "separateRootGroupsPost(A): Fir librarySharing still rejects separated program"
  for (u, v) in [(3, 4), (5, 2), (0, 9)] do
    let rU0 ← runAnf pA 200 3 [u, v]
    let rU1 ← runAnf qRepA 200 (qRepA.roots[0]!) [u, v]
    expect a (anfOutcome rU0 == s!"ok lit {u * v + 1}" && anfOutcome rU1 == anfOutcome rU0)
      s!"separateRootGroupsPost(A) user({u},{v}): {anfOutcome rU0} vs {anfOutcome rU1}"
    let rL0 ← runAnf pA 200 5 [u, v]
    let rL1 ← runAnf qRepA 200 (qRepA.roots[1]!) [u, v]
    expect a (anfOutcome rL0 == s!"ok lit {u + v}" && anfOutcome rL1 == anfOutcome rL0)
      s!"separateRootGroupsPost(A) lib({u},{v}): {anfOutcome rL0} vs {anfOutcome rL1}"
  -- Case B: direct library dispatch call on a dynamically chosen closure (cannot be resolved by
  -- syntactic shrink); Phase 1b narrows via 0-CFA (`PostStep.narrow`) to sever the dispatcher.
  let b0UserHelper := gd 0 1 (b (mul (x 0) (lit 3)) (.ret (x 0)))
  let b1UserPick := gd 1 1
    (.case (x 0)
      [.mk Defun.natZ 0 (b (fn 1 (b (.call 0 [x 0]) (.ret (x 0)))) (.ret (x 0))),
       .mk Defun.natS 1 (b (fn 1 (b (add (x 0) (lit 10)) (.ret (x 0)))) (.ret (x 0)))]
      none)
  let b2UserRoot := gd 2 2 (b (.call 1 [x 1]) (b (.app (x 0) [x 1]) (.ret (x 0))))
  let b3LibPick := gd 3 1
    (.case (x 0)
      [.mk Defun.natZ 0 (b (fn 1 (b (add (x 0) (lit 1)) (.ret (x 0)))) (.ret (x 0))),
       .mk Defun.natS 1 (b (fn 1 (b (add (x 0) (lit 2)) (.ret (x 0)))) (.ret (x 0)))]
      none)
  let b4LibRoot := gd 4 2 (b (.call 3 [x 1]) (b (.app (x 0) [x 1]) (.ret (x 0))))
  let pB := prog [b0UserHelper, b1UserPick, b2UserRoot, b3LibPick, b4LibRoot] [2, 4]
  let q8B ← IO.ofExcept (IxCC.Anf.defun pB)
  expect a (countSharedAnf q8B 1 > 0)
    "separateRootGroupsPost(B): expected shared dispatcher before separation"
  let trB0 : IxCC.Anf.Pipeline.Trace :=
    { cert := { post := some { baseSize := pB.size, steps := [] } }
      stages := [("P1", pB)]
      fires := {}
      postOut := some q8B }
  let trB := IxCC.Anf.DictSpec.separateRootGroupsPost {} trB0 1
  let some pcB := trB.cert.post | do
    expect a false "separateRootGroupsPost(B): lost post cert"; return ""
  expect a (IxCC.Anf.Pipeline.checkPostCert pcB)
    "separateRootGroupsPost(B): checkPostCert rejected extended post cert"
  expect a (pcB.steps.any IxCC.Anf.Pipeline.PostStep.isNarrow)
    "separateRootGroupsPost(B): expected Phase 1b PostStep.narrow"
  let qRepB ← IO.ofExcept (IxCC.Anf.Pipeline.runPost pcB q8B)
  expect a (countSharedAnf qRepB 1 == 0)
    s!"separateRootGroupsPost(B): expected 0 shared globals after replay, got {countSharedAnf qRepB 1}\n{qRepB.render}"
  let firB ← IO.ofExcept ((IxCC.Fir.lower qRepB).mapError (·.render))
  let libExpB := firB.exports.drop 1
  expect a (IxCC.Cfg.Rc.NatCells.librarySharing firB
      (IxCC.Cfg.Rc.NatCells.reachFrom firB libExpB) libExpB |>.isNone)
    "separateRootGroupsPost(B): Fir librarySharing still rejects narrowed program"
  for (sel, v, expU, expL) in [(0, 7, 21, 8), (1, 7, 17, 9)] do
    let rU0 ← runAnf pB 200 2 [sel, v]
    let rU1 ← runAnf qRepB 200 (qRepB.roots[0]!) [sel, v]
    expect a (anfOutcome rU0 == s!"ok lit {expU}" && anfOutcome rU1 == anfOutcome rU0)
      s!"separateRootGroupsPost(B) user({sel},{v}): {anfOutcome rU0} vs {anfOutcome rU1}"
    let rL0 ← runAnf pB 200 4 [sel, v]
    let rL1 ← runAnf qRepB 200 (qRepB.roots[1]!) [sel, v]
    expect a (anfOutcome rL0 == s!"ok lit {expL}" && anfOutcome rL1 == anfOutcome rL0)
      s!"separateRootGroupsPost(B) lib({sel},{v}): {anfOutcome rL0} vs {anfOutcome rL1}"
  -- Case C: library-only dispatcher bridge (`c2`, not in `userReach`) called by a recursive library
  -- loop (`c4`), pulling `dispatch 2` and `c0UserHelper` into `libReach`; Phase 0a collapses `c2`
  -- into `c4` before Phase 1 so `dispatch 2` leaves `libReach` immediately.
  let c0UserHelper := gd 0 2 (b (mul (x 1) (x 0)) (b (add (x 0) (lit 1)) (.ret (x 0))))
  let c1AddWrap : GDef :=
    { key := .wrapper (.prim .add) [], ps := [.many, .many], body := b (add (x 1) (x 0)) (.ret (x 0)) }
  let c2LibBridge := gd 2 3 (b (.app (x 2) [x 1, x 0]) (.ret (x 0)))
  let c3UserRoot := gd 3 2
    (b (fn 2 (b (.call 0 [x 1, x 0]) (.ret (x 0))))
      (b (.app (x 0) [x 2, x 1]) (.ret (x 0))))
  let c4LibLoop := gd 4 2
    (.case (x 1)
      [.mk Defun.natZ 0 (.ret (x 0)),
       .mk Defun.natS 1
         (b (.glob 1)
           (b (.call 2 [x 0, x 2, lit 1])
             (b (.call 4 [x 2, x 0]) (.ret (x 0)))))]
      none)
  let c5LibRoot := gd 5 2 (b (.call 4 [x 1, x 0]) (.ret (x 0)))
  let pC := prog [c0UserHelper, c1AddWrap, c2LibBridge, c3UserRoot, c4LibLoop, c5LibRoot] [3, 5]
  let q8C ← IO.ofExcept (IxCC.Anf.defun pC)
  let uRC0 := reachAnf q8C (q8C.roots.take 1)
  let lRC0 := reachAnf q8C (q8C.roots.drop 1)
  expect a (lRC0.contains 2 && !uRC0.contains 2)
    "separateRootGroupsPost(C): expected c2LibBridge to be library-only before separation"
  expect a (countSharedAnf q8C 1 > 0)
    "separateRootGroupsPost(C): expected shared globals via dispatch 2 before separation"
  let trC0 : IxCC.Anf.Pipeline.Trace :=
    { cert := { post := some { baseSize := pC.size, steps := [] } }
      stages := [("P1", pC)]
      fires := {}
      postOut := some q8C }
  let trC := IxCC.Anf.DictSpec.separateRootGroupsPost {} trC0 1
  let some pcC := trC.cert.post | do
    expect a false "separateRootGroupsPost(C): lost post cert"; return ""
  expect a (IxCC.Anf.Pipeline.checkPostCert pcC)
    "separateRootGroupsPost(C): checkPostCert rejected extended post cert"
  let qRepC ← IO.ofExcept (IxCC.Anf.Pipeline.runPost pcC q8C)
  expect a (countSharedAnf qRepC 1 == 0)
    s!"separateRootGroupsPost(C): expected 0 shared globals after replay, got {countSharedAnf qRepC 1}\n{qRepC.render}"
  let libReachC := reachAnf qRepC (qRepC.roots.drop 1)
  expect a (qRepC.globalList.all fun (g, gd) => !(libReachC.contains g && isDisp gd))
    "separateRootGroupsPost(C): library still reaches a dispatcher after separation"
  let firC ← IO.ofExcept ((IxCC.Fir.lower qRepC).mapError (·.render))
  let libExpC := firC.exports.drop 1
  expect a (IxCC.Cfg.Rc.NatCells.librarySharing firC
      (IxCC.Cfg.Rc.NatCells.reachFrom firC libExpC) libExpC |>.isNone)
    "separateRootGroupsPost(C): Fir librarySharing still rejects separated program"
  for (u, v) in [(3, 4), (5, 2), (0, 9)] do
    let rU0 ← runAnf pC 200 3 [u, v]
    let rU1 ← runAnf qRepC 200 (qRepC.roots[0]!) [u, v]
    expect a (anfOutcome rU0 == s!"ok lit {u * v + 1}" && anfOutcome rU1 == anfOutcome rU0)
      s!"separateRootGroupsPost(C) user({u},{v}): {anfOutcome rU0} vs {anfOutcome rU1}"
    let rL0 ← runAnf pC 200 5 [u, v]
    let rL1 ← runAnf qRepC 200 (qRepC.roots[1]!) [u, v]
    expect a (anfOutcome rL0 == s!"ok lit {u + v}" && anfOutcome rL1 == anfOutcome rL0)
      s!"separateRootGroupsPost(C) lib({u},{v}): {anfOutcome rL0} vs {anfOutcome rL1}"
  return "separateRootGroupsPost: shared cycle bridge, lib-only bridge, & Phase 1b 0-CFA narrowing all reach 0 shared globals + librarySharing=none"

def run (a : Assert) : IO (Array String) := do
  let l1 ← testKnownDispatch a
  let l2 ← testNarrowing a
  let l3 ← testDeadParam a
  let l4 ← testMidCodec a
  let l5 ← testSeparateRootGroupsPost a
  return #[l1, l2, l3, l4, l5]

end IxCCTests.Anf.ClosuresOpt
