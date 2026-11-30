import IxCCTests.Lam.Support
import IxCCTests.Src.ArrayRules
import IxCCTests.Src.Relevance.Checker

/-! Erasure of the array primitives and Phase 1 eager array conversions (lane `erase-prims`,
decision D1 of `plans/ONE-PIPELINE.md`):

* on Lean 4.34.1's own `Array`/`ByteArray` code (`fixtures/ixon-v4/src-arrays`,
  `IxCCTests/Fixtures/SrcArrays.lean`): with arrays on (`Table.Config.arrays`, the `arr` table
  entries of lane `src-prims`), erasure accepts every root, passes `WellFormed` and `ModesOk`,
  holds array primitives (`Lam.Prim.arr`), and runs in Lam to Lean's native values; with arrays
  off, erasure emits no array primitive;
* on the real Lean 4.34.1 `Init` pins from `src-arrays`, `arrConvB` holds and roots using
  `#[]` (`Array.mk List.nil`), `#[n, 7]` (`Array.mk`), and `Array.toList` (`.proj Array 0`)
  pass erasure (`ofListLoop` / `toListLoop` emitted) and run to the exact expected values;
* on a synthetic checked world with `arr` entries, all Phase 1 conversion forms (`#[]`, `#[...]`,
  `Array.toList`, `Array.casesOn` with λ and non-λ minors, unsaturated `Array.mk` and
  `Array.casesOn` wrappers, marker elements, and stuck `Array.mk` on a non-list) pass
  `Relevance.check`, `Lam.erase`, `WellFormed`, `ModesOk`, and differential comparison against
  SrcEval (including the timeout clause and clock monotonicity). -/

namespace IxCCTests.Lam.Arrays

open IxCC IxCC.Src IxCC.Src.Relevance IxCCTests.Src IxCCTests.Lam
open IxCCTests.Src.ArrayRules (load roots inputs arrEntries)
open IxCCTests.Src.Relevance.Checker (annOf rootKeys)

/-- The array primitives a Lam term holds. -/
partial def arrOps : IxCC.Lam.Term → List Src.ArrOp
  | .prim (.arr op) args => op :: args.flatMap arrOps
  | .prim _ args | .con _ args => args.flatMap arrOps
  | .lam _ _ b | .tick b | .proj _ _ b => arrOps b
  | .app f a _ | .letE _ f a => arrOps f ++ arrOps a
  | .case s alts d =>
    arrOps s ++ alts.flatMap (fun | .mk _ _ b => arrOps b) ++ (d.map arrOps).getD []
  | _ => []

def programOps (L : IxCC.Lam.Program) : List Src.ArrOp :=
  L.globalList.flatMap fun (_, gl) => arrOps gl.body

def globalKeys (L : IxCC.Lam.Program) : List Key.GKey :=
  L.globalList.map (·.2.key)

/-- Differential comparison for programs with array conversion loops (which charge extra Lam
clock per element, so `ll ≥ sl` holds without requiring `ll == sl`). -/
def compareArrRun (a : Assert) (e : Erased) (root : CId) (args : List Nat) (clock : Nat)
    (label : String) : IO Unit := do
  let g ← lamRoot e root
  let rs ← runSrc e.src clock root args
  let rl ← runLam e.lam clock g args
  let msg := fun (s : String) => s!"{label} {args}: {s} (SrcEval {outcome rs}, Lam {lamOutcome rl})"
  match rs with
  | .ok v =>
    let rl ← if notTimeout rl then pure rl else runLam e.lam (8 * clock) g args
    match rl with
    | .ok w =>
      let got := IxCC.Lam.readback e.lam w
      let want := expectedObs e v
      expect a (want.isSome && want == got)
        (msg s!"Lam readback {repr got}, expected {repr want}")
      let srcObs := readback e.src e.checked.keeps v
      match v with
      | .lit _ => expect a (srcObs == got) (msg "Nat readback differs")
      | _ => pure ()
    | _ => expect a false (msg "SrcEval returns a value, Lam does not")
    let some sl ← leastClock (fun k => do return notTimeout (← runSrc e.src k root args)) clock
      | do expect a false (msg "no SrcEval least clock"); return ()
    let some ll ← leastClock (fun k => do return notTimeout (← runLam e.lam k g args)) (8 * clock)
      | do expect a false (msg "no Lam least clock"); return ()
    expect a (ll ≥ sl) (msg s!"Lam finishes earlier: least clock {ll} < {sl}")
    let belows := if sl ≤ 64 then List.range sl else [sl - 1, sl / 2]
    for k in belows do
      let below ← runLam e.lam k g args
      expect a (lamOutcome below == "timeout")
        (msg s!"Lam at clock {k}, below SrcEval's least {sl}")
    let atLeast ← runLam e.lam ll g args
    for k in [ll + 1, 2 * ll + 3] do
      let r ← runLam e.lam k g args
      expect a (match r, atLeast with
          | .ok x, .ok y => IxCC.Lam.readback e.lam x == IxCC.Lam.readback e.lam y
          | _, _ => false)
        (msg s!"Lam at clock {k} gives {lamOutcome r}, at its least {ll} {lamOutcome atLeast}")
  | .trap =>
    let rl ← if notTimeout rl then pure rl else runLam e.lam (8 * clock) g args
    expect a (lamOutcome rl == "trap") (msg "SrcEval trap is not a Lam trap")
  | .timeout =>
    expect a (lamOutcome rl == "timeout") (msg "timeout clause")
  | .stuck => pure ()
  | .resource _ => expect a false (msg "SrcEval never returns a resource failure")

/-- Synthetic world with `List`, `Array`, `Array.mk`, `Array.casesOn`, and bound `arr` entries,
for differential testing of Phase 1 eager conversions. -/
structure ConvWorld where
  bld : Builder
  b : Base
  list : CId
  listNil : CId
  listCons : CId
  listRec : CId
  arr : CId
  arrMk : CId
  arrRec : CId
  arrCases : CId
  arrEmpty : CId
  arrPush : CId
  arrSize : CId
  arrGet : CId
  sumList : CId

def convWorld : ConvWorld := Id.run do
  let (bld, b) := base
  let mut bld := bld
  -- List.{u} (α : Type u): nil (np = 1, nf = 0), cons (np = 1, nf = 2).
  let (b1, list) := bld.add (.induct true 1 1 0 ty [])
  let (b1, listNil) := b1.add (.ctor true 1 list 0 1 0 ty)
  let (b1, listCons) := b1.add (.ctor true 1 list 1 1 2 ty)
  bld := b1.setDecl list (.induct true 1 1 0 ty [listNil, listCons])
  -- List.rec.{v, u} (α) (motive) (nilM) (consM) (t): np = 1, nmot = 1, nmin = 2, ni = 0.
  let listRecId := bld.consts.size
  let lRule0 : Rule := { ctor := listNil, fields := 0, rhs := lams 4 (.var 1) }
  let lih := appM (.const listRecId [.var 0, .var 1])
    [(.var 5, .irr), (.var 4, .irr), (.var 3, .byName), (.var 2, .byName), (.var 0, .strict)]
  let lRule1 : Rule :=
    { ctor := listCons, fields := 2,
      rhs := lams 6 (appM (.var 2) [(.var 1, .strict), (.var 0, .strict), (lih, .byName)]) }
  let (b1, listRec) := bld.add (.recr true false 2 1 1 2 0 list [lRule0, lRule1] ty)
  bld := { b1 with recKind := b1.recKind.set! listRec (some .ordinary) }
  -- Array.{u} (α : Type u): mk (np = 1, nf = 1).
  let (b1, arr) := bld.add (.induct true 1 1 0 ty [])
  let (b1, arrMk) := b1.add (.ctor true 1 arr 0 1 1 ty)
  bld := b1.setDecl arr (.induct true 1 1 0 ty [arrMk])
  -- Array.rec.{v, u} (α) (motive) (mkM) (t): np = 1, nmot = 1, nmin = 1, ni = 0.
  let (b1, arrRec) := bld.add (.recr true false 2 1 1 1 0 arr
    [{ ctor := arrMk, fields := 1, rhs := lams 4 (appM (.var 1) [(.var 0, .strict)]) }] ty)
  bld := { b1 with recKind := b1.recKind.set! arrRec (some .ordinary) }
  -- Array.casesOn: α, motive, t, mkM.
  let (b1, arrCases) := bld.add (.defn .defn .safe 2 ty (lams 4 (.natLit 0)))
  bld := { b1 with resolve := b1.resolve.set! arrCases (some (.case arrRec)) }
  -- Dummy theorem id for Resolve.arr entries (erasure reads `b`, not `thm`).
  let (b1, arrThm) := bld.add (.defn .thm .safe 0 ty (.natLit 0))
  -- Bound array constants (F6a): emptyWithCapacity (2), push (3), size (2), getInternal (4).
  let (b1, arrEmpty) := b1.add (.defn .defn .safe 1 ty (lams 2 (.natLit 0)))
  let (b1, arrPush) := b1.add (.defn .defn .safe 1 ty (lams 3 (.natLit 0)))
  let (b1, arrSize) := b1.add (.defn .defn .safe 1 ty (lams 2 (.natLit 0)))
  let (b1, arrGet) := b1.add (.defn .defn .safe 1 ty (lams 4 (.natLit 0)))
  bld := { b1 with
    resolve := (((b1.resolve.set! arrEmpty (some (.arr .arrayEmptyWithCapacity arrThm)))
      |>.set! arrPush (some (.arr .arrayPush arrThm)))
      |>.set! arrSize (some (.arr .arraySize arrThm)))
      |>.set! arrGet (some (.arr .arrayGetInternal arrThm))
    known := { b1.known with listNil := some listNil, listCons := some listCons,
                             arrayMk := some arrMk } }
  -- sumList : List Nat → Nat via List.rec.
  let (b1, sumList) := bld.add (.defn .defn .safe 0 ty (lam (appM (.const listRec [.zero, .zero])
    [(irrArg, .irr), (irrArg, .irr), (.natLit 0, .strict),
     (lams 3 (app (.const b.add []) [.var 2, .var 0]), .strict), (.var 0, .strict)])))
  bld := b1
  return { bld, b, list, listNil, listCons, listRec, arr, arrMk, arrRec, arrCases,
           arrEmpty, arrPush, arrSize, arrGet, sumList }

def mkListTerm (w : ConvWorld) : List Term → Term
  | [] => appM (.const w.listNil [.zero]) [(irrArg, .irr)]
  | x :: xs => appM (.const w.listCons [.zero]) [(irrArg, .irr), (x, .strict), (mkListTerm w xs, .strict)]

def mkArrTerm (w : ConvWorld) (l : Term) : Term :=
  appM (.const w.arrMk [.zero]) [(irrArg, .irr), (l, .strict)]

def prepareConv (w : ConvWorld) (value : Term) : Except String (Program × Checked) := do
  let (bld, root) := w.bld.add (.defn .defn .safe 0 ty value)
  let p := bld.program #[root]
  let ann := annOf p (rootKeys p)
  match check p ann with
  | .ok ch => return (Lazify.run p ch.keys, ch)
  | .error es => throw s!"conv checker: {es.toList.map (·.render p)}"

def checkConvCase (a : Assert) (w : ConvWorld) (label : String) (value : Term)
    (argss : List (List Nat)) (expectOfList expectToList : Bool) : IO Unit := do
  let (p, ch) ← IO.ofExcept (prepareConv w value)
  let e ← match IxCCTests.Lam.erase p ch with
    | .ok e => pure e
    | .error msg => throw (IO.userError s!"{label}: declined: {msg}")
  checkStatic a e label
  let ks := globalKeys e.lam
  if expectOfList then
    expect a (ks.contains (.recStar w.arrMk [])) s!"{label}: missing ofListLoop global"
  if expectToList then
    expect a (ks.contains (.recStar w.listCons [])) s!"{label}: missing toListLoop global"
  let root := (p.roots[0]?.map (·.2)).getD 0
  for args in argss do
    compareArrRun a e root args 10000 label

/-- Run synthetic Phase 1 conversion tests (all forms: `#[]`, `#[...]`, `toList`, `casesOn`,
wrappers, marker elements, stuck non-list). -/
def runSyntheticConv (a : Assert) : IO Unit := do
  let w := convWorld
  let b := w.b
  let addT := fun x y => app (.const b.add []) [x, y]
  let pushT := fun arr v => appM (.const w.arrPush [.zero]) [(irrArg, .irr), (arr, .strict), (v, .strict)]
  let sizeT := fun arr => appM (.const w.arrSize [.zero]) [(irrArg, .irr), (arr, .strict)]
  let getT := fun arr i =>
    appM (.const w.arrGet [.zero]) [(irrArg, .irr), (arr, .strict), (i, .strict), (irrArg, .irr)]
  let toListT := fun arr => Term.proj w.arr 0 arr
  let casesT := fun arr minor =>
    appM (.const w.arrCases [.zero, .zero]) [(irrArg, .irr), (irrArg, .irr), (arr, .strict), (minor, .strict)]
  let argss : List (List Nat) := [[0], [1], [3], [7]]
  -- 1. `#[]` empty array literal (`Array.mk List.nil`): size = 0, push + get = n.
  checkConvCase a w "Array.mk #[] literal (size)"
    (lam (sizeT (mkArrTerm w (mkListTerm w [])))) argss true false
  checkConvCase a w "Array.mk #[] literal + push + get"
    (lam (getT (pushT (mkArrTerm w (mkListTerm w [])) (.var 0)) (.natLit 0))) argss true false
  -- 2. `#[n, n+1, n+2]` non-empty array literal + push + size + get.
  let lit3 := mkArrTerm w (mkListTerm w [.var 0, addT (.var 0) (.natLit 1), addT (.var 0) (.natLit 2)])
  checkConvCase a w "Array.mk #[n, n+1, n+2] + push + get"
    (lam (addT (sizeT (pushT lit3 (.natLit 99)))
      (addT (getT lit3 (.natLit 1)) (getT (pushT lit3 (.natLit 99)) (.natLit 3)))))
    argss true false
  -- 3. `Array.toList` (`.proj Array 0`) after `Array.mk` and F6a `push`.
  checkConvCase a w "Array.toList after Array.mk + push"
    (lam (app (.const w.sumList [])
      [toListT (pushT (mkArrTerm w (mkListTerm w [.var 0, addT (.var 0) (.natLit 1)])) (.natLit 10))]))
    argss true true
  -- 4. `Array.casesOn` with λ minor.
  checkConvCase a w "Array.casesOn (λ minor)"
    (lam (casesT (pushT (mkArrTerm w (mkListTerm w [.var 0])) (.natLit 5))
      (lam (app (.const w.sumList []) [.var 0]))))
    argss true true
  -- 5. `Array.casesOn` with non-λ minor (`sumList` directly).
  checkConvCase a w "Array.casesOn (non-λ minor)"
    (lam (casesT (pushT (mkArrTerm w (mkListTerm w [.var 0, .natLit 3])) (.natLit 4))
      (.const w.sumList [])))
    argss true true
  -- 6. Unsaturated `Array.mk` wrapper (`List.toArray` pattern).
  checkConvCase a w "unsaturated Array.mk wrapper"
    (lam (app (lam (addT (sizeT (app (.var 0) [mkListTerm w [.var 1, .natLit 1, .natLit 2]]))
        (getT (app (.var 0) [mkListTerm w [.var 1, .natLit 1, .natLit 2]]) (.natLit 0))))
      [appM (.const w.arrMk [.zero]) [(irrArg, .irr)]]))
    argss true false
  -- 7. Unsaturated `Array.casesOn` wrapper.
  checkConvCase a w "unsaturated Array.casesOn wrapper"
    (lam (app (lam (appM (.var 0)
        [(mkArrTerm w (mkListTerm w [.var 1, .natLit 4]), .strict), (.const w.sumList [], .strict)]))
      [appM (.const w.arrCases [.zero, .zero]) [(irrArg, .irr), (irrArg, .irr)]]))
    argss true true
  -- 8. `Array.mk` with marker/irrelevant elements + `toList` round-trip.
  let irrList := appM (.const w.listCons [.zero]) [(irrArg, .irr), (irrArg, .irr),
    (appM (.const w.listCons [.zero]) [(irrArg, .irr), (irrArg, .irr),
      (appM (.const w.listNil [.zero]) [(irrArg, .irr)], .strict)], .strict)]
  checkConvCase a w "Array.mk with marker elements + toList round-trip"
    (lam (sizeT (mkArrTerm w (toListT (mkArrTerm w irrList)))))
    [[0]] true true
  -- 9. `Array.mk` on a non-list literal: stuck at SrcEval (F1 rule), erasure still accepts.
  checkConvCase a w "Array.mk on non-list (stuck)"
    (lam (sizeT (mkArrTerm w (.var 0)))) [[3]] true false

/-- Test `#[]` (`Array.mk List.nil`), `#[n, 7]`, and `Array.toList` directly on the real
Lean 4.34.1 `Init` pins from `fixtures/ixon-v4/src-arrays`. -/
def runRealPinsConv (a : Assert) (on : Loaded) : IO Unit := do
  let p := on.program
  let I := IxCC.Lam.Erase.Input.ofProgram p on.checked
  expect a I.arrConvB "src-arrays: arrConvB holds on Lean 4.34.1 Init pins"
  let some amk := p.known.arrayMk | expect a false "src-arrays: Array.mk pin"
  let some nil := p.known.listNil | expect a false "src-arrays: List.nil pin"
  let some cons := p.known.listCons | expect a false "src-arrays: List.cons pin"
  let some (.ctor _ _ arrInd _ _ _ _) := p.decl? amk | expect a false "src-arrays: Array.mk ctor"
  let entries := arrEntries p
  let findB := fun b => (entries.find? (·.2.1 == b)).map (·.1)
  let some pushC := findB .arrayPush | expect a false "src-arrays: Array.push"
  let some sizeC := findB .arraySize | expect a false "src-arrays: Array.size"
  let some getC := findB .arrayGetInternal | expect a false "src-arrays: Array.getInternal"
  let nilT := appM (.const nil [.zero]) [(irrArg, .irr)]
  let consT := fun x xs => appM (.const cons [.zero]) [(irrArg, .irr), (x, .strict), (xs, .strict)]
  let mkT := fun xs => appM (.const amk [.zero]) [(irrArg, .irr), (xs, .strict)]
  let pushT := fun arr v => appM (.const pushC [.zero]) [(irrArg, .irr), (arr, .strict), (v, .strict)]
  let sizeT := fun arr => appM (.const sizeC [.zero]) [(irrArg, .irr), (arr, .strict)]
  let getT := fun arr i =>
    appM (.const getC [.zero]) [(irrArg, .irr), (arr, .strict), (i, .strict), (irrArg, .irr)]
  -- Root 1: `#[]` pushed with `n`, read at 0 -> `n`.
  let r1Body := lam (getT (pushT (mkT nilT) (.var 0)) (.natLit 0))
  -- Root 2: `#[n, 7]` -> `.toList` -> `Array.mk` -> `push 99` -> `size` = 3.
  let r2Body := lam (sizeT (pushT (mkT (Term.proj arrInd 0 (mkT (consT (.var 0) (consT (.natLit 7) nilT))))) (.natLit 99)))
  -- Root 3: `#[n, 7]` -> `.toList` -> `Array.mk` -> `get 0` = `n`.
  let r3Body := lam (getT (mkT (Term.proj arrInd 0 (mkT (consT (.var 0) (consT (.natLit 7) nilT))))) (.natLit 0))
  let addRoot := fun (p : Program) (ch : Checked) (k : Nat) (body : Term) =>
    let cid := p.size
    let addr := Builder.fakeAddr (9000000 + k)
    let p' := p.push { ref := .member addr 0, addr, decl := .defn .defn .safe 0 ty body }
    let ch' := { ch with consts := ch.consts.insert cid { result := .rel, params := [] } }
    ({ p' with roots := p'.roots ++ [(addr, cid)] }, ch', cid)
  let (p1, ch1, r1) := addRoot p on.checked 1 r1Body
  let (p2, ch2, r2) := addRoot p1 ch1 2 r2Body
  let (p3, ch3, r3) := addRoot p2 ch2 3 r3Body
  let e ← match IxCCTests.Lam.erase p3 ch3 with
    | .ok e => pure e
    | .error msg => throw (IO.userError s!"src-arrays + Array.mk/toList: declined: {msg}")
  checkStatic a e "src-arrays + real Lean 4.34.1 Array.mk/toList"
  let ks := globalKeys e.lam
  expect a (ks.contains (.recStar amk [])) "real pins: ofListLoop emitted"
  expect a (ks.contains (.recStar cons [])) "real pins: toListLoop emitted"
  for n in [0, 1, 5, 42] do
    let g1 ← lamRoot e r1
    let g2 ← lamRoot e r2
    let g3 ← lamRoot e r3
    let v1 ← runLam e.lam 100000 g1 [n]
    let v2 ← runLam e.lam 100000 g2 [n]
    let v3 ← runLam e.lam 100000 g3 [n]
    expectEq a (match v1 with | .ok (.lit (.nat m)) => some m | _ => none) (some n)
      s!"real pins #[].push {n} get 0"
    expectEq a (match v2 with | .ok (.lit (.nat m)) => some m | _ => none) (some 3)
      s!"real pins #[{n}, 7].toList round-trip size"
    expectEq a (match v3 with | .ok (.lit (.nat m)) => some m | _ => none) (some n)
      s!"real pins #[{n}, 7].toList round-trip get 0"

def run (a : Assert) : IO (List String) := do
  let mut lines : List String := []
  let on ← load true
  let off ← load false
  match IxCC.Lam.erase off.program off.checked with
  | .ok (L, _) => expect a (programOps L).isEmpty "arrays off: no array primitive"
  | .error e => expect a false s!"arrays off: erasure declined: {e}"
  match IxCC.Lam.erase on.program on.checked with
  | .error e => expect a false s!"arrays on: erasure declined: {e}"
  | .ok (L, st) =>
    checkStatic a
      { src := on.program, checked := on.checked,
        input := .ofProgram on.program on.checked, lam := L, stats := st }
      "src-arrays (arrays on)"
    let ops := programOps L
    for op in [Src.ArrOp.get, .set, .push, .size] do
      expect a (ops.contains op) s!"arrays on: the erased program holds {op.name}"
    lines := lines ++ [s!"arrays on: {st.globals} globals, array primitives " ++
      s!"{(ops.eraseDups.map Src.ArrOp.name)}"]
    for (root, native) in roots do
      let c ← rootNamed on root
      let some i := on.program.roots.findIdx? (·.2 == c)
        | expect a false s!"{root}: not a root"
      let some g := L.roots[i]? | expect a false s!"{root}: no Lam root"
      for n in inputs do
        let r ← runLam L 1000000 g [n]
        let got : Option Nat := match r with
          | .ok (.lit (.nat m)) => some m
          | _ => none
        expectEq a got (some (native n)) s!"{root} {n} in Lam, arrays on"
  runRealPinsConv a on
  runSyntheticConv a
  lines := lines ++ ["Phase 1 conversions (Array.mk #[]/#[...], Array.toList, Array.casesOn, wrappers, real Lean 4.34.1 pins): PASS"]
  return lines

end IxCCTests.Lam.Arrays
