import IxCCTests.Fir.Support
import IxCC.Own.Immortal
import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Semantics
import IxCC.Fir.ShapeInfer
import IxCC.Fir.Lower
import IxCC.Anf.Semantics

/-! The array primitives at Fir and Own (`plans/ONE-PIPELINE.md`, lane prims-core, stage B).
`Fir.lower` still refuses them (`fir.arrays`, `IxCCTests.Anf.ArrayPrims`), so the program here is
hand-written Fir: one function `fun n => …` per root, its bindings numbered from 1.

* At Fir, every root on every argument gives what the list model says (computed here with `List`
  functions): a number, an array (`ctor (arrInfo n) elems`), or a trap for an out-of-range `get`
  or `set`, a dead one included.
* Own (the immortal embedding), under both allocation policies, has the same outcome and a value
  denoting Fir's (`sameFirOwn`: an array is a cell under `arrInfo n`, the empty one the immediate
  `ctor0 (arrInfo 0)`).
* The shape certificate (`Fir.Shape.check`) accepts a hand-written certificate with typed array
  shapes (`ArrOk`: element shapes kept, static lengths tracked, `size` of a known length bounded),
  refuses two wrong ones, and accepts what the producer proposes for the typed function and for
  the roots without `toLimbs`/`ofLimbs` (which `Fir.Shape.arrOk` refuses, so the producer's
  certificate for all the roots is the trivial one); the typed
  function returns a value of its result shape at every argument, at Fir and at Own.
* The ownership checker takes an array primitive under its signature; on the reference-counted
  route (`Own.Plain`), hand-placed candidates are accepted by `checkOwned`, agree with Fir (traps
  included) and release to an empty heap. -/

namespace IxCCTests.Fir.ArrayPrims

open IxCC IxCCTests.Src
open IxCC.Fir (Arg Rhs Code)

def arr (op : Src.ArrOp) (args : List Arg) : Rhs := .prim (.arr op) args
def v (x : Nat) : Arg := .var x
def lit (n : Nat) : Arg := .lit (.nat n)

/-- Bind `rs` to the variables `1, 2, …` in order (`0` is the parameter) and return the last. -/
def seq (rs : List Rhs) : Code :=
  rs.zipIdx.foldr (fun (r, i) k => .bind (i + 1) r k) (.ret (.var rs.length))

def natV (n : Nat) : FVal := .lit (.nat n)
def arrV (xs : List FVal) : FVal := .ctor (IxCC.Fir.arrInfo xs.length) xs
def nats (xs : List Nat) : FVal := arrV (xs.map natV)

/-- The roots with their list-model meaning (`none`: a trap). -/
def roots : List (String × Code × (Nat → Option FVal)) :=
  [("size (replicate n 3 ++ [n])",
      seq [arr .replicate [v 0, lit 3], arr .empty [lit 0], arr .push [v 2, v 0],
        arr .append [v 1, v 3], arr .size [v 4]],
      fun n => some (natV (List.replicate n 3 ++ [n]).length)),
   ("get (replicate n 5 ++ [n, 9]) n",
      seq [arr .replicate [v 0, lit 5], arr .push [v 1, v 0], arr .push [v 2, lit 9],
        arr .get [v 3, v 0]],
      fun n => ((List.replicate n 5 ++ [n, 9])[n]?).map natV),
   ("push (replicate 2 n) 7",
      seq [arr .replicate [lit 2, v 0], arr .push [v 1, lit 7]],
      fun n => some (nats [n, n, 7])),
   ("empty n",
      seq [arr .empty [v 0]],
      fun _ => some (nats [])),
   ("set (replicate 3 0) 1 n",
      seq [arr .replicate [lit 3, lit 0], arr .set [v 1, lit 1, v 0]],
      fun n => some (nats ((List.replicate 3 0).set 1 n))),
   ("set (replicate 2 0) n 1 (out of range from 2)",
      seq [arr .replicate [lit 2, lit 0], arr .set [v 1, v 0, lit 1]],
      fun n => if n < 2 then some (nats ((List.replicate 2 0).set n 1)) else none),
   ("get (replicate n 7) n (out of range)",
      seq [arr .replicate [v 0, lit 7], arr .get [v 1, v 0]],
      fun _ => none),
   ("a dead get out of range",
      .bind 1 (arr .empty [lit 0]) (.bind 2 (arr .get [v 1, v 0]) (.ret (lit 42))),
      fun _ => none),
   ("a dead push",
      .bind 1 (arr .empty [lit 0]) (.bind 2 (arr .push [v 1, v 0]) (.ret (lit 42))),
      fun _ => some (natV 42)),
   ("pop (replicate n 4)",
      seq [arr .replicate [v 0, lit 4], arr .pop [v 1]],
      fun n => some (nats (List.replicate n 4).dropLast)),
   ("extract (replicate 10 1) n 7",
      seq [arr .replicate [lit 10, lit 1], arr .extract [v 1, v 0, lit 7]],
      fun n => some (nats (Src.ArraySpec.extractList (List.replicate 10 1) n 7))),
   ("copySlice [9, 8, 7, 6] 1 (replicate n 0) 0 2",
      seq [arr .empty [lit 0], arr .push [v 1, lit 9], arr .push [v 2, lit 8],
        arr .push [v 3, lit 7], arr .push [v 4, lit 6], arr .replicate [v 0, lit 0],
        arr .copySlice [v 5, lit 1, v 6, lit 0, lit 2]],
      fun n => some (nats (Src.ArraySpec.copySliceList [9, 8, 7, 6] 1 (List.replicate n 0) 0 2))),
   ("push (empty 0) (replicate n 1): an array of arrays",
      seq [arr .replicate [v 0, lit 1], arr .empty [lit 0], arr .push [v 2, v 1]],
      fun n => some (arrV [nats (List.replicate n 1)])),
   -- the representation primitives of `Nat` (`toLimbs`, `ofLimbs`)
   ("toLimbs (n + 3 * 2^64 + 2^130)",
      seq [.prim .natMul [lit 3, lit (2 ^ 64)], .prim .natAdd [v 0, v 1],
        .prim .natAdd [v 2, lit (2 ^ 130)], arr .toLimbs [v 3]],
      fun n => some (nats [n, 3, 4])),
   ("toLimbs n",
      seq [arr .toLimbs [v 0]],
      fun n => some (nats (if n = 0 then [] else [n]))),
   ("ofLimbs (toLimbs (n * 2^64 + 5))",
      seq [.prim .natMul [v 0, lit (2 ^ 64)], .prim .natAdd [v 1, lit 5], arr .toLimbs [v 2],
        arr .ofLimbs [v 3]],
      fun n => some (natV (n * 2 ^ 64 + 5))),
   ("ofLimbs [7, n, 0] (not canonical)",
      seq [arr .empty [lit 0], arr .push [v 1, lit 7], arr .push [v 2, v 0], arr .push [v 3, lit 0],
        arr .ofLimbs [v 4]],
      fun n => some (natV (7 + n * 2 ^ 64)))]

/-- One function `fun n => body` per root, in order. -/
def programOf (rs : List (String × Code × (Nat → Option FVal))) : FProgram :=
  let fs : List IxCC.Fir.Fun := rs.zipIdx.map fun ((_, body, _), i) =>
    { key := .const i [], params := [(0, .tobj)], body, vars := 16 }
  { funs := Src.NatMap.ofList (fs.zipIdx.map fun (f, i) => (i, f)), size := fs.length
    exports := List.range fs.length, ctors := [], known := {} }

def program : FProgram := programOf roots

/-- Whether a chain of bindings applies a representation primitive of `Nat` (`Src.ArrOp.isRep`),
which the shape check refuses. -/
def usesRep : Code → Bool
  | .bind _ (.prim (.arr op) _) k => op.isRep || usesRep k
  | .bind _ _ k => usesRep k
  | _ => false

/-- The roots without the representation primitives of `Nat`. -/
def repFreeProgram : FProgram := programOf (roots.filter fun (_, body, _) => !usesRep body)

/-- A function whose certificate types its arrays: `fun n =>` (shapes on the right). -/
def typedBody : Code :=
  seq [arr .empty [lit 0],            -- 1 : arr nat (some 0)
    arr .push [v 1, v 0],             -- 2 : arr nat (some 1)
    arr .push [v 2, lit 7],           -- 3 : arr nat (some 2)
    arr .replicate [lit 3, v 0],      -- 4 : arr nat none
    arr .append [v 3, v 4],           -- 5 : arr nat none
    arr .size [v 3],                  -- 6 : natLt 3
    arr .get [v 5, v 6],              -- 7 : nat
    arr .set [v 3, lit 0, v 7],       -- 8 : arr nat (some 2)
    arr .size [v 8]]                  -- 9 : natLt 3

def typedFun : IxCC.Fir.Fun :=
  { key := .const 0 [], params := [(0, .tobj)], body := typedBody, vars := 16 }

def typed : FProgram :=
  { funs := Src.NatMap.ofList [(0, typedFun)], size := 1, exports := [0], ctors := [], known := {} }

def typedShapes (size6 arr2 : IxCC.Shape.Shape) : IxCC.Fir.Shape.ShapeCert :=
  let ns : IxCC.Shape.Shape := .nat
  let fs : IxCC.Fir.Shape.FunShapes :=
    { params := [ns], ret := .natLt 3,
      vars := Src.NatMap.ofList [(0, ns), (1, .arr ns (some 0)), (2, arr2), (3, .arr ns (some 2)),
        (4, .arr ns none), (5, .arr ns none), (6, size6), (7, ns), (8, .arr ns (some 2)),
        (9, .natLt 3)] }
  { funs := Src.NatMap.ofList [(0, fs)] }

def args : List Nat := [0, 1, 2, 5, 9]

def clock : Nat := 20

/-! ## The reference-counted route: tokens placed by hand, checked, run and reclaimed

Each candidate places the `inc`/`dec` its signatures ask for: a consumed argument's token
moves into the result, a read argument's stays and is dropped by a `dec`, `get`'s borrowed
element is incremented before its array is dropped. `set` and `push` of a fresh array run in
place; the last root copies a shared one. -/

def pb (x : Nat) (r : Rhs) (k : Own.Plain.Code) : Own.Plain.Code := .bind x r k
def pdec (x : Nat) (k : Own.Plain.Code) : Own.Plain.Code := .act (.dec x) k
def pinc (x : Nat) (k : Own.Plain.Code) : Own.Plain.Code := .act (.inc x 1) k
def pret (x : Nat) : Own.Plain.Code := .ret (.var x)

def rcRoots : List (String × Own.Plain.Code × (Nat → Option FVal)) :=
  [("set (replicate 3 0) 1 n, in place",
      pb 1 (arr .replicate [lit 3, lit 0]) (pb 2 (arr .set [v 1, lit 1, v 0]) (pret 2)),
      fun n => some (nats ((List.replicate 3 0).set 1 n))),
   ("push (replicate 2 n) 7, in place",
      pb 1 (arr .replicate [lit 2, v 0]) (pb 2 (arr .push [v 1, lit 7]) (pret 2)),
      fun n => some (nats [n, n, 7])),
   ("pop (replicate n 4)",
      pb 1 (arr .replicate [v 0, lit 4]) (pdec 0 (pb 2 (arr .pop [v 1]) (pret 2))),
      fun n => some (nats (List.replicate n 4).dropLast)),
   ("get (replicate n 5 ++ [n, 9]) n, the element incremented",
      pb 1 (arr .replicate [v 0, lit 5]) (pinc 0 (pb 2 (arr .push [v 1, v 0])
        (pb 3 (arr .push [v 2, lit 9]) (pb 4 (arr .get [v 3, v 0])
          (pinc 4 (pdec 3 (pdec 0 (pret 4)))))))),
      fun n => ((List.replicate n 5 ++ [n, 9])[n]?).map natV),
   ("size (replicate n 3 ++ [n])",
      pb 1 (arr .replicate [v 0, lit 3]) (pb 2 (arr .empty [lit 0]) (pb 3 (arr .push [v 2, v 0])
        (pb 4 (arr .append [v 1, v 3]) (pdec 3 (pb 5 (arr .size [v 4]) (pdec 4 (pret 5))))))),
      fun n => some (natV (List.replicate n 3 ++ [n]).length)),
   ("set (replicate 2 0) n 1 of a shared array, copied (out of range from 2)",
      pb 1 (arr .replicate [lit 2, lit 0]) (pinc 1 (pb 2 (arr .set [v 1, v 0, lit 1])
        (pdec 1 (pdec 0 (pret 2))))),
      fun n => if n < 2 then some (nats ((List.replicate 2 0).set n 1)) else none),
   ("push (empty 0) (replicate n 1): an array of arrays",
      pb 1 (arr .replicate [v 0, lit 1]) (pdec 0 (pb 2 (arr .empty [lit 0])
        (pb 3 (arr .push [v 2, v 1]) (pret 3)))),
      fun n => some (arrV [nats (List.replicate n 1)]))]

def rcProgram : FProgram :=
  let fs : List IxCC.Fir.Fun := rcRoots.zipIdx.map fun ((_, body, _), i) =>
    { key := .const i [], params := [(0, .tobj)], body := Own.Plain.eraseCode body, vars := 16 }
  { funs := Src.NatMap.ofList (fs.zipIdx.map fun (f, i) => (i, f)), size := fs.length
    exports := List.range fs.length, ctors := [], known := {} }

def rcBodies : Src.NatMap Own.Plain.Code :=
  Src.NatMap.ofList (rcRoots.zipIdx.map fun ((_, body, _), i) => (i, body))

/-- Every cell dead: what releasing the result leaves. -/
def allDead (H : Own.Heap) : Bool :=
  (List.range H.size).all fun l => match H.cell? l with | some .dead => true | _ => false

def run (a : Assert) : IO (Array String) := do
  let F := program
  let O := IxCC.Own.immortal F
  let mut runs := 0
  let mut traps := 0
  for ((label, _, meaning), r) in roots.zipIdx do
    for n in args do
      let rf ← runFir F clock r [n]
      let ok := match meaning n, rf with
        | some w, .ok w' => w' == w
        | none, .trap => true
        | _, _ => false
      expect a ok s!"Fir: {label} at {n}: {firOutcome rf}"
      if rf matches .trap then traps := traps + 1
      for pol in [IxCC.Own.AllocPol.immortal, .rc] do
        let ro ← runOwn pol O clock r [n]
        expect a (sameFirOwn rf ro) s!"Own: {label} at {n}: {ownOutcome ro}, Fir {firOutcome rf}"
      runs := runs + 1
  -- the shape certificate
  let good := typedShapes (.natLt 3) (.arr .nat (some 1))
  expect a (IxCC.Fir.Shape.check typed good) "the typed array certificate is refused"
  expect a (!IxCC.Fir.Shape.check typed (typedShapes (.natLt 2) (.arr .nat (some 1))))
    "a certificate bounding the size of a length-2 array by 2 is accepted"
  expect a (!IxCC.Fir.Shape.check typed (typedShapes (.natLt 3) (.arr .nat (some 5))))
    "a certificate giving a push the wrong length is accepted"
  expect a (IxCC.Fir.ShapeInfer.run typed).2
    "the producer's certificate for the typed function is refused"
  expect a (IxCC.Fir.ShapeInfer.run repFreeProgram).2
    "the producer's certificate for the array roots is refused"
  expect a (!(IxCC.Fir.ShapeInfer.run F).2)
    "a certificate for roots applying toLimbs/ofLimbs is accepted, although arrOk refuses them"
  let To := IxCC.Own.immortal typed
  for n in args do
    let rf ← runFir typed clock 0 [n]
    expect a (match rf with | .ok (.lit (.nat m)) => m < 3 | _ => false)
      s!"typed at {n}: {firOutcome rf} is not below 3"
    let ro ← runOwn .immortal To clock 0 [n]
    expect a (sameFirOwn rf ro) s!"typed at {n}: Own {ownOutcome ro}, Fir {firOutcome rf}"
  -- the ownership checker takes an array primitive under its signature (`primSig`, `arrSig`)
  let own1 : IxCC.Own.Plain.Ctx := IxCC.Own.Plain.Ctx.entry [0]
  let step (Γ : IxCC.Own.Plain.Ctx) (r : Rhs) := IxCC.Own.Plain.bindStep Γ 1 r
  expect a (!(step {} (arr .size [v 0])).isOk) "an array primitive of an unavailable value is accepted"
  expect a (match step own1 (arr .size [v 0]) with | .ok Γ => Γ.isImm 1 | .error _ => false)
    "size of an owned array is refused, or its result is not an immediate"
  expect a (match step own1 (arr .get [v 0, .lit (.nat 0)]) with
      | .ok Γ => Γ.borrowed 1 && Γ.tokens 0 == 1 | .error _ => false)
    "get of an owned array is refused, or its element is not borrowed with the array kept"
  expect a (match step own1 (arr .set [v 0, .lit (.nat 0), .lit (.nat 5)]) with
      | .ok Γ => Γ.tokens 1 == 1 && Γ.isUniq 1 && Γ.tokens 0 == 0 | .error _ => false)
    "set of an owned array is refused, or does not consume it for a fresh unique result"
  expect a (!(step own1 (arr .push [v 0, v 0])).isOk)
    "push of an array onto itself is accepted with one token"
  expect a (!(step own1 (arr .set [v 0, .lit (.nat 0), v 0])).isOk)
    "set of an array into itself is accepted with one token"
  -- the reference-counted route: checked, run against Fir, the result released
  let RF := rcProgram
  expect a (Own.Plain.checkOwned RF rcBodies)
    "the ownership checker refuses the hand-placed array candidates"
  let RP : Own.Plain.Program := { source := RF, bodies := rcBodies }
  let mut rcRuns := 0
  for ((label, _, meaning), r) in rcRoots.zipIdx do
    for n in args do
      let rf ← runFir RF clock r [n]
      let ok := match meaning n, rf with
        | some w, .ok w' => w' == w
        | none, .trap => true
        | _, _ => false
      expect a ok s!"RC Fir: {label} at {n}: {firOutcome rf}"
      let ro ← IO.lazyPure fun _ => Own.Plain.run RP clock r (rArgs [n])
      expect a (sameFirOwn rf ro) s!"RC Own: {label} at {n}: {ownOutcome ro}, Fir {firOutcome rf}"
      match ro with
      | .ok (w, H') =>
        expect a (match Own.Rc.dropAll H' [w] with | some H'' => allDead H'' | none => false)
          s!"RC Own: {label} at {n}: releasing the result leaves a live cell"
      | _ => pure ()
      rcRuns := rcRuns + 1
  -- `Fir.lowerArr`: lowers array-using `Anf.Program` cleanly, agrees with `Anf.run`, and
  -- matches `Fir.lower` identically on array-free `Anf.Program`s while `Fir.lower` stays refused.
  let b (r : IxCC.Anf.Bind) (k : IxCC.Anf.Exp) : IxCC.Anf.Exp := .bind IxCC.Anf.freshLet r k
  let av (i : Nat) : IxCC.Anf.Atom := .var i
  let al (n : Nat) : IxCC.Anf.Atom := .lit (.nat n)
  let anfArrG0 : IxCC.Anf.GDef :=
    { key := .const 0 [], ps := [.many]
      body :=
        b (.prim (.arr .replicate) [av 0, al 3]) <|        -- v0 = replicate n 3, n = v1
        b (.prim (.arr .empty) [al 0]) <|                  -- v0 = #[], v1 = rep, v2 = n
        b (.prim (.arr .push) [av 0, av 2]) <|             -- v0 = #[n], v2 = rep
        b (.prim (.arr .append) [av 2, av 0]) <|           -- v0 = rep ++ #[n]
        b (.prim (.arr .size) [av 0]) <|
        .ret (av 0) }
  let anfArrG1 : IxCC.Anf.GDef :=
    { key := .const 1 [], ps := [.many]
      body :=
        b (.prim (.arr .replicate) [al 2, al 0]) <|        -- v0 = #[0, 0], v1 = n
        b (.prim (.arr .set) [av 0, av 1, al 9]) <|        -- traps when n >= 2
        b (.prim (.arr .get) [av 0, al 0]) <|
        .ret (av 0) }
  let anfArrProg : IxCC.Anf.Program :=
    { globals := Src.NatMap.ofList [(0, anfArrG0), (1, anfArrG1)]
      size := 2, roots := [0, 1], ctors := [], known := {} }
  let anfFreeG0 : IxCC.Anf.GDef :=
    { key := .const 0 [], ps := [.many]
      body := b (.prim .natAdd [av 0, al 7]) (.ret (av 0)) }
  let anfFreeProg : IxCC.Anf.Program :=
    { globals := Src.NatMap.ofList [(0, anfFreeG0)]
      size := 1, roots := [0], ctors := [], known := {} }
  expect a (match IxCC.Fir.lower anfArrProg with | .error (.arrays _) => true | _ => false)
    "Fir.lower must still reject array-using ANF programs"
  let firFromAnf ← IO.ofExcept ((IxCC.Fir.lowerArr anfArrProg).mapError IxCC.Fir.Lower.Error.render)
  let mut anfAgree := 0
  for r in [0, 1] do
    for n in args do
      let ra := IxCC.Anf.run anfArrProg 200 r [.lit (.nat n)]
      let rf ← runFir firFromAnf 200 r [n]
      let ok := match ra, rf with
        | .ok (.lit (.nat m)), .ok (.lit (.nat m')) => m == m'
        | .trap, .trap => true
        | _, _ => false
      expect a ok s!"Fir.lowerArr agreement at root {r}, arg {n}: Fir={firOutcome rf}"
      anfAgree := anfAgree + 1
  let freeDirect ← IO.ofExcept ((IxCC.Fir.lower anfFreeProg).mapError IxCC.Fir.Lower.Error.render)
  let freeArr ← IO.ofExcept ((IxCC.Fir.lowerArr anfFreeProg).mapError IxCC.Fir.Lower.Error.render)
  expect a (freeDirect.size == freeArr.size && freeDirect.exports == freeArr.exports)
    "Fir.lowerArr must agree with Fir.lower on array-free ANF programs"
  for n in args do
    let r1 ← runFir freeDirect 50 0 [n]
    let r2 ← runFir freeArr 50 0 [n]
    let eq := match r1, r2 with
      | .ok v1, .ok v2 => v1 == v2
      | _, _ => false
    expect a eq s!"Fir.lowerArr vs Fir.lower on array-free at {n}"
  return #[s!"arrays at Fir: {roots.length} roots × {args.length} arguments agree with the list model ({runs} runs, {traps} traps)",
    s!"arrays at Own: the same outcomes and denoting values under both policies ({2 * runs} runs)",
    "arrays: the shape certificate accepts typed array shapes and refuses two wrong ones",
    "arrays: the ownership checker takes array primitives under their signatures (read, consume, borrowed get)",
    s!"arrays on the reference-counted route: {rcRoots.length} hand-placed candidates accepted by checkOwned; {rcRuns} runs agree with Fir, and releasing each result leaves no live cell",
    s!"Fir.lowerArr: lowers array ANF cleanly ({anfAgree} Anf/Fir agreement runs including OOB traps), keeps Fir.lower refused, matches Fir.lower on array-free"]

end IxCCTests.Fir.ArrayPrims
