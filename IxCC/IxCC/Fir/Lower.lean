import IxCC.Fir.Syntax
import IxCC.Fir.Rep
import IxCC.Anf.WellFormed
import IxCC.Anf.Census

/-! # Anf → Fir (`Fir.lower`)

The Phase 1 conversion (`Fir.convert`, module `Fir.Lower`). It is on the recheck path in style P
(proved once, re-run), so it is written in kernel-evaluable style (D17): structural recursion over
Anf terms, a threaded name supply, lists and `Src.NatMap`.

* **Declines closures.** A program with a local closure (`fn`), an unknown
  call (`app`) or the value of a function global (`glob` of a global with
  parameters) is declined with `Error.closures`, naming the globals, until
  P8 (closed-world defunctionalisation, Phase 2) removes them.
* **Declines array primitives** (`Lam.Prim.arr`) with `fir.arrays` (`Error.arrays`): Anf gives
  them their meaning (`Src.ArrOp.eval`), Fir does not yet (`plans/ONE-PIPELINE.md`, lane
  prims-core, stage B). Nothing else is declined.
* **Rejects what the correctness proof excludes** (`Fir.Proof`), with
  `fir.malformed`, `fir.missing` or `fir.pins`: a root, call or CAF
  reference to a global id beyond the program's size, a constructor or
  `case` alternative whose
  field count is not the table's (an alternative's key must be in the
  table), and pinned keys the semantics would read differently (where the
  table lists them, `Nat.zero` and the `Bool` constructors have no fields
  and `Nat.succ` one; a Boolean primitive needs the `Bool` pins listed). A
  well-scoped Anf program (`Anf.WellScoped`) passes these checks if its
  Boolean primitives' `Bool` pins are listed.
* **One to one otherwise.** Every Anf global becomes the function with the
  same id, key, contracts and result contract; a CAF (no parameters) becomes
  a zero-argument function called at each use, so `glob g` of a CAF
  is `call g []`. `call` stays a known call; `bind x (call g as) (ret x)`
  (ticks allowed before the `ret`) is the tail call `tcall g as` when it
  passes at most `maxTailArgs` arguments or calls its own global, and stays
  `bind x (call g as) (ret x)` otherwise (`tailCall`). `con`,
  `proj`, `prim` and `case` map one to one, with `CtorInfo.ofKey`; `join n
  rec b e` becomes `jp j ps rec b e`; `jump` becomes `jmp`.
* **The `Nat` peel.** A `case` arm at the pinned `Nat.succ` key binds the predecessor the scrutinee
  peels to by `natPred` of the scrutinee, not a projection (`fieldRhs`, design note 4.2: natively it
  is a fresh value); a constructor at that key is rejected (`fir.malformed`; erasure builds none,
  `Nat.succ x` is `natAdd x 1`). So a lowered program builds no value at the `Nat.succ` key, and every
  `Nat` it holds is a literal. (A projection at that key outside an arm stays one: Anf's projection
  is stuck on a literal, and erasure emits none.)
* **Names.** De Bruijn indices become variables from a per-function supply
  (parameters first); join points likewise. A `case` alternative binds no
  fields: the arm starts with a projection for each field its body uses.
  A literal or □ scrutinee, or projection source, is bound to a variable
  first.
* **Ticks are erased**. `tickBound` gives the constant `N` of the
  timeout clause: Anf timing out at `N · (k + 1)` means Fir times
  out at `k`.
* **Representation:** every parameter is `tobj`. -/

namespace IxCC.Fir

open IxCC.Ixon

namespace Lower

/-- Why Anf → Fir declines or rejects a program. -/
inductive Error where
  /-- Closures remain (fn, app, function-valued glob, by global): declined
  until P8 (Phase 2). -/
  | closures (fns apps globs : List Anf.GlobalId)
  /-- A variable or join point out of scope, or an arity or key the
  constructor table does not have (the input is not `WellScoped`). -/
  | malformed (g : Anf.GlobalId) (what : String)
  /-- A global `0 … size - 1` is missing. -/
  | missing (g : Anf.GlobalId)
  /-- A pinned key the semantics reads differently at Anf and Fir: a pin
  listed with the wrong field count, or a Boolean primitive whose `Bool`
  pins are not listed. -/
  | pins
  /-- An array primitive (`Lam.Prim.arr`) in global `g`: declined until Fir gives the array
  primitives their meaning (`plans/ONE-PIPELINE.md`, lane prims-core, stage B). -/
  | arrays (g : Anf.GlobalId)
  deriving Repr, Inhabited

def Error.render : Error → String
  | .closures fns apps globs =>
    s!"fir.closures: declined until P8 (closed-world defunctionalisation, Phase 2): " ++
    s!"fn in globals {fns}, app in {apps}, function-valued glob in {globs}"
  | .malformed g what => s!"fir.malformed: global {g}: {what}"
  | .missing g => s!"fir.missing: global {g} is absent"
  | .pins =>
    "fir.pins: a pinned constructor has the wrong field count in the table, " ++
    "or a Boolean primitive's pinned Bool constructors are not in the table"
  | .arrays g =>
    s!"fir.arrays: global {g}: an array primitive; declined until Fir gives the array " ++
    "primitives their meaning"

/-! ## The decline set -/

/-- The globals that still need closures. -/
structure Residual where
  fns : List Anf.GlobalId := []
  apps : List Anf.GlobalId := []
  globs : List Anf.GlobalId := []
  deriving Repr, Inhabited

/-- Counts of `fn`, `app` and function-valued `glob` in a term. -/
structure Counts where
  fns : Nat := 0
  apps : Nat := 0
  globs : Nat := 0

def Counts.add (a b : Counts) : Counts :=
  { fns := a.fns + b.fns, apps := a.apps + b.apps, globs := a.globs + b.globs }

mutual

def countExp (isFn : Anf.GlobalId → Bool) : Anf.Exp → Counts
  | .bind _ b e => (countBind isFn b).add (countExp isFn e)
  | .join _ _ b e => (countExp isFn b).add (countExp isFn e)
  | .case _ alts d => (countAlts isFn alts).add (countOpt isFn d)
  | .tick e => countExp isFn e
  | .jump .. | .ret _ | .trap => {}

def countBind (isFn : Anf.GlobalId → Bool) : Anf.Bind → Counts
  | .fn _ b => ({ fns := 1 } : Counts).add (countExp isFn b)
  | .app .. => { apps := 1 }
  | .glob g => if isFn g then { globs := 1 } else {}
  | _ => {}

def countAlts (isFn : Anf.GlobalId → Bool) : List Anf.Alt → Counts
  | [] => {}
  | .mk _ _ b :: as => (countExp isFn b).add (countAlts isFn as)

def countOpt (isFn : Anf.GlobalId → Bool) : Option Anf.Exp → Counts
  | none => {}
  | some e => countExp isFn e

end

/-- The globals with closures left, as `Anf.Pipeline.residual` reports
them. -/
def residual (A : Anf.Program) : Residual :=
  let isFn := fun g => (A.arity? g).any (· > 0)
  A.globalList.foldl (fun r (g, gd) =>
    let c := countExp isFn gd.body
    { fns := if c.fns > 0 then r.fns ++ [g] else r.fns
      apps := if c.apps > 0 then r.apps ++ [g] else r.apps
      globs := if c.globs > 0 then r.globs ++ [g] else r.globs }) {}

def Residual.isEmpty (r : Residual) : Bool := r.fns.isEmpty && r.apps.isEmpty && r.globs.isEmpty

/-! ## The name supply -/

structure St where
  vars : Nat
  joins : Nat := 0
  /-- `let borrow` sites, newest first. -/
  lets : List (Var × V3.LetMode) := []

def St.fresh (st : St) : Var × St := (st.vars, { st with vars := st.vars + 1 })

/-- The variable an Anf `bind` with mode `c` binds, recorded when it is a
`let borrow` site. -/
def St.bindFresh (st : St) (c : V3.LetMode) : Var × St :=
  let (x, st) := st.fresh
  (x, if c.isBorrow then { st with lets := (x, c) :: st.lets } else st)

/-- `n` fresh variables, in order. -/
def St.freshN (st : St) (n : Nat) : List Var × St :=
  (List.range' st.vars n, { st with vars := st.vars + n })

def atom (g : Anf.GlobalId) (ρ : List Var) : Anf.Atom → Except Error Arg
  | .var i =>
    match ρ[i]? with
    | some x => .ok (.var x)
    | none => .error (.malformed g s!"variable #{i} out of scope")
  | .lit l => .ok (.lit l)
  | .box => .ok .erased

def atoms (g : Anf.GlobalId) (ρ : List Var) : List Anf.Atom → Except Error (List Arg)
  | [] => .ok []
  | a :: as => do
    let x ← atom g ρ a
    let xs ← atoms g ρ as
    pure (x :: xs)

/-- The continuation returns the value just bound (ticks allowed first): a
call before it is in tail position. -/
def returnsTop : Anf.Exp → Bool
  | .ret (.var 0) => true
  | .tick e => returnsTop e
  | _ => false

/-- The most arguments a tail call passes: the internal calling convention's
argument registers (`Lir.Conv.argRegs`, `Recheck.maxTailArgs_eq`). A call
passes the arguments past them on the stack, in its own outgoing area, which
a tail call cannot keep (it replaces the caller's frame); the allocation
validator refuses such a tail call (`Xv.Validate`, `convention`). -/
def maxTailArgs : Nat := 7

/-- A call of `h` with `n` arguments in tail position of global `g` (before
`e`) becomes a tail call when `e` returns its value (`returnsTop`) and it
passes at most `maxTailArgs` arguments or calls `g` itself (a self tail call
is a jump to the entry, `Cfg.lower`, with any number of arguments).
Otherwise it stays a call followed by a return: a frame per such call, so a
loop through one uses stack in each iteration (a resource limit, the
stack-exhaustion status at run time, never a different value). -/
def tailCall (g h : Anf.GlobalId) (n : Nat) (e : Anf.Exp) : Bool :=
  returnsTop e && (h == g || n ≤ maxTailArgs)

theorem tailCall_returnsTop {g h : Anf.GlobalId} {n : Nat} {e : Anf.Exp} (t : tailCall g h n e = true) :
    returnsTop e = true := by
  simp only [tailCall, Bool.and_eq_true] at t
  exact t.1

/-- An atom as a variable: a variable is itself; a literal or □ is bound to
a fresh variable by the returned prefix. -/
def atomVar (g : Anf.GlobalId) (ρ : List Var) (st : St) (a : Anf.Atom) :
    Except Error (Var × (Code → Code) × St) := do
  match a with
  | .var i =>
    match ρ[i]? with
    | some x => pure (x, id, st)
    | none => throw (.malformed g s!"variable #{i} out of scope")
  | a =>
    let arg ← atom g ρ a
    let (t, st) := st.fresh
    pure (t, fun k => .bind t (.arg arg) k, st)

/-- The right-hand side that reads field `i` of `x` as constructor `key`: a projection, except at
the `Nat.succ` key, where the predecessor a `Nat` peels to is `natPred x` (design note 4.2: natively
a fresh value, a limb cell's through the library's `pred` entry, where a projection would be a
borrowed field). The lowering builds no value at that key (it declines `con` there), so every value
read at it is a literal, on which the two agree. -/
def fieldRhs (K : Lam.Known) (x : Var) (key : Key.CtorKey) (i : Nat) : Rhs :=
  if K.natSucc == some key then .prim .natPred [.var x] else .proj x key i

/-- The projections an arm needs: field `i` of `n` (de Bruijn index
`n - 1 - i` in the body) when the body uses it (`fieldRhs`). -/
def projections (K : Lam.Known) (x : Var) (key : Key.CtorKey) (body : Anf.Exp) :
    List Var → Nat → Code → Code
  | [], _, k => k
  | f :: fs, i, k =>
    let n := fs.length + i + 1
    let rest := projections K x key body fs (i + 1) k
    if body.occ (n - 1 - i) > 0 then .bind f (fieldRhs K x key i) rest else rest

/-- A pinned key's field count in the table is `n`; `must`: the key must be
listed. -/
def pinOk (A : Anf.Program) (n : Nat) (must : Bool) : Option Key.CtorKey → Bool
  | some c =>
    match CtorInfo.ofKey A.ctors c with
    | some info => info.arity == n
    | none => !must
  | none => true

/-- The pinned keys, where the table lists them, have the field counts both
levels read them with: `Nat.zero` 0, `Nat.succ` 1 (literals peel into
them), the `Bool` constructors 0 (`Anf.knownConsistent`). -/
def pinsOk (A : Anf.Program) : Bool :=
  pinOk A 0 false A.known.natZero && pinOk A 1 false A.known.natSucc &&
    pinOk A 0 false A.known.boolFalse && pinOk A 0 false A.known.boolTrue

/-- The `Bool` pins are listed: Anf's Boolean primitives return `con c []`
whatever the table says, and Fir builds the value from the table. -/
def boolPinsOk (A : Anf.Program) : Bool :=
  pinOk A 0 true A.known.boolFalse && pinOk A 0 true A.known.boolTrue

/-- The primitives with a Boolean result. -/
def boolPrim : Lam.Prim → Bool
  | .natBeq | .natBle | .natBlt => true
  | _ => false

/-- Transparent constructor key label for malformed-input diagnostics (avoids `Repr`). -/
def ctorKeyName : Key.CtorKey → String
  | .src c => s!"src#{c}"
  | .clo _ n => s!"clo/{n}"
  | .arr => "arr"

mutual

def expCore (allowArr : Bool) (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId)
    (st : St) : Anf.Exp → Except Error (Code × St)
  | .bind c b e => do
    match b with
    | .call h as =>
      let args ← atoms g ρ as
      unless h < A.size do throw (.malformed g s!"call of global {h} beyond the size {A.size}")
      if tailCall g h args.length e then pure (.tcall h args, st)
      else
        let (x, st) := st.bindFresh c
        let (k, st) ← expCore allowArr A g (x :: ρ) J st e
        pure (.bind x (.call h args) k, st)
    | .glob h =>
      unless h < A.size do throw (.malformed g s!"glob of global {h} beyond the size {A.size}")
      match A.global? h with
      | some hd =>
        if hd.ps.isEmpty then
          if returnsTop e then pure (.tcall h [], st)
          else
            let (x, st) := st.bindFresh c
            let (k, st) ← expCore allowArr A g (x :: ρ) J st e
            pure (.bind x (.call h []) k, st)
        else throw (.closures [] [] [g])
      | none => throw (.malformed g s!"glob of a missing global {h}")
    | .atom a =>
      let arg ← atom g ρ a
      let (x, st) := st.bindFresh c
      let (k, st) ← expCore allowArr A g (x :: ρ) J st e
      pure (.bind x (.arg arg) k, st)
    | .con key as =>
      let args ← atoms g ρ as
      if A.known.natSucc == some key then
        throw (.malformed g "a constructor at the Nat.succ key (a Nat is a literal)")
      match CtorInfo.ofKey A.ctors key with
      | some info =>
        unless as.length = info.arity do
          throw (.malformed g s!"constructor {ctorKeyName key} with {as.length} fields, the table has {info.arity}")
        let (x, st) := st.bindFresh c
        let (k, st) ← expCore allowArr A g (x :: ρ) J st e
        pure (.bind x (.ctor info args) k, st)
      | none => throw (.malformed g s!"constructor key {ctorKeyName key} is not in the table")
    | .proj key i a =>
      let (y, pre, st) ← atomVar g ρ st a
      let (x, st) := st.bindFresh c
      let (k, st) ← expCore allowArr A g (x :: ρ) J st e
      pure (pre (.bind x (.proj y key i) k), st)
    | .prim p as =>
      let args ← atoms g ρ as
      if boolPrim p && !boolPinsOk A then throw .pins
      if !allowArr && p.isArr then throw (.arrays g)
      let (x, st) := st.bindFresh c
      let (k, st) ← expCore allowArr A g (x :: ρ) J st e
      pure (.bind x (.prim p args) k, st)
    | .app .. => throw (.closures [] [g] [])
    | .fn .. => throw (.closures [g] [] [])
  | .join n r b e => do
    let j := st.joins
    let st := { st with joins := st.joins + 1 }
    let (ps, st) := st.freshN n
    let (body, st) ← expCore allowArr A g (ps.reverse ++ ρ) (if r then j :: J else J) st b
    let (k, st) ← expCore allowArr A g ρ (j :: J) st e
    pure (.jp j ps r body k, st)
  | .jump j as => do
    let args ← atoms g ρ as
    match J[j]? with
    | some j' => pure (.jmp j' args, st)
    | none => throw (.malformed g s!"join point #{j} out of scope")
  | .case x alts d => do
    let (y, pre, st) ← atomVar g ρ st x
    let (alts', st) ← expsCore allowArr A g ρ J y st alts
    let (d', st) ← optCore allowArr A g ρ J st d
    pure (pre (.case y alts' d'), st)
  | .ret a => do
    let arg ← atom g ρ a
    pure (.ret arg, st)
  | .tick e => expCore allowArr A g ρ J st e
  | .trap => pure (.trap, st)

def expsCore (allowArr : Bool) (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var)
    (J : List JoinId) (y : Var) (st : St) : List Anf.Alt → Except Error (List Alt × St)
  | [] => pure ([], st)
  | .mk key n body :: as => do
    unless (CtorInfo.ofKey A.ctors key).map (·.arity) = some n do
      throw (.malformed g s!"alternative {ctorKeyName key} binds {n} fields, not the table's")
    let (fs, st) := st.freshN n
    let (b, st) ← expCore allowArr A g (fs.reverse ++ ρ) J st body
    let (rest, st) ← expsCore allowArr A g ρ J y st as
    pure (.mk key (projections A.known y key body fs 0 b) :: rest, st)

def optCore (allowArr : Bool) (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId)
    (st : St) : Option Anf.Exp → Except Error (Option Code × St)
  | none => pure (none, st)
  | some e => do
    let (c, st) ← expCore allowArr A g ρ J st e
    pure (some c, st)

end

/-- One global as a function: parameters are variables `0 … n - 1`. -/
def functionCore (allowArr : Bool) (A : Anf.Program) (g : Anf.GlobalId) (gd : Anf.GDef) :
    Except Error Fun := do
  let n := gd.ps.length
  let params := List.range n
  let (body, st) ← expCore allowArr A g params.reverse [] { vars := n } gd.body
  pure { key := gd.key, params := params.map (·, .tobj), body, result := gd.result
         contracts := gd.ps, letContracts := st.lets.reverse, vars := st.vars, joins := st.joins }

def functionsCore (allowArr : Bool) (A : Anf.Program) :
    List Anf.GlobalId → Except Error (List (FunId × Fun))
  | [] => pure []
  | g :: gs => do
    match A.global? g with
    | some gd =>
      let f ← functionCore allowArr A g gd
      let fs ← functionsCore allowArr A gs
      pure ((g, f) :: fs)
    | none => throw (.missing g)

/-- Array-free expression lowering (for the canonical immortal route). -/
def exp (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (st : St)
    (e : Anf.Exp) : Except Error (Code × St) :=
  expCore false A g ρ J st e

/-- Array-free alternative lowering (for the canonical immortal route). -/
def exps (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (y : Var)
    (st : St) (alts : List Anf.Alt) : Except Error (List Alt × St) :=
  expsCore false A g ρ J y st alts

/-- Array-free default-arm lowering (for the canonical immortal route). -/
def opt (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (st : St)
    (d : Option Anf.Exp) : Except Error (Option Code × St) :=
  optCore false A g ρ J st d

/-- Array-free function lowering (for the canonical immortal route). -/
def function (A : Anf.Program) (g : Anf.GlobalId) (gd : Anf.GDef) : Except Error Fun :=
  functionCore false A g gd

/-- Array-free function-list lowering (for the canonical immortal route). -/
def functions (A : Anf.Program) (gs : List Anf.GlobalId) : Except Error (List (FunId × Fun)) :=
  functionsCore false A gs

/-- Array-admitting expression lowering (lifts `Error.arrays` for the RC array route). -/
def expArr (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (st : St)
    (e : Anf.Exp) : Except Error (Code × St) :=
  expCore true A g ρ J st e

/-- Array-admitting alternative lowering. -/
def expsArr (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (y : Var)
    (st : St) (alts : List Anf.Alt) : Except Error (List Alt × St) :=
  expsCore true A g ρ J y st alts

/-- Array-admitting default-arm lowering. -/
def optArr (A : Anf.Program) (g : Anf.GlobalId) (ρ : List Var) (J : List JoinId) (st : St)
    (d : Option Anf.Exp) : Except Error (Option Code × St) :=
  optCore true A g ρ J st d

/-- Array-admitting function lowering. -/
def functionArr (A : Anf.Program) (g : Anf.GlobalId) (gd : Anf.GDef) : Except Error Fun :=
  functionCore true A g gd

/-- Array-admitting function-list lowering. -/
def functionsArr (A : Anf.Program) (gs : List Anf.GlobalId) : Except Error (List (FunId × Fun)) :=
  functionsCore true A gs

end Lower

/-- Anf → Fir: declines residual closures and array primitives (for the immortal route),
rejects inconsistent pinned keys, else converts every global. -/
def lower (A : Anf.Program) : Except Lower.Error Program := do
  let r := Lower.residual A
  unless r.isEmpty do throw (.closures r.fns r.apps r.globs)
  unless Lower.pinsOk A do throw .pins
  if let some r := A.roots.find? (A.size ≤ ·) then throw (.missing r)
  let fs ← Lower.functions A (List.range A.size)
  pure { funs := Src.NatMap.ofList fs, size := A.size, exports := A.roots, ctors := A.ctors
         known := A.known }

/-- Anf → Fir with full array-primitive support (lifts `Error.arrays` for the certified RC route).
Rejects a constructor table row using the reserved `Key.CtorKey.arr` key, and coincides
identically with `Fir.lower` on every array-free program without that reserved row. -/
def lowerArr (A : Anf.Program) : Except Lower.Error Program := do
  let r := Lower.residual A
  unless r.isEmpty do throw (.closures r.fns r.apps r.globs)
  unless Lower.pinsOk A do throw .pins
  if A.ctors.any (·.key == .arr) then
    throw (.malformed 0 "reserved array key in constructor table")
  if let some r := A.roots.find? (A.size ≤ ·) then throw (.missing r)
  let fs ← Lower.functionsArr A (List.range A.size)
  pure { funs := Src.NatMap.ofList fs, size := A.size, exports := A.roots, ctors := A.ctors
         known := A.known }

/-! ## The tick bound -/

namespace TickBound

/-- `(d, s)`: `d` bounds the Anf charges Fir does not make (ticks,
non-recursive jumps and the jump entering a recursive join point) on any
path from here to the next Fir charge (a call, a recursive jump) or the end;
`s` bounds the same from the start of every recursive join body inside.
`J` gives, per join point in scope, the cost of jumping to it: `0` for a
recursive jump (a Fir charge), else `1 +` its body's `d`. -/
def maxPair (a b : Nat × Nat) : Nat × Nat := (max a.1 b.1, max a.2 b.2)

mutual

def exp (J : List Nat) : Anf.Exp → Nat × Nat
  | .bind _ _ e => exp J e
  | .join _ r b e =>
    let (db, sb) := exp (if r then 0 :: J else J) b
    let (de, se) := exp ((db + 1) :: J) e
    (de, max (max sb se) (if r then db else 0))
  | .jump j _ => (J.getD j 0, 0)
  | .case _ alts d => maxPair (alts' J alts) (opt J d)
  | .ret _ | .trap => (0, 0)
  | .tick e => let (d, s) := exp J e; (d + 1, s)

def alts' (J : List Nat) : List Anf.Alt → Nat × Nat
  | [] => (0, 0)
  | .mk _ _ b :: as => maxPair (exp J b) (alts' J as)

def opt (J : List Nat) : Option Anf.Exp → Nat × Nat
  | none => (0, 0)
  | some e => exp J e

end

end TickBound

/-- `N_f` of a global: the most Anf-only charges between two Fir charges
on its charge-free paths. -/
def tickDepth (gd : Anf.GDef) : Nat :=
  let (d, s) := TickBound.exp [] gd.body
  max d s

/-- `N p = 1 + max_f N_f`: Anf timing out at `N p · (k + 1)` implies Fir
timing out at `k` (the timeout clause of `Fir.convert_correct`). -/
def tickBound (A : Anf.Program) : Nat :=
  1 + A.globalList.foldl (fun n (_, gd) => max n (tickDepth gd)) 0

end IxCC.Fir
