import Lean
import IxCCTranslate.Core

/-! # The translator's generator

`ixcc_sat NS f` proves, for the Lean constant `f` and the dumped source program in the namespace
`NS` (`translate-dump`'s output: the terms `NS.B_c`, the facts `NS.Facts`, the name table
`NS.cidTable`), the theorem

```text
NS.sat.f : ∀ P (H : NS.Facts P) xs…, BodyOK P ls (R (f xs…)) I_c [q₁, …, qₙ] []
```

that the checked source program's body for `f`, run under slots related to `xs`, returns a
value related to `f xs`. The relations are built from the Lean types (`relOf`); the proof is a
traversal of the source term and the Lean term in step, applying the lemmas of
`IxCCTranslate.Core`. Callees are proved on demand, recursion goes through `fun_induction`, a
`casesOn` splits on its Lean major. The kernel checks every generated theorem; nothing here is
trusted. A failure is reported with a class in brackets. -/

open Lean Meta Elab

namespace IxCC.Translate

/-- A goal about the Lean term `x`: the proposition, with the term kept visible to the
generator through case splits and substitutions. -/
@[reducible] def EvL.{u} {α : Sort u} (_x : α) (p : Prop) : Prop := p

theorem Ev.of_funQ_nil {P : IxCC.Src.Program} {ls : IxCC.Src.Levels} {ρ : IxCC.Src.Env}
    {t : IxCC.Src.Term} {q : IxCC.Src.Value → Prop} (h : Ev P ls ρ t (FunQ P [] q)) :
    Ev P ls ρ t q := by
  simpa [FunQ] using h

theorem Ev.any {P : IxCC.Src.Program} {ls : IxCC.Src.Levels} {ρ : IxCC.Src.Env}
    {t : IxCC.Src.Term} {q : IxCC.Src.Value → Prop} (h : Ev P ls ρ t q) : Ev P ls ρ t RAny := by
  obtain ⟨k, v, he, _⟩ := h
  exact ⟨k, v, he, trivial⟩

/-- A string literal is the opaque string value. -/
theorem Ev.strLit {P : IxCC.Src.Program} {ls : IxCC.Src.Levels} {ρ : IxCC.Src.Env} (s : String) :
    Ev P ls ρ (.strLit s) (fun v => v = .str s) :=
  ⟨0, .str s, IxCC.Src.eval_strLit P 0 ls ρ s, rfl⟩

namespace Gen

/-! ## Context -/

structure Ctx where
  ns : Name
  P : Expr
  H : Expr
  cids : Std.HashMap String Nat
  /-- The constant being proved, its levels and its statement (for recursive calls). -/
  selfs : Array (Name × List Level × Expr) := #[]

structure St where
  /-- Relation variables of type variables. -/
  rels : Std.HashMap FVarId Expr := {}
  /-- Milliseconds spent in finished nested generations. -/
  spent : Nat := 0
  /-- One line per generated theorem. -/
  log : Array String := #[]
  /-- Rows read off the manifest. -/
  rowCache : Std.HashMap Nat (Option Expr) := {}

abbrev TM := ReaderT Ctx (StateRefT St TermElabM)

def failC {α : Type} (cls : String) (msg : MessageData) : TM α :=
  throwError "[{cls}] {msg}"

def cP : TM Expr := return (← read).P

/-! ## Expressions of the core -/

def valueTy : Expr := mkConst ``IxCC.Src.Value
def slotTy : Expr := mkConst ``IxCC.Src.Slot
def termTy : Expr := mkConst ``IxCC.Src.Term
def programTy : Expr := mkConst ``IxCC.Src.Program
def predTy : Expr := .forallE `v valueTy (mkSort Level.zero) .default
def slotPredTy : Expr := .forallE `s slotTy (mkSort Level.zero) .default
def rAny : Expr := mkConst ``IxCC.Translate.RAny

/-- A line on the process's standard error, past the capture of a command's output. -/
def errLine (s : String) : IO Unit := do
  try
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn s
    h.flush
  catch _ => pure ()

/-- With `IXCC_TRACE` set: a timestamped line per step, so that a stopped run shows where it was. -/
def traceLine (s : String) : IO Unit := do
  if (← IO.getEnv "IXCC_TRACE").isSome then errLine s!"ixcc_at\t{← IO.monoMsNow}\t{s}"

/-- A term with the values of the context's `let` variables put in. Functional induction keeps
a function's `let`s as local definitions and states the case's hypotheses over them; the
generator's own terms have the values. -/
def zetaLocals (e : Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let mut cur := e
  for _ in [0:8] do
    unless cur.hasFVar do break
    let next := cur.replace fun sub =>
      match sub with
      | .fvar id => (lctx.find? id).bind (·.value?)
      | _ => none
    if next == cur then break
    cur := next
  return cur

/-- Add a generated theorem. The kernel is the check. The elaborator's own check of the term is a
diagnostic only, and can be far slower than the kernel (81.7 s against 1 ms on
`ByteArray.utf8DecodeChar?.assemble₃`, where it evaluates word arithmetic): it runs only with
`IXCC_CHECK` set. -/
def addChecked (what : MessageData) (thmName : Name) (stmt proof : Expr) : TM Unit := do
  if (← IO.getEnv "IXCC_CHECK").isSome then
    try Meta.check proof catch ex => failC "typecheck" m!"{what}: {ex.toMessageData}"
  -- synchronously: with `Elab.async` the kernel's verdict on a theorem arrives later as a
  -- message, after the theorem has been reported and cited
  -- On kernel rejection Lean may insert an axiom for error recovery. The slice
  -- continues after reporting the error, so keep only the pre-attempt environment.
  let env ← getEnv
  try
    withOptions (fun o => o.setBool `Elab.async false) do
      addDecl (.thmDecl { name := thmName, levelParams := [], type := stmt, value := proof })
  catch ex =>
    setEnv env
    failC "typecheck" m!"{what}: {ex.toMessageData}"

/-- Run a phase; report it when it takes 200 ms or more. -/
def timed {α : Type} (label : String) (x : TM α) : TM α := do
  let t0 ← IO.monoMsNow
  traceLine s!"{label} begins"
  try
    let a ← x
    let t1 ← IO.monoMsNow
    if t1 - t0 ≥ 200 then errLine s!"ixcc_slow\t{label}\tms={t1 - t0}"
    return a
  catch ex =>
    let t1 ← IO.monoMsNow
    if t1 - t0 ≥ 200 then errLine s!"ixcc_slow\t{label}\tms={t1 - t0}\tfailed"
    throw ex

/-- A core lemma applied to all its arguments, implicit ones included (none is universe
polymorphic). -/
def apC (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

def mkEv (ls ρ t q : Expr) : TM Expr :=
  return mkApp5 (mkConst ``IxCC.Translate.Ev) (← cP) ls ρ t q

def mkSlotQ (q s : Expr) : TM Expr :=
  return mkApp3 (mkConst ``IxCC.Translate.SlotQ) (← cP) q s

def mkAppQ (fv s q : Expr) : TM Expr :=
  return mkApp4 (mkConst ``IxCC.Translate.AppQ) (← cP) fv s q

def mkEvL (e p : Expr) : MetaM Expr := mkAppM ``IxCC.Translate.EvL #[e, p]

def mkSome (ty x : Expr) : Expr := mkApp2 (mkConst ``Option.some [Level.zero]) ty x

def slotVal (v : Expr) : Expr := mkApp (mkConst ``IxCC.Src.Slot.val) v

def slotName (a ρ ls : Expr) : Expr := mkApp3 (mkConst ``IxCC.Src.Slot.name) a ρ ls

def irrVal (a ρ ls : Expr) : Expr :=
  mkApp3 (mkConst ``IxCC.Src.Value.irr) (mkSome termTy a) ρ ls

def constTrue : Expr := mkLambda `s .default slotTy (mkConst ``True)

/-- `Eq.refl x`, to be checked by the kernel against a statement that evaluates to it. -/
def reflOf (x : Expr) : MetaM Expr := mkEqRefl x

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false

/-! ## Reading source terms -/

def srcVar? (t : Expr) : Option Nat :=
  if t.isAppOfArity ``IxCC.Src.Term.var 1 then (t.getArg! 0).nat? else none

def srcNatLit? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``IxCC.Src.Term.natLit 1 then some (t.getArg! 0) else none

def srcIsLam (t : Expr) : Bool := t.isAppOfArity ``IxCC.Src.Term.lam 3

def srcIsConst (t : Expr) : Bool := t.isAppOfArity ``IxCC.Src.Term.const 2

def srcIsLetE (t : Expr) : Bool := t.isAppOfArity ``IxCC.Src.Term.letE 6

/-- The head of an application spine and its arguments `(a, m, r)`. -/
def srcSpine (t : Expr) : Expr × Array (Expr × Expr × Expr) := Id.run do
  let mut cur := t
  let mut args : Array (Expr × Expr × Expr) := #[]
  while cur.isAppOfArity ``IxCC.Src.Term.app 4 do
    args := args.push (cur.getArg! 1, cur.getArg! 2, cur.getArg! 3)
    cur := cur.getArg! 0
  return (cur, args.reverse)

/-- Peel leading λs: their number and the body. -/
def peelSrcLams (t : Expr) : Nat × Expr := Id.run do
  let mut cur := t
  let mut n := 0
  while srcIsLam cur do
    cur := cur.getArg! 2
    n := n + 1
  return (n, cur)

/-- Peel exactly `n` λs. -/
def peelSrcLamsN (t : Expr) (n : Nat) : Option Expr := Id.run do
  let mut cur := t
  for _ in [0:n] do
    if srcIsLam cur then cur := cur.getArg! 2 else return none
  return some cur

/-- Whether a source term names the constant `c`. -/
def srcMentions (t : Expr) (c : Nat) : Bool :=
  (t.find? fun e => e.isAppOfArity ``IxCC.Src.Term.const 2 && (e.getArg! 0).nat? == some c).isSome

/-- Expose a list constructor: a long list literal is elaborated in chunks bound by `have`. -/
def listHead (e : Expr) : Expr := Id.run do
  let mut cur := e.consumeMData
  let mut fuel := 100000
  while cur.isLet && fuel > 0 do
    fuel := fuel - 1
    cur := (cur.letBody!.instantiate1 cur.letValue!).consumeMData
  return cur.headBeta

def listElems (e : Expr) : MetaM (Array Expr) := do
  let mut cur := listHead e
  let mut out : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    out := out.push (cur.getArg! 1)
    cur := listHead (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "[meta] not a list literal: {cur}"
  return out

def evalBoolE (e : Expr) : MetaM Bool := do
  let v ← whnf e
  if v.isConstOf ``Bool.true then return true
  if v.isConstOf ``Bool.false then return false
  throwError "[meta] not a Bool: {e} reduces to {v}"

/-- Whether an argument is irrelevant at the levels, with the proof of the equation. -/
def irrAt (ls r : Expr) : MetaM (Bool × Expr) := do
  let app := mkApp2 (mkConst ``IxCC.Src.Rel.irrAt) ls r
  let b ← evalBoolE app
  let prf ← mkExpectedTypeHint (← reflOf (boolE b)) (← mkEq app (boolE b))
  return (b, prf)

def isByName (m : Expr) : MetaM Bool := do
  let m ← whnf m
  return m.isConstOf ``IxCC.Src.Mode.byName

/-! ## Names and facts -/

def cidOf (n : Name) : TM Nat := do
  match (← read).cids[n.toString (escape := false)]? with
  | some c => pure c
  | none => failC "closure" m!"{n} is not in the dumped slice"

def rowTy : Expr := mkConst ``IxCC.Translate.Row

/-- The manifest's row of a constant, read off the tree. -/
def rowOf (c : Nat) : TM (Option Expr) := do
  if let some r := (← get).rowCache[c]? then return r
  let ctx ← read
  let e := mkApp2 (mkConst ``IxCC.Translate.RowTree.find?) (mkConst (ctx.ns ++ `rows)) (mkNatLit c)
  let v ← whnf e
  let r ← if v.isAppOfArity ``Option.some 2 then pure (some (← whnf (v.getArg! 1))) else pure none
  modify fun st => { st with rowCache := st.rowCache.insert c r }
  return r

def rowKind (r : Expr) : String :=
  match r.getAppFn.constName? with
  | some ``IxCC.Translate.Row.defn => "def"
  | some ``IxCC.Translate.Row.eqn => "eqn"
  | some ``IxCC.Translate.Row.ctor => "ctor"
  | some ``IxCC.Translate.Row.cases => "case"
  | some ``IxCC.Translate.Row.recr => "rec"
  | some ``IxCC.Translate.Row.recrSub => "recsub"
  | some ``IxCC.Translate.Row.word => "word"
  | some ``IxCC.Translate.Row.prim => "prim"
  | some ``IxCC.Translate.Row.struct => "struct"
  | some ``IxCC.Translate.Row.natZero => "natZero"
  | some ``IxCC.Translate.Row.natSucc => "natSucc"
  | some ``IxCC.Translate.Row.quotMk => "quotMk"
  | _ => "?"

def holdsName (kind : String) : Name :=
  match kind with
  | "def" => ``IxCC.Translate.HasDef
  | "eqn" => ``IxCC.Translate.HasEqn
  | "ctor" => ``IxCC.Translate.HasCtor
  | "case" => ``IxCC.Translate.HasCases
  | "rec" => ``IxCC.Translate.HasRec
  | "recsub" => ``IxCC.Translate.HasRecSub
  | "word" => ``IxCC.Translate.HasWord
  | "prim" => ``IxCC.Translate.HasPrim
  | "struct" => ``IxCC.Translate.HasStruct
  | "natZero" => ``IxCC.Translate.HasNatZero
  | "quotMk" => ``IxCC.Translate.HasQuotMk
  | _ => ``IxCC.Translate.HasNatSucc

def hasFact (kind : String) (c : Nat) : TM Bool := do
  match ← rowOf c with
  | some r => return rowKind r == kind
  | none => return false

/-- The fact of a constant's row, from the facts `H`: `Has… P args`. -/
def fact (kind : String) (c : Nat) : TM Expr := do
  let ctx ← read
  let some r ← rowOf c | failC "closure" m!"the constant {c} has no row in the manifest"
  unless rowKind r == kind do failC "kind" m!"the constant {c} has a {rowKind r} row, not {kind}"
  let hrows := mkApp3 (mkConst ``IxCC.Translate.Facts.rows) (mkConst (ctx.ns ++ `manifest)) ctx.P ctx.H
  let prf := apC ``IxCC.Translate.AllRows.find
    #[ctx.P, mkConst (ctx.ns ++ `rows), mkNatLit c, r, hrows, ← reflOf (mkSome rowTy r)]
  mkExpectedTypeHint prf (mkAppN (mkConst (holdsName kind)) (#[ctx.P] ++ r.getAppArgs))

def modeName : Name := `Ix.Kernel.Mode
def modeAnon : Expr := mkConst `Ix.Kernel.Mode.anon

/-- The kernel's functions are polymorphic in a mode; the verifier uses `.anon` only, and types
are computed from it, so every theorem is stated at `.anon`. -/
def isModeTy (A : Expr) : MetaM Bool := do return (← whnfR A).isConstOf modeName

def relVarName (n : Name) : Name := Name.mkSimple ("ixR_" ++ n.toString (escape := false))

def isRelVarName (n : Name) : Bool := (n.toString (escape := false)).startsWith "ixR_"

def levelNats (name : Name) (lvls : List Level) : TM (List Nat) :=
  lvls.mapM fun l => match l.toNat with
    | some n => pure n
    | none => failC "level" m!"{name} at the non-numeral level {l}"

def satName (ns name : Name) (lvls : List Nat) : Name :=
  let base := ns ++ `sat ++ name
  if lvls.isEmpty then base
  else base ++ Name.mkSimple ("l" ++ String.intercalate "_" (lvls.map toString))

/-! ## Types -/

/-- Whether the values of `A` are types or type families (erased at run time). -/
def isTypeLike (A : Expr) : MetaM Bool := do
  forallTelescopeReducing (← whnf A) fun _ body => do return (← whnf body).isSort

/-- The type of a relation for a type-like `x : A` (supporting higher-kinded type constructors
such as `m : Type u → Type v`, where each type-like parameter gets its own relation binder). -/
def relTyOfAux : Nat → Expr → Expr → MetaM Expr
  | 0, _, x => return .forallE `x x predTy .default
  | fuel + 1, A, x => do
    forallTelescopeReducing (← whnf A) fun as _ => do
      let rec go : List Expr → Array Expr → MetaM Expr
        | [], acc => mkForallFVars acc (.forallE `x (mkAppN x as) predTy .default)
        | a :: rest, acc => do
          let aty ← inferType a
          if (← isTypeLike aty) then
            let n ← a.fvarId!.getUserName
            withLocalDeclD (relVarName n) (← relTyOfAux fuel aty a) fun Ra =>
              go rest ((acc.push a).push Ra)
          else go rest (acc.push a)
      go as.toList #[]

/-- The type of a relation for a type-like `x : A`. -/
def relTyOf (A x : Expr) : MetaM Expr := relTyOfAux 16 A x

def isInductiveName (n : Name) : MetaM Bool := do
  return (← getEnv).find? n matches some (.inductInfo _)

/-- The functions that call each other, tied by fuel. -/
structure RecFns where
  /-- `ρ ls t e`: a proof of `Ev P ls ρ t q` and `q`. -/
  synth : Expr → Expr → Expr → Expr → TM (Expr × Expr)
  /-- A goal `EvL e (Ev P ls ρ t q)`. -/
  check : MVarId → TM Unit
  /-- The relation of a Lean type. -/
  relOf : Expr → TM Expr
  /-- The theorem for a constant at a level instance. -/
  genSat : Name → List Level → TM Name
  /-- `ρ ls t e xL xQ`: the value of `t` as a function at the arguments `xL`. -/
  pw : Expr → Expr → Expr → Expr → Array Expr → Array Expr → TM (Expr × Expr)

def withIHs {α : Type} : Nat → Array Expr → (Array Expr → TM α) → TM α
  | 0, acc, k => k acc
  | n + 1, acc, k => withLocalDeclD `ih predTy fun ih => withIHs n (acc.push ih) k

def withParamRels {α : Type} : List Expr → Array Expr → (Array Expr → TM α) → TM α
  | [], acc, k => k acc
  | p :: ps, acc, k => do
    let A ← inferType p
    if (← isTypeLike A) then
      let n ← p.fvarId!.getUserName
      withLocalDeclD (relVarName n) (← relTyOf A p) fun R => do
        modify fun st => { st with rels := st.rels.insert p.fvarId! R }
        withParamRels ps ((acc.push p).push R) k
    else withParamRels ps (acc.push p) k

/-- The relation for a type-like argument, from the relation of its values. -/
def relOfTyArg (r : RecFns) (a : Expr) : TM Expr := do
  let A ← whnf (← inferType a)
  forallTelescopeReducing A fun as _ => do
    withParamRels as.toList #[] fun binders => do
      mkLambdaFVars binders (← r.relOf (mkAppN a as).headBeta)

/-- The parameters of an inductive type: local variables, and `.anon` for a mode. -/
def withIndParams {α : Type} : Nat → Expr → Array Expr → (Array Expr → TM α) → TM α
  | 0, _, acc, k => k acc
  | n + 1, ty, acc, k => do
    let ty ← whnf ty
    match ty with
    | .forallE bn A B bi =>
      if (← isModeTy A) then
        withIndParams n (B.instantiate1 modeAnon) (acc.push modeAnon) k
      else
        withLocalDecl bn bi A fun x => withIndParams n (B.instantiate1 x) (acc.push x) k
    | _ => failC "ind" "fewer parameters than declared"

/-- Fields of class structures that no code of the closure reads. The relation asks nothing of
such a field, so a consumer that did read it would fail to prove anything about what it got.
`GetElem?.mk`'s third field is `getElem!`, whose list instance is `List.get!Internal`: the
panicking accessor is in the closure only as this field of the instance that `xs[i]?` uses. -/
def unreadField (ctorName : Name) (i : Nat) : Bool :=
  ctorName == ``GetElem?.mk && i == 2

/-- The minor of `T.rec` for one constructor: the predicate of its values. -/
def ctorMinor (r : RecFns) (indName : Name) (us : List Level) (params : Array Expr)
    (ctorName : Name) : TM Expr := do
  let cv ← getConstInfoCtor ctorName
  let cid ← cidOf ctorName
  let cty ← instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
  forallBoundedTelescope cty (some cv.numFields) fun fields _ => do
    let mut recFlags : Array Bool := #[]
    for f in fields do
      let fty ← whnf (← inferType f)
      recFlags := recFlags.push (fty.getAppFn.isConstOf indName)
    let nrec := (recFlags.filter id).size
    withIHs nrec #[] fun ihs => do
      let mut qs : Array Expr := #[]
      let mut k := 0
      for i in [0:fields.size] do
        let f := fields[i]!
        if recFlags[i]! then
          qs := qs.push ihs[k]!
          k := k + 1
        else
          let fty ← inferType f
          if (← isProp fty) || (← isTypeLike fty) || unreadField ctorName i then
            qs := qs.push rAny
          else qs := qs.push (mkApp (← r.relOf fty) f)
      let body := mkApp3 (mkConst ``IxCC.Translate.ConR) (mkNatLit cid) (mkNatLit cv.numParams)
        (← mkListLit predTy qs.toList)
      mkLambdaFVars (fields ++ ihs) body

/-- The relation of an inductive type, by its recursor: `NS.rel.T P params… : T → Value → Prop`
(a relation after each type-like parameter). -/
def ensureIndRel (r : RecFns) (indName : Name) : TM Name := do
  let ctx ← read
  let rn := ctx.ns ++ `rel ++ indName
  if (← getEnv).contains rn then return rn
  let iv ← getConstInfoInduct indName
  if iv.numIndices != 0 then failC "ind" m!"{indName} is an indexed family"
  if iv.isNested then failC "ind" m!"{indName} is a nested inductive"
  if iv.all.length != 1 then failC "ind" m!"{indName} is in a mutual block"
  let recInfo ← getConstInfo (mkRecName indName)
  if recInfo.levelParams.length != iv.levelParams.length + 1 then
    failC "ind" m!"{indName} does not eliminate into types"
  let us := iv.levelParams.map mkLevelParam
  let value ← withLCtx {} {} do
    withLocalDeclD `P programTy fun P =>
    withReader (fun c => { c with P := P, H := P }) do
    withIndParams iv.numParams iv.type #[] fun params => do
      withParamRels (params.toList.filter (·.isFVar)) #[] fun binders => do
        let T := mkAppN (mkConst indName us) params
        let motive := mkLambda `x .default T predTy
        let recApp := mkApp (mkAppN (mkConst (mkRecName indName) (Level.one :: us)) params) motive
        let mut minors : Array Expr := #[]
        for ctorName in iv.ctors do
          minors := minors.push (← ctorMinor r indName us params ctorName)
        let T' := Expr.forallE `x T predTy .default
        let value ← mkLambdaFVars (#[P] ++ binders) (mkAppN recApp minors)
        let type ← mkForallFVars (#[P] ++ binders) T'
        return (type, value)
  addDecl (.defnDecl { name := rn, levelParams := iv.levelParams, type := value.1,
                       value := value.2, hints := .regular 1, safety := .safe })
  return rn

/-- The relation of a function type: a λ over the function and its value, with a `∀` over the
argument, its relation if it is type-like, its slot and the slot's hypothesis. -/
def arrowRel (r : RecFns) (τ : Expr) (n : Name) (A B : Expr) (bi : BinderInfo) : TM Expr := do
  withLocalDeclD `g τ fun g => withLocalDeclD `fv valueTy fun fv => do
    let body ← withLocalDecl n bi A fun x => do
      let Bx := B.instantiate1 x
      let gx := mkApp g x
      if (← isProp A) then
        withLocalDeclD `s slotTy fun s => do
          let resQ := mkApp (← r.relOf Bx) gx
          mkForallFVars #[x, s] (mkForall `hs .default (← mkSlotQ rAny s) (← mkAppQ fv s resQ))
      else if (← isTypeLike A) then
        withLocalDeclD (relVarName n) (← relTyOf A x) fun R => do
          modify fun st => { st with rels := st.rels.insert x.fvarId! R }
          withLocalDeclD `s slotTy fun s => do
            let resQ := mkApp (← r.relOf Bx) gx
            mkForallFVars #[x, R, s]
              (mkForall `hs .default (← mkSlotQ rAny s) (← mkAppQ fv s resQ))
      else
        let qa := mkApp (← r.relOf A) x
        withLocalDeclD `s slotTy fun s => do
          let resQ := mkApp (← r.relOf Bx) gx
          mkForallFVars #[x, s] (mkForall `hs .default (← mkSlotQ qa s) (← mkAppQ fv s resQ))
    mkLambdaFVars #[g, fv] body

def relOfStep (r : RecFns) (τ : Expr) : TM Expr := do
  let τ ← whnfR (← instantiateMVars τ).consumeMData
  -- A type computed from a mode variable (the motive of a matcher on the mode): its relation is
  -- the type's at `.anon` and asks nothing at the other modes, by cases on the mode; at
  -- `.anon`, where every theorem is stated, it reduces to the real one.
  let modeSplit : TM (Option Expr) := do
    for id in (collectFVars {} τ).fvarIds do
      let x := mkFVar id
      if (← isModeTy (← inferType x)) then
        let ety ← mkArrow τ predTy
        let motive ← mkLambdaFVars #[x] ety
        let rAnon ← r.relOf (τ.replaceFVar x modeAnon)
        let triv (m : Expr) : Expr := mkLambda `y .default (τ.replaceFVar x m) rAny
        let lvl ← getLevel ety
        return some (mkAppN (mkConst `Ix.Kernel.Mode.casesOn [lvl])
          #[motive, x, rAnon, triv (mkConst `Ix.Kernel.Mode.meta),
            triv (mkConst `Ix.Kernel.Mode.source)])
    return none
  if τ.isSort then return mkLambda `x .default τ rAny
  if (← isProp τ) then return mkLambda `x .default τ rAny
  match τ with
  | .forallE n A B bi => arrowRel r τ n A B bi
  | _ =>
    let fn := τ.getAppFn
    let args := τ.getAppArgs
    match fn with
    | .fvar id =>
      match (← get).rels[id]? with
      | some R =>
        let mut out : Array Expr := #[]
        for a in args do
          out := out.push a
          if (← isTypeLike (← inferType a)) then out := out.push (← relOfTyArg r a)
        return mkAppN R out
      | none => failC "rel" m!"no relation for the type variable {fn}"
    | .const n us =>
      if n == ``Nat then return mkConst ``IxCC.Translate.RNat
      else if n == ``Quot && args.size == 2 then
        return mkApp3 (mkConst ``IxCC.Translate.QuotR us) args[0]! args[1]!
          (← relOfTyArg r args[0]!)
      else if (← isInductiveName n) then
        let rn ← ensureIndRel r n
        let mut out : Array Expr := #[← cP]
        for a in args do
          let aty ← inferType a
          if (← isModeTy aty) then
            unless (← whnf a).isConstOf `Ix.Kernel.Mode.anon do
              failC "mode" m!"the type {τ} at a mode other than .anon"
            continue
          out := out.push a
          if (← isTypeLike aty) then out := out.push (← relOfTyArg r a)
        return mkAppN (mkConst rn us) out
      else
        match (← unfoldDefinition? τ) with
        | some τ' => r.relOf τ'
        | none =>
          match ← modeSplit with
          | some R => return R
          | none => failC "rel" m!"no relation for the type {τ}"
    | _ =>
      match ← modeSplit with
      | some R => return R
      | none => failC "rel" m!"no relation for the type {τ}"

/-- The relation of a matcher alternative `h : (f₁ : F₁) → … → motive p…`: curried over the
fields, with the equations `pᵢ = dᵢ` to the discriminants as hypotheses of the last one. -/
def altBody (r : RecFns) (motive : Expr) (discrs : Array Expr) :
    Nat → Expr → Expr → Expr → TM Expr
  | 0, _, _, _ => failC "fuel" "matcher alternative"
  | fuel + 1, A, h, fv => do
    match A with
    | .forallE n D B bi =>
      withLocalDecl n bi D fun x => withLocalDeclD `s slotTy fun s => do
        let Bx := B.instantiate1 x
        let hx := mkApp h x
        let qa ← if (← isProp D) || (← isTypeLike D) then pure rAny
          else pure (mkApp (← r.relOf D) x)
        let slotHyp ← mkSlotQ qa s
        if Bx.isForall then
          let next ← withLocalDeclD `fv' valueTy fun fv' => do
            mkLambdaFVars #[fv'] (← altBody r motive discrs fuel Bx hx fv')
          mkForallFVars #[x, s] (mkForall `hs .default slotHyp (← mkAppQ fv s next))
        else
          let pats := Bx.getAppArgs
          unless Bx.getAppFn == motive && pats.size == discrs.size do
            failC "matcher" m!"unexpected alternative type {Bx}"
          let mut concl ← mkAppQ fv s (mkApp (← r.relOf Bx) hx)
          for i in [0:pats.size] do
            let j := pats.size - 1 - i
            let eq ← do
              if (← isDefEq (← inferType pats[j]!) (← inferType discrs[j]!)) then
                mkEq pats[j]! discrs[j]!
              else mkHEq pats[j]! discrs[j]!
            concl := mkForall `ixhg .default eq concl
          mkForallFVars #[x, s] (mkForall `hs .default slotHyp concl)
    | _ => failC "matcher" m!"alternative without binders: {A}"

def altRel (r : RecFns) (A motive : Expr) (discrs : Array Expr) : TM Expr := do
  withLocalDeclD `h A fun h => withLocalDeclD `fv valueTy fun fv => do
    mkLambdaFVars #[h, fv] (← altBody r motive discrs 64 (← whnf A) h fv)

/-- The position of `motive` and the number of discriminants, for a matcher. -/
def matcherShape? (name : Name) (ty : Expr) : MetaM (Option (Nat × Nat)) := do
  let last := match name with
    | .str _ s => s
    | _ => ""
  unless last.startsWith "match_" do return none
  forallTelescope ty fun xs _ => do
    for i in [0:xs.size] do
      if (← xs[i]!.fvarId!.getUserName) == `motive then
        let n ← forallTelescope (← inferType xs[i]!) fun ds _ => pure ds.size
        return some (i, n)
    return none

/-! ## Goals -/

/-- `EvL e p`: `(e, p)`. -/
def parseEvL (g : MVarId) : MetaM (Expr × Expr) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``IxCC.Translate.EvL 3 do
    throwError "[meta] not a goal about a Lean term: {ty}"
  return (ty.getArg! 1, ty.getArg! 2)

/-- Replace a goal by one of a definitionally equal type. -/
def changeGoal (g : MVarId) (ty : Expr) : MetaM MVarId := g.withContext do
  let g' ← mkFreshExprSyntheticOpaqueMVar ty
  g.assign g'
  return g'.mvarId!

/-- Introduce the binders of a `BodyOK` goal: a goal `EvL e (Ev P ls ρ inner q)`. -/
def introBody : Nat → MVarId → TM MVarId
  | 0, _ => failC "fuel" "body binders"
  | fuel + 1, g => g.withContext do
    let (e, p) ← parseEvL g
    let isS := p.isAppOfArity ``IxCC.Translate.BodyS 6
    unless isS || p.isAppOfArity ``IxCC.Translate.BodyOK 6 do
      throwError "[meta] not a body obligation: {p}"
    let a := p.getAppArgs
    let qs := a[4]!
    if qs.isAppOfArity ``List.cons 3 then
      let qa := qs.getArg! 1
      let rest := qs.getArg! 2
      let ty ← withLocalDeclD `s slotTy fun s => do
        let hyp ← if isS then pure (mkApp qa s).headBeta else mkSlotQ qa s
        let ρ' ← mkAppM ``List.cons #[s, a[5]!]
        let body := mkApp6 p.getAppFn a[0]! a[1]! a[2]! a[3]! rest ρ'
        mkForallFVars #[s] (mkForall `hs .default hyp (← mkEvL e body))
      let g ← changeGoal g ty
      let (_, g) ← g.intro `s
      let (_, g) ← g.intro `hs
      introBody fuel g
    else
      changeGoal g (← mkEvL e (← mkEv a[1]! a[5]! a[3]! a[2]!))

/-- A goal `EvL e (Ev P ls ρ t q)`: `(e, ls, ρ, t, q)`. -/
def parseEvGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let (e, p) ← parseEvL g
  unless p.isAppOfArity ``IxCC.Translate.Ev 5 do
    throwError "[meta] not an evaluation goal: {p}"
  return (e, p.getArg! 1, p.getArg! 2, p.getArg! 3, p.getArg! 4)

def isExprLit (e : Expr) : Bool := e matches .lit _

/-- Whether `e` (after reducible+instances `whnf`) has a constructor, literal, or lightweight
`+ k` / scalar `ofNat k` head (so checking its top-level constructor is safe). -/
def isCtorHead (e : Expr) : MetaM Bool := do
  let e ← withReducibleAndInstances (whnf e)
  if isExprLit e then return true
  match e.getAppFn with
  | .const n _ =>
    if (← getEnv).find? n matches some (.ctorInfo _) then return true
    let args := e.getAppArgs
    if n == ``Nat.add && args.size == 2 then
      return isExprLit (← withReducibleAndInstances (whnf args[1]!))
    if (n == `UInt8.ofNat || n == `UInt16.ofNat || n == `UInt32.ofNat || n == `UInt64.ofNat ||
        n == `USize.ofNat || n == `Char.ofNat) && args.size == 1 then
      return isExprLit (← withReducibleAndInstances (whnf args[0]!))
    if n == `BitVec.ofNat && args.size == 2 then
      return isExprLit (← withReducibleAndInstances (whnf args[0]!)) &&
        isExprLit (← withReducibleAndInstances (whnf args[1]!))
    return false
  | _ => return false

/-- Whether `e` (after reducible+instances `whnf`) is a type/proof or built solely from
variables, literals, constructors, `+ k`, or scalar `ofNat k` on literals — so default-
transparency `whnf`/`cases` cannot unfold arbitrary user definitions inside it. -/
def isSimpleExpr : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    let e ← withReducibleAndInstances (whnf e)
    if e.isFVar || e.isMVar || isExprLit e || e.isSort then return true
    let ty ← inferType e
    if (← isProp ty) || (← withReducibleAndInstances (whnf ty)).isSort then return true
    match e.getAppFn with
    | .const n _ =>
      let args := e.getAppArgs
      if (← getEnv).find? n matches some (.ctorInfo _) then
        for a in args do
          unless (← isSimpleExpr fuel a) do return false
        return true
      if n == ``Nat.add && args.size == 2 then
        let a1' ← withReducibleAndInstances (whnf args[1]!)
        if isExprLit a1' then return ← isSimpleExpr fuel args[0]!
        return false
      if (n == `UInt8.ofNat || n == `UInt16.ofNat || n == `UInt32.ofNat || n == `UInt64.ofNat ||
          n == `USize.ofNat || n == `Char.ofNat) && args.size == 1 then
        return isExprLit (← withReducibleAndInstances (whnf args[0]!))
      if n == `BitVec.ofNat && args.size == 2 then
        return isExprLit (← withReducibleAndInstances (whnf args[0]!)) &&
          isExprLit (← withReducibleAndInstances (whnf args[1]!))
      return false
    | _ => return false

/-- Use an equation hypothesis: `none` if the goal is closed by it.
Avoids invoking `MVarId.cases`/`injection` (which run default-transparency `whnf`) on equations
whose sides contain arbitrary definitions such as `digestWordsEq (blake3PureWords bs) k`. -/
def processEq (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := do
  let info? : Option (Bool × Bool × Bool × Bool × Bool) ← g.withContext do
    let ty ← withReducibleAndInstances (whnf (← instantiateMVars (← h.getType)))
    let some (_, a, b) := ty.eq? | return none
    let a' ← withReducibleAndInstances (whnf a)
    let b' ← withReducibleAndInstances (whnf b)
    let isRefl ← withNewMCtxDepth (withReducibleAndInstances (isDefEq a' b'))
    let ctorBoth ← do
      if (← isCtorHead a') then isCtorHead b' else pure false
    let simpleBoth ← do
      if (a'.isFVar || b'.isFVar || ctorBoth) && (← isSimpleExpr 32 a') then isSimpleExpr 32 b'
      else pure false
    return some (a'.isFVar, b'.isFVar, isRefl, ctorBoth, simpleBoth)
  let some (aFVar, bFVar, isRefl, ctorBoth, simpleBoth) := info? | return some g
  -- If one side is a free variable, substitute without unfolding the other side.
  if aFVar then
    let s ← saveState
    try
      let (_, g') ← substCore g h (symm := false) (tryToSkip := true)
      return some g'
    catch _ => s.restore
  if bFVar then
    let s ← saveState
    try
      let (_, g') ← substCore g h (symm := true) (tryToSkip := true)
      return some g'
    catch _ => s.restore
  -- Reflexive or both sides built purely from simple constructors/scalars: `cases` is safe & fast.
  if isRefl || simpleBoth then
    let s ← saveState
    try
      let subgoals ← g.cases h
      match subgoals[0]? with
      | none => return none
      | some sg => return some sg.mvarId
    catch _ => s.restore
  -- Both sides have constructor/scalar heads (possibly with non-simple fields): `injection` checks
  -- top-level constructors / `noConfusion` and substitutes variable fields without unfolding fields.
  if ctorBoth then
    let s ← saveState
    try
      match ← Lean.Meta.injection g h with
      | .solved => return none
      | .subgoal g' eqs _ =>
        let mut cur := g'
        for e in eqs do
          let s2 ← saveState
          try
            let (_, g2) ← substCore cur e (symm := false) (tryToSkip := true)
            cur := g2
          catch _ =>
            s2.restore
            try
              let (_, g2) ← substCore cur e (symm := true) (tryToSkip := true)
              cur := g2
            catch _ => s2.restore
        return some cur
    catch _ => s.restore
  return some g

def findLocalByUserName (n : Name) : MetaM Expr := do
  match (← getLCtx).findFromUserName? n with
  | some d => pure d.toExpr
  | none => throwError "[meta] no local {n}"

/-- The hypothesis about a slot, and its predicate. -/
def findSlotHyp (slot : Expr) : TM (Expr × Expr) := do
  let lctx ← getLCtx
  let mut found : Option (Expr × Expr) := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isAppOfArity ``IxCC.Translate.SlotQ 3 && ty.getArg! 2 == slot then
      found := some (decl.toExpr, ty.getArg! 1)
  match found with
  | some r => pure r
  | none => failC "var" m!"no hypothesis for the slot {slot}"

/-- A side condition of a function's relation. -/
def provePre (ty0 : Expr) : TM Expr := timed "side condition" <| do
  let ty0 ← instantiateMVars ty0
  let ty ← zetaLocals ty0
  if ty.isConstOf ``True then return mkConst ``True.intro
  if let some (_, a, b) := ty.eq? then
    if (← withReducibleAndInstances (isDefEq a b)) then return ← mkExpectedTypeHint (← reflOf a) ty
  if ty.isAppOfArity ``HEq 4 then
    if (← withReducibleAndInstances (isDefEq (ty.getArg! 1) (ty.getArg! 3))) then
      return ← mkExpectedTypeHint (← mkHEqRefl (ty.getArg! 1)) ty
  -- a hypothesis of the context, compared reducibly (at default transparency the unifier
  -- unfolds two different recursive functions to compare their applications)
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    if decl.isLet then continue
    if (← withReducible (isDefEq (← zetaLocals decl.type) ty)) then
      return ← mkExpectedTypeHint decl.toExpr ty0
  if let some (_, a, b) := ty.eq? then
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if decl.isLet then continue
      if let some (_, a', b') := (← zetaLocals (← instantiateMVars decl.type)).eq? then
        if (← withReducible (isDefEq a b')) then
          if (← withReducible (isDefEq b a')) then
            return ← mkExpectedTypeHint (← mkEqSymm decl.toExpr) ty0
  -- Last resort: default-transparency reflexivity only when both sides are lightweight
  if let some (_, a, b) := ty.eq? then
    if (← isSimpleExpr 32 a) && (← isSimpleExpr 32 b) then
      if (← isDefEq a b) then return ← mkExpectedTypeHint (← reflOf a) ty
  if ty.isAppOfArity ``HEq 4 then
    if (← isSimpleExpr 32 (ty.getArg! 1)) && (← isSimpleExpr 32 (ty.getArg! 3)) then
      if (← isDefEq (ty.getArg! 1) (ty.getArg! 3)) then
        return ← mkExpectedTypeHint (← mkHEqRefl (ty.getArg! 1)) ty
  -- Rewrite an equality goal using local variable equations (e.g. `numFields = 0` from `Decidable.isTrue`)
  if let some (_, _, _) := ty.eq? then
    let mut eqs : Array (Expr × Bool) := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet then continue
      if let some (_, x, y) := (← zetaLocals (← instantiateMVars decl.type)).eq? then
        if x.isFVar && !y.containsFVar x.fvarId! then eqs := eqs.push (decl.toExpr, false)
        else if y.isFVar && !x.containsFVar y.fvarId! then eqs := eqs.push (decl.toExpr, true)
    if !eqs.isEmpty then
      let m ← mkFreshExprMVar ty0
      let mut mv := m.mvarId!
      let mut ok := false
      for (h, symm) in eqs do
        let rwRes? : Option Lean.Meta.RewriteResult ←
          (do pure (some (← mv.rewrite (← mv.getType) h (symm := symm)))) <|> pure none
        if let some r := rwRes? then
          mv ← mv.replaceTargetEq r.eNew r.eqProof
          let gty ← instantiateMVars (← mv.getType)
          if let some (_, a', b') := gty.eq? then
            if (← withReducibleAndInstances (isDefEq a' b')) then
              mv.assign (← mkExpectedTypeHint (← reflOf a') gty)
              ok := true
              break
      if ok then return ← instantiateMVars m
  failC "pre" m!"cannot prove the side condition {ty}"

/-! ## Evaluation in step -/

def synthVar (ρ ls : Expr) (t : Expr) (i : Nat) : TM (Expr × Expr) := do
  let slots ← listElems ρ
  let some slot := slots[i]? | failC "var" m!"variable {i} out of range"
  let (h, q) ← findSlotHyp slot
  let hget ← reflOf (mkSome slotTy slot)
  return (apC ``IxCC.Translate.Ev.var #[← cP, ls, ρ, t.getArg! 0, slot, q, hget, h], q)

/-- A variable: its slot's hypothesis; or, where the slot is known to be a thunk (a by-name
argument of a call proved at the call), the thunk's term evaluated here, in its environment. -/
def synthVarX (r : RecFns) (ρ ls : Expr) (t : Expr) (i : Nat) (e : Expr) : TM (Expr × Expr) := do
  let slots ← listElems ρ
  let some slot := slots[i]? | failC "var" m!"variable {i} out of range"
  let mut thunk? : Option (Expr × Expr) := none
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, a, b) := ty.eq? then
      if a == slot && b.isAppOfArity ``IxCC.Src.Slot.name 3 then thunk? := some (decl.toExpr, b)
  match thunk? with
  | some (heq, b) =>
    let (a, ρ', ls') := (b.getArg! 0, b.getArg! 1, b.getArg! 2)
    let (ha, qa) ← r.synth ρ' ls' a e
    let hs := apC ``IxCC.Translate.SlotQ.of_ev_at #[← cP, ls', ρ', a, qa, slot, heq, ha]
    let hget ← reflOf (mkSome slotTy slot)
    return (apC ``IxCC.Translate.Ev.var #[← cP, ls, ρ, t.getArg! 0, slot, qa, hget, hs], qa)
  | none => synthVar ρ ls t i

/-- A proof of `Ev P ls ρ a q` for an argument, by a goal. -/
def checkArg (r : RecFns) (ρ ls a la q : Expr) : TM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEvL la (← mkEv ls ρ a q))
  r.check g.mvarId!
  instantiateMVars g

/-- The argument's proof at the predicate a function expects; where it expects any value (an
unused string parameter), whatever the argument evaluates to will do. -/
def argProof (r : RecFns) (ρ ls a la q : Expr) : TM Expr := do
  if q.isConstOf ``IxCC.Translate.RAny then
    let (h0, q0) ← r.synth ρ ls a la
    return apC ``IxCC.Translate.Ev.any #[← cP, ls, ρ, a, q0, h0]
  checkArg r ρ ls a la q

/-- Whether the variable `k` occurs in a source term (in any position of an evaluated term). -/
def srcOccurs : Nat → Nat → Expr → Bool
  | 0, _, _ => true
  | fuel + 1, k, t =>
    if t.isAppOfArity ``IxCC.Src.Term.var 1 then (t.getArg! 0).nat? == some k
    else if t.isAppOfArity ``IxCC.Src.Term.app 4 then
      srcOccurs fuel k (t.getArg! 0) || srcOccurs fuel k (t.getArg! 1)
    else if srcIsLam t then srcOccurs fuel (k + 1) (t.getArg! 2)
    else if srcIsLetE t then srcOccurs fuel k (t.getArg! 4) || srcOccurs fuel (k + 1) (t.getArg! 5)
    else if t.isAppOfArity ``IxCC.Src.Term.proj 3 then srcOccurs fuel k (t.getArg! 2)
    else false

/-- Apply a head of predicate `FunQ P [q₁, …] q` to its arguments. -/
def funQApps (r : RecFns) (ρ ls : Expr) (hf0 t0 : Expr) (qs0 : Array Expr) (q : Expr)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) : TM (Expr × Expr) := do
  let P ← cP
  unless qs0.size == args.size do
    failC "arity" m!"{args.size} arguments for a function of {qs0.size}"
  let mut hf := hf0
  let mut t := t0
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let qa := qs0[i]!
    let rest ← mkListLit predTy (qs0.extract (i + 1) qs0.size).toList
    let cur ← mkListLit predTy (qs0.extract i qs0.size).toList
    let qf := mkApp3 (mkConst ``IxCC.Translate.FunQ) P cur q
    let qn := mkApp3 (mkConst ``IxCC.Translate.FunQ) P rest q
    let (irr, hr) ← irrAt ls rl
    let t' := mkApp4 (mkConst ``IxCC.Src.Term.app) t a m rl
    if irr then
      unless (← isDefEq qa rAny) do
        failC "relevance" m!"an irrelevant argument where {qa} is expected"
      let iv := irrVal a ρ ls
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          let hs := apC ``IxCC.Translate.SlotQ.any #[P, iv]
          mkLambdaFVars #[fv, hfv]
            (apC ``IxCC.Translate.FunQ.app #[P, qa, rest, q, fv, slotVal iv, hfv, hs])
      hf := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, t, a, m, rl, qf, qn, hr, hf, glue]
    else if (← isByName m) then
      let ha ← argProof r ρ ls a largs[i]! qa
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, a, qa, ha]
          mkLambdaFVars #[fv, hfv]
            (apC ``IxCC.Translate.FunQ.app #[P, qa, rest, q, fv, slotName a ρ ls, hfv, hs])
      hf := apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, t, a, rl, qf, qn, hr, hf, glue]
    else
      let ha ← argProof r ρ ls a largs[i]! qa
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          mkLambdaFVars #[fv, hfv, av, hav]
            (apC ``IxCC.Translate.FunQ.app #[P, qa, rest, q, fv, slotVal av, hfv, hs])
      hf := apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, t, a, rl, qf, qa, qn, hr, hf, ha, glue]
    t := t'
  return (apC ``IxCC.Translate.Ev.of_funQ_nil #[P, ls, ρ, t, q, hf], q)

/-- Expose the `∀` of a function's relation applied to a value. -/
def forallForm (ty : Expr) : MetaM Expr := do
  let ty := ty.headBeta
  if ty.isForall then return ty
  let ty ← whnf ty
  unless ty.isForall do throwError "[shape] not a function's relation: {ty}"
  return ty

/-- Apply a head whose predicate is a function's relation (a `∀` over the argument, its slot and
hypotheses) to its arguments. -/
def arrowApps (r : RecFns) (ρ ls : Expr) (hf0 t0 qf0 : Expr)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) : TM (Expr × Expr) := do
  let P ← cP
  let mut hf := hf0
  let mut t := t0
  let mut qf := qf0
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let la := largs[i]!
    let (irr, hr) ← irrAt ls rl
    let byName ← isByName m
    let t' := mkApp4 (mkConst ``IxCC.Src.Term.app) t a m rl
    -- The relation variable of a type-like argument.
    let relArg? ← do
      if (← isTypeLike (← inferType la)) then pure (some (← relOfTyArg r la)) else pure none
    -- First pass: read the argument's predicate and the result predicate off the shape.
    let (qa?, qn) ← withLocalDeclD `fv valueTy fun fv =>
      withLocalDeclD `av valueTy fun av => do
        let mut ty ← forallForm (mkApp qf fv)
        let slot := if irr then slotVal (irrVal a ρ ls)
          else if byName then slotName a ρ ls else slotVal av
        let mut qa? : Option Expr := none
        unless ty.bindingDomain! == slotTy do
          ty := ty.bindingBody!.instantiate1 la
          if ty.isForall && isRelVarName ty.bindingName! then
            let some R := relArg? | failC "shape" m!"a relation is expected for {la}"
            ty := ty.bindingBody!.instantiate1 R
        unless ty.isForall && ty.bindingDomain! == slotTy do
          failC "shape" m!"a slot binder is expected in {ty}"
        ty := ty.bindingBody!.instantiate1 slot
        while ty.isForall do
          let d := ty.bindingDomain!
          if d.isAppOfArity ``IxCC.Translate.SlotQ 3 && qa?.isNone then
            qa? := some (d.getArg! 1)
          ty := ty.bindingBody!
        unless ty.isAppOfArity ``IxCC.Translate.AppQ 4 do
          failC "shape" m!"an application result is expected in {ty}"
        let qn := ty.getArg! 3
        if qn.containsFVar fv.fvarId! || qn.containsFVar av.fvarId! then
          failC "shape" m!"the result predicate depends on the function value"
        return (qa?, qn)
    -- The argument.
    let ha? ← do
      if irr then pure none
      else
        let some qa := qa? | failC "relevance" m!"a relevant argument for an erased binder"
        pure (some (← checkArg r ρ ls a la qa))
    -- Second pass: the glue.
    let build (_fv hfv : Expr) (slot : Expr) (hslot? : Option Expr) : TM Expr := do
      let mut ty ← forallForm (← inferType hfv)
      let mut prf := hfv
      unless ty.bindingDomain! == slotTy do
        ty := ty.bindingBody!.instantiate1 la
        prf := mkApp prf la
        if ty.isForall && isRelVarName ty.bindingName! then
          let some R := relArg? | failC "shape" m!"a relation is expected for {la}"
          ty := ty.bindingBody!.instantiate1 R
          prf := mkApp prf R
      ty := ty.bindingBody!.instantiate1 slot
      prf := mkApp prf slot
      let mut usedSlot := false
      while ty.isForall do
        let d := ty.bindingDomain!
        let h ← do
          if d.isAppOfArity ``IxCC.Translate.SlotQ 3 && !usedSlot then
            match hslot? with
            | some hs => pure hs
            | none => pure (apC ``IxCC.Translate.SlotQ.any #[P, irrVal a ρ ls])
          else provePre d
        if d.isAppOfArity ``IxCC.Translate.SlotQ 3 then usedSlot := true
        ty := ty.bindingBody!.instantiate1 h
        prf := mkApp prf h
      return prf
    if irr then
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv).headBeta fun hfv => do
          mkLambdaFVars #[fv, hfv] (← build fv hfv (slotVal (irrVal a ρ ls)) none)
      hf := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, t, a, m, rl, qf, qn, hr, hf, glue]
    else if byName then
      let some qa := qa? | failC "shape" "no predicate"
      let some ha := ha? | failC "shape" "no argument"
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv).headBeta fun hfv => do
          let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, a, qa, ha]
          mkLambdaFVars #[fv, hfv] (← build fv hfv (slotName a ρ ls) (some hs))
      hf := apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, t, a, rl, qf, qn, hr, hf, glue]
    else
      let some qa := qa? | failC "shape" "no predicate"
      let some ha := ha? | failC "shape" "no argument"
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv).headBeta fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          mkLambdaFVars #[fv, hfv, av, hav] (← build fv hfv (slotVal av) (some hs))
      hf := apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, t, a, rl, qf, qa, qn, hr, hf, ha, glue]
    t := t'
    qf := qn
  return (hf, qf)

/-- The level instance of a callee, as the term `Ev.const` expects. -/
def lsInst (ls usE : Expr) : Expr :=
  mkApp4 (mkConst ``List.map [Level.zero, Level.zero]) (mkConst ``IxCC.Ixon.Univ) (mkConst ``Nat)
    (mkApp (mkConst ``IxCC.Src.evalUniv) ls) usE

def mkNatAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

def lengthOf (ty xs : Expr) : Expr := mkApp2 (mkConst ``List.length [Level.zero]) ty xs

/-- An argument whose slot the head does not constrain (a parameter, motive or index): erased,
by name, or evaluated to any value. `step fv hfv slot` is the head's step at that slot. -/
def anyArg (r : RecFns) (ρ ls tcur a m rl la qf qn hf : Expr)
    (step : Expr → Expr → Expr → Expr) : TM Expr := do
  let P ← cP
  let (irr, hr) ← irrAt ls rl
  if irr then
    let iv := irrVal a ρ ls
    let glue ← withLocalDeclD `fv valueTy fun fv =>
      withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
        mkLambdaFVars #[fv, hfv] (step fv hfv (slotVal iv))
    return apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, tcur, a, m, rl, qf, qn, hr, hf, glue]
  else if (← isByName m) then
    let glue ← withLocalDeclD `fv valueTy fun fv =>
      withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
        mkLambdaFVars #[fv, hfv] (step fv hfv (slotName a ρ ls))
    return apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, tcur, a, rl, qf, qn, hr, hf, glue]
  else
    let (ha, qa) ← r.synth ρ ls a la
    let glue ← withLocalDeclD `fv valueTy fun fv =>
      withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
      withLocalDeclD `av valueTy fun av =>
      withLocalDeclD `hav (mkApp qa av) fun hav => do
        mkLambdaFVars #[fv, hfv, av, hav] (step fv hfv (slotVal av))
    return apC ``IxCC.Translate.Ev.app_strict
      #[P, ls, ρ, tcur, a, rl, qf, qa, qn, hr, hf, ha, glue]

/-- From the relation of a function value (`hfv : R g fv`, a `∀` over each argument, its slot and
hypotheses) to `FunQ P qs q fv`, where the Lean arguments are `fields`. -/
def funQOfArrow (r : RecFns) (fields qs : Array Expr) (q : Expr) : Nat → Nat → Expr → Expr → TM Expr
  | 0, _, _, hfv => pure hfv
  | n + 1, j, fv, hfv => do
    let P ← cP
    let some xj := fields[j]? | failC "meta" "no field for an unapplied minor"
    let some qj := qs[j]? | failC "meta" "no field predicate for an unapplied minor"
    let restQs ← mkListLit predTy (qs.extract (j + 1) qs.size).toList
    let target := mkApp3 (mkConst ``IxCC.Translate.FunQ) P restQs q
    withLocalDeclD `s slotTy fun s => do
      withLocalDeclD `hs (← mkSlotQ qj s) fun hs => do
        let mut ty ← forallForm (← inferType hfv)
        let mut prf := hfv
        unless ty.bindingDomain! == slotTy do
          ty := ty.bindingBody!.instantiate1 xj
          prf := mkApp prf xj
          if ty.isForall && isRelVarName ty.bindingName! then
            let R ← relOfTyArg r xj
            ty := ty.bindingBody!.instantiate1 R
            prf := mkApp prf R
        unless ty.isForall && ty.bindingDomain! == slotTy do
          failC "shape" m!"a slot binder is expected in {ty}"
        ty := ty.bindingBody!.instantiate1 s
        prf := mkApp prf s
        let mut usedSlot := false
        while ty.isForall do
          let d := ty.bindingDomain!
          let h ← do
            if d.isAppOfArity ``IxCC.Translate.SlotQ 3 && !usedSlot then pure hs
            else provePre d
          if d.isAppOfArity ``IxCC.Translate.SlotQ 3 then usedSlot := true
          ty := ty.bindingBody!.instantiate1 h
          prf := mkApp prf h
        unless ty.isAppOfArity ``IxCC.Translate.AppQ 4 do
          failC "shape" m!"an application result is expected in {ty}"
        let qn := ty.getArg! 3
        let cont ← withLocalDeclD `w valueTy fun w =>
          withLocalDeclD `hw (mkApp qn w).headBeta fun hw => do
            mkLambdaFVars #[w, hw] (← funQOfArrow r fields qs q n (j + 1) w hw)
        mkLambdaFVars #[s, hs] (apC ``IxCC.Translate.AppQ.mono #[P, fv, s, qn, target, prf, cont])

/-- How an argument's slot is constrained: by a value predicate, as the thunk it is, or not at
all. -/
inductive SArg where
  | val (q : Expr)
  | thunk
  | any
  deriving Inhabited

def sPred (P ρ ls a : Expr) : SArg → Expr
  | .val q => mkApp2 (mkConst ``IxCC.Translate.SlotQ) P q
  | .thunk => mkLambda `s .default slotTy
      (mkApp3 (mkConst ``Eq [Level.one]) slotTy (.bvar 0) (slotName a ρ ls))
  | .any => constTrue

/-- Apply a head of predicate `FunS P [S₁, …] q` to its arguments; `pre` holds the proofs of
strict arguments already evaluated. -/
def funSApps (r : RecFns) (ρ ls : Expr) (hf0 t0 : Expr) (kinds : Array SArg)
    (pre : Array (Option Expr)) (q : Expr) (args : Array (Expr × Expr × Expr))
    (largs : Array Expr) : TM (Expr × Expr) := do
  let P ← cP
  let mut preds : Array Expr := #[]
  for i in [0:args.size] do
    let some kd := kinds[i]? | failC "meta" "argument kinds"
    preds := preds.push (sPred P ρ ls args[i]!.1 kd)
  let mut hf := hf0
  let mut t := t0
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let (irr, hr) ← irrAt ls rl
    let byName ← isByName m
    let S := preds[i]!
    let restE ← mkListLit slotPredTy (preds.extract (i + 1) preds.size).toList
    let allE ← mkListLit slotPredTy (preds.extract i preds.size).toList
    let qf := mkApp3 (mkConst ``IxCC.Translate.FunS) P allE q
    let qn := mkApp3 (mkConst ``IxCC.Translate.FunS) P restE q
    let step (fv hfv slot hs : Expr) : Expr :=
      apC ``IxCC.Translate.FunS.app #[P, S, restE, q, fv, slot, hfv, hs]
    let some kd := kinds[i]? | failC "meta" "argument kinds"
    -- the slot, its proof, and the argument's evaluation if it is strict
    let (strict?, slotOf) : Option (Expr × Expr) × (Expr → Expr × Expr) ← do
      match kd with
      | .any =>
        if irr then pure (none, fun (_ : Expr) => (slotVal (irrVal a ρ ls), mkConst ``True.intro))
        else if byName then pure (none, fun (_ : Expr) => (slotName a ρ ls, mkConst ``True.intro))
        else failC "inline" "a strict argument that nothing constrains"
      | .thunk =>
        if irr || !byName then failC "inline" "a thunk predicate for an argument not by name"
        let slot := slotName a ρ ls
        let hs ← reflOf slot
        pure (none, fun (_ : Expr) => (slot, hs))
      | .val qa =>
        if irr then
          let iv := irrVal a ρ ls
          pure (none, fun (_ : Expr) => (slotVal iv, apC ``IxCC.Translate.SlotQ.any #[P, iv]))
        else
          let ha ← match pre[i]? with
            | some (some h) => pure h
            | _ => argProof r ρ ls a largs[i]! qa
          if byName then
            let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, a, qa, ha]
            pure (none, fun (_ : Expr) => (slotName a ρ ls, hs))
          else
            pure (some (qa, ha), fun (_ : Expr) => (slotVal (mkConst ``True), mkConst ``True))
    match strict? with
    | some (qa, ha) =>
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          mkLambdaFVars #[fv, hfv, av, hav] (step fv hfv (slotVal av) hs)
      hf := apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, t, a, rl, qf, qa, qn, hr, hf, ha, glue]
    | none =>
      let (slot, hs) := slotOf (mkConst ``True)
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          mkLambdaFVars #[fv, hfv] (step fv hfv slot hs)
      if irr then
        hf := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, t, a, m, rl, qf, qn, hr, hf, glue]
      else
        hf := apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, t, a, rl, qf, qn, hr, hf, glue]
    t := mkApp4 (mkConst ``IxCC.Src.Term.app) t a m rl
  return (← mkExpectedTypeHint hf (← mkEv ls ρ t q), q)

/-- A saturated constructor. -/
def synthCtor (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e t : Expr) : TM (Expr × Expr) := do
  let P ← cP
  let cE := head.getArg! 0
  let hc ← fact "ctor" c
  let hcTy ← inferType hc
  let fa := hcTy.getAppArgs
  let (indE, cidxE, npE, nfE) := (fa[2]!, fa[3]!, fa[4]!, fa[5]!)
  let some np := npE.nat? | failC "meta" "constructor parameters"
  let some nf := nfE.nat? | failC "meta" "constructor fields"
  unless args.size == np + nf do failC "ctor" m!"an unsaturated constructor in {e}"
  let li := lsInst ls (head.getArg! 1)
  let resQ := mkApp (← r.relOf (← inferType e)) e
  let headE := mkApp (mkConst ``IxCC.Src.Head.ctor) cE
  if np + nf == 0 then
    let h := apC ``IxCC.Translate.EvC.ctor0 #[P, li, cE, indE, cidxE, hc]
    let q0 := mkApp3 (mkConst ``IxCC.Translate.ConR) cE npE (← mkListLit predTy [])
    let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, q0, h]
    return (← mkExpectedTypeHint hf (← mkEv ls ρ t resQ), resQ)
  let total ← mkNatAdd npE nfE
  let hpos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, total])
  let h0 := apC ``IxCC.Translate.EvC.ctor_pap #[P, li, cE, indE, cidxE, npE, nfE, hc, hpos]
  let papOf (Ss : Array Expr) : TM Expr := do
    return mkApp3 (mkConst ``IxCC.Translate.PapR) headE li (← mkListLit slotPredTy Ss.toList)
  let mut hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, ← papOf #[], h0]
  let mut tcur := head
  let mut Ss : Array Expr := #[]
  let mut qs : Array Expr := #[]
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let (irr, hr) ← irrAt ls rl
    let last := i + 1 == args.size
    let isField := i ≥ np
    let SsE ← mkListLit slotPredTy Ss.toList
    let qf ← papOf Ss
    -- the argument's value predicate
    let (ha?, qa) ← do
      if irr then pure (none, rAny)
      else if isField && srcIsLam a
          && unreadField (e.getAppFn.constName?.getD .anonymous) (i - np) then
        -- a field nothing reads: its value is a closure, and nothing is asked of it
        pure (some (apC ``IxCC.Translate.Ev.lam
          #[P, ls, ρ, a.getArg! 0, a.getArg! 1, a.getArg! 2, rAny, mkConst ``True.intro]), rAny)
      else
        let (ha, qa) ← r.synth ρ ls a largs[i]!
        pure (some ha, qa)
    let S := if isField then mkApp2 (mkConst ``IxCC.Translate.SlotQ) P qa else constTrue
    if isField then qs := qs.push qa
    let qsE ← mkListLit predTy qs.toList
    let qn ← if last then pure (mkApp3 (mkConst ``IxCC.Translate.ConR) cE npE qsE)
      else papOf (Ss.push S)
    let lenProp ← do
      let lhs ← mkNatAdd (lengthOf slotPredTy SsE) (mkNatLit 1)
      if last then mkEq lhs total else mkAppM ``LT.lt #[lhs, total]
    let hlen ← mkDecideProof lenProp
    let step (fv hfv slot hs : Expr) : TM Expr := do
      if last then
        let hSs ← reflOf (← mkListLit slotPredTy (Ss.push S).toList)
        return apC ``IxCC.Translate.PapR.fire_ctor
          #[P, cE, indE, cidxE, npE, nfE, hc, li, SsE, fv, S, slot, qsE, hfv, hs, hlen, hSs]
      else
        return apC ``IxCC.Translate.PapR.step_ctor
          #[P, cE, indE, cidxE, npE, nfE, hc, li, SsE, fv, S, slot, hfv, hs, hlen]
    match ha? with
    | none =>
      let iv := irrVal a ρ ls
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          let hs := if isField then apC ``IxCC.Translate.SlotQ.any #[P, iv]
            else mkConst ``True.intro
          mkLambdaFVars #[fv, hfv] (← step fv hfv (slotVal iv) hs)
      hf := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, tcur, a, m, rl, qf, qn, hr, hf, glue]
    | some ha =>
      if (← isByName m) then failC "ctor" m!"a by-name constructor argument in {e}"
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := if isField then apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
            else mkConst ``True.intro
          mkLambdaFVars #[fv, hfv, av, hav] (← step fv hfv (slotVal av) hs)
      hf := apC ``IxCC.Translate.Ev.app_strict
        #[P, ls, ρ, tcur, a, rl, qf, qa, qn, hr, hf, ha, glue]
    tcur := mkApp4 (mkConst ``IxCC.Src.Term.app) tcur a m rl
    Ss := Ss.push S
  return (← mkExpectedTypeHint hf (← mkEv ls ρ t resQ), resQ)

/-- `Quot.mk`: the constructor value of the representative. -/
def synthQuot (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e t : Expr) : TM (Expr × Expr) := do
  let P ← cP
  let cE := head.getArg! 0
  let hc ← fact "quotMk" c
  unless args.size == 3 do failC "quot" m!"an unsaturated Quot.mk in {e}"
  let us := e.getAppFn.constLevels!
  let li := lsInst ls (head.getArg! 1)
  let R ← relOfTyArg r largs[0]!
  let qa := mkApp R largs[2]!
  let resQ := mkApp (mkApp3 (mkConst ``IxCC.Translate.QuotR us) largs[0]! largs[1]! R) e
  let headE := mkApp (mkConst ``IxCC.Src.Head.quotMk) cE
  let papOf (Ss : Array Expr) : TM Expr := do
    return mkApp3 (mkConst ``IxCC.Translate.PapR) headE li (← mkListLit slotPredTy Ss.toList)
  let h0 := apC ``IxCC.Translate.EvC.quot_pap #[P, li, cE, hc]
  let mut hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, ← papOf #[], h0]
  let mut tcur := head
  let mut Ss : Array Expr := #[]
  for i in [0:2] do
    let (a, m, rl) := args[i]!
    let SsE ← mkListLit slotPredTy Ss.toList
    let qf ← papOf Ss
    let hlen ← mkDecideProof (← mkAppM ``LT.lt
      #[← mkNatAdd (lengthOf slotPredTy SsE) (mkNatLit 1), mkNatLit 3])
    hf ← anyArg r ρ ls tcur a m rl largs[i]! qf (← papOf (Ss.push constTrue)) hf
      fun fv hfv slot => apC ``IxCC.Translate.PapR.step_quot
        #[P, cE, li, SsE, fv, constTrue, slot, hfv, mkConst ``True.intro, hlen]
    tcur := mkApp4 (mkConst ``IxCC.Src.Term.app) tcur a m rl
    Ss := Ss.push constTrue
  let (a, m, rl) := args[2]!
  let (irr, hr) ← irrAt ls rl
  if irr then failC "quot" m!"an erased representative in {e}"
  if (← isByName m) then failC "quot" m!"a by-name representative in {e}"
  let ha ← checkArg r ρ ls a largs[2]! qa
  let qf ← papOf Ss
  let glue ← withLocalDeclD `fv valueTy fun fv =>
    withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
    withLocalDeclD `av valueTy fun av =>
    withLocalDeclD `hav (mkApp qa av) fun hav => do
      let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
      mkLambdaFVars #[fv, hfv, av, hav] (mkAppN (mkConst ``IxCC.Translate.PapR.fire_quotR us)
        #[P, largs[0]!, largs[1]!, R, largs[2]!, cE, li, fv, constTrue, constTrue, slotVal av,
          hfv, hs])
  hf := apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, tcur, a, rl, qf, qa, resQ, hr, hf, ha, glue]
  return (← mkExpectedTypeHint hf (← mkEv ls ρ t resQ), resQ)

/-- Unfold a generated relation applied to a constructor value: `ConR c np qs`. -/
def reduceRel (relApp : Expr) : TM Expr := do
  let some u ← unfoldDefinition? relApp
    | failC "cases" m!"the relation {relApp} does not unfold"
  let v ← whnfCore u
  unless v.isAppOfArity ``IxCC.Translate.ConR 3 do
    failC "cases" m!"the relation {relApp} is not a constructor relation: {v}"
  return v

/-- In a case of the Lean major: the rule index, the number of fields, the field predicates,
the Lean fields, and the proof that the major's slot selects the rule. -/
def majorSel (ctorName : Name) (indE npE : Expr) (np : Nat) (majNow : Expr) (hm : FVarId) :
    TM (Expr × Nat × Expr × Array Expr × Expr) := do
  let ctx ← read
  let P := ctx.P
  let hmTy ← inferType (mkFVar hm)
  let smaj := hmTy.getArg! 2
  let hn := mkApp3 (mkConst ``IxCC.Translate.Facts.nat) (mkConst (ctx.ns ++ `manifest)) P ctx.H
  if ctorName == ``Nat.zero then
    return (mkNatLit 0, 0, ← mkListLit predTy [], #[],
      apC ``IxCC.Translate.MajorSel.nat_zero #[P, indE, npE, smaj, hn, mkFVar hm])
  if ctorName == ``Nat.succ then
    let m ← do
      if majNow.isAppOfArity ``Nat.succ 1 then pure majNow.appArg!
      else if majNow.isAppOfArity ``HAdd.hAdd 6 then pure (majNow.getArg! 4)
      else failC "nat" m!"unexpected successor form {majNow}"
    let qm := mkApp (mkConst ``IxCC.Translate.RNat) m
    return (mkNatLit 1, 1, ← mkListLit predTy [qm], #[m],
      apC ``IxCC.Translate.MajorSel.nat_succ #[P, indE, npE, smaj, m, hn, mkFVar hm])
  let cj ← cidOf ctorName
  let hctor ← fact "ctor" cj
  let ca := (← inferType hctor).getAppArgs
  let (cjE, jE, nfE) := (ca[1]!, ca[3]!, ca[5]!)
  let some nf := nfE.nat? | failC "meta" "constructor fields"
  let fields := majNow.getAppArgs.extract np (np + nf)
  let conR ← reduceRel (hmTy.getArg! 1)
  let qs := conR.getArg! 2
  return (jE, nf, qs, fields,
    apC ``IxCC.Translate.MajorSel.of_ctor #[P, indE, npE, cjE, jE, nfE, qs, smaj, hctor, mkFVar hm])

/-- Close a goal whose context holds a proposition and its negation. -/
def closeByContra (g : MVarId) : TM Bool := timed "excluded-case check" <| g.withContext do
  let mut negs : Array (Expr × Expr) := #[]
  let mut props : Array (Expr × Expr) := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    if decl.isLet then continue
    let ty ← zetaLocals (← instantiateMVars decl.type)
    if ty.isAppOfArity ``Not 1 then negs := negs.push (decl.toExpr, ty.getArg! 0)
    else if !ty.isForall && !ty.isAppOf ``IxCC.Translate.SlotQ then
      if (← isProp ty) then props := props.push (decl.toExpr, ty)
  for (hn, p) in negs do
    for (hp, ty) in props do
      if ty.getAppFn == p.getAppFn then
        -- reducibly: at default transparency the unifier unfolds two different recursive
        -- functions to compare their applications
        if (← withNewMCtxDepth (withReducible (isDefEq ty p))) then
          g.assign (← mkFalseElim (← g.getType) (mkApp hn hp))
          return true
  -- one term given two constructors by two equations (a matcher's alternative against the case)
  let mut eqs : Array (Expr × Expr × Expr) := #[]
  for (h, ty) in props do
    if let some (_, a, b) := ty.eq? then eqs := eqs.push (h, a, b)
  let isCtorApp (e : Expr) : MetaM Bool := do
    match e.getAppFn with
    | .const n _ => return ((← getEnv).find? n matches some (.ctorInfo _))
    | _ => return false
  for i in [0:eqs.size] do
    for j in [i + 1:eqs.size] do
      let (h1, a1, b1) := eqs[i]!
      let (h2, a2, b2) := eqs[j]!
      for (t1, c1, s1) in [(a1, b1, false), (b1, a1, true)] do
        for (t2, c2, s2) in [(a2, b2, false), (b2, a2, true)] do
          if c1.getAppFn != c2.getAppFn && (← isCtorApp c1) && (← isCtorApp c2) then
            if t1.getAppFn == t2.getAppFn && (← withNewMCtxDepth (withReducible (isDefEq t1 t2))) then
              -- c1 = t1 and t2 = c2
              let p1 ← mkExpectedTypeHint (← if s1 then pure h1 else mkEqSymm h1) (← mkEq c1 t1)
              let p2 ← mkExpectedTypeHint (← if s2 then mkEqSymm h2 else pure h2) (← mkEq t2 c2)
              let hc ← mkEqTrans p1 p2
              g.assign (← mkNoConfusion (← g.getType) hc)
              return true
  -- a hypothesis that excludes a pattern: `∀ ys, a = b → False`, at an instance that holds
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ty.isForall do continue
    let s ← (saveState : MetaM Meta.SavedState)
    let (ms, _, concl) ← forallMetaTelescope ty
    let mut done := false
    if concl.isConstOf ``False && ms.size > 0 then
      let hp := ms[ms.size - 1]!
      let pty ← instantiateMVars (← inferType hp)
      if let some (_, a, b) := pty.eq? then
        let eqOk ← do
          if (← withReducibleAndInstances (isDefEq a b)) then pure true
          else if (← isSimpleExpr 32 a) && (← isSimpleExpr 32 b) then isDefEq a b
          else pure false
        if eqOk then
          if (← isDefEq hp (← mkEqRefl a)) then
            let prf ← instantiateMVars (mkAppN decl.toExpr ms)
            unless prf.hasExprMVar do
              g.assign (← mkFalseElim (← g.getType) prf)
              done := true
    if done then return true
    s.restore
  return false

/-- A saturated `casesOn`: evaluate the major, split on the Lean major, and in each case run the
selected minor; `extraL` are further arguments the value is applied to (their predicates in
`extraQ`), which the minors then take with the fields. -/
def synthCases (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e _t : Expr)
    (extraL extraQ : Array Expr) : TM (Expr × Expr) := do
  let P ← cP
  -- the predicate of the value: its relation, or, where it is applied to further arguments, a
  -- function at them
  let mkQ (e0 : Expr) (xL xQ : Array Expr) : TM Expr := do
    if xL.isEmpty then return mkApp (← r.relOf (← inferType e0)) e0
    let eF := mkAppN e0 xL
    let qRes := mkApp (← r.relOf (← inferType eF)) eF
    return mkApp3 (mkConst ``IxCC.Translate.FunQ) P (← mkListLit predTy xQ.toList) qRes
  let cE := head.getArg! 0
  let hc ← fact "case" c
  let fa := (← inferType hc).getAppArgs
  let (rE, indE, npE, nminE, niE) := (fa[2]!, fa[3]!, fa[4]!, fa[5]!, fa[6]!)
  let some np := npE.nat? | failC "meta" "cases parameters"
  let some nmin := nminE.nat? | failC "meta" "cases minors"
  let some ni := niE.nat? | failC "meta" "cases indices"
  let majIdx := np + 1 + ni
  unless args.size == majIdx + 1 + nmin && nmin > 0 do
    failC "cases" m!"an unsaturated or empty casesOn in {e}"
  let li := lsInst ls (head.getArg! 1)
  let q ← mkQ e extraL extraQ
  let headE := mkApp (mkConst ``IxCC.Src.Head.cases) cE
  let papOf (Ss : Array Expr) : TM Expr := do
    return mkApp3 (mkConst ``IxCC.Translate.PapR) headE li (← mkListLit slotPredTy Ss.toList)
  let total ← mkNatAdd (← mkNatAdd (← mkNatAdd (← mkNatAdd npE (mkNatLit 1)) niE) (mkNatLit 1))
    nminE
  let h0 := apC ``IxCC.Translate.EvC.cases_pap #[P, li, cE, rE, indE, npE, nminE, niE, hc]
  let mut hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, ← papOf #[], h0]
  let mut tcur := head
  let mut Ss : Array Expr := #[]
  let mut selGoal? : Option MVarId := none
  let mut qMaj := rAny
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let (irr, hr) ← irrAt ls rl
    let last := i + 1 == args.size
    let SsE ← mkListLit slotPredTy Ss.toList
    let qf ← papOf Ss
    let lenProp ← do
      let lhs ← mkNatAdd (lengthOf slotPredTy SsE) (mkNatLit 1)
      if last then mkEq lhs total else mkAppM ``LT.lt #[lhs, total]
    let hlen ← mkDecideProof lenProp
    let stepArgs (fv S slot hfv hs : Expr) : Array Expr :=
      #[P, cE, rE, indE, npE, nminE, niE, hc, li, SsE, fv, S, slot, hfv, hs, hlen]
    if i < majIdx then
      hf ← anyArg r ρ ls tcur a m rl largs[i]! qf (← papOf (Ss.push constTrue)) hf
        fun fv hfv slot => apC ``IxCC.Translate.PapR.step_cases
          (stepArgs fv constTrue slot hfv (mkConst ``True.intro))
      Ss := Ss.push constTrue
    else if i == majIdx then
      if irr then failC "cases" m!"an irrelevant major in {e}"
      let (ha, qa) ← r.synth ρ ls a largs[i]!
      qMaj := qa
      let S := mkApp2 (mkConst ``IxCC.Translate.SlotQ) P qa
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          mkLambdaFVars #[fv, hfv, av, hav] (apC ``IxCC.Translate.PapR.step_cases
            (stepArgs fv S (slotVal av) hfv hs))
      hf := apC ``IxCC.Translate.Ev.app_strict
        #[P, ls, ρ, tcur, a, rl, qf, qa, ← papOf (Ss.push S), hr, hf, ha, glue]
      Ss := Ss.push S
    else
      if irr then failC "cases" m!"an irrelevant minor in {e}"
      unless (← isByName m) do failC "cases" m!"a strict minor in {e}"
      let slot := slotName a ρ ls
      let S ← withLocalDeclD `s slotTy fun s => do mkLambdaFVars #[s] (← mkEq s slot)
      let hs ← reflOf slot
      if last then
        -- The type of the selection premise, read off the lemma.
        let selTy ← withLocalDeclD `fv valueTy fun fv =>
          withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
            let papp := apC ``IxCC.Translate.PapR.fire_cases
              #[P, cE, rE, indE, npE, nminE, niE, hc, li, SsE, fv, S, slot, q, hfv, hs, hlen]
            let ty ← whnf (← inferType papp)
            unless ty.isForall do failC "meta" "selection premise"
            let d := ty.bindingDomain!
            if d.containsFVar fv.fvarId! then failC "meta" "selection premise depends on fv"
            return d
        let sel ← mkFreshExprSyntheticOpaqueMVar selTy
        selGoal? := some sel.mvarId!
        let glue ← withLocalDeclD `fv valueTy fun fv =>
          withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
            mkLambdaFVars #[fv, hfv] (apC ``IxCC.Translate.PapR.fire_cases
              #[P, cE, rE, indE, npE, nminE, niE, hc, li, SsE, fv, S, slot, q, hfv, hs, hlen, sel])
        hf := apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, tcur, a, rl, qf, q, hr, hf, glue]
      else
        let glue ← withLocalDeclD `fv valueTy fun fv =>
          withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
            mkLambdaFVars #[fv, hfv] (apC ``IxCC.Translate.PapR.step_cases
              (stepArgs fv S slot hfv hs))
        hf := apC ``IxCC.Translate.Ev.app_byName
          #[P, ls, ρ, tcur, a, rl, qf, ← papOf (Ss.push S), hr, hf, glue]
      Ss := Ss.push S
    tcur := mkApp4 (mkConst ``IxCC.Src.Term.app) tcur a m rl
  let some selGoal := selGoal? | failC "meta" "no selection goal"
  -- The selection: for every slot list, the constructor and its minor.
  let fn := e.getAppFn
  let xM := largs[majIdx]!
  let Tm ← inferType xM
  let Rmaj ← r.relOf Tm
  let nx := extraL.size
  let (_, g) ← selGoal.intro `ixargs
  let (_, g) ← g.intro `ixhargs
  let ctorMaj? ← if (← isModeTy Tm) then isConstructorApp? xM else pure none
  let mut caseGoals : Array (MVarId × FVarId × Name × Nat) := #[]
  -- A case's goal carries the Lean application with its extra arguments, and their predicates,
  -- so that both follow the case's substitutions.
  let wrap (eFull : Expr) (xQ : Array Expr) (concl : Expr) : TM Expr := do
    mkEvL eFull (← mkEvL (← mkListLit predTy xQ.toList) concl)
  let (concl, hm0, smaj) ← g.withContext do
    let argsE ← findLocalByUserName `ixargs
    let hargsE ← findLocalByUserName `ixhargs
    let SsFull := (← inferType hargsE).getArg! 0
    let concl ← instantiateMVars (← g.getType)
    let Smaj := mkApp2 (mkConst ``IxCC.Translate.SlotQ) P qMaj
    let hm0 := apC ``IxCC.Translate.SlotsR.get
      #[Smaj, SsFull, argsE, mkNatLit majIdx, hargsE, ← reflOf (mkSome slotPredTy Smaj)]
    let smaj := (← whnfCore (← inferType hm0)).getArg! 2
    return (concl, hm0, smaj)
  if let some cv := ctorMaj? then
    -- a major that is a constructor already (the mode): its case only
    let gd ← g.withContext do
      let hmTy ← mkSlotQ (mkApp Rmaj xM) smaj
      let gd ← mkFreshExprSyntheticOpaqueMVar
        (mkForall `ixhm .default hmTy (← wrap (mkAppN e extraL) extraQ concl))
      g.assign (mkApp gd hm0)
      return gd.mvarId!
    let (hm, gj) ← gd.intro `ixhm
    caseGoals := caseGoals.push (gj, hm, cv.name, cv.cidx)
  else
    let splitMVar ← g.withContext do
      let splitTy ← withLocalDeclD `ixx Tm fun x' => do
        withLocalDeclD `ixhe (← mkEq xM x') fun heV => do
        -- an extra argument whose type depends on the major (the proof of `match h : x with`)
        -- is carried along the equation of the major
        let eSp' := mkAppN fn (largs.set! majIdx x')
        let mut cur := eSp'
        let mut xL' : Array Expr := #[]
        for a in extraL do
          let fty ← whnf (← inferType cur)
          unless fty.isForall do failC "cases" m!"more arguments than {e} takes"
          let D' := fty.bindingDomain!
          let a' ← if (← isDefEq D' (← inferType a)) then pure a else do
            mkEqNDRec (← mkLambdaFVars #[x'] D') a heV
          xL' := xL'.push a'
          cur := mkApp cur a'
        let q' ← mkQ eSp' xL' extraQ
        let concl' := concl.replace fun s => if s == q then some q' else none
        let hm ← mkSlotQ (mkApp Rmaj x') smaj
        mkForallFVars #[x', heV] (mkForall `ixhm .default hm (← wrap cur extraQ concl'))
      let splitMVar ← mkFreshExprSyntheticOpaqueMVar splitTy
      g.assign (mkApp3 splitMVar xM (← reflOf xM) hm0)
      return splitMVar.mvarId!
    let (x', gs) ← splitMVar.intro `ixx
    let subgoals ← gs.cases x'
    for j in [0:subgoals.size] do
      let some sg := subgoals[j]? | continue
      let (he, gj) ← sg.mvarId.intro `ixhe
      -- Lean 4.37 compiles literal patterns through `dite` and `Bool.casesOn`.
      -- Recover the positive branch's equality for `provePre`, including when the
      -- literal occurs inside a constructor. Use the original decision instance.
      let gj ← gj.withContext do
        let some (_, d, b) := (← instantiateMVars (← he.getType)).eq? | return gj
        unless d.isAppOfArity ``Decidable.decide 2 && b.isConstOf ``Bool.true do return gj
        let p := d.getArg! 0
        unless p.isAppOfArity ``Eq 3 do return gj
        let hp := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (mkFVar he)
        let (_, gj') ← (← gj.assert `ixdec p hp).intro1P
        return gj'
      let some gj ← processEq gj he | continue
      let (hm, gj) ← gj.intro `ixhm
      let some ctorName := sg.ctorName | failC "meta" "no constructor name"
      caseGoals := caseGoals.push (gj, hm, ctorName, j)
  for (gj, hm, ctorName, j) in caseGoals do
    gj.withContext do
      traceLine s!"case {ctorName} of {e.getAppFn}"
      -- a case the context excludes (the condition of an `if` against its hypothesis)
      if (← closeByContra gj) then return ()
      let (eFullNow, inner0) ← parseEvL gj
      unless inner0.isAppOfArity ``IxCC.Translate.EvL 3 do failC "meta" "case goal shape"
      let xQNow ← listElems (inner0.getArg! 1)
      let allNow := eFullNow.getAppArgs
      let largsNow := allNow.extract 0 largs.size
      let xLNow ← (allNow.extract largs.size allNow.size).mapM fun a => do
        if a.isAppOf ``Eq.ndrec || a.isAppOf ``Eq.rec then whnf a else pure a
      let eNow := mkAppN eFullNow.getAppFn largsNow
      let argsE ← findLocalByUserName `ixargs
      let hargsE ← findLocalByUserName `ixhargs
      let SsFull := (← inferType hargsE).getArg! 0
      let majNow := largsNow[majIdx]!
      let (jE, nf, qs, fields, hsel) ← majorSel ctorName indE npE np majNow hm
      let qNow ← mkQ eNow xLNow xQNow
      let qRes := if nx == 0 then qNow else qNow.getArg! 2
      let (aj, _, _) := args[majIdx + 1 + j]!
      let slotj := slotName aj ρ ls
      let Sj ← withLocalDeclD `s slotTy fun s => do mkLambdaFVars #[s] (← mkEq s slotj)
      let hslot := apC ``IxCC.Translate.SlotsR.get
        #[Sj, SsFull, argsE, mkNatLit (majIdx + 1 + j), hargsE, ← reflOf (mkSome slotPredTy Sj)]
      let hslotTy ← inferType hslot
      let sArg := if hslotTy.isAppOfArity ``Eq 3 then hslotTy.getArg! 1 else hslotTy.appArg!
      let minorNow := largsNow[majIdx + 1 + j]!
      let qsArr ← listElems qs
      let qsX ← mkListLit predTy (qsArr ++ xQNow).toList
      let fieldsX := fields ++ xLNow
      match peelSrcLamsN aj (nf + nx) with
      | some inner =>
        let bodyL := (mkAppN minorNow fieldsX).headBeta
        let bodyTy ← mkEvL bodyL (mkApp6 (mkConst ``IxCC.Translate.BodyOK) P ls qRes inner qsX ρ)
        let gb ← mkFreshExprSyntheticOpaqueMVar bodyTy
        let hp ← reflOf (mkSome termTy inner)
        let hmin := apC ``IxCC.Translate.SlotQ.of_body
          #[P, ls, ρ, aj, inner, qsX, qRes, sArg, hslot, hp, gb]
        let choice := apC ``IxCC.Translate.cases_choice
          #[P, indE, npE, niE, qNow, argsE, jE, qs, hsel, hmin]
        gj.assign choice
        let gb' ← introBody 4096 gb.mvarId!
        r.check gb'
      | none =>
       match (if nx > 0 then peelSrcLamsN aj nf else none) with
       | some inner =>
        -- a λ over the fields whose body is a function: the body at the extra arguments
        let bodyL := (mkAppN minorNow fields).headBeta
        let bodyTy ← mkEvL bodyL (mkApp6 (mkConst ``IxCC.Translate.BodyOK) P ls qNow inner qs ρ)
        let gb ← mkFreshExprSyntheticOpaqueMVar bodyTy
        let hp ← reflOf (mkSome termTy inner)
        let hmin := apC ``IxCC.Translate.SlotQ.of_body
          #[P, ls, ρ, aj, inner, qs, qNow, sArg, hslot, hp, gb]
        let choice := apC ``IxCC.Translate.cases_choice
          #[P, indE, npE, niE, qNow, argsE, jE, qs, hsel, hmin]
        gj.assign choice
        let gb' ← introBody 4096 gb.mvarId!
        gb'.withContext do
          let (eB, lsB, ρB, tB, _) ← parseEvGoal gb'
          let (h, _) ← r.pw ρB lsB tB eB xLNow xQNow
          gb'.assign h
       | none =>
        -- a minor that is not a λ over all of them: a function value, used at the fields and
        -- the extra arguments
        let (hmn, qm) ← r.synth ρ ls aj minorNow
        let target := mkApp3 (mkConst ``IxCC.Translate.FunQ) P qsX qRes
        let conv ← withLocalDeclD `fv valueTy fun fv =>
          withLocalDeclD `hfv (mkApp qm fv).headBeta fun hfv => do
            mkLambdaFVars #[fv, hfv]
              (← funQOfArrow r fieldsX (qsArr ++ xQNow) qRes (nf + nx) 0 fv hfv)
        let hev := apC ``IxCC.Translate.Ev.mono #[P, ls, ρ, aj, qm, target, hmn, conv]
        let hmin := apC ``IxCC.Translate.SlotQ.of_ev_at
          #[P, ls, ρ, aj, target, sArg, hslot, hev]
        let choice := apC ``IxCC.Translate.cases_choice
          #[P, indE, npE, niE, qNow, argsE, jE, qs, hsel, hmin]
        gj.assign choice
  return (hf, q)

/-- A saturated recursor applied directly, at a constructor without recursive fields: evaluate
the major, split on the Lean major, run the rule's body, which applies the selected minor to the
fields. -/
def synthRec (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat) (lvls : List Level)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e : Expr) : TM (Expr × Expr) := do
  let ctx ← read
  let P := ctx.P
  let cE := head.getArg! 0
  let hc ← fact "rec" c
  let fa := (← inferType hc).getAppArgs
  let (indE, npE, nmotE, nminE, niE, rulesE) := (fa[2]!, fa[3]!, fa[4]!, fa[5]!, fa[6]!, fa[7]!)
  let some np := npE.nat? | failC "meta" "recursor parameters"
  let some nmot := nmotE.nat? | failC "meta" "recursor motives"
  let some nmin := nminE.nat? | failC "meta" "recursor minors"
  let some ni := niE.nat? | failC "meta" "recursor indices"
  let pre := np + nmot + nmin
  let majIdx := pre + ni
  unless args.size == majIdx + 1 do failC "rec" m!"an unsaturated recursor in {e}"
  let lsC := toExpr (← levelNats `recursor lvls)
  let q := mkApp (← r.relOf (← inferType e)) e
  let headE := mkApp (mkConst ``IxCC.Src.Head.recr) cE
  let papOf (Ss : Array Expr) : TM Expr := do
    return mkApp3 (mkConst ``IxCC.Translate.PapR) headE lsC (← mkListLit slotPredTy Ss.toList)
  let total ← mkNatAdd (← mkNatAdd (← mkNatAdd (← mkNatAdd npE nmotE) nminE) niE) (mkNatLit 1)
  let recArgs : Array Expr := #[P, cE, indE, npE, nmotE, nminE, niE, rulesE, hc]
  let h0 := apC ``IxCC.Translate.EvC.rec_pap #[P, lsC, cE, indE, npE, nmotE, nminE, niE, rulesE, hc]
  let mut hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, ← papOf #[], h0]
  let mut tcur := head
  let mut Ss : Array Expr := #[]
  let mut slotsE : Array Expr := #[]
  let mut selGoal? : Option MVarId := none
  let mut qMaj := rAny
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let (irr, hr) ← irrAt ls rl
    let last := i == majIdx
    let SsE ← mkListLit slotPredTy Ss.toList
    let qf ← papOf Ss
    let lenProp ← do
      let lhs ← mkNatAdd (lengthOf slotPredTy SsE) (mkNatLit 1)
      if last then mkEq lhs total else mkAppM ``LT.lt #[lhs, total]
    let hlen ← mkDecideProof lenProp
    if last then
      if irr then failC "rec" m!"an irrelevant major in {e}"
      let (ha, qa) ← r.synth ρ ls a largs[i]!
      qMaj := qa
      let S := mkApp2 (mkConst ``IxCC.Translate.SlotQ) P qa
      let selTy ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          let papp := apC ``IxCC.Translate.PapR.fire_rec
            (recArgs ++ #[lsC, SsE, fv, S, slotVal av, q, hfv, hs, hlen])
          let ty ← whnf (← inferType papp)
          unless ty.isForall do failC "meta" "recursor premise"
          let d := ty.bindingDomain!
          if d.containsFVar fv.fvarId! || d.containsFVar av.fvarId! then
            failC "meta" "recursor premise depends on a value"
          return d
      let sel ← mkFreshExprSyntheticOpaqueMVar selTy
      selGoal? := some sel.mvarId!
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv =>
        withLocalDeclD `av valueTy fun av =>
        withLocalDeclD `hav (mkApp qa av) fun hav => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qa, av, hav]
          mkLambdaFVars #[fv, hfv, av, hav] (apC ``IxCC.Translate.PapR.fire_rec
            (recArgs ++ #[lsC, SsE, fv, S, slotVal av, q, hfv, hs, hlen, sel]))
      hf := apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, tcur, a, rl, qf, qa, q, hr, hf, ha, glue]
      Ss := Ss.push S
    else if i ≥ np + nmot && i < pre then
      if irr then failC "rec" m!"an irrelevant minor in {e}"
      unless (← isByName m) do failC "rec" m!"a strict minor in {e}"
      let slot := slotName a ρ ls
      let S ← withLocalDeclD `s slotTy fun s => do mkLambdaFVars #[s] (← mkEq s slot)
      let hs ← reflOf slot
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          mkLambdaFVars #[fv, hfv] (apC ``IxCC.Translate.PapR.step_rec
            (recArgs ++ #[lsC, SsE, fv, S, slot, hfv, hs, hlen]))
      hf := apC ``IxCC.Translate.Ev.app_byName
        #[P, ls, ρ, tcur, a, rl, qf, ← papOf (Ss.push S), hr, hf, glue]
      Ss := Ss.push S
      slotsE := slotsE.push slot
    else
      hf ← anyArg r ρ ls tcur a m rl largs[i]! qf (← papOf (Ss.push constTrue)) hf
        fun fv hfv slot => apC ``IxCC.Translate.PapR.step_rec
          (recArgs ++ #[lsC, SsE, fv, constTrue, slot, hfv, mkConst ``True.intro, hlen])
      Ss := Ss.push constTrue
      slotsE := slotsE.push (mkConst ``True)
    tcur := mkApp4 (mkConst ``IxCC.Src.Term.app) tcur a m rl
  let some selGoal := selGoal? | failC "meta" "no recursor goal"
  -- Introduce every slot; a minor's slot is its thunk.
  let mut g := selGoal
  let mut slotExprs : Array Expr := #[]
  let mut majHyp : Option FVarId := none
  for i in [0:args.size] do
    let ty ← whnf (← instantiateMVars (← g.getType))
    unless ty.isForall do failC "meta" m!"recursor premise shape {ty}"
    g ← g.replaceTargetDefEq ty
    let (s, g1) ← g.intro `ixs
    let (hS, g2) ← g1.intro `ixhS
    g := g2
    if i ≥ np + nmot && i < pre then
      match ← processEq g hS with
      | some g' => g := g'
      | none => failC "meta" "a minor's slot equation closed the goal"
      slotExprs := slotExprs.push slotsE[i]!
    else
      slotExprs := slotExprs.push (mkFVar s)
      if i == majIdx then majHyp := some hS
  let some majH := majHyp | failC "meta" "no major hypothesis"
  let tyF ← whnf (← instantiateMVars (← g.getType))
  g ← g.replaceTargetDefEq tyF
  let argsE ← mkListLit slotTy slotExprs.toList
  let fn := e.getAppFn
  let xM := largs[majIdx]!
  let Tm ← inferType xM
  let Rmaj ← r.relOf Tm
  let sMaj := slotExprs[majIdx]!
  let splitGoal ← g.withContext do
    let concl ← instantiateMVars (← g.getType)
    let splitTy ← withLocalDeclD `ixx Tm fun x' => do
      let e' := mkAppN fn (largs.set! majIdx x')
      let q' := mkApp (← r.relOf (← inferType e')) e'
      let concl' := concl.replace fun sub => if sub == q then some q' else none
      let he ← mkEq xM x'
      let hm ← mkSlotQ (mkApp Rmaj x') sMaj
      mkForallFVars #[x'] (mkForall `ixhe .default he (mkForall `ixhm .default hm
        (← mkEvL e' concl')))
    let splitMVar ← mkFreshExprSyntheticOpaqueMVar splitTy
    g.assign (mkApp3 splitMVar xM (← reflOf xM) (mkFVar majH))
    return splitMVar.mvarId!
  let (x', gs) ← splitGoal.intro `ixx
  let subgoals ← gs.cases x'
  let some (.defnInfo rulesInfo) := (← getEnv).find? rulesE.constName!
    | failC "meta" "no rules of the recursor"
  let rules ← listElems rulesInfo.value
  for j in [0:subgoals.size] do
    let some sg := subgoals[j]? | continue
    let (he, gj) ← sg.mvarId.intro `ixhe
    let some gj ← processEq gj he | continue
    let (hm, gj) ← gj.intro `ixhm
    gj.withContext do
      let (eNow, _) ← parseEvL gj
      let some ctorName := sg.ctorName | failC "meta" "no constructor name"
      let largsNow := eNow.getAppArgs
      let majNow := largsNow[majIdx]!
      let (jE, nf, qs, fields, hsel) ← majorSel ctorName indE npE np majNow hm
      let qNow := mkApp (← r.relOf (← inferType eNow)) eNow
      let some rule := rules[j]? | failC "meta" "no rule"
      let rhs := rule.getArg! 2
      let some ruleBody := peelSrcLamsN rhs (pre + nf) | failC "rec" "the rule is not a λ"
      let (ruleHead, ruleArgs) := srcSpine ruleBody
      unless ruleArgs.size ≥ nf do failC "rec" m!"the rule of {ctorName} applies too few fields"
      let nih := ruleArgs.size - nf
      if nih > 0 && ni > 0 then
        failC "rec" m!"a raw recursor of an indexed family at the recursive constructor {ctorName}"
      let some k := srcVar? ruleHead | failC "rec" "the rule does not apply a minor"
      -- the Lean induction hypotheses: the recursor at the recursive fields, in order
      let indName := (← getConstInfoCtor ctorName).induct
      let mut ihs : Array Expr := #[]
      if nih > 0 then
        let majTy ← inferType majNow
        for f in fields do
          let fTy ← inferType f
          if (← whnf fTy).getAppFn.isConstOf indName && (← isDefEq fTy majTy) then
            ihs := ihs.push (mkAppN fn (largsNow.set! majIdx f))
      unless ihs.size == nih do
        failC "rec" m!"a nested or reflexive recursive field of {ctorName}"
      -- the minor takes the fields by value predicates; an induction hypothesis is not constrained
      let kinds : Array SArg :=
        (← listElems qs).map (fun q => SArg.val q) ++ Array.replicate nih SArg.any
      let preds := kinds.map fun kd => sPred P ρ ls (mkConst ``True) kd
      let SsE ← mkListLit slotPredTy preds.toList
      -- the selected minor
      let (aj, _, _) := args[np + nmot + j]!
      let slotj := slotName aj ρ ls
      let some inner := peelSrcLamsN aj (nf + nih)
        | failC "minor" m!"a minor of {e} is not a λ over its {nf} fields"
      let minorNow := largsNow[np + nmot + j]!
      let bodyL := (mkAppN minorNow (fields ++ ihs)).headBeta
      let gb ← mkFreshExprSyntheticOpaqueMVar
        (← mkEvL bodyL (mkApp6 (mkConst ``IxCC.Translate.BodyS) P ls qNow inner SsE ρ))
      let hminor := apC ``IxCC.Translate.SlotQ.of_bodyS
        #[P, ls, ρ, aj, inner, SsE, qNow, slotj, ← reflOf slotj, ← reflOf (mkSome termTy inner), gb]
      -- the rule's body, under the parameters, motives, minors and the fields
      let envPre ← mkListLit slotTy (slotExprs.extract 0 pre).reverse.toList
      let gR ← mkFreshExprSyntheticOpaqueMVar
        (← mkEvL eNow (mkApp6 (mkConst ``IxCC.Translate.BodyOK) P lsC qNow ruleBody qs envPre))
      let hlenP ← mkDecideProof (← mkAppM ``LE.le
        #[← mkNatAdd (← mkNatAdd npE nmotE) nminE, lengthOf slotTy argsE])
      let ruleTy := mkConst ``IxCC.Src.Rule
      gj.assign (apC ``IxCC.Translate.rec_fire
        (recArgs ++ #[jE, qs, qNow, lsC, argsE, hlenP, hsel, rule,
          ← reflOf (mkSome ruleTy rule), ruleBody, ← reflOf (mkSome termTy ruleBody), gR]))
      let gR' ← introBody 4096 gR.mvarId!
      gR'.withContext do
        let (_, lsR, ρR, tR, _) ← parseEvGoal gR'
        let (headR, argsR) := srcSpine tR
        let slotsR ← listElems ρR
        unless slotsR[k]? == some slotj do failC "rec" "the rule's minor is not the selected one"
        let qfR := mkApp3 (mkConst ``IxCC.Translate.FunS) P SsE qNow
        let hget ← reflOf (mkSome slotTy slotj)
        let hv := apC ``IxCC.Translate.Ev.var #[P, lsR, ρR, headR.getArg! 0, slotj, qfR, hget, hminor]
        let dummy := Array.replicate argsR.size (mkConst ``True)
        let (prf, _) ← funSApps r ρR lsR hv headR kinds (Array.replicate argsR.size none) qNow
          argsR dummy
        gR'.assign prf
      let gb' ← introBody 4096 gb.mvarId!
      r.check gb'
  return (hf, q)

/-- Inductive `Nat.rec`: proves `EvC.nat_rec` for `Q k v := relOf (motive k) (Nat.rec motive zero
succ k) v`, applies `motive`, `zero`, `succ`, and passes `major` plus any extra arguments (e.g.
for function-valued motives such as `Nat.log2`) through `arrowApps`. Returns `none` to fall back
to `synthRec` if the motive is erased or the rules do not have `Nat.rec`'s standard shape. -/
def synthNatRec (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat) (lvls : List Level)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e : Expr) :
    TM (Option (Expr × Expr)) := do
  if args.size < 3 then return none
  let (lMot, lZero, lSucc) := (largs[0]!, largs[1]!, largs[2]!)
  let m0Ty := (mkApp lMot (mkNatLit 0)).headBeta
  if (← isProp m0Ty) || (← isTypeLike m0Ty) then return none
  let ctx ← read
  let P := ctx.P
  let cE := head.getArg! 0
  let hc ← fact "rec" c
  let fa := (← inferType hc).getAppArgs
  let (indE, npE, nmotE, nminE, niE, rulesE) := (fa[2]!, fa[3]!, fa[4]!, fa[5]!, fa[6]!, fa[7]!)
  unless npE.nat? == some 0 && nmotE.nat? == some 1 && nminE.nat? == some 2 && niE.nat? == some 0 do
    return none
  let hn := mkApp3 (mkConst ``IxCC.Translate.Facts.nat) (mkConst (ctx.ns ++ `manifest)) P ctx.H
  unless (← isDefEq (← inferType hn) (mkApp2 (mkConst ``IxCC.Translate.HasNat) P indE)) do
    return none
  let some (.defnInfo rulesInfo) := (← getEnv).find? rulesE.constName! | return none
  let rules ← listElems rulesInfo.value
  let some rule0 := rules[0]? | return none
  let some rule1 := rules[1]? | return none
  let some body0 := peelSrcLamsN (rule0.getArg! 2) 3 | return none
  unless srcVar? body0 == some 1 do return none
  let some body1 := peelSrcLamsN (rule1.getArg! 2) 4 | return none
  unless body1.isAppOfArity ``IxCC.Src.Term.app 4 do return none
  let (fIh, aIh, mIh, rIh) := (body1.getArg! 0, body1.getArg! 1, body1.getArg! 2, body1.getArg! 3)
  unless (← isByName mIh) && fIh.isAppOfArity ``IxCC.Src.Term.app 4 do return none
  unless srcVar? (fIh.getArg! 0) == some 1 && srcVar? (fIh.getArg! 1) == some 0
      && !(← isByName (fIh.getArg! 2)) do
    return none
  let rK := fIh.getArg! 3
  unless aIh.isAppOfArity ``IxCC.Src.Term.app 4 && srcVar? (aIh.getArg! 1) == some 0
      && !(← isByName (aIh.getArg! 2)) do
    return none
  let (t3, r3) := (aIh.getArg! 0, aIh.getArg! 3)
  unless t3.isAppOfArity ``IxCC.Src.Term.app 4 && srcVar? (t3.getArg! 1) == some 1
      && (← isByName (t3.getArg! 2)) do
    return none
  let (t2, r2) := (t3.getArg! 0, t3.getArg! 3)
  unless t2.isAppOfArity ``IxCC.Src.Term.app 4 && srcVar? (t2.getArg! 1) == some 2
      && (← isByName (t2.getArg! 2)) do
    return none
  let (t1, r1) := (t2.getArg! 0, t2.getArg! 3)
  unless t1.isAppOfArity ``IxCC.Src.Term.app 4 && srcVar? (t1.getArg! 1) == some 3 do
    return none
  let (t0, m0, r0) := (t1.getArg! 0, t1.getArg! 2, t1.getArg! 3)
  unless srcIsConst t0 && (t0.getArg! 0).nat? == some c do return none
  let usR := t0.getArg! 1
  let lsC := toExpr (← levelNats `Nat.rec lvls)
  let (bK, hrK) ← irrAt lsC rK
  let (bIh, hrIh) ← irrAt lsC rIh
  let (b0, hr0) ← irrAt lsC r0
  let (b1, hr1) ← irrAt lsC r1
  let (b2, hr2) ← irrAt lsC r2
  let (b3, hr3) ← irrAt lsC r3
  unless !bK && !bIh && b0 && !b1 && !b2 && !b3 do return none
  let husT := lsInst lsC usR
  unless (← isDefEq husT lsC) do return none
  let hus ← mkExpectedTypeHint (← reflOf lsC) (← mkEq husT lsC)
  let recBase := mkApp3 (mkConst ``Nat.rec lvls) lMot lZero lSucc
  let Q ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let tyK := (mkApp lMot k).headBeta
    let rk ← r.relOf tyK
    mkLambdaFVars #[k] (mkApp rk (mkApp recBase k))
  let ruleTy := mkConst ``IxCC.Src.Rule
  let hEvC := apC ``IxCC.Translate.EvC.nat_rec
    #[P, cE, indE, rulesE, hc, hn, lsC, Q, rule0, rule1,
      ← reflOf (mkSome ruleTy rule0), ← reflOf (mkSome termTy body0),
      usR, m0, rK, rIh, r0, r1, r2, r3,
      ← reflOf (mkSome ruleTy rule1), ← reflOf (mkSome termTy body1),
      hus, hrK, hrIh, hr0, hr1, hr2, hr3]
  let q0 := (← inferType hEvC).getArg! 3
  let hf0 := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, q0, hEvC]
  -- Arg 0: motive (irrelevant)
  let (a0, ma0, rl0) := args[0]!
  let (irr0, hrl0) ← irrAt ls rl0
  unless irr0 do failC "rec" m!"a relevant motive in {e}"
  let tA1 := mkApp4 (mkConst ``IxCC.Src.Term.app) head a0 ma0 rl0
  let (q1, glue0) ← withLocalDeclD `fv0 valueTy fun fv0 =>
    withLocalDeclD `hfv0 (mkApp q0 fv0).headBeta fun hfv0 => do
      let sMot := slotVal (irrVal a0 ρ ls)
      let prf := mkApp2 hfv0 sMot (apC ``IxCC.Translate.SlotQ.any #[P, irrVal a0 ρ ls])
      let q1 := (← inferType prf).getArg! 3
      return (q1, ← mkLambdaFVars #[fv0, hfv0] prf)
  let hf1 := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, head, a0, ma0, rl0, q0, q1, hrl0, hf0, glue0]
  -- Arg 1: zero minor
  let (a1, ma1, rl1) := args[1]!
  let (irr1, hrl1) ← irrAt ls rl1
  if irr1 then failC "rec" m!"an irrelevant zero minor in {e}"
  let tA2 := mkApp4 (mkConst ``IxCC.Src.Term.app) tA1 a1 ma1 rl1
  let qZero := (mkApp Q (mkNatLit 0)).headBeta
  let hZero ← checkArg r ρ ls a1 lZero qZero
  let (hf2, q2) ← do
    if (← isByName ma1) then
      let (q2, glue1) ← withLocalDeclD `fv1 valueTy fun fv1 =>
        withLocalDeclD `hfv1 (mkApp q1 fv1).headBeta fun hfv1 => do
          let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, a1, qZero, hZero]
          let prf := mkApp2 hfv1 (slotName a1 ρ ls) hs
          let q2 := (← inferType prf).getArg! 3
          return (q2, ← mkLambdaFVars #[fv1, hfv1] prf)
      pure (apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, tA1, a1, rl1, q1, q2, hrl1, hf1, glue1], q2)
    else
      let (q2, glue1) ← withLocalDeclD `fv1 valueTy fun fv1 =>
        withLocalDeclD `hfv1 (mkApp q1 fv1).headBeta fun hfv1 =>
        withLocalDeclD `av1 valueTy fun av1 =>
        withLocalDeclD `hav1 (mkApp qZero av1).headBeta fun hav1 => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qZero, av1, hav1]
          let prf := mkApp2 hfv1 (slotVal av1) hs
          let q2 := (← inferType prf).getArg! 3
          return (q2, ← mkLambdaFVars #[fv1, hfv1, av1, hav1] prf)
      pure (apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, tA1, a1, rl1, q1, qZero, q2, hrl1, hf1, hZero, glue1], q2)
  -- Arg 2: succ minor (check against full arrow relation, specialize IH to `Nat.rec ... k`)
  let (a2, ma2, rl2) := args[2]!
  let (irr2, hrl2) ← irrAt ls rl2
  if irr2 then failC "rec" m!"an irrelevant succ minor in {e}"
  let tA3 := mkApp4 (mkConst ``IxCC.Src.Term.app) tA2 a2 ma2 rl2
  let qSucc ← withLocalDeclD `fv2 valueTy fun fv2 => do
    let ty ← forallForm (mkApp q2 fv2)
    return ty.bindingBody!.bindingDomain!.getArg! 1
  let lSuccTy ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let mK := (mkApp lMot k).headBeta
    let mS := (mkApp lMot (mkApp (mkConst ``Nat.succ) k)).headBeta
    mkForallFVars #[k] (.forallE `ih mK mS .default)
  let qSuccFull := mkApp (← r.relOf lSuccTy) lSucc
  let hSuccFull ← checkArg r ρ ls a2 lSucc qSuccFull
  let convSucc ← withLocalDeclD `fv valueTy fun fv =>
    withLocalDeclD `hfv (mkApp qSuccFull fv).headBeta fun hfv =>
    withLocalDeclD `k (mkConst ``Nat) fun k =>
    withLocalDeclD `sk slotTy fun sk => do
    withLocalDeclD `hsk (← mkSlotQ (mkApp (mkConst ``IxCC.Translate.RNat) k) sk) fun hsk => do
      let app1 := mkApp3 hfv k sk hsk
      let qMid := (← inferType app1).getArg! 3
      let innerQ ← withLocalDeclD `fv' valueTy fun fv' =>
        withLocalDeclD `sih slotTy fun sih => do
        withLocalDeclD `hsih (← mkSlotQ (mkApp Q k) sih) fun hsih => do
          let appRes ← mkAppQ fv' sih (mkApp Q (mkApp (mkConst ``Nat.succ) k))
          mkLambdaFVars #[fv'] (← mkForallFVars #[sih, hsih] appRes)
      let inner ← withLocalDeclD `fv' valueTy fun fv' =>
        withLocalDeclD `hfv' (mkApp qMid fv').headBeta fun hfv' =>
        withLocalDeclD `sih slotTy fun sih => do
        withLocalDeclD `hsih (← mkSlotQ (mkApp Q k) sih) fun hsih => do
          mkLambdaFVars #[fv', hfv', sih, hsih] (mkApp3 hfv' (mkApp recBase k) sih hsih)
      let step := apC ``IxCC.Translate.AppQ.mono #[P, fv, sk, qMid, innerQ, app1, inner]
      mkLambdaFVars #[fv, hfv, k, sk, hsk] step
  let hSucc := apC ``IxCC.Translate.Ev.mono #[P, ls, ρ, a2, qSuccFull, qSucc, hSuccFull, convSucc]
  let (hf3, q3) ← do
    if (← isByName ma2) then
      let (q3, glue2) ← withLocalDeclD `fv2 valueTy fun fv2 =>
        withLocalDeclD `hfv2 (mkApp q2 fv2).headBeta fun hfv2 => do
          let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, a2, qSucc, hSucc]
          let prf := mkApp2 hfv2 (slotName a2 ρ ls) hs
          let q3 := (← inferType prf).getArg! 3
          return (q3, ← mkLambdaFVars #[fv2, hfv2] prf)
      pure (apC ``IxCC.Translate.Ev.app_byName #[P, ls, ρ, tA2, a2, rl2, q2, q3, hrl2, hf2, glue2], q3)
    else
      let (q3, glue2) ← withLocalDeclD `fv2 valueTy fun fv2 =>
        withLocalDeclD `hfv2 (mkApp q2 fv2).headBeta fun hfv2 =>
        withLocalDeclD `av2 valueTy fun av2 =>
        withLocalDeclD `hav2 (mkApp qSucc av2).headBeta fun hav2 => do
          let hs := apC ``IxCC.Translate.SlotQ.of_val #[P, qSucc, av2, hav2]
          let prf := mkApp2 hfv2 (slotVal av2) hs
          let q3 := (← inferType prf).getArg! 3
          return (q3, ← mkLambdaFVars #[fv2, hfv2, av2, hav2] prf)
      pure (apC ``IxCC.Translate.Ev.app_strict #[P, ls, ρ, tA2, a2, rl2, q2, qSucc, q3, hrl2, hf2, hSucc, glue2], q3)
  if args.size == 3 then return some (hf3, q3)
  let res ← arrowApps r ρ ls hf3 tA3 q3 (args.extract 3 args.size) (largs.extract 3 largs.size)
  return some res

/-- `Eq.rec`, a recursor of subsingleton kind: the rule runs the minor without looking at the
major. The source side is proved for the minor's own relation; the Lean side follows by `Eq.rec`
on the statement, which at `rfl` is that one. -/
def synthRecSub (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat) (lvls : List Level)
    (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e t : Expr) : TM (Expr × Expr) := do
  let P ← cP
  let cE := head.getArg! 0
  let hc ← fact "recsub" c
  let fa := (← inferType hc).getAppArgs
  let (indE, npE, nmotE, nminE, niE, rulesE, wE, srcsE) :=
    (fa[2]!, fa[3]!, fa[4]!, fa[5]!, fa[6]!, fa[7]!, fa[8]!, fa[9]!)
  let some np := npE.nat? | failC "meta" "recursor parameters"
  let some nmot := nmotE.nat? | failC "meta" "recursor motives"
  let some nmin := nminE.nat? | failC "meta" "recursor minors"
  let some ni := niE.nat? | failC "meta" "recursor indices"
  unless srcsE.isAppOfArity ``List.nil 1 do
    failC "recsub" m!"a subsingleton recursor whose rule takes fields, in {e}"
  unless e.getAppFn.isConstOf ``Eq.rec && nmin == 1 && nmot == 1 && np == 2 && ni == 1 do
    failC "recsub" m!"a subsingleton recursor other than Eq.rec in {e}"
  let pre := np + nmot + nmin
  let majIdx := pre + ni
  unless args.size == majIdx + 1 do failC "recsub" m!"an unsaturated Eq.rec in {e}"
  let minIdx := np + nmot
  let lsC := toExpr (← levelNats `recursor lvls)
  let wOk ← evalBoolE (mkApp2 (mkConst ``IxCC.Src.PropWhen.holds) lsC wE)
  unless wOk do failC "recsub" m!"Eq.rec at levels where it is an ordinary recursor, in {e}"
  let hw ← reflOf (boolE true)
  -- the minor: the rule forces it
  let (am, _, _) := args[minIdx]!
  let mL := largs[minIdx]!
  let (ham, qm) ← r.synth ρ ls am mL
  let slotm := slotName am ρ ls
  let headE := mkApp (mkConst ``IxCC.Src.Head.recr) cE
  let papOf (Ss : Array Expr) : TM Expr := do
    return mkApp3 (mkConst ``IxCC.Translate.PapR) headE lsC (← mkListLit slotPredTy Ss.toList)
  let total ← mkNatAdd (← mkNatAdd (← mkNatAdd (← mkNatAdd npE nmotE) nminE) niE) (mkNatLit 1)
  let recArgs : Array Expr := #[P, cE, indE, npE, nmotE, nminE, niE, rulesE, wE, srcsE, hc]
  let h0 := apC ``IxCC.Translate.EvC.recS_pap
    #[P, lsC, cE, indE, npE, nmotE, nminE, niE, rulesE, wE, srcsE, hc]
  let mut hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, ← papOf #[], h0]
  let mut tcur := head
  let mut Ss : Array Expr := #[]
  let mut selGoal? : Option MVarId := none
  for i in [0:args.size] do
    let (a, m, rl) := args[i]!
    let (irr, hr) ← irrAt ls rl
    let last := i == majIdx
    let SsE ← mkListLit slotPredTy Ss.toList
    let qf ← papOf Ss
    let lenProp ← do
      let lhs ← mkNatAdd (lengthOf slotPredTy SsE) (mkNatLit 1)
      if last then mkEq lhs total else mkAppM ``LT.lt #[lhs, total]
    let hlen ← mkDecideProof lenProp
    if last then
      unless irr do failC "recsub" m!"a relevant equation as the major of Eq.rec in {e}"
      let iv := irrVal a ρ ls
      let selTy ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          let papp := apC ``IxCC.Translate.PapR.fire_recS
            (recArgs ++ #[lsC, SsE, fv, constTrue, slotVal iv, qm, hfv, mkConst ``True.intro, hlen])
          let ty ← whnf (← inferType papp)
          unless ty.isForall do failC "meta" "recursor premise"
          let d := ty.bindingDomain!
          if d.containsFVar fv.fvarId! then failC "meta" "recursor premise depends on a value"
          return d
      let sel ← mkFreshExprSyntheticOpaqueMVar selTy
      selGoal? := some sel.mvarId!
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          mkLambdaFVars #[fv, hfv] (apC ``IxCC.Translate.PapR.fire_recS
            (recArgs ++ #[lsC, SsE, fv, constTrue, slotVal iv, qm, hfv, mkConst ``True.intro,
              hlen, sel]))
      hf := apC ``IxCC.Translate.Ev.app_irr #[P, ls, ρ, tcur, a, m, rl, qf, qm, hr, hf, glue]
      Ss := Ss.push constTrue
    else if i == minIdx then
      if irr then failC "recsub" m!"an erased minor of Eq.rec in {e}"
      unless (← isByName m) do failC "recsub" m!"a strict minor of Eq.rec in {e}"
      let S ← withLocalDeclD `s slotTy fun s => do mkLambdaFVars #[s] (← mkEq s slotm)
      let hs ← reflOf slotm
      let glue ← withLocalDeclD `fv valueTy fun fv =>
        withLocalDeclD `hfv (mkApp qf fv) fun hfv => do
          mkLambdaFVars #[fv, hfv] (apC ``IxCC.Translate.PapR.step_recS
            (recArgs ++ #[lsC, SsE, fv, S, slotm, hfv, hs, hlen]))
      hf := apC ``IxCC.Translate.Ev.app_byName
        #[P, ls, ρ, tcur, a, rl, qf, ← papOf (Ss.push S), hr, hf, glue]
      Ss := Ss.push S
    else
      hf ← anyArg r ρ ls tcur a m rl largs[i]! qf (← papOf (Ss.push constTrue)) hf
        fun fv hfv slot => apC ``IxCC.Translate.PapR.step_recS
          (recArgs ++ #[lsC, SsE, fv, constTrue, slot, hfv, mkConst ``True.intro, hlen])
      Ss := Ss.push constTrue
    tcur := mkApp4 (mkConst ``IxCC.Src.Term.app) tcur a m rl
  let some selGoal := selGoal? | failC "meta" "no recursor goal"
  -- every slot; the minor's is its thunk
  let mut g := selGoal
  let mut slotExprs : Array Expr := #[]
  for i in [0:args.size] do
    let ty ← whnf (← instantiateMVars (← g.getType))
    unless ty.isForall do failC "meta" m!"recursor premise shape {ty}"
    g ← g.replaceTargetDefEq ty
    let (s, g1) ← g.intro `ixs
    let (hS, g2) ← g1.intro `ixhS
    g := g2
    if i == minIdx then
      match ← processEq g hS with
      | some g' => g := g'
      | none => failC "meta" "the minor's slot equation closed the goal"
      slotExprs := slotExprs.push slotm
    else slotExprs := slotExprs.push (mkFVar s)
  let tyF ← whnf (← instantiateMVars (← g.getType))
  g ← g.replaceTargetDefEq tyF
  let gFinal := g
  gFinal.withContext do
    let argsE ← mkListLit slotTy slotExprs.toList
    let some (.defnInfo rulesInfo) := (← getEnv).find? rulesE.constName!
      | failC "meta" "no rules of the recursor"
    let rules ← listElems rulesInfo.value
    let some rule := rules[0]? | failC "meta" "no rule"
    let some ruleBody := peelSrcLamsN (rule.getArg! 2) pre | failC "recsub" "the rule is not a λ"
    let some k := srcVar? ruleBody | failC "recsub" "the rule's body is not the minor"
    let envSlots := (slotExprs.extract 0 pre).reverse
    unless envSlots[k]? == some slotm do failC "recsub" "the rule's body is not the minor"
    let envPre ← mkListLit slotTy envSlots.toList
    let hget ← reflOf (mkSome slotTy slotm)
    let hs := apC ``IxCC.Translate.SlotQ.of_ev #[P, ls, ρ, am, qm, ham]
    let hv := apC ``IxCC.Translate.Ev.var #[P, lsC, envPre, ruleBody.getArg! 0, slotm, qm, hget, hs]
    let hlenP ← mkDecideProof (← mkAppM ``LE.le
      #[← mkNatAdd (← mkNatAdd npE nmotE) nminE, lengthOf slotTy argsE])
    let ruleTy := mkConst ``IxCC.Src.Rule
    gFinal.assign (apC ``IxCC.Translate.rec_fire_sub0
      #[P, cE, indE, npE, nmotE, nminE, niE, rulesE, wE, hc, qm, lsC, argsE, hw, rule,
        ← reflOf (mkSome ruleTy rule), ruleBody, ← reflOf (mkSome termTy ruleBody), hlenP, hv])
  -- the Lean side: the statement for any equation from this point, then at this one
  let fn := e.getAppFn
  let (αL, aL, motiveL, hL) := (largs[0]!, largs[1]!, largs[2]!, largs[majIdx]!)
  let motiveP ← withLocalDeclD `ixb αL fun b' => do
    withLocalDeclD `ixh (← mkEq aL b') fun h' => do
      let e' := mkAppN fn #[αL, aL, motiveL, mL, b', h']
      let q' := mkApp (← r.relOf (← inferType e')) e'
      mkLambdaFVars #[b', h'] (← mkEv ls ρ t q')
  let prfRefl ← mkExpectedTypeHint hf (← mkEv ls ρ t qm)
  let prf ← mkEqRec motiveP prfRefl hL
  let q := mkApp (← r.relOf (← inferType e)) e
  return (← mkExpectedTypeHint prf (← mkEv ls ρ t q), q)

/-- Instantiate a statement `∀ xs…, …` (after `P`, `H`) with Lean arguments, giving each
type-like one its relation. -/
def instWithRels (r : RecFns) (ty cty : Expr) (largs : Array Expr) :
    TM (Array Expr × Expr) := do
  let mut ty := ty
  let mut cty := cty
  let mut out : Array Expr := #[]
  for a in largs do
    cty ← whnf cty
    unless cty.isForall do failC "arity" m!"more arguments than the constant's type has binders"
    let dom := cty.bindingDomain!
    cty := cty.bindingBody!.instantiate1 a
    if (← isModeTy dom) then
      unless (← whnf a).isConstOf `Ix.Kernel.Mode.anon do
        failC "mode" m!"a mode other than .anon: {a}"
      continue
    unless ty.isForall do failC "arity" m!"more arguments than the statement has binders"
    ty := ty.bindingBody!.instantiate1 a
    out := out.push a
    if ty.isForall && isRelVarName ty.bindingName! then
      let R ← relOfTyArg r a
      ty := ty.bindingBody!.instantiate1 R
      out := out.push R
  return (out, ty)

def srcApps (head : Expr) (args : Array (Expr × Expr × Expr)) : Expr :=
  args.foldl (fun t (a, m, rl) => mkApp4 (mkConst ``IxCC.Src.Term.app) t a m rl) head

/-- The constant as a function value: `EvC P ls c (R f)` for the relation `R` of its type, from
its body theorem. Proved once per constant, as `NS.sat.f.arrow`. -/
def arrowOf (r : RecFns) (name : Name) (lvls : List Level) (c : Nat) (isEqn : Bool) :
    TM (Expr × Expr) := do
  let ctx ← read
  let lvNats ← levelNats name lvls
  let thmName := satName ctx.ns name lvNats ++ `arrow
  unless (← getEnv).contains thmName do
    let sat ← r.genSat name lvls
    let t0 ← IO.monoMsNow
    let bName := ctx.ns ++ Name.mkSimple s!"B_{c}"
    let some (.defnInfo bInfo) := (← getEnv).find? bName | failC "meta" m!"no term {bName}"
    let (n, _) := peelSrcLams bInfo.value
    let cinfo ← getConstInfo name
    let ty := cinfo.type.instantiateLevelParams cinfo.levelParams lvls
    let lsE := toExpr lvNats
    let cE := mkNatLit c
    let (stmt, proof) ← withLCtx {} #[] do
      withLocalDeclD `P programTy fun P =>
      withLocalDeclD `H (mkApp (mkConst (ctx.ns ++ `Facts)) P) fun H =>
      withReader (fun cx => { cx with P := P, H := H, selfs := #[] }) do
        let fE := mkConst name lvls
        let R := mkApp (← r.relOf ty) fE
        let g0 ← mkFreshExprSyntheticOpaqueMVar
          (← mkEv lsE (← mkListLit slotTy []) bInfo.value R)
        let mut cur := g0.mvarId!
        let mut apps : Array Expr := #[]
        let mut slotArgs : Array Expr := #[]
        for _ in [0:n] do
          let gty ← instantiateMVars (← cur.getType)
          let (ρ, t, q) := (gty.getArg! 2, gty.getArg! 3, gty.getArg! 4)
          unless srcIsLam t do failC "arity" m!"{name}: fewer λs than expected"
          let clo := mkApp5 (mkConst ``IxCC.Src.Value.clo) (t.getArg! 0) (t.getArg! 1)
            (t.getArg! 2) ρ lsE
          let g1 ← cur.withContext do
            mkFreshExprSyntheticOpaqueMVar (← forallForm (mkApp q clo))
          cur.assign (apC ``IxCC.Translate.Ev.lam
            #[P, lsE, ρ, t.getArg! 0, t.getArg! 1, t.getArg! 2, q, g1])
          let (x, g) ← g1.mvarId!.intro `x
          apps := apps.push (mkFVar x)
          let mut g := g
          let ty1 ← instantiateMVars (← g.getType)
          if ty1.isForall && isRelVarName ty1.bindingName! then
            let (Rv, g') ← g.intro ty1.bindingName!
            modify fun st => { st with rels := st.rels.insert x (mkFVar Rv) }
            apps := apps.push (mkFVar Rv)
            g := g'
          let (s, g2) ← g.intro `s
          let (hs, g3) ← g2.intro `hs
          slotArgs := (slotArgs.push (mkFVar s)).push (mkFVar hs)
          let concl ← instantiateMVars (← g3.getType)
          unless concl.isAppOfArity ``IxCC.Translate.AppQ 4 do
            failC "shape" m!"{name}: an application result is expected: {concl}"
          let q' := concl.getArg! 3
          let ρ' ← g3.withContext do mkAppM ``List.cons #[mkFVar s, ρ]
          let g4 ← g3.withContext do
            mkFreshExprSyntheticOpaqueMVar (← mkEv lsE ρ' (t.getArg! 2) q')
          g3.assign (apC ``IxCC.Translate.AppQ.clo
            #[P, t.getArg! 0, t.getArg! 1, t.getArg! 2, ρ, lsE, mkFVar s, q', ← reflOf (boolE true),
              g4])
          cur := g4.mvarId!
        cur.assign (mkAppN (mkAppN (mkConst sat) (#[P, H] ++ apps)) slotArgs)
        let prf ← instantiateMVars g0
        let hd ← fact (if isEqn then "eqn" else "def") c
        let evc := apC (if isEqn then ``IxCC.Translate.EvC.of_eqn else ``IxCC.Translate.EvC.of_def)
          #[P, lsE, cE, mkConst bName, R, hd, prf]
        let stmt ← mkForallFVars #[P, H] (mkApp4 (mkConst ``IxCC.Translate.EvC) P lsE cE R)
        return (stmt, ← mkLambdaFVars #[P, H] evc)
    let t1 ← IO.monoMsNow
    let tc ← IO.monoMsNow
    addChecked m!"{name} (as a value)" thmName stmt proof
    let t2 ← IO.monoMsNow
    let line := s!"ixcc_arrow\t{name}\tcid={c}\telab_ms={t1 - t0}\tcheck_ms={tc - t1}\tkernel_ms={t2 - tc}"
    modify fun st => { st with log := st.log.push line }
  let thmTy := (← getConstInfo thmName).type
  let inst := (thmTy.bindingBody!.instantiate1 ctx.P).bindingBody!.instantiate1 ctx.H
  return (mkApp2 (mkConst thmName) ctx.P ctx.H, inst.getArg! 3)

/-- A strong induction hypothesis's side condition `a < b`. -/
def proveLt (ty : Expr) : TM (Option Expr) := do
  let ty ← whnfR ty
  unless ty.isAppOfArity ``LT.lt 4 do return none
  let a := ty.getArg! 2
  let cand := mkApp (mkConst ``Nat.lt_succ_self) a
  if (← isDefEq (← inferType cand) ty) then return some cand
  let byOmega : TM (Option Expr) := do
    try
      let g ← mkFreshExprSyntheticOpaqueMVar ty
      let rest ← Lean.Elab.Tactic.run g.mvarId!
        (do Lean.Elab.Tactic.evalTactic (← `(tactic| omega)))
      if rest.isEmpty then return some (← instantiateMVars g) else return none
    catch _ => return none
  if let some p ← byOmega then return some p
  -- a measure: the size of a constructor's argument against the size of the constructor
  try
    let a' ← whnfR a
    unless a'.isAppOfArity ``SizeOf.sizeOf 3 do return none
    let .const tn _ := (← whnf (a'.getArg! 0)).getAppFn | return none
    let iv ← getConstInfoInduct tn
    let ids : Array (TSyntax `term) := iv.ctors.toArray.map fun c => mkIdent (c ++ `sizeOf_spec)
    let args ← ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:term)
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let rest ← Lean.Elab.Tactic.run g.mvarId!
      (do Lean.Elab.Tactic.evalTactic (← `(tactic| (simp only [$args,*] at *; omega))))
    if rest.isEmpty then return some (← instantiateMVars g) else return none
  catch _ => return none

/-- Instantiate the first λs of a value with arguments without β-reducing where an argument is
applied: the Lean term stays in step with the source term, which applies the variable. -/
def betaNoReduce (v : Expr) (args : Array Expr) : MetaM Expr :=
  lambdaBoundedTelescope v args.size fun xs body => do
    unless xs.size == args.size do throwError "[inline] fewer λs than arguments"
    return body.replace fun sub =>
      if sub.isFVar then
        match xs.findIdx? (· == sub) with
        | some i => args[i]?
        | none => none
      else none

/-- Functions that match on an argument and take the alternatives by name: a call is proved by
running the body at the call, each by-name argument known as the thunk it is and evaluated where
the body forces it, under that case's hypotheses. -/
def isSparseCases (n : Name) : Bool :=
  n == ``ite || n == ``dite || ((n.toString (escape := false)).splitOn "_sparseCasesOn_").length > 1

def synthInline (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat) (name : Name)
    (lvls : List Level) (args : Array (Expr × Expr × Expr)) (largs : Array Expr) (e : Expr) :
    TM (Expr × Expr) := do
  let ctx ← read
  let P := ctx.P
  let cE := head.getArg! 0
  let lvNats ← levelNats name lvls
  let lsC := toExpr lvNats
  let bName := ctx.ns ++ Name.mkSimple s!"B_{c}"
  let some (.defnInfo bInfo) := (← getEnv).find? bName | failC "meta" m!"no term {bName}"
  let (n, inner) := peelSrcLams bInfo.value
  unless largs.size ≥ n do failC "inline" m!"{name} is applied to fewer arguments than its λs"
  let satArgs := args.extract 0 n
  let satLargs := largs.extract 0 n
  let eSat := mkAppN e.getAppFn satLargs
  let mut kinds : Array SArg := #[]
  let mut pre : Array (Option Expr) := #[]
  for i in [0:n] do
    let (a, m, rl) := satArgs[i]!
    let (irr, _) ← irrAt ls rl
    if irr then
      kinds := kinds.push .any
      pre := pre.push none
    else if (← isByName m) then
      kinds := kinds.push .thunk
      pre := pre.push none
    else
      let (ha, qa) ← r.synth ρ ls a satLargs[i]!
      kinds := kinds.push (.val qa)
      pre := pre.push (some ha)
  let mut preds : Array Expr := #[]
  for i in [0:n] do
    preds := preds.push (sPred P ρ ls satArgs[i]!.1 kinds[i]!)
  let SsE ← mkListLit slotPredTy preds.toList
  let qres := mkApp (← r.relOf (← inferType eSat)) eSat
  let gb ← mkFreshExprSyntheticOpaqueMVar
    (← mkEvL eSat (mkApp6 (mkConst ``IxCC.Translate.BodyS) P lsC qres inner SsE
      (← mkListLit slotTy [])))
  let hp ← reflOf (mkSome termTy inner)
  let hd ← fact "def" c
  let hEvC := apC ``IxCC.Translate.EvC.of_def_satS
    #[P, lsC, cE, mkConst bName, inner, SsE, qres, hd, hp, gb]
  let qf := mkApp3 (mkConst ``IxCC.Translate.FunS) P SsE qres
  let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, qf, hEvC]
  let (hf1, q1) ← funSApps r ρ ls hf head kinds pre qres satArgs satLargs
  -- the body, under the slots
  let gb' ← introBody 4096 gb.mvarId!
  gb'.withContext do
    let (eB, lsB, ρB, tB, qB) ← parseEvGoal gb'
    let cinfo ← getConstInfo name
    unless cinfo.hasValue do failC "kind" m!"{name} has no value"
    let rhs ← betaNoReduce (cinfo.instantiateValueLevelParams! lvls) satLargs
    let q' := (← kabstract qB eB).instantiate1 rhs
    let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEvL rhs (← mkEv lsB ρB tB q'))
    gb'.assign g'
    r.check g'.mvarId!
  if largs.size == n then return (hf1, q1)
  arrowApps r ρ ls hf1 (srcApps head satArgs) q1 (args.extract n args.size)
    (largs.extract n largs.size)

/-- A saturated call of a constant with an equation or definition body. -/
def synthSatCall (r : RecFns) (ρ ls : Expr) (head : Expr) (c : Nat) (name : Name)
    (lvls : List Level) (isEqn : Bool) (args : Array (Expr × Expr × Expr)) (largs : Array Expr)
    (e : Expr) : TM (Expr × Expr) := do
  let ctx ← read
  let P := ctx.P
  let cE := head.getArg! 0
  let lvNats ← levelNats name lvls
  let lsC := toExpr lvNats
  -- The body's λs: fewer arguments use the constant as a value, more apply the result.
  let bName := ctx.ns ++ Name.mkSimple s!"B_{c}"
  let some (.defnInfo bInfo) := (← getEnv).find? bName | failC "meta" m!"no term {bName}"
  let (n, _) := peelSrcLams bInfo.value
  if largs.size < n then
    let (h, R) ← arrowOf r name lvls c isEqn
    let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, R, h]
    return ← arrowApps r ρ ls hf head R args largs
  let satArgs := args.extract 0 n
  let satLargs := largs.extract 0 n
  let cinfoC ← getConstInfo name
  let cty := cinfoC.type.instantiateLevelParams cinfoC.levelParams lvls
  -- The body obligation: the induction hypothesis or the callee's theorem.
  let self? := ctx.selfs.find? fun (n, ls', _) => n == name && ls' == lvls
  let isSelf := self?.isSome
  let (stmtInst, hbody) ← do
    if isSelf then
      let some (_, _, stmt) := self? | failC "meta" "self"
      let stmt2 := (stmt.bindingBody!.instantiate1 P).bindingBody!.instantiate1 ctx.H
      let (_, ty) ← instWithRels r stmt2 cty satLargs
      let tih0 ← IO.monoMsNow
      traceLine s!"hypothesis lookup for {name}"
      let mut found : Option Expr := none
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        -- a hypothesis of functional induction may bind the function's `let`s before its
        -- premises: put their values in
        let dty ← Core.transform (← instantiateMVars decl.type).headBeta.consumeMData
          (pre := fun e => do
            if e.isLet then return .visit (e.letBody!.instantiate1 e.letValue!)
            else return .continue)
        let (ms, _, concl) ← forallMetaTelescope dty
        unless concl.isAppOf ``IxCC.Translate.EvL do continue
        -- only a hypothesis about the same function: comparing two different members of a
        -- block would have the unifier unfold both
        unless (concl.getArg! 1).getAppFn == (ty.getArg! 1).getAppFn do continue
        if (← isDefEq concl ty) then
          -- a measure's equation `sizeOf x = ?m`: by reflexivity
          for mv in ms do
            let mv ← instantiateMVars mv
            if mv.isMVar then
              let mty ← instantiateMVars (← inferType mv)
              if let some (_, a, b) := mty.eq? then
                if b.isMVar && !a.hasExprMVar then
                  discard <| isDefEq mv (← mkEqRefl a)
          -- the side condition of a strong induction hypothesis
          for mv in ms do
            let mv ← instantiateMVars mv
            if mv.isMVar then
              let mty ← instantiateMVars (← inferType mv)
              if (← isProp mty) then
                let mut p? ← proveLt mty
                -- an equation the case supplies, in either orientation
                if p?.isNone && !mty.hasExprMVar then
                  p? ← (do pure (some (← provePre mty)) : TM (Option Expr)) <|> pure none
                if p?.isNone && !mty.hasExprMVar then
                  for d2 in (← getLCtx) do
                    if d2.isImplementationDetail then continue
                    if p?.isNone then
                      if (← withReducible (isDefEq d2.type mty)) then p? := some d2.toExpr
                if let some p := p? then mv.mvarId!.assign p
          let h ← instantiateMVars (mkAppN decl.toExpr ms)
          unless h.hasExprMVar do found := some h
      let tih1 ← IO.monoMsNow
      if tih1 - tih0 ≥ 200 then errLine s!"ixcc_slow\thypothesis lookup for {name}\tms={tih1 - tih0}"
      match found with
      | some h => pure (ty, h)
      | none =>
        let mut cands : Array MessageData := #[]
        for decl in (← getLCtx) do
          let dty := (← instantiateMVars decl.type).headBeta
          unless (← isProp dty) do continue
          -- the hypotheses about this function, and the equations at hand
          if (dty.find? (·.isConstOf name)).isSome || dty.isAppOf ``Eq then
            cands := cands.push m!"{dty}"
            if (← IO.getEnv "IXCC_TRACE").isSome then
              errLine s!"ixcc_ih\t{name}\t{(((← ppExpr dty).pretty 160).take 1500).toString}"
        failC "ih" m!"no induction hypothesis for the recursive call {e}\nwanted{indentExpr ty}\nhypotheses about it and equations at hand ({cands.size}): {cands.toList.reverse.take 8}"
    else
      let thm ← r.genSat name lvls
      let thmTy := (← getConstInfo thm).type
      let stmt2 := (thmTy.bindingBody!.instantiate1 P).bindingBody!.instantiate1 ctx.H
      let (inst, ty) ← instWithRels r stmt2 cty satLargs
      pure (ty, mkAppN (mkConst thm) (#[P, ctx.H] ++ inst))
  unless stmtInst.isAppOfArity ``IxCC.Translate.EvL 3 do
    failC "arity" m!"{name} is applied to fewer arguments than its body has λs in {e}"
  let body := stmtInst.getArg! 2
  let ba := body.getAppArgs
  let (qres, iC, qsE) := (ba[2]!, ba[3]!, ba[4]!)
  let bC := mkConst (ctx.ns ++ Name.mkSimple s!"B_{c}")
  let hp ← reflOf (mkSome termTy iC)
  let hd ← fact (if isEqn then "eqn" else "def") c
  let hEvC := apC (if isEqn then ``IxCC.Translate.EvC.of_eqn_sat else ``IxCC.Translate.EvC.of_def_sat)
    #[P, lsC, cE, bC, iC, qsE, qres, hd, hp, hbody]
  let qf := mkApp3 (mkConst ``IxCC.Translate.FunQ) P qsE qres
  let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, cE, head.getArg! 1, qf, hEvC]
  let (hf1, q1) ← funQApps r ρ ls hf head (← listElems qsE) qres satArgs satLargs
  if largs.size == n then return (hf1, q1)
  arrowApps r ρ ls hf1 (srcApps head satArgs) q1 (args.extract n args.size) (largs.extract n largs.size)

/-- The predicates of arguments, each from its evaluation here; an erased one takes any value. -/
def extraPreds (r : RecFns) (ρ ls : Expr) (args : Array (Expr × Expr × Expr))
    (largs : Array Expr) : TM (Array Expr) := do
  let mut out : Array Expr := #[]
  for i in [0:args.size] do
    let (a, _, rl) := args[i]!
    let (irr, _) ← irrAt ls rl
    if irr then out := out.push rAny
    else
      let (_, qa) ← r.synth ρ ls a largs[i]!
      out := out.push qa
  return out

/-- The slot of a variable, if it is known to be a thunk: the slot, the equation, the thunk. -/
def findThunk (ρ : Expr) (i : Nat) : TM (Option (Expr × Expr × Expr)) := do
  let slots ← listElems ρ
  let some slot := slots[i]? | return none
  let mut out : Option (Expr × Expr × Expr) := none
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, a, b) := ty.eq? then
      if a == slot && b.isAppOfArity ``IxCC.Src.Slot.name 3 then out := some (slot, decl.toExpr, b)
  return out

/-- A term's value as a function at given arguments: `Ev P ls ρ t (FunQ P xQ qRes)`, `qRes` the
relation of the application to them. A λ is run at them, a `casesOn` takes them into its
alternatives, a β-redex into its body; anything else is its function relation used at them. The
equations of patterns are then about these arguments, not about arbitrary ones. -/
def synthPW (r : RecFns) :
    Nat → Expr → Expr → Expr → Expr → Array Expr → Array Expr → TM (Expr × Expr)
  | 0, _, _, _, _, _, _ => failC "fuel" "a function at its arguments"
  | fuel + 1, ρ, ls, t, e, xL, xQ => do
    let P ← cP
    let eFull := (mkAppN e xL).headBeta
    let qRes := mkApp (← r.relOf (← inferType eFull)) eFull
    let qsE ← mkListLit predTy xQ.toList
    let target := mkApp3 (mkConst ``IxCC.Translate.FunQ) P qsE qRes
    -- a λ over them
    if srcIsLam t then
      if let some inner := peelSrcLamsN t xL.size then
        let gb ← mkFreshExprSyntheticOpaqueMVar
          (← mkEvL eFull (mkApp6 (mkConst ``IxCC.Translate.BodyOK) P ls qRes inner qsE ρ))
        let hp ← reflOf (mkSome termTy inner)
        let h := apC ``IxCC.Translate.FunQ.of_body #[P, ls, qRes, inner, qsE, t, ρ, hp, gb]
        let gb' ← introBody 4096 gb.mvarId!
        r.check gb'
        return (← mkExpectedTypeHint h (← mkEv ls ρ t target), target)
    let (head, args) := srcSpine t
    let fn := e.getAppFn
    let largs := e.getAppArgs
    -- a saturated `casesOn`
    if srcIsConst head && largs.size == args.size then
      if let some c := (head.getArg! 0).nat? then
        if (← hasFact "case" c) then
          let some row ← rowOf c | failC "meta" "no row"
          let ra := row.getAppArgs
          let sat := (ra[3]!.nat?.getD 0) + 1 + (ra[5]!.nat?.getD 0) + 1 + (ra[4]!.nat?.getD 0)
          if args.size == sat then
            return ← synthCases r ρ ls head c args largs e t xL xQ
    -- a β-redex
    if srcIsLam head && args.size == 1 && largs.size == 1 && fn.isLambda then
      let (a, m, rl) := args[0]!
      let (irr, hr) ← irrAt ls rl
      let ca := head.getAppArgs
      let betaOk ← evalBoolE (mkApp2 (mkConst ``IxCC.Src.PropWhen.allowsBeta) ls
        (mkApp (mkConst ``IxCC.Src.Binder.propWhen) ca[0]!))
      unless betaOk do failC "beta" m!"a λ that is a proof at these levels, for {e}"
      let hbeta ← reflOf (boolE true)
      if irr then
        let hb ← withLocalDeclD `s slotTy fun s => do
          withLocalDeclD `hs (← mkSlotQ rAny s) fun hs => do
            let ρ' ← mkAppM ``List.cons #[s, ρ]
            let (hb, _) ← synthPW r fuel ρ' ls ca[2]! (fn.bindingBody!.instantiate1 largs[0]!) xL xQ
            mkLambdaFVars #[s, hs] hb
        return (apC ``IxCC.Translate.Ev.beta_irr
          #[P, ls, ρ, ca[0]!, ca[1]!, ca[2]!, a, m, rl, target, hr, hbeta, hb], target)
      let (ha, qa) ← r.synth ρ ls a largs[0]!
      let hb ← withLocalDeclD `s slotTy fun s => do
        withLocalDeclD `hs (← mkSlotQ qa s) fun hs => do
          let ρ' ← mkAppM ``List.cons #[s, ρ]
          let (hb, _) ← synthPW r fuel ρ' ls ca[2]! (fn.bindingBody!.instantiate1 largs[0]!) xL xQ
          mkLambdaFVars #[s, hs] hb
      let lem := if (← isByName m) then ``IxCC.Translate.Ev.beta_byName
        else ``IxCC.Translate.Ev.beta_strict
      return (apC lem #[P, ls, ρ, ca[0]!, ca[1]!, ca[2]!, a, rl, qa, target, hr, hbeta, ha, hb],
        target)
    -- its function relation, used at the arguments
    let (h, q) ← r.synth ρ ls t e
    if (← withReducibleAndInstances (isDefEq q target)) then return (h, target)
    let conv ← withLocalDeclD `fv valueTy fun fv =>
      withLocalDeclD `hfv (mkApp q fv).headBeta fun hfv => do
        mkLambdaFVars #[fv, hfv] (← funQOfArrow r xL xQ qRes xL.size 0 fv hfv)
    return (apC ``IxCC.Translate.Ev.mono #[P, ls, ρ, t, q, target, h, conv], target)

def synthStep (r : RecFns) (ρ ls t e : Expr) : TM (Expr × Expr) := do
  let e := (← instantiateMVars e).consumeMData
  let P ← cP
  if let some i := srcVar? t then
    let (h, q) ← synthVarX r ρ ls t i e
    if q.isAppOfArity ``IxCC.Translate.FunQ 3 && (q.getArg! 1).isAppOfArity ``List.nil 1 then
      return (apC ``IxCC.Translate.Ev.of_funQ_nil #[P, ls, ρ, t, q.getArg! 2, h], q.getArg! 2)
    return (h, q)
  if let some nE := srcNatLit? t then
    let q := mkApp (mkConst ``IxCC.Translate.RNat) e
    let h ← reflOf (mkApp (mkConst ``IxCC.Src.Value.lit) nE)
    return (apC ``IxCC.Translate.Ev.natLit #[P, ls, ρ, nE, q, h], q)
  if t.isAppOfArity ``IxCC.Src.Term.strLit 1 then
    let sE := t.getArg! 0
    let q := mkLambda `v .default valueTy
      (mkApp3 (mkConst ``Eq [Level.one]) valueTy (.bvar 0) (mkApp (mkConst ``IxCC.Src.Value.str) sE))
    return (apC ``IxCC.Translate.Ev.strLit #[P, ls, ρ, sE], q)
  if srcIsLam t then
    -- a λ as a value: against the relation of its Lean type
    let q := mkApp (← r.relOf (← inferType e)) e
    return (← checkArg r ρ ls t e q, q)
  if t.isAppOfArity ``IxCC.Src.Term.proj 3 then
    let .proj sn idx x := e | failC "lockstep" m!"a source projection against {e}"
    let some s := (t.getArg! 0).nat? | failC "meta" "structure number"
    unless (t.getArg! 1).nat? == some idx do
      failC "lockstep" m!"projection {idx} of {sn} against another field"
    let (he, qx) ← r.synth ρ ls (t.getArg! 2) x
    let hs ← fact "struct" s
    let conR ← reduceRel qx
    let qs ← listElems (conR.getArg! 2)
    let some q := qs[idx]? | failC "proj" m!"{sn} has no field {idx}"
    let he' ← mkExpectedTypeHint he (← mkEv ls ρ (t.getArg! 2) conR)
    let hq ← reflOf (mkSome predTy q)
    return (apC ``IxCC.Translate.Ev.proj
      #[P, ls, ρ, t.getArg! 0, t.getArg! 1, t.getArg! 2, conR.getArg! 0, conR.getArg! 1,
        conR.getArg! 2, q, hs, he', hq], q)
  if srcIsLetE t then
    let a := t.getAppArgs
    let (irr, hr) ← irrAt ls a[2]!
    unless e.isLet do failC "lockstep" m!"a source let against {e}"
    if irr then
      let (hb, q) ← withLocalDeclD `s slotTy fun s => do
        withLocalDeclD `hs (← mkSlotQ rAny s) fun hs => do
          let ρ' ← mkAppM ``List.cons #[s, ρ]
          let (hb, q) ← r.synth ρ' ls a[5]! (e.letBody!.instantiate1 e.letValue!)
          return (← mkLambdaFVars #[s, hs] hb, q)
      return (apC ``IxCC.Translate.Ev.letE_irr
        #[P, ls, ρ, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, q, hr, hb], q)
    let (hv, qa) ← r.synth ρ ls a[4]! e.letValue!
    let (hb, q) ← withLocalDeclD `s slotTy fun s => do
      withLocalDeclD `hs (← mkSlotQ qa s) fun hs => do
        let ρ' ← mkAppM ``List.cons #[s, ρ]
        let (hb, q) ← r.synth ρ' ls a[5]! (e.letBody!.instantiate1 e.letValue!)
        return (← mkLambdaFVars #[s, hs] hb, q)
    return (apC ``IxCC.Translate.Ev.letE
      #[P, ls, ρ, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, qa, q, hr, hv, hb], q)
  let (head, args) := srcSpine t
  let fn := e.getAppFn
  let largs := e.getAppArgs
  -- a term eliminated from a proof of `False`: nothing to run
  if let .const fnName _ := fn then
    let contra? : Option Expr :=
      if (fnName == ``False.elim || fnName == ``False.rec || fnName == ``False.casesOn)
          && largs.size ≥ 2 then some largs[1]!
      else if fnName == ``absurd && largs.size ≥ 4 then some (mkApp largs[3]! largs[2]!)
      else none
    if let some hFalse := contra? then
      let q := mkApp (← r.relOf (← inferType e)) e
      return (← mkFalseElim (← mkEv ls ρ t q) hFalse, q)
  unless largs.size == args.size do
    failC "lockstep" m!"{args.size} source arguments against {e}"
  if let some i := srcVar? head then
    if args.size > 0 then
      if let some (slot, heq, b) ← findThunk ρ i then
        -- a thunk applied to arguments: its term at them
        let (a, ρ', ls') := (b.getArg! 0, b.getArg! 1, b.getArg! 2)
        let xQ ← extraPreds r ρ ls args largs
        let (ha, target) ← synthPW r 64 ρ' ls' a fn largs xQ
        let hs := apC ``IxCC.Translate.SlotQ.of_ev_at #[P, ls', ρ', a, target, slot, heq, ha]
        let hget ← reflOf (mkSome slotTy slot)
        let hv := apC ``IxCC.Translate.Ev.var
          #[P, ls, ρ, head.getArg! 0, slot, target, hget, hs]
        return ← funQApps r ρ ls hv head xQ (target.getArg! 2) args largs
    let (hf, qf) ← synthVarX r ρ ls head i fn
    if qf.isAppOfArity ``IxCC.Translate.FunQ 3 then
      return ← funQApps r ρ ls hf head (← listElems (qf.getArg! 1)) (qf.getArg! 2) args largs
    return ← arrowApps r ρ ls hf head qf args largs
  if srcIsLam head && args.size > 1 && fn.isLambda then
    -- a β-redex applied further: its body at the further arguments
    let (a0, m0, rl0) := args[0]!
    let tPre := mkApp4 (mkConst ``IxCC.Src.Term.app) head a0 m0 rl0
    let ePre := mkApp fn largs[0]!
    let xArgs := args.extract 1 args.size
    let xL := largs.extract 1 largs.size
    let xQ ← extraPreds r ρ ls xArgs xL
    let (hf, qf) ← synthPW r 64 ρ ls tPre ePre xL xQ
    return ← funQApps r ρ ls hf tPre xQ (qf.getArg! 2) xArgs xL
  if srcIsLam head && args.size == 1 && fn.isLambda then
    let (a, m, rl) := args[0]!
    let (irr, hr) ← irrAt ls rl
    let ca := head.getAppArgs
    let betaOk ← evalBoolE (mkApp2 (mkConst ``IxCC.Src.PropWhen.allowsBeta) ls
      (mkApp (mkConst ``IxCC.Src.Binder.propWhen) ca[0]!))
    unless betaOk do failC "beta" m!"a λ that is a proof at these levels, for {e}"
    let hbeta ← reflOf (boolE true)
    if irr then
      let (hb, q) ← withLocalDeclD `s slotTy fun s => do
        withLocalDeclD `hs (← mkSlotQ rAny s) fun hs => do
          let ρ' ← mkAppM ``List.cons #[s, ρ]
          let (hb, q) ← r.synth ρ' ls ca[2]! (fn.bindingBody!.instantiate1 largs[0]!)
          return (← mkLambdaFVars #[s, hs] hb, q)
      return (apC ``IxCC.Translate.Ev.beta_irr
        #[P, ls, ρ, ca[0]!, ca[1]!, ca[2]!, a, m, rl, q, hr, hbeta, hb], q)
    let (ha, qa) ← r.synth ρ ls a largs[0]!
    let (hb, q) ← withLocalDeclD `s slotTy fun s => do
      withLocalDeclD `hs (← mkSlotQ qa s) fun hs => do
        let ρ' ← mkAppM ``List.cons #[s, ρ]
        let (hb, q) ← r.synth ρ' ls ca[2]! (fn.bindingBody!.instantiate1 largs[0]!)
        return (← mkLambdaFVars #[s, hs] hb, q)
    let lem := if (← isByName m) then ``IxCC.Translate.Ev.beta_byName
      else ``IxCC.Translate.Ev.beta_strict
    let h1 := apC lem #[P, ls, ρ, ca[0]!, ca[1]!, ca[2]!, a, rl, qa, q, hr, hbeta, ha, hb]
    if args.size == 1 then return (h1, q)
    let tPre := mkApp4 (mkConst ``IxCC.Src.Term.app) head a m rl
    return ← arrowApps r ρ ls h1 tPre q (args.extract 1 args.size) (largs.extract 1 largs.size)
  unless srcIsConst head do failC "shape" m!"unsupported source head, for {e}"
  let some c := (head.getArg! 0).nat? | failC "meta" "constant number"
  let .const name lvls := fn | failC "lockstep" m!"a source constant against {e}"
  traceLine s!"step {name}"
  let c' ← cidOf name
  unless c == c' do failC "lockstep" m!"the source constant {c} against {name} ({c'})"
  if (← hasFact "natZero" c) then
    let h := apC ``IxCC.Translate.EvC.nat_zero #[P, lsInst ls (head.getArg! 1), head.getArg! 0, ← fact "natZero" c]
    let q := mkApp (mkConst ``IxCC.Translate.RNat) e
    let q0 := mkApp (mkConst ``IxCC.Translate.RNat) (mkNatLit 0)
    let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, head.getArg! 0, head.getArg! 1, q0, h]
    return (← mkExpectedTypeHint hf (← mkEv ls ρ t q), q)
  if (← hasFact "natSucc" c) then
    let h := apC ``IxCC.Translate.EvC.nat_succ #[P, lsInst ls (head.getArg! 1), head.getArg! 0, ← fact "natSucc" c]
    let qf := (← inferType h).getArg! 3
    let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, head.getArg! 0, head.getArg! 1, qf, h]
    let (hr, _) ← arrowApps r ρ ls hf head qf args largs
    let q := mkApp (mkConst ``IxCC.Translate.RNat) e
    return (← mkExpectedTypeHint hr (← mkEv ls ρ t q), q)
  if (← hasFact "ctor" c) then return ← synthCtor r ρ ls head c args largs e t
  if (← hasFact "quotMk" c) then return ← synthQuot r ρ ls head c args largs e t
  if (← hasFact "case" c) then
    let some row ← rowOf c | failC "meta" "no row"
    let ra := row.getAppArgs
    let sat := (ra[3]!.nat?.getD 0) + 1 + (ra[5]!.nat?.getD 0) + 1 + (ra[4]!.nat?.getD 0)
    if args.size > sat && sat > 0 then
      -- a motive of function type: the casesOn gives a function, applied to the rest
      let mut tPre := head
      for i in [0:sat] do
        let (a, m, rl) := args[i]!
        tPre := mkApp4 (mkConst ``IxCC.Src.Term.app) tPre a m rl
      let ePre := mkAppN fn (largs.extract 0 sat)
      let xArgs := args.extract sat args.size
      let xL := largs.extract sat largs.size
      let xQ ← extraPreds r ρ ls xArgs xL
      let (hf, qf) ← synthCases r ρ ls head c (args.extract 0 sat) (largs.extract 0 sat) ePre tPre
        xL xQ
      return ← funQApps r ρ ls hf tPre xQ (qf.getArg! 2) xArgs xL
    return ← synthCases r ρ ls head c args largs e t #[] #[]
  if (← hasFact "rec" c) then
    if name == ``Nat.rec && args.size ≥ 3 then
      if let some res ← synthNatRec r ρ ls head c lvls args largs e then
        return res
    let some row ← rowOf c | failC "meta" "no row"
    let ra := row.getAppArgs
    let sat := (ra[2]!.nat?.getD 0) + (ra[3]!.nat?.getD 0) + (ra[4]!.nat?.getD 0) + (ra[5]!.nat?.getD 0) + 1
    if args.size > sat && sat > 0 then
      let mut tPre := head
      for i in [0:sat] do
        let (a, m, rl) := args[i]!
        tPre := mkApp4 (mkConst ``IxCC.Src.Term.app) tPre a m rl
      let ePre := mkAppN fn (largs.extract 0 sat)
      let (hf, qf) ← synthRec r ρ ls head c lvls (args.extract 0 sat) (largs.extract 0 sat) ePre
      return ← arrowApps r ρ ls hf tPre qf (args.extract sat args.size) (largs.extract sat largs.size)
    return ← synthRec r ρ ls head c lvls args largs e
  if (← hasFact "recsub" c) then return ← synthRecSub r ρ ls head c lvls args largs e t
  let ctx ← read
  let hand := ctx.ns ++ `hand ++ name
  if (← getEnv).contains hand then
    let h := mkApp2 (mkConst hand) ctx.P ctx.H
    let hTy ← inferType h
    let qf := hTy.getArg! 3
    let hf := apC ``IxCC.Translate.Ev.const #[P, ls, ρ, head.getArg! 0, head.getArg! 1, qf, h]
    return ← arrowApps r ρ ls hf head qf args largs
  let isEqn ← hasFact "eqn" c
  if !isEqn && isSparseCases name && (← hasFact "def" c) then
    return ← synthInline r ρ ls head c name lvls args largs e
  if isEqn || (← hasFact "def" c) then
    return ← synthSatCall r ρ ls head c name lvls isEqn args largs e
  if (← hasFact "prim" c) then failC "prim" m!"no lemma for the primitive {name}"
  failC "kind" m!"{name} (constant {c}) is of an unsupported kind"

/-- Two equations of the context that give one term the same constructor (the case's
`e = some c₀` and an alternative's `e = some c`): the constructor's arguments are the same, by
injection and substitution. `none` if that closes the goal. -/
def mergeEqs : Nat → MVarId → TM (Option MVarId)
  | 0, g => pure (some g)
  | fuel + 1, g => do
    let step ← g.withContext do
      let mut eqs : Array (Expr × Expr × Expr) := #[]
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        if decl.isLet then continue
        let ty ← zetaLocals (← instantiateMVars decl.type)
        if let some (_, a, b) := ty.eq? then eqs := eqs.push (decl.toExpr, a, b)
      let isCtorApp (e : Expr) : MetaM Bool := do
        match e.getAppFn with
        | .const n _ => return ((← getEnv).find? n matches some (.ctorInfo _))
        | _ => return false
      let mut out : Option (Expr × Expr) := none
      for i in [0:eqs.size] do
        for j in [i + 1:eqs.size] do
          if out.isSome then continue
          let (h1, a1, b1) := eqs[i]!
          let (h2, a2, b2) := eqs[j]!
          for (t1, c1, s1) in [(a1, b1, false), (b1, a1, true)] do
            for (t2, c2, s2) in [(a2, b2, false), (b2, a2, true)] do
              if out.isNone && c1.getAppFn == c2.getAppFn && !(c1 == c2) && !t1.isFVar
                  && t1.getAppFn == t2.getAppFn && (← isCtorApp c1) && !(← isCtorApp t1) then
                if (← withNewMCtxDepth (withReducible (isDefEq t1 t2))) then
                  let p1 ← mkExpectedTypeHint (← if s1 then pure h1 else mkEqSymm h1) (← mkEq c1 t1)
                  let p2 ← mkExpectedTypeHint (← if s2 then mkEqSymm h2 else pure h2) (← mkEq t2 c2)
                  out := some (← mkEq c1 c2, ← mkEqTrans p1 p2)
      return out
    match step with
    | none => return some g
    | some (ty, prf) =>
      let g1 ← g.assert `ixm ty prf
      let (fv, g2) ← g1.intro1P
      match ← processEq g2 fv with
      | none => return none
      | some g3 => mergeEqs fuel g3

/-- Check a λ against a function's relation: introduce the argument, its slot and hypotheses
(using equations between patterns and discriminants), then the body. -/
def checkLam (r : RecFns) (g : MVarId) (e ls ρ t q : Expr) : TM Unit := do
  let P ← cP
  let clo := mkApp5 (mkConst ``IxCC.Src.Value.clo) (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) ρ ls
  let tgt ← forallForm (mkApp q clo)
  let g1 ← mkFreshExprSyntheticOpaqueMVar tgt
  g.assign (apC ``IxCC.Translate.Ev.lam #[P, ls, ρ, t.getArg! 0, t.getArg! 1, t.getArg! 2, q, g1])
  -- binders
  let mut cur := g1.mvarId!
  let mut eL := e
  let mut lastX : Option FVarId := none
  let mut eqWrapped := false
  let mut fuel := 1024
  while fuel > 0 do
    fuel := fuel - 1
    let ty ← instantiateMVars (← cur.getType)
    unless ty.isForall do break
    let d := ty.bindingDomain!
    if d == slotTy || d.isAppOfArity ``IxCC.Translate.SlotQ 3 then
      let (_, g') ← cur.intro ty.bindingName!
      cur := g'
    else if ty.bindingName! == `ixhg then
      -- equations: keep the Lean term in the goal through the substitutions
      unless eqWrapped do
        let newTy ← cur.withContext do
          let mut hyps : Array Expr := #[]
          let mut c := ty
          while c.isForall && c.bindingName! == `ixhg do
            hyps := hyps.push c.bindingDomain!
            c := c.bindingBody!
          let mut out ← mkEvL eL c
          for h in hyps.reverse do
            out := mkForall `ixhg .default h out
          pure out
        cur ← changeGoal cur newTy
        eqWrapped := true
      let (h, g') ← cur.intro `ixhg
      if d.isAppOfArity ``Eq 3 then
        match ← processEq g' h with
        | none => return
        | some g'' => cur := g''
      else cur := g'
    else if isRelVarName ty.bindingName! then
      let (R, g') ← cur.intro ty.bindingName!
      if let some x := lastX then
        modify fun st => { st with rels := st.rels.insert x (mkFVar R) }
      cur := g'
    else
      let (x, g') ← cur.intro ty.bindingName!
      -- a proof binder that contradicts the case: the λ is never applied
      let closed ← g'.withContext do
        let xT ← instantiateMVars (← inferType (mkFVar x))
        if !(← isProp xT) then return false
        let mut contra : Option Expr := none
        for decl in (← getLCtx) do
          if decl.isImplementationDetail || decl.fvarId == x then continue
          let dT ← instantiateMVars decl.type
          if dT.isAppOfArity ``Not 1 then
            if (← withReducibleAndInstances (isDefEq (dT.getArg! 0) xT)) then
              contra := some (mkApp decl.toExpr (mkFVar x))
          else if xT.isAppOfArity ``Not 1 then
            if (← isProp dT) then
              if (← withReducibleAndInstances (isDefEq (xT.getArg! 0) dT)) then
                contra := some (mkApp (mkFVar x) decl.toExpr)
        match contra with
        | some f =>
          g'.assign (← mkFalseElim (← g'.getType) f)
          return true
        | none => return false
      if closed then return
      eL := (mkApp eL (mkFVar x)).headBeta
      lastX := some x
      cur := g'
  -- equations of the case and of the alternative about one term: identify what they bind
  unless eqWrapped do
    let tyNow ← instantiateMVars (← cur.getType)
    cur ← changeGoal cur (← cur.withContext (mkEvL eL tyNow))
  match ← mergeEqs 4 cur with
  | none => return
  | some g' => cur := g'
  -- an alternative the case excludes
  if (← closeByContra cur) then return
  let eL0 := eL
  cur.withContext do
    let ty ← instantiateMVars (← cur.getType)
    let (eL, concl) := if ty.isAppOfArity ``IxCC.Translate.EvL 3 then (ty.getArg! 1, ty.getArg! 2)
      else (eL0, ty)
    unless concl.isAppOfArity ``IxCC.Translate.AppQ 4 do
      failC "shape" m!"an application result is expected: {concl}"
    let fv := concl.getArg! 1
    let s := concl.getArg! 2
    let q' := concl.getArg! 3
    unless fv.isAppOfArity ``IxCC.Src.Value.clo 5 do
      failC "shape" m!"a closure is expected: {fv}"
    let ca := fv.getAppArgs
    let betaOk ← evalBoolE (mkApp2 (mkConst ``IxCC.Src.PropWhen.allowsBeta) ca[4]!
      (mkApp (mkConst ``IxCC.Src.Binder.propWhen) ca[0]!))
    unless betaOk do failC "beta" m!"a λ that is a proof at these levels, for {eL}"
    let hbeta ← reflOf (boolE true)
    let ρ' ← mkAppM ``List.cons #[s, ca[3]!]
    let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkEvL eL (← mkEv ca[4]! ρ' ca[2]! q'))
    cur.assign (apC ``IxCC.Translate.AppQ.clo
      #[P, ca[0]!, ca[1]!, ca[2]!, ca[3]!, ca[4]!, s, q', hbeta, g2])
    r.check g2.mvarId!

def checkStep (r : RecFns) (g : MVarId) : TM Unit := g.withContext do
  let (e, ls, ρ, t, q) ← parseEvGoal g
  if srcIsLam t then checkLam r g e ls ρ t q
  else
    let (prf, qs) ← r.synth ρ ls t e
    -- first with instances and reducible definitions only: at default transparency the unifier
    -- may evaluate word arithmetic or unfold recursive functions to compare two spellings
    if (← IO.getEnv "IXCC_TRACE").isSome then
      unless qs == q do
        let a := (← (ppExpr qs)).pretty 120
        let b := (← (ppExpr q)).pretty 120
        errLine s!"ixcc_rel\tfound ({a.length} chars)\t{(a.take 1200).toString}\nixcc_rel\texpected ({b.length} chars)\t{(b.take 1200).toString}"
    let same ← do
      if (← timed "relation check" (withReducibleAndInstances (isDefEq qs q))) then pure true
      else timed "relation check, unfolding" (isDefEq qs q)
    unless same do
      failC "relation" m!"for {e}: found{indentExpr qs}\nexpected{indentExpr q}"
    g.assign prf

/-! ## One theorem per constant -/

/-- The binders of the statement: the first `n` arguments of the constant, a relation after
each type-like one; `k` gets all binders, the arguments, their predicates and the result type. -/
def satTelescope {α : Type} (r : RecFns) (name : Name) (shape? : Option (Nat × Nat))
    (unused : Array Bool) :
    Nat → Expr → Array Expr → Array Expr → Array Expr →
    (Array Expr → Array Expr → Array Expr → Expr → TM α) → TM α
  | 0, ty, binders, xs, qs, k => k binders xs qs ty
  | m + 1, ty, binders, xs, qs, k => do
    let ty ← whnf ty
    match ty with
    | .forallE bn A B bi =>
      if (← isModeTy A) then
        let q := mkApp (← r.relOf A) modeAnon
        return ← satTelescope r name shape? unused m (B.instantiate1 modeAnon) binders (xs.push modeAnon)
          (qs.push q) k
      withLocalDecl bn bi A fun x => do
        let rest := B.instantiate1 x
        if (← isProp A) then
          satTelescope r name shape? unused m rest (binders.push x) (xs.push x) (qs.push rAny) k
        else if (← isTypeLike A) then
          withLocalDeclD (relVarName bn) (← relTyOf A x) fun R => do
            modify fun st => { st with rels := st.rels.insert x.fvarId! R }
            satTelescope r name shape? unused m rest ((binders.push x).push R) (xs.push x)
              (qs.push rAny) k
        else
          let q ← do
            match shape? with
            | some (mpos, nd) =>
              if xs.size ≥ mpos + 1 + nd then
                pure (mkApp (← altRel r A xs[mpos]! (xs.extract (mpos + 1) (mpos + 1 + nd))) x)
              else pure (mkApp (← r.relOf A) x)
            | none =>
              -- a string parameter the body never uses takes any value (a literal included)
              if unused.getD xs.size false && (← whnfR A).isConstOf ``String then pure rAny
              else pure (mkApp (← r.relOf A) x)
          satTelescope r name shape? unused m rest (binders.push x) (xs.push x) (qs.push q) k
    | _ => failC "arity" m!"{name}: its type has fewer binders than its body has λs"

def funInduction (g : MVarId) (name : Name) (lvls : List Level) (xs : Array Expr) :
    TM (List MVarId) := do
  let app := mkAppN (mkConst name lvls) xs
  try
    g.withContext do
      let stx ← Lean.Elab.Term.exprToSyntax app
      let tac ← `(tactic| set_option tactic.fun_induction.unfolding false in fun_induction $stx:term)
      Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic tac)
  catch ex =>
    failC "funind" m!"fun_induction failed for {name}: {ex.toMessageData}"

/-- Structural induction on one argument, the other value arguments generalized. -/
def structInduction (g : MVarId) (xs : Array Expr) (i : Nat) : TM (List MVarId) := do
  unless xs[i]!.isFVar do failC "ind" m!"cannot induct on non-fvar {xs[i]!}"
  g.withContext do
    let x ← Lean.Elab.Term.exprToSyntax xs[i]!
    let mut others : Array (TSyntax `term) := #[]
    for j in [0:xs.size] do
      if j != i && xs[j]!.isFVar then
        let ty ← inferType xs[j]!
        unless (← isProp ty) || (← isTypeLike ty) do
          others := others.push (← Lean.Elab.Term.exprToSyntax xs[j]!)
    let tac ← if others.isEmpty then `(tactic| induction $x:term)
      else `(tactic| induction $x:term generalizing $others*)
    -- the tactic logs, without failing, a complaint about an argument it generalizes by itself:
    -- this is a fallback that tries arguments in turn, and its log is not the run's
    let saved := (← getThe Core.State).messages
    let r ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic tac)
    modifyThe Core.State fun s => { s with messages := saved }
    return r

/-- Prove the cases of a body obligation. -/
def proveCases (r : RecFns) (goals : List MVarId) (name : Name) (lvls : List Level)
    (isEqn : Bool) : TM Unit := do
  for g in goals do
    let g ← introBody 4096 g
    g.withContext do
      let (e, ls, ρ, t, q) ← parseEvGoal g
      -- the body is stated by its constant; run on its term
      let t ← do
        match t with
        | .const n _ =>
          match (← getEnv).find? n with
          | some (.defnInfo d) => pure d.value
          | _ => pure t
        | _ => pure t
      let args := e.getAppArgs
      unless e.getAppFn.isConstOf name do
        failC "funind" m!"the goal is no longer about an application of {name}: {e}"
      if isEqn then
        let some eqn ← getUnfoldEqnFor? name (nonRec := true)
          | failC "eqn" m!"no unfold equation for {name}"
        let eqPrf := mkAppN (mkConst eqn lvls) args
        let eqTy ← instantiateMVars (← inferType eqPrf)
        let some (_, _, rhs) := eqTy.eq? | failC "eqn" m!"unexpected equation {eqTy}"
        let qAbs ← kabstract q e
        unless qAbs.hasLooseBVars do
          failC "eqn" m!"the result predicate does not mention {e}"
        let α ← inferType e
        let motive ← withLocalDeclD `z α fun z => do
          mkLambdaFVars #[z] (← mkEv ls ρ t (qAbs.instantiate1 z))
        let g' ← mkFreshExprSyntheticOpaqueMVar
          (← mkEvL rhs (← mkEv ls ρ t (qAbs.instantiate1 rhs)))
        g.assign (← mkEqMPR (← mkCongrArg motive eqPrf) g')
        r.check g'.mvarId!
      else
        let cinfo ← getConstInfo name
        unless cinfo.hasValue do failC "kind" m!"{name} has no value"
        let rhs := (cinfo.instantiateValueLevelParams! lvls).beta args
        -- definitionally the same predicate, stated at the unfolded term
        let q' := (← kabstract q e).instantiate1 rhs
        let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEvL rhs (← mkEv ls ρ t q'))
        g.assign g'
        r.check g'.mvarId!

/-- Prove a body obligation: directly, or by functional induction; where functional induction
leaves a recursive call without a hypothesis (a call under a lazy argument that is not taken
in that case), by structural induction on an argument. -/
def proveSat (r : RecFns) (g : MVarId) (name : Name) (lvls : List Level) (isEqn recursive : Bool)
    (xs : Array Expr) : TM Unit := do
  unless recursive do return ← proveCases r [g] name lvls isEqn
  let s ← (Lean.Elab.Term.saveState : TermElabM Lean.Elab.Term.SavedState)
  let st0 ← get
  try
    proveCases r (← funInduction g name lvls xs) name lvls isEqn
  catch ex =>
    let msg ← ex.toMessageData.toString
    unless msg.startsWith "[ih]" do throw ex
    for i in [0:xs.size] do
      unless xs[i]!.isFVar do continue
      let ty ← whnf (← inferType xs[i]!)
      let isInd ← match ty.getAppFn with
        | .const n _ => isInductiveName n
        | _ => pure false
      unless isInd do continue
      (s.restore : TermElabM Unit)
      set st0
      try
        proveCases r (← structInduction g xs i) name lvls isEqn
        modify fun st => { st with log := st.log.push s!"ixcc_note\t{name}\tstructural induction on argument {i}" }
        return
      catch _ => continue
    (s.restore : TermElabM Unit)
    set st0
    throw ex

/-- A line on the process's standard error, past the capture of a command's output: progress
of a long proof. -/
def progressLine (s : String) : IO Unit := do
  try
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn s
    h.flush
  catch _ => pure ()

/-- What the statement of a constant's theorem is made of. -/
structure SatInfo where
  name : Name
  cid : Nat
  isEqn : Bool
  lams : Nat
  stmt : Expr
  nBinders : Nat
  /-- for each argument position, the index of its binder (none for a mode) -/
  argBinder : Array (Option Nat)
  deriving Inhabited

/-- The statement of a constant's theorem, without its proof. -/
def satInfo (r : RecFns) (name : Name) (lvls : List Level) : TM SatInfo := do
  let ctx ← read
  let lvNats ← levelNats name lvls
  let cid ← cidOf name
  let isEqn ← hasFact "eqn" cid
  unless isEqn || (← hasFact "def" cid) do
    failC "kind" m!"{name} (constant {cid}) has no equation or definition row"
  let bName := ctx.ns ++ Name.mkSimple s!"B_{cid}"
  let some (.defnInfo bInfo) := (← getEnv).find? bName | failC "meta" m!"no term {bName}"
  let (n, inner) := peelSrcLams bInfo.value
  let iName := ctx.ns ++ Name.mkSimple s!"I_{cid}"
  unless (← getEnv).contains iName do
    addDecl (.defnDecl { name := iName, levelParams := [], type := termTy, value := inner,
                         hints := .abbrev, safety := .safe })
  let cinfo ← getConstInfo name
  let ty := cinfo.type.instantiateLevelParams cinfo.levelParams lvls
  let shape? ← matcherShape? name ty
  let lsE := toExpr lvNats
  let unused := (Array.range n).map fun i => !srcOccurs 100000 (n - 1 - i) inner
  withLCtx {} {} do
    withLocalDeclD `P programTy fun P =>
    withLocalDeclD `H (mkApp (mkConst (ctx.ns ++ `Facts)) P) fun H =>
    withReader (fun c => { c with P := P, H := H, selfs := #[] }) do
      satTelescope r name shape? unused n ty #[] #[] #[] fun binders xs qs resTy => do
        let e := mkAppN (mkConst name lvls) xs
        let qres := mkApp (← r.relOf resTy) e
        let body := mkApp6 (mkConst ``IxCC.Translate.BodyOK) P lsE qres (mkConst iName)
          (← mkListLit predTy qs.toList) (← mkListLit slotTy [])
        let stmt ← mkForallFVars (#[P, H] ++ binders) (← mkEvL e body)
        let argBinder := xs.map fun x => binders.findIdx? (· == x)
        return { name, cid, isEqn, lams := n, stmt, nBinders := binders.size, argBinder }

/-- The functions defined together with `name` that the closure reaches. -/
def cycleMembers (name : Name) : TM (Array Name) := do
  let ctx ← read
  let all := match (← getConstInfo name) with
    | .defnInfo d => d.all
    | .opaqueInfo d => d.all
    | _ => [name]
  if all.length ≤ 1 then return #[name]
  let mut out : Array Name := #[]
  for n in all do
    if let some c := ctx.cids[n.toString (escape := false)]? then
      if (← hasFact "eqn" c) || (← hasFact "def" c) then out := out.push n
  return out

def withHyps {α : Type} : List (Name × Expr) → Array Expr → (Array Expr → TM α) → TM α
  | [], acc, k => k acc
  | (n, ty) :: rest, acc, k => withLocalDeclD n ty fun h => withHyps rest (acc.push h) k

/-- The `j`-th conjunct of a right-nested conjunction of `k`. -/
def conjProj (k j : Nat) (h : Expr) : MetaM Expr := do
  let mut cur := h
  for _ in [0:j] do
    cur ← mkAppM ``And.right #[cur]
  if j + 1 < k then mkAppM ``And.left #[cur] else pure cur

def mkConj : List Expr → Expr
  | [] => mkConst ``True
  | [p] => p
  | p :: ps => mkApp2 (mkConst ``And) p (mkConj ps)

def mkConjIntro : List Expr → MetaM Expr
  | [] => pure (mkConst ``True.intro)
  | [p] => pure p
  | p :: ps => do mkAppM ``And.intro #[p, ← mkConjIntro ps]

/-- Check whether `fvar` is scrutinized by a `.casesOn`/`.rec`/`.match_` inside `e`. -/
def fvarMatchedIn (fvar : Expr) (e : Expr) : Bool :=
  (e.find? fun sub =>
    if sub.isApp then
      match sub.getAppFn.constName? with
      | some fn =>
        let s := fn.toString
        (fn == ``Nat.casesOn || fn == ``Nat.rec || s.endsWith ".casesOn" ||
          (s.splitOn ".match_").length > 1) &&
          sub.getAppArgs.any (· == fvar)
      | none => false
    else false).isSome

/-- Whether a cycle member scrutinizes its recursion `Nat` argument in its unfold equation or body. -/
def memberMatchesRecArg (info : SatInfo) (lvls : List Level) (recBinderIdx : Nat) : MetaM Bool := do
  let some argPos := info.argBinder.findIdx? (· == some recBinderIdx) | return false
  let rhsAndArg? : Option (Expr × Expr) ← do
    if info.isEqn then
      match ← getUnfoldEqnFor? info.name (nonRec := true) with
      | some eqn =>
        let eqnTy := ((← getConstInfo eqn).instantiateTypeLevelParams lvls)
        forallTelescope eqnTy fun _ body => do
          match body.eq? with
          | some (_, lhs, rhs) =>
            match lhs.getAppArgs[argPos]? with
            | some fv => pure (some (rhs, fv))
            | none => pure none
          | none => pure none
      | none => pure none
    else
      match (← getConstInfo info.name).value? with
      | some v =>
        let v := v.instantiateLevelParams (← getConstInfo info.name).levelParams lvls
        lambdaTelescope v fun xs body => do
          match xs[argPos]? with
          | some fv => pure (some (body, fv))
          | none => pure none
      | none => pure none
  match rhsAndArg? with
  | some (rhs, fv) => return fvarMatchedIn fv rhs
  | none => return false

/-- Order cycle members so fuel-matching members come first, followed by remaining members
topologically sorted by their inter-member call dependencies (callees before callers). -/
def orderCycleMembers (ns : Name) (infos : Array SatInfo) (lvls : List Level)
    (recIdx : Array Nat) (measure : Array Bool) : MetaM (List Nat × Array Expr) := do
  let k := infos.size
  let mut bVals : Array Expr := #[]
  let mut isFuelMatcher : Array Bool := #[]
  for i in [0:k] do
    let bName := ns ++ Name.mkSimple s!"B_{infos[i]!.cid}"
    let bVal := match (← getEnv).find? bName with
      | some (.defnInfo d) => d.value
      | _ => mkConst ``True
    bVals := bVals.push bVal
    let fm ← if measure[i]! then pure false
      else memberMatchesRecArg infos[i]! lvls recIdx[i]!
    isFuelMatcher := isFuelMatcher.push fm
  let mut emitted : Array Bool := Array.replicate k false
  let mut order : Array Nat := #[]
  for i in [0:k] do
    if isFuelMatcher[i]! then
      order := order.push i
      emitted := emitted.set! i true
  let mut progress := true
  while progress && order.size < k do
    progress := false
    for i in [0:k] do
      if emitted[i]! then continue
      let mut ready := true
      for j in [0:k] do
        if j != i && !emitted[j]! && srcMentions bVals[i]! infos[j]!.cid then
          ready := false
          break
      if ready then
        order := order.push i
        emitted := emitted.set! i true
        progress := true
  for i in [0:k] do
    if !emitted[i]! then order := order.push i
  return (order.toList, bVals)

/-- The theorems of functions defined by mutual structural recursion on a `Nat` (a fuel): one
joint statement, by strong induction on that argument, each body run once with the others'
statements at smaller arguments (and earlier same-rank members at the same argument) as hypotheses;
then each function's theorem by projection, in the same form as any other constant's. -/
def genCycle (r : RecFns) (members : Array Name) (lvls : List Level) : TM Unit := do
  let ctx ← read
  let lvNats ← levelNats members[0]! lvls
  let t0 ← IO.monoMsNow
  let spent0 := (← get).spent
  let mut infos : Array SatInfo := #[]
  for name in members do
    infos := infos.push (← satInfo r name lvls)
  -- the argument to induct on: the structural one, or the first `Nat` (a fuel)
  let mut recIdx : Array Nat := #[]
  -- a structural argument that is not a number: the induction is on its size
  let mut measure : Array Bool := #[]
  for info in infos do
    let sPos := (Lean.Elab.Structural.eqnInfoExt.find? (← getEnv) info.name).map (·.recArgPos)
    let j ← forallBoundedTelescope info.stmt (some (info.nBinders + 2)) fun bs _ => do
      match sPos with
      | some p =>
        match info.argBinder[p]? with
        | some (some k) => pure k
        | _ => failC "cycle" m!"no binder for the recursion argument of {info.name}"
      | none =>
        let mut found : Option Nat := none
        for ab in info.argBinder do
          if let some k := ab then
            if found.isNone then
              if (← whnfR (← inferType bs[k + 2]!)).isConstOf ``Nat then found := some k
        match found with
        | some k => pure k
        | none => failC "wfmutual" m!"{info.name}: no Nat argument to induct on"
    recIdx := recIdx.push j
    let isNat ← forallBoundedTelescope info.stmt (some (info.nBinders + 2)) fun bs _ => do
      return (← whnfR (← inferType bs[j + 2]!)).isConstOf ``Nat
    measure := measure.push (!isNat)
  let k := infos.size
  let (order, bVals) ← orderCycleMembers ctx.ns infos lvls recIdx measure
  let natE := mkConst ``Nat
  let mut notes : Array String := #[]
  let (stmt, proof, memberMs) ← withLCtx {} {} do
    withLocalDeclD `P programTy fun P =>
    withLocalDeclD `H (mkApp (mkConst (ctx.ns ++ `Facts)) P) fun H => do
      let mut conjs : Array Expr := #[]
      for i in [0:k] do
        let info := infos[i]!
        let st := (info.stmt.bindingBody!.instantiate1 P).bindingBody!.instantiate1 H
        let c ← forallBoundedTelescope st (some info.nBinders) fun bs goal => do
          let j := recIdx[i]!
          let some bj := bs[j]? | failC "cycle" "recursion binder out of range"
          if measure[i]! then
            withLocalDeclD `n natE fun nv => do
              let sz ← mkAppM ``SizeOf.sizeOf #[bj]
              mkLambdaFVars #[nv] (← mkForallFVars bs (← mkArrow (← mkEq sz nv) goal))
          else
            let others := (bs.extract 0 j) ++ (bs.extract (j + 1) bs.size)
            mkLambdaFVars #[bj] (← mkForallFVars others goal)
        conjs := conjs.push c
      let jointAt (m : Expr) : Expr := mkConj (conjs.toList.map fun c => (mkApp c m).headBeta)
      withLocalDeclD `n natE fun n => do
        let J ← mkLambdaFVars #[n] (jointAt n)
        let ihTy ← withLocalDeclD `m natE fun m => do
          mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, n]) (jointAt m))
        withLocalDeclD `ih ihTy fun ih => do
          let mut hyps : List (Name × Expr) := []
          let mut hypPrfs : Array Expr := #[]
          for i in [0:k] do
            let (ty, prf) ← withLocalDeclD `m natE fun m => do
              withLocalDeclD `hlt (← mkAppM ``LT.lt #[m, n]) fun hlt => do
                let p ← conjProj k i (mkApp2 ih m hlt)
                let ty ← mkForallFVars #[m, hlt] ((mkApp conjs[i]! m).headBeta)
                return (ty, ← mkLambdaFVars #[m, hlt] p)
            hyps := hyps ++ [(Name.mkSimple s!"ixih{i}", ty)]
            hypPrfs := hypPrfs.push prf
          let (body, ms) ← withHyps hyps #[] fun hs => do
            let selfs := infos.map fun info => (info.name, lvls, info.stmt)
            let rec proveMembers (rem : List Nat) (doneCount : Nat)
                (acc : Std.HashMap Nat Expr) (accMs : Std.HashMap Nat Nat) :
                TM (Expr × Array Nat) := do
              match rem with
              | [] =>
                let prfList := (List.range k).map fun i => acc[i]!
                let msArr := (Array.range k).map fun i => accMs.getD i 0
                return (← mkConjIntro prfList, msArr)
              | i :: rest =>
                let info := infos[i]!
                let tm0 ← IO.monoMsNow
                (progressLine s!"ixcc_progress\tcycle of {members[0]!}\tmember {doneCount + 1}/{k}\t{info.name}" : IO Unit)
                let sp0 := (← get).spent
                let conjTy := (mkApp conjs[i]! n).headBeta
                let g ← mkFreshExprSyntheticOpaqueMVar conjTy
                let (xs, g') ← g.mvarId!.introN
                  (if measure[i]! then info.nBinders + 1 else info.nBinders - 1)
                g'.withContext do
                  -- relation variables follow their type variables
                  for j in [1:xs.size] do
                    let d ← xs[j]!.getDecl
                    if isRelVarName d.userName then
                      modify fun st => { st with rels := st.rels.insert xs[j - 1]! (mkFVar xs[j]!) }
                  withReader (fun c => { c with P := P, H := H, selfs := selfs }) do
                    let selfRec := srcMentions bVals[i]! info.cid
                    if !selfRec then
                      proveCases r [g'] info.name lvls info.isEqn
                    else
                      let s ← (Lean.Elab.Term.saveState : TermElabM Lean.Elab.Term.SavedState)
                      let st0 ← get
                      try
                        proveCases r [g'] info.name lvls info.isEqn
                      catch ex =>
                        let msg ← ex.toMessageData.toString
                        unless msg.startsWith "[ih]" do throw ex
                        let xsE := xs.map mkFVar
                        -- prioritize inductive arguments that are matched in the member's body
                        let mut candIdxs : Array Nat := #[]
                        let mut otherIdxs : Array Nat := #[]
                        for idxX in [0:xsE.size] do
                          let xTy ← whnf (← inferType xsE[idxX]!)
                          if (← isProp xTy) || (← isTypeLike xTy) then continue
                          let isInd ← match xTy.getAppFn with
                            | .const nm _ => isInductiveName nm
                            | _ => pure false
                          unless isInd do continue
                          let matched ← do
                            let bIdx := if idxX < recIdx[i]! then idxX else idxX + 1
                            if measure[i]! then pure false
                            else memberMatchesRecArg info lvls bIdx
                          if matched then candIdxs := candIdxs.push idxX
                          else otherIdxs := otherIdxs.push idxX
                        let mut solved := false
                        for idxX in (candIdxs ++ otherIdxs) do
                          (s.restore : TermElabM Unit)
                          set st0
                          try
                            proveCases r (← structInduction g' xsE idxX) info.name lvls info.isEqn
                            modify fun st => { st with log := st.log.push s!"ixcc_note\t{info.name}\tcycle inner structural induction on argument {idxX}" }
                            solved := true
                            break
                          catch _ => continue
                        unless solved do
                          (s.restore : TermElabM Unit)
                          set st0
                          throw ex
                let prf ← instantiateMVars g
                if prf.hasExprMVar then failC "meta" m!"{info.name}: the proof has unassigned goals"
                let tm1 ← IO.monoMsNow
                let dur := tm1 - tm0 - ((← get).spent - sp0)
                (progressLine s!"ixcc_progress\tmember {info.name}\tms={dur}\twith_callees_ms={tm1 - tm0}" : IO Unit)
                withLocalDeclD (Name.mkSimple s!"ixcur{i}") conjTy fun hcur => do
                  let (restBody, msArr) ← proveMembers rest (doneCount + 1) (acc.insert i hcur) (accMs.insert i dur)
                  return (mkApp (← mkLambdaFVars #[hcur] restBody) prf, msArr)
            let (conjBody, ms) ← proveMembers order 0 {} {}
            return (← mkLambdaFVars hs conjBody, ms)
          let step ← mkLambdaFVars #[n, ih] (mkAppN body hypPrfs)
          let stmt ← mkForallFVars #[P, H, n] (jointAt n)
          let proof ← mkLambdaFVars #[P, H] (apC ``IxCC.Translate.nat_strong #[J, step])
          return (stmt, proof, ms)
  let t1 ← IO.monoMsNow
  let tc ← IO.monoMsNow
  let cycName := ctx.ns ++ `sat ++ `cycle ++ members[0]!
  errLine s!"ixcc_progress\tcycle of {members[0]!}\tall members traversed, to the kernel"
  addChecked m!"cycle of {members[0]!}" cycName stmt proof
  let t2 ← IO.monoMsNow
  -- each member's theorem
  for i in [0:k] do
    let info := infos[i]!
    let thmName := satName ctx.ns info.name lvNats
    let prf ← withLCtx {} {} do
      withLocalDeclD `P programTy fun P =>
      withLocalDeclD `H (mkApp (mkConst (ctx.ns ++ `Facts)) P) fun H => do
        let st := (info.stmt.bindingBody!.instantiate1 P).bindingBody!.instantiate1 H
        forallBoundedTelescope st (some info.nBinders) fun bs _ => do
          let j := recIdx[i]!
          if measure[i]! then
            let sz ← mkAppM ``SizeOf.sizeOf #[bs[j]!]
            let h ← conjProj k i (mkApp3 (mkConst cycName) P H sz)
            mkLambdaFVars (#[P, H] ++ bs) (mkApp (mkAppN h bs) (← mkEqRefl sz))
          else
            let h ← conjProj k i (mkApp3 (mkConst cycName) P H bs[j]!)
            let others := (bs.extract 0 j) ++ (bs.extract (j + 1) bs.size)
            mkLambdaFVars (#[P, H] ++ bs) (mkAppN h others)
    addChecked m!"{info.name} (from its block)" thmName info.stmt prf
    notes := notes.push s!"ixcc_sat\t{info.name}\tcid={info.cid}\tlams={info.lams}\trec=cycle\telab_ms={memberMs[i]!}\tcheck_ms=0\tkernel_ms=0"
  let t3 ← IO.monoMsNow
  let nested := (← get).spent - spent0
  let line := s!"ixcc_cycle\t{members[0]!}\tsize={k}\telab_ms={t1 - t0 - nested}\tcheck_ms={tc - t1}\tkernel_ms={t2 - tc}\tproj_ms={t3 - t2}"
  modify fun st => { st with spent := spent0 + (t3 - t0), log := (st.log ++ notes).push line }

def genSatCore (r : RecFns) (name : Name) (lvls : List Level) : TM Name := do
  let ctx ← read
  let lvNats ← levelNats name lvls
  let thmName := satName ctx.ns name lvNats
  if (← getEnv).contains thmName then return thmName
  let members ← cycleMembers name
  if members.size > 1 then
    -- the block is proved together, under the limit of its members together; its failure is
    -- every member's
    try
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := c.maxHeartbeats * members.size }) do
          genCycle r members lvls
    catch ex =>
      for m in members do
        let fn := ctx.ns ++ `failed ++ m
        unless (← getEnv).contains fn do
          let decl : DefinitionVal :=
            { name := fn, levelParams := [], type := mkConst ``String, value := mkStrLit "cycle",
              hints := .abbrev, safety := .safe }
          addDecl (.defnDecl decl)
      throw ex
    unless (← getEnv).contains thmName do failC "cycle" m!"{name}: no theorem from its cycle"
    return thmName
  let cid ← cidOf name
  let isEqn ← hasFact "eqn" cid
  unless isEqn || (← hasFact "def" cid) do
    failC "kind" m!"{name} (constant {cid}) has no equation or definition row"
  let t0 ← IO.monoMsNow
  let spent0 := (← get).spent
  let bName := ctx.ns ++ Name.mkSimple s!"B_{cid}"
  let some (.defnInfo bInfo) := (← getEnv).find? bName | failC "meta" m!"no term {bName}"
  let (n, inner) := peelSrcLams bInfo.value
  let iName := ctx.ns ++ Name.mkSimple s!"I_{cid}"
  unless (← getEnv).contains iName do
    addDecl (.defnDecl { name := iName, levelParams := [], type := termTy, value := inner,
                         hints := .abbrev, safety := .safe })
  let cinfo ← getConstInfo name
  let ty := cinfo.type.instantiateLevelParams cinfo.levelParams lvls
  let shape? ← matcherShape? name ty
  let lsE := toExpr lvNats
  let recursive := srcMentions bInfo.value cid
  let unused := (Array.range n).map fun i => !srcOccurs 100000 (n - 1 - i) inner
  let (stmt, proof) ← withLCtx {} {} do
    withLocalDeclD `P programTy fun P =>
    withLocalDeclD `H (mkApp (mkConst (ctx.ns ++ `Facts)) P) fun H =>
    withReader (fun c => { c with P := P, H := H, selfs := #[] }) do
      satTelescope r name shape? unused n ty #[] #[] #[] fun binders xs qs resTy => do
        let e := mkAppN (mkConst name lvls) xs
        let qres := mkApp (← r.relOf resTy) e
        let body := mkApp6 (mkConst ``IxCC.Translate.BodyOK) P lsE qres (mkConst iName)
          (← mkListLit predTy qs.toList) (← mkListLit slotTy [])
        let goalTy ← mkEvL e body
        let stmt ← mkForallFVars (#[P, H] ++ binders) goalTy
        let g ← mkFreshExprSyntheticOpaqueMVar goalTy
        withReader (fun c => { c with selfs := #[(name, lvls, stmt)] }) do
          proveSat r g.mvarId! name lvls isEqn recursive xs
        let prf ← instantiateMVars g
        if prf.hasExprMVar then failC "meta" m!"{name}: the proof has unassigned goals"
        return (stmt, ← mkLambdaFVars (#[P, H] ++ binders) prf)
  let t1 ← IO.monoMsNow
  let tc ← IO.monoMsNow
  addChecked m!"{name}" thmName stmt proof
  let t2 ← IO.monoMsNow
  let nested := (← get).spent - spent0
  let line := s!"ixcc_sat\t{name}\tcid={cid}\tlams={n}\trec={recursive}\telab_ms={t1 - t0 - nested}\tcheck_ms={tc - t1}\tkernel_ms={t2 - tc}"
  modify fun st => { st with spent := spent0 + (t2 - t0), log := st.log.push line }
  return thmName

/-- The theorem of a constant; a failure is tagged with the constant it arose in. -/
def genSatStep (r : RecFns) (name : Name) (lvls : List Level) : TM Name := do
  if (← getEnv).contains ((← read).ns ++ `failed ++ name) then
    throwError "[dep] {name} failed before ⟪{name.toString (escape := false)}⟫"
  if (← read).selfs.any (fun (n, _, _) => n == name) then
    failC "cycle" m!"{name} is used as a value inside its own recursion"
  try timed s!"theorem of {name}" (genSatCore r name lvls)
  catch ex =>
    let msg ← ex.toMessageData.toString
    if (msg.splitOn "⟪").length > 1 then throw ex
    else throwError "{msg} ⟪{name.toString (escape := false)}⟫"

/-- The functions at a fuel. -/
def mkRec : Nat → RecFns
  | 0 =>
    { synth := fun _ _ _ _ => failC "fuel" "out of fuel"
      check := fun _ => failC "fuel" "out of fuel"
      relOf := fun _ => failC "fuel" "out of fuel"
      genSat := fun _ _ => failC "fuel" "out of fuel"
      pw := fun _ _ _ _ _ _ => failC "fuel" "out of fuel" }
  | n + 1 =>
    let r := mkRec n
    { synth := synthStep r, check := checkStep r, relOf := relOfStep r, genSat := genSatStep r
      pw := synthPW r 64 }

/-- The name table of a dumped slice. -/
def loadCids (ns : Name) : MetaM (Std.HashMap String Nat) := do
  let some (.defnInfo d) := (← getEnv).find? (ns ++ `cidTable)
    | throwError "[meta] no name table {ns ++ `cidTable}"
  let mut out : Std.HashMap String Nat := {}
  for e in (← listElems d.value) do
    unless e.isAppOfArity ``Prod.mk 4 do throwError "[meta] bad name table entry {e}"
    let .lit (.strVal s) := e.getArg! 2 | throwError "[meta] bad name {e}"
    let some c := (e.getArg! 3).nat? | throwError "[meta] bad number {e}"
    out := out.insert s c
  return out

def runTM {α : Type} (ns : Name) (x : RecFns → TM α) : TermElabM (α × Array String) := do
  let cids ← loadCids ns
  let ctx : Ctx := { ns, P := mkConst ``True, H := mkConst ``True, cids }
  let (a, st) ← (x (mkRec 4000)).run ctx |>.run {}
  return (a, st.log)

/-- A constant by its printed name: numeric components are numbers (private names). -/
def nameOfString (s : String) : Name :=
  (s.splitOn ".").foldl (fun n part =>
    match part.toNat? with
    | some k => .num n k
    | none => .str n part) .anonymous

/-- The class of a failure: the bracketed word its message starts with. -/
def classOf (msg : String) : String :=
  if msg.startsWith "[" then ((msg.drop 1).toString.splitOn "]").head!
  else if (msg.splitOn "heartbeats").length > 1 then "timeout"
  else if (msg.splitOn "recursion depth").length > 1 then "depth"
  else "error"

end Gen

open Lean.Elab.Command in
/-- `ixcc_rel NS T`: define the relation `NS.rel.T` of the inductive type `T`. -/
elab "ixcc_rel " ns:ident t:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let (rn, _) ← liftTermElabM <| Gen.runTM ns.getId fun r => Gen.ensureIndRel r name
  logInfo m!"ixcc_rel\t{name}\t{rn}"

/-- `ixcc_cid% NS f`: the number of the constant `f` in the slice `NS`. -/
elab "ixcc_cid% " ns:ident f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let cids ← Gen.loadCids ns.getId
  match cids[name.toString (escape := false)]? with
  | some c => return mkNatLit c
  | none => throwError "{name} is not in the slice {ns.getId}"

/-- `ixcc_fact% NS H f`: the fact of `f`'s row, from the facts `H : NS.Facts P`. -/
elab "ixcc_fact% " ns:ident h:term:max f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let H ← Lean.Elab.Term.elabTerm h none
  let HT ← whnfR (← inferType H)
  let P := HT.appArg!
  let (prf, _) ← Gen.runTM ns.getId fun _ =>
    withReader (fun c => { c with P := P, H := H }) do
      let c ← Gen.cidOf name
      let some row ← Gen.rowOf c | throwError "{name} has no row in {ns.getId}"
      Gen.fact (Gen.rowKind row) c
  return prf

open Lean.Elab.Command in
/-- `ixcc_prims NS`: the specifications of the pinned binary `Nat` primitives present in the slice
`NS`, each from the core's lemma for a binary primitive and the operation's meaning on literals;
and the relation of `Bool`, which the comparisons return. -/
elab "ixcc_prims " ns:ident : command => do
  let nsName := ns.getId
  let cids ← liftTermElabM <| Gen.loadCids nsName
  let boolRel := mkIdent (nsName ++ `rel ++ `Bool)
  let relBoolOf := mkIdent (nsName ++ `hand ++ `relBool_of)
  let facts := mkIdent (nsName ++ `Facts)
  let man := mkIdent (nsName ++ `manifest)
  elabCommand (← `(ixcc_rel $ns Bool))
  elabCommand (← `(theorem $relBoolOf (P : IxCC.Src.Program) (b : Bool) :
      $boolRel P b (IxCC.Src.Value.con
        (if b then IxCC.Translate.Manifest.boolT $man else IxCC.Translate.Manifest.boolF $man)
        [] [] []) := by
    cases b
    · exact Exists.intro [] (Exists.intro [] (Exists.intro []
        (And.intro rfl (And.intro rfl True.intro))))
    · exact Exists.intro [] (Exists.intro [] (Exists.intro []
        (And.intro rfl (And.intro rfl True.intro))))))
  let natOps : List (Name × Name × Name) := [
    (`Nat.add, ``IxCC.Src.PrimOp.add, ``IxCC.Translate.eval2_add),
    (`Nat.sub, ``IxCC.Src.PrimOp.sub, ``IxCC.Translate.eval2_sub),
    (`Nat.mul, ``IxCC.Src.PrimOp.mul, ``IxCC.Translate.eval2_mul),
    (`Nat.div, ``IxCC.Src.PrimOp.div, ``IxCC.Translate.eval2_div),
    (`Nat.mod, ``IxCC.Src.PrimOp.mod, ``IxCC.Translate.eval2_mod),
    (`Nat.pow, ``IxCC.Src.PrimOp.pow, ``IxCC.Translate.eval2_pow),
    (`Nat.gcd, ``IxCC.Src.PrimOp.gcd, ``IxCC.Translate.eval2_gcd),
    (`Nat.land, ``IxCC.Src.PrimOp.land, ``IxCC.Translate.eval2_land),
    (`Nat.lor, ``IxCC.Src.PrimOp.lor, ``IxCC.Translate.eval2_lor),
    (`Nat.xor, ``IxCC.Src.PrimOp.xor, ``IxCC.Translate.eval2_xor),
    (`Nat.shiftLeft, ``IxCC.Src.PrimOp.shiftLeft, ``IxCC.Translate.eval2_shiftLeft),
    (`Nat.shiftRight, ``IxCC.Src.PrimOp.shiftRight, ``IxCC.Translate.eval2_shiftRight)]
  for (f, op, lem) in natOps do
    unless cids.contains (f.toString (escape := false)) do continue
    let thm := mkIdent (nsName ++ `hand ++ f)
    let fI := mkIdent (`_root_ ++ f)
    let opI := mkIdent op
    let lemI := mkIdent lem
    elabCommand (← `(theorem $thm (P : IxCC.Src.Program) (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (a : Nat) (s : IxCC.Src.Slot),
          IxCC.Translate.SlotQ P (IxCC.Translate.RNat a) s → IxCC.Translate.AppQ P fv s
            (fun fv' => ∀ (b : Nat) (s' : IxCC.Src.Slot),
              IxCC.Translate.SlotQ P (IxCC.Translate.RNat b) s' →
                IxCC.Translate.AppQ P fv' s' (IxCC.Translate.RNat ($fI a b)))) :=
      IxCC.Translate.EvC.prim2 (op := $opI) (ixcc_fact% $ns H $fI) rfl fun a b =>
        ⟨_, IxCC.Translate.primValue_nat (op := $opI) (f := $fI) rfl $lemI a b, rfl⟩))
    logInfo m!"ixcc_prim\t{f}"
  let boolOps : List (Name × Name × Name) := [
    (`Nat.beq, ``IxCC.Src.PrimOp.beq, ``IxCC.Translate.eval2_beq),
    (`Nat.ble, ``IxCC.Src.PrimOp.ble, ``IxCC.Translate.eval2_ble)]
  for (f, op, lem) in boolOps do
    unless cids.contains (f.toString (escape := false)) do continue
    let thm := mkIdent (nsName ++ `hand ++ f)
    let fI := mkIdent (`_root_ ++ f)
    let opI := mkIdent op
    let lemI := mkIdent lem
    elabCommand (← `(theorem $thm (P : IxCC.Src.Program) (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (a : Nat) (s : IxCC.Src.Slot),
          IxCC.Translate.SlotQ P (IxCC.Translate.RNat a) s → IxCC.Translate.AppQ P fv s
            (fun fv' => ∀ (b : Nat) (s' : IxCC.Src.Slot),
              IxCC.Translate.SlotQ P (IxCC.Translate.RNat b) s' →
                IxCC.Translate.AppQ P fv' s' ($boolRel P ($fI a b)))) :=
      IxCC.Translate.EvC.prim2 (op := $opI) (ixcc_fact% $ns H $fI) rfl fun a b =>
        ⟨_, IxCC.Translate.primValue_bool (op := $opI) (f := $fI) (IxCC.Translate.Facts.bool H)
          rfl $lemI a b, $relBoolOf P _⟩))
    logInfo m!"ixcc_prim\t{f}"

open Lean.Elab.Command in
/-- `ixcc_words NS`: the specifications of the word operations present in the slice `NS`. For
each word type: that its generated relation is the tower SrcEval reads (`NS.hand.wN_of`,
`NS.hand.wN_to`); for each operation, a theorem `NS.hand.f` from the core's lemma for a word
operation, the row of the operation, and the library's fact about the number of the result. -/
elab "ixcc_words " ns:ident : command => do
  let nsName := ns.getId
  let cids ← liftTermElabM <| Gen.loadCids nsName
  let has (n : Name) : Bool := cids.contains (n.toString (escape := false))
  let hasWord (n : Name) : CommandElabM Bool := do
    match cids[n.toString (escape := false)]? with
    | none => return false
    | some c =>
      let (ok, _) ← liftTermElabM <| Gen.runTM nsName fun _ => Gen.hasFact "word" c
      return ok
  let facts := mkIdent (nsName ++ `Facts)
  let relOf (ty : Name) := mkIdent (nsName ++ `rel ++ ty)
  let ofOf (ty : Name) := mkIdent (nsName ++ `hand ++ ty ++ `word_of)
  let toOf (ty : Name) := mkIdent (nsName ++ `hand ++ ty ++ `word_to)
  let rootI (n : Name) := mkIdent (`_root_ ++ n)
  unless has `BitVec.ofFin && has `Fin.mk do return
  let wordTypes : List Name := [`UInt8, `UInt16, `UInt32, `UInt64]
  for ty in wordTypes do
    unless has (ty ++ `ofBitVec) do continue
    let tyI := rootI ty
    let ctorI := rootI (ty ++ `ofBitVec)
    let relI := relOf ty
    elabCommand (← `(ixcc_rel $ns $(mkIdent ty)))
    elabCommand (← `(theorem $(ofOf ty) (P : IxCC.Src.Program) (y : $tyI) (v : IxCC.Src.Value)
        (h : $relI P y v) :
        IxCC.Translate.WordR (ixcc_cid% $ns $ctorI) (ixcc_cid% $ns _root_.BitVec.ofFin)
          (ixcc_cid% $ns _root_.Fin.mk) y.toNat v := by
      obtain ⟨⟨⟨n, hn⟩⟩⟩ := y
      exact IxCC.Translate.WordR.of_tower h))
    elabCommand (← `(theorem $(toOf ty) (P : IxCC.Src.Program) (y : $tyI) (v : IxCC.Src.Value)
        (h : IxCC.Translate.WordR (ixcc_cid% $ns $ctorI) (ixcc_cid% $ns _root_.BitVec.ofFin)
          (ixcc_cid% $ns _root_.Fin.mk) y.toNat v) : $relI P y v := by
      obtain ⟨⟨⟨n, hn⟩⟩⟩ := y
      exact IxCC.Translate.WordR.to_tower h))
    logInfo m!"ixcc_word_rel\t{ty}"
  -- a word to its number
  for ty in wordTypes do
    let f := ty ++ `toNat
    unless (← hasWord f) && has (ty ++ `ofBitVec) do continue
    let fI := rootI f
    elabCommand (← `(theorem $(mkIdent (nsName ++ `hand ++ f)) (P : IxCC.Src.Program)
        (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (x : $(rootI ty))
          (s : IxCC.Src.Slot), IxCC.Translate.SlotQ P ($(relOf ty) P x) s →
            IxCC.Translate.AppQ P fv s (IxCC.Translate.RNat ($fI x))) :=
      have hw := ixcc_fact% $ns H $fI
      IxCC.Translate.EvC.word1 hw.1 rfl fun x v hv =>
        ⟨_, IxCC.Translate.wordValue_toNat hw.2.1 hw.2.2.1 hw.2.2.2.1 ($(ofOf ty) P x v hv)
          x.toBitVec.isLt, rfl⟩))
    logInfo m!"ixcc_word\t{f}"
  -- a number to a word
  for ty in wordTypes do
    let f := ty ++ `ofNat
    unless (← hasWord f) && has (ty ++ `ofBitVec) do continue
    let fI := rootI f
    elabCommand (← `(theorem $(mkIdent (nsName ++ `hand ++ f)) (P : IxCC.Src.Program)
        (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (n : Nat)
          (s : IxCC.Src.Slot), IxCC.Translate.SlotQ P (IxCC.Translate.RNat n) s →
            IxCC.Translate.AppQ P fv s ($(relOf ty) P ($fI n))) :=
      have hw := ixcc_fact% $ns H $fI
      IxCC.Translate.EvC.word1 hw.1 rfl fun n v hv => by
        have e : v = IxCC.Src.Value.lit n := hv
        subst e
        obtain ⟨r, hr, hwr⟩ :=
          IxCC.Translate.wordValue_ofNat (w := _) hw.2.1 hw.2.2.1 hw.2.2.2.1 n
        exact ⟨r, hr, $(toOf ty) P ($fI n) r hwr⟩))
    logInfo m!"ixcc_word\t{f}"
  -- widening conversions
  let widenOps : List (Name × Name × Name × Name) := [
    (`UInt8, `UInt16, `UInt8.toUInt16, `UInt8.toNat_toUInt16),
    (`UInt8, `UInt32, `UInt8.toUInt32, `UInt8.toNat_toUInt32),
    (`UInt8, `UInt64, `UInt8.toUInt64, `UInt8.toNat_toUInt64),
    (`UInt16, `UInt32, `UInt16.toUInt32, `UInt16.toNat_toUInt32),
    (`UInt16, `UInt64, `UInt16.toUInt64, `UInt16.toNat_toUInt64),
    (`UInt32, `UInt64, `UInt32.toUInt64, `UInt32.toNat_toUInt64)]
  for (tyFrom, tyTo, f, lem) in widenOps do
    unless (← hasWord f) && has (tyFrom ++ `ofBitVec) && has (tyTo ++ `ofBitVec) do continue
    let fI := rootI f
    let lemI := rootI lem
    elabCommand (← `(theorem $(mkIdent (nsName ++ `hand ++ f))
        (P : IxCC.Src.Program) (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (x : $(rootI tyFrom))
          (s : IxCC.Src.Slot), IxCC.Translate.SlotQ P ($(relOf tyFrom) P x) s →
            IxCC.Translate.AppQ P fv s ($(relOf tyTo) P ($fI x))) :=
      have hw := ixcc_fact% $ns H $fI
      IxCC.Translate.EvC.word1 hw.1 rfl fun x v hv => by
        obtain ⟨r, hr, hwr⟩ := IxCC.Translate.wordValue_convert hw.2.1 hw.2.2.1 hw.2.2.2.1
          hw.2.2.2.2 ($(ofOf tyFrom) P x v hv) x.toBitVec.isLt (by decide)
        have e : ($fI x).toNat = x.toNat := by first | exact $lemI x | simp
        exact ⟨r, hr, $(toOf tyTo) P ($fI x) r (by rw [e]; exact hwr)⟩))
    logInfo m!"ixcc_word\t{f}"
  -- narrowing conversions
  let narrowOps : List (Name × Name × Name × Name) := [
    (`UInt16, `UInt8, `UInt16.toUInt8, `UInt16.toNat_toUInt8),
    (`UInt32, `UInt8, `UInt32.toUInt8, `UInt32.toNat_toUInt8),
    (`UInt32, `UInt16, `UInt32.toUInt16, `UInt32.toNat_toUInt16),
    (`UInt64, `UInt8, `UInt64.toUInt8, `UInt64.toNat_toUInt8),
    (`UInt64, `UInt16, `UInt64.toUInt16, `UInt64.toNat_toUInt16),
    (`UInt64, `UInt32, `UInt64.toUInt32, `UInt64.toNat_toUInt32)]
  for (tyFrom, tyTo, f, lem) in narrowOps do
    unless (← hasWord f) && has (tyFrom ++ `ofBitVec) && has (tyTo ++ `ofBitVec) do continue
    let fI := rootI f
    let lemI := rootI lem
    elabCommand (← `(theorem $(mkIdent (nsName ++ `hand ++ f))
        (P : IxCC.Src.Program) (H : $facts P) :
        IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (x : $(rootI tyFrom))
          (s : IxCC.Src.Slot), IxCC.Translate.SlotQ P ($(relOf tyFrom) P x) s →
            IxCC.Translate.AppQ P fv s ($(relOf tyTo) P ($fI x))) :=
      have hw := ixcc_fact% $ns H $fI
      IxCC.Translate.EvC.word1 hw.1 rfl fun x v hv => by
        obtain ⟨r, hr, hwr⟩ := IxCC.Translate.wordValue_convert_narrow hw.2.1 hw.2.2.1 hw.2.2.2.1
          hw.2.2.2.2 ($(ofOf tyFrom) P x v hv) x.toBitVec.isLt (by decide)
        have e : ($fI x).toNat = _ := $lemI x
        exact ⟨r, hr, $(toOf tyTo) P ($fI x) r (by rw [e]; exact hwr)⟩))
    logInfo m!"ixcc_word\t{f}"
  -- binary operations within a width
  let binSpec : List (Name × Name × Name) := [
    (`add, `toNat_add, ``IxCC.Src.WordOp.add),
    (`sub, `toNat_sub, ``IxCC.Src.WordOp.sub),
    (`mul, `toNat_mul, ``IxCC.Src.WordOp.mul),
    (`div, `toNat_div, ``IxCC.Src.WordOp.div),
    (`mod, `toNat_mod, ``IxCC.Src.WordOp.mod),
    (`land, `toNat_and, ``IxCC.Src.WordOp.land),
    (`lor, `toNat_or, ``IxCC.Src.WordOp.lor),
    (`xor, `toNat_xor, ``IxCC.Src.WordOp.xor),
    (`shiftLeft, `toNat_shiftLeft, ``IxCC.Src.WordOp.shiftLeft),
    (`shiftRight, `toNat_shiftRight, ``IxCC.Src.WordOp.shiftRight)]
  for ty in wordTypes do
    unless has (ty ++ `ofBitVec) do continue
    for (opName, lemSuffix, op) in binSpec do
      let f := ty ++ opName
      unless (← hasWord f) do continue
      let opI := mkIdent op
      let fI := rootI f
      let lemI := rootI (ty ++ lemSuffix)
      elabCommand (← `(theorem $(mkIdent (nsName ++ `hand ++ f)) (P : IxCC.Src.Program)
          (H : $facts P) :
          IxCC.Translate.EvC P [] (ixcc_cid% $ns $fI) (fun fv => ∀ (a : $(rootI ty))
            (s : IxCC.Src.Slot), IxCC.Translate.SlotQ P ($(relOf ty) P a) s →
              IxCC.Translate.AppQ P fv s (fun fv' => ∀ (b : $(rootI ty)) (s' : IxCC.Src.Slot),
                IxCC.Translate.SlotQ P ($(relOf ty) P b) s' →
                  IxCC.Translate.AppQ P fv' s' ($(relOf ty) P ($fI a b)))) :=
        have hw := ixcc_fact% $ns H $fI
        IxCC.Translate.EvC.word2 hw.1 rfl fun a b va vb ha hb => by
          obtain ⟨r, hr, hwr⟩ := IxCC.Translate.wordValue_bin (op := $opI) hw.2.1 hw.2.2.1 hw.2.2.2.1 rfl
            ($(ofOf ty) P a va ha) ($(ofOf ty) P b vb hb) a.toBitVec.isLt b.toBitVec.isLt rfl
          have e : ($fI a b).toNat = _ := $lemI a b
          exact ⟨r, hr, $(toOf ty) P ($fI a b) r (by rw [e]; exact hwr)⟩))
      logInfo m!"ixcc_word\t{f}"

open Lean.Elab.Command in
/-- Prove the theorem of one constant at a level instance; log the result. A failure is
recorded as a constant `NS.failed.f`, so that callers fail at once with class `dep`. -/
def satCommand (nsName name : Name) (lvls : List Level) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let failName := nsName ++ `failed ++ name
  if (← getEnv).contains failName then
    logInfo m!"ixcc_fail\t{name}\ttotal_ms=0\t[dep] failed before"
    return
  try
    let (thm, log) ← liftTermElabM <| Gen.runTM nsName fun r => r.genSat name lvls
    for l in log do logInfo l
    logInfo m!"ixcc_ok\t{name}\t{thm}\ttotal_ms={(← IO.monoMsNow) - t0}"
  catch ex =>
    let msg ← ex.toMessageData.toString
    let cls := Gen.classOf msg
    -- the constant the failure arose in
    let origin := match (msg.splitOn "⟪") with
      | [_, rest] => Gen.nameOfString ((rest.splitOn "⟫").head!)
      | _ => name
    let mark (n : Name) : CommandElabM Unit := do
      let fn := nsName ++ `failed ++ n
      unless (← getEnv).contains fn do
        let decl : DefinitionVal :=
          { name := fn, levelParams := [], type := mkConst ``String, value := mkStrLit cls,
            hints := .abbrev, safety := .safe }
        liftCoreM <| addDecl (.defnDecl decl)
    if origin == name then
      logInfo m!"ixcc_fail\t{name}\ttotal_ms={(← IO.monoMsNow) - t0}\t[{cls}] {(msg.take 500)}"
    else
      logInfo m!"ixcc_fail\t{name}\ttotal_ms={(← IO.monoMsNow) - t0}\t[dep] via {origin}: [{cls}] {(msg.take 300)}"
      mark origin
    mark name

open Lean.Elab.Command in
/-- `ixcc_sat NS f`: prove `NS.sat.f` (and what it calls) against the slice `NS`. A failure is
logged with its class and does not stop the file. -/
elab "ixcc_sat " ns:ident f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let cinfo ← getConstInfo name
  unless cinfo.levelParams.isEmpty do
    logInfo m!"ixcc_fail\t{name}\ttotal_ms=0\t[level] universe polymorphic: proved at its call sites"
    return
  satCommand ns.getId name []

open Lean.Elab.Command in
/-- `ixcc_one NS "f" u₁ …`: the same for a constant given by its printed name (private names
included), at the numeral levels `u₁ …`. -/
elab "ixcc_one " ns:ident s:str us:num* : command => do
  let name := Gen.nameOfString s.getString
  unless (← getEnv).contains name do
    logInfo m!"ixcc_fail\t{s.getString}\ttotal_ms=0\t[name] not a constant of the environment"
    return
  satCommand ns.getId name (us.toList.map fun u => Level.ofNat u.getNat)

open Lean.Elab.Command in
/-- `ixcc_uses NS thm`: how many of the slice's generated theorems the theorem `thm` depends on,
by one traversal of its dependencies. The functions the closure reaches are counted from the
source program's references, which include fields of records that nothing projects; what a root
theorem needs is what its proof cites. -/
elab "ixcc_uses " ns:ident t:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let pre := ns.getId ++ `sat
  let mut visited : NameSet := {}
  let mut used : Nat := 0
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      if pre.isPrefixOf n && (ci matches .thmInfo _) then used := used + 1
      let mut deps := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
      for d in deps do
        unless visited.contains d do stack := stack.push d
  let total : Nat := env.constants.fold (init := (0 : Nat)) fun acc n ci =>
    if pre.isPrefixOf n && (ci matches .thmInfo _) then acc + 1 else acc
  logInfo m!"ixcc_uses {root}: {used} of the {total} generated theorems of {ns.getId}"

open Lean.Elab.Command in
/-- `ixcc_axioms NS`: one guard on the axioms of every theorem of the slice `NS` (the generated
`NS.sat.*` and the primitives' `NS.hand.*`): an error if any depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound` or the slice declares an axiom of its own. -/
elab "ixcc_axioms " ns:ident : command => do
  let env := (← getEnv).toKernelEnv
  let pre1 := ns.getId ++ `sat
  let pre2 := ns.getId ++ `hand
  let (roots, declared) := env.constants.fold (init := ((#[] : Array Name), (#[] : Array Name)))
      fun (ts, axs) n ci =>
        if ns.getId.isPrefixOf n && (ci matches .axiomInfo _) then (ts, axs.push n)
        else if (pre1.isPrefixOf n || pre2.isPrefixOf n) && (ci matches .thmInfo _) then
          (ts.push n, axs)
        else (ts, axs)
  unless declared.isEmpty do
    throwError "ixcc_axioms {ns.getId}: declared axioms {declared.qsort Name.lt}"
  -- every constant the theorems depend on, each visited once
  let mut visited : NameSet := {}
  let mut found : Array Name := #[]
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some (.axiomInfo _) => found := found.push n
    | some ci =>
      let mut deps := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
      if let .inductInfo iv := ci then deps := deps ++ iv.ctors.toArray
      for d in deps do
        unless visited.contains d do stack := stack.push d
  let axs := found.qsort Name.lt
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter fun a => !allowed.contains a
  if bad.isEmpty then
    logInfo m!"ixcc_axioms {ns.getId}: {roots.size} theorems, axioms {axs}"
  else
    logError m!"ixcc_axioms {ns.getId}: {roots.size} theorems, axioms outside the allowed three: {bad}"

end IxCC.Translate
