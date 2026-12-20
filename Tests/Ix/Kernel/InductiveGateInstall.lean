import Lean
import Std
import IxCK.Kernel.Inductives.Gate
import IxCK.Kernel.CheckDecl

/-!
# Gate G's fixtures through the inductive installer

The fixtures of `Tests/Ix/Kernel/InductiveGate.lean`, each run twice: as there, the gate
check alone against Lean v4.34.1's pinned verdict; and through the installer's entry
(`Ix.Kernel.checkDeclU`, every gate check at its call point), on the block the fixture hands
Lean. The fixtures are that file's, copied; what changes is that every Lean verdict is taken
in `FixM`, which records the block Lean judged (`Presented`: a declaration given to
`addDecl`, or constants given to `replay`), and `main` then hands that block to the
installer.

The installer gets the block in Source mode (keys are Lean names): the block's types,
constructors and recursors as `.indDecl`, with the stored record fields G1 reads
(`BlockRecords`) from Lean's constants, over an environment translated from the
constants the block reaches in Lean's environment (definitions with their values,
inductives with their blocks' records, recursors as axioms). A declaration Lean rejects
has no recursor; it is handed to the installer with its types and constructors only.

The installer must accept exactly the blocks Lean accepts: a block Lean accepts must be
accepted, a block Lean rejects refused (`.invalid` or `.notImplemented`), except where the
fixture documents a difference by design (`differs`, `installerDiffers`). On a structure-η row the installed
former's capabilities must give η exactly when Lean's kernel proves the η theorem.

`installerDiffers` lists the fixtures whose block Lean accepts and the installer declines,
with the reason. `installCases` adds cases for the installer's own checks: every entry runs the
gate, the stored records are checked (missing, a wrong recursor level count or K flag), Lean's
recursor names, one recursor per member in member order, the role anchors, and the stored
recursor against the generated one (a ζ-expanded recursor; a flipped binder annotation, accepted
since the installed recursor takes its binder annotations from the generated one; levels respelt
equivalently, accepted: a documented difference), Lean's type-annotation consumption (the
`wrap/` cases: accepted blocks whose recursors consume `outParam`, `semiOutParam`, `optParam`
and `autoParam` at parameters, indices, fields and inductive hypotheses' binders, and refused
recursors that keep a wrapper Lean consumes, consume one it keeps, consume below the head, or
make a different choice in a rule than in the type, and a nested block whose auxiliary
recursors consume one, declined), and the projection table of a mutual member
at its own sort.

Run from the repository root:

```
lake -d IxCK env lean --run Tests/Ix/Kernel/InductiveGateInstall.lean
```

`main` prints one row per fixture and exits with 1 when a measured Lean verdict is not the
pinned one, when a gate check's verdict is not the expected one, when the installer's
verdict is not Lean's (outside `differs`), or when a fixture fails to run.
-/

open Lean Meta
open Ix.Kernel.Inductives.Gate

namespace GateInstall

abbrev KE := Ix.Kernel.Expr .source
abbrev KK := Ix.Kernel.Key .source

/-! ## Translation to IxCK's kernel terms -/

def key (n : Name) : KK := .id (Ix.Kernel.Name.ofLeanName n)

def toLeanName : Ix.Kernel.Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (toLeanName p) s
  | .num p n => .num (toLeanName p) n

def tLevel (lps : List Name) : Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ l => .succ (tLevel lps l)
  | .max a b => .max (tLevel lps a) (tLevel lps b)
  | .imax a b => .imax (tLevel lps a) (tLevel lps b)
  | .param n => .param (lps.idxOf n)
  | .mvar _ => .zero

/-- A natural-number literal as constructor applications (up to 64), so that a block's
terms need no literal support in the installer's environment. -/
def natK (n : Nat) : KE :=
  if n ≤ 64 then
    (List.range n).foldl (fun e _ => .app (.const (key ``Nat.succ) []) e) (.const (key ``Nat.zero) [])
  else .lit (.natVal n)

def toK (lps : List Name) : Expr → KE
  | .bvar i => .bvar i
  | .sort l => .sort (tLevel lps l)
  | .const n us => .const (key n) (us.map (tLevel lps))
  | .app f a => .app (toK lps f) (toK lps a)
  | .lam _ t b _ => .lam (toK lps t) (toK lps b) Ix.Kernel.BinderMeta.leanNever
  | .forallE _ t b _ => .forallE (toK lps t) (toK lps b) Ix.Kernel.BinderMeta.leanNever
  | .letE _ t v b nd => .letE (toK lps t) (toK lps v) (toK lps b) { nonDep := nd }
  | .lit (.natVal n) => natK n
  | .lit (.strVal s) => .lit (.strVal s)
  | .mdata _ e => toK lps e
  | .proj s i e => .proj (key s) i (toK lps e)
  | .fvar _ | .mvar _ => .sort .zero

def ofKLevel (lps : List Name) : Ix.Kernel.Level → Level
  | .zero => .zero
  | .succ l => .succ (ofKLevel lps l)
  | .max a b => .max (ofKLevel lps a) (ofKLevel lps b)
  | .imax a b => .imax (ofKLevel lps a) (ofKLevel lps b)
  | .param i => .param (lps.getD i `_)

/-- Back to Lean's terms, for `MetaM`'s reduction. -/
def ofK (lps : List Name) : KE → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (ofKLevel lps l)
  | .const (.id n) us => .const (toLeanName n) (us.map (ofKLevel lps))
  | .app f a => .app (ofK lps f) (ofK lps a)
  | .lam t b _ => .lam `x (ofK lps t) (ofK lps b) .default
  | .forallE t b _ => .forallE `x (ofK lps t) (ofK lps b) .default
  | .letE t v b m => .letE `x (ofK lps t) (ofK lps v) (ofK lps b) m.nonDep
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => .lit (.strVal s)
  | .proj (.id s) i e => .proj (toLeanName s) i (ofK lps e)
  | _ => .sort .zero

/-- The environment's inductive types, as `Nested.lean` asks for them. -/
def lookup (env : Kernel.Environment) (k : KK) : Option (ContainerView .source) :=
  match k with
  | .id n =>
    match env.find? (toLeanName n) with
    | some (.inductInfo v) =>
      let mems := v.all.filterMap fun J =>
        match env.find? J with
        | some (.inductInfo jv) =>
          some { key := key J, type := toK jv.levelParams jv.type
                 ctorTypes := jv.ctors.filterMap fun c => (env.find? c).map (toK jv.levelParams ·.type) }
        | _ => none
      some { nParams := v.numParams, nLvls := v.levelParams.length, members := mems }
    | _ => none
  | _ => none

/-- The level parameters a recursor's type is translated with: IxCK puts a large
eliminator's fresh level after the block's (`Reader.recLps`). -/
def recLps (blockLps : List Name) (rv : RecursorVal) : List Name :=
  match rv.levelParams with
  | u :: rest => if rest == blockLps then blockLps ++ [u] else rv.levelParams
  | [] => []

/-! ## Builders -/

def pi (t b : Expr) : Expr := .forallE `x t b .default
def lam (t b : Expr) : Expr := .lam `x t b .default
def cst (n : Name) (us : List Level := []) : Expr := .const n us
def nat : Expr := cst ``Nat
def prop : Expr := .sort .zero
def ty0 : Expr := .sort (.succ .zero)
def ty1 : Expr := .sort (.succ (.succ .zero))
def ity (n : Name) (type : Expr) (ctors : List (Name × Expr)) : InductiveType :=
  { name := n, type, ctors := ctors.map fun (c, t) => { name := c, type := t } }

def indDecl (lps : List Name) (nP : Nat) (tys : List InductiveType) : Declaration :=
  .inductDecl lps nP tys false

def defnD (name : Name) (type value : Expr) : Declaration :=
  .defnDecl (mkDefinitionValEx name [] type value .abbrev .safe [name])

def ctorTypesOf : Declaration → List Expr
  | .inductDecl _ _ tys _ => tys.flatMap fun t => t.ctors.map (·.type)
  | _ => []

def ctorNamesOf : Declaration → List Name
  | .inductDecl _ _ tys _ => tys.flatMap fun t => t.ctors.map (·.name)
  | _ => []

def memberNames : Declaration → List Name
  | .inductDecl _ _ tys _ => tys.map (·.name)
  | _ => []

def declLps : Declaration → List Name
  | .inductDecl lps _ _ _ => lps
  | _ => []

def declNP : Declaration → Nat
  | .inductDecl _ n _ _ => n
  | _ => 0

/-- `@Eq.{1} α a b` and `@Eq.refl.{1} α a`. -/
def eq1 (α a b : Expr) : Expr := mkAppN (.const ``Eq [.succ .zero]) #[α, a, b]
def refl1 (α a : Expr) : Expr := mkAppN (.const ``Eq.refl [.succ .zero]) #[α, a]

/-- Lean's recursor names (`mk_rec_name`, IC:23-24): `n.rec`, and `first.rec_i` for the
auxiliary types. `Name.str` keeps `rec` after a hygienic name's macro scopes. -/
def recName (n : Name) : Name := .str n "rec"
def auxRecName (first : Name) (i : Nat) : Name := (recName first).appendIndexAfter i

/-! ## The containers the nested cases use, added to `Init` by `main` -/

def containers : List Declaration :=
  let u := Level.param `u
  let ev := cst `GateEv
  let od := cst `GateOd
  [ defnD `GateFL (pi ty0 ty0) (lam ty0 (.app (cst ``List [.zero]) (.bvar 0))),
    indDecl [] 1
      [ ity `GateEv (pi ty0 ty0)
          [(`GateEv.nil, pi ty0 (.app ev (.bvar 0))),
           (`GateEv.cons, pi ty0 (pi (.bvar 0) (pi (.app od (.bvar 1)) (.app ev (.bvar 2)))))],
        ity `GateOd (pi ty0 ty0)
          [(`GateOd.cons, pi ty0 (pi (.bvar 0) (pi (.app ev (.bvar 1)) (.app od (.bvar 2)))))] ],
    defnD `GateF ty1 (pi ty0 ty0),
    -- a constructor that spells a level `max u u`, as the kernel takes it
    indDecl [`u] 1 [ity `GateC (pi (.sort (.succ u)) (.sort (.succ u)))
      [(`GateC.mk, pi (.sort (.succ u)) (pi (.app (cst ``List [.max u u]) (.bvar 0))
        (.app (cst `GateC [u]) (.bvar 1))))]],
    -- the second type's parameter behind a definition: Lean reads only the first type's
    -- parameters syntactically
    indDecl [] 1
      [ ity `GateDA (pi ty0 ty0) [(`GateDA.mk, pi ty0 (pi (.app (cst `GateDB) (.bvar 0)) (.app (cst `GateDA) (.bvar 1))))],
        ity `GateDB (cst `GateF) [(`GateDB.mk, pi ty0 (.app (cst `GateDB) (.bvar 0)))] ],
    defnD `GatePiId (pi ty1 ty1) (lam ty1 (.bvar 0)),
    defnD `GateNatToType ty1 (pi nat ty0),
    indDecl [] 1 [ity `GateK (pi prop prop) [(`GateK.intro, pi prop (.app (cst `GateK) (.bvar 0)))]],
    defnD `GateConstTest (pi ty0 (pi ty0 ty0)) (lam ty0 (lam ty0 (.bvar 1))) ]

/-! ## Fixtures -/

/-- The block a fixture hands Lean, as the installer is then handed it: a declaration
(`addDecl`), or constants replayed into an environment (`replay`). -/
inductive Presented where
  | decl (base : Kernel.Environment) (d : Declaration)
  | consts (base : Kernel.Environment) (names : List Name) (cs : Array ConstantInfo)

/-- A fixture's monad: `MetaM`, recording the last block handed to Lean. -/
abbrev FixM := ReaderT (IO.Ref (Option Presented)) MetaM

def record (p : Presented) : FixM Unit := do (← read).set (some p)

/-- Lean's verdict on a fixture: accepted, or rejected with a message containing `msg`. -/
inductive LeanVerdict where
  | accept
  | reject (msg : String)
  deriving Repr, BEq, Inhabited

/-- The verdict the gate must give. -/
inductive GateExpect where
  | ok
  | reject
  | decline
  deriving Repr, BEq, Inhabited

structure Fixture where
  /-- A short stable identifier: the check, the case, the forgery. -/
  id : String
  /-- What the fixture is, in one line. -/
  summary : String
  /-- The Lean v4.34.1 code the check mirrors. -/
  refs : String
  /-- The gate check the fixture exercises. -/
  closes : String
  /-- Lean v4.34.1's verdict, as measured by `main`. -/
  lean : LeanVerdict
  /-- The Lean command that gives `lean`. -/
  command : String
  /-- The gate's verdict. -/
  gate : GateExpect
  /-- A difference between the gate and Lean that is by design. -/
  differs : Option String := none
  /-- Lean's verdict and the gate's, run over `Init` and the containers. -/
  run : FixM (LeanVerdict × Verdict)

instance : Inhabited Fixture :=
  ⟨{ id := "", summary := "", refs := "", closes := "", lean := .accept, command := "", gate := .ok,
     run := pure (.accept, .ok) }⟩

def cAdd : String := "Kernel.Environment.addDecl"
def cAddThm : String := "Kernel.Environment.addDecl of the block, then of the theorem"
def cReplay : String := "Kernel.Environment.replay"
def cReplayThen : String :=
  "Kernel.Environment.replay, then == of every given constant and of Lean's recursor family with the generated ones"
def cIsRec : String := "Kernel.Environment.addDecl, then the InductiveVal.isRec Lean generates"
def cMotives : String := "Kernel.Environment.addDecl, then the motive count of Lean's recursor"
def cIH : String := "Kernel.Environment.addDecl, then the motives of the inductive hypotheses in Lean's minor premises"
def cRecLevels : String := "Kernel.Environment.addDecl, then the level parameters and K flag of Lean's recursor"

def LeanVerdict.ofExcept : Except String α → LeanVerdict
  | .ok _ => .accept
  | .error m => .reject m

def LeanVerdict.matches : LeanVerdict → LeanVerdict → Bool
  | .accept, .accept => true
  | .reject pinned, .reject got => (got.splitOn pinned).length > 1
  | _, _ => false

def LeanVerdict.show : LeanVerdict → String
  | .accept => "accept"
  | .reject m => s!"reject: {(m.take 150).toString}"

def GateExpect.matches : GateExpect → Verdict → Bool
  | .ok, .ok => true
  | .reject, .reject _ => true
  | .decline, .decline _ => true
  | _, _ => false

def verdictStr : Verdict → String
  | .ok => "ok"
  | .reject w => s!"reject ({(w.take 120).toString})"
  | .decline w => s!"decline ({(w.take 120).toString})"

/-! ## Running Lean -/

def renderKernel (e : Kernel.Exception) : CoreM String := do
  return ((← (e.toMessageData {}).toString).replace "\n" " ")

/-- Lean v4.34.1's verdict on `d`: the kernel environment after it, or its message. -/
def leanAdd (d : Declaration) : FixM (Except String Kernel.Environment) := do
  if d matches .inductDecl .. then record (.decl (← getEnv).toKernelEnv d)
  match (← getEnv).toKernelEnv.addDecl {} d with
  | .ok env => pure (.ok env)
  | .error e => pure (.error (← renderKernel e))

/-- Sweep mode (`gate.sweep`): the declarations are already in the environment, as the
imported Init and Std blocks are. -/
def sweeping : CoreM Bool := return (← getOptions).getBool `gate.sweep false

/-- Lean's verdict on `d` and, when Lean accepts, the kernel environments before and after.
The accepted declaration is added to the elaborator's environment, for `MetaM` facts. In
sweep mode `d` is already present: both are the current environment. -/
def admit (d : Declaration) : FixM (Except String (Kernel.Environment × Kernel.Environment)) := do
  let before := (← getEnv).toKernelEnv
  if ← sweeping then return .ok (before, before)
  match ← leanAdd d with
  | .ok after => addDecl d; pure (.ok (before, after))
  | .error m => pure (.error m)

/-- `admit` for a fixture whose block Lean accepts. -/
def admit! (d : Declaration) : FixM (Kernel.Environment × Kernel.Environment) := do
  match ← admit d with
  | .ok r => pure r
  | .error m => throwError s!"Lean rejects the block: {m}"

/-- Lean's recursor family for a block: the members' recursors, then the auxiliary ones
`T₀.rec_1, …`. -/
def familyBy (find : Name → Option ConstantInfo) (names : List Name) : List RecursorVal := Id.run do
  let mut out := []
  for n in names do
    if let some (.recInfo rv) := find (recName n) then out := out ++ [rv]
  let some first := names.head? | return out
  let mut i := 1
  while i < 64 do
    match find (auxRecName first i) with
    | some (.recInfo rv) => out := out ++ [rv]; i := i + 1
    | _ => i := 64
  return out

def leanFamily (env : Kernel.Environment) (names : List Name) : List RecursorVal :=
  familyBy env.find? names

def findIn (cs : Array ConstantInfo) (n : Name) : Option ConstantInfo := cs.find? (·.name == n)

/-- The block's inductive types and constructors. -/
def typeCtorConsts (env : Kernel.Environment) (names : List Name) : CoreM (Array ConstantInfo) := do
  let mut out := #[]
  for n in names do
    let some ci@(.inductInfo v) := env.find? n | throwError s!"{n} is not an inductive"
    out := out.push ci
    for c in v.ctors do
      let some cc := env.find? c | throwError s!"no constructor {c}"
      out := out.push cc
  return out

/-- The block's inductive types, constructors and recursors, the auxiliary ones included. -/
def blockConsts (env : Kernel.Environment) (names : List Name) : CoreM (Array ConstantInfo) := do
  return (← typeCtorConsts env names) ++ (leanFamily env names).toArray.map .recInfo

/-- Constants for a block Lean rejects, for replay: replay reads only the names, level
parameters, parameter count, types and constructor names. -/
def synthConsts : Declaration → Array ConstantInfo
  | .inductDecl lps nP tys _ =>
    let all := tys.map (·.name)
    tys.toArray.flatMap fun t =>
      #[ConstantInfo.inductInfo
          { name := t.name, levelParams := lps, type := t.type, numParams := nP, numIndices := 0, all,
            ctors := t.ctors.map (·.name), numNested := 0, isRec := false, isUnsafe := false,
            isReflexive := false }] ++
      (t.ctors.zipIdx.toArray.map fun (c, i) => ConstantInfo.ctorInfo
          { name := c.name, levelParams := lps, type := c.type, induct := t.name, cidx := i,
            numParams := nP, numFields := 0, isUnsafe := false })
  | _ => #[]

def sameInd (a b : InductiveVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
  a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
  a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
  a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive

def sameConst : ConstantInfo → ConstantInfo → Bool
  | .inductInfo a, .inductInfo b => sameInd a b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

/-- `Kernel.Environment.replay` of `cs` into `base`. -/
def leanReplay (base : Kernel.Environment) (cs : Array ConstantInfo) : IO (Except String Kernel.Environment) := do
  let m : Std.HashMap Name ConstantInfo := cs.foldl (fun m ci => m.insert ci.name ci) {}
  try pure (.ok (← base.replay m))
  catch e => pure (.error ((toString e).replace "\n" " "))

/-- Replay, then the comparisons replay does not make: every given constant against the
generated one, Lean's recursor family against the given constants. -/
def leanReplayThen (base : Kernel.Environment) (names : List Name) (cs : Array ConstantInfo) :
    FixM LeanVerdict := do
  record (.consts base names cs)
  match ← leanReplay base cs with
  | .error m => pure (.reject m)
  | .ok env =>
    for ci in cs do
      match env.find? ci.name with
      | some g =>
        if !sameConst ci g then return .reject s!"replay accepts; {ci.name} is not the constant Lean generates"
      | none => return .reject s!"replay accepts; Lean generates no {ci.name}"
    for rv in leanFamily env names do
      if !cs.any (·.name == rv.name) then
        return .reject s!"replay accepts; Lean's recursor {rv.name} is not given"
    pure .accept

def mapConst (n : Name) (f : ConstantInfo → ConstantInfo) (cs : Array ConstantInfo) : Array ConstantInfo :=
  cs.map fun c => if c.name == n then f c else c

def mapRec (n : Name) (f : RecursorVal → RecursorVal) : Array ConstantInfo → Array ConstantInfo :=
  mapConst n fun | .recInfo rv => .recInfo (f rv) | c => c

/-- Rename constants inside a recursor, and the recursor itself. -/
def renameRec (m : Name → Option Name) (rv : RecursorVal) : RecursorVal :=
  let r := fun (e : Expr) => e.replace fun
    | .const n us => (m n).map (Expr.const · us)
    | _ => none
  let rn := fun n => (m n).getD n
  { rv with name := rn rv.name, all := rv.all.map rn, type := r rv.type,
            rules := rv.rules.map fun rl => { rl with ctor := rn rl.ctor, rhs := r rl.rhs } }

/-! ## The gate's inputs and the installer's facts -/

def g3Run (envBefore : Kernel.Environment) (d : Declaration) (nM : Nat) (recType : KE) :
    Except Verdict (List (AuxType .source)) :=
  auxClasses ((memberNames d).map key) (declNP d) ((ctorTypesOf d).map (toK (declLps d)))
    (lookup envBefore) nM recType

def g3Verdict : Except Verdict (List (AuxType .source)) → Verdict
  | .ok _ => .ok
  | .error v => v

def recTypeK (lps : List Name) (rv : RecursorVal) : KE := toK (recLps lps rv) rv.type

/-- The installer's keys for the auxiliary types, here fresh names unknown to the
environment (stuck constants for `whnf`). -/
def auxKeyNames (n : Nat) : List Name := (List.range n).map (Name.mkNum `GateTestAux ·)

/-- `x` with the auxiliary types as stuck constants (axioms of `Prop`), removed after. -/
def withAuxAxioms (lps : List Name) (n : Nat) (x : MetaM α) : MetaM α := do
  let saved ← getEnv
  for a in auxKeyNames n do
    if !(← getEnv).contains a then
      addDecl (.axiomDecl { name := a, levelParams := lps, type := .sort .zero, isUnsafe := false })
  let out ← x
  setEnv saved
  pure out

/-- The gate's class for every field of member constructor `cty`: the constructor rewritten
by `auxRewrite`, each field's `whnf` telescope computed by `MetaM`, its end given to
`validIndApp`. -/
def gateClasses (envBefore : Kernel.Environment) (d : Declaration)
    (aux : List (AuxType .source)) (classIdx : List Nat) (cty : Expr) :
    MetaM (List (Option (Option Nat))) := do
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let auxKeys := (auxKeyNames aux.length).map key
  let rewritten ← match auxRewrite (names.map key) (lookup envBefore) lps.length nP aux auxKeys
      (toK lps cty) with
    | .ok e => pure (ofK lps e)
    | .error v => throwError s!"auxRewrite: {verdictStr v}"
  let classes := names.map key ++ auxKeys
  withAuxAxioms lps aux.length <| withTransparency .all <| forallTelescope rewritten fun xs _ => do
    let mut out : List (Option (Option Nat)) := []
    for i in [nP:xs.size] do
      let dom ← whnf (← inferType xs[i]!)
      let cls ← forallTelescopeReducing dom fun ys t => do
        let t ← whnf t
        let ctx := xs[:i].toArray ++ ys
        pure (validIndApp classes lps.length nP classIdx ctx.size (toK lps (t.abstract ctx)))
      out := out ++ [cls]
    pure out

/-- The motives of the inductive hypotheses of minor premise `m` of Lean's recursor `rv0`,
whose constructor type is `cty`. -/
def leanIHClasses (rv0 : RecursorVal) (nP m : Nat) (cty : Expr) : MetaM (List (Option (Option Nat))) :=
  withTransparency .all <| forallTelescope rv0.type fun args _ => do
    let motives := args[rv0.numParams:rv0.numParams + rv0.numMotives].toArray
    let minor := args[rv0.numParams + rv0.numMotives + m]!
    forallTelescope (← inferType minor) fun bs _ => do
      let nF := (← forallTelescope cty fun xs _ => pure xs.size) - nP
      let mut out : List (Option (Option Nat)) := []
      for ih in bs[nF:] do
        let j ← forallTelescope (← inferType ih) fun _ b => pure (motives.findIdx? (· == b.getAppFn))
        out := out ++ [some j]
      pure out

/-- What the installer computes for G5 and K, here with `MetaM`: the first member's result
level after the `whnf` telescope, the first constructor's field sorts. -/
def elimFacts (d : Declaration) : MetaM (Level × List Level) := do
  let .inductDecl _ nP (t0 :: _) _ := d | throwError "decl"
  withTransparency .all do
    let res ← forallTelescopeReducing t0.type fun _ b => do
      let .sort u ← whnf b | throwError "result is not a sort"
      pure u
    let fs ← match t0.ctors with
      | [c] => forallTelescope c.type fun xs _ => xs[nP:].toList.mapM fun x => do
          let .sort u ← whnf (← inferType (← inferType x)) | throwError "field sort"
          pure u
      | _ => pure []
    pure (res, fs)

structure ElimInputs where
  res : Ix.Kernel.Level
  nTypes : Nat
  nCtors0 : Nat
  ctor0 : KE
  fields : List Ix.Kernel.Level

def elimInputs (d : Declaration) (nTypes : Nat) : MetaM ElimInputs := do
  let .inductDecl lps _ (t0 :: _) _ := d | throwError "decl"
  let (res, fs) ← elimFacts d
  let ctor0 : KE := match t0.ctors with | c :: _ => toK lps c.type | [] => .sort .zero
  pure { res := tLevel lps res, nTypes, nCtors0 := t0.ctors.length, ctor0, fields := fs.map (tLevel lps) }

def ElimInputs.elim (e : ElimInputs) (nP : Nat) (large : Bool) : Verdict :=
  elimLevel large e.res e.nTypes e.nCtors0 nP e.ctor0 e.fields

def ElimInputs.only (e : ElimInputs) (nP : Nat) : Option Bool :=
  elimOnlyAtZero e.res e.nTypes e.nCtors0 nP e.ctor0 e.fields

def ElimInputs.k (e : ElimInputs) (nP : Nat) : Bool :=
  kTarget e.res e.nTypes e.nCtors0 nP e.ctor0

structure BlockRecords where
  inds : List IndRecord
  ctors : List (List (CtorRecord .source))
  recs : List RecRecord

/-- The record fields of the given constants, as the gate reads them. -/
def recordsOf (lps : List Name) (names : List Name) (cs : Array ConstantInfo) : BlockRecords :=
  let find := findIn cs
  let inds := names.filterMap fun n => match find n with
    | some (.inductInfo v) =>
      some { isUnsafe := v.isUnsafe, lvls := v.levelParams.length, params := v.numParams,
             indices := v.numIndices : IndRecord }
    | _ => none
  let ctors := names.map fun n => match find n with
    | some (.inductInfo v) => v.ctors.filterMap fun c => match find c with
      | some (.ctorInfo cv) =>
        some { isUnsafe := cv.isUnsafe, lvls := cv.levelParams.length, cidx := cv.cidx,
               params := cv.numParams, fields := cv.numFields, type := toK lps cv.type : CtorRecord .source }
      | _ => none
    | _ => []
  let recs := (familyBy find names).map fun rv =>
    { isUnsafe := rv.isUnsafe, k := rv.k, lvls := rv.levelParams.length, params := rv.numParams,
      indices := rv.numIndices, motives := rv.numMotives, minors := rv.numMinors,
      ruleFields := rv.rules.map (·.nfields) : RecRecord }
  { inds, ctors, recs }

/-- G1's facts for an accepted block: G3's auxiliary list, G5, K, and the index counts. -/
def blockFacts (before after : Kernel.Environment) (d : Declaration) : MetaM BlockFacts := do
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let some rv := (leanFamily after names).head? | throwError "no recursor"
  let .ok aux := g3Run before d rv.numMotives (recTypeK lps rv) | throwError "G3"
  let memberIdx ← names.mapM fun n => do
    let some (.inductInfo v) := after.find? n | throwError "member"
    withTransparency .all <| forallTelescopeReducing v.type fun xs _ => pure (xs.size - nP)
  let e ← elimInputs d (names.length + aux.length)
  let some only := e.only nP | throwError "elim"
  pure { nP, nLvls := lps.length, memberIdx, auxIdx := aux.map (piCount ·.type),
         auxCtorFields := aux.map (·.ctorFields), large := !only, k := e.k nP }

def recTerms (lps : List Name) (rv : RecursorVal) : RecTerms .source :=
  { type := toK (recLps lps rv) rv.type, rules := rv.rules.map fun rl => (rl.nfields, toK (recLps lps rv) rl.rhs) }

/-- The field domains the installer hands the member-freeness scan: each member
constructor rewritten by `auxRewrite`; a field whose `whnf` telescope ends in a class
contributes its telescope's domains, any other field its whole reduced domain. -/
def walkedDomains (before : Kernel.Environment) (d : Declaration) : MetaM (List KK × List KE) := do
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let aux := match auxList (names.map key) nP ((ctorTypesOf d).map (toK lps)) (lookup before) 64 with
    | .list a => a
    | _ => []
  let auxNames := auxKeyNames aux.length
  let classNames := names ++ auxNames
  let mut out : List KE := []
  for cty in ctorTypesOf d do
    let rewritten ← match auxRewrite (names.map key) (lookup before) lps.length nP aux (auxNames.map key)
        (toK lps cty) with
      | .ok e => pure (ofK lps e)
      | .error v => throwError s!"auxRewrite: {verdictStr v}"
    let doms ← withAuxAxioms lps aux.length <| withTransparency .all <| forallTelescope rewritten fun xs _ => do
      let mut acc : List KE := []
      for i in [nP:xs.size] do
        let dom ← whnf (← inferType xs[i]!)
        let ctx := xs[:i].toArray
        let part ← forallTelescopeReducing dom fun ys t => do
          let t ← whnf t
          if t.getAppFn.isConst && classNames.contains t.getAppFn.constName! then
            ys.toList.mapM fun y => do pure (toK lps ((← inferType y).abstract (ctx ++ ys)))
          else pure [toK lps (dom.abstract ctx)]
        acc := acc ++ part
      pure acc
    out := out ++ doms
  pure (classNames.map key, out)

/-! ## G2: uniform occurrences (`check_uniform_ind_occs`) and parameters read syntactically -/

def g2Gate (d : Declaration) : Verdict :=
  uniformOccs ((memberNames d).map key) (declLps d).length (declNP d)
    ((ctorTypesOf d).map (toK (declLps d)))

def paramsGate (d : Declaration) : Verdict :=
  match d with
  | .inductDecl lps nP (t :: _) _ => paramsSyntactic nP (toK lps t.type) ((ctorTypesOf d).map (toK lps))
  | _ => .reject "empty"

/-- A syntactic check against `addDecl`. The gate rejects where Lean rejects with the message
of the code the check mirrors, and is `ok` where Lean accepts or rejects for another
reason (another check fires). -/
def syntacticRow (check case summary refs : String) (lean : LeanVerdict) (gate : GateExpect)
    (d : Declaration) (g : Declaration → Verdict) : Fixture :=
  { id := s!"{check}/{case}", summary, refs, closes := s!"gate G, {check}", lean, command := cAdd, gate,
    run := do pure (.ofExcept (← leanAdd d), g d) }

def g2Refs : String := "IC:124-164 (check_uniform_ind_occs)"

/-- `T (α : Type) : Type` with the given constructor types. -/
def unary (T : Name) (ctors : List (Name × Expr)) : Declaration :=
  indDecl [] 1 [ity T (pi ty0 ty0) ctors]

def g2Fixtures : List Fixture :=
  let u := Level.param `u
  let v := Level.param `v
  let row := fun (case summary : String) (lean : LeanVerdict) (gate : GateExpect) (d : Declaration) =>
    syntacticRow "G2" case summary g2Refs lean gate d g2Gate
  [ row "let_type" "T (α) | mk : (let x : (fun _ => Type) (T Nat) := Nat; x) → T α: non-uniform only in a let's type (uh_let_erase_type)"
      (.reject "invalid occurrence of datatype") .reject
      (unary `G2a.T [(`G2a.T.mk, pi ty0 (pi (.letE `x (.app (lam ty0 ty0) (.app (cst `G2a.T) nat)) nat (.bvar 0) false)
        (.app (cst `G2a.T) (.bvar 1))))]),
    row "let_value" "T (α) | mk : (let x : Type := T Nat; Nat) → T α: non-uniform only in an unused let's value (uh_let_erase_value)"
      (.reject "invalid occurrence of datatype") .reject
      (unary `G2b.T [(`G2b.T.mk, pi ty0 (pi (.letE `x ty0 (.app (cst `G2b.T) nat) nat false) (.app (cst `G2b.T) (.bvar 1))))]),
    row "levels_in_redex" "T.{u} | mk : (fun _ => Nat) T.{0} → T.{u}: the member at other levels in a redex (restrict_a27)"
      (.reject "invalid occurrence of datatype") .reject
      (indDecl [`u] 0 [ity `G2c.T ty0 [(`G2c.T.mk, pi (.app (lam ty0 nat) (cst `G2c.T [.zero])) (cst `G2c.T [u]))]]),
    row "param_in_redex" "T (α) | mk : (fun _ => Nat) (T Nat) → T α: a non-uniform parameter in a redex"
      (.reject "invalid occurrence of datatype") .reject
      (unary `G2d.T [(`G2d.T.mk, pi ty0 (pi (.app (lam ty0 nat) (.app (cst `G2d.T) nat)) (.app (cst `G2d.T) (.bvar 1))))]),
    row "nested_nonuniform" "T (α) | mk : List (T Nat) → T α: a non-uniform nested parameter (nested_nonuniform_param)"
      (.reject "invalid occurrence of datatype") .reject
      (unary `G2e.T [(`G2e.T.mk, pi ty0 (pi (.app (cst ``List [.zero]) (.app (cst `G2e.T) nat)) (.app (cst `G2e.T) (.bvar 1))))]),
    row "bare_member" "T (α) | mk : (fun _ : Type → Type => Nat) T → T α: the member unapplied, in a redex"
      (.reject "invalid occurrence of datatype") .reject
      (unary `G2f.T [(`G2f.T.mk, pi ty0 (pi (.app (lam (pi ty0 ty0) nat) (cst `G2f.T)) (.app (cst `G2f.T) (.bvar 1))))]),
    row "index_nonuniform" "V (α) : Type → Type | mk : V α (V Nat Nat): an index naming the member non-uniformly"
      (.reject "invalid occurrence of datatype") .reject
      (indDecl [] 1 [ity `G2g.V (pi ty0 (pi ty0 ty0))
        [(`G2g.V.mk, pi ty0 (mkAppN (cst `G2g.V) #[.bvar 0, mkAppN (cst `G2g.V) #[nat, nat]]))]]),
    row "uniform_redex" "T (α) | mk : (fun _ => Nat) (T α) → T α: a uniform occurrence in a redex"
      .accept .ok
      (unary `G2h.T [(`G2h.T.mk, pi ty0 (pi (.app (lam ty0 nat) (.app (cst `G2h.T) (.bvar 0))) (.app (cst `G2h.T) (.bvar 1))))]),
    row "uniform_let_value" "T (α) | mk : (let x : Type := T α; Nat) → T α: a uniform occurrence in a let's value"
      .accept .ok
      (unary `G2i.T [(`G2i.T.mk, pi ty0 (pi (.letE `x ty0 (.app (cst `G2i.T) (.bvar 0)) nat false) (.app (cst `G2i.T) (.bvar 1))))]),
    row "uniform_under_binder" "T (α) | mk : (Nat → T α) → T α"
      .accept .ok
      (unary `G2j.T [(`G2j.T.mk, pi ty0 (pi (pi nat (.app (cst `G2j.T) (.bvar 1))) (.app (cst `G2j.T) (.bvar 1))))]),
    row "uniform_indexed" "V (α) : Nat → Type | z : V α 0 | s : V α 0 → V α 1: over-applied to an index"
      .accept .ok
      (indDecl [] 1 [ity `G2k.V (pi ty0 (pi nat ty0))
        [(`G2k.V.z, pi ty0 (mkAppN (cst `G2k.V) #[.bvar 0, mkNatLit 0])),
         (`G2k.V.s, pi ty0 (pi (mkAppN (cst `G2k.V) #[.bvar 0, mkNatLit 0]) (mkAppN (cst `G2k.V) #[.bvar 1, mkNatLit 1])))]]),
    row "uniform_nested" "T (α) | mk : List (T α) → T α"
      .accept .ok
      (unary `G2l.T [(`G2l.T.mk, pi ty0 (pi (.app (cst ``List [.zero]) (.app (cst `G2l.T) (.bvar 0))) (.app (cst `G2l.T) (.bvar 1))))]),
    row "mutual_swapped_levels" "A.{u,v} | mk : (fun _ => Nat) B.{v,u} → A.{u,v}: the other member at swapped levels"
      (.reject "invalid occurrence of datatype") .reject
      (indDecl [`u, `v] 0
        [ity `G2m.A (.sort (.succ (.max u v))) [(`G2m.A.mk, pi (.app (lam (.sort (.succ (.max u v))) nat) (cst `G2m.B [v, u])) (cst `G2m.A [u, v]))],
         ity `G2m.B (.sort (.succ (.max u v))) [(`G2m.B.mk, cst `G2m.B [u, v])]]) ]

def paramsRefs : String := "IC:1138-1146, IC:1155 (get_params); IC:265, IC:283"

def paramsFixtures : List Fixture :=
  let row := fun (case summary : String) (lean : LeanVerdict) (gate : GateExpect) (d : Declaration) =>
    syntacticRow "params" case summary paramsRefs lean gate d paramsGate
  [ row "first_former_defhead" "T : GateF | mk : (α : Type) → T α: the first former's parameters behind a definition (ind_defhead_param_bad)"
      (.reject "incorrect number of parameters") .reject
      (indDecl [] 1 [ity `GPa.T (cst `GateF) [(`GPa.T.mk, pi ty0 (.app (cst `GPa.T) (.bvar 0)))]]),
    row "ctor_defhead" "T (α) | mk : GatePiId ((α : Type) → T α): a constructor's parameters behind a definition"
      (.reject "incorrect number of parameters") .reject
      (indDecl [] 1 [ity `GPb.T (pi ty0 ty0) [(`GPb.T.mk, .app (cst `GatePiId) (pi ty0 (.app (cst `GPb.T) (.bvar 0))))]]),
    row "second_former_defhead" "A (α) | mk; B : GateF | mk: the second former's parameters behind a definition"
      .accept .ok
      (indDecl [] 1
        [ity `GPc.A (pi ty0 ty0) [(`GPc.A.mk, pi ty0 (.app (cst `GPc.A) (.bvar 0)))],
         ity `GPc.B (cst `GateF) [(`GPc.B.mk, pi ty0 (.app (cst `GPc.B) (.bvar 0)))]]),
    row "indices_defhead" "T (α) : GateNatToType | mk : T α 0: indices behind a definition, parameters syntactic"
      .accept .ok
      (indDecl [] 1 [ity `GPd.T (pi ty0 (cst `GateNatToType))
        [(`GPd.T.mk, pi ty0 (.app (.app (cst `GPd.T) (.bvar 0)) (mkNatLit 0)))]]),
    row "plain" "T (α) | mk : α → T α"
      .accept .ok
      (unary `GPe.T [(`GPe.T.mk, pi ty0 (pi (.bvar 0) (.app (cst `GPe.T) (.bvar 1))))]) ]

/-! ## Raw `is_rec`, structure η and unit-like equality -/

def rawRecRefs : String := "IC:27-33, IC:307-329 (is_rec); TC:896 (try_eta_struct_core); TC:1159-1170 (is_def_eq_unit_like)"

def rawIsRecOf (d : Declaration) : Bool :=
  rawIsRec ((memberNames d).map key) ((ctorTypesOf d).map (toK (declLps d)))

/-- The gate's `is_rec` for member `S` against the one Lean generates. -/
def isRecRow (case summary : String) (d : Declaration) (S : Name) : Fixture :=
  { id := s!"raw_rec/{case}/{S}/is_rec", summary := s!"{summary}: is_rec of {S}", refs := rawRecRefs,
    closes := "gate G, raw is_rec", lean := .accept, command := cIsRec, gate := .ok,
    run := do
      let (_, env) ← admit! d
      let some (.inductInfo v) := env.find? S | throwError "member"
      let g := rawIsRecOf d
      pure (.accept, if g == v.isRec then .ok else .reject s!"is_rec {g}, Lean's {v.isRec}") }

/-- `∀ s : S, s = S.mk s.1 … s.n := fun s => rfl`, which needs structure η. -/
def etaDecl (S ctor : Name) (nFields : Nat) : Declaration :=
  let sE := cst S
  let mkS := mkAppN (cst ctor) ((List.range nFields).toArray.map fun i => .proj S i (.bvar 0))
  .thmDecl { name := S ++ `gateEta, levelParams := [], type := .forallE `s sE (eq1 sE (.bvar 0) mkS) .default,
             value := .lam `s sE (refl1 sE (.bvar 0)) .default, all := [S ++ `gateEta] }

/-- `∀ s t : S, s = t := fun s t => rfl`, which needs unit-like equality. -/
def unitDecl (S : Name) : Declaration :=
  let sE := cst S
  .thmDecl { name := S ++ `gateUnit, levelParams := [],
             type := .forallE `s sE (.forallE `t sE (eq1 sE (.bvar 1) (.bvar 0)) .default) .default,
             value := .lam `s sE (.lam `t sE (refl1 sE (.bvar 1)) .default) .default, all := [S ++ `gateUnit] }

/-- Structure η (or, for a constructor without fields, unit-like equality) on member `S`:
Lean's kernel on the theorem that needs it, against the gate's `nonRecStructure` (or
`unitLike`) on its raw `is_rec`. -/
def etaRow (case summary : String) (d : Declaration) (S : Name) (lean : LeanVerdict) (gate : GateExpect) : Fixture :=
  { id := s!"raw_rec/{case}/{S}/eta", summary := s!"{summary}: η on {S} by rfl", refs := rawRecRefs,
    closes := "gate G, structure η on the raw is_rec", lean, command := cAddThm, gate,
    run := do
      let (_, env) ← admit! d
      let some (.inductInfo v) := env.find? S | throwError "member"
      let some (.ctorInfo cv) := env.find? v.ctors.head! | throwError "ctor"
      let isRec := rawIsRecOf d
      let (thm, g) := if cv.numFields == 0
        then (unitDecl S, unitLike isRec v.ctors.length v.numIndices cv.numFields)
        else (etaDecl S cv.name cv.numFields, nonRecStructure isRec v.ctors.length v.numIndices)
      pure (.ofExcept (← leanAdd thm), if g then .ok else .reject "no η: the type is recursive or not a structure") }

def rawRecFixtures : List Fixture :=
  let dA := indDecl [] 0 [ity `GRa.S ty0 [(`GRa.S.mk, pi (.app (lam ty0 nat) (cst `GRa.S)) (cst `GRa.S))]]
  let sA := "S | mk : (fun _ => Nat) S → S: recursive only syntactically"
  let dB := indDecl [] 0 [ity `GRb.S ty0 [(`GRb.S.mk, pi (mkAppN (cst `GateConstTest) #[nat, cst `GRb.S]) (cst `GRb.S))]]
  let sB := "S | mk : GateConstTest Nat S → S (structure S where x : Const Nat S)"
  let dC := indDecl [] 0 [ity `GRc.S ty0 [(`GRc.S.mk, pi (.letE `y ty0 (cst `GRc.S) nat false) (cst `GRc.S))]]
  let sC := "S | mk : (let y : Type := S; Nat) → S"
  let dD := indDecl [] 0 [ity `GRd.S ty0 [(`GRd.S.mk, pi nat (pi nat (cst `GRd.S)))]]
  let sD := "S | mk : Nat → Nat → S"
  let dE := indDecl [] 0 [ity `GRe.A ty0 [(`GRe.A.a, pi nat (cst `GRe.A))], ity `GRe.B ty0 [(`GRe.B.b, pi nat (cst `GRe.B))]]
  let sE := "A | a : Nat → A, B | b : Nat → B, mutual, not recursive"
  let dF := indDecl [] 0 [ity `GRf.A ty0 [(`GRf.A.a, pi (cst `GRf.B) (cst `GRf.A))], ity `GRf.B ty0 [(`GRf.B.b, cst `GRf.B)]]
  let sF := "A | a : B → A, B | b : B, mutual, recursive"
  let dG := indDecl [] 0 [ity `GRg.T ty0 [(`GRg.T.mk, pi (.app (cst ``List [.zero]) (cst `GRg.T)) (cst `GRg.T))]]
  let sG := "T | mk : List T → T"
  let dH := indDecl [] 0 [ity `GRh.V (pi nat ty0) [(`GRh.V.mk, .app (cst `GRh.V) (mkNatLit 0))]]
  let sH := "V : Nat → Type | mk : V 0"
  [ isRecRow "redex_domain" sA dA `GRa.S,
    etaRow "redex_domain" sA dA `GRa.S (.reject "type mismatch") .reject,
    isRecRow "const_field" sB dB `GRb.S,
    etaRow "const_field" sB dB `GRb.S (.reject "type mismatch") .reject,
    isRecRow "let_value_domain" sC dC `GRc.S,
    etaRow "let_value_domain" sC dC `GRc.S (.reject "type mismatch") .reject,
    isRecRow "plain_structure" sD dD `GRd.S,
    etaRow "plain_structure" sD dD `GRd.S .accept .ok,
    isRecRow "mutual_nonrec" sE dE `GRe.A,
    isRecRow "mutual_nonrec" sE dE `GRe.B,
    etaRow "mutual_nonrec" sE dE `GRe.A .accept .ok,
    etaRow "mutual_nonrec" sE dE `GRe.B .accept .ok,
    isRecRow "mutual_rec" sF dF `GRf.A,
    isRecRow "mutual_rec" sF dF `GRf.B,
    etaRow "mutual_rec" sF dF `GRf.A (.reject "type mismatch") .reject,
    etaRow "mutual_rec" sF dF `GRf.B (.reject "type mismatch") .reject,
    isRecRow "nested" sG dG `GRg.T,
    etaRow "nested" sG dG `GRg.T (.reject "type mismatch") .reject,
    isRecRow "indexed_nonrec" sH dH `GRh.V ]

/-! ## G3, G7, G4: Lean's auxiliary types, one recursor per class, recursive-field targets -/

def g3Refs : String := "IC:978-1180 (elim_nested_inductive_fn), IC:1066-1136 (replace_all_nested)"
def g7Refs : String := "IC:1191-1216, IC:1290-1314 (one recursor per type of the elaborated block)"
def g4Refs : String := "IC:377-409 (is_valid_ind_app), IC:424-433"

/-- The rows of a nested block Lean accepts with `nAux` auxiliary types: G3 on Lean's
family; G7 on Lean's family and on it with the last recursor dropped, the last recursor
duplicated as one more auxiliary recursor, the recursors' contents rotated by one name; G4
on every member constructor. -/
def nestedFixtures (case summary : String) (d : Declaration) (nAux : Nat) : List Fixture :=
  let names := memberNames d
  let lps := declLps d
  let first := names.headD .anonymous
  let g7Gate := fun (before : Kernel.Environment) (aux : List (AuxType .source)) (fam : List RecursorVal) =>
    match fam with
    | rv0 :: _ =>
      oneRecPerClass (names.map key) (declNP d) (rv0.numParams + rv0.numMotives + rv0.numMinors) aux
        (lookup before) (fam.map (recTypeK lps))
    | [] => .reject "no recursor"
  let g7Row := fun (forgery summary' : String) (lean : LeanVerdict) (command : String) (gate : GateExpect)
      (forge : List RecursorVal → Array ConstantInfo → Array ConstantInfo) =>
    ({ id := s!"G7/{case}/{forgery}", summary := s!"{summary}: {summary'}", refs := g7Refs,
       closes := "gate G, G7", lean, command, gate,
       run := do
         let (before, after) ← admit! d
         let fam := leanFamily after names
         let some rv0 := fam.head? | throwError "no recursor"
         let .ok aux := g3Run before d rv0.numMotives (recTypeK lps rv0) | throwError "G3"
         let cs := forge fam (← blockConsts after names)
         pure (← leanReplayThen before names cs, g7Gate before aux (familyBy (findIn cs) names)) } : Fixture)
  let g3Row : Fixture :=
    { id := s!"G3/{case}", summary := s!"{summary}: Lean's family has {nAux} auxiliary types", refs := g3Refs,
      closes := "gate G, G3", lean := .accept, command := cMotives, gate := .ok,
      run := do
        let (before, after) ← admit! d
        let some rv0 := (leanFamily after names).head? | throwError "no recursor"
        let leanAux := rv0.numMotives - names.length
        let lean : LeanVerdict := if leanAux == nAux then .accept else .reject s!"{leanAux} auxiliary types"
        let g := match g3Run before d rv0.numMotives (recTypeK lps rv0) with
          | .ok aux => if aux.length == leanAux then .ok else .reject s!"{aux.length} auxiliary types"
          | .error v => v
        pure (lean, g) }
  let g4Row := fun (m : Nat) =>
    ({ id := s!"G4/{case}/ctor{m}", summary := s!"{summary}: the classes of constructor {m}'s recursive fields",
       refs := g4Refs, closes := "gate G, G4", lean := .accept, command := cIH, gate := .ok,
       run := do
         let (before, after) ← admit! d
         let fam := leanFamily after names
         let some rv0 := fam.head? | throwError "no recursor"
         let .ok aux := g3Run before d rv0.numMotives (recTypeK lps rv0) | throwError "G3"
         let memberIdx ← names.mapM fun n => do
           let some (.inductInfo v) := after.find? n | throwError "member"
           pure v.numIndices
         let auxIdx := (fam.drop names.length).map (·.numIndices)
         let cty := (ctorTypesOf d)[m]!
         let gateCls := (← gateClasses before d aux (memberIdx ++ auxIdx) cty).filter (!· matches some none)
         let leanCls ← leanIHClasses rv0 (declNP d) m cty
         pure (.accept, if gateCls == leanCls then .ok else .reject s!"classes {gateCls}, Lean's {leanCls}") } : Fixture)
  [ g3Row,
    g7Row "lean_family" "Lean's recursors" .accept cReplay .ok fun _ cs => cs,
    g7Row "dropped" "the last auxiliary recursor dropped"
      (.reject "replay accepts; Lean's recursor") cReplayThen .reject
      fun fam cs => match fam.getLast? with
        | some l => cs.filter (·.name != l.name)
        | none => cs,
    g7Row "duplicated" "the last recursor copied as one more auxiliary recursor"
      (.reject "No such recursor") cReplay .reject
      fun fam cs => match fam.getLast? with
        | some l => cs.push (.recInfo { l with name := auxRecName first (fam.length - names.length + 1) })
        | none => cs,
    g7Row "moved" "each recursor's content under the next one's name"
      (.reject "Invalid recursor") cReplay .reject
      fun fam cs => fam.zipIdx.foldl (fun cs (rv, i) =>
        mapRec rv.name (fun _ => { fam[(i + 1) % fam.length]! with name := rv.name }) cs) cs ] ++
  (List.range (ctorTypesOf d).length).map g4Row

/-- G3 on a family that is not `d`'s own: the recursors of a twin declaration `twin`,
renamed to `d`'s names, given with `d`'s types and constructors (Lean's when Lean accepts
`d`). -/
def forgedRow (case summary : String) (d twin : Declaration) (lean : LeanVerdict) (command : String)
    (gate : GateExpect) (differs : Option String := none) : Fixture :=
  { id := s!"G3/{case}", summary, refs := g3Refs, closes := "gate G, G3", lean, command, gate, differs,
    run := do
      let before := (← getEnv).toKernelEnv
      let .ok tenv ← leanAdd twin | throwError "twin rejected"
      let tn := memberNames twin
      let dn := memberNames d
      let tfam := leanFamily tenv tn
      let firstT := tn.headD .anonymous
      let firstD := dn.headD .anonymous
      let pairs := tn.zip dn ++ (ctorNamesOf twin).zip (ctorNamesOf d) ++
        (tn.zip dn).map (fun (a, b) => (recName a, recName b)) ++
        (List.range 64).map fun i => (auxRecName firstT (i + 1), auxRecName firstD (i + 1))
      let forged := tfam.map (renameRec (fun n => List.lookup n pairs))
      let dConsts ← match ← leanAdd d with
        | .ok env => typeCtorConsts env dn
        | .error _ => pure (synthConsts d)
      let cs := dConsts ++ forged.toArray.map .recInfo
      let some rv := forged.head? | throwError "twin recursor"
      pure (← leanReplayThen before dn cs, g3Verdict (g3Run before d rv.numMotives (recTypeK (declLps d) rv))) }

/-- G3's walk alone on a block where Lean throws during it. -/
def walkRow (case summary : String) (d : Declaration) (lean : LeanVerdict) (gate : GateExpect) : Fixture :=
  { id := s!"G3/{case}", summary, refs := g3Refs, closes := "gate G, G3", lean, command := cAdd, gate,
    run := do
      let before := (← getEnv).toKernelEnv
      let w := auxList ((memberNames d).map key) (declNP d) ((ctorTypesOf d).map (toK (declLps d))) (lookup before) 64
      pure (.ofExcept (← leanAdd d), match w with
        | .stop v => v
        | .list _ => .ok
        | .overflow _ => .decline "overflow") }

/-- G4 on a block Lean rejects: the classes the gate gives constructor `m`'s fields. A field
naming the block without a class is not recursive; the positivity check then rejects it, as
Lean does. -/
def g4RejectRow (case summary : String) (d : Declaration) (m : Nat) (classIdx : List Nat)
    (expected : List (Option (Option Nat))) (lean : LeanVerdict) : Fixture :=
  { id := s!"G4/{case}", summary, refs := g4Refs, closes := "gate G, G4 then positivity", lean,
    command := cAdd, gate := .reject,
    run := do
      let before := (← getEnv).toKernelEnv
      let lv := LeanVerdict.ofExcept (← leanAdd d)
      let aux := match auxList ((memberNames d).map key) (declNP d) ((ctorTypesOf d).map (toK (declLps d)))
          (lookup before) 8 with
        | .list a => a
        | _ => []
      let saved ← getEnv
      for n in memberNames d do
        let .inductDecl lps _ tys _ := d | pure ()
        if let some t := tys.find? (·.name == n) then
          addDecl (.axiomDecl { name := n, levelParams := lps, type := t.type, isUnsafe := false })
      let cls ← gateClasses before d aux classIdx ((ctorTypesOf d)[m]!)
      setEnv saved
      pure (lv, if cls == expected then .reject s!"classes {cls}: a field naming the block is not recursive"
        else .ok) }

def g3Fixtures : List Fixture :=
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  let T := fun (n : Name) => cst n
  let u := Level.param `u
  let v := Level.param `v
  let dF := indDecl [] 0 [ity `GNf.T ty0 [(`GNf.T.leaf, T `GNf.T), (`GNf.T.mk, pi (.app (cst `GateFL) (T `GNf.T)) (T `GNf.T))]]
  let Tuv := cst `GNi.T [u, v]
  let dI := indDecl [`u, `v] 0 [ity `GNi.T (.sort (.succ (.max u v)))
    [(`GNi.T.mk, pi (.app (cst ``List [.max u v]) Tuv) (pi (.app (cst ``List [.max v u]) Tuv) Tuv))]]
  let Tuv' := cst `GNi'.T [u, v]
  let tI := indDecl [`u, `v] 0 [ity `GNi'.T (.sort (.succ (.max u v)))
    [(`GNi'.T.mk, pi (.app (cst ``List [.max u v]) Tuv') (pi (.app (cst ``List [.max u v]) Tuv') Tuv'))]]
  nestedFixtures "list" "T | mk : List T → T"
    (indDecl [] 0 [ity `GNa.T ty0 [(`GNa.T.mk, pi (L (T `GNa.T)) (T `GNa.T))]]) 1 ++
  nestedFixtures "mutual_container" "T | mk : GateOd T → T: the whole container block is copied, in its order"
    (indDecl [] 0 [ity `GNb.T ty0 [(`GNb.T.mk, pi (.app (cst `GateOd) (T `GNb.T)) (T `GNb.T))]]) 2 ++
  nestedFixtures "list_list" "T | mk : List (List T) → T: the outer occurrence first, the inner found in its copy"
    (indDecl [] 0 [ity `GNc.T ty0 [(`GNc.T.mk, pi (L (L (T `GNc.T))) (T `GNc.T))]]) 2 ++
  nestedFixtures "prod_list" "T | mk : Prod (List T) Nat → T"
    (indDecl [] 0 [ity `GNd.T ty0 [(`GNd.T.mk, pi (mkAppN (cst ``Prod [.zero, .zero]) #[L (T `GNd.T), nat]) (T `GNd.T))]]) 2 ++
  nestedFixtures "redex_key" "T | mk : List ((fun x => x) T) → List T → T: keys are syntactic, two auxiliary types"
    (indDecl [] 0 [ity `GNe.T ty0
      [(`GNe.T.mk, pi (L (.app (lam ty0 (.bvar 0)) (T `GNe.T))) (pi (L (T `GNe.T)) (T `GNe.T)))]]) 2 ++
  nestedFixtures "k_container" "T : Prop | mk : GateK T → T: a container of K's shape, the family is not K"
    (indDecl [] 0 [ity `GNk.T prop [(`GNk.T.mk, pi (.app (cst `GateK) (T `GNk.T)) (T `GNk.T))]]) 1 ++
  nestedFixtures "copy_level_simplified" "T | mk : GateC.{0} T → List T → T: List.{max u u} at u := 0 is List.{0}, the second field's key"
    (indDecl [] 0 [ity `GNj.T ty0
      [(`GNj.T.mk, pi (.app (cst `GateC [.zero]) (T `GNj.T)) (pi (L (T `GNj.T)) (T `GNj.T)))]]) 2 ++
  [ forgedRow "erased_container_one_motive"
      "T | mk : (fun _ => T) (Option T) → T with the one-motive recursor of T | mk : T → T: the erased occurrence is still Lean's auxiliary type"
      (indDecl [] 0 [ity `GNm.T ty0 [(`GNm.T.mk, pi (.app (lam ty0 (T `GNm.T)) (.app (cst ``Option [.zero]) (T `GNm.T))) (T `GNm.T))]])
      (indDecl [] 0 [ity `GNm'.T ty0 [(`GNm'.T.mk, pi (T `GNm'.T) (T `GNm'.T))]])
      (.reject "Invalid recursor") cReplay .reject,
    forgedRow "reduction_container_with_class"
      "T | leaf | mk : GateFL T → T with the recursors of T | leaf | mk : List T → T: a container reached only by reduction is no auxiliary type"
      dF (indDecl [] 0 [ity `GNf'.T ty0 [(`GNf'.T.leaf, T `GNf'.T), (`GNf'.T.mk, pi (L (T `GNf'.T)) (T `GNf'.T))]])
      (.reject "non valid occurrence") cReplay .reject,
    forgedRow "reduction_container_no_class"
      "T | leaf | mk : GateFL T → T with the recursors of T | leaf | mk : T → T: the class list (none) is Lean's, so G3 passes; positivity rejects the field (G4/reduction_container_field)"
      dF (indDecl [] 0 [ity `GNf''.T ty0 [(`GNf''.T.leaf, T `GNf''.T), (`GNf''.T.mk, pi (T `GNf''.T) (T `GNf''.T))]])
      (.reject "non valid occurrence") cReplay .ok,
    g4RejectRow "reduction_container_field" "T | leaf | mk : GateFL T → T: the field has no class"
      dF 1 [0] [some none] (.reject "non valid occurrence"),
    g4RejectRow "reduction_exposed_key"
      "T | mk : List T → GateFL T → T: the second field reduces to an auxiliary type's key but is not that type"
      (indDecl [] 0 [ity `GNn.T ty0 [(`GNn.T.mk, pi (L (T `GNn.T)) (pi (.app (cst `GateFL) (T `GNn.T)) (T `GNn.T)))]])
      0 [0, 0] [some (some 1), some none] (.reject "non valid occurrence"),
    walkRow "loose_parameter" "T (α) | mk : (β : Type) → List (Prod β (T α)) → T α: a nested parameter mentions a constructor binder"
      (indDecl [] 1 [ity `GNg.T (pi ty0 ty0)
        [(`GNg.T.mk, pi ty0 (pi ty0 (pi (L (mkAppN (cst ``Prod [.zero, .zero]) #[.bvar 0, .app (T `GNg.T) (.bvar 1)]))
          (.app (T `GNg.T) (.bvar 2)))))]])
      (.reject "cannot contain local variables") .reject,
    walkRow "container_defhead" "T | mk : GateDA T → T: a container whose parameters Lean cannot peel syntactically"
      (indDecl [] 0 [ity `GNh.T ty0 [(`GNh.T.mk, pi (.app (cst `GateDA) (T `GNh.T)) (T `GNh.T))]])
      (.reject "ill-formed declaration") .reject,
    { id := "G3/level_spelling_keys",
      summary := "T.{u,v} | mk : List.{max u v} T → List.{max v u} T → T with Lean's recursors: two auxiliary types whose keys differ only by level spelling",
      refs := g3Refs, closes := "gate G, G3", lean := .accept, command := cMotives, gate := .decline,
      differs := some "Ixon stores each level as its canonical spelling (canonUniv), so the stored record cannot tell Lean's two auxiliary types apart; the gate declines",
      run := do
        let (before, after) ← admit! dI
        let some rv := (leanFamily after [`GNi.T]).head? | throwError "no recursor"
        let lean : LeanVerdict := if rv.numMotives == 3 then .accept else .reject s!"{rv.numMotives} motives"
        pure (lean, g3Verdict (g3Run before dI rv.numMotives (recTypeK [`u, `v] rv))) },
    forgedRow "level_spelling_keys_one_class"
      "the same block with the recursors of T | mk : List.{max u v} T → List.{max u v} T → T (one auxiliary type): the walk declines before reading the family"
      dI tI (.reject "Invalid recursor") cReplay .decline ]

/-! ## G5 and K: elimination level and K target -/

def elimRefs : String := "IC:521-577 (elim_only_at_universe_zero), IC:579-592, IC:594-616 (K target)"

/-- The rows of a block Lean accepts: G5 on Lean's recursor and on it with the opposite
elimination level; K on Lean's recursor and on it with the K flag flipped. -/
def elimFixtures1 (case summary : String) (d : Declaration) : List Fixture :=
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let setup : FixM (Kernel.Environment × Kernel.Environment × RecursorVal × ElimInputs) := do
    let (before, after) ← admit! d
    let some rv := (leanFamily after names).head? | throwError "no recursor"
    pure (before, after, rv, ← elimInputs d rv.numMotives)
  let isLarge := fun (rv : RecursorVal) => rv.levelParams.length == lps.length + 1
  let opposite := fun (rv : RecursorVal) =>
    if isLarge rv then
      let sub := fun (e : Expr) => e.instantiateLevelParams [rv.levelParams.head!] [.zero]
      { rv with levelParams := rv.levelParams.tail, type := sub rv.type,
                rules := rv.rules.map fun r => { r with rhs := sub r.rhs } }
    else { rv with levelParams := `gate_v :: rv.levelParams }
  let row := fun (id summary' : String) (lean : LeanVerdict) (command : String) (gate : GateExpect)
      (run : FixM (LeanVerdict × Verdict)) =>
    ({ id, summary := s!"{summary}{summary'}", refs := elimRefs, closes := "gate G, G5 and K", lean, command,
       gate, run } : Fixture)
  [ row s!"G5/{case}" "" .accept cRecLevels .ok do
      let (_, _, rv, e) ← setup
      let large := isLarge rv
      pure (.accept, if e.only nP == some (!large) then e.elim nP large
        else .reject s!"elimOnlyAtZero {e.only nP}, Lean's recursor large {large}"),
    row s!"G5/{case}/opposite" ": the recursor at the opposite elimination level" (.reject "Invalid recursor") cReplay .reject do
      let (before, after, rv, e) ← setup
      let rvF := opposite rv
      let cs := mapRec rv.name (fun _ => rvF) (← blockConsts after names)
      pure (← leanReplayThen before names cs, e.elim nP (isLarge rvF)),
    row s!"K/{case}" "" .accept cRecLevels .ok do
      let (_, _, rv, e) ← setup
      pure (.accept, if e.k nP == rv.k then .ok else .reject s!"K {e.k nP}, Lean's {rv.k}"),
    row s!"K/{case}/flipped" ": the recursor with its K flag flipped" (.reject "Invalid recursor") cReplay .reject do
      let (before, after, rv, e) ← setup
      let cs := mapRec rv.name (fun r => { r with k := !r.k }) (← blockConsts after names)
      pure (← leanReplayThen before names cs, if e.k nP == !rv.k then .ok else .reject "not the K target") ]

def elimFixtures : List Fixture :=
  let u := Level.param `u
  let su := Expr.sort u
  let P := prop
  elimFixtures1 "sort_u_one_field" "Foo (α : Sort u) : Sort u | mk : α → Foo α (Prop only)"
    (indDecl [`u] 1 [ity `GEa.Foo (pi su su) [(`GEa.Foo.mk, pi su (pi (.bvar 0) (.app (cst `GEa.Foo [u]) (.bvar 1))))]]) ++
  elimFixtures1 "type_two_ctors" "B : Type | t | f (every universe)"
    (indDecl [] 0 [ity `GEb.B ty0 [(`GEb.B.t, cst `GEb.B), (`GEb.B.f, cst `GEb.B)]]) ++
  elimFixtures1 "prop_erased_nesting" "P : Prop | mk : (fun _ => True) (And P P) → P (two types: Prop only)"
    (indDecl [] 0 [ity `GEc.P P [(`GEc.P.mk, pi (.app (lam P (cst ``True)) (mkAppN (cst ``And) #[cst `GEc.P, cst `GEc.P])) (cst `GEc.P))]]) ++
  elimFixtures1 "eq_like" "Eq: one constructor, no field (large, K)"
    (indDecl [`u] 2 [ity `GEd.Eq (pi su (pi (.bvar 0) (pi (.bvar 1) P)))
      [(`GEd.Eq.refl, pi su (pi (.bvar 0) (mkAppN (cst `GEd.Eq [u]) #[.bvar 1, .bvar 0, .bvar 0])))]]) ++
  elimFixtures1 "and_like" "And: propositional fields (large, not K)"
    (indDecl [] 2 [ity `GEe.And (pi P (pi P P))
      [(`GEe.And.intro, pi P (pi P (pi (.bvar 1) (pi (.bvar 1) (mkAppN (cst `GEe.And) #[.bvar 3, .bvar 2])))))]]) ++
  elimFixtures1 "exists_like" "Exists: a data field not in the result (Prop only)"
    (indDecl [`u] 2 [ity `GEf.Ex (pi su (pi (pi (.bvar 0) P) P))
      [(`GEf.Ex.intro, pi su (pi (pi (.bvar 0) P) (pi (.bvar 1) (pi (.app (.bvar 1) (.bvar 0))
        (mkAppN (cst `GEf.Ex [u]) #[.bvar 3, .bvar 2])))))]]) ++
  elimFixtures1 "field_in_index" "R (α) : α → Prop | mk : (a : α) → R α a: a data field in the result's indices (large)"
    (indDecl [] 1 [ity `GEg.R (pi ty0 (pi (.bvar 0) P))
      [(`GEg.R.mk, pi ty0 (pi (.bvar 0) (mkAppN (cst `GEg.R) #[.bvar 1, .bvar 0])))]]) ++
  elimFixtures1 "empty_prop" "F : Prop, no constructor (large)"
    (indDecl [] 0 [ity `GEh.F P []]) ++
  elimFixtures1 "never_zero" "T.{u} : Sort (max 1 u) | mk (a result level never zero: large)"
    (indDecl [`u] 0 [ity `GEi.T (.sort (.max 1 u)) [(`GEi.T.mk, cst `GEi.T [u])]]) ++
  elimFixtures1 "mutual_props" "A B : Prop, mutual (Prop only)"
    (indDecl [] 0 [ity `GEj.A P [(`GEj.A.a, cst `GEj.A)], ity `GEj.B P [(`GEj.B.b, cst `GEj.B)]]) ++
  elimFixtures1 "sort_u_field_in_prop" "W (α : Sort u) : Prop | mk : α → W α: a field whose sort may be zero (Prop only)"
    (indDecl [`u] 1 [ity `GEk.W (pi su P) [(`GEk.W.mk, pi su (pi (.bvar 0) (.app (cst `GEk.W [u]) (.bvar 1))))]]) ++
  elimFixtures1 "empty_sort_u" "E : Sort u, no constructor (large)"
    (indDecl [`u] 0 [ity `GEl.E su []]) ++
  elimFixtures1 "true_like" "True (large, K)"
    (indDecl [] 0 [ity `GEm.T P [(`GEm.T.intro, cst `GEm.T)]]) ++
  elimFixtures1 "sort_u_prop_field" "T (p : Prop) : Sort u | mk : p → T p: a propositional field in Sort u (large)"
    (indDecl [`u] 1 [ity `GEn.T (pi P su) [(`GEn.T.mk, pi P (pi (.bvar 0) (.app (cst `GEn.T [u]) (.bvar 1))))]]) ++
  elimFixtures1 "nested_k_container" "T : Prop | mk : GateK T → T (two types: neither large nor K)"
    (indDecl [] 0 [ity `GEo.T P [(`GEo.T.mk, pi (.app (cst `GateK) (cst `GEo.T)) (cst `GEo.T))]])

/-! ## G1: record fields -/

def pinsRefs : String := "IC:263-284, IC:502-516, IC:594-616, IC:727-733, IC:788, IC:798-799, IC:815-817, IC:1284-1287"

/-- A forgery of one record field of the block's constants. -/
structure Tamper where
  label : String
  lean : LeanVerdict
  command : String
  gate : GateExpect := .reject
  /-- Applies to blocks whose first member has a constructor / whose last recursor has a rule. -/
  needsCtor : Bool := false
  needsRule : Bool := false
  forge : List Name → Array ConstantInfo → Array ConstantInfo

def withInd (f : InductiveVal → InductiveVal) : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo (f v)
  | c => c

def withCtor (f : ConstructorVal → ConstructorVal) : ConstantInfo → ConstantInfo
  | .ctorInfo v => .ctorInfo (f v)
  | c => c

/-- The first member's first constructor, the first and the last recursor. -/
def firstCtor (names : List Name) (cs : Array ConstantInfo) : Name :=
  match findIn cs (names.headD .anonymous) with
  | some (.inductInfo v) => v.ctors.headD .anonymous
  | _ => .anonymous

def firstRec (names : List Name) (cs : Array ConstantInfo) : Name :=
  ((familyBy (findIn cs) names).head?.map (·.name)).getD .anonymous

def lastRec (names : List Name) (cs : Array ConstantInfo) : Name :=
  ((familyBy (findIn cs) names).getLast?.map (·.name)).getD .anonymous

/-- Every single-field forgery of the records G1 reads, with Lean's verdict. -/
def tampers : List Tamper := [
  { label := "ind_params", lean := .reject "invalid occurrence of datatype", command := cReplay,
    forge := fun ns cs => mapConst ns.head! (withInd fun v => { v with numParams := v.numParams + 1 }) cs },
  { label := "ind_indices", lean := .reject "replay accepts", command := cReplayThen,
    forge := fun ns cs => mapConst ns.head! (withInd fun v => { v with numIndices := v.numIndices + 1 }) cs },
  { label := "ind_lvls", lean := .reject "invalid occurrence of datatype", command := cReplay,
    forge := fun ns cs => mapConst ns.head! (withInd fun v => { v with levelParams := v.levelParams ++ [`gate_w] }) cs },
  { label := "ctor_cidx", lean := .reject "Invalid constructor", command := cReplay, needsCtor := true,
    forge := fun ns cs => mapConst (firstCtor ns cs) (withCtor fun c => { c with cidx := c.cidx + 1 }) cs },
  { label := "ctor_fields", lean := .reject "Invalid constructor", command := cReplay, needsCtor := true,
    forge := fun ns cs => mapConst (firstCtor ns cs) (withCtor fun c => { c with numFields := c.numFields + 1 }) cs },
  { label := "ctor_params", lean := .reject "Invalid constructor", command := cReplay, needsCtor := true,
    forge := fun ns cs => mapConst (firstCtor ns cs) (withCtor fun c => { c with numParams := c.numParams + 1 }) cs },
  { label := "rec_k", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (lastRec ns cs) (fun r => { r with k := !r.k }) cs },
  { label := "rec_lvls", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (firstRec ns cs) (fun r => { r with levelParams := r.levelParams ++ [`gate_w] }) cs },
  { label := "rec_params", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (firstRec ns cs) (fun r => { r with numParams := r.numParams + 1 }) cs },
  { label := "rec_indices", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (lastRec ns cs) (fun r => { r with numIndices := r.numIndices + 1 }) cs },
  { label := "rec_motives", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (firstRec ns cs) (fun r => { r with numMotives := r.numMotives + 1 }) cs },
  { label := "rec_minors", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (firstRec ns cs) (fun r => { r with numMinors := r.numMinors + 1 }) cs },
  { label := "rec_rule_fields", lean := .reject "Invalid recursor", command := cReplay, needsRule := true,
    forge := fun ns cs => mapRec (lastRec ns cs) (fun r => { r with rules := r.rules.map fun rl => { rl with nfields := rl.nfields + 1 } }) cs },
  { label := "rec_extra_rule", lean := .reject "Invalid recursor", command := cReplay,
    forge := fun ns cs => mapRec (firstRec ns cs)
      (fun r => { r with rules := r.rules ++ [{ ctor := `gate_extra, nfields := 0, rhs := .sort .zero }] }) cs },
  { label := "unsafe", lean := .reject "replay accepts", command := cReplayThen, gate := .decline,
    forge := fun ns cs => mapRec (firstRec ns cs) (fun r => { r with isUnsafe := true }) cs } ]

/-- G1 on a block Lean accepts: Lean's own records, and every forgery of `tampers` not
overridden in `overrides` (label, Lean's verdict, command). The facts are the gate's (G3's
auxiliary list, G5, K) and `MetaM`'s (index counts) on the honest block. -/
def pinsFixtures1 (case summary : String) (d : Declaration) (hasCtor hasRule : Bool)
    (overrides : List (String × LeanVerdict × String) := []) : List Fixture :=
  let names := memberNames d
  let lps := declLps d
  let row := fun (label : String) (lean : LeanVerdict) (command : String) (gate : GateExpect)
      (forge : Array ConstantInfo → Array ConstantInfo) =>
    ({ id := s!"G1/{case}/{label}", summary := s!"{summary}: {label}", refs := pinsRefs,
       closes := "gate G, G1", lean, command, gate,
       run := do
         let (before, after) ← admit! d
         let facts ← blockFacts before after d
         let cs := forge (← blockConsts after names)
         let r := recordsOf lps names cs
         pure (← leanReplayThen before names cs, recordPins facts r.inds r.ctors r.recs) } : Fixture)
  row "lean_records" .accept cReplay .ok id ::
  (tampers.filter (fun t => (hasCtor || !t.needsCtor) && (hasRule || !t.needsRule))).map fun t =>
    let (lean, command) := (overrides.lookup t.label).getD (t.lean, t.command)
    row t.label lean command t.gate (t.forge names)

def pinsFixtures : List Fixture :=
  let u := Level.param `u
  let su := Expr.sort u
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  pinsFixtures1 "plain" "B | t | f : Nat → B" (indDecl [] 0 [ity `G1a.B ty0 [(`G1a.B.t, cst `G1a.B), (`G1a.B.f, pi nat (cst `G1a.B))]])
    true true ++
  pinsFixtures1 "nested" "T | mk : List T → T" (indDecl [] 0 [ity `G1b.T ty0 [(`G1b.T.mk, pi (L (cst `G1b.T)) (cst `G1b.T))]])
    true true ++
  pinsFixtures1 "mutual_container" "T | mk : GateOd T → T"
    (indDecl [] 0 [ity `G1c.T ty0 [(`G1c.T.mk, pi (.app (cst `GateOd) (cst `G1c.T)) (cst `G1c.T))]]) true true ++
  pinsFixtures1 "k_container" "T : Prop | mk : GateK T → T: the auxiliary recursor over a K-shaped container is not K"
    (indDecl [] 0 [ity `G1d.T prop [(`G1d.T.mk, pi (.app (cst `GateK) (cst `G1d.T)) (cst `G1d.T))]]) true true ++
  pinsFixtures1 "eq_like" "Eq.{u} (α) (a) : α → Prop | refl : Eq α a a"
    (indDecl [`u] 2 [ity `G1e.Eq (pi su (pi (.bvar 0) (pi (.bvar 1) prop)))
      [(`G1e.Eq.refl, pi su (pi (.bvar 0) (mkAppN (cst `G1e.Eq [u]) #[.bvar 1, .bvar 0, .bvar 0])))]]) true true ++
  pinsFixtures1 "indexed_mutual" "A (α) : Nat → Type | a : B α 0 → A α 1, B (α) : Nat → Type | b : B α 0"
    (indDecl [] 1
      [ity `G1f.A (pi ty0 (pi nat ty0)) [(`G1f.A.a, pi ty0 (pi (mkAppN (cst `G1f.B) #[.bvar 0, mkNatLit 0]) (mkAppN (cst `G1f.A) #[.bvar 1, mkNatLit 1])))],
       ity `G1f.B (pi ty0 (pi nat ty0)) [(`G1f.B.b, pi ty0 (mkAppN (cst `G1f.B) #[.bvar 0, mkNatLit 0]))]]) true true
    -- replay takes the parameter count and level parameters from the member it replays first
    -- (`G1f.B`), so a forged `G1f.A` record reaches only the comparison after replay
    [("ind_params", .reject "replay accepts; G1f.A is not the constant Lean generates", cReplayThen),
     ("ind_lvls", .reject "replay accepts; G1f.A is not the constant Lean generates", cReplayThen)]

/-! ## G6: recursors syntactically equal to the generated ones -/

def recEqRefs : String := "IC:637-717, IC:748-792, IC:795-819, IC:1265-1289 (mk_rec_infos, declare_recursors)"

/-- Replace every level parameter `u` by `max u u`: an equivalent spelling. -/
def respell : Level → Level
  | .param n => .max (.param n) (.param n)
  | .succ l => .succ (respell l)
  | .max a b => .max (respell a) (respell b)
  | .imax a b => .imax (respell a) (respell b)
  | l => l

/-- `respell` on the domains of the binders at positions `pos` of a `∀`-telescope, counted
from `i`. -/
def respellAt (pos : List Nat) (i : Nat) : Expr → Expr
  | .forallE n t b bi =>
    .forallE n (if pos.contains i then t.replaceLevel fun l => some (respell l) else t)
      (respellAt pos (i + 1) b) bi
  | e => e

/-- G6 on a block Lean accepts, with two constructors: Lean's recursors; the first with its
first binder's domain wrapped in a β-redex (definitionally equal), its rules swapped, its rules' field counts raised, and (with a
level parameter) a level raised, or every level respelt equivalently. -/
def recEqFixtures1 (case summary : String) (d : Declaration) (levels : Bool) : List Fixture :=
  let names := memberNames d
  let lps := declLps d
  let row := fun (label : String) (lean : LeanVerdict) (command : String) (gate : GateExpect)
      (differs : Option String) (forge : RecursorVal → MetaM RecursorVal) =>
    ({ id := s!"G6/{case}/{label}", summary := s!"{summary}: {label}", refs := recEqRefs,
       closes := "gate G, G6", lean, command, gate, differs,
       run := do
         let (before, after) ← admit! d
         let fam := leanFamily after names
         let some rv := fam.head? | throwError "no recursor"
         let rvF ← forge rv
         let cs := mapRec rv.name (fun _ => rvF) (← blockConsts after names)
         let given := familyBy (findIn cs) names
         pure (← leanReplayThen before names cs,
           recursorsEq (given.map (recTerms lps)) (fam.map (recTerms lps))) } : Fixture)
  [ row "lean" .accept cReplay .ok none pure,
    row "motive_redex" (.reject "Invalid recursor") cReplay .reject none fun rv => do
      match rv.type with
      | .forallE n t b bi => pure { rv with type := .forallE n (.app (lam (← inferType t) (.bvar 0)) t) b bi }
      | _ => pure rv,
    row "rule_swapped" (.reject "Invalid recursor") cReplay .reject none fun rv =>
      pure { rv with rules := rv.rules.reverse },
    row "rule_fields" (.reject "Invalid recursor") cReplay .reject none fun rv =>
      pure { rv with rules := rv.rules.map fun rl => { rl with nfields := rl.nfields + 1 } } ] ++
  (if levels then
    [ row "level_raised" (.reject "Invalid recursor") cReplay .reject none fun rv =>
        pure { rv with type := rv.type.replaceLevel fun l => match l with
          | .param n => if n == lps.head! then some (.succ l) else none
          | _ => none },
      row "level_respelled" (.reject "Invalid recursor") cReplay .ok
        (some "Lean's replay compares recursors structurally; the gate compares levels up to equivalence, since Ixon stores every level as its canonical spelling (canonUniv) and Lean's spelling is not recoverable")
        fun rv => pure { rv with type := rv.type.replaceLevel fun l => some (respell l) } ]
  else [])

def recEqFixtures : List Fixture :=
  let u := Level.param `u
  let su := Expr.sort u
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  recEqFixtures1 "plain" "B | t | f : Nat → B"
    (indDecl [] 0 [ity `G6a.B ty0 [(`G6a.B.t, cst `G6a.B), (`G6a.B.f, pi nat (cst `G6a.B))]]) false ++
  recEqFixtures1 "nested" "T | leaf | mk : List T → T"
    (indDecl [] 0 [ity `G6b.T ty0 [(`G6b.T.leaf, cst `G6b.T), (`G6b.T.mk, pi (L (cst `G6b.T)) (cst `G6b.T))]]) false ++
  recEqFixtures1 "polymorphic" "O.{u} (α : Sort u) | none | some : α → O α"
    (indDecl [`u] 1 [ity `G6c.O (pi su su)
      [(`G6c.O.none, pi su (.app (cst `G6c.O [u]) (.bvar 0))),
       (`G6c.O.some, pi su (pi (.bvar 0) (.app (cst `G6c.O [u]) (.bvar 1))))]]) true

/-! ## The member-freeness scan -/

def memberFreeRefs : String := "IC:132-133 (has_ind_occ); IC:377-409 (check_positivity, is_valid_ind_app)"

/-- The scan on the field domains the installer walks (`walkedDomains`). -/
def memberFreeRow (case summary : String) (d : Declaration) (lean : LeanVerdict) (gate : GateExpect) : Fixture :=
  { id := s!"member_free/{case}", summary, refs := memberFreeRefs, closes := "gate G, member-freeness scan",
    lean, command := cAdd, gate,
    run := do
      let before := (← getEnv).toKernelEnv
      let lv := LeanVerdict.ofExcept (← leanAdd d)
      let saved ← getEnv
      unless ← sweeping do
        match lv with
        | .accept => addDecl d
        | .reject _ =>
          -- the members as stuck constants, for `whnf` on the constructor types
          let .inductDecl lps _ tys _ := d | pure ()
          for t in tys do
            addDecl (.axiomDecl { name := t.name, levelParams := lps, type := t.type, isUnsafe := false })
      let (classes, doms) ← walkedDomains before d
      setEnv saved
      pure (lv, memberFree classes doms) }

def memberFreeFixtures : List Fixture :=
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  [ memberFreeRow "nested" "T | mk : Nat → List T → T: the nested field is a recursive position"
      (indDecl [] 0 [ity `GMa.T ty0 [(`GMa.T.mk, pi nat (pi (L (cst `GMa.T)) (cst `GMa.T)))]]) .accept .ok,
    memberFreeRow "redex_fields" "S | mk : (fun _ => Nat) S → GateConstTest Nat S → S: the reduced domains are Nat"
      (indDecl [] 0 [ity `GMb.S ty0
        [(`GMb.S.mk, pi (.app (lam ty0 nat) (cst `GMb.S)) (pi (mkAppN (cst `GateConstTest) #[nat, cst `GMb.S]) (cst `GMb.S)))]])
      .accept .ok,
    memberFreeRow "negative" "T | mk : (T → Nat) → T: the member in a domain"
      (indDecl [] 0 [ity `GMc.T ty0 [(`GMc.T.mk, pi (pi (cst `GMc.T) nat) (cst `GMc.T))]])
      (.reject "non positive occurrence") .reject,
    memberFreeRow "negative_redex" "T | mk : (fun X => X → Nat) T → T: the member in a domain after reduction"
      (indDecl [] 0 [ity `GMd.T ty0 [(`GMd.T.mk, pi (.app (lam ty0 (pi (.bvar 0) nat)) (cst `GMd.T)) (cst `GMd.T))]])
      (.reject "non positive occurrence") .reject ]

/-! ## Inductive declarations from the con-leche conformance battery

Each replay includes generated recursors. A malformed constructor therefore
reaches the same occurrence checks as one in an ordinary family, even when
Lean cannot generate its recursor. The control block supplies that recursor.
The two documented differences concern level comparison and auxiliary names.
-/

def batteryRefs : String := "con-leche e3f386afa tests/e2e; Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv"

/-- `synthConsts d`, each constructor with its field count. -/
def batteryTypeCtors (d : Declaration) : Array ConstantInfo :=
  (synthConsts d).map fun
    | .ctorInfo c => .ctorInfo { c with numFields := pis c.type - c.numParams }
    | ci => ci
where pis : Expr → Nat
  | .forallE _ _ b _ => pis b + 1
  | _ => 0

/-- Lean's `replay` of `d`'s types and constructors with the recursors Lean generates for
`control`, renamed by `rename`, over the current environment. -/
def batteryReplay (d control : Declaration) (rename : Name → Option Name) : FixM LeanVerdict := do
  let before := (← getEnv).toKernelEnv
  let .ok cenv ← leanAdd control | throwError "Lean rejects the control"
  let fam := (leanFamily cenv (memberNames control)).map (renameRec rename)
  leanReplayThen before (memberNames d) (batteryTypeCtors d ++ fam.toArray.map .recInfo)

/-- A G2 row. `mk X` is the block with the occurrence the row is about headed by `X`: the
block is `mk T`, the control `mk Hole`, with `Hole : holeTy` at levels `holeLps` declared
after the containers `pre`. -/
def batteryG2Row (case summary : String) (pre : List Declaration) (T : Name)
    (holeLps : List Name) (holeTy : Expr) (mk : Name → Declaration) : Fixture :=
  { id := s!"battery/{case}", summary, refs := s!"{g2Refs}; {batteryRefs}", closes := "gate G, G2",
    lean := .reject "invalid occurrence of datatype", command := cReplay, gate := .reject,
    run := do
      let hole := T.getPrefix ++ `Hole
      for p in pre do addDecl p
      addDecl (.axiomDecl { name := hole, levelParams := holeLps, type := holeTy, isUnsafe := false })
      let d := mk T
      pure (← batteryReplay d (mk hole) fun n => if n == hole then some T else none, g2Gate d) }

/-- Wrap the last argument of every application of `recN` in `(fun x : ty => x)`. -/
def wrapRecArg (recN : Name) (ty : Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.getAppFn.isConstOf recN then
      let args := t.getAppArgs
      some (mkAppN t.getAppFn (args.pop.push (.app (lam ty (.bvar 0)) args.back!)))
    else none

def batteryFixtures : List Fixture :=
  let u := Level.param `u
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  -- `P (α : Type) | mk : P α`: a container that does not use its parameter
  let phantom := fun (P : Name) =>
    indDecl [] 1 [ity P (pi ty0 ty0) [(P ++ `mk, pi ty0 (.app (cst P) (.bvar 0)))]]
  -- `Wrap (F : Type → Type) | mk : Nat → Wrap F`
  let wrap := fun (W : Name) =>
    indDecl [] 1 [ity W (pi (pi ty0 ty0) ty0) [(W ++ `mk, pi (pi ty0 ty0) (pi nat (.app (cst W) (.bvar 1))))]]
  let pairTy := fun (a b x y : Expr) => mkAppN (cst ``Prod.mk [.succ .zero, .succ .zero]) #[a, b, x, y]
  let tt := pi ty0 ty0
  [ batteryG2Row "uh_root_beta_param"
      "T (α) | mk : (fun y => T y) α → T α: the member at a bound variable, uniform only after β"
      [] `GBa.T [] tt fun X => unary `GBa.T [(`GBa.T.mk, pi ty0 (pi
        (.app (lam ty0 (.app (cst X) (.bvar 0))) (.bvar 0)) (.app (cst `GBa.T) (.bvar 1))))],
    batteryG2Row "uh_nest_key_beta_param"
      "T (α) | mk : List ((fun y => T y) α) → T α: the same inside a container argument"
      [] `GBb.T [] tt fun X => unary `GBb.T [(`GBb.T.mk, pi ty0 (pi
        (L (.app (lam ty0 (.app (cst X) (.bvar 0))) (.bvar 0))) (.app (cst `GBb.T) (.bvar 1))))],
    batteryG2Row "uh_param_domain"
      "T (α : (fun _ => Type) (T Nat)) | mk : T α: the member in a constructor's parameter domain"
      [] `GBc.T [] tt fun X => unary `GBc.T [(`GBc.T.mk,
        pi (.app (lam ty0 ty0) (.app (cst X) nat)) (.app (cst `GBc.T) (.bvar 0)))],
    batteryG2Row "restrict_a28_m2prime_phantom"
      "T.{u} : Type | mk : P T.{0} → T.{u}, P phantom: the member at other levels in an unused container argument"
      [phantom `GBd.P] `GBd.T [`u] ty0 fun X => indDecl [`u] 0 [ity `GBd.T ty0
        [(`GBd.T.mk, pi (.app (cst `GBd.P) (cst X [.zero])) (cst `GBd.T [u]))]],
    batteryG2Row "restrict_a29_m3_phantom_unapplied"
      "T (α) | mk : Wrap T → T α, Wrap phantom: the member unapplied in an unused container argument"
      [wrap `GBe.Wrap] `GBe.T [] tt fun X => unary `GBe.T [(`GBe.T.mk, pi ty0 (pi
        (.app (cst `GBe.Wrap) (cst X)) (.app (cst `GBe.T) (.bvar 1))))],
    batteryG2Row "complete_m3_proj_unapplied"
      "T (α) | mk : List ((T, α).1 α) → T α: the member unapplied under a projection"
      [] `GBf.T [] tt fun X => unary `GBf.T [(`GBf.T.mk, pi ty0 (pi
        (L (.app (.proj ``Prod 0 (pairTy tt ty0 (cst X) (.bvar 0))) (.bvar 0)))
        (.app (cst `GBf.T) (.bvar 1))))],
    batteryG2Row "complete_m3_proj_phantom"
      "T (α) | mk : List ((T Nat, α).2) → T α: the member at a non-parameter under a projection that discards it"
      [] `GBg.T [] tt fun X => unary `GBg.T [(`GBg.T.mk, pi ty0 (pi
        (L (.proj ``Prod 1 (pairTy ty0 ty0 (.app (cst X) nat) (.bvar 0))))
        (.app (cst `GBg.T) (.bvar 1))))],
    batteryG2Row "restrict_m2_defeq_levels"
      "T.{u} : Type | mk : (fun _ => Nat) T.{max u u} → T.{u}: the member at an equivalent level spelling"
      [] `GBh.T [`u] ty0 fun X => indDecl [`u] 0 [ity `GBh.T ty0
        [(`GBh.T.mk, pi (.app (lam ty0 nat) (cst X [.max u u])) (cst `GBh.T [u]))]],
    -- G6: the auxiliary recursor's rule recurses on `(fun x => x) tail`
    let d := indDecl [] 0 [ity `GBi.Tr ty0 [(`GBi.Tr.node, pi (L (cst `GBi.Tr)) (cst `GBi.Tr))]]
    { id := "battery/corner_tshadow_aux_nonfield_bad",
      summary := "Tr | node : List Tr → Tr, Tr.rec_1's cons rule recursing on (fun x => x) tail",
      refs := s!"{recEqRefs}; {batteryRefs}", closes := "gate G, G6",
      lean := .reject "Invalid recursor", command := cReplay, gate := .reject,
      run := do
        let names := memberNames d
        let (before, after) ← admit! d
        let fam := leanFamily after names
        let aux := auxRecName `GBi.Tr 1
        let cs := mapRec aux (fun rv => { rv with rules := rv.rules.map fun rl =>
            { rl with rhs := wrapRecArg aux (L (cst `GBi.Tr)) rl.rhs } })
          (← blockConsts after names)
        let given := familyBy (findIn cs) names
        pure (← leanReplayThen before names cs,
          recursorsEq (given.map (recTerms [])) (fam.map (recTerms []))) },
    -- by-design differences
    { id := "battery/level_complete_leq",
      summary := "A.{u} : Sort (max 1 (imax (u+1) u)) | mk : Sort u → A: the field's level is below the type's only by a complete comparison",
      refs := s!"IC:521-560 (check_constructors, the field universe test); {batteryRefs}",
      closes := "none (level comparison)",
      lean := .reject "universe level", command := cReplay, gate := .ok,
      differs := some "IxCK's level comparison is complete; Lean 4.34.1's is not and rejects (Lean 4.38.0 accepts, lean4#15198)",
      run := do
        -- the control: the same block at the equivalent sort `Sort (u+1)`, which Lean accepts
        let block := fun (s : Level) =>
          indDecl [`u] 0 [ity `GBj.A (.sort s) [(`GBj.A.mk, pi (.sort u) (cst `GBj.A [u]))]]
        pure (← batteryReplay (block (.max (.succ .zero) (.imax (.succ u) u))) (block (.succ u))
          fun _ => none, .ok) },
    { id := "battery/nested_aux_clash",
      summary := "def _nested.List_1.cons, then T | mk : List T → T: a constant named as Lean's auxiliary constructor",
      refs := s!"IC:467, IC:514 (check_name on the auxiliary declarations); {batteryRefs}",
      closes := "none (auxiliary names)",
      lean := .reject "already been declared", command := cReplay, gate := .ok,
      differs := some "the installer keys the auxiliary types structurally (gateAuxKey) and mints no `_nested` names, so nothing clashes with a constant of that name",
      run := do
        -- the control: the same block, generated before the clashing constant is declared
        let d := indDecl [] 0 [ity `GBk.T ty0 [(`GBk.T.mk, pi (L (cst `GBk.T)) (cst `GBk.T))]]
        let .ok cenv ← leanAdd d | throwError "Lean rejects the control"
        let fam := leanFamily cenv (memberNames d)
        addDecl (defnD `_nested.List_1.cons (pi ty0 ty0) (lam ty0 (L (.bvar 0))))
        pure (← leanReplayThen (← getEnv).toKernelEnv (memberNames d)
          ((← typeCtorConsts cenv (memberNames d)) ++ fam.toArray.map .recInfo), .ok) } ]

/-! ## The fixtures and Lean's verdict -/

def fixtures : List Fixture :=
  g2Fixtures ++ paramsFixtures ++ rawRecFixtures ++ g3Fixtures ++ elimFixtures ++ pinsFixtures ++
  recEqFixtures ++ memberFreeFixtures ++ batteryFixtures

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default, maxHeartbeats := 0 }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  pure a

/-- `mods` with the containers added. -/
def baseEnv (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {}
  runMeta env do
    for d in containers do addDecl d
    getEnv

/-! ## The installer on the block Lean judged -/

abbrev KDecl := Ix.Kernel.Declaration .source

/-- Level parameters as the installer numbers them. -/
def kLps (n : Nat) : List Nat := List.range n

def kCV (n : Name) (lps : List Nat) (ty : KE) : Ix.Kernel.ConstantVal .source :=
  { name := key n, levelParams := lps, type := ty }

def kCVOf (c : ConstantVal) : Ix.Kernel.ConstantVal .source :=
  kCV c.name (kLps c.levelParams.length) (toK c.levelParams c.type)

/-- A recursor's level parameters as the reader lays them out (`Reader.recLps`): a large
eliminator's fresh level is parameter `n`, listed first. -/
def recKLps (blockLps : List Name) (rv : RecursorVal) : List Nat :=
  let n := blockLps.length
  match rv.levelParams with
  | _ :: rest => if rest == blockLps then n :: List.range n else List.range rv.levelParams.length
  | [] => []

/-- A recursor of the block, as the installer reads it. -/
def kRec (blockLps : List Name) (rv : RecursorVal) : Ix.Kernel.ConstantInfo .source :=
  let ns := recLps blockLps rv
  let rules := rv.rules.map fun rl =>
    ({ ctor := key rl.ctor, nfields := rl.nfields, ctorParams := 0, fire := .inert,
       rhs := toK ns rl.rhs } : Ix.Kernel.RecRule .source)
  .recInfo (kCV rv.name (recKLps blockLps rv) (toK ns rv.type))
    (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (rv.numParams + rv.numMotives + rv.numMinors) rules

def kHint : ReducibilityHints → Ix.Kernel.ReducibilityHint
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

/-- An environment constant, as the installer's environment holds it: definitions with
their values, inductives with their blocks' records; theorems, opaques, the quotient and
recursors as axioms (no fixture reduces through one). -/
def kConst : ConstantInfo → Ix.Kernel.ConstantInfo .source
  | .defnInfo v => .defnInfo (kCVOf v.toConstantVal) (toK v.levelParams v.value) (kHint v.hints)
  | .inductInfo v =>
    .indInfo (kCVOf v.toConstantVal) { all := v.all.map key, nparams := v.numParams, ctors := v.ctors.map key }
  | .ctorInfo v => .ctorInfo (kCVOf v.toConstantVal) v.numParams v.numFields
  | ci => .axiomInfo (kCVOf ci.toConstantVal)

/-- The constants a constant reaches: its type's, a definition's value's, an inductive's
block and constructors, a constructor's inductive, a recursor's rules'. -/
def deps (ci : ConstantInfo) : List Name :=
  let ty := ci.type.getUsedConstants.toList
  match ci with
  | .defnInfo v => ty ++ v.value.getUsedConstants.toList
  | .inductInfo v => ty ++ v.all ++ v.ctors
  | .ctorInfo v => ty ++ [v.induct]
  | .recInfo v => ty ++ v.rules.flatMap (·.rhs.getUsedConstants.toList)
  | _ => ty

partial def closureGo (env : Kernel.Environment) :
    List Name → Std.HashSet Name → Array ConstantInfo → Array ConstantInfo
  | [], _, out => out
  | n :: ns, seen, out =>
    if seen.contains n then closureGo env ns seen out
    else
      match env.find? n with
      | some ci => closureGo env (deps ci ++ ns) (seen.insert n) (out.push ci)
      | none => closureGo env ns (seen.insert n) out

/-- A block Lean judged, with Lean's verdict on it. -/
structure Judged where
  lean : LeanVerdict
  base : Kernel.Environment
  names : List Name
  cs : Array ConstantInfo

/-- The syntactic `∀` binders of a Lean term. -/
def leanPis : Expr → Nat
  | .forallE _ _ b _ => leanPis b + 1
  | _ => 0

/-- A declaration's types and constructors, with their field counts, for a block Lean
rejects (no recursor exists). -/
def synthBlock (d : Declaration) : Array ConstantInfo :=
  (synthConsts d).map fun
    | .ctorInfo c => .ctorInfo { c with numFields := leanPis c.type - c.numParams }
    | ci => ci

/-- Lean's verdict on a presented block, and the block's constants: Lean's generated ones
for an accepted declaration. -/
def judge (p : Presented) : MetaM Judged := do
  match p with
  | .decl base d =>
    match base.addDecl {} d with
    | .ok after =>
      pure { lean := .accept, base, names := memberNames d, cs := ← blockConsts after (memberNames d) }
    | .error e =>
      pure { lean := .reject (← renderKernel e), base, names := memberNames d, cs := synthBlock d }
  | .consts base names cs =>
    let r ← IO.mkRef none
    let lv ← (leanReplayThen base names cs).run r
    pure { lean := lv, base, names, cs }

/-- A term as a front end hands it to the checker: annotated (`annotateCore`, which
gives binders their sort annotations and ζ-reduces `let`s) over `env`; the term
itself where annotation fails, for the installer to refuse. -/
def ann (env : Ix.Kernel.Env .source) (e : KE) : KE :=
  match Ix.Kernel.annotateCore .verified env Ix.Kernel.checkFuel 0 e with
  | .ok e' => e'
  | .error _ => e

def annCV (env : Ix.Kernel.Env .source) (cv : Ix.Kernel.ConstantVal .source) :
    Ix.Kernel.ConstantVal .source :=
  { cv with type := ann env cv.type }

def hasLet : KE → Bool
  | .letE .. => true
  | .app f a => hasLet f || hasLet a
  | .lam t b _ | .forallE t b _ => hasLet t || hasLet b
  | .proj _ _ e => hasLet e
  | _ => false

/-- A block term's binder annotations, as the front end stores them; a term with a
`let` is stored as declared (the installer annotates it, ζ-reducing the `let`, while
Lean's syntactic checks read the `let`). -/
def annKeep (env : Ix.Kernel.Env .source) (e : KE) : KE :=
  if hasLet e then e else ann env e

def annCVKeep (env : Ix.Kernel.Env .source) (cv : Ix.Kernel.ConstantVal .source) :
    Ix.Kernel.ConstantVal .source :=
  { cv with type := annKeep env cv.type }

/-- The installer's environment: every constant the block reaches in Lean's, and Lean's
recursor names of the block's members where they are already taken. -/
def kEnvRaw (j : Judged) : Ix.Kernel.Env .source :=
  let seeds := j.cs.toList.flatMap deps ++ [``Nat, ``Nat.zero, ``Nat.succ] ++
    j.names.flatMap fun n => recName n :: (List.range 8).map fun i => auxRecName n (i + 1)
  ⟨(closureGo j.base seeds {} #[]).toList.map kConst⟩

/-- `kEnvRaw` annotated as the front end stores it: the types over the raw
environment, then the definitions' values over the environment of annotated types. -/
def kEnv (j : Judged) : Ix.Kernel.Env .source :=
  let raw := kEnvRaw j
  let typed : Ix.Kernel.Env .source := ⟨raw.consts.map fun
    | .axiomInfo cv => .axiomInfo (annCV raw cv)
    | .defnInfo cv v h => .defnInfo (annCV raw cv) v h
    | .thmInfo cv v => .thmInfo (annCV raw cv) v
    | .indInfo cv caps => .indInfo (annCV raw cv) caps
    | .ctorInfo cv nP nF => .ctorInfo (annCV raw cv) nP nF
    | ci => ci⟩
  ⟨typed.consts.map fun
    | .defnInfo cv v h => .defnInfo cv (ann typed v) h
    | ci => ci⟩



/-- The block's constants annotated: the formers over `env`, the constructors over
`env` and the formers, the recursors over those and the constructors, the rules'
right-hand sides over those and the recursor itself. -/
def annBlock (env : Ix.Kernel.Env .source) (block : List (Ix.Kernel.ConstantInfo .source)) :
    List (Ix.Kernel.ConstantInfo .source) :=
  let inds := block.filterMap fun | .indInfo cv caps => some (Ix.Kernel.ConstantInfo.indInfo (annCVKeep env cv) caps) | _ => none
  let env₁ : Ix.Kernel.Env .source := ⟨inds ++ env.consts⟩
  let ctors := block.filterMap fun | .ctorInfo cv nP nF => some (Ix.Kernel.ConstantInfo.ctorInfo (annCVKeep env₁ cv) nP nF) | _ => none
  let env₂ : Ix.Kernel.Env .source := ⟨ctors ++ env₁.consts⟩
  let recs := block.filterMap fun
    | .recInfo cv mI rP rules =>
      let cv' := annCVKeep env₂ cv
      let self : Ix.Kernel.Env .source := ⟨.recInfo cv' mI rP rules :: env₂.consts⟩
      some (Ix.Kernel.ConstantInfo.recInfo cv' mI rP (rules.map fun r => { r with rhs := annKeep self r.rhs }))
    | _ => none
  inds ++ ctors ++ recs

/-- The block as the installer reads it, and its stored record fields. -/
def kBlock (j : Judged) : Option (Ix.Kernel.Declaration .source × Ix.Kernel.BlockRecords .source) := do
  let inds := j.names.filterMap fun n => match findIn j.cs n with
    | some (.inductInfo v) => some v
    | _ => none
  let v0 ← inds.head?
  let ctors := inds.map fun v => v.ctors.filterMap fun c => match findIn j.cs c with
    | some (.ctorInfo cv) => some cv
    | _ => none
  let recs := j.cs.toList.filterMap fun | .recInfo rv => some rv | _ => none
  let block := annBlock (kEnv j) <|
    inds.map (fun v => .indInfo (kCVOf v.toConstantVal) {}) ++
    ctors.flatten.map (fun c => .ctorInfo (kCVOf c.toConstantVal) c.numParams c.numFields) ++
    recs.map (kRec v0.levelParams)
  let ctorTy := fun (c : ConstructorVal) => match block.find? (·.toConstantVal.name == key c.name) with
    | some ci => ci.toConstantVal.type
    | none => toK c.levelParams c.type
  let records : Ix.Kernel.BlockRecords .source :=
    { inds := inds.map fun v =>
        { isUnsafe := v.isUnsafe, lvls := v.levelParams.length, params := v.numParams,
          indices := v.numIndices }
      ctors := ctors.map fun cs => cs.map fun c =>
        { isUnsafe := c.isUnsafe, lvls := c.levelParams.length, cidx := c.cidx,
          params := c.numParams, fields := c.numFields, type := ctorTy c }
      recs := recs.map fun rv =>
        { isUnsafe := rv.isUnsafe, k := rv.k, lvls := rv.levelParams.length,
          params := rv.numParams, indices := rv.numIndices, motives := rv.numMotives,
          minors := rv.numMinors, ruleFields := rv.rules.map (·.nfields) } }
  pure (.indDecl block v0.numParams, records)

inductive Outcome where
  | accept (env : Ix.Kernel.Env .source)
  | refuse (kind msg : String)

def Outcome.show : Outcome → String
  | .accept _ => "accept"
  | .refuse k m => s!"{k}: {(m.take 150).toString}"

/-- The installer's entry on one declaration. -/
def install (env : Ix.Kernel.Env .source) (d : Ix.Kernel.Declaration .source)
    (recs? : Option (Ix.Kernel.BlockRecords .source)) : Outcome :=
  match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env d recs? with
  | .ok env' => .accept env'
  | .error e =>
    let kind := match e with
      | .invalid _ => "reject"
      | .notImplemented _ => "decline"
      | .internal _ => "internal"
    .refuse kind (Ix.Kernel.CheckError.render toString e)

/-- The installer's verdict is Lean's: accept where Lean accepts, refuse (not by an
internal error) where Lean rejects; otherwise only a documented difference. -/
def installerOk (j : Judged) (o : Outcome) (differs : Bool) : Bool :=
  match j.lean, o with
  | .accept, .accept _ => true
  | .reject _, .refuse k _ => k != "internal"
  | _, _ => differs

/-- Structure η or unit-likeness of an installed former. -/
def etaOf (env : Ix.Kernel.Env .source) (S : Name) : Option Bool :=
  match env.find? (key S) with
  | some (.indInfo _ caps) => some (caps.eta || caps.unitlike)
  | _ => none

def runMeta' (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<gate-install>", fileMap := default, maxHeartbeats := 0 }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  pure a

/-- One presented block through the installer: the row text, and whether it agrees. -/
def installRow (base : Environment) (p : Presented) (differs : Bool) (eta : Option (Name × Bool))
    (noRecords bumpRecLvls : Bool := false) (tamper : KDecl → KDecl := id) :
    IO (Judged × Outcome × Bool) := do
  let j ← runMeta' base (judge p)
  let some (d, recs) := kBlock j
    | return (j, .refuse "internal" "no inductive in the block", false)
  let d := tamper d
  let recs := if bumpRecLvls then { recs with recs := recs.recs.map fun r => { r with lvls := r.lvls + 2 } }
    else recs
  let o := install (kEnv j) d (if noRecords then none else some recs)
  let ok := installerOk j o differs && match eta, o with
    | some (S, want), .accept env => etaOf env S == some want
    | _, _ => true
  pure (j, o, ok)

/-! ## Blocks the installer refuses where Lean accepts them -/

/-- Fixtures (by id prefix) whose block Lean accepts and the installer declines, with the
reason. -/
def installerDiffers : List (String × String) :=
  [("G2/uniform_let_value", letReason), ("raw_rec/let_value_domain/", letReason),
   ("let_occ/head_let", letReason), ("let_occ/codomain_let", letReason),
   ("let/nested", letReason)]
where letReason := "G6: a `let` whose recursor counterpart is not compared with Lean's (in a \
  nested block, an auxiliary type, a former outside the first former's parameter domains, a \
  constructor's result type, or a constructor whose fields name a member)"

def installerDiffersFor (id : String) : Option String :=
  (installerDiffers.find? fun (pre, _) => id.startsWith pre).map (·.2)

/-! ## Further cases: what the installer's own checks and the stored records close -/

/-- `Expr`'s `let`s, ζ-reduced everywhere. -/
partial def zetaAll : Expr → Expr
  | .letE _ _ v b _ => zetaAll (b.instantiate1 v)
  | .app f a => .app (zetaAll f) (zetaAll a)
  | .lam n t b bi => .lam n (zetaAll t) (zetaAll b) bi
  | .forallE n t b bi => .forallE n (zetaAll t) (zetaAll b) bi
  | .mdata m e => .mdata m (zetaAll e)
  | .proj s i e => .proj s i (zetaAll e)
  | e => e

/-- The block's recursor `r` with the annotation of its type's first binder flipped. -/
def flipFirstBinder (r : KK) : KDecl → KDecl
  | .indDecl block nP => .indDecl (block.map fun
      | .recInfo cv mI rP rules =>
        if cv.name == r then
          match cv.type with
          | .forallE t b m =>
            let pw := if m.pw == .never then .ifAllZero [] else .never
            .recInfo { cv with type := .forallE t b { m with pw } } mI rP rules
          | _ => .recInfo cv mI rP rules
        else .recInfo cv mI rP rules
      | ci => ci) nP
  | d => d

structure InstallCase where
  id : String
  summary : String
  /-- Lean accepts the presented block -/
  leanAccepts : Bool
  /-- the installer refuses it -/
  refuse : Bool
  /-- a part of the installer's message -/
  msg : String := ""
  noRecords : Bool := false
  bumpRecLvls : Bool := false
  /-- applied to the declaration the installer is handed -/
  tamper : KDecl → KDecl := fun d => d
  /-- a declaration handed to the installer directly, over the empty environment -/
  direct : Option (Ix.Kernel.Declaration .source) := none
  /-- checked on the installed environment when the installer accepts -/
  post : Option (String × (Ix.Kernel.Env .source → Bool)) := none
  run : FixM Unit := pure ()

/-- Does `T`'s installed projection table carry the sort `T`'s installed former's type ends
in (after `nP` binders), and is that sort not syntactically `other`'s? -/
def tableAtOwnSort (T other : Name) (nP : Nat) (env : Ix.Kernel.Env .source) : Bool :=
  let endSort := fun (n : Name) => match env.find? (key n) with
    | some ci => match ci.toConstantVal.type.stripPis nP with
      | some (_, .sort s) => some s
      | _ => none
    | none => none
  match endSort T, endSort other, env.findProj? (key T) 0 with
  | some s, some s', some e => e.structSort == s && s != s'
  | _, _, _ => false

/-! ## Type-annotation wrappers -/

def l1 : Level := .succ .zero
def l2 : Level := .succ l1
def outP (t : Expr) (u : Level) : Expr := mkApp (cst ``outParam [u]) t
def semiOutP (t : Expr) (u : Level) : Expr := mkApp (cst ``semiOutParam [u]) t
def optP (t d : Expr) (u : Level) : Expr := mkApp2 (cst ``optParam [u]) t d
def autoP (t : Expr) (u : Level) : Expr := mkApp2 (cst ``autoParam [u]) t (cst ``Lean.Syntax.missing)

/-- A recursor with `f` applied to its type and to every rule's right-hand side. -/
def mapRecTerms (f : Expr → Expr) (r : RecursorVal) : RecursorVal :=
  { r with type := f r.type, rules := r.rules.map fun rl => { rl with rhs := f rl.rhs } }

/-- A recursor with `f` applied to every rule's right-hand side. -/
def mapRecRules (f : Expr → Expr) (r : RecursorVal) : RecursorVal :=
  { r with rules := r.rules.map fun rl => { rl with rhs := f rl.rhs } }

/-- The first binder's domain (`∀` or `λ`) replaced by `d`. -/
def setDom0 (d : Expr) : Expr → Expr
  | .forallE n _ b bi => .forallE n d b bi
  | .lam n _ b bi => .lam n d b bi
  | e => e

/-- The domain of the `k`-th leading `λ` replaced by `d`. -/
def setLamDom (d : Expr) : Nat → Expr → Expr
  | 0, .lam n _ b bi => .lam n d b bi
  | k + 1, .lam n t b bi => .lam n t (setLamDom d k b) bi
  | _, e => e

/-- `f` applied below the `k` leading `λ`s. -/
def underLams (k : Nat) (f : Expr → Expr) : Expr → Expr :=
  match k with
  | 0 => f
  | k + 1 => fun
    | .lam n t b bi => .lam n t (underLams k f b) bi
    | e => e

/-- Every occurrence of `a` replaced by `b`. -/
def replaceE (a b : Expr) (e : Expr) : Expr := e.replace fun x => if x == a then some b else none

/-- Lean's block for `d`, its recursor `r`'s terms changed by `f`, handed to Lean's replay. -/
def withRec (d : Declaration) (names : List Name) (r : Name) (f : RecursorVal → RecursorVal) :
    FixM Unit := do
  let (before, after) ← admit! d
  let cs ← blockConsts after names
  discard <| leanReplayThen before names (mapRec r f cs)

def installCases : List InstallCase :=
  let u := Level.param `u
  let su := Expr.sort u
  let foo := indDecl [`u] 1 [ity `IG1.Foo (pi su su) [(`IG1.Foo.mk, pi su (pi (.bvar 0) (.app (cst `IG1.Foo [u]) (.bvar 1))))]]
  let plain := indDecl [] 0 [ity `IG2.B ty0 [(`IG2.B.t, cst `IG2.B), (`IG2.B.f, pi nat (cst `IG2.B))]]
  let t3 := fun (n : Name) => indDecl [] 0 [ity n ty0 [(n ++ `mk, cst n)]]
  let letS := indDecl [] 0 [ity `IG6.S ty0 [(`IG6.S.mk, pi (.letE `y ty0 (cst `IG6.S) nat false) (cst `IG6.S))]]
  let optO := indDecl [`u] 1 [ity `IG7.O (pi su su)
      [(`IG7.O.none, pi su (.app (cst `IG7.O [u]) (.bvar 0))),
       (`IG7.O.some, pi su (pi (.bvar 0) (.app (cst `IG7.O [u]) (.bvar 1))))]]
  let uv := Level.max u (.param `v)
  let vu := Level.max (.param `v) u
  let sortsAB := indDecl [`u, `v] 0
    [ity `IG8.A (.sort (.succ uv)) [(`IG8.A.a, cst `IG8.A [u, .param `v])],
     ity `IG8.B (.sort (.succ vu)) [(`IG8.B.mk, pi nat (cst `IG8.B [u, .param `v]))]]
  let ty1 := Expr.sort (.succ .zero)
  let natT := pi nat ty0
  let p1 := fun (n : Name) (dom : Expr) => indDecl [] 0 [ity n ty0 [(n ++ `mk, pi (pi dom (cst n)) (cst n))]]
  let p2 := fun (n : Name) (idx : Expr) => indDecl [] 0 [ity n natT
    [(n ++ `z, .app (cst n) (mkNatLit 0)), (n ++ `mk, pi (.app (cst n) idx) (.app (cst n) (mkNatLit 1)))]]
  let r1 := fun (n : Name) (idx : Expr) => indDecl [] 0 [ity n natT
    [(n ++ `z, .app (cst n) (mkNatLit 0)), (n ++ `mk, .app (cst n) idx)]]
  -- Lean's block for the ζ-reduced declaration `dz`, with constructor `c`'s type replaced by
  -- `t`, handed to Lean's replay: the installer sees the whole block, recursor included
  let withCtor := fun (dz : Declaration) (names : List Name) (c : Name) (t : Expr) => do
    let (before, after) ← admit! dz
    let cs ← blockConsts after names
    discard <| leanReplayThen before names
      (mapConst c (fun | .ctorInfo cv => .ctorInfo { cv with type := t } | ci => ci) cs)
  -- `T (α : Type) : Type | mk : (f : dom) → T α`, its non-uniform occurrence `T Nat`, and
  -- `(fun _ : Type => Type) e`, a type that mentions `e`
  let u1Ctor := fun (n : Name) (dom : Expr) => Expr.forallE `α ty0 (pi dom (.app (cst n) (.bvar 1))) .implicit
  let u1 := fun (n : Name) (dom : Expr) => indDecl [] 1 [ity n (pi ty0 ty0) [(n ++ `mk, u1Ctor n dom)]]
  let tNat := fun (n : Name) => Expr.app (cst n) nat
  let tyOf := fun (e : Expr) => Expr.app (lam ty0 ty0) e
  let type1 := Expr.sort (.succ (.succ .zero))
  let deadLet := fun (e : Expr) => Expr.letE `x nat (mkConst ``Nat.zero) e false
  let letF := indDecl [] 0 [ity `LT1.S ty0 [(`LT1.S.mk, pi (.letE `y ty0 nat (.bvar 0) false) (cst `LT1.S))]]
  let letD := fun (n : Name) => indDecl [] 0 [ity n ty0 [(n ++ `mk, pi (.letE `y ty0 nat nat false) (cst n))]]
  let mutualAB := indDecl [] 0 [ity `IG4.A ty0 [(`IG4.A.a, cst `IG4.A)], ity `IG4.B ty0 [(`IG4.B.b, cst `IG4.B)]]
  [ { id := "gate/large_elim_always_checked", summary := "Foo (α : Sort u) : Sort u | mk : α → Foo α with a large recursor: refused by G5, which every entry runs",
      leanAccepts := false, refuse := true, msg := "G5",
      run := do
        let (before, after) ← admit! foo
        let some rv := (leanFamily after [`IG1.Foo]).head? | throwError "no recursor"
        let rvF := { rv with levelParams := `gate_v :: rv.levelParams }
        discard <| leanReplayThen before [`IG1.Foo] (mapRec rv.name (fun _ => rvF) (← blockConsts after [`IG1.Foo])) },
    { id := "records/missing", summary := "B | t | f : Nat → B without its stored records: rejected by G1",
      leanAccepts := true, refuse := true, msg := "G1", noRecords := true,
      run := discard <| admit! plain },
    { id := "records/rec_level_count", summary := "B's recursor record carries n + 2 level parameters, the declaration n: rejected by G1",
      leanAccepts := true, refuse := true, msg := "G1", bumpRecLvls := true,
      run := discard <| admit! plain },
    { id := "records/rec_k", summary := "B's recursor record with its K flag set: rejected by G1",
      leanAccepts := false, refuse := true, msg := "G1",
      run := do
        let (before, after) ← admit! plain
        let cs ← blockConsts after [`IG2.B]
        discard <| leanReplayThen before [`IG2.B] (mapRec `IG2.B.rec (fun r => { r with k := true }) cs) },
    { id := "rec_name/taken", summary := "T | mk where T.rec is already declared (Lean: already declared 'T.rec'): refused",
      leanAccepts := false, refuse := true,
      run := do
        let .ok after := (← getEnv).toKernelEnv.addDecl {} (t3 `IG3a.T) | throwError "T"
        let cs ← blockConsts after [`IG3a.T]
        addDecl (defnD `IG3a.T.rec nat (mkNatLit 0))
        discard <| leanReplayThen (← getEnv).toKernelEnv [`IG3a.T] cs },
    { id := "rec_name/renamed", summary := "T | mk with its recursor named T.elim (Lean declares T.rec): refused by the Source-mode name pin",
      leanAccepts := false, refuse := true, msg := "named as Lean names it",
      run := do
        let before := (← getEnv).toKernelEnv
        let .ok after := before.addDecl {} (t3 `IG3b.T) | throwError "T"
        let cs ← blockConsts after [`IG3b.T]
        let ren := fun (n : Name) => if n == `IG3b.T.rec then some `IG3b.T.elim else none
        discard <| leanReplayThen before [`IG3b.T]
          (cs.map fun | .recInfo rv => .recInfo (renameRec ren rv) | c => c) },
    { id := "rec_name/lean", summary := "T | mk with Lean's T.rec: accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (t3 `IG3c.T) },
    { id := "rec_order/two_recs_one_member", summary := "mutual A | a, B | b with B.rec eliminating A: refused",
      leanAccepts := false, refuse := true,
      run := do
        let (before, after) ← admit! mutualAB
        let fam := leanFamily after [`IG4.A, `IG4.B]
        let some ra := fam.head? | throwError "A.rec"
        let cs ← blockConsts after [`IG4.A, `IG4.B]
        discard <| leanReplayThen before [`IG4.A, `IG4.B] (mapRec `IG4.B.rec (fun _ => { ra with name := `IG4.B.rec }) cs) },
    { id := "recursor/let_expanded", summary := "S | mk : (let y := S; Nat) → S with its recursor's `let`s ζ-expanded (not Lean's): declined, as the block with Lean's recursor is",
      leanAccepts := false, refuse := true, msg := "`let`",
      run := do
        let (before, after) ← admit! letS
        let cs ← blockConsts after [`IG6.S]
        discard <| leanReplayThen before [`IG6.S] (mapRec `IG6.S.rec
          (fun r => { r with type := zetaAll r.type, rules := r.rules.map fun rl => { rl with rhs := zetaAll rl.rhs } }) cs) },
    { id := "recursor/binder_annotation_flipped", summary := "B's recursor with its first binder's sort annotation flipped: accepted, the installed recursor takes every binder's annotation from the generated one (annotations are IxCK's, Lean's recursor has none)",
      leanAccepts := true, refuse := false,
      tamper := flipFirstBinder (key `IG2.B.rec),
      run := discard <| admit! plain },
    { id := "recursor/level_respelled_in_rules", summary := "O.{u} (α : Sort u) | none | some : α → O α with every level of its recursor's rules respelt equivalently (u ↦ max u u): accepted, a documented difference (G6 compares levels up to equivalence)",
      leanAccepts := false, refuse := false,
      run := do
        let (before, after) ← admit! optO
        let cs ← blockConsts after [`IG7.O]
        discard <| leanReplayThen before [`IG7.O] (mapRec `IG7.O.rec
          (fun r => { r with rules := r.rules.map fun rl =>
            { rl with rhs := rl.rhs.replaceLevel fun l => some (respell l) } }) cs) },
    { id := "recursor/level_respelled_in_param", summary := "O.{u} (α : Sort u)'s recursor with the level of its parameter's domain respelt equivalently (u ↦ max u u): accepted, a documented difference (G6 compares levels up to equivalence and installs the stored spelling)",
      leanAccepts := false, refuse := false,
      run := do
        let (before, after) ← admit! optO
        let cs ← blockConsts after [`IG7.O]
        discard <| leanReplayThen before [`IG7.O] (mapRec `IG7.O.rec
          (fun r => { r with type := respellAt [0] 0 r.type }) cs) },
    { id := "recursor/level_respelled_in_minors", summary := "O.{u} (α : Sort u)'s recursor with the levels of its minor premises' domains respelt equivalently (u ↦ max u u): accepted, a documented difference (G6 compares levels up to equivalence and installs the stored spelling)",
      leanAccepts := false, refuse := false,
      run := do
        let (before, after) ← admit! optO
        let cs ← blockConsts after [`IG7.O]
        discard <| leanReplayThen before [`IG7.O] (mapRec `IG7.O.rec
          (fun r => { r with type := respellAt [2, 3] 0 r.type }) cs) },
    { id := "recursor/level_respelled_in_motive", summary := "O.{u} (α : Sort u)'s recursor with the levels of its motive's domain respelt equivalently (u ↦ max u u): Lean rejects; refused at the recursor stage",
      leanAccepts := false, refuse := true, msg := "target rec",
      run := do
        let (before, after) ← admit! optO
        let cs ← blockConsts after [`IG7.O]
        discard <| leanReplayThen before [`IG7.O] (mapRec `IG7.O.rec
          (fun r => { r with type := respellAt [1] 0 r.type }) cs) },
    { id := "tables/member_own_sort", summary := "mutual A : Type (max u v) | a, B : Type (max v u) | mk : Nat → B: accepted, and B's projection table carries B's own sort, not A's",
      leanAccepts := true, refuse := false,
      post := some ("B's table at B's sort", tableAtOwnSort `IG8.B `IG8.A 0),
      run := discard <| admit! sortsAB },
    { id := "let_occ/pi_domain", summary := "T | mk : ((let y : Type := T → Nat; Nat) → T) → T, with the recursor of its ζ-reduced form: the `let` below the head hides a non-positive occurrence; refused",
      leanAccepts := false, refuse := true,
      run := withCtor (p1 `GL1.T nat) [`GL1.T] `GL1.T.mk
        (pi (pi (.letE `y ty1 (pi (cst `GL1.T) nat) nat false) (cst `GL1.T)) (cst `GL1.T)) },
    { id := "let_occ/pi_domain/zeta", summary := "T | mk : (Nat → T) → T (the same, ζ-reduced): accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (p1 `GL1z.T nat) },
    { id := "let_occ/index_arg", summary := "T : Nat → Type | z : T 0 | mk : T (let x : Type := T 0; 0) → T 1: refused",
      leanAccepts := false, refuse := true,
      run := withCtor (p2 `GL2.T (mkNatLit 0)) [`GL2.T] `GL2.T.mk
        (pi (.app (cst `GL2.T) (.letE `x ty1 (.app (cst `GL2.T) (mkNatLit 0)) (mkNatLit 0) false))
          (.app (cst `GL2.T) (mkNatLit 1))) },
    { id := "let_occ/index_arg/zeta", summary := "T : Nat → Type | z : T 0 | mk : T 0 → T 1: accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (p2 `GL2z.T (mkNatLit 0)) },
    { id := "let_occ/result_index", summary := "T : Nat → Type | z : T 0 | mk : T (let x : Type := T 0; 1): refused",
      leanAccepts := false, refuse := true,
      run := withCtor (r1 `GL3.T (mkNatLit 1)) [`GL3.T] `GL3.T.mk
        (.app (cst `GL3.T) (.letE `x ty1 (.app (cst `GL3.T) (mkNatLit 0)) (mkNatLit 1) false)) },
    { id := "let_occ/result_index/zeta", summary := "T : Nat → Type | z : T 0 | mk : T 1: accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (r1 `GL3z.T (mkNatLit 1)) },
    { id := "let_uniform/let_type", summary := "T (α : Type) | mk : (let x : (fun _ => Type) (T Nat) := Nat; x) → T α, with the recursor of its ζ-reduced form: a non-uniform occurrence in a `let`'s type; refused by G2, which reads the `let` as declared",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (u1 `GLU1.T nat) [`GLU1.T] `GLU1.T.mk
        (u1Ctor `GLU1.T (.letE `x (tyOf (tNat `GLU1.T)) nat (.bvar 0) false)) },
    { id := "let_uniform/let_value", summary := "T (α : Type) | mk : (let x : Nat := (fun _ : Type => Nat.zero) (T Nat); Nat) → T α: a non-uniform occurrence in a `let`'s unused value; refused by G2",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (u1 `GLU2.T nat) [`GLU2.T] `GLU2.T.mk
        (u1Ctor `GLU2.T (.letE `x nat (.app (lam ty0 (mkConst ``Nat.zero)) (tNat `GLU2.T)) nat false)) },
    { id := "let_uniform/nested_let", summary := "T (α : Type) | mk : (let y : Type := Nat; let x : (fun _ => Type) (T Nat) := y; x) → T α: a non-uniform occurrence in an inner `let`'s type; refused by G2",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (u1 `GLU3.T nat) [`GLU3.T] `GLU3.T.mk
        (u1Ctor `GLU3.T (.letE `y ty0 nat (.letE `x (tyOf (tNat `GLU3.T)) (.bvar 0) (.bvar 0) false) false)) },
    { id := "let_uniform/ctor_param", summary := "T (α : Type) | mk : {α : let x : (fun _ => Type 1) (T Nat) := Type; x} → Nat → T α: a non-uniform occurrence in a `let` in a constructor parameter's domain; refused by G2",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (u1 `GLU4.T nat) [`GLU4.T] `GLU4.T.mk
        (.forallE `α (.letE `x (.app (lam ty0 type1) (tNat `GLU4.T)) type1 ty0 false)
          (pi nat (.app (cst `GLU4.T) (.bvar 1))) .implicit) },
    { id := "let_uniform/own_type", summary := "T : (α : let x : (fun _ => Type 1) (T Nat) := Type; x) → Type | mk : Nat → T α: the block in a `let` in its own type; refused (an unknown constant), as Lean refuses it",
      leanAccepts := false, refuse := true, msg := "unknown constant",
      run := do
        let (before, after) ← admit! (u1 `GLU5.T nat)
        let cs ← blockConsts after [`GLU5.T]
        let ownTy := Expr.forallE `α (.letE `x (.app (lam ty0 type1) (tNat `GLU5.T)) type1 ty0 false) ty0 .default
        discard <| leanReplayThen before [`GLU5.T]
          (mapConst `GLU5.T (fun | .inductInfo v => .inductInfo { v with type := ownTy } | ci => ci) cs) },
    { id := "let_uniform/result_index", summary := "T (α : Type) : Nat → Type | mk : T α (let x : (fun _ => Type) (T Nat Nat.zero) := Nat; Nat.zero): a non-uniform occurrence in a `let` in a result index; refused by G2",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (indDecl [] 1 [ity `GLU6.T (pi ty0 (pi nat ty0))
          [(`GLU6.T.mk, .forallE `α ty0 (mkAppN (cst `GLU6.T) #[.bvar 0, mkConst ``Nat.zero]) .implicit)]])
        [`GLU6.T] `GLU6.T.mk
        (.forallE `α ty0 (mkAppN (cst `GLU6.T) #[.bvar 0,
          .letE `x (tyOf (mkAppN (cst `GLU6.T) #[nat, mkConst ``Nat.zero])) nat (mkConst ``Nat.zero) false]) .implicit) },
    { id := "let_uniform/redex_control", summary := "T (α : Type) | mk : (fun _ : Type => Nat) (T Nat) → T α: the same occurrence under a β-redex, no `let`; refused by G2",
      leanAccepts := false, refuse := true, msg := "G2",
      run := withCtor (u1 `GLU7.T nat) [`GLU7.T] `GLU7.T.mk
        (u1Ctor `GLU7.T (.app (lam ty0 nat) (tNat `GLU7.T))) },
    { id := "let_occ/head_let", summary := "T | mk : (let y : Type := T; Nat) → T (a `let` naming the member at the head of a field domain): Lean accepts; declined, a listed difference (`installerDiffers`)",
      leanAccepts := true, refuse := true, msg := "`let`",
      run := discard <| admit! (indDecl [] 0 [ity `GL4.T ty0 [(`GL4.T.mk, pi (.letE `y ty1 (cst `GL4.T) nat false) (cst `GL4.T))]]) },
    { id := "let_occ/codomain_let", summary := "T | mk : (Nat → let y : Type := T; T) → T: Lean accepts; declined, a listed difference (`installerDiffers`)",
      leanAccepts := true, refuse := true, msg := "`let`",
      run := discard <| admit! (
        indDecl [] 0 [ity `GL5.T ty0 [(`GL5.T.mk, pi (pi nat (.letE `y ty1 (cst `GL5.T) (cst `GL5.T) false)) (cst `GL5.T))]]) },
    { id := "recursor/constructor_keys", summary := "B's generated recursor in constructor order",
      leanAccepts := true, refuse := false,
      run := discard <| admit! plain },
    { id := "recursor/wrong_constructor_key", summary := "B's first rule names the second constructor, with its original field count and RHS",
      leanAccepts := false, refuse := true, msg := "constructor key",
      run := do
        let (before, after) ← admit! plain
        let cs ← blockConsts after [`IG2.B]
        discard <| leanReplayThen before [`IG2.B] (mapRec `IG2.B.rec (fun r => { r with rules :=
          match r.rules with
          | first :: second :: rest => { first with ctor := second.ctor } :: second :: rest
          | rules => rules }) cs) },
    { id := "recursor/dead_let_type", summary := "B's recursor with its type wrapped in a dead `let _x : Nat := Nat.zero`: refused (by the recursor stage, before G6), as Lean's replay refuses it",
      leanAccepts := false, refuse := true,
      run := do
        let (before, after) ← admit! plain
        let cs ← blockConsts after [`IG2.B]
        discard <| leanReplayThen before [`IG2.B] (mapRec `IG2.B.rec (fun r => { r with type := deadLet r.type }) cs) },
    { id := "recursor/dead_let_rule", summary := "B's recursor with its first rule's right-hand side wrapped in the same dead `let`: refused by G6 (`checkStoredRecs`)",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := do
        let (before, after) ← admit! plain
        let cs ← blockConsts after [`IG2.B]
        discard <| leanReplayThen before [`IG2.B] (mapRec `IG2.B.rec (fun r => { r with rules :=
          match r.rules with
          | rl :: rest => { rl with rhs := deadLet rl.rhs } :: rest
          | [] => [] }) cs) },
    { id := "tables/prop_spellings", summary := "mutual A : Prop | a, B : Sort (imax u 0) | mk : A → B: both members' sorts decided `Prop`; Lean's verdict recorded beside the installer's",
      leanAccepts := true, refuse := false,
      post := some ("B's table at B's sort", tableAtOwnSort `IG9.B `IG9.A 0),
      run := discard <| admit! (indDecl [`u] 0
        [ity `IG9.A (.sort .zero) [(`IG9.A.a, cst `IG9.A [u])],
         ity `IG9.B (.sort (.imax u .zero)) [(`IG9.B.mk, pi (cst `IG9.A [u]) (cst `IG9.B [u]))]]) },
    { id := "wrap/param_out", summary := "class C (α : outParam Type) where x : α: Lean accepts, its recursor's parameter consumed; accepted, the stored recursor installed",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 1 [ity `WR1.C (pi (outP ty0 l2) ty0)
        [(`WR1.C.mk, pi (outP ty0 l2) (pi (.bvar 0) (.app (cst `WR1.C) (.bvar 1))))]]) },
    { id := "wrap/param_semiout", summary := "class C (α : semiOutParam Type) where x : α: accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 1 [ity `WR2.C (pi (semiOutP ty0 l2) ty0)
        [(`WR2.C.mk, pi (semiOutP ty0 l2) (pi (.bvar 0) (.app (cst `WR2.C) (.bvar 1))))]]) },
    { id := "wrap/index_opt", summary := "T : optParam Nat 0 → Type | mk : T 0: the index consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR3.T (pi (optP nat (mkNatLit 0) l1) ty0)
        [(`WR3.T.mk, .app (cst `WR3.T) (mkNatLit 0))]]) },
    { id := "wrap/field_opt", summary := "S | mk (n : optParam Nat 0): the field consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR4.S ty0 [(`WR4.S.mk, pi (optP nat (mkNatLit 0) l1) (cst `WR4.S))]]) },
    { id := "wrap/field_auto", summary := "S | mk (n : Nat) (h : autoParam (n = n) _): the field consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR5.S ty0
        [(`WR5.S.mk, pi nat (pi (autoP (eq1 nat (.bvar 0) (.bvar 0)) .zero) (cst `WR5.S)))]]) },
    { id := "wrap/reflexive_binder", summary := "T | mk : ((x : optParam Nat 0) → T) → T: the field kept (a Π), the hypothesis's binder consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR6.T ty0
        [(`WR6.T.mk, pi (pi (optP nat (mkNatLit 0) l1) (cst `WR6.T)) (cst `WR6.T))]]) },
    { id := "wrap/nested_layers", summary := "S | mk (x : optParam (outParam Nat) 0): both layers consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR7.S ty0
        [(`WR7.S.mk, pi (optP (outP nat l1) (mkNatLit 0) l1) (cst `WR7.S))]]) },
    { id := "wrap/mutual_params", summary := "mutual A (α : outParam Type) | mk : α → A α, B (α : Type) | mk : B α: Lean's parameters are the first member's, consumed; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 1
        [ity `WR8.A (pi (outP ty0 l2) ty0) [(`WR8.A.mk, pi (outP ty0 l2) (pi (.bvar 0) (.app (cst `WR8.A) (.bvar 1))))],
         ity `WR8.B (pi ty0 ty0) [(`WR8.B.mk, pi ty0 (.app (cst `WR8.B) (.bvar 0)))]]) },
    { id := "wrap/flatorder_kept", summary := "S | mk (x : Lean.Order.FlatOrder 0): not one of Lean's names, kept; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR9.S ty0
        [(`WR9.S.mk, pi (mkApp2 (cst ``Lean.Order.FlatOrder [l1]) nat (mkNatLit 0)) (cst `WR9.S))]]) },
    { id := "wrap/kept_where_consumed", summary := "class C (α : outParam Type)'s recursor with outParam kept at its parameter, in its type and rule: Lean rejects; rejected (Source mode consumes by name, mandatorily)",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 1 [ity `WR10.C (pi (outP ty0 l2) ty0)
          [(`WR10.C.mk, pi (outP ty0 l2) (pi (.bvar 0) (.app (cst `WR10.C) (.bvar 1))))]])
        [`WR10.C] `WR10.C.rec (mapRecTerms (setDom0 (outP ty0 l2))) },
    { id := "wrap/user_identity_consumed", summary := "def W (α : Type) : Type := α; S | mk (x : W Nat), its recursor with W consumed: Lean rejects (not one of its names); rejected",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := do
        addDecl (defnD `WR11.W (pi ty0 ty0) (lam ty0 (.bvar 0)))
        withRec (indDecl [] 0 [ity `WR11.S ty0 [(`WR11.S.mk, pi (.app (cst `WR11.W) nat) (cst `WR11.S))]])
          [`WR11.S] `WR11.S.rec (mapRecTerms (replaceE (.app (cst `WR11.W) nat) nat)) },
    { id := "wrap/below_head", summary := "S | mk (f : Nat → optParam Nat 0), its recursor with the inner optParam consumed: Lean rejects (head only); rejected",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 0 [ity `WR12.S ty0 [(`WR12.S.mk, pi (pi nat (optP nat (mkNatLit 0) l1)) (cst `WR12.S))]])
        [`WR12.S] `WR12.S.rec (mapRecTerms (replaceE (optP nat (mkNatLit 0) l1) nat)) },
    { id := "wrap/rule_mismatch", summary := "S | mk (n : optParam Nat 0), its recursor's type consumed and its rule's λ over n kept: Lean rejects; rejected (one choice per position)",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 0 [ity `WR13.S ty0 [(`WR13.S.mk, pi (optP nat (mkNatLit 0) l1) (cst `WR13.S))]])
        [`WR13.S] `WR13.S.rec (mapRecRules (setLamDom (optP nat (mkNatLit 0) l1) 2)) },
    { id := "wrap/nested_aux", summary := "T | mk : List (optParam Nat 0 × T) → T: Lean accepts, its auxiliary recursors consuming the wrapper at Prod.mk's field; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR14.T ty0
        [(`WR14.T.mk, pi (.app (cst ``List [.zero]) (mkApp2 (cst ``Prod [.zero, .zero]) (optP nat (mkNatLit 0) l1) (cst `WR14.T))) (cst `WR14.T))]]) },
    { id := "wrap/nested_aux_control", summary := "T | mk : List (Nat × T) → T with its auxiliary recursor T.rec_1's rules wrapped in a dead `let`: Lean rejects; rejected",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 0 [ity `WR15.T ty0
          [(`WR15.T.mk, pi (.app (cst ``List [.zero]) (mkApp2 (cst ``Prod [.zero, .zero]) nat (cst `WR15.T))) (cst `WR15.T))]])
        [`WR15.T] `WR15.T.rec_1
        (mapRecRules fun rhs => .letE `_x nat (mkNatLit 0) rhs false) },
    { id := "wrap/aux_auto_nested", summary := "T | mk (n : Nat) (h : autoParam (n = n) _) (xs : List T): Lean accepts, every recursor's minor premise for mk taking h : n = n; accepted (T.rec_1's major premise List.{0} T read as the generated one's)",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR17.T ty0 [(`WR17.T.mk, pi nat (pi (autoP (eq1 nat (.bvar 0) (.bvar 0)) .zero)
        (pi (.app (cst ``List [.zero]) (cst `WR17.T)) (cst `WR17.T))))]]) },
    { id := "wrap/aux_kept_where_consumed", summary := "the same, its auxiliary recursor T.rec_1 keeping autoParam at h: Lean rejects (its auxiliary recursors share the minor premises, wrapper consumed); rejected",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 0 [ity `WR18.T ty0 [(`WR18.T.mk, pi nat (pi (autoP (eq1 nat (.bvar 0) (.bvar 0)) .zero)
          (pi (.app (cst ``List [.zero]) (cst `WR18.T)) (cst `WR18.T))))]])
        [`WR18.T] `WR18.T.rec_1 (mapRecTerms (replaceE (eq1 nat (.bvar 0) (.bvar 0)) (autoP (eq1 nat (.bvar 0) (.bvar 0)) .zero))) },
    { id := "wrap/aux_below_head", summary := "T | mk (f : Nat → optParam Nat 0) (xs : List T), its auxiliary recursor T.rec_1 with the inner optParam consumed: Lean rejects (head only); rejected",
      leanAccepts := false, refuse := true, msg := "the stored recursor is not Lean's",
      run := withRec (indDecl [] 0 [ity `WR19.T ty0 [(`WR19.T.mk, pi (pi nat (optP nat (mkNatLit 0) l1))
          (pi (.app (cst ``List [.zero]) (cst `WR19.T)) (cst `WR19.T)))]])
        [`WR19.T] `WR19.T.rec_1 (mapRecTerms (replaceE (optP nat (mkNatLit 0) l1) nat)) },
    { id := "wrap/aux_major_level_respelled", summary := "T | mk : List (Nat × T) → T, its auxiliary recursor T.rec_1's type with List.{0} respelt List.{max 0 0}: Lean rejects; declined (the stored type is Lean's up to equivalent levels, its major premise not read as the generated one's)",
      leanAccepts := false, refuse := true, msg := "major premise is not read as the generated one's",
      run := withRec (indDecl [] 0 [ity `WR20.T ty0
          [(`WR20.T.mk, pi (.app (cst ``List [.zero]) (mkApp2 (cst ``Prod [.zero, .zero]) nat (cst `WR20.T))) (cst `WR20.T))]])
        [`WR20.T] `WR20.T.rec_1 (fun r => { r with type := replaceE (cst ``List [.zero]) (cst ``List [.max .zero .zero]) r.type }) },
    { id := "let/field", summary := "S | mk : (let y : Type := Nat; y) → S: Lean accepts, its recursor keeping the `let` at the field; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! letF },
    { id := "let/param", summary := "T (α : let k : Type 1 := Type; k) | mk : α → T α: Lean accepts, its recursor keeping the `let` at the parameter; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 1 [ity `LT2.T (pi (.letE `k (.sort l2) ty0 (.bvar 0) false) ty0)
        [(`LT2.T.mk, pi (.letE `k (.sort l2) ty0 (.bvar 0) false) (pi (.bvar 0) (.app (cst `LT2.T) (.bvar 1))))]]) },
    { id := "let/auto_field", summary := "S | mk (n : Nat) (h : autoParam (let m := n; m = m) _): Lean accepts, the wrapper consumed down to the `let`, kept; accepted",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `LT3.S ty0 [(`LT3.S.mk, pi nat
        (pi (autoP (.letE `m nat (.bvar 0) (eq1 nat (.bvar 0) (.bvar 0)) false) .zero) (cst `LT3.S)))]]) },
    { id := "let/value_differs", summary := "S | mk : (let y : Type := Nat; Nat) → S, its recursor's `let` value Bool (the ζ-reduct unchanged): Lean rejects; declined",
      leanAccepts := false, refuse := true, msg := "a stored `let` is not shown to be the declared one",
      run := withRec (letD `LT4.S) [`LT4.S] `LT4.S.rec (mapRecTerms (replaceE (.letE `y ty0 nat nat false) (.letE `y ty0 (cst ``Bool) nat false))) },
    { id := "let/type_differs", summary := "the same block, its recursor's `let` typed (fun _ : Nat => Type) 0 (Lean's is typed Type; the ζ-reduct unchanged): Lean rejects; declined",
      leanAccepts := false, refuse := true, msg := "a stored `let` is not shown to be the declared one",
      run := withRec (letD `LT5.S) [`LT5.S] `LT5.S.rec (mapRecTerms (replaceE (.letE `y ty0 nat nat false) (.letE `y (.app (lam nat ty0) (mkNatLit 0)) nat nat false))) },
    { id := "let/substituted", summary := "S | mk : (let y : Type := Nat; y) → S, its recursor ζ-reduced (Lean's keeps the `let`): Lean rejects; declined",
      leanAccepts := false, refuse := true, msg := "a stored `let` is not shown to be the declared one",
      run := withRec letF [`LT1.S] `LT1.S.rec (mapRecTerms zetaAll) },
    { id := "let/added", summary := "S | mk : (let y : Type := Nat; y) → S, its recursor's rule body wrapped in a dead `let` (Lean's body has none): Lean rejects; declined",
      leanAccepts := false, refuse := true, msg := "a stored `let` is not shown to be the declared one",
      run := withRec letF [`LT1.S] `LT1.S.rec (mapRecRules (underLams 3 fun b => deadLet (b.liftLooseBVars 0 1))) },
    { id := "let/added_no_let_block", summary := "S | mk : Nat → S, its recursor's field domain a `let` whose ζ-reduct is Nat: Lean rejects; rejected (no `let` in the declared terms)",
      leanAccepts := false, refuse := true,
      run := withRec (indDecl [] 0 [ity `LT6.S ty0 [(`LT6.S.mk, pi nat (cst `LT6.S))]]) [`LT6.S] `LT6.S.rec
        (mapRecRules (setLamDom (.letE `y ty0 nat (.bvar 0) false) 2)) },
    { id := "let/nested", summary := "T | mk : (let y : Type := Nat; y) → List T → T: Lean accepts; declined (a nested block with a `let`), a listed difference (`installerDiffers`)",
      leanAccepts := true, refuse := true, msg := "`let`",
      run := discard <| admit! (indDecl [] 0 [ity `LT7.T ty0 [(`LT7.T.mk, pi (.letE `y ty0 nat (.bvar 0) false)
        (pi (.app (cst ``List [.zero]) (cst `LT7.T)) (cst `LT7.T)))]]) },
    { id := "wrap/ih_whnf", summary := "T | mk : (Nat → outParam (Nat → T)) → T: Lean accepts, its hypothesis's telescope taken after whnf ((a_1 a_2 : Nat) → motive (a a_1 a_2)), the field kept",
      leanAccepts := true, refuse := false,
      run := discard <| admit! (indDecl [] 0 [ity `WR16.T ty0
        [(`WR16.T.mk, pi (pi nat (outP (pi nat (cst `WR16.T)) l1)) (cst `WR16.T))]]) },
    { id := "anchor/and_mismatch", summary := "an inductive declared at And's anchor with a type that is not And's specification: declined before install",
      leanAccepts := false, refuse := true, msg := "role specification mismatch",
      direct := some (.indDecl [.indInfo { name := .role .and, levelParams := [], type := .sort (.succ .zero) } {}] 0) } ]

def main : IO UInt32 := do
  let start ← IO.monoMsNow
  let base ← baseEnv #[`Init]
  let mut bad := 0
  let mut instBad := 0
  IO.println "| fixture | Lean v4.34.1 | pinned | gate | expected | Lean on the block | installer | installer as Lean |"
  IO.println "| --- | --- | --- | --- | --- | --- | --- | --- |"
  for fx in fixtures do
    let ref ← IO.mkRef none
    let r ← (runMeta base (fx.run.run ref)).toBaseIO
    match r with
    | .error e =>
      bad := bad + 1
      IO.println s!"| {fx.id} | run error: {e} | | | | | | |"
    | .ok (lv, g) =>
      let leanOk := fx.lean.matches lv
      let gateOk := fx.gate.matches g
      let documented := fx.lean != .accept || fx.gate == .ok || fx.differs.isSome
      unless leanOk && gateOk && documented do bad := bad + 1
      let pinned := if leanOk then "same" else s!"DIFFERS from {fx.lean.show}"
      let expected := if !gateOk then s!"NOT {repr fx.gate}"
        else if !documented then "stricter than Lean without `differs`" else "same"
      let eta : Option (Name × Bool) :=
        if fx.id.endsWith "/eta" then
          match fx.id.splitOn "/" with
          | [_, _, s, _] => some (s.toName, lv == .accept)
          | _ => none
        else none
      match ← ref.get with
      | none =>
        instBad := instBad + 1
        IO.println s!"| {fx.id} | {lv.show} | {pinned} | {verdictStr g} | {expected} | | no block handed to Lean | NO |"
      | some p =>
        match ← (installRow base p (fx.differs.isSome || (installerDiffersFor fx.id).isSome) eta).toBaseIO with
        | .error e =>
          instBad := instBad + 1
          IO.println s!"| {fx.id} | {lv.show} | {pinned} | {verdictStr g} | {expected} | | run error: {e} | NO |"
        | .ok (j, o, ok) =>
          unless ok do instBad := instBad + 1
          IO.println s!"| {fx.id} | {lv.show} | {pinned} | {verdictStr g} | {expected} | {j.lean.show} | {o.show} | {if ok then "yes" else "NO"} |"
  IO.println ""
  IO.println "| case | Lean on the block | installer | expected |"
  IO.println "| --- | --- | --- | --- |"
  for c in installCases do
    let contains := fun (s : String) => c.msg.isEmpty || (s.splitOn c.msg).length > 1
    match c.direct with
    | some d =>
      let o := install ⟨[]⟩ d none
      let ok := match o with
        | .refuse k m => c.refuse && k != "internal" && contains m
        | .accept _ => !c.refuse
      unless ok do instBad := instBad + 1
      IO.println s!"| {c.id} | (not a Lean declaration) | {o.show} | {if ok then "yes" else "NO"} |"
    | none =>
      let ref ← IO.mkRef none
      match ← (runMeta base (c.run.run ref)).toBaseIO with
      | .error e =>
        instBad := instBad + 1
        IO.println s!"| {c.id} | run error: {e} | | NO |"
      | .ok () =>
        match ← ref.get with
        | none =>
          instBad := instBad + 1
          IO.println s!"| {c.id} | no block handed to Lean | | NO |"
        | some p =>
          let (j, o, _) ← installRow base p false none c.noRecords c.bumpRecLvls c.tamper
          let leanOk := (j.lean == .accept) == c.leanAccepts
          let ok := leanOk && match o with
            | .refuse k m => c.refuse && k != "internal" && contains m
            | .accept env => !c.refuse && (c.post.map (·.2 env)).getD true
          unless ok do instBad := instBad + 1
          IO.println s!"| {c.id} | {j.lean.show} | {o.show} | {if ok then "yes" else "NO"} |"
  IO.println s!"{fixtures.length} fixtures, {bad} failing the gate checks, {instBad} failing through the installer \
    ({installCases.length} further cases), {(← IO.monoMsNow) - start} ms"
  return if bad == 0 && instBad == 0 then 0 else 1

end GateInstall

def main : IO UInt32 := GateInstall.main
