import Lean
import Std
import IxCK.Kernel.Inductives.Gate

/-!
# Gate G against Lean v4.34.1, as fixtures with Lean's verdict

Each fixture is one assertion about one check of gate G (`IxCK/Kernel/Inductives/Gate/`), in
the format of the over-acceptance fixtures (`LeanDivergence.lean`): a declaration, or the
constants of a block with one field forged; the verdict Lean v4.34.1 gives it, pinned here and
measured again by `main`; the Lean command that gives that verdict; and the verdict the gate
must give.

Lean's verdict comes from one of these commands:
* `Kernel.Environment.addDecl`: the C++ `add_inductive` (or `add_theorem`) of the running
  toolchain, on a declaration;
* `Kernel.Environment.replay`: a block's constants, some forged, replayed into the
  environment before the block. Replay re-adds the block from its types and constructors and
  requires every given constructor and recursor to equal the generated one;
* replay, then the comparisons replay does not make (`Lean/Replay.lean`): every given
  constant (an `InductiveVal`, or an unsafe constant, which replay skips) against the
  generated one, and Lean's generated recursor family against the given one (replay does not
  require every generated recursor to be given). Such verdicts read `replay accepts; ...`;
* `addDecl`, then a value Lean generated (its `is_rec` flag, its recursor's motive count,
  the motives of the inductive hypotheses in its minor premises), against which the gate's
  own computation is compared.

Declarations are translated to IxCK's kernel terms (`toK`): names become `Key.id`, level
parameters become positional, binders carry the reader's metadata. Facts the installer
computes by reduction and inference (index counts, result level, field sorts, the end of a
field's `whnf` telescope) are computed here with Lean's `MetaM` at full transparency,
standing in for the installer.

A fixture's `differs` documents a difference between the gate and Lean that is by design. A
fixture Lean accepts and the gate does not must carry one.

Run from the repository root:

```
lake -d IxCK env lean --run Tests/Ix/Kernel/InductiveGate.lean
```

`main` prints one row per fixture and exits with 1 when a measured Lean verdict is not the
pinned one, when the gate's verdict is not the expected one, or when a fixture fails to run.
With `GATE_INITSTD=1` in the environment it then runs every check report-only over every
inductive block of `Init` and `Std` (`sweep`): Lean accepted all of them, so every check
must be `ok` on Lean's own records. The sweep prints the failures and a count per check and
does not change the exit code.
-/

open Lean Meta
open Ix.Kernel.Inductives.Gate

namespace GateTest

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

def toK (lps : List Name) : Expr → KE
  | .bvar i => .bvar i
  | .sort l => .sort (tLevel lps l)
  | .const n us => .const (key n) (us.map (tLevel lps))
  | .app f a => .app (toK lps f) (toK lps a)
  | .lam _ t b _ => .lam (toK lps t) (toK lps b) Ix.Kernel.BinderMeta.leanNever
  | .forallE _ t b _ => .forallE (toK lps t) (toK lps b) Ix.Kernel.BinderMeta.leanNever
  | .letE _ t v b nd => .letE (toK lps t) (toK lps v) (toK lps b) { nonDep := nd }
  | .lit (.natVal n) => .lit (.natVal n)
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
  run : MetaM (LeanVerdict × Verdict)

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
def leanAdd (d : Declaration) : CoreM (Except String Kernel.Environment) := do
  match (← getEnv).toKernelEnv.addDecl {} d with
  | .ok env => pure (.ok env)
  | .error e => pure (.error (← renderKernel e))

/-- Sweep mode (`gate.sweep`): the declarations are already in the environment, as the
imported Init and Std blocks are. -/
def sweeping : CoreM Bool := return (← getOptions).getBool `gate.sweep false

/-- Lean's verdict on `d` and, when Lean accepts, the kernel environments before and after.
The accepted declaration is added to the elaborator's environment, for `MetaM` facts. In
sweep mode `d` is already present: both are the current environment. -/
def admit (d : Declaration) : CoreM (Except String (Kernel.Environment × Kernel.Environment)) := do
  let before := (← getEnv).toKernelEnv
  if ← sweeping then return .ok (before, before)
  match ← leanAdd d with
  | .ok after => addDecl d; pure (.ok (before, after))
  | .error m => pure (.error m)

/-- `admit` for a fixture whose block Lean accepts. -/
def admit! (d : Declaration) : CoreM (Kernel.Environment × Kernel.Environment) := do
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
    IO LeanVerdict := do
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
  let setup : MetaM (Kernel.Environment × Kernel.Environment × RecursorVal × ElimInputs) := do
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
      (run : MetaM (LeanVerdict × Verdict)) =>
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

/-- G6 on a block Lean accepts, with two constructors: Lean's recursors; the first with its
first binder's domain wrapped in a β-redex (definitionally equal, upstream
`mutual_rec_motive_redex`), its rules swapped, its rules' field counts raised, and (with a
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

/-! ## The fixtures and Lean's verdict -/

def fixtures : List Fixture :=
  g2Fixtures ++ paramsFixtures ++ rawRecFixtures ++ g3Fixtures ++ elimFixtures ++ pinsFixtures ++
  recEqFixtures ++ memberFreeFixtures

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

/-! ## Report-only sweep over `Init` and `Std` -/

/-- The declaration of an imported block, rebuilt from its constants. -/
def blockDecl (env : Environment) (v : InductiveVal) : Option Declaration := do
  let tys ← v.all.mapM fun n => do
    let .inductInfo tv ← env.find? n | none
    let ctors ← tv.ctors.mapM fun c => do
      let .ctorInfo cv ← env.find? c | none
      pure ({ name := c, type := cv.type } : Constructor)
    pure ({ name := n, type := tv.type, ctors } : InductiveType)
  pure (indDecl v.levelParams v.numParams tys)

/-- The gate on an imported block, every check on Lean's own records. -/
def sweepChecks (d : Declaration) (v : InductiveVal) : List (String × MetaM Verdict) :=
  let names := memberNames d
  let gateOf := fun (fx : Fixture) => do pure (← fx.run).2
  let nested := nestedFixtures "sweep" "" d v.numNested
  let pick := fun (pre : String) => (nested.filter (·.id.startsWith pre)).map fun fx => (fx.id, gateOf fx)
  [("G2", pure (g2Gate d)), ("params", pure (paramsGate d))] ++
  names.map (fun n => ("raw_rec", gateOf (isRecRow "sweep" "" d n))) ++
  [("G3", gateOf (nested.headD default))] ++
  (pick "G7/sweep/lean_family").map (fun (_, r) => ("G7", r)) ++
  (pick "G4/").map (fun (_, r) => ("G4", r)) ++
  ((elimFixtures1 "sweep" "" d).filter (fun fx => fx.id == "G5/sweep" || fx.id == "K/sweep")).map
    (fun fx => (if fx.id.startsWith "G5" then "G5" else "K", gateOf fx)) ++
  (if v.isUnsafe then [] else
    ((pinsFixtures1 "sweep" "" d true true).filter (·.id == "G1/sweep/lean_records")).map fun fx => ("G1", gateOf fx)) ++
  ((recEqFixtures1 "sweep" "" d false).filter (·.id == "G6/sweep/lean")).map (fun fx => ("G6", gateOf fx)) ++
  [("member_free", gateOf (memberFreeRow "sweep" "" d .accept .ok))]

def sweep (env : Environment) : IO Unit := do
  let start ← IO.monoMsNow
  let mods := env.header.moduleNames
  let mut blocks := 0
  let mut unsafeBlocks := 0
  let mut fails : Array (String × Name × String) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let .inductInfo v := ci | continue
    if v.all.head? != some n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let root := (mods[idx.toNat]!).getRoot
    unless root == `Init || root == `Std do continue
    let some d := blockDecl env v | fails := fails.push ("read", n, "constants missing"); continue
    blocks := blocks + 1
    if v.isUnsafe then unsafeBlocks := unsafeBlocks + 1
    for (check, act) in sweepChecks d v do
      let r ← (runMeta env (withOptions (·.setBool `gate.sweep true) act)).toBaseIO
      match r with
      | .ok .ok => pure ()
      | .ok g => fails := fails.push (check, n, verdictStr g)
      | .error e => fails := fails.push (check, n, toString e)
  let ms := (← IO.monoMsNow) - start
  IO.println s!"[sweep] Init+Std: {blocks} inductive blocks ({unsafeBlocks} unsafe: G1 declines those), {fails.size} failures, {ms} ms"
  for c in ["read", "G2", "params", "raw_rec", "G3", "G7", "G4", "G5", "K", "G1", "G6", "member_free"] do
    IO.println s!"[sweep]   {c}: {(fails.filter (·.1 == c)).size} failures"
  for (c, n, m) in fails.toList.take 40 do
    IO.println s!"[sweep] FAIL {c} {n}: {m}"

def main : IO UInt32 := do
  let start ← IO.monoMsNow
  let base ← baseEnv #[`Init]
  let mut bad := 0
  IO.println "| fixture | Lean v4.34.1 | pinned | gate | expected |"
  IO.println "| --- | --- | --- | --- | --- |"
  for fx in fixtures do
    let r ← (runMeta base fx.run).toBaseIO
    match r with
    | .error e =>
      bad := bad + 1
      IO.println s!"| {fx.id} | run error: {e} | | | |"
    | .ok (lv, g) =>
      let leanOk := fx.lean.matches lv
      let gateOk := fx.gate.matches g
      let documented := fx.lean != .accept || fx.gate == .ok || fx.differs.isSome
      unless leanOk && gateOk && documented do bad := bad + 1
      let pinned := if leanOk then "same" else s!"DIFFERS from {fx.lean.show}"
      let expected := if !gateOk then s!"NOT {repr fx.gate}"
        else if !documented then "stricter than Lean without `differs`" else "same"
      IO.println s!"| {fx.id} | {lv.show} | {pinned} | {verdictStr g} | {expected} |"
  IO.println s!"{fixtures.length} fixtures, {bad} failing, {(← IO.monoMsNow) - start} ms"
  if (← IO.getEnv "GATE_INITSTD").isSome then
    sweep (← baseEnv #[`Init, `Std])
  return if bad == 0 then 0 else 1

end GateTest

def main : IO UInt32 := GateTest.main
