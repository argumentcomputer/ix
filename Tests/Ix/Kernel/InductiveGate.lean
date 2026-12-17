import Lean
import Std
import IxCK.Kernel.Inductives.Gate

/-!
# Gate G against Lean v4.34.1

Every case below is an inductive declaration given to Lean's own kernel
(`Kernel.Environment.addDecl`, the C++ `add_inductive` of the running toolchain, which must be
v4.34.1) and to one check of gate G (`IxCK/Kernel/Inductives/Gate/`). The declaration is
translated to IxCK's kernel terms (`toK`): names become `Key.id`, level parameters become
positional, binders carry the reader's metadata. A case asserts that the gate's verdict is
Lean's: a reject where Lean rejects with the message of the code the check mirrors, `ok` where
Lean accepts. Checks of recursor records compare with the recursors Lean generates, so a
record whose recursor differs from Lean's is one Lean does not produce.

Facts the installer computes by reduction and inference (index counts, result level, field
sorts, the end of a field's `whnf` telescope) are computed here with Lean's `MetaM` at full
transparency, standing in for the installer.

Run: `lake -d IxCK env lean Tests/Ix/Kernel/InductiveGate.lean`. The file fails to elaborate
when an assertion fails, and prints one line per case.

With `GATE_INITSTD=1` in the environment, the file also runs every check report-only over
every inductive block of the imported `Init` and `Std` modules (`sweep`, at the end): Lean
accepted all of them, so every check must be `ok` on Lean's own records. It prints the
failures and a count per check, and does not fail the file.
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

/-! ## Running Lean -/

/-- Lean v4.34.1's verdict: the kernel environment after the declaration, or its message. -/
def leanAdd (d : Declaration) : CoreM (Except String Kernel.Environment) := do
  match (← getEnv).toKernelEnv.addDecl {} d with
  | .ok env => pure (.ok env)
  | .error e => pure (.error (← (e.toMessageData {}).toString))

/-- Add an accepted declaration to the elaborator's environment, for `MetaM` facts. -/
def persist (d : Declaration) : CoreM Unit := addDecl d

/-- Sweep mode (`gate.sweep`): the declarations are already in the environment, as the
imported Init and Std blocks are. -/
def sweeping : CoreM Bool := return (← getOptions).getBool `gate.sweep false

/-- Lean's verdict on `d` and, when Lean accepts, the kernel environments before and after;
the accepted declaration is persisted. In sweep mode `d` is already present: both are the
current environment. -/
def admit (d : Declaration) : CoreM (Except String (Kernel.Environment × Kernel.Environment)) := do
  let before := (← getEnv).toKernelEnv
  if ← sweeping then return .ok (before, before)
  match ← leanAdd d with
  | .ok after => persist d; pure (.ok (before, after))
  | .error m => pure (.error m)

def indDecl (lps : List Name) (nP : Nat) (tys : List InductiveType) : Declaration :=
  .inductDecl lps nP tys false

def ctorTypesOf (d : Declaration) : List Expr :=
  match d with
  | .inductDecl _ _ tys _ => tys.flatMap fun t => t.ctors.map (·.type)
  | _ => []

def memberNames (d : Declaration) : List Name :=
  match d with
  | .inductDecl _ _ tys _ => tys.map (·.name)
  | _ => []

def declLps : Declaration → List Name
  | .inductDecl lps _ _ _ => lps
  | _ => []

def declNP : Declaration → Nat
  | .inductDecl _ n _ _ => n
  | _ => 0

/-! ## Assertions -/

def verdictStr : Verdict → String
  | .ok => "ok"
  | .reject w => s!"reject ({w})"
  | .decline w => s!"decline ({w})"

def leanStr : Except String Kernel.Environment → String
  | .ok _ => "accept"
  | .error m => s!"reject ({m})"

def expect (check name : String) (cond : Bool) (lean gate : String) : CoreM Unit := do
  if !(← sweeping) || !cond then IO.println s!"[{if cond then "pass" else "FAIL"}] {check} {name}: Lean {lean}; gate {gate}"
  unless cond do throwError s!"{check} {name}: gate verdict is not Lean's"

/-- A syntactic check: `ok` where Lean accepts; a reject where Lean rejects with a message
containing `msg` (the code the check mirrors); and on a Lean reject for another reason, `ok`
(the check is not the one that fires). -/
def syntactic (check name msg : String) (d : Declaration) (gate : Declaration → Verdict) :
    CoreM Unit := do
  let r ← leanAdd d
  let v := gate d
  let cond := match r with
    | .ok _ => v == .ok
    | .error m => if (m.splitOn msg).length > 1 then v matches .reject _ else v == .ok
  expect check name cond (leanStr r) (verdictStr v)

/-! ## Builders -/

def pi (t b : Expr) : Expr := .forallE `x t b .default
def lam (t b : Expr) : Expr := .lam `x t b .default
def cst (n : Name) (us : List Level := []) : Expr := .const n us
def nat : Expr := cst ``Nat
def ty0 : Expr := .sort 1
def ity (n : Name) (type : Expr) (ctors : List (Name × Expr)) : InductiveType :=
  { name := n, type, ctors := ctors.map fun (c, t) => { name := c, type := t } }

end GateTest

/-! ## Containers used by the nested cases -/

def GateFL (α : Type) : Type := List α

mutual
inductive GateEv (α : Type) : Type where
  | nil : GateEv α
  | cons : α → GateOd α → GateEv α
inductive GateOd (α : Type) : Type where
  | cons : α → GateEv α → GateOd α
end

def GateF : Type 1 := (α : Type) → Type

/- A container whose constructor spells a level `max u u`, as the kernel takes it. -/
open Lean GateTest in
run_cmd Elab.Command.liftCoreM do
  let u := Level.param `u
  let d := indDecl [`u] 1 [ity `GateC (pi (.sort (.succ u)) (.sort (.succ u)))
    [(`GateC.mk, pi (.sort (.succ u)) (pi (.app (cst ``List [.max u u]) (.bvar 0))
      (.app (cst `GateC [u]) (.bvar 1))))]]
  match ← leanAdd d with
  | .ok _ => persist d
  | .error m => throwError s!"container GateC: {m}"

/- A container whose second type's parameter sits behind a definition: Lean accepts it
(only the first type's parameters are read syntactically). -/
open Lean GateTest in
run_cmd Elab.Command.liftCoreM do
  let d := indDecl [] 1
    [ ity `GateDA (pi ty0 ty0) [(`GateDA.mk, pi ty0 (pi (.app (cst `GateDB) (.bvar 0)) (.app (cst `GateDA) (.bvar 1))))],
      ity `GateDB (cst `GateF) [(`GateDB.mk, pi ty0 (.app (cst `GateDB) (.bvar 0)))] ]
  match ← leanAdd d with
  | .ok _ => persist d
  | .error m => throwError s!"container GateDA/GateDB: {m}"

/-! ## G2: uniform occurrences (`check_uniform_ind_occs`, IC:134-164) -/

namespace GateTest

def g2Gate (d : Declaration) : Verdict :=
  uniformOccs ((memberNames d).map key) (declLps d).length (declNP d)
    ((ctorTypesOf d).map (toK (declLps d)))

/-- `T (α : Type) : Type` with the given constructor types. -/
def unary (T : Name) (ctors : List (Name × Expr)) : Declaration :=
  indDecl [] 1 [ity T (pi ty0 ty0) ctors]

def g2Cases : CoreM Unit := do
  let msg := "invalid occurrence of datatype"
  -- a non-uniform occurrence only in a `let`'s type (upstream `uh_let_erase_type`)
  let T := cst `G2a.T
  let letTy := Expr.app (lam ty0 ty0) (.app T nat)
  syntactic "G2" "let_type" msg (unary `G2a.T
    [(`G2a.T.mk, pi ty0 (pi (.letE `x letTy nat (.bvar 0) false) (.app T (.bvar 1))))]) g2Gate
  -- only in the value of an unused `let` (upstream `uh_let_erase_value`)
  let T := cst `G2b.T
  syntactic "G2" "let_value" msg (unary `G2b.T
    [(`G2b.T.mk, pi ty0 (pi (.letE `x ty0 (.app T nat) nat false) (.app T (.bvar 1))))]) g2Gate
  -- the member at other levels inside a redex (upstream `restrict_a27`)
  let u := Level.param `u
  syntactic "G2" "levels_in_redex" msg (indDecl [`u] 0 [ity `G2c.T ty0
    [(`G2c.T.mk, pi (.app (lam ty0 nat) (cst `G2c.T [.zero])) (cst `G2c.T [u]))]]) g2Gate
  -- a non-uniform parameter inside a redex
  let T := cst `G2d.T
  syntactic "G2" "param_in_redex" msg (unary `G2d.T
    [(`G2d.T.mk, pi ty0 (pi (.app (lam ty0 nat) (.app T nat)) (.app T (.bvar 1))))]) g2Gate
  -- a non-uniform nested parameter (upstream `nested_nonuniform_param`)
  let T := cst `G2e.T
  syntactic "G2" "nested_nonuniform" msg (unary `G2e.T
    [(`G2e.T.mk, pi ty0 (pi (.app (cst ``List [.zero]) (.app T nat)) (.app T (.bvar 1))))]) g2Gate
  -- the member unapplied, under a redex
  let T := cst `G2f.T
  syntactic "G2" "bare_member" msg (unary `G2f.T
    [(`G2f.T.mk, pi ty0 (pi (.app (lam (pi ty0 ty0) nat) T) (.app T (.bvar 1))))]) g2Gate
  -- an index mentioning the member non-uniformly (over-application is descended into)
  let V := cst `G2g.V
  syntactic "G2" "index_nonuniform" msg (indDecl [] 1 [ity `G2g.V (pi ty0 (pi ty0 ty0))
    [(`G2g.V.mk, pi ty0 (mkAppN V #[.bvar 0, mkAppN V #[nat, nat]]))]]) g2Gate
  -- accepted: a uniform occurrence under a redex, in a `let` value, under a binder,
  -- over-applied to an index
  let T := cst `G2h.T
  syntactic "G2" "uniform_redex" msg (unary `G2h.T
    [(`G2h.T.mk, pi ty0 (pi (.app (lam ty0 nat) (.app T (.bvar 0))) (.app T (.bvar 1))))]) g2Gate
  let T := cst `G2i.T
  syntactic "G2" "uniform_let_value" msg (unary `G2i.T
    [(`G2i.T.mk, pi ty0 (pi (.letE `x ty0 (.app T (.bvar 0)) nat false) (.app T (.bvar 1))))]) g2Gate
  let T := cst `G2j.T
  syntactic "G2" "uniform_under_binder" msg (unary `G2j.T
    [(`G2j.T.mk, pi ty0 (pi (pi nat (.app T (.bvar 1))) (.app T (.bvar 1))))]) g2Gate
  let V := cst `G2k.V
  syntactic "G2" "uniform_indexed" msg (indDecl [] 1 [ity `G2k.V (pi ty0 (pi nat ty0))
    [(`G2k.V.z, pi ty0 (mkAppN V #[.bvar 0, mkNatLit 0])),
     (`G2k.V.s, pi ty0 (pi (mkAppN V #[.bvar 0, mkNatLit 0]) (mkAppN V #[.bvar 1, mkNatLit 1])))]]) g2Gate
  let T := cst `G2l.T
  syntactic "G2" "uniform_nested" msg (unary `G2l.T
    [(`G2l.T.mk, pi ty0 (pi (.app (cst ``List [.zero]) (.app T (.bvar 0))) (.app T (.bvar 1))))]) g2Gate
  -- mutual, two level parameters: an occurrence of the other member at swapped levels
  let u := Level.param `u
  let v := Level.param `v
  let A := cst `G2m.A [u, v]
  let B := cst `G2m.B [v, u]
  syntactic "G2" "mutual_swapped_levels" msg (indDecl [`u, `v] 0
    [ity `G2m.A (.sort (.succ (.max u v))) [(`G2m.A.mk, pi (.app (lam (.sort (.succ (.max u v))) nat) B) A)],
     ity `G2m.B (.sort (.succ (.max u v))) [(`G2m.B.mk, cst `G2m.B [u, v])]]) g2Gate

end GateTest

open GateTest in
#eval g2Cases

/-! ## Parameters read syntactically (`get_params`, IC:1138-1155) -/

def GatePiId (A : Type 1) : Type 1 := A
def GateNatToType : Type 1 := Nat → Type

namespace GateTest

def paramsGate (d : Declaration) : Verdict :=
  match d with
  | .inductDecl lps nP (t :: _) _ => paramsSyntactic nP (toK lps t.type) ((ctorTypesOf d).map (toK lps))
  | _ => .reject "empty"

def paramsCases : CoreM Unit := do
  let msg := "incorrect number of parameters"
  -- the first former's parameters behind a definition (`ind_defhead_param_bad`)
  syntactic "params" "first_former_defhead" msg (indDecl [] 1 [ity `GPa.T (cst `GateF)
    [(`GPa.T.mk, pi ty0 (.app (cst `GPa.T) (.bvar 0)))]]) paramsGate
  -- a constructor's parameters behind a definition
  syntactic "params" "ctor_defhead" msg (indDecl [] 1 [ity `GPb.T (pi ty0 ty0)
    [(`GPb.T.mk, .app (cst `GatePiId) (pi ty0 (.app (cst `GPb.T) (.bvar 0))))]]) paramsGate
  -- accepted: the second former's parameters behind a definition
  syntactic "params" "second_former_defhead" msg (indDecl [] 1
    [ity `GPc.A (pi ty0 ty0) [(`GPc.A.mk, pi ty0 (.app (cst `GPc.A) (.bvar 0)))],
     ity `GPc.B (cst `GateF) [(`GPc.B.mk, pi ty0 (.app (cst `GPc.B) (.bvar 0)))]]) paramsGate
  -- accepted: indices behind a definition, parameters syntactic
  syntactic "params" "indices_defhead" msg (indDecl [] 1 [ity `GPd.T (pi ty0 (cst `GateNatToType))
    [(`GPd.T.mk, pi ty0 (.app (.app (cst `GPd.T) (.bvar 0)) (mkNatLit 0)))]]) paramsGate
  -- accepted: plain
  syntactic "params" "plain" msg (unary `GPe.T [(`GPe.T.mk, pi ty0 (pi (.bvar 0) (.app (cst `GPe.T) (.bvar 1))))])
    paramsGate

/-! ## Raw `is_rec` and structure eta (IC:27-33, IC:307-329) -/

def rawRecCase (name : String) (d : Declaration) : CoreM Unit := do
  match ← admit d with
  | .error m => throwError s!"raw_rec {name}: Lean rejects the declaration: {m}"
  | .ok (_, env) =>
    let names := memberNames d
    let isRec := rawIsRec (names.map key) ((ctorTypesOf d).map (toK (declLps d)))
    for n in names do
      let some (.inductInfo v) := env.find? n | throwError "missing {n}"
      -- Lean's `is_non_rec_structure`, read off what Lean stored
      let leanEta := v.ctors.length == 1 && v.numIndices == 0 && !v.isRec
      let gateEta := nonRecStructure isRec v.ctors.length v.numIndices
      expect "raw_rec" s!"{name}/{n}" (isRec == v.isRec && leanEta == gateEta)
        s!"accept, is_rec {v.isRec}, eta {leanEta}" s!"is_rec {isRec}, eta {gateEta}"

def GateConstTest (α : Type) (_ : Type) : Type := α

def rawRecCases : CoreM Unit := do
  -- recursive only syntactically
  rawRecCase "redex_domain" (indDecl [] 0 [ity `GRa.S ty0
    [(`GRa.S.mk, pi (.app (lam ty0 nat) (cst `GRa.S)) (cst `GRa.S))]])
  -- `structure T where x : Const Nat T`
  rawRecCase "const_field" (indDecl [] 0 [ity `GRb.S ty0
    [(`GRb.S.mk, pi (mkAppN (cst `GateTest.GateConstTest) #[nat, cst `GRb.S]) (cst `GRb.S))]])
  rawRecCase "let_value_domain" (indDecl [] 0 [ity `GRc.S ty0
    [(`GRc.S.mk, pi (.letE `y ty0 (cst `GRc.S) nat false) (cst `GRc.S))]])
  rawRecCase "plain_structure" (indDecl [] 0 [ity `GRd.S ty0 [(`GRd.S.mk, pi nat (pi nat (cst `GRd.S)))]])
  rawRecCase "mutual_nonrec" (indDecl [] 0
    [ity `GRe.A ty0 [(`GRe.A.a, pi nat (cst `GRe.A))], ity `GRe.B ty0 [(`GRe.B.b, pi nat (cst `GRe.B))]])
  rawRecCase "mutual_rec" (indDecl [] 0
    [ity `GRf.A ty0 [(`GRf.A.a, pi (cst `GRf.B) (cst `GRf.A))], ity `GRf.B ty0 [(`GRf.B.b, cst `GRf.B)]])
  rawRecCase "nested" (indDecl [] 0 [ity `GRg.T ty0 [(`GRg.T.mk, pi (.app (cst ``List [.zero]) (cst `GRg.T)) (cst `GRg.T))]])
  rawRecCase "indexed_nonrec" (indDecl [] 0 [ity `GRh.V (pi nat ty0) [(`GRh.V.mk, .app (cst `GRh.V) (mkNatLit 0))]])

end GateTest

open GateTest in
#eval paramsCases
open GateTest in
#eval rawRecCases

/-! ## G3, G7, G4: Lean's auxiliary types, one recursor per class, recursive-field targets -/

inductive GateK (α : Prop) : Prop where
  | intro : GateK α

namespace GateTest

/-- Lean's recursor family for an accepted block: the members' recursors, then the
auxiliary ones `T₀.rec_1, …`. -/
def leanFamily (env : Kernel.Environment) (names : List Name) : List RecursorVal := Id.run do
  let mut out := []
  for n in names do
    if let some (.recInfo rv) := env.find? (n ++ `rec) then out := out ++ [rv]
  let some first := names.head? | return out
  let mut i := 1
  while i < 64 do
    match env.find? ((first ++ `rec).appendIndexAfter i) with
    | some (.recInfo rv) => out := out ++ [rv]; i := i + 1
    | _ => i := 64
  return out

def memberCtorsK (d : Declaration) : List KE := (ctorTypesOf d).map (toK (declLps d))

def g3Run (envBefore : Kernel.Environment) (d : Declaration) (nM : Nat) (recType : KE) :
    Except Verdict (List (AuxType .source)) :=
  auxClasses ((memberNames d).map key) (declNP d) (memberCtorsK d) (lookup envBefore) nM recType

def exceptStr : Except Verdict (List (AuxType .source)) → String
  | .ok aux => s!"ok, {aux.length} auxiliary types"
  | .error v => verdictStr v

/-- An accepted nested block: G3 on Lean's own family is `ok` with Lean's auxiliary count,
and G7 accepts Lean's family and rejects it with a recursor dropped, duplicated or moved. -/
def nestedAccepted (name : String) (d : Declaration) (nAux : Nat) :
    CoreM (Kernel.Environment × List (AuxType .source)) := do
  let r ← admit d
  let .ok (envBefore, env) := r | throwError s!"{name}: Lean rejects"
  let names := memberNames d
  let fam := leanFamily env names
  let some rv0 := fam.head? | throwError s!"{name}: no recursor"
  let lps := declLps d
  let recTypes := fam.map fun rv => toK (recLps lps rv) rv.type
  let k := names.length
  let g3 := g3Run envBefore d rv0.numMotives (recTypes.headD (.sort .zero))
  let ok3 := match g3 with | .ok aux => aux.length == nAux && rv0.numMotives == k + nAux | _ => false
  expect "G3" name ok3 s!"accept, {rv0.numMotives - k} auxiliary types" (exceptStr g3)
  let .ok aux := g3 | return (env, [])
  let pfx := rv0.numParams + rv0.numMotives + rv0.numMinors
  let g7 := fun (rs : List KE) => oneRecPerClass (names.map key) (declNP d) pfx aux (lookup envBefore) rs
  expect "G7" s!"{name}/lean_family" (g7 recTypes == .ok) "accept" (verdictStr (g7 recTypes))
  if recTypes.length > 1 then
    let dropped := recTypes.dropLast
    let dup := recTypes ++ [recTypes.getLast!]
    let moved := recTypes.tail ++ [recTypes.head!]
    for (lbl, rs) in [("dropped", dropped), ("duplicated", dup), ("moved", moved)] do
      let v := g7 rs
      expect "G7" s!"{name}/{lbl}" (v matches .reject _) "not Lean's family" (verdictStr v)
  return (env, aux)

/-- G3 against an input family that is not Lean's: a recursor taken from a twin declaration
`twin`, renamed to `d`'s members. Lean's own family for `d` (if Lean accepts `d`) has a
different class list, so Lean does not produce this record. -/
def nestedForged (name : String) (d twin : Declaration) (expectDecline : Bool := false)
    (classesAreLeans : Bool := false) : CoreM Unit := do
  let envBefore := (← getEnv).toKernelEnv
  let r ← leanAdd d
  let rt ← leanAdd twin
  let .ok tenv := rt | throwError s!"{name}: twin rejected: {leanStr rt}"
  let renames := (memberNames twin).zip (memberNames d)
  let ren := fun (e : Expr) => e.replace fun x => match x with
    | .const n us => (renames.lookup n).map (Expr.const · us)
    | _ => none
  let some rv := (leanFamily tenv (memberNames twin)).head? | throwError "twin recursor"
  let recType := toK (recLps (declLps twin) rv) (ren rv.type)
  -- Lean's verdict on the record: does Lean's own family for `d` have the twin's motive count?
  let leanHas := match r with
    | .ok env => match (leanFamily env (memberNames d)).head? with
      | some lrv => lrv.numMotives == rv.numMotives
      | none => false
    | .error _ => false
  let g := g3Run envBefore d rv.numMotives recType
  let cond := if leanHas || classesAreLeans then g matches .ok _
    else if expectDecline then g matches .error (.decline _) else g matches .error (.reject _)
  expect "G3" name cond s!"{leanStr r}; record with {rv.numMotives} motives is {if leanHas then "" else "not "}Lean's"
    (exceptStr g)

/-- G3's walk alone where Lean throws during it (`elim_nested_inductive_fn`). -/
def nestedWalkReject (name msg : String) (d : Declaration) : CoreM Unit := do
  let envBefore := (← getEnv).toKernelEnv
  let r ← leanAdd d
  let w := auxList ((memberNames d).map key) (declNP d) (memberCtorsK d) (lookup envBefore) 64
  let leanMsg := match r with | .error m => (m.splitOn msg).length > 1 | .ok _ => false
  let gateRej := match w with | .stop (.reject _) => true | _ => false
  expect "G3" name (leanMsg && gateRej) (leanStr r)
    (match w with | .stop v => verdictStr v | .list a => s!"list {a.length}" | .overflow _ => "overflow")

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

/-- The installer's keys for the auxiliary types, here fresh names unknown to the
environment (stuck constants for `whnf`). -/
def auxKeyNames (n : Nat) : List Name := (List.range n).map (Name.mkNum `GateTestAux ·)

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
  -- the auxiliary types as stuck constants for `whnf`, for the duration of the computation
  let saved ← getEnv
  for n in auxKeyNames aux.length do
    if !(← getEnv).contains n then
      addDecl (.axiomDecl { name := n, levelParams := lps, type := .sort .zero, isUnsafe := false })
  let out ← withTransparency .all <| forallTelescope rewritten fun xs _ => do
    let mut out : List (Option (Option Nat)) := []
    for i in [nP:xs.size] do
      let dom ← whnf (← inferType xs[i]!)
      let cls ← forallTelescopeReducing dom fun ys t => do
        let t ← whnf t
        let ctx := xs[:i].toArray ++ ys
        pure (validIndApp classes lps.length nP classIdx ctx.size (toK lps (t.abstract ctx)))
      out := out ++ [cls]
    pure out
  setEnv saved
  pure out

/-- G4: for every recursive field of every member constructor, the gate's class equals the
motive of Lean's inductive hypothesis for it, in order. -/
def g4Case (name : String) (d : Declaration) (env : Kernel.Environment)
    (aux : List (AuxType .source)) : MetaM Unit := do
  let envBefore := (← getEnv).toKernelEnv
  let names := memberNames d
  let nP := declNP d
  let fam := leanFamily env names
  let some rv0 := fam.head? | throwError "no recursor"
  let memberIdx ← names.mapM fun n => do
    let some (.inductInfo v) := env.find? n | throwError "member"
    pure v.numIndices
  let auxIdx := (fam.drop names.length).map (·.numIndices)
  let ctors := ctorTypesOf d
  let mut m := 0
  for cty in ctors do
    let gateCls := (← gateClasses envBefore d aux (memberIdx ++ auxIdx) cty).filter
      (!· matches some none)
    -- Lean's: the motives of the inductive hypotheses of minor premise `m`
    let leanCls ← withTransparency .all <| forallTelescope rv0.type fun args _ => do
      let motives := args[rv0.numParams:rv0.numParams + rv0.numMotives].toArray
      let minor := args[rv0.numParams + rv0.numMotives + m]!
      forallTelescope (← inferType minor) fun bs _ => do
        let nF := (← forallTelescope cty fun xs _ => pure xs.size) - nP
        let mut out : List (Option (Option Nat)) := []
        for ih in bs[nF:] do
          let j ← forallTelescope (← inferType ih) fun _ b => do
            pure (motives.findIdx? (· == b.getAppFn))
          out := out ++ [some j]
        pure out
    expect "G4" s!"{name}/ctor{m}" (gateCls == leanCls) s!"IH classes {leanCls}" s!"{gateCls}"
    m := m + 1

def g3Cases : MetaM Unit := do
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  let T := fun (n : Name) => cst n
  -- plain nesting
  let dA := indDecl [] 0 [ity `GNa.T ty0 [(`GNa.T.mk, pi (L (T `GNa.T)) (T `GNa.T))]]
  let (eA, aA) ← nestedAccepted "list" dA 1
  g4Case "list" dA eA aA
  -- through one type of a mutual container: the whole container block is copied, in its order
  let dB := indDecl [] 0 [ity `GNb.T ty0 [(`GNb.T.mk, pi (.app (cst `GateOd) (T `GNb.T)) (T `GNb.T))]]
  let (eB, aB) ← nestedAccepted "mutual_container" dB 2
  g4Case "mutual_container" dB eB aB
  -- nested twice: the outer occurrence first, the inner found in its copy
  let dC := indDecl [] 0 [ity `GNc.T ty0 [(`GNc.T.mk, pi (L (L (T `GNc.T))) (T `GNc.T))]]
  let (eC, aC) ← nestedAccepted "list_list" dC 2
  g4Case "list_list" dC eC aC
  -- under another container
  let dD := indDecl [] 0 [ity `GNd.T ty0
    [(`GNd.T.mk, pi (mkAppN (cst ``Prod [.zero, .zero]) #[L (T `GNd.T), nat]) (T `GNd.T))]]
  let (eD, aD) ← nestedAccepted "prod_list" dD 2
  g4Case "prod_list" dD eD aD
  -- keys are syntactic: `List ((fun x => x) T)` and `List T` are two auxiliary types
  let dE := indDecl [] 0 [ity `GNe.T ty0
    [(`GNe.T.mk, pi (L (.app (lam ty0 (.bvar 0)) (T `GNe.T))) (pi (L (T `GNe.T)) (T `GNe.T)))]]
  let (eE, aE) ← nestedAccepted "redex_key" dE 2
  g4Case "redex_key" dE eE aE
  -- the container is a `Prop` with K's shape; with two types the family is not K
  let dK := indDecl [] 0 [ity `GNk.T (.sort .zero) [(`GNk.T.mk, pi (.app (cst `GateK) (T `GNk.T)) (T `GNk.T))]]
  let (eK, aK) ← nestedAccepted "k_container" dK 1
  g4Case "k_container" dK eK aK
  -- an occurrence erased by reduction is still Lean's auxiliary type, so a
  -- one-motive family is not Lean's
  let dM := indDecl [] 0 [ity `GNm.T ty0
    [(`GNm.T.mk, pi (.app (lam ty0 (T `GNm.T)) (.app (cst ``Option [.zero]) (T `GNm.T))) (T `GNm.T))]]
  let tM := indDecl [] 0 [ity `GNm'.T ty0 [(`GNm'.T.mk, pi (T `GNm'.T) (T `GNm'.T))]]
  nestedForged "erased_container_one_motive" dM tM
  -- a container reached only by reduction is not Lean's auxiliary type
  let dF := indDecl [] 0 [ity `GNf.T ty0
    [(`GNf.T.leaf, T `GNf.T), (`GNf.T.mk, pi (.app (cst `GateFL) (T `GNf.T)) (T `GNf.T))]]
  let tF := indDecl [] 0 [ity `GNf'.T ty0
    [(`GNf'.T.leaf, T `GNf'.T), (`GNf'.T.mk, pi (L (T `GNf'.T)) (T `GNf'.T))]]
  nestedForged "reduction_container_with_class" dF tF
  let tF2 := indDecl [] 0 [ity `GNf''.T ty0
    [(`GNf''.T.leaf, T `GNf''.T), (`GNf''.T.mk, pi (T `GNf''.T) (T `GNf''.T))]]
  -- without the class, the class list is Lean's (empty), so G3 passes it ...
  nestedForged "reduction_container_no_class" dF tF2 (classesAreLeans := true)
  -- ... and G4 gives the field no class, so it is not recursive (it mentions the block:
  -- the installer's positivity check rejects it, as Lean does)
  let r ← leanAdd dF
  let clsF ← gateClasses (← getEnv).toKernelEnv dF [] [0] ((ctorTypesOf dF).getD 1 nat)
  expect "G4" "reduction_container_field" (clsF == [some none] && r matches .error _) (leanStr r)
    s!"classes {clsF}"
  -- a nested occurrence exposed by reduction has an auxiliary type's key but is not that
  -- auxiliary type: Lean rejects, and G4 gives the field no class
  let dN := indDecl [] 0 [ity `GNn.T ty0
    [(`GNn.T.mk, pi (L (T `GNn.T)) (pi (.app (cst `GateFL) (T `GNn.T)) (T `GNn.T)))]]
  let envN := (← getEnv).toKernelEnv
  let rN ← leanAdd dN
  match auxList [key `GNn.T] 0 (memberCtorsK dN) (lookup envN) 8 with
  | .list auxN =>
    let clsN ← gateClasses envN dN auxN [0, 0] ((ctorTypesOf dN).headD nat)
    let leanMsg := match rN with
      | .error m => (m.splitOn "non valid occurrence").length > 1 | .ok _ => false
    expect "G4" "reduction_exposed_key" (clsN == [some (some 1), some none] && leanMsg) (leanStr rN)
      s!"classes {clsN}"
  | _ => throwError "reduction_exposed_key: walk"
  -- a nested parameter mentioning a constructor binder
  nestedWalkReject "loose_parameter" "cannot contain local variables" (indDecl [] 1 [ity `GNg.T (pi ty0 ty0)
    [(`GNg.T.mk, pi ty0 (pi ty0 (pi (L (mkAppN (cst ``Prod [.zero, .zero]) #[.bvar 0, .app (T `GNg.T) (.bvar 1)]))
      (.app (T `GNg.T) (.bvar 2)))))]])
  -- a container type whose parameters Lean cannot peel syntactically
  nestedWalkReject "container_defhead" "ill-formed declaration" (indDecl [] 0 [ity `GNh.T ty0
    [(`GNh.T.mk, pi (.app (cst `GateDA) (T `GNh.T)) (T `GNh.T))]])
  -- two keys that differ only by level spelling: Lean keeps both, the stored record cannot
  -- tell them apart, the gate declines
  let u := Level.param `u
  let v := Level.param `v
  let Tuv := cst `GNi.T [u, v]
  let dI := indDecl [`u, `v] 0 [ity `GNi.T (.sort (.succ (.max u v)))
    [(`GNi.T.mk, pi (.app (cst ``List [.max u v]) Tuv) (pi (.app (cst ``List [.max v u]) Tuv) Tuv))]]
  let envI := (← getEnv).toKernelEnv
  let rI ← leanAdd dI
  match rI with
  | .ok env =>
    let fam := leanFamily env [`GNi.T]
    let rv := fam.head!
    let g := g3Run envI dI rv.numMotives (toK (recLps [`u, `v] rv) rv.type)
    expect "G3" "level_spelling_keys" (g matches .error (.decline _))
      s!"accept, {rv.numMotives - 1} auxiliary types" (exceptStr g)
  | .error m => throwError s!"level_spelling_keys: Lean rejects: {m}"
  -- the walk declines before reading the input, so a family with one class for both keys
  -- (not Lean's) is declined as well
  let w := auxList [key `GNi.T] 0 (memberCtorsK dI) (lookup envI) 1
  expect "G3" "level_spelling_keys_one_class" (w matches .stop (.decline _)) "not Lean's family"
    (match w with | .stop v => verdictStr v | _ => "list")
  -- a key in a copied constructor is spelt as Lean's `instantiate_lparams` spells it:
  -- `List.{max u u} α` at `u := 0` is `List.{0} T`, the key of the second field
  let dJ := indDecl [] 0 [ity `GNj.T ty0
    [(`GNj.T.mk, pi (.app (cst `GateC [.zero]) (T `GNj.T)) (pi (L (T `GNj.T)) (T `GNj.T)))]]
  let (eJ, aJ) ← nestedAccepted "copy_level_simplified" dJ 2
  g4Case "copy_level_simplified" dJ eJ aJ

end GateTest

open GateTest in
#eval g3Cases

/-! ## G5 and K: elimination level and K target (IC:521-616) -/

namespace GateTest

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

/-- An accepted block: the gate's eliminator and K flag are those of Lean's recursor, and
the opposite eliminator is rejected. -/
def elimCase (name : String) (d : Declaration) : MetaM Unit := do
  let .ok (_, env) ← admit d | throwError s!"{name}: Lean rejects"
  let names := memberNames d
  let lps := declLps d
  let some rv := (leanFamily env names).head? | throwError "no recursor"
  let leanLarge := rv.levelParams.length == lps.length + 1
  let (res, fs) ← elimFacts d
  let .inductDecl _ nP (t0 :: _) _ := d | throwError "decl"
  let ctor0 : KE := match t0.ctors with | c :: _ => toK lps c.type | [] => .sort .zero
  let fsK := fs.map (tLevel lps)
  let nTypes := rv.numMotives
  let only := elimOnlyAtZero (tLevel lps res) nTypes t0.ctors.length nP ctor0 fsK
  let k := kTarget (tLevel lps res) nTypes t0.ctors.length nP ctor0
  let same := elimLevel leanLarge (tLevel lps res) nTypes t0.ctors.length nP ctor0 fsK
  let flip := elimLevel (!leanLarge) (tLevel lps res) nTypes t0.ctors.length nP ctor0 fsK
  expect "G5" name (only == some (!leanLarge) && same == .ok && flip matches .reject _)
    s!"accept, large {leanLarge}" s!"large {only.map (!·)}, opposite: {verdictStr flip}"
  expect "K" name (k == rv.k) s!"k {rv.k}" s!"k {k}"

def elimCases : MetaM Unit := do
  let u := Level.param `u
  let su := Expr.sort u
  -- `Foo (α : Sort u) : Sort u | mk : α → Foo α` eliminates only into `Prop`
  elimCase "sort_u_one_field" (indDecl [`u] 1 [ity `GEa.Foo (pi su su)
    [(`GEa.Foo.mk, pi su (pi (.bvar 0) (.app (cst `GEa.Foo [u]) (.bvar 1))))]])
  -- two constructors in `Type` eliminate into every universe
  elimCase "type_two_ctors" (indDecl [] 0 [ity `GEb.B ty0 [(`GEb.B.t, cst `GEb.B), (`GEb.B.f, cst `GEb.B)]])
  -- erased nesting at `Prop` makes two types, so `Prop` only
  elimCase "prop_erased_nesting" (indDecl [] 0 [ity `GEc.P (.sort .zero)
    [(`GEc.P.mk, pi (.app (lam (.sort .zero) (cst ``True)) (mkAppN (cst ``And) #[cst `GEc.P, cst `GEc.P]))
      (cst `GEc.P))]])
  -- `Eq`: one constructor, no field: large and K
  elimCase "eq_like" (indDecl [`u] 2 [ity `GEd.Eq (pi su (pi (.bvar 0) (pi (.bvar 1) (.sort .zero))))
    [(`GEd.Eq.refl, pi su (pi (.bvar 0) (mkAppN (cst `GEd.Eq [u]) #[.bvar 1, .bvar 0, .bvar 0])))]])
  -- `And`: propositional fields: large, not K
  let P := Expr.sort .zero
  elimCase "and_like" (indDecl [] 2 [ity `GEe.And (pi P (pi P P))
    [(`GEe.And.intro, pi P (pi P (pi (.bvar 1) (pi (.bvar 1) (mkAppN (cst `GEe.And) #[.bvar 3, .bvar 2])))))]])
  -- `Exists`: a data field not in the result: `Prop` only
  elimCase "exists_like" (indDecl [`u] 2 [ity `GEf.Ex (pi su (pi (pi (.bvar 0) P) P))
    [(`GEf.Ex.intro, pi su (pi (pi (.bvar 0) P) (pi (.bvar 1) (pi (.app (.bvar 1) (.bvar 0))
      (mkAppN (cst `GEf.Ex [u]) #[.bvar 3, .bvar 2])))))]])
  -- a data field that occurs in the result's indices: large
  elimCase "field_in_index" (indDecl [] 1 [ity `GEg.R (pi ty0 (pi (.bvar 0) P))
    [(`GEg.R.mk, pi ty0 (pi (.bvar 0) (mkAppN (cst `GEg.R) #[.bvar 1, .bvar 0])))]])
  -- no constructor: large
  elimCase "empty_prop" (indDecl [] 0 [ity `GEh.F P []])
  -- a result level that is never zero: large
  elimCase "never_zero" (indDecl [`u] 0 [ity `GEi.T (.sort (.max 1 u)) [(`GEi.T.mk, cst `GEi.T [u])]])
  -- mutual propositions: `Prop` only
  elimCase "mutual_props" (indDecl [] 0 [ity `GEj.A P [(`GEj.A.a, cst `GEj.A)], ity `GEj.B P [(`GEj.B.b, cst `GEj.B)]])
  -- a field whose sort may be zero but is not always: `Prop` only
  elimCase "sort_u_field_in_prop" (indDecl [`u] 1 [ity `GEk.W (pi su P)
    [(`GEk.W.mk, pi su (pi (.bvar 0) (.app (cst `GEk.W [u]) (.bvar 1))))]])
  -- no constructor in `Sort u`: large
  elimCase "empty_sort_u" (indDecl [`u] 0 [ity `GEl.E su []])
  -- `True`: large and K
  elimCase "true_like" (indDecl [] 0 [ity `GEm.T P [(`GEm.T.intro, cst `GEm.T)]])
  -- a propositional field in `Sort u`: large
  elimCase "sort_u_prop_field" (indDecl [`u] 1 [ity `GEn.T (pi P su)
    [(`GEn.T.mk, pi P (pi (.bvar 0) (.app (cst `GEn.T [u]) (.bvar 1))))]])
  -- nested at `Prop` with a container of K's shape: two types, so neither large nor K
  elimCase "nested_k_container" (indDecl [] 0 [ity `GEo.T P [(`GEo.T.mk, pi (.app (cst `GateK) (cst `GEo.T)) (cst `GEo.T))]])

end GateTest

open GateTest in
#eval elimCases

/-! ## G1: record fields, G6: recursors syntactically equal, the member-freeness scan -/

namespace GateTest

structure BlockRecords where
  inds : List IndRecord
  ctors : List (List (CtorRecord .source))
  recs : List RecRecord

/-- The record fields Lean's declaration carries. -/
def leanRecords (env : Kernel.Environment) (d : Declaration) : CoreM BlockRecords := do
  let lps := declLps d
  let names := memberNames d
  let mut inds := []
  let mut ctors := []
  for n in names do
    let some (.inductInfo v) := env.find? n | throwError "member"
    inds := inds ++ [{ isUnsafe := v.isUnsafe, lvls := v.levelParams.length, params := v.numParams,
                       indices := v.numIndices : IndRecord }]
    let mut cs := []
    for c in v.ctors do
      let some (.ctorInfo cv) := env.find? c | throwError "ctor"
      cs := cs ++ [{ isUnsafe := cv.isUnsafe, lvls := cv.levelParams.length, cidx := cv.cidx,
                     params := cv.numParams, fields := cv.numFields, type := toK lps cv.type : CtorRecord .source }]
    ctors := ctors ++ [cs]
  let recs := (leanFamily env names).map fun rv =>
    { isUnsafe := rv.isUnsafe, k := rv.k, lvls := rv.levelParams.length, params := rv.numParams,
      indices := rv.numIndices, motives := rv.numMotives, minors := rv.numMinors,
      ruleFields := rv.rules.map (·.nfields) : RecRecord }
  pure { inds, ctors, recs }

/-- `f` applied to the `i`-th element. -/
def modAt (xs : List α) (i : Nat) (f : α → α) : List α :=
  xs.zipIdx.map fun (x, j) => if j == i then f x else x

/-- G1 on an accepted block: Lean's own record fields pass, with the facts computed by the
gate (G3's auxiliary list, G5, K) and by `MetaM` (index counts); every single-field change
of a record is rejected (unsafe is declined). -/
def pinsCase (name : String) (d : Declaration) : MetaM Unit := do
  let .ok (envBefore, env) ← admit d | throwError s!"{name}: Lean rejects"
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let fam := leanFamily env names
  let some rv := fam.head? | throwError "no recursor"
  let recType := toK (recLps lps rv) rv.type
  let .ok aux := g3Run envBefore d rv.numMotives recType | throwError "G3"
  let memberIdx ← names.mapM fun n => do
    let some (.inductInfo v) := env.find? n | throwError "member"
    -- the installer's `whnf` telescope, here `MetaM`'s
    withTransparency .all <| forallTelescopeReducing v.type fun xs _ => pure (xs.size - nP)
  let (res, fs) ← elimFacts d
  let .inductDecl _ _ (t0 :: _) _ := d | throwError "decl"
  let ctor0 : KE := match t0.ctors with | c :: _ => toK lps c.type | [] => .sort .zero
  let nTypes := names.length + aux.length
  let some only := elimOnlyAtZero (tLevel lps res) nTypes t0.ctors.length nP ctor0 (fs.map (tLevel lps))
    | throwError "elim"
  let facts : BlockFacts :=
    { nP, nLvls := lps.length, memberIdx, auxIdx := aux.map (piCount ·.type),
      auxCtorFields := aux.map (·.ctorFields), large := !only,
      k := kTarget (tLevel lps res) nTypes t0.ctors.length nP ctor0 }
  let recs ← leanRecords env d
  let v := recordPins facts recs.inds recs.ctors recs.recs
  expect "G1" s!"{name}/lean_records" (v == .ok) "accept" (verdictStr v)
  let last := recs.recs.length - 1
  let tampered : List (String × BlockRecords) := [
    ("ind_params", { recs with inds := modAt recs.inds 0 fun i => { i with params := i.params + 1 } }),
    ("ind_indices", { recs with inds := modAt recs.inds 0 fun i => { i with indices := i.indices + 1 } }),
    ("ind_lvls", { recs with inds := modAt recs.inds 0 fun i => { i with lvls := i.lvls + 1 } }),
    ("ctor_cidx", { recs with ctors := modAt recs.ctors 0 fun cs => modAt cs 0 fun c => { c with cidx := c.cidx + 1 } }),
    ("ctor_fields", { recs with ctors := modAt recs.ctors 0 fun cs => modAt cs 0 fun c => { c with fields := c.fields + 1 } }),
    ("ctor_params", { recs with ctors := modAt recs.ctors 0 fun cs => modAt cs 0 fun c => { c with params := c.params + 1 } }),
    ("rec_k", { recs with recs := modAt recs.recs last fun r => { r with k := !r.k } }),
    ("rec_lvls", { recs with recs := modAt recs.recs 0 fun r => { r with lvls := r.lvls + 1 } }),
    ("rec_params", { recs with recs := modAt recs.recs 0 fun r => { r with params := r.params + 1 } }),
    ("rec_indices", { recs with recs := modAt recs.recs last fun r => { r with indices := r.indices + 1 } }),
    ("rec_motives", { recs with recs := modAt recs.recs 0 fun r => { r with motives := r.motives + 1 } }),
    ("rec_minors", { recs with recs := modAt recs.recs 0 fun r => { r with minors := r.minors + 1 } }),
    ("rec_rule_fields", { recs with recs := modAt recs.recs last fun r => { r with ruleFields := r.ruleFields.map (· + 1) } }),
    ("rec_extra_rule", { recs with recs := modAt recs.recs 0 fun r => { r with ruleFields := r.ruleFields ++ [0] } })]
  -- a change to a constructor or rule that does not exist is no change
  let noCtor := (recs.ctors.headD []).isEmpty
  let noRule := (recs.recs.getLastD default).ruleFields.isEmpty
  for (lbl, t) in tampered do
    if (noCtor && lbl.startsWith "ctor_") || (noRule && lbl == "rec_rule_fields") then continue
    let v := recordPins facts t.inds t.ctors t.recs
    expect "G1" s!"{name}/{lbl}" (v matches .reject _) "not Lean's record" (verdictStr v)
  let unsafeRec := { recs with recs := modAt recs.recs 0 fun r => { r with isUnsafe := true } }
  let v := recordPins facts unsafeRec.inds unsafeRec.ctors unsafeRec.recs
  expect "G1" s!"{name}/unsafe" (v matches .decline _) "unsafe (unsupported)" (verdictStr v)

/-- Replace every level parameter `u` by `max u u`: an equivalent spelling. -/
def respell : Level → Level
  | .param n => .max (.param n) (.param n)
  | .succ l => .succ (respell l)
  | .max a b => .max (respell a) (respell b)
  | .imax a b => .imax (respell a) (respell b)
  | l => l

/-- G6 on an accepted block: Lean's recursors equal themselves; a motive domain wrapped in a
β-redex (definitionally equal, upstream `mutual_rec_motive_redex`), a rule taken from another
constructor, a changed field count, or a level made larger are rejected; an equivalent level
spelling is accepted (levels are compared by equivalence). -/
def recEqCase (name : String) (d : Declaration) : MetaM Unit := do
  let .ok (_, env) ← admit d | throwError s!"{name}: Lean rejects"
  let lps := declLps d
  let fam := leanFamily env (memberNames d)
  let terms := fun (rv : RecursorVal) (ty : Expr) (rules : List RecursorRule) =>
    ({ type := toK (recLps lps rv) ty, rules := rules.map fun rl => (rl.nfields, toK (recLps lps rv) rl.rhs) }
      : RecTerms .source)
  let lean := fam.map fun rv => terms rv rv.type rv.rules
  expect "G6" s!"{name}/lean" (recursorsEq lean lean == .ok) "accept" (verdictStr (recursorsEq lean lean))
  let some rv := fam.head? | throwError "rec"
  let redex ← match rv.type with
    | .forallE n t b bi => do pure (Expr.forallE n (.app (lam (← inferType t) (.bvar 0)) t) b bi)
    | e => pure e
  let mut forged : List (String × RecTerms .source) := [("motive_redex", terms rv redex rv.rules)]
  if rv.rules.length > 1 then
    forged := forged ++ [("rule_swapped", terms rv rv.type (rv.rules.reverse.map fun rl => rl))]
  if !rv.rules.isEmpty then
    forged := forged ++ [("rule_fields", terms rv rv.type (rv.rules.map fun rl => { rl with nfields := rl.nfields + 1 }))]
  if !lps.isEmpty then
    forged := forged ++ [("level_raised", terms rv (rv.type.replaceLevel fun l => match l with
      | .param n => if n == lps.head! then some (.succ l) else none | _ => none) rv.rules)]
  for (lbl, f) in forged do
    let v := recursorEq f (lean.headD f)
    let swappedSame := lbl == "rule_swapped" && rv.rules.reverse.map (·.rhs) == rv.rules.map (·.rhs)
    expect "G6" s!"{name}/{lbl}" (swappedSame || v matches .reject _) "not Lean's recursor" (verdictStr v)
  if !lps.isEmpty then
    let sp := terms rv (rv.type.replaceLevel fun l => some (respell l)) rv.rules
    let v := recursorEq sp (lean.headD sp)
    expect "G6" s!"{name}/level_respelled" (v == .ok) "Lean's recursor up to level spelling" (verdictStr v)

/-- The member-freeness scan on the reduced field domains of an accepted block, with the
recursive positions (those `validIndApp` classifies) left out as the walk's holes; and on
two terms that name a member. -/
def memberFreeCase (name : String) (d : Declaration) : MetaM Unit := do
  let .ok _ ← admit d | throwError s!"{name}: Lean rejects"
  let names := memberNames d
  let lps := declLps d
  let nP := declNP d
  let mut nfs : List KE := []
  for cty in ctorTypesOf d do
    let fsK ← withTransparency .all <| forallTelescope cty fun xs _ => do
      let mut out : List KE := []
      for i in [nP:xs.size] do
        let dom ← whnf (← inferType xs[i]!)
        if !(dom.find? fun e => e.isConst && names.contains e.constName!).isSome then
          out := out ++ [toK lps (dom.abstract xs[:i].toArray)]
      pure out
    nfs := nfs ++ fsK
  let v := memberFree (names.map key) nfs
  expect "member_free" s!"{name}/walked" (v == .ok) "accept" (verdictStr v)
  let T : KE := .const (key names.head!) []
  let bad : List KE := [.app (.lam (.sort (.succ .zero)) (.const (key ``Nat) []) Ix.Kernel.BinderMeta.leanNever) T,
    .fvar 0 T]
  for b in bad do
    let v := memberFree (names.map key) [b]
    expect "member_free" s!"{name}/names_member" (v matches .reject _) "(no Lean counterpart)" (verdictStr v)

def g1g6Cases : MetaM Unit := do
  let u := Level.param `u
  let su := Expr.sort u
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  pinsCase "plain" (indDecl [] 0 [ity `G1a.B ty0 [(`G1a.B.t, cst `G1a.B), (`G1a.B.f, pi nat (cst `G1a.B))]])
  pinsCase "nested" (indDecl [] 0 [ity `G1b.T ty0 [(`G1b.T.mk, pi (L (cst `G1b.T)) (cst `G1b.T))]])
  pinsCase "mutual_container" (indDecl [] 0 [ity `G1c.T ty0 [(`G1c.T.mk, pi (.app (cst `GateOd) (cst `G1c.T)) (cst `G1c.T))]])
  -- the auxiliary recursor over a K-shaped container is not K
  pinsCase "k_container" (indDecl [] 0 [ity `G1d.T (.sort .zero) [(`G1d.T.mk, pi (.app (cst `GateK) (cst `G1d.T)) (cst `G1d.T))]])
  pinsCase "eq_like" (indDecl [`u] 2 [ity `G1e.Eq (pi su (pi (.bvar 0) (pi (.bvar 1) (.sort .zero))))
    [(`G1e.Eq.refl, pi su (pi (.bvar 0) (mkAppN (cst `G1e.Eq [u]) #[.bvar 1, .bvar 0, .bvar 0])))]])
  pinsCase "indexed_mutual" (indDecl [] 1
    [ity `G1f.A (pi ty0 (pi nat ty0)) [(`G1f.A.a, pi ty0 (pi (mkAppN (cst `G1f.B) #[.bvar 0, mkNatLit 0]) (mkAppN (cst `G1f.A) #[.bvar 1, mkNatLit 1])))],
     ity `G1f.B (pi ty0 (pi nat ty0)) [(`G1f.B.b, pi ty0 (mkAppN (cst `G1f.B) #[.bvar 0, mkNatLit 0]))]])
  recEqCase "plain" (indDecl [] 0 [ity `G6a.B ty0 [(`G6a.B.t, cst `G6a.B), (`G6a.B.f, pi nat (cst `G6a.B))]])
  recEqCase "nested" (indDecl [] 0 [ity `G6b.T ty0 [(`G6b.T.leaf, cst `G6b.T), (`G6b.T.mk, pi (L (cst `G6b.T)) (cst `G6b.T))]])
  recEqCase "polymorphic" (indDecl [`u] 1 [ity `G6c.O (pi su su)
    [(`G6c.O.none, pi su (.app (cst `G6c.O [u]) (.bvar 0))), (`G6c.O.some, pi su (pi (.bvar 0) (.app (cst `G6c.O [u]) (.bvar 1))))]])
  memberFreeCase "nested" (indDecl [] 0 [ity `GMa.T ty0 [(`GMa.T.mk, pi nat (pi (L (cst `GMa.T)) (cst `GMa.T)))]])
  memberFreeCase "redex_fields" (indDecl [] 0 [ity `GMb.S ty0
    [(`GMb.S.mk, pi (.app (lam ty0 nat) (cst `GMb.S)) (pi (mkAppN (cst `GateTest.GateConstTest) #[nat, cst `GMb.S]) (cst `GMb.S)))]])

end GateTest

open GateTest in
#eval g1g6Cases

/-! ## Report-only sweep over `Init` and `Std` -/

namespace GateTest

/-- The declaration of an imported block, rebuilt from its constants. -/
def blockDecl (env : Environment) (v : InductiveVal) : Option Declaration := do
  let tys ← v.all.mapM fun n => do
    let .inductInfo tv ← env.find? n | none
    let ctors ← tv.ctors.mapM fun c => do
      let .ctorInfo cv ← env.find? c | none
      pure ({ name := c, type := cv.type } : Constructor)
    pure ({ name := n, type := tv.type, ctors } : InductiveType)
  pure (indDecl v.levelParams v.numParams tys)

def sweep : MetaM Unit :=
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
  withOptions (·.setBool `gate.sweep true) do
  let start ← IO.monoMsNow
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut blocks := 0
  let mut nested : Array Name := #[]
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
    if v.numNested > 0 then nested := nested.push n
    let nm := toString n
    let run := fun (check : String) (act : MetaM Unit) (fails : Array (String × Name × String)) => do
      try act; pure fails
      catch e => pure (fails.push (check, n, ← e.toMessageData.toString))
    fails ← run "G2" (expect "G2" nm (g2Gate d == .ok) "accept" (verdictStr (g2Gate d))) fails
    fails ← run "params" (expect "params" nm (paramsGate d == .ok) "accept" (verdictStr (paramsGate d))) fails
    fails ← run "raw_rec" (rawRecCase nm d) fails
    fails ← run "G3/G7/G4" (do
      let (e, aux) ← nestedAccepted nm d v.numNested
      g4Case nm d e aux) fails
    fails ← run "G5/K" (elimCase nm d) fails
    if v.isUnsafe then unsafeBlocks := unsafeBlocks + 1
    else fails ← run "G1" (pinsCase nm d) fails
    fails ← run "G6" (recEqCase nm d) fails
    fails ← run "member_free" (memberFreeCase nm d) fails
  let ms := (← IO.monoMsNow) - start
  IO.println s!"[sweep] Init+Std: {blocks} inductive blocks ({nested.size} nested: {nested.toList}; {unsafeBlocks} unsafe: G1 \
    declines those), {fails.size} failures, {ms} ms"
  for c in ["read", "G2", "params", "raw_rec", "G3/G7/G4", "G5/K", "G1", "G6", "member_free"] do
    IO.println s!"[sweep]   {c}: {(fails.filter (·.1 == c)).size} failures"
  for (c, n, m) in fails.toList.take 40 do
    IO.println s!"[sweep] FAIL {c} {n}: {m}"

end GateTest

open GateTest in
#eval show MetaM Unit from do
  if (← IO.getEnv "GATE_INITSTD").isSome then sweep
