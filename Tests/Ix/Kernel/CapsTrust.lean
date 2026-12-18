import Lean
import IxCK.Kernel.CheckDecl

/-! # A stored former's record is trusted

Every stored inductive type carries Lean's `all`, `nparams` and constructor list
(`IndCaps.all`, `nparams`, `ctors`). Positivity, gate G3 and the class pre-pass of a later block
read them when that block nests through the type, and nothing at the read checks that the list
is complete: the installer writes the record (`blockCapsAt`), and the model's cover invariant
(`LfpCover`, `IxCK/Kernel/Model/Cover.lean`) carries it from the empty environment. An
environment must therefore be built by the installer; this file shows what a hand-assembled one
admits.

`C α | mk : (α → False) → C α` is stored as a raw constant with a record passed through a
tamper function, and `Bad | mk : C Bad → Bad` is handed to `Ix.Kernel.checkDeclU`. `Bad` is not
positive, and Lean v4.34.1's kernel rejects it (`leanBad`). Its recursors are the ones Lean
generates for `Bad0 | mk : C0 Bad0 → Bad0` over the empty container `C0`, renamed `C0 ↦ C`: the
family `Bad` would have if `C` had no constructor. The mutual rows nest through `C2`, whose
mate `D2` carries the non-positive field.

* An empty constructor list is accepted (`ctors = []`, and `D2`'s in the mutual rows).
* A constructor that does not resolve or belongs to another type, a wrong `nparams`, a wrong
  `all`, and the empty record (`all = []`, `nparams = 0`, `ctors = []`) are refused.

Run from the repository root (`#guard_msgs` fails the elaboration on a different verdict):

```
lake env lean Tests/Ix/Kernel/CapsTrust.lean
```
-/

open Lean Meta

namespace Tests.Ix.Kernel.CapsTrust

inductive C (α : Type) : Type
  | mk : (α → False) → C α

inductive C0 (α : Type) : Type

inductive Bad0 : Type
  | mk : C0 Bad0 → Bad0

inductive Other (α : Type) : Type
  | mk : Other α

mutual
inductive C2 (α : Type) : Type
  | mk : D2 α → C2 α
inductive D2 (α : Type) : Type
  | mk : (α → False) → D2 α
end

mutual
inductive C20 (α : Type) : Type
  | mk : D20 α → C20 α
inductive D20 (α : Type) : Type
end

inductive Bad20 : Type
  | mk : C20 Bad20 → Bad20

abbrev KE := Ix.Kernel.Expr .source
abbrev KK := Ix.Kernel.Key .source

/-- A Lean name's key, as Lean ingress assigns it: a role's key for a role's name. -/
def key (n : Name) : KK :=
  match Ix.Kernel.Role.ofLeanName? (Ix.Kernel.Name.ofLeanName n) with
  | some r => .role r
  | none => .id (Ix.Kernel.Name.ofLeanName n)

def tLevel (lps : List Name) : Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ l => .succ (tLevel lps l)
  | .max a b => .max (tLevel lps a) (tLevel lps b)
  | .imax a b => .imax (tLevel lps a) (tLevel lps b)
  | .param n => .param (lps.idxOf n)
  | .mvar _ => .zero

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

def recLps (blockLps : List Name) (rv : RecursorVal) : List Name :=
  match rv.levelParams with
  | elim :: rest => if rest == blockLps then blockLps ++ [elim] else rv.levelParams
  | [] => []

def kLps (n : Nat) : List Nat := List.range n

def kCV (n : Name) (lps : List Nat) (ty : KE) : Ix.Kernel.ConstantVal .source :=
  { name := key n, levelParams := lps, type := ty }

def kCVOf (c : ConstantVal) : Ix.Kernel.ConstantVal .source :=
  kCV c.name (kLps c.levelParams.length) (toK c.levelParams c.type)

def recKLps (blockLps : List Name) (rv : RecursorVal) : List Nat :=
  let n := blockLps.length
  match rv.levelParams with
  | _ :: rest => if rest == blockLps then n :: List.range n else List.range rv.levelParams.length
  | [] => []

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

def kConst : ConstantInfo → Ix.Kernel.ConstantInfo .source
  | .defnInfo v => .defnInfo (kCVOf v.toConstantVal) (toK v.levelParams v.value) (kHint v.hints)
  | .inductInfo v =>
    .indInfo (kCVOf v.toConstantVal) { all := v.all.map key, nparams := v.numParams, ctors := v.ctors.map key }
  | .ctorInfo v => .ctorInfo (kCVOf v.toConstantVal) v.numParams v.numFields
  | ci => .axiomInfo (kCVOf ci.toConstantVal)

def deps (ci : ConstantInfo) : List Name :=
  let ty := ci.type.getUsedConstants.toList
  match ci with
  | .defnInfo v => ty ++ v.value.getUsedConstants.toList
  | .inductInfo v => ty ++ v.all ++ v.ctors
  | .ctorInfo v => ty ++ [v.induct]
  | .recInfo v => ty ++ v.rules.flatMap (·.rhs.getUsedConstants.toList)
  | _ => ty

partial def closureGo (env : Environment) :
    List Name → Std.HashSet Name → Array ConstantInfo → Array ConstantInfo
  | [], _, out => out
  | n :: ns, seen, out =>
    if seen.contains n then closureGo env ns seen out
    else
      match env.find? n with
      | some ci => closureGo env (deps ci ++ ns) (seen.insert n) (out.push ci)
      | none => closureGo env ns (seen.insert n) out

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

/-- A block term's binder annotations, as the front end stores them; a term with a `let` is
stored as declared (the installer annotates it, ζ-reducing the `let`, while Lean's syntactic
checks read the `let`). -/
def annKeep (env : Ix.Kernel.Env .source) (e : KE) : KE :=
  if hasLet e then e else ann env e

def annCVKeep (env : Ix.Kernel.Env .source) (cv : Ix.Kernel.ConstantVal .source) :
    Ix.Kernel.ConstantVal .source :=
  { cv with type := annKeep env cv.type }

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

/-- `C0 ↦ C` (and `C0.*` ↦ `C.*`) in a term. -/
def renameC (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if n == ``C0 then some (.const ``C us)
      else if n == ``C20 then some (.const ``C2 us)
      else if n == ``C20.mk then some (.const ``C2.mk us)
      else if n == ``D20 then some (.const ``D2 us)
      else none
    | _ => none

def renameCI : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo { v with type := renameC v.type }
  | .ctorInfo v => .ctorInfo { v with type := renameC v.type }
  | .recInfo v =>
    .recInfo { v with
      type := renameC v.type
      rules := v.rules.map fun r => { r with rhs := renameC r.rhs } }
  | ci => ci

/-- The installer's environment: the closure of `seeds` in Lean's, each stored former's record
passed through `tamper`. -/
def kEnv (lenv : Environment) (seeds : List Name)
    (tamper : KK → Ix.Kernel.IndCaps .source → Ix.Kernel.IndCaps .source) :
    Ix.Kernel.Env .source :=
  let raw : Ix.Kernel.Env .source := ⟨(closureGo lenv seeds {} #[]).toList.map fun ci =>
    match kConst ci with
    | .indInfo cv caps => .indInfo cv (tamper cv.name caps)
    | c => c⟩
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

/-- The block `names` of Lean's environment, renamed, and its stored record fields. -/
def kBlock (lenv : Environment) (env : Ix.Kernel.Env .source) (names : List Name) :
    Option (Ix.Kernel.Declaration .source × Ix.Kernel.BlockRecords .source) := do
  let find := fun n => (lenv.find? n).map renameCI
  let inds := names.filterMap fun n => match find n with
    | some (.inductInfo v) => some v
    | _ => none
  let v0 ← inds.head?
  let ctors := inds.map fun v => v.ctors.filterMap fun c => match find c with
    | some (.ctorInfo cv) => some cv
    | _ => none
  let recNames := [Name.str names.head! "rec", Name.str names.head! "rec_1", Name.str names.head! "rec_2"]
  let recs := recNames.filterMap fun r => match find r with
    | some (.recInfo rv) => some rv
    | _ => none
  let block := annBlock env <|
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

def verdict (env : Ix.Kernel.Env .source) (d : Ix.Kernel.Declaration .source)
    (recs? : Option (Ix.Kernel.BlockRecords .source)) : String :=
  match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env d recs? with
  | .ok _ => "ACCEPT"
  | .error e =>
    let kind := match e with
      | .invalid _ => "reject"
      | .notImplemented _ => "decline"
      | .internal _ => "internal"
    s!"{kind}: {Ix.Kernel.CheckError.render toString e}"

def cK : KK := key ``C

def run (tamper : KK → Ix.Kernel.IndCaps .source → Ix.Kernel.IndCaps .source)
    (blk : Name := ``Bad0) : MetaM String := do
  let lenv ← getEnv
  let seeds := [``C, ``C.mk, ``Other, ``Other.mk, ``C2, ``D2, ``Nat, ``Nat.zero, ``Nat.succ,
    ``False]
  let env := kEnv lenv seeds tamper
  match kBlock lenv env [blk] with
  | some (d, recs) => pure (verdict env d (some recs))
  | none => pure "no block"

/-- Lean's kernel on `Bad | mk : C Bad → Bad`. -/
def leanBad : MetaM String := do
  let bad := mkConst `Tests.Ix.Kernel.CapsTrust.Bad
  let mk : Constructor := { name := `Tests.Ix.Kernel.CapsTrust.Bad.mk, type := .forallE `x (mkApp (mkConst ``C) bad) bad .default }
  let ty : InductiveType := { name := `Tests.Ix.Kernel.CapsTrust.Bad, type := .sort 1, ctors := [mk] }
  let d : Declaration := .inductDecl [] 0 [ty] false
  match (← getEnv).toKernelEnv.addDecl {} d with
  | .ok _ => pure "accept"
  | .error _ => pure "reject"

def cTo (f : Ix.Kernel.IndCaps .source → Ix.Kernel.IndCaps .source) :
    KK → Ix.Kernel.IndCaps .source → Ix.Kernel.IndCaps .source :=
  fun k c => if k == cK then f c else c

def c2K : KK := key ``C2
def d2K : KK := key ``D2

/-- info: "reject" -/
#guard_msgs in
#eval leanBad

/-- info: "reject: invalid: nested positivity: non positive occurrence of the datatypes being declared" -/
#guard_msgs in
#eval run (fun _ c => c)

/-- info: "ACCEPT" -/
#guard_msgs in
#eval run (cTo ({ · with ctors := [] }))

/-- info: "reject: invalid: target rec: the major's stored record lists a constructor that is not stored as its constructor" -/
#guard_msgs in
#eval run (cTo ({ · with ctors := [key `Tests.Ix.Kernel.CapsTrust.C.nope] }))

/-- info: "reject: invalid: target rec: the major's stored record lists a constructor that is not stored as its constructor" -/
#guard_msgs in
#eval run (cTo ({ · with ctors := [key ``Other.mk] }))

/-- info: "reject: invalid: target rec: the major's parameters mention more than the recursor's parameters" -/
#guard_msgs in
#eval run (cTo ({ · with nparams := 0 }))

/-- info: "reject: invalid: target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)" -/
#guard_msgs in
#eval run (cTo ({ · with ctors := [], nparams := 0 }))

/-- info: "reject: invalid: nested positivity: non positive occurrence of the datatypes being declared" -/
#guard_msgs in
#eval run (cTo ({ · with all := [] }))

/-- info: "reject: invalid: target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)" -/
#guard_msgs in
#eval run (cTo ({ · with all := [], nparams := 0, ctors := [] }))

/-- info: "reject: invalid: nested positivity: non positive occurrence of the datatypes being declared" -/
#guard_msgs in
#eval run (fun _ c => c) ``Bad20

/-- info: "reject: invalid: nested positivity: non positive occurrence of the datatypes being declared" -/
#guard_msgs in
#eval run (fun k c => if k == c2K then { c with all := [c2K] } else c) ``Bad20

/-- info: "reject: invalid: nested positivity: non positive occurrence of the datatypes being declared" -/
#guard_msgs in
#eval run (fun k c => if k == c2K then { c with all := [c2K] } else if k == d2K then { c with all := [d2K] } else c) ``Bad20

/-- info: "ACCEPT" -/
#guard_msgs in
#eval run (fun k c => if k == d2K then { c with ctors := [] } else c) ``Bad20

/-- info: "reject: invalid: target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)" -/
#guard_msgs in
#eval run (fun k c => if k == d2K then { c with all := [], nparams := 0, ctors := [] } else c) ``Bad20

/-- info: "reject: invalid: target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)" -/
#guard_msgs in
#eval run (fun k c => if k == d2K || k == c2K then { c with all := [], nparams := 0, ctors := [] } else c) ``Bad20

end Tests.Ix.Kernel.CapsTrust
