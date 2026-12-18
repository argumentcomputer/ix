import Lean
import IxCK.Kernel.CheckDecl
import IxCK.Kernel.Checker.FinalCheck

/-! # Where the host kernel and the first-order checker differ from Lean v4.34.1 on stored inductive data

Each case judges one closed theorem proved by `rfl`. Lean v4.34.1 judges it with its kernel
(`Kernel.Environment.addDecl`). The host kernel judges it with the installer entry
(`Ix.Kernel.checkDeclU`) over an environment where every block below is installed by
`checkDeclU` from Lean's own constants and stored record fields. Some cases also run the
first-order checker IxVM-C's verifier executes (`Ix.Kernel.checkDeclsTrieFinalFrom`, on the
annotated theorem over the same environment).

* `wRescue`: `W.{u} : Sort u | mk : True → W` (declared through Lean's kernel; the elaborator
  refuses `Sort u` structures). Lean's ι-reduction η-expands a stuck major premise of a
  non-recursive structure unless the major's type is a proposition, its sort normalizing to zero
  (`to_cnstr_when_structure`, `src/kernel/inductive.h:63-74`). The host does so only when the sort
  is never zero (`capsNeverZero`), so at `W.{u}` Lean accepts and the host refuses. At
  `W.{u+1}` both accept (`wRescue1`).
* `projIX`: a projection out of the one-constructor indexed family `IX : Nat → Type`. Lean's
  `infer_proj` (`src/kernel/type_checker.cpp:247-275`) types it; the host has no projection table for an indexed
  family and declines it.
* `etaPE`: `∀ x : PE, x = PE.mk x.1` at the propositional structure `PE`. Lean proves it by
  structure η (`try_eta_struct_core`, `type_checker.cpp:889-903`, which does not exclude
  propositions) or by proof irrelevance.
  The host installs `PE` with no η capability and accepts by proof irrelevance alone.
* `irrelCommit`: two proofs whose propositions are not definitionally equal (upstream
  con-leche's `irrel_commit`). Lean's proof-irrelevance test fails and ends the comparison
  (`is_def_eq_proof_irrel` at `type_checker.cpp:1202`), and so does the host's (`propIrrelCommit`). The first-order checker's
  comparison falls through to argument congruence and accepts. `recQ` (K) and `recEn` (K at a
  mismatched index) are its controls: accepted and refused alike by all three.

Run from the repository root (`#guard_msgs` fails the elaboration on a different verdict):

```
lake env lean Tests/Ix/Kernel/InstallerDivergence.lean
```
-/

namespace Tests.Ix.Kernel.InstallerDivergence

open Lean Meta

inductive Q : Prop
  | mk : Q

inductive E : Nat → Prop
  | refl : E Nat.zero

inductive IX : Nat → Type
  | mk (x : Nat) : IX Nat.zero

inductive PE : Prop
  | mk : True → PE

#eval show CoreM Unit from do
  let W := mkConst `IDiv.W [.param `u]
  addDecl (.inductDecl [`u] 0 [{ name := `IDiv.W, type := .sort (.param `u), ctors := [{ name := `IDiv.W.mk, type := .forallE `h (mkConst ``True) W .default }] }] false)

abbrev KE := Ix.Kernel.Expr .source
abbrev KK := Ix.Kernel.Key .source

/-! ## Translation to IxCK's kernel terms -/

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

def kCV (n : Name) (lps : List Nat) (ty : KE) : Ix.Kernel.ConstantVal .source :=
  { name := key n, levelParams := lps, type := ty }

def kCVOf (c : ConstantVal) : Ix.Kernel.ConstantVal .source :=
  kCV c.name (List.range c.levelParams.length) (toK c.levelParams c.type)

/-- A recursor's level parameters as the reader lays them out: a large eliminator's fresh
level is parameter `n`, after the block's `n`. -/
def recLps (blockLps : List Name) (rv : RecursorVal) : List Name :=
  match rv.levelParams with
  | u :: rest => if rest == blockLps then blockLps ++ [u] else rv.levelParams
  | [] => []

def recKLps (blockLps : List Name) (rv : RecursorVal) : List Nat :=
  let n := blockLps.length
  match rv.levelParams with
  | _ :: rest => if rest == blockLps then n :: List.range n else List.range rv.levelParams.length
  | [] => []

/-- A recursor of a block, as the installer reads it (install-computed fields at the
reader's placeholders). -/
def kRec (blockLps : List Name) (rv : RecursorVal) : Ix.Kernel.ConstantInfo .source :=
  let ns := recLps blockLps rv
  let rules := rv.rules.map fun rl =>
    ({ ctor := key rl.ctor, nfields := rl.nfields, ctorParams := 0, fire := .inert, rhs := toK ns rl.rhs } : Ix.Kernel.RecRule .source)
  .recInfo (kCV rv.name (recKLps blockLps rv) (toK ns rv.type))
    (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (rv.numParams + rv.numMotives + rv.numMinors) rules

def kHint : ReducibilityHints → Ix.Kernel.ReducibilityHint
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

/-- A constant outside the fixture's blocks: definitions with their values, inductives with
their blocks' records, everything else as an axiom (nothing here reduces through one). -/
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

/-- A term annotated over `env` (`annotateCore`, which gives binders their sort annotations and
ζ-reduces `let`s); the term itself where annotation fails. -/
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

/-- The block annotated: formers over `env`, constructors over the formers, recursors over
the constructors, rule right-hand sides over the recursor. -/
def annBlock (env : Ix.Kernel.Env .source) (block : List (Ix.Kernel.ConstantInfo .source)) :
    List (Ix.Kernel.ConstantInfo .source) :=
  let inds := block.filterMap fun
    | .indInfo cv caps => some (Ix.Kernel.ConstantInfo.indInfo (annCVKeep env cv) caps)
    | _ => none
  let env₁ : Ix.Kernel.Env .source := ⟨inds ++ env.consts⟩
  let ctors := block.filterMap fun
    | .ctorInfo cv nP nF => some (Ix.Kernel.ConstantInfo.ctorInfo (annCVKeep env₁ cv) nP nF)
    | _ => none
  let env₂ : Ix.Kernel.Env .source := ⟨ctors ++ env₁.consts⟩
  let recs := block.filterMap fun
    | .recInfo cv mI rP rules =>
      let cv' := annCVKeep env₂ cv
      let self : Ix.Kernel.Env .source := ⟨.recInfo cv' mI rP rules :: env₂.consts⟩
      some (Ix.Kernel.ConstantInfo.recInfo cv' mI rP
        (rules.map fun r => { r with rhs := annKeep self r.rhs }))
    | _ => none
  inds ++ ctors ++ recs

/-- Lean's block of `first` (its members, constructors and recursors, the auxiliary ones
included), as the installer reads it, with its stored record fields. -/
def kBlock (lenv : Environment) (env : Ix.Kernel.Env .source) (first : Name) :
    Option (Ix.Kernel.Declaration .source × Ix.Kernel.BlockRecords .source) := do
  let some (.inductInfo v0) := lenv.find? first | none
  let inds := v0.all.filterMap fun n => match lenv.find? n with
    | some (.inductInfo v) => some v
    | _ => none
  let ctors := inds.map fun v => v.ctors.filterMap fun c => match lenv.find? c with
    | some (.ctorInfo cv) => some cv
    | _ => none
  let recNames := inds.map (·.name ++ `rec) ++
    (List.range 8).map fun i => (first ++ `rec).appendIndexAfter (i + 1)
  let recs := recNames.filterMap fun n => match lenv.find? n with
    | some (.recInfo rv) => some rv
    | _ => none
  let block := annBlock env <|
    inds.map (fun v => .indInfo (kCVOf v.toConstantVal) {}) ++
    ctors.flatten.map (fun c => .ctorInfo (kCVOf c.toConstantVal) c.numParams c.numFields) ++
    recs.map (kRec v0.levelParams)
  let ctorTy := fun (c : ConstructorVal) =>
    match block.find? (·.toConstantVal.name == key c.name) with
    | some ci => ci.toConstantVal.type
    | none => toK c.levelParams c.type
  let records : Ix.Kernel.BlockRecords .source :=
    { inds := inds.map fun v =>
        { isUnsafe := v.isUnsafe, lvls := v.levelParams.length, params := v.numParams, indices := v.numIndices }
      ctors := ctors.map fun cs => cs.map fun c =>
        { isUnsafe := c.isUnsafe, lvls := c.levelParams.length, cidx := c.cidx, params := c.numParams, fields := c.numFields, type := ctorTy c }
      recs := recs.map fun rv =>
        { isUnsafe := rv.isUnsafe, k := rv.k, lvls := rv.levelParams.length, params := rv.numParams, indices := rv.numIndices, motives := rv.numMotives, minors := rv.numMinors, ruleFields := rv.rules.map (·.nfields) } }
  pure (.indDecl block v0.numParams, records)

def verdict : Except (Ix.Kernel.CheckError .source) α → String
  | .ok _ => "accept"
  | .error e => s!"refuse: {(Ix.Kernel.CheckError.render toString e).take 120}"

/-- The blocks, in dependency order. -/
def blocks : List Name := [``Acc, ``Q, ``E, ``IX, ``PE, `IDiv.W]

def blockConstNames (lenv : Environment) : List Name :=
  blocks.flatMap fun n => match lenv.find? n with
    | some (.inductInfo v) =>
      v.all ++ v.all.flatMap (fun m => match lenv.find? m with
        | some (.inductInfo w) => w.ctors
        | _ => []) ++ v.all.map (· ++ `rec) ++
        (List.range 8).map fun i => (n ++ `rec).appendIndexAfter (i + 1)
    | _ => []

/-- The environment the blocks reach, then the blocks installed by `checkDeclU` in order. -/
def installed (lenv : Environment) : Except String (Ix.Kernel.Env .source) := do
  let own := blockConstNames lenv
  let seeds := own.flatMap (fun n => (lenv.find? n).map deps |>.getD []) ++
    [``Eq, ``Eq.refl, ``Nat, ``Nat.zero, ``Nat.succ, ``True]
  let raw : Ix.Kernel.Env .source :=
    ⟨(closureGo lenv seeds (Std.HashSet.ofList own) #[]).toList.map kConst⟩
  let typed : Ix.Kernel.Env .source := ⟨raw.consts.map fun
    | .axiomInfo cv => .axiomInfo (annCV raw cv)
    | .defnInfo cv v h => .defnInfo (annCV raw cv) v h
    | .indInfo cv caps => .indInfo (annCV raw cv) caps
    | .ctorInfo cv nP nF => .ctorInfo (annCV raw cv) nP nF
    | ci => ci⟩
  let base : Ix.Kernel.Env .source := ⟨typed.consts.map fun
    | .defnInfo cv v h => .defnInfo cv (ann typed v) h
    | ci => ci⟩
  blocks.foldlM (init := base) fun env n => do
    let some (d, recs) := kBlock lenv env n | throw s!"{n}: no block"
    match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env d (some recs) with
    | .ok env' => pure env'
    | .error e => throw s!"{n}: {verdict (.error e : Except _ Unit)}"

def rflProof (ty : Expr) : MetaM Expr :=
  forallTelescope ty fun xs body => do
    let some (α, lhs, _) := body.eq? | throwError "not an equation"
    let u ← getLevel α
    mkLambdaFVars xs (mkApp2 (.const ``Eq.refl [u]) α lhs)

/-- Lean's verdict and the host's on a theorem proved by `rfl`, the host's message cut to its
kind. -/
def judgeTy (nm : Name) (lps : List Name) (ty : Expr) : MetaM (String × String) := do
  let lenv ← getEnv
  let pf ← rflProof ty
  let thm : Declaration := .thmDecl { name := nm, levelParams := lps, type := ty, value := pf }
  let lean := match lenv.toKernelEnv.addDecl {} thm with
    | .ok _ => "accept"
    | .error _ => "reject"
  let host := match installed lenv with
    | .error e => s!"install: {e}"
    | .ok env =>
      let v := verdict (Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env
        (.thmDecl (kCV nm (List.range lps.length) (toK lps ty)) (toK lps pf)) none)
      if v.startsWith "refuse" then "refuse" else v
  pure (lean, host)

/-- The first-order checker on a closed theorem proved by `rfl`, annotated, over the same
installed environment. -/
def judgeFinal (nm : Name) (ty : Expr) : MetaM String := do
  let lenv ← getEnv
  let pf ← rflProof ty
  match installed lenv with
  | .error e => pure s!"install: {e}"
  | .ok env =>
    let cv := annCV env (kCV nm [] (toK [] ty))
    let v := ann env (toK [] pf)
    match Ix.Kernel.checkDeclsTrieFinalFrom Ix.Kernel.checkFuel true [] env [.thmInfo cv v]
        [(.thmDecl cv v, none)] with
    | .ok _ => pure "accept"
    | .error _ => pure "refuse"

/-- The installed η capability of a block's first member. -/
def capsEta (T : Name) : MetaM (Option Bool) := do
  match installed (← getEnv) with
  | .ok env => match env.find? (key T) with
    | some (.indInfo _ caps) => pure (some caps.eta)
    | _ => pure none
  | .error _ => pure none

def judgeAx (ax : Name) : MetaM (String × String) := do
  let ci ← getConstInfo ax
  judgeTy (ax ++ `rfl) ci.levelParams ci.type

universe u in
axiom wRescue : ∀ (w : IDiv.W.{u}), @IDiv.W.rec.{1, u} (fun _ => Nat) (fun _ => Nat.zero) w = Nat.zero

universe u in
axiom wRescue1 : ∀ (w : IDiv.W.{u+1}),
  @IDiv.W.rec.{1, u+1} (fun _ => Nat) (fun _ => Nat.zero) w = Nat.zero

axiom irrelCommit : ∀ {α : Type} {r : α → α → Prop} {x : α} (Ps : α → Prop)
    (g : ∀ y, r y x → Acc r y)
    (F : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p))
    (G : (p : Acc r x) → (@Acc.rec α r (fun _ _ => Prop) (fun z _ _ => Ps z) x p) → α)
    (a : Acc r x), G a (F a) = G (Acc.intro x g) (F (Acc.intro x g))

axiom recQ : ∀ h : Q, @Q.rec (fun _ => Nat) Nat.zero h = Nat.zero

axiom recEn : ∀ (n : Nat) (h : E n), @E.rec (fun _ _ => Nat) Nat.zero n h = Nat.zero

/-- info: ("accept", "refuse") -/
#guard_msgs in
#eval judgeAx ``wRescue

/-- info: ("accept", "accept") -/
#guard_msgs in
#eval judgeAx ``wRescue1

/-- info: ("accept", "refuse") -/
#guard_msgs in
#eval do
  let ix := mkApp (mkConst ``IX) (mkConst ``Nat.zero)
  let ty := Expr.forallE `h ix (mkConst ``Nat) .default
  let val := Expr.lam `h ix (.proj ``IX 0 (.bvar 0)) .default
  let lenv ← getEnv
  let d : Declaration := .defnDecl { name := `projIX, levelParams := [], type := ty, value := val, hints := .opaque, safety := .safe }
  let lean := match lenv.toKernelEnv.addDecl {} d with
    | .ok _ => "accept"
    | .error _ => "reject"
  let host := match installed lenv with
    | .error e => s!"install: {e}"
    | .ok env =>
      let v := verdict (Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env
        (.defnDecl (kCV `projIX [] (toK [] ty)) (toK [] val) .opaque) none)
      if v.startsWith "refuse" then "refuse" else v
  pure (lean, host)

/-- info: (("accept", "accept"), some false) -/
#guard_msgs in
#eval do
  let x := Expr.bvar 0
  let ty := Expr.forallE `x (mkConst ``PE)
    (mkApp3 (.const ``Eq [.zero]) (mkConst ``PE) x (mkApp (mkConst ``PE.mk) (.proj ``PE 0 x))) .default
  pure ((← judgeTy `etaPE [] ty), (← capsEta ``PE))

/-- info: (("reject", "refuse"), "accept") -/
#guard_msgs in
#eval do pure ((← judgeAx ``irrelCommit), (← judgeFinal `irrelCommitF (← getConstInfo ``irrelCommit).type))

/-- info: (("accept", "accept"), "accept") -/
#guard_msgs in
#eval do pure ((← judgeAx ``recQ), (← judgeFinal `recQF (← getConstInfo ``recQ).type))

/-- info: (("reject", "refuse"), "refuse") -/
#guard_msgs in
#eval do pure ((← judgeAx ``recEn), (← judgeFinal `recEnF (← getConstInfo ``recEn).type))

end Tests.Ix.Kernel.InstallerDivergence
