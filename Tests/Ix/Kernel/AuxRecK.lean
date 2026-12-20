import Lean
import IxCK.Kernel.CheckDecl
import IxCK.Kernel.Cached.UniformBlock
import IxCK.Kernel.Checker.BlockFast
import IxCK.Kernel.Checker.FinalCheck

/-! # K at a nested block's auxiliary recursor

Lean's kernel gives a recursor K only when its block has exactly one inductive type after the
nested-to-mutual translation (`init_K_target`, `src/kernel/inductive.cpp:594`). Every recursor of a nested block has
`k = false`, its auxiliary recursors included. Here `Foo (α : Prop) : Prop | mk : Foo α` is
K-like on its own, and the block `T : Prop | mk : Foo T → T` nests `T` in it: `T.rec_1` (major
premise `Foo T`) is not K.

Each verdict tuple compares four checks of the same reflexivity proof, in order.

1. Lean v4.34.1's kernel checks the theorem with `addDecl`.
2. IxCK's `checkDeclU` checks it after installing `MyAcc`, `Foo`, `T`, `L` and `U` from Lean's
   constants.
3. IxVM-C's first-order checker `checkDeclsTrieFinalFrom` checks the annotated theorem in
   the same environment.
4. The first-order checker checks the blocks and theorem together, starting from the
   blocks' dependencies and using the constants planned by `checkBlockFO`.

With `h : Foo T` a variable, K at `T.rec_1` would turn the major premise
`T.rec_1 _ _ c1 (MyAcc.intro n k) h` into the minor premise `MyAcc.intro n k`, and the
large-eliminating `MyAcc.rec` would then fire:

```
MyAcc.rec (motive := fun _ _ => Nat) F n (T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1
    (MyAcc.intro n k) h) = F n k (fun m hm => MyAcc.rec F m (k m hm))
```

All four reject it. The controls are accepted by all four:

* `ctorIota`: `MyAcc.rec` at a constructor application;
* `auxIota`: ι of the auxiliary recursor `T.rec_1` at the constructor `@Foo.mk T` of its outside
  major (a `.nested` rule with no fields and one pinned parameter);
* `listNil`, `listCons`, `uMk`: the same through a container that is not K-like,
  `L (α : Type) : Type | nil | cons : α → L α → L α`, with the nested block
  `U : Type | mk : L U → U`: `U.rec_1` at `L.nil` and at `L.cons x xs` (a `.nested` rule with
  fields), and `U.rec` at `U.mk xs`.

The installed rules' K bits are reported too: `Foo.rec`'s rule has K, `T.rec`'s and `T.rec_1`'s
do not.

The fixture reads each equation from an axiom's type to preserve the original major premise.
In a definition body, Lean's `abstractNestedProofs` can replace `T.rec_1 … Foo.mk` with a
theorem application. Lean v4.34.1 unfolds theorems (`is_delta` in
`src/kernel/type_checker.cpp:555-562` and `constant_info::has_value` in
`src/kernel/declaration.h:466-468`). IxCK's `unfoldDefinition` keeps them opaque.
The `thmMajor` case isolates this difference with a theorem as the major premise.

Run from the repository root (`#guard_msgs` fails the elaboration on a different verdict):

```
lake env lean -DwarningAsError=true Tests/Ix/Kernel/AuxRecK.lean
```
-/

namespace Tests.Ix.Kernel.AuxRecK

inductive Foo (α : Prop) : Prop
  | mk : Foo α

inductive T : Prop
  | mk : Foo T → T

inductive MyAcc : Nat → Prop
  | intro (n : Nat) : (∀ m, m < n → MyAcc m) → MyAcc n

inductive L (α : Type) : Type
  | nil : L α
  | cons : α → L α → L α

inductive U : Type
  | mk : L U → U

/-- The equation K at `T.rec_1` would prove by `rfl`. -/
axiom auxK : ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (h : Foo T) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) h) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- ι at the auxiliary recursor: `T.rec_1` at the constructor of its major's container. -/
axiom auxIota : ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) Foo.mk) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- ι at the auxiliary recursor of a container that is not K-like: the constructor without
fields. -/
axiom listNil : @U.rec_1 (fun _ => Nat) (fun _ => Nat) (fun _ ih => ih) Nat.zero
    (fun _ _ _ _ => Nat.succ Nat.zero) L.nil = Nat.zero

/-- The same at the constructor with fields. -/
axiom listCons : ∀ (x : U) (xs : L U),
  @U.rec_1 (fun _ => Nat) (fun _ => Nat) (fun _ ih => ih) Nat.zero
    (fun _ _ _ _ => Nat.succ Nat.zero) (L.cons x xs) = Nat.succ Nat.zero

/-- ι at the member's recursor, whose rule calls the auxiliary recursor. -/
axiom uMk : ∀ (xs : L U),
  @U.rec (fun _ => Nat) (fun _ => Nat) (fun _ ih => Nat.succ ih) Nat.zero
      (fun _ _ _ _ => Nat.zero) (U.mk xs) =
    Nat.succ (@U.rec_1 (fun _ => Nat) (fun _ => Nat) (fun _ ih => Nat.succ ih) Nat.zero
      (fun _ _ _ _ => Nat.zero) xs)

/-- A proof of `MyAcc n` stored as a theorem. -/
theorem viaThm (n : Nat) (k : ∀ m, m < n → MyAcc m) : MyAcc n := (fun x : MyAcc n => x) (MyAcc.intro n k)

/-- `MyAcc.rec` at a theorem application: Lean unfolds the theorem, IxCK does not. -/
axiom thmMajor : ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m),
    @MyAcc.rec (fun _ _ => Nat) F n (viaThm n k) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- The control: `MyAcc.rec` at a constructor application. -/
axiom ctorIota : ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m),
    @MyAcc.rec (fun _ _ => Nat) F n (MyAcc.intro n k) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

open Lean Meta

abbrev KE := Ix.Kernel.Expr .source
abbrev KK := Ix.Kernel.Key .source

/-! ## Translation to IxCK's kernel terms -/

def key (n : Name) : KK := .id (Ix.Kernel.Name.ofLeanName n)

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
    ({ ctor := key rl.ctor, nfields := rl.nfields, ctorParams := 0, fire := .inert,
       rhs := toK ns rl.rhs } : Ix.Kernel.RecRule .source)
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

def verdict : Except (Ix.Kernel.CheckError .source) α → String
  | .ok _ => "accept"
  | .error e => s!"refuse: {(Ix.Kernel.CheckError.render toString e).take 120}"

/-- The blocks, in dependency order. -/
def blocks : List Name := [``MyAcc, ``Foo, ``T, ``L, ``U]

def blockConstNames (lenv : Environment) : List Name :=
  blocks.flatMap fun n => match lenv.find? n with
    | some (.inductInfo v) =>
      v.all ++ v.ctors ++ v.all.map (· ++ `rec) ++
        (List.range 8).map fun i => (n ++ `rec).appendIndexAfter (i + 1)
    | _ => []

/-- The environment the blocks reach, annotated: types, then definition values. -/
def baseEnv (lenv : Environment) : Ix.Kernel.Env .source :=
  let own := blockConstNames lenv
  let seeds := own.flatMap (fun n => (lenv.find? n).map deps |>.getD []) ++
    [``Eq, ``Eq.refl, ``Nat, ``Nat.zero, ``Nat.succ]
  let raw : Ix.Kernel.Env .source :=
    ⟨(closureGo lenv seeds (Std.HashSet.ofList own) #[]).toList.map kConst⟩
  let typed : Ix.Kernel.Env .source := ⟨raw.consts.map fun
    | .axiomInfo cv => .axiomInfo (annCV raw cv)
    | .defnInfo cv v h => .defnInfo (annCV raw cv) v h
    | .indInfo cv caps => .indInfo (annCV raw cv) caps
    | .ctorInfo cv nP nF => .ctorInfo (annCV raw cv) nP nF
    | ci => ci⟩
  ⟨typed.consts.map fun
    | .defnInfo cv v h => .defnInfo cv (ann typed v) h
    | ci => ci⟩

/-- The theorems over the blocks, declared after them. -/
def extras : List Name := [``viaThm]

/-- An extra theorem as declared. -/
def extraVal (lenv : Environment) (n : Name) : Except String (Ix.Kernel.ConstantVal .source × KE) :=
  match lenv.find? n with
  | some (.thmInfo v) => .ok (kCVOf v.toConstantVal, toK v.levelParams v.value)
  | _ => .error s!"{n}: not a theorem"

/-- The environment the blocks reach, then the blocks and the extra theorems installed by
`checkDeclU`. -/
def installed (lenv : Environment) : Except String (Ix.Kernel.Env .source) := do
  let env ← blocksInstalled lenv
  extras.foldlM (init := env) fun env n => do
    let (cv, v) ← extraVal lenv n
    match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env (.thmDecl cv v) none with
    | .ok env' => pure env'
    | .error e => throw s!"{n}: {verdict (.error e : Except _ Unit)}"
where
  blocksInstalled (lenv : Environment) : Except String (Ix.Kernel.Env .source) :=
    blocks.foldlM (init := baseEnv lenv) fun env n => do
      let some (d, recs) := kBlock lenv env n | throw s!"{n}: no block"
      match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env d (some recs) with
      | .ok env' => pure env'
      | .error e => throw s!"{n}: {verdict (.error e : Except _ Unit)}"

/-- The constructor fields of `L` require a nontrivial universe comparison.
A budget refusal must carry the configured bound. -/
def fieldBudgetVerdict (budget : Nat) : Lean.MetaM String := do
  let env ← Lean.getEnv
  let base := baseEnv env
  let some (.indDecl block nP, records) := kBlock env base ``L | return "missing"
  let fe := Ix.Kernel.mkFEnv base
  let s : Ix.Kernel.Cached.CState .source := { core := { levelBudget := budget } }
  return verdict (Ix.Kernel.Cached.checkIndDeclUFC .verified fe block nP (some records) s)

/-- info: "refuse: internal error: level comparison exceeded budget (0)" -/
#guard_msgs in
#eval fieldBudgetVerdict 0

/-- info: "refuse: internal error: level comparison exceeded budget (1)" -/
#guard_msgs in
#eval fieldBudgetVerdict 1

/-- info: "accept" -/
#guard_msgs in
#eval fieldBudgetVerdict Ix.Kernel.Level.defaultLevelBudget

/-- The installed rules' K bits of a recursor. -/
def ruleKs (env : Ix.Kernel.Env .source) (r : Name) : Option (List Bool) :=
  match env.find? (key r) with
  | some (.recInfo _ _ _ rules) => some (rules.map (·.k))
  | _ => none

/-- `∀ xs, lhs = rhs` proved by `fun xs => Eq.refl lhs`. -/
def rflProof (ty : Expr) : MetaM Expr :=
  forallTelescope ty fun xs body => do
    let some (α, lhs, _) := body.eq? | throwError "not an equation"
    let u ← getLevel α
    mkLambdaFVars xs (mkApp2 (.const ``Eq.refl [u]) α lhs)

def tag : Except ε α → String
  | .ok _ => "accept"
  | .error _ => "refuse"

def tagS : Ix.Kernel.SilentM .source α → String
  | .ok _ => "accept"
  | .error _ => "refuse"

/-- The first-order chain from the environment the blocks reach: each block planned by
`checkBlockFO` (the constants it adds, in order), then the blocks with their records and the
theorem checked by `checkDeclsTrieFinalFrom` against the planned constants. -/
def chainVerdict (lenv : Environment) (cv : Ix.Kernel.ConstantVal .source) (pf : KE) :
    Except String String := do
  let base := baseEnv lenv
  let (env, planned, ds) ← blocks.foldlM
      (init := (base, ([] : List (Ix.Kernel.ConstantInfo .source)),
        ([] : List (Ix.Kernel.Declaration .source × Option (Ix.Kernel.BlockRecords .source)))))
      fun (env, planned, ds) n => do
    let some (d, recs) := kBlock lenv env n | throw s!"{n}: no block"
    let .indDecl block nP := d | throw s!"{n}: not a block"
    let some p₀ := Ix.Kernel.blockParts? nP block | throw s!"{n}: no parts"
    match Ix.Kernel.checkBlockFO (some recs) true env block p₀ with
    | .ok env' =>
      let added := (env'.consts.take (env'.consts.length - env.consts.length)).reverse
      pure (env', planned ++ added, ds ++ [(d, some recs)])
    | .error _ => throw s!"{n}: checkBlockFO refuses"
  let (env, planned, ds) ← extras.foldlM (init := (env, planned, ds)) fun (env, planned, ds) n => do
    let (xcv, xv) ← extraVal lenv n
    let xcv' := annCV env xcv
    let xv' := ann env xv
    pure (⟨.thmInfo xcv' xv' :: env.consts⟩, planned ++ [.thmInfo xcv' xv'],
      ds ++ [(.thmDecl xcv' xv', none)])
  let cv' := annCV env cv
  let v := ann env pf
  pure <| tagS (Ix.Kernel.checkDeclsTrieFinalFrom Ix.Kernel.checkFuel true [] base
    (planned ++ [.thmInfo cv' v]) (ds ++ [(.thmDecl cv' v, none)]))

/-- The theorem `ax`'s statement proved by `rfl`, judged by Lean's kernel, by IxCK's installer
entry, by the first-order checker over the installed environment, and by the first-order
checker on the whole chain; IxCK's messages are cut to their kind. -/
def judge (ax : Name) : MetaM (String × String × String × String) := do
  let lenv ← getEnv
  let ty := (← getConstInfo ax).type
  let pf ← rflProof ty
  let thm : Declaration := .thmDecl { name := ax ++ `rfl, levelParams := [], type := ty, value := pf }
  let lean := match lenv.toKernelEnv.addDecl {} thm with
    | .ok _ => "accept"
    | .error _ => "reject"
  let cv := kCV (ax ++ `rfl) [] (toK [] ty)
  let chain := match chainVerdict lenv cv (toK [] pf) with
    | .ok v => v
    | .error e => s!"chain: {e}"
  match installed lenv with
  | .error e => pure (lean, s!"install: {e}", "", chain)
  | .ok env =>
    let host := tag (Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env
      (.thmDecl cv (toK [] pf)) none)
    let cv' := annCV env cv
    let v := ann env (toK [] pf)
    let fo := tagS (Ix.Kernel.checkDeclsTrieFinalFrom Ix.Kernel.checkFuel true [] env
      [.thmInfo cv' v] [(.thmDecl cv' v, none)])
    pure (lean, host, fo, chain)

/-- IxCK's message for the theorem `ax`, where its installer entry refuses it. -/
def hostMessage (ax : Name) : MetaM String := do
  let lenv ← getEnv
  let ty := (← getConstInfo ax).type
  let pf ← rflProof ty
  match installed lenv with
  | .error e => pure s!"install: {e}"
  | .ok env =>
    pure <| verdict (Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] env
      (.thmDecl (kCV (ax ++ `rfl) [] (toK [] ty)) (toK [] pf)) none)

/-- info: ("reject", "refuse", "refuse", "refuse") -/
#guard_msgs in
#eval judge ``auxK

/--
info: "refuse: invalid: type mismatch in theorem Tests.Ix.Kernel.AuxRecK.auxK.rfl"
-/
#guard_msgs in
#eval hostMessage ``auxK

/--
info: "refuse: invalid: type mismatch in theorem Tests.Ix.Kernel.AuxRecK.thmMajor.rfl"
-/
#guard_msgs in
#eval hostMessage ``thmMajor

/-- info: ("accept", "accept", "accept", "accept") -/
#guard_msgs in
#eval judge ``ctorIota

/-- info: ("accept", "accept", "accept", "accept") -/
#guard_msgs in
#eval judge ``auxIota

/-- info: ("accept", "accept", "accept", "accept") -/
#guard_msgs in
#eval judge ``listNil

/-- info: ("accept", "accept", "accept", "accept") -/
#guard_msgs in
#eval judge ``listCons

/-- info: ("accept", "accept", "accept", "accept") -/
#guard_msgs in
#eval judge ``uMk

/-- info: ("accept", "refuse", "refuse", "refuse") -/
#guard_msgs in
#eval judge ``thmMajor

/-- info: (some [true], some [false], some [false]) -/
#guard_msgs in
#eval do
  match installed (← getEnv) with
  | .ok env => pure (ruleKs env ``Foo.rec, ruleKs env ``T.rec, ruleKs env ``T.rec_1)
  | .error e => throwError e

/-! ## The K shape of a stored recursor

A rule stored with K must sit under the parameters, one motive and one minor premise. Lean's
recursor for `T2 : Prop | mk : T2` has exactly those; a stream that carries for it a recursor
with a spurious second class (a motive and a minor premise for `Box T2`, with
`Box (α : Prop) : Prop | mk : α → Box α`), eliminating into `Prop`, is rejected by Lean's kernel.
The installer rejects it at its gate (G3: the classes are not Lean's auxiliary types), and, gate
or not, at the stored recursors' check (`kShapeOk`): the rule at `T2.mk` would be stored with K
at rule prefix 4. (The same recursor eliminating into `Sort u` is refused without the gate by
the elimination guard, since the block then has two classes.) -/

inductive Box (α : Prop) : Prop
  | mk : α → Box α

inductive T2 : Prop
  | mk : T2

/-- The recursor type with a spurious class for `Box T2`. -/
def forgedRecTy := {motive_1 : T2 → Prop} → {motive_2 : Box T2 → Prop} →
  motive_1 T2.mk → ((a : T2) → motive_1 a → motive_2 (Box.mk a)) → (t : T2) → motive_1 t

/-- Its rule at `T2.mk`. -/
theorem forgedRhs : ∀ (motive_1 : T2 → Prop) (motive_2 : Box T2 → Prop),
    motive_1 T2.mk → ((a : T2) → motive_1 a → motive_2 (Box.mk a)) → motive_1 T2.mk :=
  fun _ _ mk _ => mk

/-- `T2`'s names, moved to a fresh block `KS.T` that Lean's environment does not hold. -/
def fresh (n : Name) : Name :=
  if n == ``T2 then `KS.T else if n == ``T2.mk then `KS.T.mk else if n == ``T2.rec then `KS.T.rec
  else n

def freshE (e : Expr) : Expr :=
  e.replace fun | .const n us => some (.const (fresh n) us) | _ => none

/-- The forged block under the fresh names: `T2`'s former and constructor, and the recursor
with the spurious class, as Lean's kernel would store it. -/
def forgedBlock (lenv : Environment) : Option (InductiveVal × ConstructorVal × RecursorVal) := do
  let some (.inductInfo tv) := lenv.find? ``T2 | none
  let some (.ctorInfo cv) := lenv.find? ``T2.mk | none
  let some (.defnInfo ty) := lenv.find? ``forgedRecTy | none
  let some (.thmInfo rhs) := lenv.find? ``forgedRhs | none
  pure ({ tv with name := fresh tv.name, all := [`KS.T], ctors := [`KS.T.mk] },
    { cv with name := fresh cv.name, induct := `KS.T, type := freshE cv.type },
    { name := `KS.T.rec, levelParams := ty.levelParams, type := freshE ty.value,
      numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2, k := true,
      isUnsafe := false, all := [`KS.T],
      rules := [{ ctor := `KS.T.mk, nfields := 0, rhs := freshE rhs.value }] })

/-- A gate that checks nothing. -/
def openGate : Ix.Kernel.BlockGate .source (Ix.Kernel.CheckM .source) where
  declared _ _ := pure ()
  rawRec _ _ _ := pure ()
  pass _ _ _ := pure ()
  installed _ _ _ _ := pure ()

/-- Lean's kernel on the forged block (`replay`), and the installer on it over an environment
where `Box` is installed by `checkDeclU`: with Lean's gate (`checkBlock`), and with a gate that
checks nothing (`checkBlockGated openGate`), reporting for an accepted block the installed
recursor's K bits and rule prefix. -/
def judgeForged : MetaM (String × String × String) := do
  let lenv ← getEnv
  let some (tv, cv, rv) := forgedBlock lenv | throwError "no forged block"
  let consts : Std.HashMap Name ConstantInfo :=
    [ConstantInfo.inductInfo tv, .ctorInfo cv, .recInfo rv].foldl
      (fun m ci => m.insert ci.name ci) {}
  let lean ← try
      discard <| lenv.toKernelEnv.replay consts
      pure "accept"
    catch _ => pure "reject"
  let raw : Ix.Kernel.Env .source :=
    ⟨(closureGo lenv [``Box, ``Box.mk, ``Nat] (Std.HashSet.ofList [``Box, ``Box.mk, ``Box.rec])
      #[]).toList.map kConst⟩
  let some (dBox, recsBox) := kBlock lenv raw ``Box | throwError "no Box block"
  let env ← match Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) [] raw dBox
      (some recsBox) with
    | .ok e => pure e
    | .error e => throwError (Ix.Kernel.CheckError.render toString e)
  let block := annBlock env
    [.indInfo (kCVOf tv.toConstantVal) {}, .ctorInfo (kCVOf cv.toConstantVal) 0 0, kRec [] rv]
  let ctorTy := match block.find? (·.toConstantVal.name == key `KS.T.mk) with
    | some ci => ci.toConstantVal.type
    | none => toK [] cv.type
  let ind : Ix.Kernel.Inductives.Gate.IndRecord :=
    { isUnsafe := false, lvls := 0, params := 0, indices := 0 }
  let ctor : Ix.Kernel.Inductives.Gate.CtorRecord .source :=
    { isUnsafe := false, lvls := 0, cidx := 0, params := 0, fields := 0, type := ctorTy }
  let rec_ : Ix.Kernel.Inductives.Gate.RecRecord :=
    { isUnsafe := false, k := true, lvls := 0, params := 0, indices := 0, motives := 2,
      minors := 2, ruleFields := [0] }
  let recs : Ix.Kernel.BlockRecords .source := { inds := [ind], ctors := [[ctor]], recs := [rec_] }
  let some p₀ := Ix.Kernel.blockParts? 0 block | throwError "no block parts"
  let gated := verdict
    (Ix.Kernel.checkBlock (some recs) (Ix.Kernel.pureOps .verified) env block p₀)
  let ungated :=
    match Ix.Kernel.checkBlockGated openGate (Ix.Kernel.pureOps .verified) env block p₀ with
    | .ok env' => match env'.find? (key `KS.T.rec) with
      | some (.recInfo _ _ rP rules) =>
        let ks := rules.map (·.k)
        s!"accept: rule K bits {ks}, rule prefix {rP}"
      | _ => "accept: no recursor"
    | .error e => verdict (.error e : Except _ Unit)
  pure (lean, gated, ungated)

/--
info: ("reject", "refuse: invalid: G3: the recursor's classes are not Lean's auxiliary types",
  "refuse: invalid: recursor: a rule stored with K is not under exactly one motive and one minor premise after the parameters")
-/
#guard_msgs in
#eval judgeForged

end Tests.Ix.Kernel.AuxRecK
