import Lean

/-! # Over-acceptances relative to Lean v4.34.1, as minimal fixtures with Lean's verdict

Each fixture is a small set of `Lean.ConstantInfo` built over `Init`: declarations an honest
producer emits, or the same declarations with one field forged. A fixture names the IxCK
behaviour it probes (an over-acceptance relative to Lean's kernel listed in
`docs/claims.md`, or one of the checks the single inductive route must make), and pins
Lean v4.34.1's own verdict on it.

Lean's verdict is `Lean.Kernel.Environment.replay` of the fixture's constants into `Init`'s
kernel environment: every declaration goes to Lean's kernel (`add_inductive` for an
inductive block), and the constructors and recursors of the fixture must be identical to the
ones the kernel generates. That is how Lean's kernel judges a stream of declarations that
carries its own recursors.

The fixtures are built in a scratch kernel environment: an honest twin of the block is added
with Lean's `addDecl` (so its recursors are Lean's), and the twin's constants are then
rewritten. A twin's field binder named `fxHole` marks the field whose domain the fixture
replaces; Lean names a recursor's minor-premise and rule binders after the constructor's
fields, so the same rewrite reaches the constructor, the recursors and their rules.

`main` prints one row per fixture and compares Lean's verdict with the pinned one. It is
report-only: a difference is printed and the exit code stays 0. Run from the repository root
with the toolchain of `lean-toolchain`:

```
lean --run Tests/Ix/Kernel/LeanDivergence.lean
```

The verdicts of the IxCK host kernel and of IxCCAiur's native `IxCCAiur.IxVM.verify` on the
same fixtures are reported by `IxCCAiur/tests/LeanDivergenceVerdicts.lean`. -/

namespace Tests.Ix.Kernel.LeanDivergence

open Lean

/-- Lean's verdict on a fixture: accepted, or rejected with a message containing `msg`. -/
inductive LeanVerdict where
  | accept
  | reject (msg : String)
  deriving Repr, BEq, Inhabited

structure Fixture where
  /-- A short stable identifier. -/
  id : String
  /-- What the fixture is, in one line. -/
  summary : String
  /-- The rows of the reviews this fixture settles (R31 section 1.2, R30 sections 1 and 3, D16). -/
  refs : String
  /-- The planned stage and check that turn an over-acceptance here into a reject. -/
  closes : String
  /-- Lean v4.34.1's verdict, as measured by `main`. -/
  lean : LeanVerdict
  /-- The fixture's constants, built over `Init`'s kernel environment. -/
  build : Kernel.Environment → IO (Array ConstantInfo)
  /-- The constants the ix side builds a `Check` claim for. -/
  subjects : Array Name
  /-- Why the ix side does not run a verifier on this fixture, if it does not. -/
  ixSkip : Option String := none

/-! ## Building blocks -/

def type0 : Expr := .sort (.succ .zero)
def prop : Expr := .sort .zero
def natE : Expr := .const ``Nat []
def uP : Level := .param `u
def vP : Level := .param `v

/-- The binder name that marks a twin's forged field. -/
def holeName : Name := `fxHole

def renderKernel (e : Kernel.Exception) : IO String := do
  return ((← (e.toMessageData {}).toString).replace "\n" " ")

/-- `env` with `d` added by Lean's kernel; a twin must be accepted. -/
def addTwin (env : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := do
  match env.addDecl {} d with
  | .ok e => pure e
  | .error e => throw (IO.userError s!"the honest twin was rejected: {← renderKernel e}")

def find! (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  match env.find? n with
  | some ci => pure ci
  | none => throw (IO.userError s!"no constant {n}")

/-- The inductive types, constructors and recursors (the auxiliary ones included) of the
block whose first type is `first`. -/
def blockConsts (env : Kernel.Environment) (first : Name) : IO (Array ConstantInfo) := do
  let .inductInfo v ← find! env first | throw (IO.userError s!"{first} is not an inductive")
  let mut out := #[]
  for t in v.all do
    let ci@(.inductInfo tv) ← find! env t | throw (IO.userError s!"{t} is not an inductive")
    out := out.push ci
    for c in tv.ctors do out := out.push (← find! env c)
  for t in v.all do out := out.push (← find! env (t ++ `rec))
  for i in [1:v.numNested + 1] do out := out.push (← find! env ((first ++ `rec).appendIndexAfter i))
  return out

def singleInd (name : Name) (lps : List Name) (nP : Nat) (ty : Expr) (ctors : List (Name × Expr)) :
    Declaration :=
  .inductDecl lps nP [{ name, type := ty, ctors := ctors.map fun (n, t) => { name := n, type := t } }]
    false

/-- Apply `f` to every expression of a constant. -/
def mapExprs (f : Expr → Expr) : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo { v with type := f v.type }
  | .ctorInfo v => .ctorInfo { v with type := f v.type }
  | .recInfo v => .recInfo { v with type := f v.type, rules := v.rules.map fun r => { r with rhs := f r.rhs } }
  | .defnInfo v => .defnInfo { v with type := f v.type, value := f v.value }
  | .thmInfo v => .thmInfo { v with type := f v.type, value := f v.value }
  | .axiomInfo v => .axiomInfo { v with type := f v.type }
  | .opaqueInfo v => .opaqueInfo { v with type := f v.type, value := f v.value }
  | ci => ci

/-- `e` with the domain of every binder named `fxHole` replaced by `dom` (a closed term). -/
partial def setHole (dom : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .forallE n _ b bi => if n == holeName then some (.forallE n dom (setHole dom b) bi) else none
    | .lam n _ b bi => if n == holeName then some (.lam n dom (setHole dom b) bi) else none
    | _ => none

/-- `e` with every constant named in `m` renamed, at the levels `lv` gives it. -/
def renameConsts (m : Name → Option Name) (lv : Name → List Level → List Level := fun _ us => us)
    (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (m n).map fun n' => .const n' (lv n us)
    | _ => none

/-- `e` with the codomain sort of the binder after `skip` leading binders (`∀` or `λ`)
replaced by `f` of it. -/
partial def mapBinderCod (f : Expr → Expr) (skip : Nat) (e : Expr) : Expr :=
  let rec cod : Expr → Expr
    | .forallE n t b bi => .forallE n t (cod b) bi
    | e => f e
  match skip, e with
  | 0, .forallE n t b bi => .forallE n (cod t) b bi
  | 0, .lam n t b bi => .lam n (cod t) b bi
  | k + 1, .forallE n t b bi => .forallE n t (mapBinderCod f k b) bi
  | k + 1, .lam n t b bi => .lam n t (mapBinderCod f k b) bi
  | _, e => e

/-- A recursor whose motives (the `numMotives` binders after the parameters) all target
`Sort v` for a fresh level parameter `v` in front, and whose references to `recs` carry it. -/
def largeRec (recs : List Name) (rv : RecursorVal) : RecursorVal :=
  let toV : Expr → Expr := fun _ => .sort vP
  let motives (e : Expr) : Expr :=
    (List.range rv.numMotives).foldl (fun e i => mapBinderCod toV (rv.numParams + i) e) e
  let calls := renameConsts (fun n => if recs.contains n then some n else none)
    (fun _ us => vP :: us)
  { rv with levelParams := `v :: rv.levelParams
            type := calls (motives rv.type)
            rules := rv.rules.map fun r => { r with rhs := calls (motives r.rhs) } }

def recOf (ci : ConstantInfo) : IO RecursorVal := do
  let .recInfo rv := ci | throw (IO.userError s!"{ci.name} is not a recursor")
  pure rv

def replaceConst (cs : Array ConstantInfo) (ci : ConstantInfo) : Array ConstantInfo :=
  cs.map fun c => if c.name == ci.name then ci else c

def thm (name : Name) (lps : List Name) (type value : Expr) : ConstantInfo :=
  .thmInfo { name, levelParams := lps, type, value, all := [name] }

def defn (name : Name) (lps : List Name) (type value : Expr) : ConstantInfo :=
  .defnInfo (mkDefinitionValEx name lps type value .abbrev .safe [name])

def defnDecl (name : Name) (lps : List Name) (type value : Expr) : Declaration :=
  .defnDecl (mkDefinitionValEx name lps type value .abbrev .safe [name])

/-- `@Eq.{1} α a b`. -/
def eq1 (α a b : Expr) : Expr := mkAppN (.const ``Eq [.succ .zero]) #[α, a, b]
def refl1 (α a : Expr) : Expr := mkAppN (.const ``Eq.refl [.succ .zero]) #[α, a]

def ns : Name := `LeanDivergence

/-! ## Uniform occurrences (Lean's `check_uniform_ind_occs`) -/

/-- `T (α : Type) : Type | mk : (fxHole : Nat) → T α`, the field's domain replaced. -/
def uniformParam (pre : Name) (dom : Expr → Expr) (env : Kernel.Environment) :
    IO (Array ConstantInfo) := do
  let T := pre ++ `T
  let tyT := Expr.forallE `α type0 type0 .default
  let mkTy := Expr.forallE `α type0 (.forallE holeName natE (.app (.const T []) (.bvar 1)) .default) .implicit
  let env ← addTwin env (singleInd T [] 1 tyT [(T ++ `mk, mkTy)])
  return (← blockConsts env T).map (mapExprs (setHole (dom (.const T []))))

def uniformRedexParam : Fixture where
  id := "uniform-redex-param"
  summary := "T (α : Type) | mk : (fun _ : Type => Nat) (T Nat) → T α: a non-uniform occurrence under a redex"
  refs := "R31 S1, item 1; R30 G2, C9"
  closes := "K3 step 3, G2 (Lean's uniform-occurrence check on the stored type)"
  lean := .reject "invalid occurrence of datatype"
  build := uniformParam (ns ++ `UniformRedexParam) fun T =>
    .app (.lam `x type0 natE .default) (.app T natE)
  subjects := #[ns ++ `UniformRedexParam ++ `T]

def uniformLet : Fixture where
  id := "uniform-let"
  summary := "T (α : Type) | mk : (let x : (fun _ => Type) (T Nat) := Nat; x) → T α: a non-uniform occurrence in a let's type"
  refs := "R31 S1 (uh_let_erase_type); R30 G2, C10"
  closes := "K3 step 3, G2, read before ζ"
  lean := .reject "invalid occurrence of datatype"
  build := uniformParam (ns ++ `UniformLet) fun T =>
    .letE `x (.app (.lam `y type0 type0 .default) (.app T natE)) natE (.bvar 0) false
  subjects := #[ns ++ `UniformLet ++ `T]

def uniformRedexLevel : Fixture where
  id := "uniform-redex-level"
  summary := "T.{u} : Type | mk : (fun _ : Type => Nat) T.{0} → T.{u}: a non-uniform level under a redex"
  refs := "R31 S1, item 1 (restrict_a27); R30 G2"
  closes := "K3 step 3, G2"
  lean := .reject "invalid occurrence of datatype"
  build := fun env => do
    let T := ns ++ `UniformRedexLevel ++ `T
    let mkTy := Expr.forallE holeName natE (.const T [uP]) .default
    let env ← addTwin env (singleInd T [`u] 0 type0 [(T ++ `mk, mkTy)])
    let dom := Expr.app (.lam `x type0 natE .default) (.const T [.zero])
    return (← blockConsts env T).map (mapExprs (setHole dom))
  subjects := #[ns ++ `UniformRedexLevel ++ `T]

/-! ## Structure η and Lean's syntactic `is_rec` -/

/-- `S | mk : (fxHole : Nat) → S`, the field's domain replaced (`S` itself is in it), and
`S.eta : ∀ s : S, s = S.mk s.1 := fun s => rfl`, which needs structure η. -/
def etaIsRec (pre : Name) (extra : Array ConstantInfo) (dom : Expr → Expr)
    (env : Kernel.Environment) : IO (Array ConstantInfo) := do
  let S := pre ++ `S
  let env ← addTwin env (singleInd S [] 0 type0 [(S ++ `mk, .forallE holeName natE (.const S []) .default)])
  let block := (← blockConsts env S).map (mapExprs (setHole (dom (.const S []))))
  let s := Expr.bvar 0
  let sE := Expr.const S []
  let ty := Expr.forallE `s sE (eq1 sE s (.app (.const (S ++ `mk) []) (.proj S 0 s))) .default
  let val := Expr.lam `s sE (refl1 sE s) .default
  return extra ++ block ++ #[thm (pre ++ `eta) [] ty val]

def etaIsRecBeta : Fixture where
  id := "eta-isrec-beta"
  summary := "S | mk : (fun _ : Type => Nat) S → S, then s = S.mk s.1 by rfl (structure η on a type Lean calls recursive)"
  refs := "R31 S2, item 2; R30 row 2.15, C11"
  closes := "K3 step 3 (structure η gated on the raw is_rec)"
  lean := .reject "type mismatch"
  build := etaIsRec (ns ++ `EtaIsRecBeta) #[] fun S => .app (.lam `x type0 natE .default) S
  subjects := #[ns ++ `EtaIsRecBeta ++ `S, ns ++ `EtaIsRecBeta ++ `eta]

def etaIsRecDelta : Fixture where
  id := "eta-isrec-delta"
  summary := "S | mk : Const Nat S → S (Const α β := α), then s = S.mk s.1 by rfl"
  refs := "R31 S2, item 2"
  closes := "K3 step 3 (structure η gated on the raw is_rec)"
  lean := .reject "type mismatch"
  build := fun env => do
    let pre := ns ++ `EtaIsRecDelta
    let C := pre ++ `Const
    let cTy := Expr.forallE `α type0 (.forallE `β type0 type0 .default) .default
    let cVal := Expr.lam `α type0 (.lam `β type0 (.bvar 1) .default) .default
    let env ← addTwin env (defnDecl C [] cTy cVal)
    etaIsRec pre #[defn C [] cTy cVal] (fun S => mkAppN (.const C []) #[natE, S]) env
  subjects := #[ns ++ `EtaIsRecDelta ++ `S, ns ++ `EtaIsRecDelta ++ `eta]

/-! ## Parameters read syntactically -/

def defheadParams : Fixture where
  id := "defhead-params"
  summary := "T : F with one parameter, F := Type → Type: the parameter is behind a definition"
  refs := "R31 S3, item 3 (ind_defhead_param_bad)"
  closes := "K3 step 3 (parameters of a definition-headed former read syntactically)"
  lean := .reject "number of parameters"
  build := fun env => do
    let pre := ns ++ `DefheadParams
    let F := pre ++ `F
    let fTy := Expr.forallE `α type0 type0 .default
    let env ← addTwin env (defnDecl F [] (.sort (.succ (.succ .zero))) fTy)
    let T := pre ++ `T
    let mkTy := Expr.forallE `α type0 (.app (.const T []) (.bvar 0)) .implicit
    let env ← addTwin env (singleInd T [] 1 fTy [(T ++ `mk, mkTy)])
    let block ← blockConsts env T
    let block := block.map fun
      | .inductInfo v => .inductInfo { v with type := .const F [] }
      | ci => ci
    return #[defn F [] (.sort (.succ (.succ .zero))) fTy] ++ block
  subjects := #[ns ++ `DefheadParams ++ `T]

/-! ## Recursor types compared up to definitional equality -/

/-- `Sort l ↦ (fun x : Sort (l+1) => x) (Sort l)`. -/
def sortRedex : Expr → Expr
  | .sort l => .app (.lam `x (.sort (.succ l)) (.bvar 0) .default) (.sort l)
  | e => e

def recTypeDefeqNative : Fixture where
  id := "rectype-defeq-native"
  summary := "N | z | s : N → N with N.rec's motive codomain written (fun x : Sort (u+1) => x) (Sort u)"
  refs := "R31 S5; R30 G6, C3; E1 item 11"
  closes := "K3 step 3, G6 (recursors compared syntactically)"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let N := ns ++ `RecTypeDefeqNative ++ `N
    let env ← addTwin env (singleInd N [] 0 type0
      [(N ++ `z, .const N []), (N ++ `s, .forallE `n (.const N []) (.const N []) .default)])
    let block ← blockConsts env N
    let rv ← recOf (← find! env (N ++ `rec))
    return replaceConst block (.recInfo { rv with type := mapBinderCod sortRedex rv.numParams rv.type })
  subjects := #[ns ++ `RecTypeDefeqNative ++ `N]

/-- `mutual MutA | a | mk : MutB → MutA, MutB | b | mk : MutA → MutB`, with `MutB.rec`'s own
motive codomain written as a β-redex when `forged`. -/
def mutAB (pre : Name) (forged : Bool) (env : Kernel.Environment) : IO (Array ConstantInfo) := do
  let A := pre ++ `MutA
  let B := pre ++ `MutB
  let decl := Declaration.inductDecl [] 0
    [{ name := A, type := type0, ctors := [{ name := A ++ `a, type := .const A [] },
        { name := A ++ `mk, type := .forallE `b (.const B []) (.const A []) .default }] },
     { name := B, type := type0, ctors := [{ name := B ++ `b, type := .const B [] },
        { name := B ++ `mk, type := .forallE `a (.const A []) (.const B []) .default }] }] false
  let env ← addTwin env decl
  let block ← blockConsts env A
  if !forged then return block
  let rv ← recOf (← find! env (B ++ `rec))
  return replaceConst block (.recInfo { rv with type := mapBinderCod sortRedex (rv.numParams + 1) rv.type })

def recTypeDefeqMutualControl : Fixture where
  id := "rectype-defeq-mutual-control"
  summary := "mutual MutA/MutB with Lean's recursors"
  refs := "control for rectype-defeq-mutual: the addresses differ when the forged type is compiled"
  closes := "—"
  lean := .accept
  build := mutAB (ns ++ `RecTypeDefeqMutualControl) false
  subjects := #[ns ++ `RecTypeDefeqMutualControl ++ `MutA, ns ++ `RecTypeDefeqMutualControl ++ `MutB ++ `rec]

def recTypeDefeqMutual : Fixture where
  id := "rectype-defeq-mutual"
  summary := "mutual MutA | a | mk : MutB → MutA, MutB | b | mk : MutA → MutB; MutB.rec's own motive codomain a β-redex"
  refs := "R31 S5 (mutual_rec_motive_redex); R30 G6, C3; E1 item 11"
  closes := "K3 step 3, G6"
  lean := .reject "Invalid recursor"
  build := mutAB (ns ++ `RecTypeDefeqMutual) true
  subjects := #[ns ++ `RecTypeDefeqMutual ++ `MutA, ns ++ `RecTypeDefeqMutual ++ `MutB ++ `rec]

/-! ## Self-referential recursor rules -/

/-- A rule right-hand side `fun x₁ … xₖ => _` (no fields) with body `rec x₁ … xₖ major`. -/
def selfRefRhs (rec : Expr) (k : Nat) (major : Expr) (rhs : Expr) : Expr :=
  let rec go : Nat → Expr → Expr
    | 0, _ => mkAppN rec ((List.range k).reverse.map mkBVar |>.toArray) |>.app major
    | j + 1, .lam n t b bi => .lam n t (go j b) bi
    | _, e => e
  go k rhs

def selfRefRec (rv : RecursorVal) : RecursorVal :=
  let recE := Expr.const rv.name (rv.levelParams.map Level.param)
  let k := rv.numParams + rv.numMotives + rv.numMinors
  { rv with rules := rv.rules.map fun r =>
      if r.nfields == 0 then { r with rhs := selfRefRhs recE k (.const r.ctor []) r.rhs } else r }

def selfRefMutual : Fixture where
  id := "selfref-rules-mutual"
  summary := "mutual MColor | r | b, MOther | o : MColor → MOther; MColor.rec's rules fun … => MColor.rec … MColor.r"
  refs := "R31 S10; R30 G6, C2; E1 item 10"
  closes := "K3 step 3, G6 (the modeled route is deleted at K3 step 6)"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let pre := ns ++ `SelfRefMutual
    let C := pre ++ `MColor
    let O := pre ++ `MOther
    let decl := Declaration.inductDecl [] 0
      [{ name := C, type := type0, ctors := [{ name := C ++ `r, type := .const C [] },
          { name := C ++ `b, type := .const C [] }] },
       { name := O, type := type0, ctors := [{ name := O ++ `o, type := .forallE `c (.const C []) (.const O []) .default }] }] false
    let env ← addTwin env decl
    let block ← blockConsts env C
    let rv ← recOf (← find! env (C ++ `rec))
    return replaceConst block (.recInfo (selfRefRec rv))
  subjects := #[ns ++ `SelfRefMutual ++ `MColor, ns ++ `SelfRefMutual ++ `MColor ++ `rec]

def selfRefNative : Fixture where
  id := "selfref-rules-native"
  summary := "Color | r | b with Color.rec's rules fun … => Color.rec … Color.r"
  refs := "R31 S10; R30 G6, C2; E1 item 10"
  closes := "already rejected by the native route's rule comparison, by reading (NativeInstall.lean)"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let C := ns ++ `SelfRefNative ++ `Color
    let env ← addTwin env (singleInd C [] 0 type0 [(C ++ `r, .const C []), (C ++ `b, .const C [])])
    let block ← blockConsts env C
    let rv ← recOf (← find! env (C ++ `rec))
    return replaceConst block (.recInfo (selfRefRec rv))
  subjects := #[ns ++ `SelfRefNative ++ `Color]

/-! ## The `And`-only η rescue on a proof major -/

def andRescue : Fixture where
  id := "and-rescue"
  summary := "∀ p q (h : p ∧ q), And.rec (motive := fun _ => Nat) (fun _ _ => 1) h = 1 by rfl"
  refs := "R31 S6, item 5 (i) (and_rec_opaque); R30 C17"
  closes := "named in docs/claims.md (K0), or removed"
  lean := .reject "type mismatch"
  build := fun _ => do
    let one := mkRawNatLit 1
    let andE := mkAppN (.const ``And []) #[.bvar 1, .bvar 0]
    -- under p q h: p = bvar 2, q = bvar 1, h = bvar 0
    let recApp := mkAppN (.const ``And.rec [.succ .zero])
      #[.bvar 2, .bvar 1, .lam `t (mkAppN (.const ``And []) #[.bvar 2, .bvar 1]) natE .default,
        .lam `a (.bvar 2) (.lam `b (.bvar 2) one .default) .default, .bvar 0]
    let ty := Expr.forallE `p prop (.forallE `q prop (.forallE `h andE (eq1 natE recApp one) .default) .default) .default
    let val := Expr.lam `p prop (.lam `q prop (.lam `h andE (refl1 natE one) .default) .default) .default
    return #[thm (ns ++ `AndRescue ++ `t) [] ty val]
  subjects := #[ns ++ `AndRescue ++ `t]

/-! ## Level comparison beyond Lean's -/

def levelComplete : Fixture where
  id := "level-complete"
  summary := "def s.{u} : Sort (V+1) := Sort U, U = max (imax (u+1) u) 1, V = max U (u+1)"
  refs := "R31 S7, item 5 (iii) (level_complete_equiv); R30 N1"
  closes := "named in docs/claims.md (K0)"
  lean := .reject "type mismatch"
  build := fun _ => do
    let u1 := Level.succ uP
    let U := Level.max (.imax u1 uP) (.succ .zero)
    let V := Level.max U u1
    return #[defn (ns ++ `LevelComplete ++ `s) [`u] (.sort (.succ V)) (.sort U)]
  subjects := #[ns ++ `LevelComplete ++ `s]

/-! ## `Nat` literals beyond Lean's size bound -/

def natSize : Fixture where
  id := "nat-size"
  summary := "Nat.ble (x^(2^7)) 0 = false by rfl, x = 2^(2^24): a 256 MiB numeral (Lean's bound is 128 MiB unless LEAN_NAT_MAX_SIZE raises it)"
  refs := "R31 S8, item 5 (v)"
  closes := "named in docs/claims.md (K0); the refusal after 0.5"
  lean := .reject "numeral"
  build := fun _ => do
    let x := mkAppN (.const ``Nat.pow []) #[mkRawNatLit 2, mkRawNatLit (2 ^ 24)]
    let sq (e : Expr) := mkAppN (.const ``Nat.mul []) #[e, e]
    let big := (List.range 7).foldl (fun e _ => sq e) x
    let lhs := mkAppN (.const ``Nat.ble []) #[big, mkRawNatLit 0]
    let boolE := Expr.const ``Bool []
    let f := Expr.const ``Bool.false []
    return #[thm (ns ++ `NatSize ++ `t) [] (eq1 boolE lhs f) (refl1 boolE f)]
  subjects := #[ns ++ `NatSize ++ `t]
  ixSkip := some "IxVM-C: a 256 MiB numeral is not run natively; the host kernel is run"

/-! ## Elimination level -/

/-- `inductive Foo (α : Sort u) : Sort u | mk : α → Foo α`, with Lean's recursor or a large one. -/
def fooBlock (pre : Name) (large : Bool) (env : Kernel.Environment) : IO (Array ConstantInfo) := do
  let foo := pre ++ `Foo
  let fooTy := Expr.forallE `α (.sort uP) (.sort uP) .default
  let mkTy := Expr.forallE `α (.sort uP) (.forallE `a (.bvar 0) (.app (.const foo [uP]) (.bvar 1)) .default) .implicit
  let env ← addTwin env (singleInd foo [`u] 1 fooTy [(foo ++ `mk, mkTy)])
  let block ← blockConsts env foo
  if !large then return block
  let rv ← recOf (← find! env (foo ++ `rec))
  -- `Foo.atZero (p : Prop) (x : Foo p) : Bool := Foo.rec.{1,0} (fun _ => Bool) (fun _ => true) x`
  let fooA (α : Expr) (l : Level) := Expr.app (.const foo [l]) α
  let boolE := Expr.const ``Bool []
  let atTy := Expr.forallE `p prop (.forallE `x (fooA (.bvar 0) .zero) boolE .default) .default
  let atVal := Expr.lam `p prop (.lam `x (fooA (.bvar 0) .zero)
    (mkAppN (.const (foo ++ `rec) [.succ .zero, .zero])
      #[.bvar 1, .lam `t (fooA (.bvar 1) .zero) boolE .default,
        .lam `a (.bvar 1) (.const ``Bool.true []) .default, .bvar 0]) .default) .default
  return replaceConst block (.recInfo (largeRec [rv.name] rv)) ++
    #[defn (pre ++ `atZero) [] atTy atVal]

def largeElimSortU : Fixture where
  id := "large-elim-sort-u"
  summary := "Foo (α : Sort u) : Sort u | mk : α → Foo α with a recursor into Sort v, used at u = 0"
  refs := "R31 S9, item 5 (iv); R30 G5, C1; E1 item 9"
  closes := "K3 step 3, G5 (Lean's elimination rule)"
  lean := .reject "incorrect number of universe levels"
  build := fooBlock (ns ++ `LargeElimSortU) true
  subjects := #[ns ++ `LargeElimSortU ++ `Foo, ns ++ `LargeElimSortU ++ `atZero]

def largeElimSortUControl : Fixture where
  id := "large-elim-sort-u-control"
  summary := "Foo (α : Sort u) : Sort u | mk : α → Foo α with Lean's recursor (into Prop)"
  refs := "control for large-elim-sort-u"
  closes := "—"
  lean := .accept
  build := fooBlock (ns ++ `LargeElimSortUControl) false
  subjects := #[ns ++ `LargeElimSortUControl ++ `Foo]

def boolTwin (B : Name) : Declaration :=
  singleInd B [] 0 type0 [(B ++ `t, .const B []), (B ++ `f, .const B [])]

def smallForLarge : Fixture where
  id := "small-for-large"
  summary := "B | t | f with B.rec's motive into Prop (Lean's eliminates into every Sort u)"
  refs := "R30 G5 reverse direction, C12"
  closes := "K3 step 3, G5"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let B := ns ++ `SmallForLarge ++ `B
    let env ← addTwin env (boolTwin B)
    let block ← blockConsts env B
    let rv ← recOf (← find! env (B ++ `rec))
    let toProp : Expr → Expr := fun _ => prop
    return replaceConst block (.recInfo { rv with
      levelParams := []
      type := mapBinderCod toProp rv.numParams rv.type
      rules := rv.rules.map fun r => { r with rhs := mapBinderCod toProp rv.numParams r.rhs } })
  subjects := #[ns ++ `SmallForLarge ++ `B]

/-! ## Recursor record fields -/

def kFlag : Fixture where
  id := "k-flag"
  summary := "B | t | f with B.rec's K flag set"
  refs := "R30 G1, C15"
  closes := "K3 step 3, G1 (every recursor record field pinned)"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let B := ns ++ `KFlag ++ `B
    let env ← addTwin env (boolTwin B)
    let rv ← recOf (← find! env (B ++ `rec))
    return replaceConst (← blockConsts env B) (.recInfo { rv with k := true })
  subjects := #[ns ++ `KFlag ++ `B]

def minorCount : Fixture where
  id := "minor-count"
  summary := "B | t | f with B.rec's minor count 3"
  refs := "R30 G1, C15"
  closes := "K3 step 3, G1"
  lean := .reject "Invalid recursor"
  build := fun env => do
    let B := ns ++ `MinorCount ++ `B
    let env ← addTwin env (boolTwin B)
    let rv ← recOf (← find! env (B ++ `rec))
    return replaceConst (← blockConsts env B) (.recInfo { rv with numMinors := 3 })
  subjects := #[ns ++ `MinorCount ++ `B]

/-! ## Nested occurrences and auxiliary types -/

/-- `T | mk : (fun _ : Type => T) (Option T) → T`: with Lean's recursors (`Option T` is an
auxiliary type, two motives), or with the recursor of `T | mk : T → T` (one motive). -/
def erasedNest (pre : Name) (oneMotive : Bool) (env : Kernel.Environment) : IO (Array ConstantInfo) := do
  let T := pre ++ `T
  let tE := Expr.const T []
  let dom := Expr.app (.lam `x type0 tE .default) (.app (.const ``Option [.zero]) tE)
  if oneMotive then
    let env ← addTwin env (singleInd T [] 0 type0 [(T ++ `mk, .forallE holeName tE tE .default)])
    return (← blockConsts env T).map (mapExprs (setHole dom))
  let env ← addTwin env (singleInd T [] 0 type0 [(T ++ `mk, .forallE `a dom tE .default)])
  blockConsts env T

def erasedNestOneMotive : Fixture where
  id := "erased-nest-one-motive"
  summary := "T | mk : (fun _ : Type => T) (Option T) → T with a one-motive recursor (Lean's has an Option T motive)"
  refs := "R30 G3 and G7, C4 (R28 M3)"
  closes := "K3 step 3, G3 (Lean's auxiliary list) and G7"
  lean := .reject "recursor"
  build := erasedNest (ns ++ `ErasedNestOneMotive) true
  subjects := #[ns ++ `ErasedNestOneMotive ++ `T]

def erasedNestControl : Fixture where
  id := "erased-nest-control"
  summary := "T | mk : (fun _ : Type => T) (Option T) → T with Lean's recursors"
  refs := "control for erased-nest-one-motive"
  closes := "—"
  lean := .accept
  build := erasedNest (ns ++ `ErasedNestControl) false
  subjects := #[ns ++ `ErasedNestControl ++ `T]

def nestAfterDelta : Fixture where
  id := "nest-after-delta"
  summary := "T | mk : FL T → T, FL α := List α, with the recursors of T | mk : List T → T"
  refs := "R30 G3, C5 (corner_nestpos_redex_free)"
  closes := "K3 step 3, G3"
  lean := .reject "non valid occurrence"
  build := fun env => do
    let pre := ns ++ `NestAfterDelta
    let FL := pre ++ `FL
    let flTy := Expr.forallE `α type0 type0 .default
    let flVal := Expr.lam `α type0 (.app (.const ``List [.zero]) (.bvar 0)) .default
    let env ← addTwin env (defnDecl FL [] flTy flVal)
    let T := pre ++ `T
    let tE := Expr.const T []
    let env ← addTwin env (singleInd T [] 0 type0
      [(T ++ `mk, .forallE holeName (.app (.const ``List [.zero]) tE) tE .default)])
    let block := (← blockConsts env T).map (mapExprs (setHole (.app (.const FL []) tE)))
    return #[defn FL [] flTy flVal] ++ block
  subjects := #[ns ++ `NestAfterDelta ++ `T]

/-- `P : Prop | mk : (fun _ : Prop => True) (And P P) → P`: with Lean's recursors (an `And P P`
auxiliary, two motives, so elimination into `Prop` only), or with the large one-motive
recursor of `P : Prop | mk : True → P`. -/
def erasedNestProp (pre : Name) (forged : Bool) (env : Kernel.Environment) : IO (Array ConstantInfo) := do
  let P := pre ++ `P
  let pE := Expr.const P []
  let dom := Expr.app (.lam `x prop (.const ``True []) .default) (mkAppN (.const ``And []) #[pE, pE])
  if forged then
    let env ← addTwin env (singleInd P [] 0 prop [(P ++ `mk, .forallE holeName (.const ``True []) pE .default)])
    return (← blockConsts env P).map (mapExprs (setHole dom))
  let env ← addTwin env (singleInd P [] 0 prop [(P ++ `mk, .forallE `a dom pE .default)])
  blockConsts env P

def erasedNestPropLarge : Fixture where
  id := "erased-nest-prop-large"
  summary := "P : Prop | mk : (fun _ : Prop => True) (And P P) → P with a large one-motive recursor"
  refs := "R30 G5 and G3, C13"
  closes := "K3 step 3, G3 and G5 (k counts the auxiliary types)"
  lean := .reject "recursor"
  build := erasedNestProp (ns ++ `ErasedNestPropLarge) true
  subjects := #[ns ++ `ErasedNestPropLarge ++ `P]

def erasedNestPropControl : Fixture where
  id := "erased-nest-prop-control"
  summary := "P : Prop | mk : (fun _ : Prop => True) (And P P) → P with Lean's recursors"
  refs := "control for erased-nest-prop-large"
  closes := "—"
  lean := .accept
  build := erasedNestProp (ns ++ `ErasedNestPropControl) false
  subjects := #[ns ++ `ErasedNestPropControl ++ `P]

def extraAuxRecursor : Fixture where
  id := "extra-aux-recursor"
  summary := "TL | leaf | node : List TL → List (List TL) → TL with an extra TL.rec_3, a copy of TL.rec_1"
  refs := "R30 G7, C6 (corner_recpos_split_copy); E1 item 11"
  closes := "K3 step 3, G7 (exactly one recursor per class)"
  lean := .reject "No such recursor"
  build := fun env => do
    let TL := ns ++ `ExtraAuxRecursor ++ `TL
    let tE := Expr.const TL []
    let listE (e : Expr) := Expr.app (.const ``List [.zero]) e
    let env ← addTwin env (singleInd TL [] 0 type0
      [(TL ++ `leaf, tE), (TL ++ `node, .forallE `xs (listE tE) (.forallE `ys (listE (listE tE)) tE .default) .default)])
    let block ← blockConsts env TL
    let r1 ← recOf (← find! env ((TL ++ `rec).appendIndexAfter 1))
    return block.push (.recInfo { r1 with name := (TL ++ `rec).appendIndexAfter 3 })
  subjects := #[ns ++ `ExtraAuxRecursor ++ `TL, (ns ++ `ExtraAuxRecursor ++ `TL ++ `rec).appendIndexAfter 3]

/-! ## Blocks that have a set model but that Lean rejects (D16) -/

/-- `Phantom (α : Type) | mk : ((α → Unit) → Nat) → Phantom α` (Lean accepts it) and
`T | mk : Phantom T → T`, whose auxiliary type `Phantom T` has `T` to the left of an arrow.
Lean rejects `T`. `Phantom T` is in bijection with `Nat` for every `T`, so the block has a
model (`T ≅ Nat`). The recursors are Lean's for the same block over `PhantomTwin`, whose
field is `Nat → Nat`. -/
def phantomNest : Fixture where
  id := "phantom-nest"
  summary := "T | mk : Phantom T → T, Phantom α | mk : ((α → Unit) → Nat) → Phantom α: a non-positive auxiliary with a model"
  refs := "D16 section 7, K0 item (b), first example; PLAN W9 IxVM-A K0 additions"
  closes := "K3 step 3 (positivity of the auxiliary types); IxVM-A's port of the same check"
  lean := .reject "non positive occurrence"
  build := fun env => do
    let pre := ns ++ `PhantomNest
    let Ph := pre ++ `Phantom
    let Tw := pre ++ `PhantomTwin
    let unitE := Expr.const ``Unit []
    let phTy := Expr.forallE `α type0 type0 .default
    let phField (α : Expr) := Expr.forallE `g (.forallE `a α unitE .default) natE .default
    let phMk := Expr.forallE `α type0 (.forallE `f (phField (.bvar 0)) (.app (.const Ph []) (.bvar 1)) .default) .implicit
    let env ← addTwin env (singleInd Ph [] 1 phTy [(Ph ++ `mk, phMk)])
    let twMk := Expr.forallE `α type0 (.forallE holeName (.forallE `n natE natE .default)
      (.app (.const Tw []) (.bvar 1)) .default) .implicit
    let env ← addTwin env (singleInd Tw [] 1 phTy [(Tw ++ `mk, twMk)])
    let T := pre ++ `T
    let tE := Expr.const T []
    let env ← addTwin env (singleInd T [] 0 type0 [(T ++ `mk, .forallE `p (.app (.const Tw []) tE) tE .default)])
    let rn (n : Name) : Option Name :=
      if n == Tw then some Ph else if n == Tw ++ `mk then some (Ph ++ `mk) else none
    let fix := fun e => renameConsts rn (fun _ us => us) (setHole (phField tE) e)
    let block := (← blockConsts env T).map fun ci => match mapExprs fix ci with
      | .recInfo rv => .recInfo { rv with rules := rv.rules.map fun r =>
          { r with ctor := (rn r.ctor).getD r.ctor } }
      | ci => ci
    return (← blockConsts env Ph) ++ block
  subjects := #[ns ++ `PhantomNest ++ `T]

/-- `Wrap (α : Prop) : Type | mk : α → Wrap α` (Lean accepts it) and
`P : Prop | mk : Wrap P → P` with large elimination. The auxiliary type `Wrap P` lives in
`Type` while the block is a proposition, so Lean rejects `P`. With `P` a proposition,
`Wrap P` has at most one element, so the block, large eliminator included, has a model. The
recursors are Lean's for the same block over `WrapP (α : Prop) : Prop`, made large. -/
def propNestLarge : Fixture where
  id := "prop-nest-type-aux-large"
  summary := "P : Prop | mk : Wrap P → P, Wrap (α : Prop) : Type, with a large recursor: an auxiliary above the block's universe"
  refs := "D16 section 7, K0 item (b), second example; PLAN W9 IxVM-A K0 additions"
  closes := "K3 step 3 (auxiliary types in the block's universe; G5); IxVM-A's port"
  lean := .reject "universe"
  build := fun env => do
    let pre := ns ++ `PropNestLarge
    let W := pre ++ `Wrap
    let Wp := pre ++ `WrapP
    let wMk (W : Name) := Expr.forallE `α prop (.forallE `val (.bvar 0) (.app (.const W []) (.bvar 1)) .default) .implicit
    let env ← addTwin env (singleInd W [] 1 (.forallE `α prop type0 .default) [(W ++ `mk, wMk W)])
    let env ← addTwin env (singleInd Wp [] 1 (.forallE `α prop prop .default) [(Wp ++ `mk, wMk Wp)])
    let P := pre ++ `P
    let pE := Expr.const P []
    let env ← addTwin env (singleInd P [] 0 prop [(P ++ `mk, .forallE `w (.app (.const Wp []) pE) pE .default)])
    let rn (n : Name) : Option Name :=
      if n == Wp then some W else if n == Wp ++ `mk then some (W ++ `mk) else none
    let block ← blockConsts env P
    let recs := block.filterMap fun | .recInfo rv => some rv.name | _ => none
    let block := block.map fun ci => match mapExprs (renameConsts rn) ci with
      | .recInfo rv => .recInfo (largeRec recs.toList { rv with rules := rv.rules.map fun r =>
          { r with ctor := (rn r.ctor).getD r.ctor } })
      | ci => ci
    return (← blockConsts env W) ++ block
  subjects := #[ns ++ `PropNestLarge ++ `P]

/-! ## The fixtures and Lean's verdict -/

def fixtures : List Fixture := [
  uniformRedexParam, uniformLet, uniformRedexLevel,
  etaIsRecBeta, etaIsRecDelta,
  defheadParams,
  recTypeDefeqNative, recTypeDefeqMutual, recTypeDefeqMutualControl,
  selfRefMutual, selfRefNative,
  andRescue, levelComplete, natSize,
  largeElimSortU, largeElimSortUControl, smallForLarge,
  kFlag, minorCount,
  erasedNestOneMotive, erasedNestControl, nestAfterDelta,
  erasedNestPropLarge, erasedNestPropControl,
  extraAuxRecursor,
  phantomNest, propNestLarge]

/-- Lean's verdict: replay the fixture's constants into `base`. -/
def leanVerdict (base : Kernel.Environment) (cs : Array ConstantInfo) : IO LeanVerdict := do
  let m : Std.HashMap Name ConstantInfo := cs.foldl (fun m ci => m.insert ci.name ci) {}
  try
    let _ ← base.replay m
    return .accept
  catch e =>
    return .reject ((toString e).replace "\n" " ")

def LeanVerdict.matches : LeanVerdict → LeanVerdict → Bool
  | .accept, .accept => true
  | .reject pinned, .reject got => (got.splitOn pinned).length > 1
  | _, _ => false

def LeanVerdict.show : LeanVerdict → String
  | .accept => "accept"
  | .reject m => s!"reject: {(m.take 160).toString}"

def initEnv : IO Kernel.Environment := do
  initSearchPath (← findSysroot)
  return (← importModules #[{ module := `Init }] {}).toKernelEnv

def main : IO UInt32 := do
  let base ← initEnv
  let mut differ := 0
  IO.println "| fixture | Lean v4.34.1 | pinned |"
  IO.println "| --- | --- | --- |"
  for fx in fixtures do
    let v ← try
        pure (some (← leanVerdict base (← fx.build base)))
      catch e => IO.println s!"| {fx.id} | build error: {e} | |"; pure none
    let some v := v | differ := differ + 1; continue
    let ok := fx.lean.matches v
    unless ok do differ := differ + 1
    IO.println s!"| {fx.id} | {v.show} | {if ok then "same" else s!"DIFFERS from {fx.lean.show}"} |"
  IO.println s!"{fixtures.length} fixtures, {differ} differ from the pinned verdict"
  return 0

end Tests.Ix.Kernel.LeanDivergence

def main : IO UInt32 := Tests.Ix.Kernel.LeanDivergence.main
