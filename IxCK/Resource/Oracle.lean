module

public import IxCK.Resource.Read
public import IxCK.Kernel.TypeChecker
public import IxCK.Kernel.Cached.CoreC

/-!
# The checker's class oracle

The checker reads its run program with this oracle: the cached kernel's fueled
annotation, inference and weak-head normalisation (`Ix.Kernel.Cached.coreKnotI`
at the `verified` mode over `Ix.Kernel.mkFEnv env`), asked mode-free questions
only. It answers a class only on a positive answer: `irr` where the kernel
types a term as a type, a type former or a proof, `imm`/`leaf` where it reduces
a type to an immediate or leaf type (`ImmT`, `LeafT`). Anything else is `val`,
the class with the full discipline, so a missing answer makes the checker
stricter, never more lenient. A kernel failure for lack of fuel is a decline
(`decline:`).
-/

@[expose] public section

namespace IxCK.Resource

open Ix.Kernel (Env Key)

/-- The oracle's limits: the kernel's fuel per question, and how deep the class
of a wrapper's field may be followed. -/
structure OracleLimits where
  fuel : Nat := 1 <<< 16
  depth : Nat := 16
  deriving Inhabited

/-- Classify a kernel `.internal` error message: fuel/budget/depth exhaustion
maps to the standard out-of-fuel decline; other internal errors retain `msg`. -/
def internalDeclineMsg (msg : Ix.Kernel.Msg .anon) : String :=
  let s := msg.render toString
  if (s.splitOn "fuel").length > 1 || (s.splitOn "budget").length > 1 ||
     (s.splitOn "depth").length > 1 then
    "decline: the kernel ran out of fuel"
  else
    s!"decline: kernel internal error ({s})"

/-- A kernel answer: `some` on success, `none` on a refusal (no positive
answer), an error for lack of fuel or another internal error. -/
def kernelAnswer {α : Type} (r : Ix.Kernel.CheckM .anon α) : Except String (Option α) :=
  match r with
  | .ok a => .ok (some a)
  | .error (.internal msg) => .error (internalDeclineMsg msg)
  | .error _ => .ok none

/-- The oracle's state monad: threads a cached-kernel `CState` across the
sub-queries of a single classification call (`oTypeClass` / `oNodeClass`) over
a prebuilt `FEnv` hash table. -/
abbrev OracleM := StateT (Ix.Kernel.Cached.CState .anon) (Except String)

/-- Lift a cached-kernel computation into `OracleM`: `some` on success, `none`
on a refusal (preserving the prior cache state), an error on `.internal`
(fuel exhaustion or another internal error). -/
def liftKernel {α : Type} (m : Ix.Kernel.Cached.CheckCM .anon α) : OracleM (Option α) :=
  fun st => match m.run st with
    | .ok (a, st') => .ok (some a, st')
    | .error (.internal msg) => .error (internalDeclineMsg msg)
    | .error _ => .ok (none, st)

/-- Cached weak-head normalisation for the oracle. Already-WHNF constructors
return immediately; all other expressions are annotated before `whnf` so `letE`
nodes are ζ-reduced rather than hitting `whnfCore`'s `.internal` guard on
unannotated `letE`. -/
def oWhnfM (k : Ix.Kernel.Cached.CoreFnsI .anon) (d : Nat) (e : KExpr) :
    OracleM (Option KExpr) :=
  match e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => pure (some e)
  | _ => do
    match ← liftKernel (k.annotate d e) with
    | none => pure none
    | some e' => liftKernel (k.whnf d e')

/-- Cached type inference for the oracle: annotates before `infer`. -/
def oInferM (k : Ix.Kernel.Cached.CoreFnsI .anon) (d : Nat) (e : KExpr) :
    OracleM (Option KExpr) := do
  match ← liftKernel (k.annotate d e) with
  | none => pure none
  | some e' => liftKernel (k.infer d e')

def oWhnf (env : Env .anon) (lim : OracleLimits) (d : Nat) (e : KExpr) : Except String (Option KExpr) :=
  let k := Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel
  (oWhnfM k d e).run' {}

def oInfer (env : Env .anon) (lim : OracleLimits) (d : Nat) (e : KExpr) :
    Except String (Option KExpr) :=
  let k := Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel
  (oInferM k d e).run' {}

/-- Core of `keptFieldsM`: `acc` holds the free variables of the binders
already opened, innermost first, and `t` is the rest of the telescope under
them. Each domain is instantiated once, when its binder is opened, instead of
instantiating the whole rest of the telescope at every binder. -/
def keptFieldsGo (irr : Nat → KExpr → OracleM Bool) (acc : List KExpr) :
    Nat → Nat → KExpr → List Bool → OracleM (Option (List (Nat × KExpr)))
  | 0, _, _, _ => pure none
  | _ + 1, _, _, [] => pure (some [])
  | n + 1, d, t, e :: er => do
    match t with
    | .forallE A B _ => do
      let dom := A.instantiateList acc
      let rest ← keptFieldsGo irr (.fvar d dom :: acc) n (d + 1) B er
      match rest with
      | none => pure none
      | some out => if e || (← irr d dom) then pure (some out) else pure (some ((d, dom) :: out))
    | _ => pure none

/-- The kept fields of a constructor at the type's arguments, opened: each
field's depth and type, by the oracle's classes (monadic over `OracleM`). -/
def keptFieldsM (irr : Nat → KExpr → OracleM Bool) (n d : Nat) (t : KExpr) (er : List Bool) :
    OracleM (Option (List (Nat × KExpr))) :=
  keptFieldsGo irr [] n d t er

/-- The kept fields of a constructor at the type's arguments, opened: each
field's depth and type, by the oracle's classes. -/
def keptFields (env : Env .anon) (lim : OracleLimits) (irr : Nat → KExpr → Except String Bool) :
    Nat → Nat → KExpr → List Bool → Except String (Option (List (Nat × KExpr)))
  | 0, _, _, _ => pure none
  | _ + 1, _, _, [] => pure (some [])
  | n + 1, d, t, e :: er => do
    match t with
    | .forallE A B _ => do
      let rest ← keptFields env lim irr n (d + 1) (B.instantiate1 (.fvar d A)) er
      match rest with
      | none => pure none
      | some out => if e || (← irr d A) then pure (some out) else pure (some ((d, A) :: out))
    | _ => pure none

/-- An inductive instance whose constructors the class oracle is analysing: the
head constant with its levels, and the first `nParams` arguments. -/
abbrev InstKey := KExpr × List KExpr

/-- Core of `oIsIrrM`: `acc` holds the free variables of the binders already
opened, innermost first, and `T` is the rest of the type under them. A
syntactic `∀` is opened without asking the kernel (`oWhnfM` returns it
unchanged, and substituting free variables never makes a `∀` head), so a
telescope costs one instantiation per domain and one for the codomain, instead
of one of the whole rest of the telescope per binder. Each binder spends one
unit of `n`, as when it is reached through `oWhnfM`. -/
def oIsIrrGo (k : Ix.Kernel.Cached.CoreFnsI .anon) (acc : List KExpr) :
    Nat → Nat → KExpr → OracleM Bool
  | 0, _, _ => throw "decline: the class oracle's depth limit"
  | n + 1, d, T =>
    match T with
    | .forallE A B _ => oIsIrrGo k (.fvar d (A.instantiateList acc) :: acc) n (d + 1) B
    | _ => do
      let some W ← oWhnfM k d (T.instantiateList acc) | return false
      match W with
      | .sort _ => return true
      | .forallE A B _ => oIsIrrGo k [.fvar d A] n (d + 1) B
      | _ =>
        let tyOfW ← oInferM k d W
        if let some S := tyOfW then
          let sortOfW ← oWhnfM k d S
          if let some (.sort u) := sortOfW then
            match Ix.Kernel.Level.isEquiv u .zero with
            | some true => return true
            | some false => return false
            | none => throw "decline: the level comparison ran out of fuel"
        return false

/-- Whether terms of type `T` are irrelevant (`Prop`, a sort, or a function type into an
irrelevant codomain), without recursing into inductive constructor analysis (which never
answers `.irr`). Using `oIsIrrM` for `forallE` codomains and constructor-field irrelevance
queries avoids exponential constructor walks on nested multi-field structures while preserving
exact equivalence on `.irr` and full V7/depth-limit behavior on wrapper chains. -/
def oIsIrrM (k : Ix.Kernel.Cached.CoreFnsI .anon) (n d : Nat) (T : KExpr) : OracleM Bool :=
  oIsIrrGo k [] n d T

/-- `keptFieldsM` opening one binder at a time: the whole rest of the telescope
is instantiated at every binder. The specification of `keptFieldsM`, which equals it
(`keptFieldsM_eq_seq`). -/
def keptFieldsSeqM (irr : Nat → KExpr → OracleM Bool) :
    Nat → Nat → KExpr → List Bool → OracleM (Option (List (Nat × KExpr)))
  | 0, _, _, _ => pure none
  | _ + 1, _, _, [] => pure (some [])
  | n + 1, d, t, e :: er => do
    match t with
    | .forallE A B _ => do
      let rest ← keptFieldsSeqM irr n (d + 1) (B.instantiate1 (.fvar d A)) er
      match rest with
      | none => pure none
      | some out => if e || (← irr d A) then pure (some out) else pure (some ((d, A) :: out))
    | _ => pure none

/-- `oIsIrrM` opening one binder at a time: every `∀` goes through `oWhnfM`
and the whole rest of the type is instantiated at every binder. The specification of `oIsIrrM`,
which equals it (`oIsIrrM_eq_seq`). -/
def oIsIrrSeqM (k : Ix.Kernel.Cached.CoreFnsI .anon) :
    Nat → Nat → KExpr → OracleM Bool
  | 0, _, _ => throw "decline: the class oracle's depth limit"
  | n + 1, d, T => do
    let some W ← oWhnfM k d T | return false
    match W with
    | .sort _ => return true
    | .forallE A B _ => oIsIrrSeqM k n (d + 1) (B.instantiate1 (.fvar d A))
    | _ =>
      let tyOfW ← oInferM k d W
      if let some S := tyOfW then
        let sortOfW ← oWhnfM k d S
        if let some (.sort u) := sortOfW then
          match Ix.Kernel.Level.isEquiv u .zero with
          | some true => return true
          | some false => return false
          | none => throw "decline: the level comparison ran out of fuel"
      return false


/-- **The class of the terms of type `T`** over a prebuilt cached kernel knot
`k`, threading `CState` across sub-queries. See `oTypeClass` for the full
specification of the depth limit and V7 path guard. -/
def oTypeClassM (k : Ix.Kernel.Cached.CoreFnsI .anon)
    (sh : Key .anon → Option (List CtorShape)) :
    Nat → List InstKey → Nat → KExpr → OracleM Cls
  | 0, _, _, _ => throw "decline: the class oracle's depth limit"
  | n + 1, path, d, T => do
    let some W ← oWhnfM k d T | return .val
    -- a type, a type former, or a function type: `∀ x : A, B` is `irr` iff its opened codomain
    -- is `irr` (since `∀ x : A, B : Prop` iff `B : Prop`, and a `∀` is never `imm` or `leaf`)
    match W with
    | .sort _ => return .irr
    | .forallE A B _ =>
      if (← oIsIrrM k n (d + 1) (B.instantiate1 (.fvar d A))) then
        return .irr
      else
        return .val
    | _ => pure ()
    -- a proposition; a level comparison out of fuel (`Level.isEquiv` answers `none` past
    -- `Level.defaultFuel`) is a decline, not "not a proposition" (V5: as landed `none` was taken
    -- as false, and a type of a sort that may be `Prop` went on to be classed `val` or by shape)
    let tyOfW ← oInferM k d W
    if let some S := tyOfW then
      let sortOfW ← oWhnfM k d S
      if let some (.sort u) := sortOfW then
        match Ix.Kernel.Level.isEquiv u .zero with
        | some true => return .irr
        | some false => pure ()
        | none => throw "decline: the level comparison ran out of fuel"
    -- an immediate or a leaf
    match W.getAppFn with
    | .const (.role .nat) _ => return natClass
    | .const I _ =>
      let args := W.getAppArgs
      let some cs := sh I | return .val
      -- V7: this instance met again on its own path (a recursive, mutual or nested occurrence)
      let here : InstKey := (W.getAppFn, args.take ((cs.head?.map (·.nParams)).getD 0))
      if path.contains here then return .val
      let path := here :: path
      let irrAt (d' : Nat) (A : KExpr) : OracleM Bool := oIsIrrM k n d' A
      let mut fields : List (List (Nat × KExpr)) := []
      for c in cs do
        let some T' := instParams c.type (args.take c.nParams) | return .val
        let some ks ← keptFieldsM irrAt (c.erased.length + 1) d T' c.erased | return .val
        fields := fields ++ [ks]
      if fields.all (·.isEmpty) then return .imm
      match fields with
      | [[(d', F)]] =>
        let fc ← oTypeClassM k sh n path d' F
        if fc == .leaf then
          -- `BitVec w` at a literal width of at most 64 is an immediate
          if let .const (.role .bitVec) _ := W.getAppFn then
            if let [w] := args then
              let width ← oWhnfM k d w
              if let some (.lit (.natVal k)) := width then
                if k ≤ 64 then return .imm
          return .leaf
        if fc == .imm then return .imm
        return .val
      | _ => return .val
    | _ => return .val

/-- **The class of the terms of type `T`**, by positive answers only. At its
depth limit the oracle declines: as landed it answered `val`, which is not
conservative, since the checker reads a positive class of a part against a
`val` whole (`caseField`: a major of class `val` is a cell) and a k-ary type
former needs depth k + 1 to be found `irr` (finding 4).

`path` holds the inductive instances (`InstKey`) whose constructors the calls
above this one are analysing; the classifier starts it at `[]`. An instance met
again on its own path answers `val` (V7): every recursive inductive meets
itself through a field, and since the depth limit became a decline (repair L)
the oracle declined on every value of such a type. The path is consulted after
the instance's own `irr` tests, so it skips only the constructor analysis, which
never answers `irr`; the key determines that analysis (`instParams`
instantiates only the parameters), so the oracle without the path declined
wherever this answer is given; and `ImmT` and `LeafT` are least fixed points,
so `val` is the class of a cycle of trivial wrappers, while an `irr` test reads
it as "not `irr`", the instance's own verdict. The answer is never returned to
the classifier's caller (the path is empty there), and the oracle keeps no
memo. An instance whose parameters grow without repeating
(`T α | mk (x : T (List α))`) still reaches the depth limit and declines. -/
def oTypeClass (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) (lim : OracleLimits)
    (n : Nat) (path : List InstKey) (d : Nat) (T : KExpr) : Except String Cls :=
  let k := Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel
  (oTypeClassM k sh n path d T).run' {}

/-- The class of a term over a prebuilt cached kernel knot `k`: of its type. -/
def oNodeClassM (k : Ix.Kernel.Cached.CoreFnsI .anon)
    (sh : Key .anon → Option (List CtorShape)) (depth : Nat)
    (d : Nat) (e : KExpr) : OracleM Cls := do
  let some T ← oInferM k d e | return .val
  oTypeClassM k sh depth [] d T

/-- The class of a term: of its type. -/
def oNodeClass (env : Env .anon) (sh : Key .anon → Option (List CtorShape)) (lim : OracleLimits)
    (d : Nat) (e : KExpr) : Except String Cls :=
  let k := Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel
  (oNodeClassM k sh lim.depth d e).run' {}

/-- **The checker's class oracle** over the environment `env`. Builds the hash-indexed
`FEnv` and cached kernel knot once per classifier; each question starts with an
empty V7 path and fresh `CState`. -/
def oracleClassifier (env : Env .anon) (sh : Key .anon → Option (List CtorShape))
    (lim : OracleLimits) : Classifier :=
  let k := Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv env) lim.fuel
  { type := fun d T => (oTypeClassM k sh lim.depth [] d T).run' {}
    node := fun d e => (oNodeClassM k sh lim.depth d e).run' {} }

end IxCK.Resource

end
