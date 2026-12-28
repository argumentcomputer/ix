import IxCCAiur.TypedRep
import Std.Data.HashMap

/-! # Reflexive Equality Checker & `ptrEq` Wrapper Planning Definitions (`IxCCAiur.PtrEqReflectDefs`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.PtrEqReflect

open IxCC.Fir IxCC.Key IxCC.Shape IxCC.Fir.Shape IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.Lower (ctorEntry? ctorNameOf funName)

/-- Componentwise maximum of two `(Nat × Nat)` budget pairs. -/
def mergeBudget (a b : Nat × Nat) : Nat × Nat :=
  (Nat.max a.1 b.1, Nat.max a.2 b.2)

/-- Aggregate `Option (Nat × Nat)` budgets across a list, returning `none` if any element fails. -/
def checkAllBudget {α : Type} (f : α → Option (Nat × Nat)) : List α → Option (Nat × Nat)
  | [] => some (0, 0)
  | x :: rest =>
    match f x, checkAllBudget f rest with
    | some b1, some b2 => some (mergeBudget b1 b2)
    | _, _ => none


/-! ## 2. Candidate & Wrapper Specifications -/

/-- A candidate reflexive-equality function `(fid, trueCtor, sccRank)`.
`sccRank` orders call-graph SCCs so callees in earlier SCCs have strictly smaller
`sccRank` (permitting arbitrary argument depth), while same-SCC / recursive calls
require strictly smaller `valDepth`. -/
structure PtrEqCand where
  fid : FunId
  trueCtor : CtorKey
  sccRank : Nat := 0
  prefixLen : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Certified wrapper split specification for a pointer-boxed equality function. -/
structure PtrEqWrapSpec where
  fid : FunId
  dataId : Nat
  retEnumId : IxCC.Src.CId
  trueCtor : CtorKey
  trueIdx : Nat
  trueNm : String
  prefixLen : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Bundle of certified candidate list and wrapper specs for `TypedLower`/`BigNatLower`. -/
structure PtrEqPlan where
  cands : List PtrEqCand := []
  wraps : List PtrEqWrapSpec := []
  deriving Repr, Inhabited

/-- Name of the slow-path body when `funName fid` is split behind a `ptrEq` wrapper. -/
def slowFunName (fid : FunId) : String :=
  String.ofList ('f' :: Lower.natDigits fid ++ ['_', 's', 'l', 'o', 'w'])

/-- Find the arm body matching constructor key `k` in `alts` with fallback `d`. -/
def findAlt (alts : List Alt) (d : Option Code) (k : CtorKey) : Option Code :=
  match alts with
  | [] => d
  | .mk k' b :: rest => if k' == k then some b else findAlt rest d k


/-- Whether `c` evaluates immediately (at any clock) to a 0-ary constructor with key `tc`. -/
def checkConstCtorCode (tc : CtorKey) : Code → Bool
  | .bind z (.ctor ci []) (.ret (.var z')) => z == z' && ci.key == tc && ci.arity == 0
  | _ => false


/-- List of all constructor keys allowed by a shape (`.data d` or `.enum ind`). -/
def shapeCtorKeys? (cert : ShapeCert) : Shape → Option (List CtorKey)
  | .data d => (cert.data? d).map fun D => D.ctors.map Prod.fst
  | .enum ind => cert.enum? ind
  | _ => none


/-- Whether `(x, c, i)` is guaranteed to succeed as a projection on any shape-valid value
given bound variables `bound` and known-constructor facts `kc`. When `allowNatRec = false`,
`Nat.succ` peeling on `.nat`/`.natLt _`/`.word _` is rejected so every accepted projection
strictly decreases `ctorDepth`. -/
def projInBoundsCoreAux (allowNatRec : Bool) (P : Program) (cert : ShapeCert) (fsh : FunShapes)
    (bound : List Var) (kc : List (Var × CtorKey)) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  if !bound.contains x then false
  else
    match fsh.var x with
    | .data dx =>
      match cert.data? dx with
      | some D =>
        match D.ctors.find? (·.1 == c) with
        | some (_, fl) =>
          i < fl.length &&
          (kc.any (fun p => p.1 == x && p.2 == c) || D.ctors.length == 1)
        | none => false
      | none => false
    | .natLt _ | .nat | .word _ =>
      allowNatRec &&
      kc.any (fun p => p.1 == x && p.2 == c) &&
      P.known.natSucc == some c && P.known.natZero != some c && i == 0
    | _ => false

/-- Whether `(x, c, i)` is guaranteed to succeed as a projection on any shape-valid value
given bound variables `bound` and known-constructor facts `kc`. -/
def projInBoundsCore (P : Program) (cert : ShapeCert) (fsh : FunShapes)
    (bound : List Var) (kc : List (Var × CtorKey)) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  projInBoundsCoreAux true P cert fsh bound kc x c i


/-- Non-recursive join-point snapshots for `checkPureUnaryCode`. -/
abbrev UnaryJpEnv := List (JoinId × List Var × Code × List Var × List (Var × CtorKey))

def lookupUnaryJp (j : JoinId) :
    UnaryJpEnv → Option ((List Var × Code × List Var × List (Var × CtorKey)) × UnaryJpEnv)
  | [] => none
  | (j', ps, b, bnd, kc) :: rest =>
    if j' == j then some ((ps, b, bnd, kc), rest) else lookupUnaryJp j rest

def argBoundList (bnd : List Var) : Arg → Bool
  | .var u => bnd.contains u
  | .lit _ | .erased => true

/-- Whether `σ` guarantees every `ValOk` value is `.lit (.nat n)` with `n < w.size`. -/
def isWordBoundShape (w : IxCC.Src.Width) : Shape → Bool
  | .word w' => decide (w'.size ≤ w.size)
  | .natLt b => decide (b ≤ w.size)
  | _ => false


/-- Fuel-bounded total checker for deterministic unary helpers preserving `FirValKeyEq`,
returning `some (maxCallClock, maxCtorDepthGain)` when accepted and `none` otherwise. -/
def checkPureUnaryStats (P : Program) (cert : ShapeCert) (fsh : FunShapes) :
    Nat → UnaryJpEnv → List Var → List (Var × CtorKey) → Code → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, ujps, bnd, kc, c =>
    match c with
    | .ret a => if argBoundList bnd a then some (0, 0) else none
    | .bind z (.arg a) k =>
      if argBoundList bnd a then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.ctor ci as) k =>
      if as.length == ci.arity && as.all (argBoundList bnd) then
        (checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z))
          ((z, ci.key) :: kc.filter (·.1 != z)) k).map fun (clk, gain) => (clk, gain + 1)
      else none
    | .bind z (.proj x ck i) k =>
      if projInBoundsCore P cert fsh bnd kc x ck i then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.prim (.word w .toNat) [.var u]) k =>
      if bnd.contains u && isWordBoundShape w (fsh.var u) then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.call h [.var x]) k =>
      if bnd.contains x then
        match P.fun? h with
        | some hfd =>
          match hfd.params with
          | [(hp, _)] =>
            match checkPureUnaryStats P cert (cert.fn h) fuel [] [hp] [] hfd.body,
                  checkPureUnaryStats P cert fsh fuel ujps
                    (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k with
            | some (clkH, gainH), some (clkK, gainK) =>
              some (Nat.max (clkH + 1) clkK, gainH + gainK)
            | _, _ => none
          | _ => none
        | none => none
      else none
    | .tcall h [.var x] =>
      if bnd.contains x then
        match P.fun? h with
        | some hfd =>
          match hfd.params with
          | [(hp, _)] =>
            (checkPureUnaryStats P cert (cert.fn h) fuel [] [hp] [] hfd.body).map
              fun (clkH, gainH) => (clkH + 1, gainH)
          | _ => none
        | none => none
      else none
    | .jp j ps isRec b k =>
      if isRec then none
      else checkPureUnaryStats P cert fsh fuel ((j, ps, b, bnd, kc) :: ujps) bnd kc k
    | .jmp j as =>
      match lookupUnaryJp j ujps with
      | some ((ps, b, bnd0, kc0), rest) =>
        if ps.length == as.length && ps.Nodup && as.all (argBoundList bnd) then
          let bnd' := ps ++ bnd0.filter (fun v => !ps.contains v)
          let kc' := kc0.filter (fun p => !ps.contains p.1)
          checkPureUnaryStats P cert fsh fuel rest bnd' kc' b
        else none
      | none => none
    | .case x alts d =>
      if !bnd.contains x then none
      else
        match kc.find? (fun p => p.1 == x) with
        | some (_, ck) =>
          match findAlt alts d ck with
          | some arm => checkPureUnaryStats P cert fsh fuel ujps bnd kc arm
          | none => none
        | none =>
          match shapeCtorKeys? cert (fsh.var x) with
          | some ks =>
            checkAllBudget (fun ck =>
              match findAlt alts d ck with
              | some arm => checkPureUnaryStats P cert fsh fuel ujps bnd ((x, ck) :: kc) arm
              | none => none) ks
          | none => none
    | _ => none

/-- Fuel-bounded total checker for deterministic unary helpers preserving `FirValKeyEq`
(covers `ctorIdx`, `Role.toIdx`, `derivedTag`, `derivedArg`, `PropWhen.toList?`,
`PropWhen.toList`, 1-ctor projection wrappers, and compiler-generated wildcard join points). -/
def checkPureUnaryCode (P : Program) (cert : ShapeCert) (fsh : FunShapes)
    (fuel : Nat) (ujps : UnaryJpEnv) (bnd : List Var) (kc : List (Var × CtorKey)) (c : Code) : Bool :=
  (checkPureUnaryStats P cert fsh fuel ujps bnd kc c).isSome

/-- Check whether `g` is a 1-arg total deterministic helper preserving `FirValKeyEq`,
returning `some (maxCallClock, maxCtorDepthGain)` when certified. -/
def checkPureUnaryFunStats (P : Program) (cert : ShapeCert) (g : FunId) : Option (Nat × Nat) :=
  match P.fun? g with
  | some fd =>
    match fd.params with
    | [(p, _)] =>
      (checkPureUnaryStats P cert (cert.fn g) (fd.body.size + 32) [] [p] [] fd.body).map
        fun (clk, gain) => (clk + 1, gain)
    | _ => none
  | none => none

/-- Whether `g` is a 1-arg total deterministic helper preserving `FirValKeyEq`. -/
def checkPureUnaryFun (P : Program) (cert : ShapeCert) (g : FunId) : Bool :=
  (checkPureUnaryFunStats P cert g).isSome


private def isRetVar (p : Var) : Code → Bool
  | .ret (.var r) => r == p
  | _ => false


/-- Whether `g` is a 1-arg converter (e.g. `decide`) mapping `inTrue` to `outTrue`. -/
def checkDecideFun (P : Program) (g : FunId) (inTrue outTrue : CtorKey) : Bool :=
  match P.fun? g with
  | some fd =>
    match fd.params, fd.body with
    | [(p, _)], .case x alts d =>
      x == p &&
      match findAlt alts d inTrue with
      | some b => checkConstCtorCode outTrue b || (inTrue == outTrue && isRetVar p b)
      | none => false
    | _, _ => false
  | none => false


/-- Whether `g` is a 2-arg conjunction (`Bool.and`) returning `bt` when both arguments are `bt`. -/
def checkBoolAndFun (P : Program) (g : FunId) (bt : CtorKey) : Bool :=
  match P.fun? g with
  | some fd =>
    match fd.params, fd.body with
    | [(p1, _), (p2, _)], .case x alts d =>
      p1 != p2 && x == p1 &&
      match findAlt alts d bt with
      | some (.ret (.var r)) => r == p2 || r == p1
      | some (.case y alts2 d2) =>
        y == p2 &&
        match findAlt alts2 d2 bt with
        | some b2 => checkConstCtorCode bt b2 || isRetVar p2 b2 || isRetVar p1 b2
        | none => false
      | some b => checkConstCtorCode bt b
      | none => false
    | _, _ => false
  | none => false


/-! ## 4. Abstract Reflexivity Interpreter (`SymVal`, `ReflEnv` & `checkReflCode`) -/

/-- Depth-bounded symbolic value expression over in-scope variables, literals,
constructor applications, and projections (enables reflexivity across inlined
unary helpers and non-recursive join points such as `derivedTag`, `derivedArg`,
and `PropWhen.toList?`). -/
inductive SymVal where
  | var (v : Var)
  | lit (l : IxCC.Lam.Lit)
  | erased
  | proj (base : SymVal) (c : CtorKey) (i : Nat)
  | ctor (k : CtorKey) (fs : List SymVal)
  deriving Inhabited

mutual

def SymVal.depth : SymVal → Nat
  | .var _ | .lit _ | .erased => 0
  | .proj b _ _ => 1 + b.depth
  | .ctor _ fs => 1 + SymVal.depthList fs

def SymVal.depthList : List SymVal → Nat
  | [] => 0
  | s :: rest => max s.depth (SymVal.depthList rest)

end

mutual

def SymVal.usesOnly (keep : Var → Bool) : SymVal → Bool
  | .var v => keep v
  | .lit _ | .erased => true
  | .proj b _ _ => b.usesOnly keep
  | .ctor _ fs => SymVal.usesOnlyList keep fs

def SymVal.usesOnlyList (keep : Var → Bool) : List SymVal → Bool
  | [] => true
  | s :: rest => s.usesOnly keep && SymVal.usesOnlyList keep rest

end

/-- Base variable-pair equivalence check using only `bound` and `eqPairs`. -/
def isBaseEqPair (bound : List Var) (eqPairs : List (Var × Var)) (x y : Var) : Bool :=
  (x == y && bound.contains x) ||
  eqPairs.any fun p => (p.1 == x && p.2 == y) || (p.1 == y && p.2 == x)

mutual

def SymVal.equiv (bound : List Var) (eqPairs : List (Var × Var)) : SymVal → SymVal → Bool
  | .var x, .var y => isBaseEqPair bound eqPairs x y
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .erased, .erased => true
  | .proj b₁ c₁ i₁, .proj b₂ c₂ i₂ =>
    c₁ == c₂ && i₁ == i₂ && SymVal.equiv bound eqPairs b₁ b₂
  | .ctor k₁ fs₁, .ctor k₂ fs₂ =>
    k₁ == k₂ && SymVal.equivList bound eqPairs fs₁ fs₂
  | _, _ => false

def SymVal.equivList (bound : List Var) (eqPairs : List (Var × Var)) :
    List SymVal → List SymVal → Bool
  | [], [] => true
  | s₁ :: r₁, s₂ :: r₂ =>
    SymVal.equiv bound eqPairs s₁ s₂ && SymVal.equivList bound eqPairs r₁ r₂
  | _, _ => false

end

/-- Abstract facts tracked along the diagonal path (`FirValKeyEq v_a v_b`). -/
structure ReflEnv where
  bound : List Var := []
  eqPairs : List (Var × Var) := []
  leRoot : List Var := []
  ltRoot : List Var := []
  knownCtor : List (Var × CtorKey) := []
  projs : List (Var × Var × CtorKey × Nat) := []
  ctorConst : List (Var × CtorKey) := []
  pureCalls : List (Var × FunId × Var) := []
  syms : List (Var × SymVal) := []
  natVars : List Var := []
  depthOffsets : List (Var × Nat) := []
  deriving Inhabited

/-- Invalidate every fact mentioning `z` (for binding/rebinding `z`). -/
def ReflEnv.killVar (env : ReflEnv) (z : Var) : ReflEnv where
  bound := env.bound.filter (· != z)
  eqPairs := env.eqPairs.filter fun p => p.1 != z && p.2 != z
  leRoot := env.leRoot.filter (· != z)
  ltRoot := env.ltRoot.filter (· != z)
  knownCtor := env.knownCtor.filter fun p => p.1 != z
  projs := env.projs.filter fun p => p.1 != z && p.2.1 != z
  ctorConst := env.ctorConst.filter fun p => p.1 != z
  pureCalls := env.pureCalls.filter fun p => p.1 != z && p.2.2 != z
  syms := env.syms.filter fun p => p.1 != z && p.2.usesOnly (· != z)
  natVars := env.natVars.filter (· != z)
  depthOffsets := env.depthOffsets.filter fun p => p.1 != z

def ReflEnv.findDepthOffset? (env : ReflEnv) (x : Var) : Option Nat :=
  (env.depthOffsets.find? fun p => p.1 == x).map Prod.snd

def ReflEnv.argDepthOffset? (env : ReflEnv) : Arg → Option Nat
  | .var u => env.findDepthOffset? u
  | .lit _ | .erased => some 0

def ReflEnv.pairDepthOffset? (env : ReflEnv) (x y : Var) : Option Nat :=
  match env.findDepthOffset? x, env.findDepthOffset? y with
  | some dx, some dy => some (Nat.min dx dy)
  | some dx, none => some dx
  | none, some dy => some dy
  | none, none => none

def listMaxOpt : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some d :: rest => (listMaxOpt rest).map (Nat.max d)

def ReflEnv.findSym? (env : ReflEnv) (x : Var) : Option SymVal :=
  (env.syms.find? fun p => p.1 == x).map Prod.snd

def ReflEnv.symOf (env : ReflEnv) (x : Var) : SymVal :=
  (env.findSym? x).getD (.var x)

def ReflEnv.argSym (env : ReflEnv) : Arg → SymVal
  | .var u => env.symOf u
  | .lit l => .lit l
  | .erased => .erased

def ReflEnv.isEqPair (env : ReflEnv) (x y : Var) : Bool :=
  isBaseEqPair env.bound env.eqPairs x y ||
  (env.bound.contains x && env.bound.contains y &&
    SymVal.equiv env.bound env.eqPairs (env.symOf x) (env.symOf y))

def ReflEnv.findCtorConst? (env : ReflEnv) (x : Var) : Option CtorKey :=
  match (env.ctorConst.find? fun p => p.1 == x).map Prod.snd with
  | some k => some k
  | none =>
    match env.findSym? x with
    | some (.ctor k []) => some k
    | _ => none

def ReflEnv.findEqKnownCtor? (env : ReflEnv) (x : Var) : Option CtorKey :=
  match (env.knownCtor.find? fun p => env.isEqPair x p.1).map Prod.snd with
  | some k => some k
  | none =>
    match env.findSym? x with
    | some (.ctor k _) => some k
    | _ => none

def isEnumShape : Shape → Bool
  | .enum _ => true
  | _ => false

/-- Find a known 0-ary constructor key for `x`, either directly from `ctorConst` or
via `findEqKnownCtor?` when `x` has an `.enum` (0-ary) shape (supporting `boolEqFO`). -/
def ReflEnv.findKnownCtorConst? (fsh : FunShapes) (env : ReflEnv) (x : Var) : Option CtorKey :=
  match env.findCtorConst? x with
  | some tc => some tc
  | none =>
    if isEnumShape (fsh.var x) then env.findEqKnownCtor? x
    else none

/-- Whether `(x, c, i)` is guaranteed to succeed as a projection on any shape-valid value,
parameterized by `allowNatRec`. -/
def projInBoundsAux (allowNatRec : Bool) (P : Program) (cert : ShapeCert) (fsh : FunShapes)
    (env : ReflEnv) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  projInBoundsCoreAux allowNatRec P cert fsh env.bound env.knownCtor x c i

/-- Whether `(x, c, i)` is guaranteed to succeed as a projection on any shape-valid value. -/
def projInBounds (P : Program) (cert : ShapeCert) (fsh : FunShapes) (env : ReflEnv)
    (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  projInBoundsAux true P cert fsh env x c i

/-- Whether `σ` guarantees every `ValOk` value is a `.lit (.nat n)`. -/
def isNatValShape : Shape → Bool
  | .nat | .natLt _ | .word _ => true
  | _ => false

/-- Whether `x` is guaranteed to hold a `.lit (.nat n)` value (by shape or diagonal path facts). -/
def ReflEnv.isKnownNat (fsh : FunShapes) (env : ReflEnv) (x : Var) : Bool :=
  isNatValShape (fsh.var x) || env.natVars.contains x

/-- Whether projecting `(x, c, i)` yields a guaranteed `Nat`-valued shape in `cert`. -/
def isProjNatVal (P : Program) (cert : ShapeCert) (fsh : FunShapes)
    (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  match Fir.Shape.projShape P cert fsh x c i with
  | some σ => isNatValShape σ
  | none => false

/-- Check whether two `Arg`s to a reflexive `Nat` comparison (`natBeq`/`natBle`) are
guaranteed to evaluate to the same `.lit (.nat n)` literal on the diagonal. -/
def checkReflNatArgPair (fsh : FunShapes) (env : ReflEnv) : Arg → Arg → Bool
  | .var x, .var y =>
    env.isEqPair x y && (env.isKnownNat fsh x || env.isKnownNat fsh y)
  | .lit (.nat n1), .lit (.nat n2) => n1 == n2
  | .var x, .lit (.nat n) =>
    match env.findSym? x with
    | some (.lit (.nat m)) => m == n
    | _ => false
  | .lit (.nat n), .var x =>
    match env.findSym? x with
    | some (.lit (.nat m)) => m == n
    | _ => false
  | _, _ => false

/-- Check if an `Arg` is guaranteed to evaluate in `env`. -/
def argBound (env : ReflEnv) : Arg → Bool
  | .var u => env.bound.contains u
  | .lit _ | .erased => true

/-- Compute the symbolic value of `z := ctor k as` (depth-capped, never referencing `z`). -/
def ctorSym? (env : ReflEnv) (z : Var) (k : CtorKey) (as : List Arg) : Option SymVal :=
  let sfs := as.map env.argSym
  if sfs.all (fun s => decide (s.depth < 7) && s.usesOnly (· != z)) then
    some (.ctor k sfs)
  else none

/-- Compute the symbolic value of `z := proj x c i` (beta-reducing `proj (ctor c fs) c i`
and depth-capping, never referencing `z`). -/
def projSym? (env : ReflEnv) (z x : Var) (c : CtorKey) (i : Nat) : Option SymVal :=
  let sx := env.symOf x
  match sx with
  | .ctor c' fs =>
    if c' == c then
      match fs[i]? with
      | some fi => if fi.usesOnly (· != z) then some fi else none
      | none => none
    else none
  | _ =>
    if decide (sx.depth < 7) && sx.usesOnly (· != z) then some (.proj sx c i) else none

/-- Check whether `g(x)` is a 1-arg converter (`decide` / `Bool.not`) mapping `x`'s known
nullary constructor to `retTrue` or `P.known.boolTrue`. -/
def findDecideOut? (P : Program) (fsh : FunShapes) (retTrue : CtorKey) (g : FunId)
    (env : ReflEnv) (x : Var) : Option CtorKey :=
  match env.findKnownCtorConst? fsh x with
  | some tcx =>
    if checkDecideFun P g tcx retTrue then some retTrue
    else match P.known.boolTrue with
      | some bt => if checkDecideFun P g tcx bt then some bt else none
      | none => none
  | none => none

/-- Parameterized candidate call check: returns `some (cand.trueCtor, oGain)` where `oGain` is
`some δ` on a lower-SCC call (`cand.sccRank < myRank`) and `none` on a same-SCC call.
When `allowNatRec = false`, lower-SCC calls require a tracked `pairDepthOffset?` so the
callee argument's `ctorDepth` is statically bounded relative to the caller's input. -/
def checkCandCallArgsAux (allowNatRec : Bool) (cands : List PtrEqCand) (myRank : Nat)
    (env : ReflEnv) (g : FunId) (as : List Arg) : Option (CtorKey × Option Nat) :=
  match cands.find? (fun c => c.fid == g) with
  | none => none
  | some cand =>
    if as.length == cand.prefixLen + 2 then
      let pfx := as.take cand.prefixLen
      match as.drop cand.prefixLen with
      | [.var x, .var y] =>
        if pfx.all (argBound env) && env.isEqPair x y then
          if cand.sccRank < myRank then
            if allowNatRec then some (cand.trueCtor, some (env.pairDepthOffset? x y |>.getD 0))
            else
              match env.pairDepthOffset? x y with
              | some δ => some (cand.trueCtor, some δ)
              | none => none
          else if cand.sccRank == myRank && (env.ltRoot.contains x || env.ltRoot.contains y) then
            some (cand.trueCtor, none)
          else none
        else none
      | _ => none
    else none

/-- Check a call `g(as)` against `cands`: returns `some cand.trueCtor` iff `g` is in
`cands`, `as = pfx ++ [.var x, .var y]` with `pfx.length = cand.prefixLen`, all `pfx`
arguments are bound in `env`, `(x, y)` is an `eqPair`, and lexicographic termination
holds (`cand.sccRank < myRank ∨ (cand.sccRank = myRank ∧ (x ∈ ltRoot ∨ y ∈ ltRoot))`). -/
def checkCandCallArgs (cands : List PtrEqCand) (myRank : Nat) (env : ReflEnv)
    (g : FunId) (as : List Arg) : Option CtorKey :=
  (checkCandCallArgsAux true cands myRank env g as).map Prod.fst

/-- Update `env` when binding `z` to an alias of `u` (either `.arg (.var u)` or
`.prim (.word w .toNat) [.var u]` on a word-bounded variable). -/
def bindAliasEnv (env : ReflEnv) (z u : Var) (isNat : Bool := false) : ReflEnv :=
  let env0 := env.killVar z
  let extraEq :=
    (if u != z then [(z, u)] else []) ++
    env0.eqPairs.filterMap fun p =>
      if p.1 == u then some (z, p.2)
      else if p.2 == u then some (p.1, z)
      else none
  let su := env.symOf u
  let depthOffs' :=
    if isNat then (z, 0) :: env0.depthOffsets
    else match env.findDepthOffset? u with
      | some d => (z, d) :: env0.depthOffsets
      | none => env0.depthOffsets
  { env0 with
    bound := z :: env0.bound
    eqPairs := extraEq ++ env0.eqPairs
    leRoot := if env.leRoot.contains u then z :: env0.leRoot else env0.leRoot
    ltRoot := if env.ltRoot.contains u then z :: env0.ltRoot else env0.ltRoot
    knownCtor :=
      (env.knownCtor.filterMap fun p => if p.1 == u then some (z, p.2) else none) ++ env0.knownCtor
    ctorConst :=
      (env.ctorConst.filterMap fun p => if p.1 == u then some (z, p.2) else none) ++ env0.ctorConst
    syms := if su.usesOnly (· != z) then (z, su) :: env0.syms else env0.syms
    natVars := if isNat || env.natVars.contains u then z :: env0.natVars else env0.natVars
    depthOffsets := depthOffs' }

/-- Non-recursive join point snapshots in scope: `(j, params, body, env_at_jp, shadowed)`. -/
abbrev JpEnv := List (JoinId × List Var × Code × ReflEnv × List Var)

/-- Record that variable `z` has been bound/shadowed since every active join snapshot. -/
def shadowJp (z : Var) (jps : JpEnv) : JpEnv :=
  jps.map fun (j, ps, b, e, sh) => (j, ps, b, e, z :: sh)

/-- Record a list of newly bound parameters as shadowed across active join snapshots. -/
def shadowJpList (ps : List Var) (jps : JpEnv) : JpEnv :=
  ps.foldl (fun acc p => shadowJp p acc) jps

/-- Look up a non-recursive join point `j` and the tail below it in `jps`. -/
def lookupJpEnv (j : JoinId) :
    JpEnv → Option ((List Var × Code × ReflEnv × List Var) × JpEnv)
  | [] => none
  | (j', ps, b, env0, sh) :: rest =>
    if j' == j then some ((ps, b, env0, sh), rest) else lookupJpEnv j rest

/-- Predicate selecting outer `env0` variables preserved identically at a `jmp` site. -/
def jpKeepOuter (env0 : ReflEnv) (shadowed ps : List Var) (v : Var) : Bool :=
  env0.bound.contains v && !shadowed.contains v && !ps.contains v

/-- Propagate facts from actual arguments `as` (evaluated in `callerEnv`) and unshadowed
outer facts learned since `jp` to formal join parameters `ps` over snapshot `env0`. -/
def bindJpArgs (fsh : FunShapes) (callerEnv : ReflEnv) (ps : List Var) (as : List Arg)
    (env0 : ReflEnv) (shadowed : List Var) : ReflEnv :=
  let env1 := ps.foldl ReflEnv.killVar env0
  let pvs := ps.zip as
  let keepOuter := jpKeepOuter env0 shadowed ps
  let newBound := ps ++ env1.bound
  let newLt :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u => if callerEnv.ltRoot.contains u then some p else none
      | _ => none) ++ env1.ltRoot
  let newLe :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u => if callerEnv.leRoot.contains u then some p else none
      | _ => none) ++ env1.leRoot
  let newCtorConst :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u => (callerEnv.findKnownCtorConst? fsh u).map (p, ·)
      | _ => none) ++
    (callerEnv.ctorConst.filter fun q => keepOuter q.1) ++
    env1.ctorConst
  let newKnownCtor :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u =>
        ((callerEnv.knownCtor.find? fun q => q.1 == u).map fun q => (p, q.2))
      | _ => none) ++
    (callerEnv.knownCtor.filter fun q => keepOuter q.1) ++
    env1.knownCtor
  let newEq :=
    (pvs.flatMap fun (p1, a1) =>
      pvs.filterMap fun (p2, a2) =>
        match a1, a2 with
        | .var u1, .var u2 =>
          if p1 != p2 && callerEnv.isEqPair u1 u2 then some (p1, p2) else none
        | _, _ => none) ++
    (pvs.flatMap fun (p, a) =>
      match a with
      | .var u =>
        (env0.bound.filter keepOuter).filterMap fun v =>
          if callerEnv.isEqPair u v then some (p, v) else none
      | _ => []) ++
    (callerEnv.eqPairs.filter fun q => keepOuter q.1 && keepOuter q.2) ++
    env1.eqPairs
  let newSyms :=
    (pvs.filterMap fun (p, a) =>
      let s := callerEnv.argSym a
      if s.usesOnly keepOuter then some (p, s) else none) ++
    (callerEnv.syms.filter fun q => keepOuter q.1 && q.2.usesOnly keepOuter) ++
    env1.syms
  let newNatVars :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .lit (.nat _) => some p
      | .var u =>
        if callerEnv.natVars.contains u ||
            (callerEnv.bound.contains u && isNatValShape (fsh.var u)) then
          some p
        else none
      | _ => none) ++
    (callerEnv.natVars.filter keepOuter) ++
    env1.natVars
  let newDepthOffsets :=
    (pvs.filterMap fun (p, a) =>
      (callerEnv.argDepthOffset? a).map (p, ·)) ++
    (callerEnv.depthOffsets.filter fun q => keepOuter q.1) ++
    env1.depthOffsets
  { env1 with
    bound := newBound
    eqPairs := newEq
    leRoot := newLe
    ltRoot := newLt
    knownCtor := newKnownCtor
    ctorConst := newCtorConst
    syms := newSyms
    natVars := newNatVars
    depthOffsets := newDepthOffsets }

/-- Parameterized fuel-bounded total symbolic reflexivity checker for FIR `Code`.
Returns `some (maxLowerGain, maxLeafClock)` when accepted and `none` otherwise:
- `maxLowerGain` bounds the constructor-depth offset `δ` of every lower-SCC call argument;
- `maxLeafClock` bounds the Fir clock of every non-candidate leaf call (`decide`, `Bool.and`,
  `pureUnary`).
When `allowNatRec = false`, `Nat.zero`/`Nat.succ` case-peeling and `Nat.succ` projections are
rejected and lower-SCC calls must carry a tracked `depthOffsets` bound. -/
def checkReflCodeAux (allowNatRec : Bool) (P : Program) (cert : ShapeCert)
    (cands : List PtrEqCand) (myRank : Nat) (fsh : FunShapes) (retTrue : CtorKey) :
    Nat → JpEnv → ReflEnv → Code → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, jps, env, c =>
    match c with
    | .ret (.var z) => if env.findKnownCtorConst? fsh z == some retTrue then some (0, 0) else none
    | .ret _ => none
    | .trap => none
    | .tcall g as =>
      match checkCandCallArgsAux allowNatRec cands myRank env g as with
      | some (tc, oGain) => if tc == retTrue then some (oGain.getD 0, 0) else none
      | none =>
        match as with
        | [.var x, .var y] =>
          match env.findKnownCtorConst? fsh x, env.findKnownCtorConst? fsh y with
          | some tcx, some tcy =>
            if tcx == retTrue && tcy == retTrue && checkBoolAndFun P g retTrue then some (0, 1)
            else none
          | _, _ => none
        | [.var x] =>
          match env.findKnownCtorConst? fsh x with
          | some tcx => if checkDecideFun P g tcx retTrue then some (0, 1) else none
          | none => none
        | _ => none
    | .jp j ps isRec b k =>
      if isRec then none
      else checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel
        ((j, ps, b, env, []) :: jps) env k
    | .jmp j as =>
      match lookupJpEnv j jps with
      | some ((ps, b, env0, sh), rest) =>
        if ps.length == as.length && ps.Nodup && as.all (argBound env) then
          let env' := bindJpArgs fsh env ps as env0 sh
          checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel
            (shadowJpList ps rest) env' b
        else none
      | none => none
    | .case x alts d =>
      match env.findKnownCtorConst? fsh x with
      | some tc =>
        match findAlt alts d tc with
        | some arm => checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps env arm
        | none => none
      | none =>
        match env.findEqKnownCtor? x with
        | some k =>
          match findAlt alts d k with
          | some arm =>
            let env' := { env with knownCtor := (x, k) :: env.knownCtor }
            checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps env' arm
          | none => none
        | none =>
          if !env.bound.contains x then none
          else
            match shapeCtorKeys? cert (fsh.var x) with
            | some ks =>
              checkAllBudget (fun k =>
                match findAlt alts d k with
                | some arm =>
                  let env' := { env with knownCtor := (x, k) :: env.knownCtor }
                  checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps env' arm
                | none => none) ks
            | none =>
              if allowNatRec && env.isKnownNat fsh x then
                match P.known.natZero, P.known.natSucc with
                | some kz, some ks =>
                  let okZ := match findAlt alts d kz with
                    | some arm => checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps
                        { env with knownCtor := (x, kz) :: env.knownCtor } arm
                    | none => none
                  let okS := match findAlt alts d ks with
                    | some arm => checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps
                        { env with knownCtor := (x, ks) :: env.knownCtor } arm
                    | none => none
                  match okZ, okS with
                  | some bZ, some bS => some (mergeBudget bZ bS)
                  | _, _ => none
                | _, _ => none
              else none
    | .bind z rhs k =>
      let env0 := env.killVar z
      let jps' := shadowJp z jps
      match rhs with
      | .arg (.var u) =>
        if !env.bound.contains u then none
        else checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps'
          (bindAliasEnv env z u (isNatValShape (fsh.var u))) k
      | .arg (.lit l) =>
        let natVars' := match l with | .nat _ => z :: env0.natVars | .str _ => env0.natVars
        let env' := {
          env0 with
          bound := z :: env0.bound
          syms := (z, .lit l) :: env0.syms
          natVars := natVars'
          depthOffsets := (z, 0) :: env0.depthOffsets
        }
        checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k
      | .arg .erased =>
        let env' := {
          env0 with
          bound := z :: env0.bound
          syms := (z, .erased) :: env0.syms
          depthOffsets := (z, 0) :: env0.depthOffsets
        }
        checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k
      | .ctor ci as =>
        if as.length != ci.arity || !as.all (argBound env) then none
        else
          let syms' := match ctorSym? env z ci.key as with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let depthOffs' := match listMaxOpt (as.map env.argDepthOffset?) with
            | some d => (z, d + 1) :: env0.depthOffsets
            | none => env0.depthOffsets
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            knownCtor := (z, ci.key) :: env0.knownCtor
            ctorConst := if as.isEmpty then (z, ci.key) :: env0.ctorConst else env0.ctorConst
            syms := syms'
            depthOffsets := depthOffs'
          }
          checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k
      | .proj x c i =>
        if !projInBoundsAux allowNatRec P cert fsh env x c i then none
        else
          let isLt := env.ltRoot.contains x || env.leRoot.contains x
          let extraEq := env0.projs.filterMap fun p =>
            if p.2.2.1 == c && p.2.2.2 == i && env.isEqPair x p.2.1 then some (z, p.1) else none
          let syms' := match projSym? env z x c i with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let depthOffs' :=
            if isLt && !allowNatRec then (z, 0) :: env0.depthOffsets
            else match env.findDepthOffset? x with
              | some d => (z, if allowNatRec then d else d - 1) :: env0.depthOffsets
              | none => env0.depthOffsets
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            eqPairs := extraEq ++ env0.eqPairs
            leRoot := if isLt then z :: env0.leRoot else env0.leRoot
            ltRoot := if isLt then z :: env0.ltRoot else env0.ltRoot
            projs := if x != z then (z, x, c, i) :: env0.projs else env0.projs
            syms := syms'
            natVars := if isProjNatVal P cert fsh x c i then z :: env0.natVars else env0.natVars
            depthOffsets := depthOffs'
          }
          checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k
      | .prim (.word w .toNat) [.var u] =>
        if env.bound.contains u && isWordBoundShape w (fsh.var u) then
          checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps'
            (bindAliasEnv env z u true) k
        else none
      | .prim op [a1, a2] =>
        if (op == .natBeq || op == .natBle) && checkReflNatArgPair fsh env a1 a2 then
          match P.known.boolTrue with
          | some bt =>
            if (P.ctorInfo? bt).isSome then
              let env' := {
                env0 with
                bound := z :: env0.bound
                ctorConst := (z, bt) :: env0.ctorConst
                depthOffsets := (z, 1) :: env0.depthOffsets
              }
              checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k
            else none
          | none => none
        else none
      | .prim _ _ => none
      | .call g as =>
        match checkCandCallArgsAux allowNatRec cands myRank env g as with
        | some (tc, oGain) =>
          let env' := {
            env0 with
            bound := z :: env0.bound
            ctorConst := (z, tc) :: env0.ctorConst
            depthOffsets := (z, 1) :: env0.depthOffsets
          }
          (checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k).map
            (mergeBudget (oGain.getD 0, 0))
        | none =>
          match as with
          | [.var x, .var y] =>
            match env.findKnownCtorConst? fsh x, env.findKnownCtorConst? fsh y with
            | some tcx, some tcy =>
              if tcx == tcy && checkBoolAndFun P g tcx then
                let env' := {
                  env0 with
                  bound := z :: env0.bound
                  ctorConst := (z, tcx) :: env0.ctorConst
                  depthOffsets := (z, 1) :: env0.depthOffsets
                }
                (checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k).map
                  (mergeBudget (0, 1))
              else none
            | _, _ => none
          | [.var x] =>
            match findDecideOut? P fsh retTrue g env x with
            | some outTrue =>
              let env' := {
                env0 with
                bound := z :: env0.bound
                ctorConst := (z, outTrue) :: env0.ctorConst
                depthOffsets := (z, 1) :: env0.depthOffsets
              }
              (checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k).map
                (mergeBudget (0, 1))
            | none =>
              if env.bound.contains x then
                match checkPureUnaryFunStats P cert g with
                | some (uClk, uGain) =>
                  let extraEq := env0.pureCalls.filterMap fun p =>
                    if p.2.1 == g && env.isEqPair x p.2.2 then some (z, p.1) else none
                  let zOff : Option Nat :=
                    if isNatValShape (cert.fn g).ret then some 0
                    else if isEnumShape (cert.fn g).ret then some 1
                    else (env.findDepthOffset? x).map (· + uGain)
                  let depthOffs' := match zOff with
                    | some d => (z, d) :: env0.depthOffsets
                    | none => env0.depthOffsets
                  let env' := {
                    env0 with
                    bound := z :: env0.bound
                    eqPairs := extraEq ++ env0.eqPairs
                    pureCalls := if x != z then (z, g, x) :: env0.pureCalls else env0.pureCalls
                    natVars := if isNatValShape (cert.fn g).ret then z :: env0.natVars else env0.natVars
                    depthOffsets := depthOffs'
                  }
                  (checkReflCodeAux allowNatRec P cert cands myRank fsh retTrue fuel jps' env' k).map
                    (mergeBudget (0, uClk))
                | none => none
              else none
          | _ => none

/-- Fuel-bounded total symbolic reflexivity checker for FIR `Code`. -/
def checkReflCode (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) (myRank : Nat)
    (fsh : FunShapes) (retTrue : CtorKey) (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (c : Code) : Bool :=
  (checkReflCodeAux true P cert cands myRank fsh retTrue fuel jps env c).isSome

/-- Fuel-bounded total symbolic reflexivity checker rejecting `Nat`-peeling recursion
(`allowNatRec := false`), guaranteeing that every same-SCC recursive call strictly decreases
`ctorDepth` and every lower-SCC call has a statically bounded constructor-depth offset. -/
def checkReflCodeNoNatRec (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) (myRank : Nat)
    (fsh : FunShapes) (retTrue : CtorKey) (fuel : Nat) (jps : JpEnv) (env : ReflEnv) (c : Code) : Bool :=
  (checkReflCodeAux false P cert cands myRank fsh retTrue fuel jps env c).isSome

/-- Initial `depthOffsets` for a candidate function entry: `(pa, 0)`, `(pb, 0)`, plus constant
depth bounds (`0` for `Nat`/`.irr`, `1` for `.enum`) on scalar/enum prefix parameters.
Unbounded `.data`/`.any` prefix parameters are intentionally omitted. -/
def initDepthOffsets (fsh : FunShapes) (pvars : List Var) (prefixLen : Nat) (pa pb : Var) :
    List (Var × Nat) :=
  (pa, 0) :: (pb, 0) ::
    (pvars.take prefixLen).filterMap fun p =>
      if isNatValShape (fsh.var p) || fsh.var p == .irr then some (p, 0)
      else if isEnumShape (fsh.var p) then some (p, 1)
      else none

/-- Check one candidate function `cand` against `cands`, returning `some (maxLowerGain, maxLeafClock)`
when certified under `allowNatRec`. When `allowNatRec = false`, also requires
`cand.sccRank < cands.length`. -/
def checkReflFunAux (allowNatRec : Bool) (P : Program) (cert : ShapeCert)
    (cands : List PtrEqCand) (cand : PtrEqCand) : Option (Nat × Nat) :=
  match P.fun? cand.fid with
  | some fd =>
    let pvars := fd.params.map Prod.fst
    if cand.fid < P.size &&
       fd.params.length == cand.prefixLen + 2 &&
       pvars.Nodup &&
       (allowNatRec || cand.sccRank < cands.length) then
      match pvars.drop cand.prefixLen with
      | [pa, pb] =>
        let fsh := cert.fn cand.fid
        let initEnv : ReflEnv := {
          bound := pvars
          eqPairs := [(pa, pb)]
          leRoot := [pa, pb]
          depthOffsets := initDepthOffsets fsh pvars cand.prefixLen pa pb
        }
        checkReflCodeAux allowNatRec P cert cands cand.sccRank fsh cand.trueCtor
          (fd.body.size + 32) [] initEnv fd.body
      | _ => none
    else none
  | none => none

/-- Check one candidate function `cand` against `cands`. -/
def checkReflFun (P : Program) (cert : ShapeCert) (cands : List PtrEqCand)
    (cand : PtrEqCand) : Bool :=
  (checkReflFunAux true P cert cands cand).isSome

/-- Check one candidate function `cand` against `cands` in ctor-depth-bounded mode (`noNatRec`). -/
def checkReflFunCtorBounded (P : Program) (cert : ShapeCert) (cands : List PtrEqCand)
    (cand : PtrEqCand) : Bool :=
  (checkReflFunAux false P cert cands cand).isSome

/-- Certified whole-program reflexivity checker for candidate equality functions. -/
def checkReflEqProgram (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) : Bool :=
  cands.all (checkReflFun P cert cands)

/-- Certified whole-program ctor-depth-bounded reflexivity checker (rejecting `Nat`-peeling
recursion and verifying statically bounded constructor-depth offsets on all lower-SCC calls). -/
def checkReflEqProgramCtorBounded (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) : Bool :=
  cands.all (checkReflFunCtorBounded P cert cands)

/-- Aggregate `(maxLowerGain, maxLeafClock)` across all candidates in `cands` under
`checkReflFunAux false` (`(0, 0)` if `cands` is empty or fails certification). -/
def ptrStatsOf (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) : Nat × Nat :=
  (checkAllBudget (checkReflFunAux false P cert cands) cands).getD (0, 0)

/-- Maximum `sccRank` among candidates in `cands` (`0` if empty). -/
def maxCandRank (cands : List PtrEqCand) : Nat :=
  cands.foldl (fun m c => Nat.max m c.sccRank) 0

/-- Explicit static Fir clock slope per unit of `ctorDepth v₁` for `checkReflEqProgramCtorBounded`.
Because `Fir.eval` charges call DEPTH (sequential sub-calls reuse the same clock rather than
splitting it), every same-SCC recursive call drops `ctorDepth` by at least 1 for 1 clock unit,
yielding universal slope `1` (or `0` when `cands = []`) with zero exponential blowup. -/
def ptrSlopeOf (_P : Program) (_cert : ShapeCert) (cands : List PtrEqCand) : Nat :=
  if cands.isEmpty then 0 else 1

/-- Explicit static Fir clock slack (additive constant) for `checkReflEqProgramCtorBounded`:
`(maxLowerGain + 1) * maxCandRank cands + maxLeafClock + 1` (or `0` when `cands = []`). -/
def ptrSlackOf (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) : Nat :=
  if cands.isEmpty then 0
  else
    let stats := ptrStatsOf P cert cands
    (stats.1 + 1) * maxCandRank cands + stats.2 + 1


/-! ## 6. Fail-Closed Automatic Candidate Discovery & Wrapper Plan Construction -/

/-- Certified check that a `PtrEqWrapSpec` is valid for `TypedLower`. -/
def checkWrapSpec (P : Program) (cert : ShapeCert) (feat : Features)
    (cands : List PtrEqCand) (w : PtrEqWrapSpec) : Bool :=
  cands.any (fun c => c.fid == w.fid && c.trueCtor == w.trueCtor && c.prefixLen == w.prefixLen) &&
  dataIsPtr P cert feat w.dataId &&
  (match P.fun? w.fid with
   | some fd =>
     fd.params.length == w.prefixLen + 2 &&
     match (fd.params.map Prod.fst).drop w.prefixLen with
     | [pa, pb] =>
       let fsh := cert.fn w.fid
       repOf P cert feat (fsh.var pa) == .data w.dataId &&
       repOf P cert feat (fsh.var pb) == .data w.dataId &&
       repOf P cert feat fsh.ret == .enum w.retEnumId
     | _ => false
   | none => false) &&
  (match cert.enum? w.retEnumId with
   | some ks => ks.contains w.trueCtor
   | none => false) &&
  (match P.ctors[w.trueIdx]? with
   | some entry => entry.key == w.trueCtor && entry.arity == 0 && w.trueNm == ctorNameOf w.trueIdx w.trueCtor
   | none => false)

/-- Whole-plan decidable certificate for `TypedLower`. -/
def checkPtrEqPlan (P : Program) (cert : ShapeCert) (feat : Features) (plan : PtrEqPlan) : Bool :=
  checkReflEqProgram P cert plan.cands &&
  plan.wraps.all (checkWrapSpec P cert feat plan.cands)

/-- Whole-plan decidable certificate for `TypedLower` in ctor-depth-bounded mode (`noNatRec`). -/
def checkPtrEqPlanCtorBounded (P : Program) (cert : ShapeCert) (feat : Features) (plan : PtrEqPlan) : Bool :=
  checkReflEqProgramCtorBounded P cert plan.cands &&
  plan.wraps.all (checkWrapSpec P cert feat plan.cands)


/-- Collect all direct `FunId` callees referenced in a `Code`. -/
private def collectCallsCode : Code → List FunId → List FunId
  | .bind _ (.call g _) k, acc => collectCallsCode k (if acc.contains g then acc else g :: acc)
  | .bind _ _ k, acc => collectCallsCode k acc
  | .jp _ _ _ b k, acc => collectCallsCode k (collectCallsCode b acc)
  | .case _ alts d, acc =>
    let acc1 := collectCallsAlts alts acc
    match d with
    | some dc => collectCallsCode dc acc1
    | none => acc1
  | .tcall g _, acc => if acc.contains g then acc else g :: acc
  | .jmp _ _, acc | .ret _, acc | .trap, acc => acc
where
  collectCallsAlts : List Alt → List FunId → List FunId
    | [], acc => acc
    | .mk _ b :: rest, acc => collectCallsAlts rest (collectCallsCode b acc)

/-- Bounded BFS reachability over `nodes` using adjacency list `edges`. -/
private def bfsReach (edges : List (FunId × List FunId)) (start : FunId) (steps : Nat) : List FunId :=
  go steps [start] [start]
where
  go : Nat → List FunId → List FunId → List FunId
    | 0, _, visited => visited
    | _ + 1, [], visited => visited
    | n + 1, frontier, visited =>
      let nexts := frontier.flatMap fun u =>
        match edges.find? (·.1 == u) with
        | some (_, nbrs) => nbrs
        | none => []
      let fresh := nexts.foldl (fun acc v => if visited.contains v || acc.contains v then acc else v :: acc) []
      go n fresh (fresh ++ visited)

/-- Assign exact SCC topological ranks (`sccRank g < sccRank f` whenever `g` is reachable
from `f` and `f` is not reachable from `g`; equal `sccRank` inside any SCC). -/
private def assignSccRanks (P : Program) (cands : List PtrEqCand) : List PtrEqCand :=
  let fids := cands.map (·.fid)
  let edges : List (FunId × List FunId) := fids.map fun f =>
    let nbrs := match P.fun? f with
      | some fd => (collectCallsCode fd.body []).filter (fids.contains ·)
      | none => []
    (f, nbrs)
  let steps := fids.length + 1
  let reaches : List (FunId × List FunId) := fids.map fun f => (f, bfsReach edges f steps)
  let reachOf (f : FunId) : List FunId :=
    match reaches.find? (·.1 == f) with
    | some (_, rs) => rs
    | none => [f]
  cands.map fun c =>
    let rf := reachOf c.fid
    let rank := (rf.filter fun g => !(reachOf g).contains c.fid).length
    { c with sccRank := rank }

/-- Iteratively prune candidates failing `checkReflFun` until a fixpoint is reached. -/
private def pruneCands (P : Program) (cert : ShapeCert) : Nat → List PtrEqCand → List PtrEqCand
  | 0, cands => cands
  | fuel + 1, cands =>
    let ranked := assignSccRanks P cands
    let kept := ranked.filter (checkReflFun P cert ranked)
    if kept.length == cands.length then kept
    else pruneCands P cert fuel kept

/-- Deduplicate candidates by `fid`, keeping the first passing `trueCtor` per function. -/
private def dedupByFid : List PtrEqCand → List PtrEqCand
  | [] => []
  | c :: rest =>
    if rest.any (·.fid == c.fid) then dedupByFid rest else c :: dedupByFid rest

private def guardReflCands (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) : List PtrEqCand :=
  if checkReflEqProgram P cert cands then cands else []

private theorem guardReflCands_sound (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) :
    checkReflEqProgram P cert (guardReflCands P cert cands) = true := by
  unfold guardReflCands
  split
  · assumption
  · rfl

/-- Automatic, fail-closed discovery of all certified reflexive equality functions in `(P, cert)`
(both direct 2-argument `[a, b]` and prefix-parameterized `[ctx, a, b]`, e.g. `Mode`-indexed
`Ix.Kernel.*EqFO`). -/
def discoverPtrEqCands (P : Program) (cert : ShapeCert) : List PtrEqCand :=
  let seeds : List PtrEqCand :=
    P.funList.flatMap fun (fid, fd) =>
      let pvars := fd.params.map Prod.fst
      let okArity := fd.params.length == 2 || fd.params.length == 3
      if fid < P.size && okArity && pvars.Nodup then
        let pfxLen := fd.params.length - 2
        match pvars.drop pfxLen with
        | [pa, pb] =>
          if pfxLen == 0 || (cert.fn fid).var pa == (cert.fn fid).var pb then
            match (cert.fn fid).ret with
            | .enum ind =>
              match cert.enum? ind with
              | some ks =>
                -- Prefer `P.known.boolTrue` first when present so `Bool` functions pick `true`.
                let ordered := match P.known.boolTrue with
                  | some bt => if ks.contains bt then bt :: ks.filter (· != bt) else ks
                  | none => ks
                ordered.map fun tc => { fid, trueCtor := tc, sccRank := 0, prefixLen := pfxLen }
              | none => []
            | _ => []
          else []
        | _ => []
      else []
  let pruned := pruneCands P cert (seeds.length + 1) seeds
  let unique := assignSccRanks P (dedupByFid pruned)
  let final := pruneCands P cert (unique.length + 1) unique
  guardReflCands P cert final

theorem discoverPtrEqCands_sound (P : Program) (cert : ShapeCert) :
    checkReflEqProgram P cert (discoverPtrEqCands P cert) = true :=
  guardReflCands_sound P cert _

/-- True iff PGO row counts show that `Prog::f<fid>` is hot (`≥ 100,000` total rows) and its
`ptrEq` slow path `Prog::f<fid>_slow` misses strictly more than 90% of calls
(`slow * 100 > total * 90`), so wrapping `f<fid>` with a pointer-equality fast path would add
dead wrapper rows instead of saving work. Recursive tree equalities like `exprEqFO` (~80% miss
rate) still save heavily because every pointer-equal internal node short-circuits its subtree. -/
def isHighMissPtrEq (profileRows : Std.HashMap String Nat) (fid : FunId) : Bool :=
  if profileRows.isEmpty then false
  else
    let total := profileRows.getD ("Prog::f" ++ toString fid) 0
    let slow := profileRows.getD ("Prog::f" ++ toString fid ++ "_slow") 0
    decide (total ≥ 100000) && decide (slow * 100 > total * 90)

theorem isHighMissPtrEq_empty (fid : FunId) : isHighMissPtrEq {} fid = false := by
  unfold isHighMissPtrEq
  simp only [Std.HashMap.isEmpty_empty, ↓reduceIte]

/-- Generic wrapper-spec builder shared by `TypedLower` and `BigNatLower`: selects
non-inlined, non-intrinsic, non-static certified reflexive equalities whose last two
parameters share the same pointer-boxed `.data d` type and return an `.enum`, optionally
pruning high-miss wrappers (`> 70%` miss rate with `≥ 100k` rows) when `profileRows` is supplied. -/
def buildPtrEqWraps (P : Program) (cert : ShapeCert) (sched : Schedule.CircuitSchedule)
    (isPtrData : Nat → Bool)
    (repDataId : Shape → Option Nat)
    (repEnumId : Shape → Option IxCC.Src.CId)
    (cands : List PtrEqCand)
    (profileRows : Std.HashMap String Nat := {}) : List PtrEqWrapSpec :=
  cands.filterMap fun c =>
    match P.fun? c.fid with
    | some fd =>
      let fsched := sched.forFun c.fid
      if fsched.intrinsic.isSome || fsched.isStatic || shouldInlineFun P sched c.fid fd ||
          isHighMissPtrEq profileRows c.fid then none
      else if fd.params.length != c.prefixLen + 2 then none
      else
        match (fd.params.map Prod.fst).drop c.prefixLen with
        | [pa, pb] =>
          let fsh := cert.fn c.fid
          match repDataId (fsh.var pa), repDataId (fsh.var pb), repEnumId fsh.ret with
          | some da, some db, some ind =>
            if da == db && isPtrData da then
              match cert.enum? ind, ctorEntry? P c.trueCtor with
              | some ks, some (idx, entry) =>
                if ks.contains c.trueCtor && entry.arity == 0 then
                  some {
                    fid := c.fid
                    dataId := da
                    retEnumId := ind
                    trueCtor := c.trueCtor
                    trueIdx := idx
                    trueNm := ctorNameOf idx c.trueCtor
                    prefixLen := c.prefixLen
                  }
                else none
              | _, _ => none
            else none
          | _, _, _ => none
        | _ => none
    | none => none

/-- PGO high-miss pruning only drops wrappers: every spec returned by
`buildPtrEqWraps ... profileRows` is also present in the unpruned `buildPtrEqWraps ... {}`. -/
theorem buildPtrEqWraps_mem_of_profileRows {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule}
    {isPtrData : Nat → Bool} {repDataId : Shape → Option Nat}
    {repEnumId : Shape → Option IxCC.Src.CId}
    {cands : List PtrEqCand} {profileRows : Std.HashMap String Nat} {w : PtrEqWrapSpec}
    (hw : w ∈ buildPtrEqWraps P cert sched isPtrData repDataId repEnumId cands profileRows) :
    w ∈ buildPtrEqWraps P cert sched isPtrData repDataId repEnumId cands {} := by
  unfold buildPtrEqWraps at hw ⊢
  rw [List.mem_filterMap] at hw ⊢
  obtain ⟨c, hcmem, hsome⟩ := hw
  refine ⟨c, hcmem, ?_⟩
  cases hfun : P.fun? c.fid with
  | none => simp [hfun] at hsome
  | some fd =>
    simp only [hfun] at hsome ⊢
    split at hsome
    · cases hsome
    · next hnot =>
      simp only [Bool.or_eq_true, not_or] at hnot
      have hcond : ((sched.forFun c.fid).intrinsic.isSome || (sched.forFun c.fid).isStatic ||
          shouldInlineFun P sched c.fid fd || isHighMissPtrEq {} c.fid) = false := by
        rw [isHighMissPtrEq_empty, Bool.or_false]
        simp only [Bool.or_eq_false_iff]
        exact ⟨⟨Bool.eq_false_iff.mpr hnot.1.1.1, Bool.eq_false_iff.mpr hnot.1.1.2⟩,
          Bool.eq_false_iff.mpr hnot.1.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact hsome

#guard
  let prof : Std.HashMap String Nat :=
    (({} : Std.HashMap String Nat).insert "Prog::f93" 500000)
      |>.insert "Prog::f93_slow" 498500
      |>.insert "Prog::f38" 200000
      |>.insert "Prog::f38_slow" 184000
      |>.insert "Prog::f40" 200000
      |>.insert "Prog::f40_slow" 160000
      |>.insert "Prog::f41" 50000
      |>.insert "Prog::f41_slow" 50000
  isHighMissPtrEq prof 93 &&
    isHighMissPtrEq prof 38 &&
    !isHighMissPtrEq prof 40 &&
    !isHighMissPtrEq prof 41 &&
    !isHighMissPtrEq {} 93

private def guardPtrEqPlan (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : PtrEqPlan) : PtrEqPlan :=
  if checkPtrEqPlan P cert feat plan then plan else { cands := [], wraps := [] }

private theorem guardPtrEqPlan_checked (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : PtrEqPlan) :
    checkPtrEqPlan P cert feat (guardPtrEqPlan P cert feat plan) = true := by
  unfold guardPtrEqPlan
  split
  · assumption
  · rfl

/-- Automatic, fail-closed `ptrEq` wrapper plan for `TypedLower`. -/
def discoverPtrEqPlan (P : Program) (cert : ShapeCert) (feat : Features)
    (sched : Schedule.CircuitSchedule)
    (profileRows : Std.HashMap String Nat := {}) : PtrEqPlan :=
  let cands := discoverPtrEqCands P cert
  let repDataId (s : Shape) : Option Nat :=
    match repOf P cert feat s with | .data d => some d | _ => none
  let repEnumId (s : Shape) : Option IxCC.Src.CId :=
    match repOf P cert feat s with | .enum ind => some ind | _ => none
  let wraps := buildPtrEqWraps P cert sched (dataIsPtr P cert feat) repDataId repEnumId cands profileRows
  guardPtrEqPlan P cert feat { cands, wraps }

theorem discoverPtrEqPlan_checked (P : Program) (cert : ShapeCert) (feat : Features)
    (sched : Schedule.CircuitSchedule) (profileRows : Std.HashMap String Nat := {}) :
    checkPtrEqPlan P cert feat (discoverPtrEqPlan P cert feat sched profileRows) = true :=
  guardPtrEqPlan_checked P cert feat _


/-! ## 6b. Pure Diagnostic Helpers (Non-TCB, Outside All Proofs) -/

private def diagPureUnaryCode (P : Program) (cert : ShapeCert) (fsh : FunShapes) :
    Nat → UnaryJpEnv → List Var → List (Var × CtorKey) → Code → Option String
  | 0, _, _, _, _ => some "pureUnary:fuel=0"
  | fuel + 1, ujps, bnd, kc, c =>
    match c with
    | .ret a => if argBoundList bnd a then none else some s!"pureUnary:ret-unbound({reprStr a})"
    | .bind z (.arg a) k =>
      if !argBoundList bnd a then some s!"pureUnary:arg-unbound({reprStr a})"
      else diagPureUnaryCode P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
    | .bind z (.ctor ci as) k =>
      if as.length != ci.arity || !as.all (argBoundList bnd) then
        some s!"pureUnary:ctor({reprStr ci.key})"
      else diagPureUnaryCode P cert fsh fuel ujps (z :: bnd.filter (· != z))
        ((z, ci.key) :: kc.filter (·.1 != z)) k
    | .bind z (.proj x ck i) k =>
      if !projInBoundsCore P cert fsh bnd kc x ck i then
        some s!"pureUnary:proj(v{x}:{reprStr (fsh.var x)},{reprStr ck},{i})"
      else diagPureUnaryCode P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
    | .bind z (.prim (.word w .toNat) [.var u]) k =>
      if bnd.contains u && isWordBoundShape w (fsh.var u) then
        diagPureUnaryCode P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else some s!"pureUnary:wordToNat(v{u}:{reprStr (fsh.var u)})"
    | .bind z (.call h [.var x]) k =>
      if !bnd.contains x then some s!"pureUnary:call-unbound(f{h},v{x})"
      else match P.fun? h with
        | some hfd =>
          match hfd.params with
          | [(hp, _)] =>
            match diagPureUnaryCode P cert (cert.fn h) fuel [] [hp] [] hfd.body with
            | some e => some s!"pureUnary:call(f{h})->{e}"
            | none => diagPureUnaryCode P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
          | _ => some s!"pureUnary:call-arity(f{h},{hfd.params.length})"
        | none => some s!"pureUnary:call-missing(f{h})"
    | .tcall h [.var x] =>
      if !bnd.contains x then some s!"pureUnary:tcall-unbound(f{h},v{x})"
      else match P.fun? h with
        | some hfd =>
          match hfd.params with
          | [(hp, _)] =>
            (diagPureUnaryCode P cert (cert.fn h) fuel [] [hp] [] hfd.body).map (s!"pureUnary:tcall(f{h})->" ++ ·)
          | _ => some s!"pureUnary:tcall-arity(f{h},{hfd.params.length})"
        | none => some s!"pureUnary:tcall-missing(f{h})"
    | .jp j ps isRec b k =>
      if isRec then some s!"pureUnary:rec-jp(j{j})"
      else diagPureUnaryCode P cert fsh fuel ((j, ps, b, bnd, kc) :: ujps) bnd kc k
    | .jmp j as =>
      match lookupUnaryJp j ujps with
      | some ((ps, b, bnd0, kc0), rest) =>
        if ps.length == as.length && ps.Nodup && as.all (argBoundList bnd) then
          let bnd' := ps ++ bnd0.filter (fun v => !ps.contains v)
          let kc' := kc0.filter (fun p => !ps.contains p.1)
          diagPureUnaryCode P cert fsh fuel rest bnd' kc' b
        else some s!"pureUnary:jmp-bad(j{j})"
      | none => some s!"pureUnary:jmp-missing(j{j})"
    | .case x alts d =>
      if !bnd.contains x then some s!"pureUnary:case-unbound(v{x})"
      else match kc.find? (fun p => p.1 == x) with
        | some (_, ck) =>
          match findAlt alts d ck with
          | some arm => diagPureUnaryCode P cert fsh fuel ujps bnd kc arm
          | none => some s!"pureUnary:case-noalt(v{x},{reprStr ck})"
        | none =>
          match shapeCtorKeys? cert (fsh.var x) with
          | some ks =>
            ks.findSome? fun ck =>
              match findAlt alts d ck with
              | some arm => diagPureUnaryCode P cert fsh fuel ujps bnd ((x, ck) :: kc) arm
              | none => some s!"pureUnary:case-miss(v{x},{reprStr ck})"
          | none => some s!"pureUnary:case-shape(v{x}:{reprStr (fsh.var x)})"
    | .bind _ (.prim op as) _ => some s!"pureUnary:prim({op.name},n={as.length})"
    | .bind _ (.call h as) _ => some s!"pureUnary:call-n(f{h},n={as.length})"
    | .tcall h as => some s!"pureUnary:tcall-n(f{h},n={as.length})"
    | .trap => some "pureUnary:trap"

/-- Pure diagnostic mirror of `checkReflCode`: returns `none` iff `checkReflCode` passes,
otherwise `some msg` pinpointing the first failing FIR node. -/
def diagnoseReflCode (P : Program) (cert : ShapeCert) (cands : List PtrEqCand) (myRank : Nat)
    (fsh : FunShapes) (retTrue : CtorKey) (labelOf : FunId → String) :
    Nat → JpEnv → ReflEnv → Code → Option String
  | 0, _, _, _ => some "fuel=0"
  | fuel + 1, jps, env, c =>
    match c with
    | .ret (.var z) =>
      if env.findKnownCtorConst? fsh z == some retTrue then none
      else some s!"ret(v{z}:{reprStr (fsh.var z)},known={reprStr (env.findKnownCtorConst? fsh z)})"
    | .ret a => some s!"ret-nonvar({reprStr a})"
    | .trap => some "trap"
    | .tcall g as =>
      match checkCandCallArgs cands myRank env g as with
      | some tc => if tc == retTrue then none else some s!"tcall-tc({labelOf g})"
      | none =>
        match as with
        | [.var x, .var y] =>
          match env.findKnownCtorConst? fsh x, env.findKnownCtorConst? fsh y with
          | some tcx, some tcy =>
            if tcx == retTrue && tcy == retTrue && checkBoolAndFun P g retTrue then none
            else some s!"tcall2-boolAnd({labelOf g},x={reprStr tcx},y={reprStr tcy})"
          | _, _ =>
            let inCands := cands.any (·.fid == g)
            some s!"tcall({labelOf g},inCands={inCands},eq={env.isEqPair x y},lt=({env.ltRoot.contains x},{env.ltRoot.contains y}),sh=({reprStr (fsh.var x)},{reprStr (fsh.var y)}))"
        | [.var x] =>
          match env.findKnownCtorConst? fsh x with
          | some tcx =>
            if checkDecideFun P g tcx retTrue then none
            else some s!"tcall1-decide({labelOf g},tcx={reprStr tcx})"
          | none => some s!"tcall1-unknown({labelOf g},v{x}:{reprStr (fsh.var x)})"
        | _ =>
          let inCands := cands.any (·.fid == g)
          some s!"tcallN({labelOf g},n={as.length},inCands={inCands})"
    | .jp j ps isRec b k =>
      if isRec then some s!"rec-jp(j{j})"
      else diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel ((j, ps, b, env, []) :: jps) env k
    | .jmp j as =>
      match lookupJpEnv j jps with
      | some ((ps, b, env0, sh), rest) =>
        if ps.length == as.length && ps.Nodup && as.all (argBound env) then
          let env' := bindJpArgs fsh env ps as env0 sh
          diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel (shadowJpList ps rest) env' b
        else some s!"jmp-bad(j{j})"
      | none => some s!"jmp-missing(j{j})"
    | .case x alts d =>
      match env.findKnownCtorConst? fsh x with
      | some tc =>
        match findAlt alts d tc with
        | some arm => diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps env arm
        | none => some s!"case-const-noalt(v{x},{reprStr tc})"
      | none =>
        match env.findEqKnownCtor? x with
        | some k =>
          match findAlt alts d k with
          | some arm =>
            let env' := { env with knownCtor := (x, k) :: env.knownCtor }
            diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps env' arm
          | none => some s!"case-eq-noalt(v{x},{reprStr k})"
        | none =>
          if !env.bound.contains x then some s!"case-unbound(v{x})"
          else
            match shapeCtorKeys? cert (fsh.var x) with
            | some ks =>
              ks.findSome? fun k =>
                match findAlt alts d k with
                | some arm =>
                  let env' := { env with knownCtor := (x, k) :: env.knownCtor }
                  (diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps env' arm).map
                    (fun e => s!"case(v{x}@{reprStr k})->{e}")
                | none => some s!"case-miss(v{x},{reprStr k})"
            | none =>
              if env.isKnownNat fsh x then
                match P.known.natZero, P.known.natSucc with
                | some kz, some ks =>
                  let eZ := match findAlt alts d kz with
                    | some arm => diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps
                        { env with knownCtor := (x, kz) :: env.knownCtor } arm
                    | none => some s!"case-natZ-miss(v{x})"
                  match eZ with
                  | some e => some e
                  | none =>
                    match findAlt alts d ks with
                    | some arm => diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps
                        { env with knownCtor := (x, ks) :: env.knownCtor } arm
                    | none => some s!"case-natS-miss(v{x})"
                | _, _ => some s!"case-nat-noknown(v{x})"
              else some s!"case-shape(v{x}:{reprStr (fsh.var x)})"
    | .bind z rhs k =>
      let env0 := env.killVar z
      let jps' := shadowJp z jps
      match rhs with
      | .arg (.var u) =>
        if !env.bound.contains u then some s!"arg-unbound(v{u})"
        else diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps'
          (bindAliasEnv env z u (isNatValShape (fsh.var u))) k
      | .arg (.lit l) =>
        let natVars' := match l with | .nat _ => z :: env0.natVars | .str _ => env0.natVars
        let env' := { env0 with bound := z :: env0.bound, syms := (z, .lit l) :: env0.syms, natVars := natVars' }
        diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
      | .arg .erased =>
        let env' := { env0 with bound := z :: env0.bound, syms := (z, .erased) :: env0.syms }
        diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
      | .ctor ci as =>
        if as.length != ci.arity || !as.all (argBound env) then some s!"ctor-bad({reprStr ci.key})"
        else
          let syms' := match ctorSym? env z ci.key as with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            knownCtor := (z, ci.key) :: env0.knownCtor
            ctorConst := if as.isEmpty then (z, ci.key) :: env0.ctorConst else env0.ctorConst
            syms := syms'
          }
          diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
      | .proj x c i =>
        if !projInBounds P cert fsh env x c i then
          some s!"proj-oob(v{x}:{reprStr (fsh.var x)},{reprStr c},{i})"
        else
          let isLt := env.ltRoot.contains x || env.leRoot.contains x
          let extraEq := env0.projs.filterMap fun p =>
            if p.2.2.1 == c && p.2.2.2 == i && env.isEqPair x p.2.1 then some (z, p.1) else none
          let syms' := match projSym? env z x c i with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            eqPairs := extraEq ++ env0.eqPairs
            leRoot := if isLt then z :: env0.leRoot else env0.leRoot
            ltRoot := if isLt then z :: env0.ltRoot else env0.ltRoot
            projs := if x != z then (z, x, c, i) :: env0.projs else env0.projs
            syms := syms'
            natVars := if isProjNatVal P cert fsh x c i then z :: env0.natVars else env0.natVars
          }
          diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
      | .prim (.word w .toNat) [.var u] =>
        if env.bound.contains u && isWordBoundShape w (fsh.var u) then
          diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' (bindAliasEnv env z u true) k
        else some s!"prim-wordToNat(v{u}:{reprStr (fsh.var u)})"
      | .prim op [a1, a2] =>
        if (op == .natBeq || op == .natBle) && checkReflNatArgPair fsh env a1 a2 then
          match P.known.boolTrue with
          | some bt =>
            if (P.ctorInfo? bt).isSome then
              let env' := { env0 with bound := z :: env0.bound, ctorConst := (z, bt) :: env0.ctorConst }
              diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
            else some "prim-noBoolTrueInfo"
          | none => some "prim-noBoolTrue"
        else
          match a1, a2 with
          | .var x, .var y =>
            some s!"prim2({op.name},eq={env.isEqPair x y},nat=({env.isKnownNat fsh x},{env.isKnownNat fsh y}),sh=({reprStr (fsh.var x)},{reprStr (fsh.var y)}))"
          | _, _ => some s!"prim2({op.name},args=({reprStr a1},{reprStr a2}))"
      | .prim op as => some s!"prim({op.name},n={as.length})"
      | .call g as =>
        match checkCandCallArgs cands myRank env g as with
        | some tc =>
          let env' := { env0 with bound := z :: env0.bound, ctorConst := (z, tc) :: env0.ctorConst }
          diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
        | none =>
          match as with
          | [.var x, .var y] =>
            match env.findKnownCtorConst? fsh x, env.findKnownCtorConst? fsh y with
            | some tcx, some tcy =>
              if tcx == tcy && checkBoolAndFun P g tcx then
                let env' := { env0 with bound := z :: env0.bound, ctorConst := (z, tcx) :: env0.ctorConst }
                diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
              else some s!"call2-boolAnd({labelOf g})"
            | _, _ =>
              let inCands := cands.any (·.fid == g)
              some s!"call2({labelOf g},inCands={inCands},eq={env.isEqPair x y},lt=({env.ltRoot.contains x},{env.ltRoot.contains y}),sh=({reprStr (fsh.var x)},{reprStr (fsh.var y)}))"
          | [.var x] =>
            match findDecideOut? P fsh retTrue g env x with
            | some outTrue =>
              let env' := { env0 with bound := z :: env0.bound, ctorConst := (z, outTrue) :: env0.ctorConst }
              diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
            | none =>
              if env.bound.contains x && checkPureUnaryFun P cert g then
                let extraEq := env0.pureCalls.filterMap fun p =>
                  if p.2.1 == g && env.isEqPair x p.2.2 then some (z, p.1) else none
                let env' := {
                  env0 with
                  bound := z :: env0.bound
                  eqPairs := extraEq ++ env0.eqPairs
                  pureCalls := if x != z then (z, g, x) :: env0.pureCalls else env0.pureCalls
                  natVars := if isNatValShape (cert.fn g).ret then z :: env0.natVars else env0.natVars
                }
                diagnoseReflCode P cert cands myRank fsh retTrue labelOf fuel jps' env' k
              else
                let puDiag := match P.fun? g with
                  | some gfd =>
                    match gfd.params with
                    | [(gp, _)] => (diagPureUnaryCode P cert (cert.fn g) (gfd.body.size + 32) [] [gp] [] gfd.body).getD "ok"
                    | _ => s!"arity={gfd.params.length}"
                  | none => "missing"
                some s!"call1({labelOf g},pu={puDiag})"
          | _ =>
            let inCands := cands.any (·.fid == g)
            some s!"callN({labelOf g},n={as.length},inCands={inCands})"

/-- Diagnose why candidate `cand` failed `checkReflFun` (returns `none` if it passes). -/
def diagnoseReflFun (P : Program) (cert : ShapeCert) (cands : List PtrEqCand)
    (labelOf : FunId → String) (cand : PtrEqCand) : Option String :=
  match P.fun? cand.fid with
  | some fd =>
    let pvars := fd.params.map Prod.fst
    if !(cand.fid < P.size && fd.params.length == cand.prefixLen + 2 && pvars.Nodup) then
      some s!"header(params={fd.params.length},pfx={cand.prefixLen})"
    else
      match pvars.drop cand.prefixLen with
      | [pa, pb] =>
        let fsh := cert.fn cand.fid
        let initEnv : ReflEnv := {
          bound := pvars
          eqPairs := [(pa, pb)]
          leRoot := [pa, pb]
        }
        diagnoseReflCode P cert cands cand.sccRank fsh cand.trueCtor labelOf
          (fd.body.size + 32) [] initEnv fd.body
      | _ => some "drop-mismatch"
  | none => some "missing-fun"

/-- Concise diagnostic report of `PtrEqReflect` discovery: lists wrapped functions,
passing-but-unwrapped candidates, and exact failure reasons for equality-shaped
candidates that did not certify. -/
def diagnosePtrEqSummary (P : Program) (cert : ShapeCert) (sched : Schedule.CircuitSchedule)
    (isPtrData : Nat → Bool) (repDataId : Shape → Option Nat)
    (repEnumId : Shape → Option IxCC.Src.CId) (labelOf : FunId → String) : String :=
  let cands := discoverPtrEqCands P cert
  let wraps := buildPtrEqWraps P cert sched isPtrData repDataId repEnumId cands
  let wrapStrs := wraps.map fun w => s!"{labelOf w.fid}(d={w.dataId},pfx={w.prefixLen})"
  let unwrappedStrs := cands.filterMap fun c =>
    if wraps.any (·.fid == c.fid) then none
    else match P.fun? c.fid with
      | none => none
      | some fd =>
        let fsched := sched.forFun c.fid
        let why :=
          if fsched.intrinsic.isSome then "intr"
          else if fsched.isStatic then "static"
          else if shouldInlineFun P sched c.fid fd then "inline"
          else match (fd.params.map Prod.fst).drop c.prefixLen with
            | [pa, pb] =>
              let fsh := cert.fn c.fid
              match repDataId (fsh.var pa), repDataId (fsh.var pb) with
              | some da, some db =>
                if da != db then s!"diff-d({da},{db})"
                else if !isPtrData da then s!"unboxed(d={da})"
                else "other"
              | _, _ => s!"non-data({reprStr (fsh.var pa)},{reprStr (fsh.var pb)})"
            | _ => "arity"
        some s!"{labelOf c.fid}[{why}]"
  let boolTrueOpt := P.known.boolTrue
  let failingStrs : List String :=
    match boolTrueOpt with
    | none => []
    | some bt =>
      let seedCands : List PtrEqCand :=
        P.funList.filterMap fun ((fid, fd) : FunId × Fun) =>
          let pvars := fd.params.map Prod.fst
          let okArity := fd.params.length == 2 || fd.params.length == 3
          if fid < P.size && okArity && pvars.Nodup then
            let pfxLen := fd.params.length - 2
            match pvars.drop pfxLen with
            | [pa, pb] =>
              let fsh := cert.fn fid
              match fsh.ret with
              | .enum ind =>
                match cert.enum? ind with
                | some ks =>
                  if ks.contains bt && fsh.var pa == fsh.var pb then
                    some { fid, trueCtor := bt, sccRank := 0, prefixLen := pfxLen }
                  else none
                | none => none
              | _ => none
            | _ => none
          else none
      let ranked : List PtrEqCand := assignSccRanks P seedCands
      ranked.filterMap fun (sc : PtrEqCand) =>
        if cands.any (·.fid == sc.fid) then none
        else
          let fsh := cert.fn sc.fid
          let paSh : Shape := match (P.fun? sc.fid : Option Fun) with
            | some fd => match (fd.params.map Prod.fst).drop sc.prefixLen with
              | pa :: _ => fsh.var pa | _ => .any
            | none => .any
          let interesting := match repDataId paSh with
            | some d => isPtrData d
            | none => paSh == .any
          if !interesting then none
          else
            -- Check against `ranked` (assuming all same-type bool eq peers pass) to isolate root causes!
            let why := (diagnoseReflFun P cert ranked labelOf sc).getD
              ((diagnoseReflFun P cert cands labelOf sc).getD "scc-cascade")
            some s!"{labelOf sc.fid}(pfx={sc.prefixLen},sh={reprStr paSh}): {why}"
  s!"wrapped({wrapStrs.length})=[{", ".intercalate wrapStrs}] unwrapped({unwrappedStrs.length})=[{", ".intercalate (unwrappedStrs.take 12)}] failing-ptr({failingStrs.length})=[{" | ".intercalate (failingStrs.take 24)}]"


end IxCC.AiurBackend.PtrEqReflect
