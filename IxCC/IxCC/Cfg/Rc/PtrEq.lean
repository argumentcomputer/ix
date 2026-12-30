import IxCC.Fir.Shape
import IxCC.Cfg.Rc.Raw
import IxCC.Cfg.Rc.Inline
import IxCC.Own.Plain.Program

/-! # Certified Reflexive Equality Discovery & x86-64 `ptrEq` Entry Prologue (`IxCC.Cfg.Rc.PtrEq`)

Pure, kernel-reducible FIR syntactic reflexivity checker (`checkReflEqProgramCtorBounded`),
fail-closed automatic discovery (`discoverPtrEqCandsCtorBounded`), x86-64 ABI/layout eligibility
filter (`buildPlan`), and 2-block LIR entry prologue transform (`instrumentFunc`,
`instrumentFuncs`):

1. On any certified reflexive equality function (`exprEqFO`, `levelEqFO`, `keyEqFO`, `exprEq`, etc.,
   covering both 2-arg `[a, b]` and 3-arg `[ctx, a, b]` prefix-indexed functions) whose compared
   parameters have a tagged heap-ADT `.data d` shape with injective nullary tags and tagged return:
   - Block `0` executes `br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩` (`cmp rdi, rsi; je .Ltrue`
     for 2-arg, `cmp rsi, rdx; je .Ltrue` for 3-arg).
   - Block `1` (marked `cold := true` so misses fall straight through to the original body at
     block `2`) releases any owned non-immediate parameters via `l.decWrapper` (0 statements when
     parameters are borrowed or immediate; inlined automatically by `ArrayInline.inlineProgram`
     when owned) and returns `Rt.ctor0Word e.trueTag`.
   - Blocks `2 .. n + 1` are the original blocks with all labels shifted by `+2`.
2. Zero `Std.HashMap`, zero `WellFounded.fix`, zero `Array` loops, zero `partial`/`unsafe`:
   passes `IxCCTests.Recheck.Audit` and `decide +kernel` natively.
3. Soundness for both plain-RC (`Array/Sound`) and counted-cells (`CellsWholeCode`/`CellsSound`)
   is proved in `IxCC.Cfg.Rc.Proof.PtrEqReflect` and `IxCC.Cfg.Rc.Proof.PtrEq`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.PtrEq

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt CtorInfo)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (FunShapes ShapeCert)
open IxCC.Cfg.Rc.Native (Layout)

/-! ## Section 1: Kernel-Reducible Helpers & Budget Aggregation -/

/-- Structural duplicate-free check on `List Nat` (kernel-reducible, no `Decidable` search). -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupNat xs

/-- Componentwise maximum of two `(Nat × Nat)` budget pairs. -/
def mergeBudget (a b : Nat × Nat) : Nat × Nat :=
  (Nat.max a.1 b.1, Nat.max a.2 b.2)

/-- Aggregate `Option (Nat × Nat)` budgets across a list, short-circuiting on `none`.
Nested `match` (rather than a 2-scrutinee `match`) guarantees strict call-by-value compilation
never evaluates `checkAllBudget f rest` after `f x` returns `none`. -/
def checkAllBudget {α : Type} (f : α → Option (Nat × Nat)) : List α → Option (Nat × Nat)
  | [] => some (0, 0)
  | x :: rest =>
    match f x with
    | none => none
    | some b1 =>
      match checkAllBudget f rest with
      | none => none
      | some b2 => some (mergeBudget b1 b2)

/-! ## Section 2: Candidate Specification & Case-Alt Lookup -/

/-- A candidate reflexive-equality function `(fid, trueCtor, sccRank, prefixLen)`.
`sccRank` orders call-graph SCCs so callees in earlier SCCs have strictly smaller `sccRank`,
while same-SCC / recursive calls require strictly smaller `ctorDepth`. -/
structure PtrEqCand where
  fid : FunId
  trueCtor : CtorKey
  sccRank : Nat := 0
  prefixLen : Nat := 0
  natMeasure : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Find the arm body matching constructor key `k` in `alts` with fallback `d`. -/
def findAlt (alts : List Alt) (d : Option Code) (k : CtorKey) : Option Code :=
  match alts with
  | [] => d
  | .mk k' b :: rest => if k' == k then some b else findAlt rest d k

/-! ## Section 3: Pure Helper Recognizers (`pureUnary`, `decide`, `Bool.and`) -/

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
def projInBoundsCoreAux (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (bound : List Var) (kc : List (Var × CtorKey)) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  if !bound.contains x then false
  else
    match fsh.var x with
    | .data dx =>
      match cert.data? dx with
      | some D =>
        match D.ctors.find? (·.1 == c) with
        | some (_, fl) =>
          decide (i < fl.length) &&
          (kc.any (fun p => p.1 == x && p.2 == c) || D.ctors.length == 1)
        | none => false
      | none => false
    | .natLt _ | .nat | .word _ =>
      allowNatRec &&
      kc.any (fun p => p.1 == x && p.2 == c) &&
      P.known.natSucc == some c && P.known.natZero != some c && i == 0
    | _ => false

/-- Whether `(x, c, i)` is guaranteed to succeed as a projection on any shape-valid value. -/
def projInBoundsCore (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (bound : List Var) (kc : List (Var × CtorKey)) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  projInBoundsCoreAux true P cert fsh bound kc x c i

/-- Non-recursive join-point snapshots for `checkPureUnaryStats`. -/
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
def checkPureUnaryStats (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes) :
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
        let step := if ci.key == .arr then as.length + 1 else 1
        (checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z))
          ((z, ci.key) :: kc.filter (·.1 != z)) k).map fun (clk, gain) => (clk, gain + step)
      else none
    | .bind z (.proj x ck i) k =>
      if projInBoundsCore P cert fsh bnd kc x ck i ||
         (bnd.contains x && P.known.natSucc != some ck && P.known.natZero != some ck) then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.prim (.word _ .toNat) [.var u]) k =>
      if bnd.contains u then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.prim (.arr .toList) [.var u]) k =>
      if bnd.contains u && (Fir.listCtors P.ctors P.known).isSome then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.prim (.arr .size) [.var u]) k =>
      if bnd.contains u then
        checkPureUnaryStats P cert fsh fuel ujps (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k
      else none
    | .bind z (.call h [.var x]) k =>
      if bnd.contains x then
        match P.fun? h with
        | some hfd =>
          match hfd.params with
          | [(hp, _)] =>
            match checkPureUnaryStats P cert (cert.fn h) fuel [] [hp] [] hfd.body with
            | none => none
            | some (clkH, gainH) =>
              match checkPureUnaryStats P cert fsh fuel ujps
                  (z :: bnd.filter (· != z)) (kc.filter (·.1 != z)) k with
              | none => none
              | some (clkK, gainK) =>
                some (Nat.max (clkH + 1) clkK, gainH + gainK)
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
        if ps.length == as.length && nodupNat ps && as.all (argBoundList bnd) then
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
          let ksOpt :=
            match shapeCtorKeys? cert (fsh.var x) with
            | some ks => some ks
            | none => if d.isNone then some (alts.map (·.key)) else none
          match ksOpt with
          | some ks =>
            checkAllBudget (fun ck =>
              match findAlt alts d ck with
              | some arm => checkPureUnaryStats P cert fsh fuel ujps bnd ((x, ck) :: kc) arm
              | none => none) ks
          | none => none
    | _ => none

def checkPureUnaryCode (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (fuel : Nat) (ujps : UnaryJpEnv) (bnd : List Var) (kc : List (Var × CtorKey)) (c : Code) : Bool :=
  (checkPureUnaryStats P cert fsh fuel ujps bnd kc c).isSome

def checkPureUnaryFunStats (P : Fir.Program) (cert : ShapeCert) (g : FunId) : Option (Nat × Nat) :=
  match P.fun? g with
  | some fd =>
    match fd.params with
    | [(p, _)] =>
      (checkPureUnaryStats P cert (cert.fn g) (fd.body.size + 32) [] [p] [] fd.body).map
        fun (clk, gain) => (clk + 1, gain)
    | _ => none
  | none => none

def checkPureUnaryFun (P : Fir.Program) (cert : ShapeCert) (g : FunId) : Bool :=
  (checkPureUnaryFunStats P cert g).isSome

def isRetVar (p : Var) : Code → Bool
  | .ret (.var r) => r == p
  | _ => false

/-- Whether `g` is a 1-arg converter (e.g. `decide`) mapping `inTrue` to `outTrue`. -/
def checkDecideFun (P : Fir.Program) (g : FunId) (inTrue outTrue : CtorKey) : Bool :=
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
def checkBoolAndFun (P : Fir.Program) (g : FunId) (bt : CtorKey) : Bool :=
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

/-! ## Section 4: Abstract Reflexivity Interpreter (`SymVal`, `ReflEnv`, `checkReflCodeAux`) -/

inductive SymVal where
  | var (v : Var)
  | lit (l : IxCC.Lam.Lit)
  | erased
  | proj (base : SymVal) (c : CtorKey) (i : Nat)
  | ctor (k : CtorKey) (fs : List SymVal)
  | prim (op : IxCC.Lam.Prim) (args : List SymVal)
  deriving Inhabited

mutual
def SymVal.depth : SymVal → Nat
  | .var _ | .lit _ | .erased => 0
  | .proj b _ _ => 1 + b.depth
  | .ctor _ fs => 1 + SymVal.depthList fs
  | .prim _ as => 1 + SymVal.depthList as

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
  | .prim _ as => SymVal.usesOnlyList keep as

def SymVal.usesOnlyList (keep : Var → Bool) : List SymVal → Bool
  | [] => true
  | s :: rest => s.usesOnly keep && SymVal.usesOnlyList keep rest
end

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
  | .prim op₁ as₁, .prim op₂ as₂ =>
    op₁ == op₂ && SymVal.equivList bound eqPairs as₁ as₂
  | _, _ => false

def SymVal.equivList (bound : List Var) (eqPairs : List (Var × Var)) :
    List SymVal → List SymVal → Bool
  | [], [] => true
  | s₁ :: r₁, s₂ :: r₂ =>
    SymVal.equiv bound eqPairs s₁ s₂ && SymVal.equivList bound eqPairs r₁ r₂
  | _, _ => false
end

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
  sizeOffsets : List (Var × Nat) := []
  leMeasure : List Var := []
  ltMeasure : List Var := []
  deriving Inhabited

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
  sizeOffsets := env.sizeOffsets.filter fun p => p.1 != z
  leMeasure := env.leMeasure.filter (· != z)
  ltMeasure := env.ltMeasure.filter (· != z)

def ReflEnv.findDepthOffset? (env : ReflEnv) (x : Var) : Option Nat :=
  (env.depthOffsets.find? fun p => p.1 == x).map Prod.snd

def ReflEnv.findSizeOffset? (env : ReflEnv) (x : Var) : Option Nat :=
  (env.sizeOffsets.find? fun p => p.1 == x).map Prod.snd

def ReflEnv.argSizeOffset? (env : ReflEnv) : Arg → Option Nat
  | .var u => env.findSizeOffset? u
  | _ => none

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

def ReflEnv.findKnownCtorConst? (fsh : FunShapes) (env : ReflEnv) (x : Var) : Option CtorKey :=
  match env.findCtorConst? x with
  | some tc => some tc
  | none =>
    if isEnumShape (fsh.var x) then env.findEqKnownCtor? x
    else none

def projInBoundsAux (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (env : ReflEnv) (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  projInBoundsCoreAux allowNatRec P cert fsh env.bound env.knownCtor x c i

def isNatValShape : Shape → Bool
  | .nat | .natLt _ | .word _ => true
  | _ => false

def ReflEnv.isKnownNat (fsh : FunShapes) (env : ReflEnv) (x : Var) : Bool :=
  isNatValShape (fsh.var x) || env.natVars.contains x

def isProjNatVal (P : Fir.Program) (cert : ShapeCert) (fsh : FunShapes)
    (x : Var) (c : CtorKey) (i : Nat) : Bool :=
  match Fir.Shape.projShape P cert fsh x c i with
  | some σ => isNatValShape σ
  | none => false

/-- Pure deterministic primitives tracked symbolically inside `SymVal.prim`. -/
def isSymPrim : IxCC.Lam.Prim → Bool
  | .arr .size | .arr .get | .arr .toList | .natBlt | .natBeq | .natBle
  | .word _ .toNat => true
  | _ => false

/-- Reflexive boolean comparison primitives (`x == x` is always `true` when well-typed). -/
def isReflBoolPrim : IxCC.Lam.Prim → Bool
  | .natBeq | .natBle => true
  | _ => false

/-- Whether `(a, i)` is proven in-bounds for `.arr .get` by an earlier `natBlt i (arr.size a)`
check whose result is known to be `P.known.boolTrue` (distinct from `P.known.boolFalse`). -/
def arrGetInBounds (P : Fir.Program) (env : ReflEnv) (a i : Arg) : Bool :=
  match P.known.boolTrue with
  | none => false
  | some bt =>
    P.known.boolFalse != some bt &&
    let sa := env.argSym a
    let si := env.argSym i
    env.knownCtor.any fun (b, ck) =>
      ck == bt &&
      match env.findSym? b with
      | some (.prim .natBlt [si', .prim (.arr .size) [sa']]) =>
        SymVal.equiv env.bound env.eqPairs si si' &&
        SymVal.equiv env.bound env.eqPairs sa sa'
      | _ => false

/-- Whether `(.prim op as)` is safe to track symbolically without risking `.trap`:
all `isSymPrim` ops except `.arr .get` are trap-free; `.arr .get` requires `arrGetInBounds`. -/
def symPrimSafe (P : Fir.Program) (env : ReflEnv) (op : IxCC.Lam.Prim) (as : List Arg) : Bool :=
  match op, as with
  | .arr .get, [a, i] => arrGetInBounds P env a i
  | .arr .get, _ => false
  | _, _ => isSymPrim op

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

def checkReflEqArgPair (allowNatRec : Bool) (fsh : FunShapes) (env : ReflEnv) : Arg → Arg → Bool
  | .var x, .var y =>
    env.isEqPair x y && (!allowNatRec || env.isKnownNat fsh x || env.isKnownNat fsh y)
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

def argBound (env : ReflEnv) : Arg → Bool
  | .var u => env.bound.contains u
  | .lit _ | .erased => true

def ctorSym? (env : ReflEnv) (z : Var) (k : CtorKey) (as : List Arg) : Option SymVal :=
  let sfs := as.map env.argSym
  if sfs.all (fun s => decide (s.depth < 7) && s.usesOnly (· != z)) then
    some (.ctor k sfs)
  else none

def primSym? (env : ReflEnv) (z : Var) (op : IxCC.Lam.Prim) (as : List Arg) : Option SymVal :=
  let sfs := as.map env.argSym
  if sfs.all (fun s => decide (s.depth < 7) && s.usesOnly (· != z)) then
    some (.prim op sfs)
  else none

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

def findDecideOut? (P : Fir.Program) (fsh : FunShapes) (retTrue : CtorKey) (g : FunId)
    (env : ReflEnv) (x : Var) : Option CtorKey :=
  match env.findKnownCtorConst? fsh x with
  | some tcx =>
    if checkDecideFun P g tcx retTrue then some retTrue
    else match P.known.boolTrue with
      | some bt => if checkDecideFun P g tcx bt then some bt else none
      | none => none
  | none => none

def checkCandCallArgsAux (allowNatRec myNatMeasure : Bool) (cands : List PtrEqCand) (myRank : Nat)
    (env : ReflEnv) (g : FunId) (as : List Arg) : Option (CtorKey × Option Nat) :=
  match cands.find? (fun c => c.fid == g) with
  | none => none
  | some cand =>
    if as.length == cand.prefixLen + 2 then
      if cand.natMeasure then
        if allowNatRec || cand.prefixLen != 1 then none
        else
          match as with
          | [.var m, .var x, .var y] =>
            if env.bound.contains m && env.isEqPair x y then
              if cand.sccRank < myRank && !myNatMeasure then
                match env.findSizeOffset? m with
                | some δ => some (cand.trueCtor, some δ)
                | none => none
              else if cand.sccRank == myRank && myNatMeasure && env.ltMeasure.contains m then
                some (cand.trueCtor, none)
              else none
            else none
          | _ => none
      else if myNatMeasure then none
      else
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
  let sizeOffs' := match env.findSizeOffset? u with
    | some d => (z, d) :: env0.sizeOffsets
    | none => env0.sizeOffsets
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
    depthOffsets := depthOffs'
    sizeOffsets := sizeOffs'
    leMeasure := if env.leMeasure.contains u then z :: env0.leMeasure else env0.leMeasure
    ltMeasure := if env.ltMeasure.contains u then z :: env0.ltMeasure else env0.ltMeasure }

abbrev JpEnv := List (JoinId × List Var × Code × ReflEnv × List Var)

def shadowJp (z : Var) (jps : JpEnv) : JpEnv :=
  jps.map fun (j, ps, b, e, sh) => (j, ps, b, e, z :: sh)

def shadowJpList (ps : List Var) (jps : JpEnv) : JpEnv :=
  ps.foldl (fun acc p => shadowJp p acc) jps

def lookupJpEnv (j : JoinId) :
    JpEnv → Option ((List Var × Code × ReflEnv × List Var) × JpEnv)
  | [] => none
  | (j', ps, b, env0, sh) :: rest =>
    if j' == j then some ((ps, b, env0, sh), rest) else lookupJpEnv j rest

def jpKeepOuter (env0 : ReflEnv) (shadowed ps : List Var) (v : Var) : Bool :=
  env0.bound.contains v && !shadowed.contains v && !ps.contains v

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
      | .var u => (callerEnv.findEqKnownCtor? u).map fun k => (p, k)
      | _ => none) ++
    ((env0.bound.filter keepOuter).filterMap fun v =>
      (callerEnv.findEqKnownCtor? v).map fun k => (v, k)) ++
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
  let newSizeOffsets :=
    (pvs.filterMap fun (p, a) =>
      (callerEnv.argSizeOffset? a).map (p, ·)) ++
    (callerEnv.sizeOffsets.filter fun q => keepOuter q.1) ++
    env1.sizeOffsets
  let newLeMeasure :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u => if callerEnv.leMeasure.contains u then some p else none
      | _ => none) ++ env1.leMeasure
  let newLtMeasure :=
    (pvs.filterMap fun (p, a) =>
      match a with
      | .var u => if callerEnv.ltMeasure.contains u then some p else none
      | _ => none) ++ env1.ltMeasure
  { env1 with
    bound := newBound
    eqPairs := newEq
    leRoot := newLe
    ltRoot := newLt
    knownCtor := newKnownCtor
    ctorConst := newCtorConst
    syms := newSyms
    natVars := newNatVars
    depthOffsets := newDepthOffsets
    sizeOffsets := newSizeOffsets
    leMeasure := newLeMeasure
    ltMeasure := newLtMeasure }

def checkReflCodeAux (allowNatRec myNatMeasure : Bool) (P : Fir.Program) (cert : ShapeCert)
    (cands : List PtrEqCand) (myRank : Nat) (fsh : FunShapes) (retTrue : CtorKey) :
    Nat → JpEnv → ReflEnv → Code → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, jps, env, c =>
    match c with
    | .ret (.var z) => if env.findKnownCtorConst? fsh z == some retTrue then some (0, 0) else none
    | .ret _ => none
    | .trap => none
    | .tcall g as =>
      match checkCandCallArgsAux allowNatRec myNatMeasure cands myRank env g as with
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
      else checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
        ((j, ps, b, env, []) :: jps) env k
    | .jmp j as =>
      match lookupJpEnv j jps with
      | some ((ps, b, env0, sh), rest) =>
        if ps.length == as.length && nodupNat ps && as.all (argBound env) then
          let env' := bindJpArgs fsh env ps as env0 sh
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel
            (shadowJpList ps rest) env' b
        else none
      | none => none
    | .case x alts d =>
      match env.findKnownCtorConst? fsh x with
      | some tc =>
        match findAlt alts d tc with
        | some arm =>
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps env arm
        | none => none
      | none =>
        match env.findEqKnownCtor? x with
        | some k =>
          match findAlt alts d k with
          | some arm =>
            let env' := { env with knownCtor := (x, k) :: env.knownCtor }
            checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps env' arm
          | none => none
        | none =>
          if !env.bound.contains x then none
          else
            let ksOpt :=
              match shapeCtorKeys? cert (fsh.var x) with
              | some ks => some ks
              | none =>
                if !allowNatRec && d.isNone then some (alts.map (·.key)) else none
            match ksOpt with
            | some ks =>
              checkAllBudget (fun k =>
                match findAlt alts d k with
                | some arm =>
                  let env' := { env with knownCtor := (x, k) :: env.knownCtor }
                  checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps env' arm
                | none => none) ks
            | none =>
              if (allowNatRec && env.isKnownNat fsh x) ||
                 (myNatMeasure && (env.leMeasure.contains x || env.ltMeasure.contains x)) then
                match P.known.natZero, P.known.natSucc with
                | some kz, some ks =>
                  match (match findAlt alts d kz with
                    | some arm =>
                      checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps
                        { env with knownCtor := (x, kz) :: env.knownCtor } arm
                    | none => none),
                    (match findAlt alts d ks with
                    | some arm =>
                      checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps
                        { env with knownCtor := (x, ks) :: env.knownCtor } arm
                    | none => none) with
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
        else checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps'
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
        checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
      | .arg .erased =>
        let env' := {
          env0 with
          bound := z :: env0.bound
          syms := (z, .erased) :: env0.syms
          depthOffsets := (z, 0) :: env0.depthOffsets
        }
        checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
      | .ctor ci as =>
        if as.length != ci.arity || !as.all (argBound env) then none
        else
          let syms' := match ctorSym? env z ci.key as with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let step := if ci.key == .arr then as.length + 1 else 1
          let depthOffs' := match listMaxOpt (as.map env.argDepthOffset?) with
            | some d => (z, d + step) :: env0.depthOffsets
            | none => env0.depthOffsets
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            knownCtor := (z, ci.key) :: env0.knownCtor
            ctorConst := if as.isEmpty then (z, ci.key) :: env0.ctorConst else env0.ctorConst
            syms := syms'
            depthOffsets := depthOffs'
          }
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
      | .proj x c i =>
        let isMeasSucc := myNatMeasure && !allowNatRec &&
          P.known.natSucc == some c && P.known.natZero != some c && i == 0 &&
          (env.leMeasure.contains x || env.ltMeasure.contains x)
        let projOk := projInBoundsAux allowNatRec P cert fsh env x c i ||
          (!allowNatRec && env.bound.contains x &&
            P.known.natSucc != some c && P.known.natZero != some c) ||
          isMeasSucc
        if !projOk then none
        else
          let isLt := !isMeasSucc && (env.ltRoot.contains x || env.leRoot.contains x)
          let extraEq := env0.projs.filterMap fun p =>
            if p.2.2.1 == c && p.2.2.2 == i && env.isEqPair x p.2.1 then some (z, p.1) else none
          let syms' := match projSym? env z x c i with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let depthOffs' :=
            if isMeasSucc then (z, 0) :: env0.depthOffsets
            else if isLt && !allowNatRec then (z, 0) :: env0.depthOffsets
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
            natVars := if isMeasSucc || isProjNatVal P cert fsh x c i then z :: env0.natVars else env0.natVars
            depthOffsets := depthOffs'
            leMeasure := if isMeasSucc then z :: env0.leMeasure else env0.leMeasure
            ltMeasure := if isMeasSucc then z :: env0.ltMeasure else env0.ltMeasure
          }
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
      | .prim (.word w .toNat) [.var u] =>
        if env.bound.contains u && (!allowNatRec || isWordBoundShape w (fsh.var u)) then
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps'
            (bindAliasEnv env z u true) k
        else none
      | .prim (.arr .toList) [.var u] =>
        if !allowNatRec && env.bound.contains u && (Fir.listCtors P.ctors P.known).isSome then
          let syms' := match primSym? env z (.arr .toList) [.var u] with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let depthOffs' := match env.findDepthOffset? u with
            | some d => (z, d) :: env0.depthOffsets
            | none => env0.depthOffsets
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            leRoot := if env.leRoot.contains u then z :: env0.leRoot else env0.leRoot
            ltRoot := if env.ltRoot.contains u then z :: env0.ltRoot else env0.ltRoot
            syms := syms'
            depthOffsets := depthOffs'
          }
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
        else none
      | .prim (.arr .size) [.var u] =>
        if !allowNatRec && env.bound.contains u then
          let syms' := match primSym? env z (.arr .size) [.var u] with
            | some sv => (z, sv) :: env0.syms
            | none => env0.syms
          let sizeOffs' :=
            if env.leRoot.contains u || env.ltRoot.contains u then (z, 0) :: env0.sizeOffsets
            else match env.findDepthOffset? u with
              | some d => (z, d) :: env0.sizeOffsets
              | none => env0.sizeOffsets
          let env' : ReflEnv := {
            env0 with
            bound := z :: env0.bound
            syms := syms'
            natVars := z :: env0.natVars
            depthOffsets := (z, 0) :: env0.depthOffsets
            sizeOffsets := sizeOffs'
          }
          checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
        else none
      | .prim op as =>
        match as with
        | [a1, a2] =>
          if (if allowNatRec then (op == .natBeq || op == .natBle) else isReflBoolPrim op) &&
             checkReflEqArgPair allowNatRec fsh env a1 a2 then
            match P.known.boolTrue with
            | some bt =>
              if (P.ctorInfo? bt).isSome then
                let env' := {
                  env0 with
                  bound := z :: env0.bound
                  ctorConst := (z, bt) :: env0.ctorConst
                  depthOffsets := (z, 1) :: env0.depthOffsets
                }
                checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
              else none
            | none => none
          else if !allowNatRec && symPrimSafe P env op as && as.all (argBound env) then
            let syms' := match primSym? env z op as with
              | some sv => (z, sv) :: env0.syms
              | none => env0.syms
            let env' := {
              env0 with
              bound := z :: env0.bound
              syms := syms'
            }
            checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
          else none
        | _ =>
          if !allowNatRec && symPrimSafe P env op as && as.all (argBound env) then
            let syms' := match primSym? env z op as with
              | some sv => (z, sv) :: env0.syms
              | none => env0.syms
            let env' := {
              env0 with
              bound := z :: env0.bound
              syms := syms'
            }
            checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k
          else none
      | .call g as =>
        match checkCandCallArgsAux allowNatRec myNatMeasure cands myRank env g as with
        | some (tc, oGain) =>
          let env' := {
            env0 with
            bound := z :: env0.bound
            ctorConst := (z, tc) :: env0.ctorConst
            depthOffsets := (z, 1) :: env0.depthOffsets
          }
          (checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k).map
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
                (checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k).map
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
              (checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k).map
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
                  (checkReflCodeAux allowNatRec myNatMeasure P cert cands myRank fsh retTrue fuel jps' env' k).map
                    (mergeBudget (0, uClk))
                | none => none
              else none
          | _ => none

def initDepthOffsets (fsh : FunShapes) (pvars : List Var) (prefixLen : Nat) (pa pb : Var) :
    List (Var × Nat) :=
  (pa, 0) :: (pb, 0) ::
    (pvars.take prefixLen).filterMap fun p =>
      if isNatValShape (fsh.var p) || fsh.var p == .irr then some (p, 0)
      else if isEnumShape (fsh.var p) then some (p, 1)
      else none

def checkReflFunAux (allowNatRec : Bool) (P : Fir.Program) (cert : ShapeCert)
    (cands : List PtrEqCand) (cand : PtrEqCand) : Option (Nat × Nat) :=
  match P.fun? cand.fid with
  | some fd =>
    let pvars := fd.params.map Prod.fst
    if cand.fid < P.size &&
       fd.params.length == cand.prefixLen + 2 &&
       nodupNat pvars &&
       (allowNatRec || decide (cand.sccRank < cands.length)) &&
       (!cand.natMeasure || (!allowNatRec && cand.prefixLen == 1)) then
      match pvars.drop cand.prefixLen with
      | [pa, pb] =>
        let fsh := cert.fn cand.fid
        let initMeas := if cand.natMeasure then pvars.take 1 else []
        let initEnv : ReflEnv := {
          bound := pvars
          eqPairs := [(pa, pb)]
          leRoot := if cand.natMeasure then [] else [pa, pb]
          depthOffsets := if cand.natMeasure then [] else initDepthOffsets fsh pvars cand.prefixLen pa pb
          leMeasure := initMeas
        }
        checkReflCodeAux allowNatRec cand.natMeasure P cert cands cand.sccRank fsh cand.trueCtor
          (fd.body.size + 32) [] initEnv fd.body
      | _ => none
    else none
  | none => none

def checkReflFunCtorBounded (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand)
    (cand : PtrEqCand) : Bool :=
  (checkReflFunAux false P cert cands cand).isSome

def checkReflEqProgramCtorBounded (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand) : Bool :=
  cands.all (checkReflFunCtorBounded P cert cands)

def ptrStatsOf (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand) : Nat × Nat :=
  (checkAllBudget (checkReflFunAux false P cert cands) cands).getD (0, 0)

def maxCandRank (cands : List PtrEqCand) : Nat :=
  cands.foldl (fun m c => Nat.max m c.sccRank) 0

def ptrSlopeOf (_P : Fir.Program) (_cert : ShapeCert) (cands : List PtrEqCand) : Nat :=
  if cands.isEmpty then 0 else 1

def ptrSlackOf (P : Fir.Program) (cert : ShapeCert) (cands : List PtrEqCand) : Nat :=
  if cands.isEmpty then 0
  else
    let stats := ptrStatsOf P cert cands
    (stats.1 + 1) * maxCandRank cands + stats.2 + 1

/-! ## Section 5: Fail-Closed Automatic Candidate Discovery -/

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
      let fresh := nexts.foldl
        (fun acc v => if visited.contains v || acc.contains v then acc else v :: acc) []
      go n fresh (fresh ++ visited)

private def assignSccRanks (P : Fir.Program) (cands : List PtrEqCand) : List PtrEqCand :=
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

private def pruneCandsCtorBounded (P : Fir.Program) (cert : ShapeCert) :
    Nat → List PtrEqCand → List PtrEqCand
  | 0, cands => cands
  | fuel + 1, cands =>
    let ranked := assignSccRanks P cands
    let kept := ranked.filter (checkReflFunCtorBounded P cert ranked)
    if kept.length == cands.length then kept
    else pruneCandsCtorBounded P cert fuel kept

private def dedupByFid : List PtrEqCand → List PtrEqCand
  | [] => []
  | c :: rest =>
    if rest.any (·.fid == c.fid) then dedupByFid rest else c :: dedupByFid rest

private def guardReflCandsCtorBounded (P : Fir.Program) (cert : ShapeCert)
    (cands : List PtrEqCand) : List PtrEqCand :=
  if checkReflEqProgramCtorBounded P cert cands then cands else []

/-- Whether a 3-arg function's body matches its first parameter `p0` on `Nat.zero`/`Nat.succ`
(a bounded `Nat`-countdown loop over equal values, e.g. `bytesEqRev`). -/
def isNatMeasureBody (P : Fir.Program) (pvars : List Var) (body : Code) : Bool :=
  match pvars, body with
  | [p0, _, _], .case x alts d =>
    x == p0 &&
    match P.known.natZero, P.known.natSucc with
    | some kz, some ks => (findAlt alts d kz).isSome && (findAlt alts d ks).isSome
    | _, _ => false
  | _, _ => false

mutual
private def codeJpCount : Code → Nat
  | .bind _ _ k => codeJpCount k
  | .jp _ _ _ b k => 1 + codeJpCount b + codeJpCount k
  | .case _ alts d => altsJpCount alts + optJpCount d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => 0

private def altsJpCount : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => codeJpCount b + altsJpCount rest

private def optJpCount : Option Code → Nat
  | none => 0
  | some c => codeJpCount c
end

/-- Automatic, fail-closed discovery of all ctor-depth-bounded certified reflexive equality
functions in `(P, cert)` (covering both 2-arg `[a, b]` and 3-arg `[ctx, a, b]` functions,
plus bounded 3-arg `Nat`-countdown array-equality helpers). Skips functions with more than
12 join points so `checkReflCodeAux` never hits exponential path explosion on large derived
`DecidableEq` decision DAGs (soundness holds unconditionally via `guardReflCandsCtorBounded_sound`). -/
def discoverPtrEqCandsCtorBounded (P : Fir.Program) (cert : ShapeCert) : List PtrEqCand :=
  let seeds : List PtrEqCand :=
    P.funList.flatMap fun (fid, fd) =>
      let pvars := fd.params.map Prod.fst
      let okArity := fd.params.length == 2 || fd.params.length == 3
      if fid < P.size && okArity && nodupNat pvars && codeJpCount fd.body ≤ 12 then
        let pfxLen := fd.params.length - 2
        let isNatMeas := pfxLen == 1 && isNatMeasureBody P pvars fd.body
        match pvars.drop pfxLen with
        | [_, _] =>
          match (cert.fn fid).ret with
          | .enum ind =>
            match cert.enum? ind with
            | some ks =>
              let ordered := match P.known.boolTrue with
                | some bt => if ks.contains bt then bt :: ks.filter (· != bt) else ks
                | none => ks
              ordered.map fun tc =>
                { fid, trueCtor := tc, sccRank := 0, prefixLen := pfxLen, natMeasure := isNatMeas }
            | none => []
          | _ => []
        | _ => []
      else []
  let pruned := pruneCandsCtorBounded P cert (seeds.length + 1) seeds
  let unique := assignSccRanks P (dedupByFid pruned)
  let final := pruneCandsCtorBounded P cert (unique.length + 1) unique
  guardReflCandsCtorBounded P cert final

private theorem guardReflCandsCtorBounded_sound (P : Fir.Program) (cert : ShapeCert)
    (cands : List PtrEqCand) :
    checkReflEqProgramCtorBounded P cert (guardReflCandsCtorBounded P cert cands) = true := by
  unfold guardReflCandsCtorBounded
  split
  · assumption
  · rfl

theorem discoverPtrEqCandsCtorBounded_sound (P : Fir.Program) (cert : ShapeCert) :
    checkReflEqProgramCtorBounded P cert (discoverPtrEqCandsCtorBounded P cert) = true :=
  guardReflCandsCtorBounded_sound P cert _

/-! ## Section 6: x86-64 Eligibility Checks, Plan Construction & Clock Scale -/

mutual
/-- Every non-array constructor literal in `c` matches `F.ctorInfo?` verbatim. -/
def codeCtorsTableOk (F : Fir.Program) : Code → Bool
  | .bind _ (.ctor ci _) k =>
    (ci.key == .arr || F.ctorInfo? ci.key == some ci) && codeCtorsTableOk F k
  | .bind _ _ k => codeCtorsTableOk F k
  | .jp _ _ _ b k => codeCtorsTableOk F b && codeCtorsTableOk F k
  | .case _ alts d => altsCtorsTableOk F alts && optCtorsTableOk F d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def altsCtorsTableOk (F : Fir.Program) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeCtorsTableOk F b && altsCtorsTableOk F rest

def optCtorsTableOk (F : Fir.Program) : Option Code → Bool
  | none => true
  | some c => codeCtorsTableOk F c
end

/-- Every non-array constructor literal in every function of `F` matches `F.ctorInfo?`. -/
def programCtorsTableOk (F : Fir.Program) : Bool :=
  F.funs.toList.all fun (_, fd) => codeCtorsTableOk F fd.body

/-- Nullary constructor tag of `k` in `F`, excluding reserved array and `Nat` keys. -/
def ctorNullaryTag? (F : Fir.Program) (k : CtorKey) : Option Nat :=
  if k == .arr || F.known.natZero == some k || F.known.natSucc == some k then none
  else
    match F.ctorInfo? k with
    | some ci =>
      if ci.arity == 0 && ci.fieldless && decide (ci.tag ≤ Rt.maxTag) then some ci.tag else none
    | none => none

/-- Pairwise tag injectivity across all nullary constructors in `ks`. -/
def nullaryTagsInjective (F : Fir.Program) : List CtorKey → Bool
  | [] => true
  | k :: rest =>
    match ctorNullaryTag? F k with
    | none => false
    | some t =>
      rest.all (fun k' =>
        k' == k ||
        match ctorNullaryTag? F k' with
        | some t' => t' != t
        | none => false) &&
      nullaryTagsInjective F rest

/-- Whether data shape `d` is a heap-boxed ADT (at least one non-nullary constructor), has no
reserved/Nat keys, and assigns pairwise distinct immediate tags to all its nullary constructors. -/
def dataWordInj (F : Fir.Program) (cert : ShapeCert) (d : Nat) : Bool :=
  match cert.data? d with
  | none => false
  | some D =>
    D.ctors.any (fun (_, fl) => !fl.isEmpty) &&
    D.ctors.all (fun (k, _) =>
      k != .arr && F.known.natZero != some k && F.known.natSucc != some k) &&
    let nullaryKeys := D.ctors.filterMap fun (k, fl) => if fl.isEmpty then some k else none
    nullaryTagsInjective F nullaryKeys

/-- Shapes guaranteed to be represented by non-heap (immediate/erased) values at runtime,
requiring no `dec` when owned on the fast path. -/
def isGuaranteedImmShape (F : Fir.Program) (cert : ShapeCert) : Shape → Bool
  | .irr => true
  | .enum ind =>
    match cert.enum? ind with
    | some ks => ks.all fun k => (ctorNullaryTag? F k).isSome
    | none => false
  | _ => false

/-- Certified x86-64 `ptrEq` entry guard specification for one source function. -/
structure PtrEqEntry where
  fid : FunId
  prefixLen : Nat
  trueCtor : CtorKey
  trueTag : Nat
  /-- Parameter indices (`< prefixLen + 2`) that are owned, tagged, and not guaranteed immediate,
  so they must be released via `l.decWrapper` on the fast-path block before returning `true`. -/
  ownedTaggedIdx : List Nat
  /-- Whether the FIR body contains a syntactic self-tail call `.tcall fid _`, enabling the
  loop-header guard at Block `1` so both entry and self-tail-call backedges hit `ptrEq`. -/
  hasSelfTail : Bool := false
  deriving DecidableEq, Repr, Inhabited

mutual
/-- Whether `c` contains a syntactic self-tail call `.tcall fid _`. -/
def codeHasSelfTail (fid : FunId) : Code → Bool
  | .tcall g _ => g == fid
  | .bind _ _ k => codeHasSelfTail fid k
  | .jp _ _ _ b k => codeHasSelfTail fid b || codeHasSelfTail fid k
  | .case _ alts d => altsHasSelfTail fid alts || optHasSelfTail fid d
  | .ret _ | .jmp _ _ | .trap => false

/-- Whether any arm body in `alts` contains a syntactic self-tail call `.tcall fid _`. -/
def altsHasSelfTail (fid : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasSelfTail fid b || altsHasSelfTail fid rest

/-- Whether an optional default body contains a syntactic self-tail call `.tcall fid _`. -/
def optHasSelfTail (fid : FunId) : Option Code → Bool
  | none => false
  | some c => codeHasSelfTail fid c
end

/-- Whether `k` is a non-reserved, non-`Nat` constructor registered in `F.ctorInfo?`. -/
def ctorKeyValidNonNat (F : Fir.Program) (k : CtorKey) : Bool :=
  k != .arr && F.known.natZero != some k && F.known.natSucc != some k &&
  (F.ctorInfo? k).isSome

/-- Shape-independent entry word-injectivity guard: succeeds when `fd.body` immediately
scrutinizes `pa` via either:
- an exhaustive `.case pa alts none` (no default!) over valid non-`Nat` constructors `ks` with at
  least one heap-boxed constructor, pairwise-injective tags across nullary constructors, and an
  exhaustive inner `.case pb alts₂ none` (with mutually injective nullary tags) on every nullary arm;
- or a projection `.bind _ (.proj pa ck _) _` on a non-fieldless, non-`Nat` constructor `ck`.

On any even machine word (`w_a = w_b`), `UnifiedAllocatorReady` already gives literal equality; on
any odd machine word (`w_a = w_b`), either `Fir.evalCall` immediately gets `.stuck` (discharged by
`Sem.Result.Refines.stuck`) or both inputs are equal nullary constructors. -/
def entryCaseWordInj (F : Fir.Program) (fd : Fir.Fun) (pa pb : Var) : Bool :=
  match fd.body with
  | .case x alts none =>
    if x != pa || alts.isEmpty then false
    else
      let ks := alts.map (·.key)
      let allValid := ks.all (ctorKeyValidNonNat F)
      let hasHeap := ks.any fun k =>
        match F.ctorInfo? k with | some ci => !ci.fieldless | none => false
      let nullKs := ks.filter fun k =>
        match F.ctorInfo? k with | some ci => ci.fieldless | none => false
      let nullArmsOk := alts.all fun alt =>
        match F.ctorInfo? alt.key with
        | some ci =>
          if !ci.fieldless then true
          else
            match alt.body with
            | .case y alts2 none =>
              y == pb && !alts2.isEmpty &&
              let ks2 := alts2.map (·.key)
              ks2.all (ctorKeyValidNonNat F) &&
              let nullKs2 := ks2.filter fun k =>
                match F.ctorInfo? k with | some ci2 => ci2.fieldless | none => false
              nullaryTagsInjective F (nullKs ++ nullKs2)
            | _ => false
        | none => false
      allValid && hasHeap && nullaryTagsInjective F nullKs && nullArmsOk
  | .bind _ (.proj x ck _) _ =>
    x == pa && ctorKeyValidNonNat F ck &&
    match F.ctorInfo? ck with | some ci => !ci.fieldless | none => false
  | _ => false

/-- Check x86-64 eligibility for one certified reflexivity candidate `cand` and build its
`PtrEqEntry`. `effL` is the effective array layout (`arrL` for plain-RC,
`NatCells.cellsLayout W arrL` for counted-cells). -/
def buildEntry? (F : Fir.Program) (effL : Raw.ArrLayout) (borrows : Own.Plain.BorrowSigs)
    (isLibrary : FunId → Bool := fun _ => false)
    (retWord : FunId → Bool := fun _ => false)
    (cand : PtrEqCand) : Option PtrEqEntry :=
  if !(cand.fid < F.size) then none
  else if cand.natMeasure then none
  else if isLibrary cand.fid then none
  else if retWord cand.fid then none
  else if F.exports.contains cand.fid then none
  else
    match F.fun? cand.fid with
    | none => none
    | some fd =>
      let pvars := fd.params.map Prod.fst
      if fd.params.length != cand.prefixLen + 2 then none
      else
        match pvars.drop cand.prefixLen with
        | [pa, pb] =>
          let fsh := effL.cert.fn cand.fid
          if effL.varWidth cand.fid pa != none || effL.varWidth cand.fid pb != none ||
             effL.retWidth cand.fid != none then none
          else
            match fsh.ret with
            | .enum retInd =>
              let wordInjOk : Bool :=
                match fsh.var pa, fsh.var pb with
                | .data da, .data db =>
                  (da == db && dataWordInj F effL.cert da) || entryCaseWordInj F fd pa pb
                | _, _ => entryCaseWordInj F fd pa pb
              if !wordInjOk then none
              else
                match effL.cert.enum? retInd with
                | none => none
                | some retKs =>
                  if !retKs.contains cand.trueCtor then none
                  else
                    match ctorNullaryTag? F cand.trueCtor with
                    | none => none
                    | some tag =>
                      let bs := borrows.getD cand.fid []
                      let ownedIdx := (pvars.zipIdx).filterMap fun (pv, idx) =>
                        if bs.getD idx false then none
                        else if (effL.varWidth cand.fid pv).isSome then none
                        else if isGuaranteedImmShape F effL.cert (fsh.var pv) then none
                        else some idx
                      some {
                        fid := cand.fid
                        prefixLen := cand.prefixLen
                        trueCtor := cand.trueCtor
                        trueTag := tag
                        ownedTaggedIdx := ownedIdx
                        hasSelfTail := codeHasSelfTail cand.fid fd.body
                      }
            | _ => none
        | _ => none

/-- Build the certified x86-64 `ptrEq` instrumentation plan for `ArrayInline.lowerNative`. -/
def buildPlan (F : Fir.Program) (effL : Raw.ArrLayout) (borrows : Own.Plain.BorrowSigs)
    (isLibrary : FunId → Bool := fun _ => false)
    (retWord : FunId → Bool := fun _ => false) : List PtrEqEntry :=
  let cands := discoverPtrEqCandsCtorBounded F effL.cert
  if cands.isEmpty then []
  else if !programCtorsTableOk F then []
  else cands.filterMap (buildEntry? F effL borrows isLibrary retWord)

/-- Look up the `PtrEqEntry` for function `f` in `plan`, if any. -/
def lookupEntry (plan : List PtrEqEntry) (f : FunId) : Option PtrEqEntry :=
  plan.find? (·.fid == f)

/-- Fir clock scale factor per Lir clock tick for a program over an arena of size `regionBytes`.
Always `≥ 1`, and equals `1` when no reflexivity candidates exist (zero overhead on `Fib`/`Tak`/`Gcd`). -/
def ptrClockScale (F : Fir.Program) (cert : ShapeCert) (regionBytes : Nat) : Nat :=
  let cands := discoverPtrEqCandsCtorBounded F cert
  if cands.isEmpty then 1
  else ptrSlopeOf F cert cands * (1 + regionBytes) + ptrSlackOf F cert cands + 1

theorem ptrClockScale_pos (F : Fir.Program) (cert : ShapeCert) (regionBytes : Nat) :
    1 ≤ ptrClockScale F cert regionBytes := by
  unfold ptrClockScale
  dsimp only
  split <;> omega

/-! ## Section 7: LIR Entry Guard Instrumentation -/

/-- Release statements emitted on the fast-path block for any owned non-immediate parameters. -/
def decStmts (decWrap : Lir.FunId) (baseReg : Lir.VReg) (params : List Lir.VReg)
    (idxs : List Nat) : List Lir.Stmt :=
  (idxs.zipIdx).filterMap fun (idx, k) =>
    (params[idx]?).map fun p => Lir.Stmt.call [baseReg + k] decWrap [.v p]

/-- Shift every outgoing edge target of a block by `+2`. -/
def shiftBlock (b : Lir.Block) : Lir.Block :=
  { b with term := Inline.relabelTerm (· + 2) b.term }

/-- Whether `fn` has an unmerged self-loop entry stub at Block `0` jumping directly to Block `1`
with `fn.params.map .v` and a matching-arity Block `1` loop header. -/
def isLoopEntry (fn : Lir.Func) : Bool :=
  match fn.blocks[0]?, fn.blocks[1]? with
  | some b0, some b1 =>
    b0.params.isEmpty && b0.body.isEmpty && !b0.cold &&
    b1.params.length == fn.params.length &&
    match b0.term with
    | .jump e => e.target == 1 && e.args == fn.params.map Lir.Arg.v
    | _ => false
  | _, _ => false

/-- Whether `e` uses the loop-header guard layout (Block `1` guard hit on both function entry and
every self-tail-call backedge) on `fn`. -/
def isLoopGuard (e : PtrEqEntry) (fn : Lir.Func) : Bool :=
  e.hasSelfTail && isLoopEntry fn

/-- Relabel target for the loop-header guard layout: fixes `0` (entry stub) and `1` (loop header),
and shifts `k ≥ 2` to `k + 2`. -/
def shiftLoopTarget (t : Lir.Label) : Lir.Label :=
  if t ≤ 1 then t else t + 2

/-- Shift every outgoing edge target of a block for the loop-header guard layout. -/
def shiftLoopBlock (b : Lir.Block) : Lir.Block :=
  { b with term := Inline.relabelTerm shiftLoopTarget b.term }

/-- Instrument a LIR source function `fn` with a certified `ptrEq` guard using `baseReg`:
- When `isLoopGuard e fn = true` (self-tail-recursive function with unmerged loop header at Block `1`):
  - Block `0`: original entry jump `jump ⟨1, fn.params.map .v⟩`
  - Block `1`: loop-header guard `br .eq .w64 (.v ga) (.v gb) ⟨2, []⟩ ⟨3, gparams.map .v⟩`
    with fresh parameters `gparams = [baseReg, ..., baseReg + n - 1]` (hit on both entry and
    every self-tail-call backedge!)
  - Block `2` (`cold := true`): optional `l.decWrapper` calls on `e.ownedTaggedIdx`, then
    `ret [.imm (Rt.ctor0Word e.trueTag)]`
  - Blocks `3 ..`: original blocks `1 ..` shifted via `shiftLoopBlock` (preserving `1 ↦ 1`).
- Otherwise (non-self-tail or merged entry):
  - Block `0`: `br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩`
  - Block `1` (`cold := true`): optional `l.decWrapper` calls on `e.ownedTaggedIdx`, then
    `ret [.imm (Rt.ctor0Word e.trueTag)]`
  - Blocks `2 ..`: original blocks shifted by `+2`. -/
def instrumentFuncAtBase (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    (fn : Lir.Func) : Lir.Func :=
  if fn.blocks.isEmpty then fn
  else
    match fn.params.drop e.prefixLen with
    | [pa, pb] =>
      if isLoopGuard e fn then
        match fn.blocks.toList with
        | b0 :: rest =>
          let n := fn.params.length
          let gparams := (List.range n).map (baseReg + ·)
          let ga := baseReg + e.prefixLen
          let gb := baseReg + e.prefixLen + 1
          let decBase := baseReg + n
          let guardBlk : Lir.Block :=
            { params := gparams
              body := #[]
              term := .br .eq .w64 (.v ga) (.v gb) ⟨2, []⟩ ⟨3, gparams.map .v⟩
              cold := false }
          let fastBlk : Lir.Block :=
            { params := []
              body := (decStmts l.decWrapper decBase gparams e.ownedTaggedIdx).toArray
              term := .ret [.imm (Rt.ctor0Word e.trueTag)]
              cold := true }
          let shifted := rest.map shiftLoopBlock
          { fn with blocks := (b0 :: guardBlk :: fastBlk :: shifted).toArray }
        | [] => fn
      else
        let b0 : Lir.Block :=
          { params := []
            body := #[]
            term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩
            cold := false }
        let b1 : Lir.Block :=
          { params := []
            body := (decStmts l.decWrapper baseReg fn.params e.ownedTaggedIdx).toArray
            term := .ret [.imm (Rt.ctor0Word e.trueTag)]
            cold := true }
        let shifted := fn.blocks.toList.map shiftBlock
        { fn with blocks := (b0 :: b1 :: shifted).toArray }
    | _ => fn

/-- Prepend the certified 2-block `ptrEq` entry guard to `fn` using `Inline.freshBase fn`. -/
def instrumentFunc (l : Layout) (e : PtrEqEntry) (fn : Lir.Func) : Lir.Func :=
  instrumentFuncAtBase l e (Inline.freshBase fn) fn

/-- Instrument function `f` at an explicit dummy-destination base register if present in `plan`. -/
def instrumentAtBase (l : Layout) (plan : List PtrEqEntry) (baseReg : Lir.VReg) (f : FunId)
    (fn : Lir.Func) : Lir.Func :=
  match lookupEntry plan f with
  | some e => instrumentFuncAtBase l e baseReg fn
  | none => fn

/-- Instrument function `f` if present in `plan`. -/
def instrumentAt (l : Layout) (plan : List PtrEqEntry) (f : FunId) (fn : Lir.Func) : Lir.Func :=
  match lookupEntry plan f with
  | some e => instrumentFunc l e fn
  | none => fn

/-- Instrument the list of lowered source functions (`0 .. funcs.length - 1`) according to `plan`. -/
def instrumentFuncs (l : Layout) (plan : List PtrEqEntry) (funcs : List Lir.Func) : List Lir.Func :=
  if plan.isEmpty then funcs
  else (funcs.zipIdx).map fun (fn, f) => instrumentAt l plan f fn

@[simp] theorem instrumentFuncAtBase_params (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    (fn : Lir.Func) :
    (instrumentFuncAtBase l e baseReg fn).params = fn.params := by
  unfold instrumentFuncAtBase
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

@[simp] theorem instrumentFuncAtBase_conv (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    (fn : Lir.Func) :
    (instrumentFuncAtBase l e baseReg fn).conv = fn.conv := by
  unfold instrumentFuncAtBase
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

@[simp] theorem instrumentFuncAtBase_results (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    (fn : Lir.Func) :
    (instrumentFuncAtBase l e baseReg fn).results = fn.results := by
  unfold instrumentFuncAtBase
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

@[simp] theorem instrumentFunc_params (l : Layout) (e : PtrEqEntry) (fn : Lir.Func) :
    (instrumentFunc l e fn).params = fn.params :=
  instrumentFuncAtBase_params l e (Inline.freshBase fn) fn

@[simp] theorem instrumentFunc_conv (l : Layout) (e : PtrEqEntry) (fn : Lir.Func) :
    (instrumentFunc l e fn).conv = fn.conv :=
  instrumentFuncAtBase_conv l e (Inline.freshBase fn) fn

@[simp] theorem instrumentFunc_results (l : Layout) (e : PtrEqEntry) (fn : Lir.Func) :
    (instrumentFunc l e fn).results = fn.results :=
  instrumentFuncAtBase_results l e (Inline.freshBase fn) fn

@[simp] theorem instrumentAtBase_params (l : Layout) (plan : List PtrEqEntry) (baseReg : Lir.VReg)
    (f : FunId) (fn : Lir.Func) :
    (instrumentAtBase l plan baseReg f fn).params = fn.params := by
  unfold instrumentAtBase
  cases lookupEntry plan f <;> simp

@[simp] theorem instrumentAtBase_conv (l : Layout) (plan : List PtrEqEntry) (baseReg : Lir.VReg)
    (f : FunId) (fn : Lir.Func) :
    (instrumentAtBase l plan baseReg f fn).conv = fn.conv := by
  unfold instrumentAtBase
  cases lookupEntry plan f <;> simp

@[simp] theorem instrumentAt_params (l : Layout) (plan : List PtrEqEntry) (f : FunId) (fn : Lir.Func) :
    (instrumentAt l plan f fn).params = fn.params := by
  unfold instrumentAt
  cases lookupEntry plan f <;> simp

@[simp] theorem instrumentAt_conv (l : Layout) (plan : List PtrEqEntry) (f : FunId) (fn : Lir.Func) :
    (instrumentAt l plan f fn).conv = fn.conv := by
  unfold instrumentAt
  cases lookupEntry plan f <;> simp

@[simp] theorem instrumentFuncs_length (l : Layout) (plan : List PtrEqEntry) (funcs : List Lir.Func) :
    (instrumentFuncs l plan funcs).length = funcs.length := by
  unfold instrumentFuncs
  split <;> simp

theorem instrumentFuncs_getElem? (l : Layout) (plan : List PtrEqEntry) (funcs : List Lir.Func)
    (f : Nat) :
    (instrumentFuncs l plan funcs)[f]? = (funcs[f]?).map (instrumentAt l plan f) := by
  cases plan with
  | nil =>
    cases h : funcs[f]? <;> simp [instrumentFuncs, instrumentAt, lookupEntry, h]
  | cons e es =>
    simp [instrumentFuncs, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

end IxCC.Cfg.Rc.PtrEq
