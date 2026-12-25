import IxCC.Fir.Syntax

/-! # Fir: a descent (termination) checker

`Descent.check P lib cert` accepts when every function of `lib` provably returns, traps or is
stuck at some clock on every argument list (`Fir.Descent.check_sound`, `Fir/Proof/Descent.lean`).
The certificate is untrusted: it names, per recursion unit, the rule its recursive sites obey,
and a rank per library function. `produce` computes one.

**Recursion units.** A function (its self `call`s and `tcall`s) and a recursive join point (the
`jmp`s from its own body, the only jumps the evaluator charges). Calls to other functions must go
to a library function of strictly lower rank, so the call graph minus self-loops is well-founded.

**Abstract values.** The walk binds each variable to a `Sym`, a fact about its value relative to
the entry values of the enclosing units. Unit `ℓ` is a *level*: level 0 is the function's entry,
and each recursive join body opens the next level. Entry values do not change while a unit's
activation runs, so a fact never goes stale; rebinding a variable overwrites its fact.

* `val (param ℓ x)`: the value is the entry value of parameter `x` of level `ℓ`;
  `val (succ ℓ x)`: that value is a `Nat` literal `n` and this one is `n + 1`;
  `val (size ℓ x)`: that value is an array and this one is its length.
* `below ℓ x`: the value is strictly smaller (`sizeOf`) than the entry value of `x` at `ℓ`. Any
  successful projection is strictly smaller than its subject: a `Nat` literal `n + 1` peels to
  `n`, a constructor value to one of its fields.
* `blt ℓ x t`: the value is the `Bool` result of `natBlt` on the entry value of `x` at `ℓ` and
  the value `t` denotes. In a `case` arm keyed by the pinned `true` (distinct from the pinned
  `false`), the walk records the path fact `lt ℓ x t`.

**Rules** (positions are indices into the unit's parameter list):

* `struct d`: argument `d` is `below ℓ xs[d]`. Measure: `sizeOf` of argument `d`.
* `upto d b`: argument `d` is `succ ℓ xs[d]`, argument `b` is `param ℓ xs[b]`, and the path
  holds `xs[d] < xs[b]`. Measure: bound minus index on `Nat` literals.
* `uptoSize d q`: as `upto`, with the bound the length of the array `xs[q]`.

The walk returns the list of failures; `check` accepts exactly when every function's list is
empty. It recurses structurally over `Code` and lists, so it is kernel-evaluable. -/

set_option autoImplicit false

namespace IxCC.Fir.Descent

open IxCC.Ixon

/-- A value named relative to a level's entry values. -/
inductive STerm where
  | param (lvl : Nat) (x : Var)
  | succ (lvl : Nat) (x : Var)
  | add (lvl : Nat) (x : Var) (k : Nat)
  | size (lvl : Nat) (x : Var)
  deriving DecidableEq, Repr, Inhabited

/-- A path fact: an arithmetic bound learned along a branch or non-recursive join guard. -/
inductive Lt where
  | lt (lvl : Nat) (x : Var) (bound : STerm)
  | ge2 (lvl : Nat) (x : Var)
  | mulCeilLt (lvl : Nat) (x : Var) (c d : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What the walk knows about a variable's value. -/
inductive Sym where
  | top
  | val (t : STerm)
  | below (lvl : Nat) (x : Var)
  | below2 (lvl : Nat) (x : Var)
  | natCeilDiv (lvl : Nat) (x : Var) (d : Nat)
  | natCeilDivP1 (lvl : Nat) (x : Var) (d : Nat)
  | natMulCeil (lvl : Nat) (x : Var) (c d : Nat)
  | natSubCeil (lvl : Nat) (x : Var) (c d : Nat)
  | blt (lvl : Nat) (x : Var) (bound : STerm)
  | bltAdd (lvl : Nat) (x : Var) (k : Nat) (bound : STerm)
  | bltConst (lvl : Nat) (x : Var) (c : Nat)
  | bltMulCeil (lvl : Nat) (x : Var) (c d : Nat)
  | boolConst (b : Bool)
  | boolImpl (pol : Bool) (fact : Lt)
  deriving DecidableEq, Repr, Inhabited

/-- The descent rule of a recursion unit. -/
inductive Rule where
  | struct (d : Nat)
  | upto (d b : Nat)
  | uptoSize (d q : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted certificate: per library function a rank and the rule of its self-recursion, per
function and join id the rule of a recursive join point, and optional boolean-parameter guards
on non-recursive join points. -/
structure Cert where
  rank : Src.NatMap Nat := .leaf
  fnRule : Src.NatMap Rule := .leaf
  jpRule : Src.NatMap (Src.NatMap Rule) := .leaf
  jpGuard : Src.NatMap (Src.NatMap (Nat × Bool × Lt)) := .leaf
  deriving Inhabited

def Cert.rankOf (c : Cert) (f : FunId) : Nat := (c.rank.get? f).getD 0

def Cert.jpRuleOf (c : Cert) (f : FunId) (j : JoinId) : Option Rule :=
  (c.jpRule.get? f).bind (·.get? j)

def Cert.jpGuardOf (c : Cert) (f : FunId) (j : JoinId) : Option (Nat × Bool × Lt) :=
  (c.jpGuard.get? f).bind (·.get? j)

/-- Why a function is refused. -/
inductive Fail where
  /-- A recursive site of the function (`none`) or of join point `j` (`some j`) obeys no rule. -/
  | site (unit : Option JoinId)
  /-- A call to a function outside the library or of rank not below the caller's. -/
  | call (g : FunId)
  /-- Duplicate parameters of a recursion unit. -/
  | params (unit : Option JoinId)
  /-- The function is not in the program. -/
  | missing
  deriving DecidableEq, Repr, Inhabited

def Fail.describe : Fail → String
  | .site none => "self-recursive call without a descent rule"
  | .site (some j) => s!"recursive jump to j{j} without a descent rule"
  | .call g => s!"call to f{g} outside the library or not of lower rank"
  | .params none => "duplicate parameters"
  | .params (some j) => s!"duplicate parameters of j{j}"
  | .missing => "function missing"

abbrev AEnv := Src.NatMap Sym

def symOf (Γ : AEnv) (x : Var) : Sym := (Γ.get? x).getD .top

def absArg (Γ : AEnv) : Arg → Sym
  | .var y => symOf Γ y
  | _ => .top

/-- The variable and constant of `y + c` or `c + y`. -/
def addConst? : List Arg → Option (Var × Nat)
  | [.var y, .lit (.nat c)] => some (y, c)
  | [.lit (.nat c), .var y] => some (y, c)
  | _ => none

/-- The variable of `y + 1` or `1 + y`. -/
def addOne? : List Arg → Option Var
  | [.var y, .lit (.nat 1)] => some y
  | [.lit (.nat 1), .var y] => some y
  | _ => none

/-- The variable and positive constant of `c * y` or `y * c`. -/
def mulConst? : List Arg → Option (Var × Nat)
  | [.lit (.nat c), .var y] => some (y, c)
  | [.var y, .lit (.nat c)] => some (y, c)
  | _ => none

def absPrim (Γ : AEnv) : Lam.Prim → List Arg → Sym
  | .natAdd, as =>
    match addConst? as with
    | some (y, k) =>
      if k = 0 then .top
      else
        match symOf Γ y with
        | .val (.param ℓ x) => if k = 1 then .val (.succ ℓ x) else .val (.add ℓ x k)
        | .below2 ℓ x => if k = 1 then .below ℓ x else .top
        | .natCeilDiv ℓ x d => if k = 1 then .natCeilDivP1 ℓ x d else .top
        | _ => .top
    | none => .top
  | .natDiv, [.var y, .lit (.nat d)] =>
    if 2 ≤ d then
      match symOf Γ y with
      | .val (.succ ℓ x) => if d = 2 then .natCeilDiv ℓ x 2 else .top
      | .val (.add ℓ x k) => if k + 1 = d then .natCeilDiv ℓ x d else .top
      | _ => .top
    else .top
  | .natMul, as =>
    match mulConst? as with
    | some (y, c) =>
      match symOf Γ y with
      | .natCeilDiv ℓ x d => .natMulCeil ℓ x c d
      | _ => .top
    | none => .top
  | .natSub, [.var y, .var z] =>
    match symOf Γ y, symOf Γ z with
    | .val (.param ℓ x), .natCeilDiv ℓ' x' d =>
      if ℓ' = ℓ ∧ x' = x ∧ 2 ≤ d then .natSubCeil ℓ x 1 d else .top
    | .val (.param ℓ x), .natMulCeil ℓ' x' c d =>
      if ℓ' = ℓ ∧ x' = x ∧ 1 ≤ c ∧ 2 ≤ d then .natSubCeil ℓ x c d else .top
    | _, _ => .top
  | .natBlt, [.var y, .var z] =>
    match symOf Γ y, symOf Γ z with
    | .val (.param ℓ x), .val t => .blt ℓ x t
    | .val (.succ ℓ x), .val t => .bltAdd ℓ x 1 t
    | .val (.add ℓ x k), .val t => .bltAdd ℓ x k t
    | .natMulCeil ℓ x c d, .val (.param ℓ' x') =>
      if ℓ' = ℓ ∧ x' = x ∧ 2 ≤ d then .bltMulCeil ℓ x c d else .top
    | _, _ => .top
  | .natBlt, [.var y, .lit (.nat c)] =>
    match symOf Γ y with
    | .val (.param ℓ x) => .bltConst ℓ x c
    | _ => .top
  | .arr .size, [.var y] =>
    match symOf Γ y with
    | .val (.param ℓ x) => .val (.size ℓ x)
    | _ => .top
  | _, _ => .top

def absRhs (K : Lam.Known) (Γ : AEnv) : Rhs → Sym
  | .arg a => absArg Γ a
  | .ctor c [] =>
    if K.boolFalse = some c.key ∧ K.boolTrue ≠ some c.key then .boolConst false
    else if K.boolTrue = some c.key ∧ K.boolFalse ≠ some c.key then .boolConst true
    else .top
  | .proj y _ _ =>
    match symOf Γ y with
    | .val (.param ℓ x) => .below ℓ x
    | .below ℓ x => .below2 ℓ x
    | .below2 ℓ x => .below2 ℓ x
    | _ => .top
  | .prim op as => absPrim Γ op as
  | .ctor .. | .call .. => .top

/-- Parameters of level `ℓ` bound to their entry values. -/
def bindSyms (Γ : AEnv) (ℓ : Nat) : List Var → AEnv
  | [] => Γ
  | p :: ps => bindSyms (Γ.insert p (.val (.param ℓ p))) ℓ ps

/-- Parameters bound to unknown values. -/
def killAll (Γ : AEnv) : List Var → AEnv
  | [] => Γ
  | p :: ps => killAll (Γ.insert p .top) ps

def argSym (Γ : AEnv) (as : List Arg) (i : Nat) : Sym :=
  match as[i]? with
  | some a => absArg Γ a
  | none => .top

def hasMulCeilFor (ℓ : Nat) (x : Var) (d : Nat) : List Lt → Bool
  | [] => false
  | .mulCeilLt ℓ' x' c d' :: rest =>
    (ℓ' == ℓ && x' == x && decide (2 ≤ c) && d' == d) || hasMulCeilFor ℓ x d rest
  | _ :: rest => hasMulCeilFor ℓ x d rest

/-- Whether `s` strictly decreases parameter `x` of level `ℓ` under path `pf`. -/
def structSymOk (ℓ : Nat) (x : Var) (pf : List Lt) : Sym → Bool
  | .below ℓ' x' => ℓ' == ℓ && x' == x
  | .below2 ℓ' x' => ℓ' == ℓ && x' == x
  | .natCeilDiv ℓ' x' d => ℓ' == ℓ && x' == x && decide (2 ≤ d) && pf.contains (.ge2 ℓ x)
  | .natCeilDivP1 ℓ' x' d =>
    ℓ' == ℓ && x' == x && decide (2 ≤ d) && pf.contains (.ge2 ℓ x) && hasMulCeilFor ℓ x d pf
  | .natSubCeil ℓ' x' c d =>
    ℓ' == ℓ && x' == x && decide (1 ≤ c) && decide (2 ≤ d) && pf.contains (.ge2 ℓ x)
  | _ => false

/-- Whether `s` equals `param ℓ x + k` for some `k ≥ 1`. -/
def succSymOk (ℓ : Nat) (x : Var) : Sym → Bool
  | .val (.succ ℓ' x') => ℓ' == ℓ && x' == x
  | .val (.add ℓ' x' k) => ℓ' == ℓ && x' == x && decide (1 ≤ k)
  | _ => false

/-- A recursive site to the unit at level `ℓ` with parameters `xs` obeys `r`. -/
def ruleOk (ℓ : Nat) (xs : List Var) (Γ : AEnv) (pf : List Lt) (as : List Arg) : Rule → Bool
  | .struct d =>
    match xs[d]? with
    | some x => structSymOk ℓ x pf (argSym Γ as d)
    | none => false
  | .upto d b =>
    match xs[d]?, xs[b]? with
    | some x, some xb =>
      succSymOk ℓ x (argSym Γ as d) && argSym Γ as b == .val (.param ℓ xb) &&
        pf.contains (.lt ℓ x (.param ℓ xb))
    | _, _ => false
  | .uptoSize d q =>
    match xs[d]?, xs[q]? with
    | some x, some xq =>
      succSymOk ℓ x (argSym Γ as d) && argSym Γ as q == .val (.param ℓ xq) &&
        pf.contains (.lt ℓ x (.size ℓ xq))
    | _, _ => false

def siteOk (ℓ : Nat) (xs : List Var) (r : Option Rule) (Γ : AEnv) (pf : List Lt)
    (as : List Arg) : Bool :=
  match r with
  | some r => ruleOk ℓ xs Γ pf as r
  | none => false

/-- The path facts of an arm of `case x` keyed `key`. -/
def armPath (K : Lam.Known) (Γ : AEnv) (x : Var) (key : Key.CtorKey) (pf : List Lt) : List Lt :=
  let isTrue := decide (K.boolTrue = some key ∧ K.boolFalse ≠ some key)
  let isFalse := decide (K.boolFalse = some key ∧ K.boolTrue ≠ some key)
  match symOf Γ x with
  | .blt ℓ y t => if isTrue then .lt ℓ y t :: pf else pf
  | .bltAdd ℓ y k t => if isTrue && decide (1 ≤ k) then .lt ℓ y t :: pf else pf
  | .bltConst ℓ y c => if isFalse && decide (2 ≤ c) then .ge2 ℓ y :: pf else pf
  | .bltMulCeil ℓ y c d => if isTrue && decide (2 ≤ d) then .mulCeilLt ℓ y c d :: pf else pf
  | .boolImpl pol fact =>
    if (if pol then K.boolTrue else K.boolFalse) = some key then fact :: pf else pf
  | _ => pf

/-- A join point on the abstract stack, mirroring `JEntry`: `lvl`, `params` and `rule` matter
for a charged (recursive, in its own body) entry; `guard` records an optional boolean-parameter
fact for a non-recursive entry. -/
structure AEntry where
  id : JoinId
  isRec : Bool
  charged : Bool
  lvl : Nat
  params : List Var
  rule : Option Rule
  guard : Option (Nat × Bool × Lt) := none
  deriving Inhabited

def alookup (j : JoinId) : List AEntry → Option AEntry
  | [] => none
  | e :: J => if e.id = j then some e else alookup j J

/-- Check whether argument symbol `s` directly implies fact `f` when the boolean equals `pol`. -/
def symImpliesFact (K : Lam.Known) (pol : Bool) (f : Lt) : Sym → Bool
  | .boolConst b => b == !pol
  | .boolImpl p f' => p == pol && f' == f
  | .bltMulCeil ℓ x c d =>
    pol && f == .mulCeilLt ℓ x c d && decide (2 ≤ d) && K.boolTrue != K.boolFalse
  | .bltConst ℓ x c =>
    !pol && f == .ge2 ℓ x && decide (2 ≤ c) && K.boolTrue != K.boolFalse
  | _ => false

/-- Check a non-recursive join jump's optional boolean guard. -/
def guardOk (K : Lam.Known) (Γ : AEnv) (pf : List Lt) (as : List Arg) :
    Option (Nat × Bool × Lt) → Bool
  | none => true
  | some (i, pol, f) => pf.contains f || symImpliesFact K pol f (argSym Γ as i)

/-- Whether a term only references levels strictly below `lvl`. -/
def STerm.lvlBelow (lvl : Nat) : STerm → Bool
  | .param ℓ _ | .succ ℓ _ | .add ℓ _ _ | .size ℓ _ => decide (ℓ < lvl)

/-- Whether a path fact only references levels strictly below `lvl`. -/
def Lt.lvlBelow (lvl : Nat) : Lt → Bool
  | .lt ℓ _ b => decide (ℓ < lvl) && b.lvlBelow lvl
  | .ge2 ℓ _ => decide (ℓ < lvl)
  | .mulCeilLt ℓ _ _ _ => decide (ℓ < lvl)

/-- Bind a non-recursive join point's optional boolean-guard parameter in its body. -/
def bindGuard (Γ : AEnv) (ps : List Var) : Option (Nat × Bool × Lt) → AEnv
  | none => killAll Γ ps
  | some (i, pol, f) =>
    let Γ' := killAll Γ ps
    match ps[i]? with
    | some p => Γ'.insert p (.boolImpl pol f)
    | none => Γ'

/-- The function under check and what its calls are checked against. -/
structure Ctx where
  lib : List FunId
  cert : Cert
  known : Lam.Known
  self : FunId
  params : List Var

def Ctx.callFails (C : Ctx) (Γ : AEnv) (pf : List Lt) (g : FunId) (as : List Arg) : List Fail :=
  if g = C.self then
    if siteOk 0 C.params (C.cert.fnRule.get? C.self) Γ pf as then [] else [.site none]
  else if C.lib.contains g && decide (C.cert.rankOf g < C.cert.rankOf C.self) then []
  else [.call g]

def Ctx.rhsFails (C : Ctx) (Γ : AEnv) (pf : List Lt) : Rhs → List Fail
  | .call g as => C.callFails Γ pf g as
  | _ => []

mutual

/-- The failures of code `c` at level count `lvl`. -/
def walk (C : Ctx) (lvl : Nat) (Γ : AEnv) (pf : List Lt) (AJ : List AEntry) : Code → List Fail
  | .bind x r k => C.rhsFails Γ pf r ++ walk C lvl (Γ.insert x (absRhs C.known Γ r)) pf AJ k
  | .jp j ps r b k =>
    if r then
      (if ps.Nodup then [] else [.params (some j)]) ++
        walk C (lvl + 1) (bindSyms Γ lvl ps) pf
          ({ id := j, isRec := true, charged := true, lvl := lvl, params := ps,
             rule := C.cert.jpRuleOf C.self j } :: AJ) b ++
        walk C lvl Γ pf
          ({ id := j, isRec := true, charged := false, lvl := lvl, params := ps, rule := none }
            :: AJ) k
    else
      let g? :=
        if ps.Nodup then
          match C.cert.jpGuardOf C.self j with
          | some (i, pol, f) => if f.lvlBelow lvl then some (i, pol, f) else none
          | none => none
        else none
      walk C lvl (bindGuard Γ ps g?) pf AJ b ++
        walk C lvl Γ pf
          ({ id := j, isRec := false, charged := false, lvl := lvl, params := ps, rule := none,
             guard := g? } :: AJ) k
  | .jmp j as =>
    match alookup j AJ with
    | some e =>
      if e.charged then (if siteOk e.lvl e.params e.rule Γ pf as then [] else [.site (some j)])
      else if guardOk C.known Γ pf as e.guard then [] else [.site (some j)]
    | none => []
  | .case x alts d => walkAlts C lvl Γ pf AJ x alts ++ walkOpt C lvl Γ pf AJ d
  | .ret _ | .trap => []
  | .tcall g as => C.callFails Γ pf g as

def walkAlts (C : Ctx) (lvl : Nat) (Γ : AEnv) (pf : List Lt) (AJ : List AEntry) (x : Var) :
    List Alt → List Fail
  | [] => []
  | .mk key b :: rest =>
    walk C lvl Γ (armPath C.known Γ x key pf) AJ b ++ walkAlts C lvl Γ pf AJ x rest

def walkOpt (C : Ctx) (lvl : Nat) (Γ : AEnv) (pf : List Lt) (AJ : List AEntry) :
    Option Code → List Fail
  | none => []
  | some c => walk C lvl Γ pf AJ c

end

/-- The failures of function `f`. -/
def funFails (P : Program) (lib : List FunId) (cert : Cert) (f : FunId) : List Fail :=
  match P.fun? f with
  | none => [.missing]
  | some fd =>
    let xs := fd.params.map (·.1)
    (if xs.Nodup then [] else [.params none]) ++
      walk { lib, cert, known := P.known, self := f, params := xs } 1 (bindSyms .leaf 0 xs) [] []
        fd.body

/-- **The descent check**: every library function has no failure. -/
def check (P : Program) (lib : List FunId) (cert : Cert) : Bool :=
  lib.all fun f => (funFails P lib cert f).isEmpty

/-- The first refused function and its first failure. -/
def firstFailure (P : Program) (lib : List FunId) (cert : Cert) : Option (FunId × Fail) :=
  lib.findSome? fun f => (funFails P lib cert f).head?.map (f, ·)

/-- Every failure of every library function. -/
def allFailures (P : Program) (lib : List FunId) (cert : Cert) : List (FunId × Fail) :=
  lib.flatMap fun f => (funFails P lib cert f).map (f, ·)

/-! ## Producer (untrusted) -/

mutual

/-- The functions `c` calls or tail-calls. -/
def calls : Code → List FunId
  | .bind _ (.call g _) k => g :: calls k
  | .bind _ _ k => calls k
  | .jp _ _ _ b k => calls b ++ calls k
  | .case _ alts d => callsAlts alts ++ callsOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []

def callsAlts : List Alt → List FunId
  | [] => []
  | .mk _ b :: rest => calls b ++ callsAlts rest

def callsOpt : Option Code → List FunId
  | none => []
  | some c => calls c

end

mutual

/-- The ids and arities of the recursive join points of `c`. -/
def recJoins : Code → List (JoinId × Nat)
  | .bind _ _ k => recJoins k
  | .jp j ps r b k => (if r then [(j, ps.length)] else []) ++ recJoins b ++ recJoins k
  | .case _ alts d => recJoinsAlts alts ++ recJoinsOpt d
  | .jmp .. | .ret _ | .trap | .tcall .. => []

def recJoinsAlts : List Alt → List (JoinId × Nat)
  | [] => []
  | .mk _ b :: rest => recJoins b ++ recJoinsAlts rest

def recJoinsOpt : Option Code → List (JoinId × Nat)
  | none => []
  | some c => recJoins c

end

def funCalls (P : Program) (f : FunId) : List FunId :=
  ((P.fun? f).map (·.body)).elim [] calls

/-- The functions reachable from `roots` by calls, in discovery order. -/
def reach (P : Program) (roots : List FunId) : List FunId :=
  go (P.size + roots.length + 1) roots []
where
  go : Nat → List FunId → List FunId → List FunId
    | 0, _, seen => seen.reverse
    | _ + 1, [], seen => seen.reverse
    | n + 1, f :: todo, seen =>
      if seen.contains f then go (n + 1) todo seen
      else go n (todo ++ funCalls P f) (f :: seen)

/-- Ranks: one more than the largest rank of a non-self callee in `lib`, iterated `lib.length`
times (exact on an acyclic call graph; on a cycle the check refuses). -/
def ranks (P : Program) (lib : List FunId) : Src.NatMap Nat :=
  let edges := lib.map fun f => (f, (funCalls P f).filter fun g => g != f && lib.contains g)
  let step (r : Src.NatMap Nat) : Src.NatMap Nat :=
    edges.foldl (fun acc (f, gs) =>
      acc.insert f (gs.foldl (fun m g => max m ((r.get? g).getD 0 + 1)) 0)) r
  (List.range (lib.length + 1)).foldl (fun r _ => step r) .leaf

/-- Candidate rules for a unit with `n` parameters, `struct` first. -/
def candidates (n : Nat) : List Rule :=
  let is := List.range n
  is.map .struct ++ is.flatMap (fun d => is.map (.upto d)) ++
    is.flatMap (fun d => is.map (.uptoSize d))

private def intersectFacts : List (List Lt) → Option Lt
  | [] => none
  | fs :: rest => (fs.filter fun f => rest.all (·.contains f)).head?

mutual
/-- Collect polarity-matched facts holding on every non-`(!pol)` jump to join `j` at param `0`.
Handles nested non-recursive join points bottom-up (`jp j1` inside `k` propagates its guard into
`b1` so chains like `j1 → j2` preserve `.mulCeilLt` / `.ge2`). -/
private def jpJumpFacts (K : Lam.Known) (pol : Bool) (j : JoinId) (lvl : Nat) (Γ : AEnv) (pf : List Lt) :
    Code → List (List Lt)
  | .bind x r k => jpJumpFacts K pol j lvl (Γ.insert x (absRhs K Γ r)) pf k
  | .jp j1 ps1 r b1 k1 =>
    let (Γb, lvlb) :=
      if r then (bindSyms Γ lvl ps1, lvl + 1)
      else
        let g1? : Option (Nat × Bool × Lt) :=
          if ps1.Nodup && !ps1.isEmpty && j1 != j then
            ((intersectFacts (jpJumpFacts K true j1 lvl Γ pf k1)).map (0, true, ·)).orElse fun _ =>
              (intersectFacts (jpJumpFacts K false j1 lvl Γ pf k1)).map (0, false, ·)
          else none
        (bindGuard Γ ps1 g1?, lvl)
    jpJumpFacts K pol j lvlb Γb pf b1 ++ jpJumpFacts K pol j lvl Γ pf k1
  | .jmp j' as =>
    if j' == j then
      let s0 := argSym Γ as 0
      if s0 == .boolConst (!pol) then []
      else
        let extra : List Lt := match pol, s0 with
          | true, .bltMulCeil ℓ x c d => if 2 ≤ d then [.mulCeilLt ℓ x c d] else []
          | false, .bltConst ℓ x c => if 2 ≤ c then [.ge2 ℓ x] else []
          | _, _ => []
        [extra ++ pf.filter fun
          | .mulCeilLt .. => pol
          | .ge2 .. => !pol
          | _ => false]
    else []
  | .case x alts d =>
    jpJumpFactsAlts K pol j lvl Γ pf x alts ++ jpJumpFactsOpt K pol j lvl Γ pf d
  | .ret _ | .trap | .tcall .. => []
private def jpJumpFactsAlts (K : Lam.Known) (pol : Bool) (j : JoinId) (lvl : Nat) (Γ : AEnv) (pf : List Lt)
    (x : Var) : List Alt → List (List Lt)
  | [] => []
  | .mk key b :: rest =>
    jpJumpFacts K pol j lvl Γ (armPath K Γ x key pf) b ++ jpJumpFactsAlts K pol j lvl Γ pf x rest
private def jpJumpFactsOpt (K : Lam.Known) (pol : Bool) (j : JoinId) (lvl : Nat) (Γ : AEnv) (pf : List Lt) :
    Option Code → List (List Lt)
  | none => []
  | some c => jpJumpFacts K pol j lvl Γ pf c
end

mutual
/-- Collect optional boolean-parameter `.mulCeilLt` (`pol = true`) or `.ge2` (`pol = false`)
guards for non-recursive join points. -/
private def collectJpGuards (K : Lam.Known) (lvl : Nat) (Γ : AEnv) (pf : List Lt)
    (acc : Src.NatMap (Nat × Bool × Lt)) : Code → Src.NatMap (Nat × Bool × Lt)
  | .bind x r k => collectJpGuards K lvl (Γ.insert x (absRhs K Γ r)) pf acc k
  | .jp j ps r b k =>
    if r then
      let a1 := collectJpGuards K (lvl + 1) (bindSyms Γ lvl ps) pf acc b
      collectJpGuards K lvl Γ pf a1 k
    else
      let g? : Option (Nat × Bool × Lt) :=
        if ps.Nodup && !ps.isEmpty then
          ((intersectFacts (jpJumpFacts K true j lvl Γ pf k)).map (0, true, ·)).orElse fun _ =>
            (intersectFacts (jpJumpFacts K false j lvl Γ pf k)).map (0, false, ·)
        else none
      let acc1 := match g? with | some g => acc.insert j g | none => acc
      let a1 := collectJpGuards K lvl (bindGuard Γ ps g?) pf acc1 b
      collectJpGuards K lvl Γ pf a1 k
  | .case x alts d =>
    let a1 := collectJpGuardsAlts K lvl Γ pf x acc alts
    collectJpGuardsOpt K lvl Γ pf a1 d
  | .jmp .. | .ret _ | .trap | .tcall .. => acc
private def collectJpGuardsAlts (K : Lam.Known) (lvl : Nat) (Γ : AEnv) (pf : List Lt)
    (x : Var) (acc : Src.NatMap (Nat × Bool × Lt)) : List Alt → Src.NatMap (Nat × Bool × Lt)
  | [] => acc
  | .mk key b :: rest =>
    collectJpGuardsAlts K lvl Γ pf x (collectJpGuards K lvl Γ (armPath K Γ x key pf) acc b) rest
private def collectJpGuardsOpt (K : Lam.Known) (lvl : Nat) (Γ : AEnv) (pf : List Lt)
    (acc : Src.NatMap (Nat × Bool × Lt)) : Option Code → Src.NatMap (Nat × Bool × Lt)
  | none => acc
  | some c => collectJpGuards K lvl Γ pf acc c
end

/-- The certificate of `f` with candidate indices `fnIdx` and `jpIdx`. -/
def certAt (rank : Src.NatMap Nat) (f : FunId) (fnCands : List Rule)
    (js : List (JoinId × Nat)) (jg : Src.NatMap (Nat × Bool × Lt)) (fnIdx : Nat) (jpIdx : Src.NatMap Nat) :
    Cert :=
  { rank,
    fnRule := match fnCands[fnIdx]? with
      | some r => Src.NatMap.leaf.insert f r
      | none => .leaf,
    jpRule := Src.NatMap.leaf.insert f
      (js.foldl (fun m (j, n) =>
        match (candidates n)[(jpIdx.get? j).getD 0]? with
        | some r => m.insert j r
        | none => m) .leaf),
    jpGuard := Src.NatMap.leaf.insert f jg }

/-- Rules for `f`: every unit starts at its first candidate and moves to the next one while one
of its sites fails, for at most `rounds` rounds. -/
def produceLoop (P : Program) (lib : List FunId) (rank : Src.NatMap Nat) (f : FunId)
    (fnCands : List Rule) (js : List (JoinId × Nat)) (jg : Src.NatMap (Nat × Bool × Lt)) :
    Nat → Nat → Src.NatMap Nat → Cert
  | rounds, fnIdx, jpIdx =>
    let cert := certAt rank f fnCands js jg fnIdx jpIdx
    match rounds with
    | 0 => cert
    | n + 1 =>
      let fails := funFails P lib cert f
      let fnBad := fails.contains (.site none)
      let badJs := js.filter fun (j, _) => fails.contains (.site (some j))
      if !fnBad && badJs.isEmpty then cert
      else
        produceLoop P lib rank f fnCands js jg n (if fnBad then fnIdx + 1 else fnIdx)
          (badJs.foldl (fun m (j, _) => m.insert j ((m.get? j).getD 0 + 1)) jpIdx)

def produceFun (P : Program) (lib : List FunId) (rank : Src.NatMap Nat) (f : FunId) : Cert :=
  match P.fun? f with
  | none => { rank }
  | some fd =>
    let js := recJoins fd.body
    let jg := collectJpGuards P.known 1 (bindSyms .leaf 0 (fd.params.map (·.1))) [] .leaf fd.body
    let fnCands := candidates fd.params.length
    let rounds := js.foldl (fun m (_, n) => max m (candidates n).length) fnCands.length + 1
    produceLoop P lib rank f fnCands js jg rounds 0 .leaf

/-- A certificate for `lib`. -/
def produce (P : Program) (lib : List FunId) : Cert :=
  let rank := ranks P lib
  lib.foldl (fun (c : Cert) f =>
    let cf := produceFun P lib rank f
    { c with
      fnRule := match cf.fnRule.get? f with
        | some r => c.fnRule.insert f r
        | none => c.fnRule
      jpRule := c.jpRule.insert f ((cf.jpRule.get? f).getD .leaf)
      jpGuard := c.jpGuard.insert f ((cf.jpGuard.get? f).getD .leaf) }) { rank }

/-- Every failure of every library function under the produced certificate. -/
def diagnose (P : Program) (lib : List FunId) : List (FunId × Fail) :=
  allFailures P lib (produce P lib)

end IxCC.Fir.Descent
