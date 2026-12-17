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
  | size (lvl : Nat) (x : Var)
  deriving DecidableEq, Repr, Inhabited

/-- What the walk knows about a variable's value. -/
inductive Sym where
  | top
  | val (t : STerm)
  | below (lvl : Nat) (x : Var)
  | blt (lvl : Nat) (x : Var) (bound : STerm)
  deriving DecidableEq, Repr, Inhabited

/-- A path fact: the entry value of `x` at `lvl` is a `Nat` below the one `bound` denotes. -/
structure Lt where
  lvl : Nat
  x : Var
  bound : STerm
  deriving DecidableEq, Repr, Inhabited

/-- The descent rule of a recursion unit. -/
inductive Rule where
  | struct (d : Nat)
  | upto (d b : Nat)
  | uptoSize (d q : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted certificate: per library function a rank and the rule of its self-recursion, per
function and join id the rule of a recursive join point. -/
structure Cert where
  rank : Src.NatMap Nat := .leaf
  fnRule : Src.NatMap Rule := .leaf
  jpRule : Src.NatMap (Src.NatMap Rule) := .leaf
  deriving Inhabited

def Cert.rankOf (c : Cert) (f : FunId) : Nat := (c.rank.get? f).getD 0

def Cert.jpRuleOf (c : Cert) (f : FunId) (j : JoinId) : Option Rule :=
  (c.jpRule.get? f).bind (·.get? j)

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

/-- The variable of `y + 1` or `1 + y`. -/
def addOne? : List Arg → Option Var
  | [.var y, .lit (.nat 1)] => some y
  | [.lit (.nat 1), .var y] => some y
  | _ => none

def absPrim (Γ : AEnv) : Lam.Prim → List Arg → Sym
  | .natAdd, as =>
    match addOne? as with
    | some y =>
      match symOf Γ y with
      | .val (.param ℓ x) => .val (.succ ℓ x)
      | _ => .top
    | none => .top
  | .natBlt, [.var y, .var z] =>
    match symOf Γ y, symOf Γ z with
    | .val (.param ℓ x), .val t => .blt ℓ x t
    | _, _ => .top
  | .arr .size, [.var y] =>
    match symOf Γ y with
    | .val (.param ℓ x) => .val (.size ℓ x)
    | _ => .top
  | _, _ => .top

def absRhs (Γ : AEnv) : Rhs → Sym
  | .arg a => absArg Γ a
  | .proj y _ _ =>
    match symOf Γ y with
    | .val (.param ℓ x) => .below ℓ x
    | .below ℓ x => .below ℓ x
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

/-- A recursive site to the unit at level `ℓ` with parameters `xs` obeys `r`. -/
def ruleOk (ℓ : Nat) (xs : List Var) (Γ : AEnv) (pf : List Lt) (as : List Arg) : Rule → Bool
  | .struct d =>
    match xs[d]? with
    | some x => argSym Γ as d == .below ℓ x
    | none => false
  | .upto d b =>
    match xs[d]?, xs[b]? with
    | some x, some xb =>
      argSym Γ as d == .val (.succ ℓ x) && argSym Γ as b == .val (.param ℓ xb) &&
        pf.contains ⟨ℓ, x, .param ℓ xb⟩
    | _, _ => false
  | .uptoSize d q =>
    match xs[d]?, xs[q]? with
    | some x, some xq =>
      argSym Γ as d == .val (.succ ℓ x) && argSym Γ as q == .val (.param ℓ xq) &&
        pf.contains ⟨ℓ, x, .size ℓ xq⟩
    | _, _ => false

def siteOk (ℓ : Nat) (xs : List Var) (r : Option Rule) (Γ : AEnv) (pf : List Lt)
    (as : List Arg) : Bool :=
  match r with
  | some r => ruleOk ℓ xs Γ pf as r
  | none => false

/-- The path facts of an arm of `case x` keyed `key`. -/
def armPath (K : Lam.Known) (Γ : AEnv) (x : Var) (key : Key.CtorKey) (pf : List Lt) : List Lt :=
  match symOf Γ x with
  | .blt ℓ y t =>
    if K.boolTrue = some key ∧ K.boolFalse ≠ some key then ⟨ℓ, y, t⟩ :: pf else pf
  | _ => pf

/-- A join point on the abstract stack, mirroring `JEntry`: `lvl`, `params` and `rule` matter
for a charged (recursive, in its own body) entry. -/
structure AEntry where
  id : JoinId
  isRec : Bool
  charged : Bool
  lvl : Nat
  params : List Var
  rule : Option Rule
  deriving Inhabited

def alookup (j : JoinId) : List AEntry → Option AEntry
  | [] => none
  | e :: J => if e.id = j then some e else alookup j J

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
  | .bind x r k => C.rhsFails Γ pf r ++ walk C lvl (Γ.insert x (absRhs Γ r)) pf AJ k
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
      walk C lvl (killAll Γ ps) pf AJ b ++
        walk C lvl Γ pf
          ({ id := j, isRec := false, charged := false, lvl := lvl, params := ps, rule := none }
            :: AJ) k
  | .jmp j as =>
    match alookup j AJ with
    | some e =>
      if e.charged then (if siteOk e.lvl e.params e.rule Γ pf as then [] else [.site (some j)])
      else []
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

/-- The certificate of `f` with candidate indices `fnIdx` and `jpIdx`. -/
def certAt (rank : Src.NatMap Nat) (f : FunId) (fnCands : List Rule)
    (js : List (JoinId × Nat)) (fnIdx : Nat) (jpIdx : Src.NatMap Nat) : Cert :=
  { rank,
    fnRule := match fnCands[fnIdx]? with
      | some r => Src.NatMap.leaf.insert f r
      | none => .leaf,
    jpRule := Src.NatMap.leaf.insert f
      (js.foldl (fun m (j, n) =>
        match (candidates n)[(jpIdx.get? j).getD 0]? with
        | some r => m.insert j r
        | none => m) .leaf) }

/-- Rules for `f`: every unit starts at its first candidate and moves to the next one while one
of its sites fails, for at most `rounds` rounds. -/
def produceLoop (P : Program) (lib : List FunId) (rank : Src.NatMap Nat) (f : FunId)
    (fnCands : List Rule) (js : List (JoinId × Nat)) :
    Nat → Nat → Src.NatMap Nat → Cert
  | rounds, fnIdx, jpIdx =>
    let cert := certAt rank f fnCands js fnIdx jpIdx
    match rounds with
    | 0 => cert
    | n + 1 =>
      let fails := funFails P lib cert f
      let fnBad := fails.contains (.site none)
      let badJs := js.filter fun (j, _) => fails.contains (.site (some j))
      if !fnBad && badJs.isEmpty then cert
      else
        produceLoop P lib rank f fnCands js n (if fnBad then fnIdx + 1 else fnIdx)
          (badJs.foldl (fun m (j, _) => m.insert j ((m.get? j).getD 0 + 1)) jpIdx)

def produceFun (P : Program) (lib : List FunId) (rank : Src.NatMap Nat) (f : FunId) : Cert :=
  match P.fun? f with
  | none => { rank }
  | some fd =>
    let js := recJoins fd.body
    let fnCands := candidates fd.params.length
    let rounds := js.foldl (fun m (_, n) => max m (candidates n).length) fnCands.length + 1
    produceLoop P lib rank f fnCands js rounds 0 .leaf

/-- A certificate for `lib`. -/
def produce (P : Program) (lib : List FunId) : Cert :=
  let rank := ranks P lib
  lib.foldl (fun (c : Cert) f =>
    let cf := produceFun P lib rank f
    { c with
      fnRule := match cf.fnRule.get? f with
        | some r => c.fnRule.insert f r
        | none => c.fnRule
      jpRule := c.jpRule.insert f ((cf.jpRule.get? f).getD .leaf) }) { rank }

/-- Every failure of every library function under the produced certificate. -/
def diagnose (P : Program) (lib : List FunId) : List (FunId × Fail) :=
  allFailures P lib (produce P lib)

end IxCC.Fir.Descent
