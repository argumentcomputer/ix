/-! K3 `knuth-bendix`: standalone total exception-free Knuth-Bendix completion
(`kb_no_exc`) of the free-group axioms using Recursive Path Ordering (RPO).

Classic CompCert / CakeML / OCaml Sandmark (`kb_no_exc`) / GHC nofib / MLton
term-rewriting completion benchmark. Completes the 3 group axioms:
  1. `*(U, x) = x`
  2. `*(I(x), x) = U`
  3. `*(*(x, y), z) = *(x, *(y, z))`
under RPO with precedence `U (0) < * (1) < I (2)` and left-to-right
lexicographic status into the canonical 10-rule confluent group rewrite system,
then normalizes a family of group words against the completed system.

For `n` iterations, returns a deterministic checksum of rule counts, rule sizes,
and normalized word sizes. -/

namespace KnuthBendixBench

def symU : Nat := 0
def symMul : Nat := 1
def symInv : Nat := 2
def symA : Nat := 3
def symB : Nat := 4
def symC : Nat := 5

inductive Term where
  | var (v : Nat)
  | app (sym : Nat) (args : List Term)

structure Rule where
  lhs : Term
  rhs : Term

mutual
  def termEq : Term → Term → Bool
    | .var a, .var b => a == b
    | .app f1 a1, .app f2 a2 => f1 == f2 && termsEq a1 a2
    | _, _ => false

  def termsEq : List Term → List Term → Bool
    | [], [] => true
    | x :: xs, y :: ys => termEq x y && termsEq xs ys
    | _, _ => false
end

mutual
  def termSize : Term → Nat
    | .var _ => 1
    | .app _ args => 1 + termsSize args

  def termsSize : List Term → Nat
    | [] => 0
    | t :: ts => termSize t + termsSize ts
end

mutual
  def occurs (v : Nat) : Term → Bool
    | .var w => v == w
    | .app _ args => occursList v args

  def occursList (v : Nat) : List Term → Bool
    | [] => false
    | t :: ts => occurs v t || occursList v ts
end

mutual
  def maxVar : Term → Nat
    | .var v => v + 1
    | .app _ args => maxVarList args

  def maxVarList : List Term → Nat
    | [] => 0
    | t :: ts => max (maxVar t) (maxVarList ts)
end

mutual
  def shiftVars (d : Nat) : Term → Term
    | .var v => .var (v + d)
    | .app f args => .app f (shiftVarsList d args)

  def shiftVarsList (d : Nat) : List Term → List Term
    | [] => []
    | t :: ts => shiftVars d t :: shiftVarsList d ts
end

def lookupSubst (v : Nat) : List (Nat × Term) → Option Term
  | [] => none
  | (w, t) :: rest => if v == w then some t else lookupSubst v rest

mutual
  def applySubst (s : List (Nat × Term)) : Term → Term
    | .var v =>
      match lookupSubst v s with
      | some t => t
      | none => .var v
    | .app f args => .app f (applySubstList s args)

  def applySubstList (s : List (Nat × Term)) : List Term → List Term
    | [] => []
    | t :: ts => applySubst s t :: applySubstList s ts
end

mutual
  def substOne (v : Nat) (rep : Term) : Term → Term
    | .var w => if v == w then rep else .var w
    | .app f args => .app f (substOneList v rep args)

  def substOneList (v : Nat) (rep : Term) : List Term → List Term
    | [] => []
    | t :: ts => substOne v rep t :: substOneList v rep ts
end

mutual
  def matchTerm (s : List (Nat × Term)) : Term → Term → Option (List (Nat × Term))
    | .var v, t =>
      match lookupSubst v s with
      | none => some ((v, t) :: s)
      | some t' => if termEq t t' then some s else none
    | .app f1 a1, .app f2 a2 =>
      if f1 == f2 then matchArgs s a1 a2 else none
    | _, _ => none

  def matchArgs (s : List (Nat × Term)) : List Term → List Term → Option (List (Nat × Term))
    | [], [] => some s
    | p :: ps, t :: ts =>
      match matchTerm s p t with
      | some s' => matchArgs s' ps ts
      | none => none
    | _, _ => none
end

def zipTerms : List Term → List Term → Option (List (Term × Term))
  | [], [] => some []
  | a :: as, b :: bs =>
    match zipTerms as bs with
    | some rest => some ((a, b) :: rest)
    | none => none
  | _, _ => none

def mapSubstPairs (v : Nat) (rep : Term) : List (Term × Term) → List (Term × Term)
  | [] => []
  | (a, b) :: rest => (substOne v rep a, substOne v rep b) :: mapSubstPairs v rep rest

def mapSubstEnv (v : Nat) (rep : Term) : List (Nat × Term) → List (Nat × Term)
  | [] => []
  | (w, t) :: rest => (w, substOne v rep t) :: mapSubstEnv v rep rest

def unifyLoop : Nat → List (Term × Term) → List (Nat × Term) → Option (List (Nat × Term))
  | 0, _, _ => none
  | _ + 1, [], s => some s
  | fuel + 1, (t1, t2) :: rest, s =>
    if termEq t1 t2 then
      unifyLoop fuel rest s
    else
      match t1, t2 with
      | .var v, t =>
        if occurs v t then none
        else unifyLoop fuel (mapSubstPairs v t rest) ((v, t) :: mapSubstEnv v t s)
      | t, .var v =>
        if occurs v t then none
        else unifyLoop fuel (mapSubstPairs v t rest) ((v, t) :: mapSubstEnv v t s)
      | .app f1 a1, .app f2 a2 =>
        if f1 == f2 then
          match zipTerms a1 a2 with
          | some pairs => unifyLoop fuel (pairs ++ rest) s
          | none => none
        else none

def unify (t1 t2 : Term) : Option (List (Nat × Term)) :=
  unifyLoop 128 [(t1, t2)] []

/-! ### Recursive Path Ordering (RPO) with left-to-right lexicographic status -/

def rpoGt : Nat → Term → Term → Bool
  | 0, _, _ => false
  | _ + 1, .var _, _ => false
  | k + 1, s0@(.app fs sargs), t0 =>
    let rec anySub : List Term → Bool
      | [] => false
      | si :: sis => (termEq si t0 || rpoGt k si t0) || anySub sis
    if anySub sargs then true
    else
      match t0 with
      | .var _ => false
      | .app ft targs =>
        let rec allGt : List Term → Bool
          | [] => true
          | tj :: tjs => rpoGt k s0 tj && allGt tjs
        let rec lexGt : List Term → List Term → Bool
          | [], [] => false
          | x :: xs, y :: ys => if termEq x y then lexGt xs ys else rpoGt k x y
          | _, _ => false
        if fs > ft then allGt targs
        else if fs == ft then lexGt sargs targs && allGt targs
        else false

/-! ### Rewriting & Normalization -/

def tryRules : List Rule → Term → Option Term
  | [], _ => none
  | r :: rs, t =>
    match matchTerm [] r.lhs t with
    | some s => some (applySubst s r.rhs)
    | none => tryRules rs t

mutual
  def rewriteOnce (rules : List Rule) : Term → Option Term
    | .var _ => none
    | t@(.app f args) =>
      match rewriteArgs rules args with
      | some args' => some (.app f args')
      | none => tryRules rules t

  def rewriteArgs (rules : List Rule) : List Term → Option (List Term)
    | [] => none
    | a :: as =>
      match rewriteOnce rules a with
      | some a' => some (a' :: as)
      | none =>
        match rewriteArgs rules as with
        | some as' => some (a :: as')
        | none => none
end

def normalize (rules : List Rule) : Nat → Term → Term
  | 0, t => t
  | fuel + 1, t =>
    match rewriteOnce rules t with
    | some t' => normalize rules fuel t'
    | none => t

def isReducible (rules : List Rule) (t : Term) : Bool :=
  match rewriteOnce rules t with
  | some _ => true
  | none => false

/-! ### Critical Pairs (Superposition) -/

def replaceAt : Term → List Nat → Term → Term
  | _, [], rep => rep
  | .app f args, idx :: rest, rep =>
    let rec go (i : Nat) : List Term → List Term
      | [] => []
      | a :: as =>
        match i with
        | 0 => replaceAt a rest rep :: as
        | k + 1 => a :: go k as
    .app f (go idx args)
  | t, _, _ => t

def superposeAux (l1 r1 l2 r2 : Term) (skipRoot : Bool) :
    Term → List Nat → List (Term × Term) → List (Term × Term)
  | .var _, _, acc => acc
  | sub@(.app _ args), path, acc =>
    let acc1 :=
      if skipRoot && path.isEmpty then acc
      else
        match unify sub l2 with
        | some sigma =>
          let left := applySubst sigma (replaceAt l1 path.reverse r2)
          let right := applySubst sigma r1
          if termEq left right then acc else (left, right) :: acc
        | none => acc
    let rec walkArgs (idx : Nat) : List Term → List (Term × Term) → List (Term × Term)
      | [], a => a
      | arg :: rest, a =>
        let a' := superposeAux l1 r1 l2 r2 skipRoot arg (idx :: path) a
        walkArgs (idx + 1) rest a'
    walkArgs 0 args acc1

def criticalPairs (r1 r2 : Rule) (sameRule : Bool) : List (Term × Term) :=
  let shift := max (maxVar r1.lhs) (maxVar r1.rhs)
  let l2 := shiftVars shift r2.lhs
  let r2' := shiftVars shift r2.rhs
  let p1 := superposeAux r1.lhs r1.rhs l2 r2' sameRule r1.lhs [] []
  if sameRule then p1
  else
    let shift2 := max (maxVar r2.lhs) (maxVar r2.rhs)
    let l1s := shiftVars shift2 r1.lhs
    let r1s := shiftVars shift2 r1.rhs
    superposeAux r2.lhs r2.rhs l1s r1s false r2.lhs [] p1

def allCriticalPairs (rNew : Rule) : List Rule → List (Term × Term) → List (Term × Term)
  | [], acc => acc
  | r :: rs, acc =>
    let acc' := criticalPairs rNew r false ++ acc
    allCriticalPairs rNew rs acc'

/-! ### Huet Completion Loop -/

def interReduce (rNew : Rule) (allRules : List Rule) :
    List Rule → List Rule → List (Term × Term) → List Rule × List (Term × Term)
  | [], kept, requeued => (kept.reverse, requeued)
  | r :: rs, kept, requeued =>
    if isReducible [rNew] r.lhs then
      interReduce rNew allRules rs kept ((r.lhs, r.rhs) :: requeued)
    else
      let rhs' := normalize allRules 64 r.rhs
      interReduce rNew allRules rs ({ lhs := r.lhs, rhs := rhs' } :: kept) requeued

def pairWeight (p : Term × Term) : Nat := termSize p.1 + termSize p.2

def insertEqSorted (p : Term × Term) : List (Term × Term) → List (Term × Term)
  | [] => [p]
  | q :: qs =>
    if pairWeight p ≤ pairWeight q then p :: q :: qs
    else q :: insertEqSorted p qs

def enqueueEqs : List (Term × Term) → List (Term × Term) → List (Term × Term)
  | [], queue => queue
  | p :: ps, queue => enqueueEqs ps (insertEqSorted p queue)

def kbLoop : Nat → List Rule → List (Term × Term) → List Rule
  | 0, rules, _ => rules
  | _, rules, [] => rules
  | fuel + 1, rules, (m, n) :: rest =>
    let m' := normalize rules 64 m
    let n' := normalize rules 64 n
    if termEq m' n' then
      kbLoop fuel rules rest
    else
      let oriented? : Option Rule :=
        if rpoGt 48 m' n' then some { lhs := m', rhs := n' }
        else if rpoGt 48 n' m' then some { lhs := n', rhs := m' }
        else none
      match oriented? with
      | none => kbLoop fuel rules rest
      | some rNew =>
        let allRules := rNew :: rules
        let (kept, requeued) := interReduce rNew allRules rules [] []
        let rules' := rNew :: kept
        let cpsSelf := criticalPairs rNew rNew true
        let cpsOther := allCriticalPairs rNew kept cpsSelf
        let queue' := enqueueEqs (requeued ++ cpsOther) rest
        kbLoop fuel rules' queue'

def tU : Term := .app symU []
def tMul (a b : Term) : Term := .app symMul [a, b]
def tInv (a : Term) : Term := .app symInv [a]
def tA : Term := .app symA []
def tB : Term := .app symB []
def tC : Term := .app symC []

def groupAxioms (v0 : Nat) : List (Term × Term) :=
  let x := Term.var v0
  let y := Term.var (v0 + 1)
  let z := Term.var (v0 + 2)
  [ (tMul tU x, x),
    (tMul (tInv x) x, tU),
    (tMul (tMul x y) z, tMul x (tMul y z)) ]

def rulesTotalSize : List Rule → Nat
  | [] => 0
  | r :: rs => termSize r.lhs + termSize r.rhs + rulesTotalSize rs

def mkTestWord (k : Nat) : Term :=
  match k % 3 with
  | 0 => tMul (tInv (tMul tA (tMul tB tC))) (tMul tA (tMul tB (tMul tC tA)))
  | 1 => tInv (tMul (tInv tA) (tMul tB (tInv (tMul tC tB))))
  | _ => tMul (tMul (tInv tB) (tInv tA)) (tMul (tMul tA tB) (tInv (tInv tC)))

def runIters : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    let rules := kbLoop 512 [] (groupAxioms (idx % 4))
    let w := normalize rules 128 (mkTestWord idx)
    let step := rules.length * 1009 + rulesTotalSize rules * 31 + termSize w
    runIters fuel (idx + 1) (acc + step)

def entryAux (n : Nat) : Nat :=
  let iters := if n == 0 then 1 else n
  runIters iters 0 0

end KnuthBendixBench

/-- Pure benchmark entry: Knuth-Bendix completion of free-group axioms over `n` iterations. -/
def entry (n : Nat) : Nat := KnuthBendixBench.entryAux n

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: knuth_bendix N"; pure 1
