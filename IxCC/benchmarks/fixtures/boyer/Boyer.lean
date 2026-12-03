/-! K3 `boyer`: standalone total Gabriel / CompCert / CakeML / nofib / MLton
Boyer-Moore term-rewriting tautology prover.

Implements `Term`, `applySubst`, `oneWayUnify`, head-indexed `lemmasFor`,
bottom-up `rewrite` with lemma rewriting and `if`-lifting, and `tautologyp`
with `truep` / `falsep` hypothesis lists over the classic Gabriel Boyer
tautology formula and lemma database.

For `n` iterations, cycles through 3 Gabriel Boyer proof obligations (two
tautologies and one falsifiable variant), returning a deterministic checksum
of proved flags and rewritten AST node counts. -/

namespace BoyerBench

def symFalse : Nat := 0
def symTrue : Nat := 1
def symIf : Nat := 2
def symNot : Nat := 3
def symAnd : Nat := 4
def symOr : Nat := 5
def symImplies : Nat := 6
def symIff : Nat := 7
def symEqual : Nat := 8
def symZero : Nat := 9
def symOne : Nat := 10
def symTwo : Nat := 11
def symAdd1 : Nat := 12
def symSub1 : Nat := 13
def symZerop : Nat := 14
def symFix : Nat := 15
def symNumberp : Nat := 16
def symPlus : Nat := 17
def symDifference : Nat := 18
def symTimes : Nat := 19
def symQuotient : Nat := 20
def symRemainder : Nat := 21
def symLessp : Nat := 22
def symNil : Nat := 23
def symCons : Nat := 24
def symAppend : Nat := 25
def symReverse : Nat := 26
def symMember : Nat := 27
def symLength : Nat := 28
def symF : Nat := 29
def symA : Nat := 30
def symB : Nat := 31
def symC : Nat := 32
def symD : Nat := 33
def symX : Nat := 34
def symY : Nat := 35
def symBoolean : Nat := 36

inductive Term where
  | var (v : Nat)
  | prop (head : Nat) (args : List Term)

def v0 : Term := .var 0
def v1 : Term := .var 1
def v2 : Term := .var 2
def v3 : Term := .var 3
def v4 : Term := .var 4

def p0 (h : Nat) : Term := .prop h []
def p1 (h : Nat) (a : Term) : Term := .prop h [a]
def p2 (h : Nat) (a b : Term) : Term := .prop h [a, b]
def p3 (h : Nat) (a b c : Term) : Term := .prop h [a, b, c]

def tFalse : Term := p0 symFalse
def tTrue : Term := p0 symTrue
def tZero : Term := p0 symZero
def tOne : Term := p0 symOne
def tTwo : Term := p0 symTwo
def tNil : Term := p0 symNil
def tA : Term := p0 symA
def tB : Term := p0 symB
def tC : Term := p0 symC
def tD : Term := p0 symD
def tX : Term := p0 symX
def tY : Term := p0 symY

mutual
  def termEq : Term → Term → Bool
    | .var a, .var b => a == b
    | .prop h1 a1, .prop h2 a2 => h1 == h2 && termsEq a1 a2
    | _, _ => false

  def termsEq : List Term → List Term → Bool
    | [], [] => true
    | x :: xs, y :: ys => termEq x y && termsEq xs ys
    | _, _ => false
end

mutual
  def termSize : Term → Nat
    | .var _ => 1
    | .prop _ args => 1 + termsSize args

  def termsSize : List Term → Nat
    | [] => 0
    | t :: ts => termSize t + termsSize ts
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
    | .prop h args => .prop h (applySubstList s args)

  def applySubstList (s : List (Nat × Term)) : List Term → List Term
    | [] => []
    | t :: ts => applySubst s t :: applySubstList s ts
end

mutual
  def oneWayUnify1 (s : List (Nat × Term)) : Term → Term → Option (List (Nat × Term))
    | .var v, t =>
      match lookupSubst v s with
      | some t' => if termEq t t' then some s else none
      | none => some ((v, t) :: s)
    | .prop h1 a1, .prop h2 a2 =>
      if h1 == h2 then oneWayUnifyList s a1 a2 else none
    | _, _ => none

  def oneWayUnifyList (s : List (Nat × Term)) : List Term → List Term → Option (List (Nat × Term))
    | [], [] => some s
    | p :: ps, t :: ts =>
      match oneWayUnify1 s p t with
      | some s' => oneWayUnifyList s' ps ts
      | none => none
    | _, _ => none
end

/-! ### Gabriel Boyer Lemma Database (head-indexed) -/

def lemmasImplies : List (Term × Term) :=
  [ (p2 symImplies v0 v1, p3 symIf v0 (p3 symIf v1 tTrue tFalse) tTrue) ]

def lemmasAnd : List (Term × Term) :=
  [ (p2 symAnd v0 v1, p3 symIf v0 (p3 symIf v1 tTrue tFalse) tFalse) ]

def lemmasOr : List (Term × Term) :=
  [ (p2 symOr v0 v1, p3 symIf v0 tTrue (p3 symIf v1 tTrue tFalse)) ]

def lemmasNot : List (Term × Term) :=
  [ (p1 symNot v0, p3 symIf v0 tFalse tTrue) ]

def lemmasIff : List (Term × Term) :=
  [ (p2 symIff v0 v1, p2 symAnd (p2 symImplies v0 v1) (p2 symImplies v1 v0)) ]

def lemmasBoolean : List (Term × Term) :=
  [ (p1 symBoolean v0, p2 symOr (p2 symEqual v0 tTrue) (p2 symEqual v0 tFalse)) ]

def lemmasIf : List (Term × Term) :=
  [ (p3 symIf (p3 symIf v0 v1 v2) v3 v4,
     p3 symIf v0 (p3 symIf v1 v3 v4) (p3 symIf v2 v3 v4)) ]

def lemmasEqual : List (Term × Term) :=
  [ (p2 symEqual (p2 symPlus v0 v1) tZero,
     p2 symAnd (p1 symZerop v0) (p1 symZerop v1)),
    (p2 symEqual (p2 symPlus v0 v1) (p2 symPlus v0 v2),
     p2 symEqual (p1 symFix v1) (p1 symFix v2)),
    (p2 symEqual tZero (p2 symDifference v0 v1),
     p1 symNot (p2 symLessp v1 v0)),
    (p2 symEqual v0 (p2 symDifference v0 v1),
     p2 symAnd (p1 symNumberp v0) (p2 symOr (p2 symEqual v0 tZero) (p1 symZerop v1))),
    (p2 symEqual (p2 symTimes v0 v1) tZero,
     p2 symOr (p1 symZerop v0) (p1 symZerop v1)),
    (p2 symEqual (p2 symAppend v0 v1) (p2 symAppend v0 v2),
     p2 symEqual v1 v2),
    (p2 symEqual v1 (p2 symTimes v0 v1),
     p2 symOr (p2 symEqual v1 tZero) (p2 symAnd (p1 symNumberp v1) (p2 symEqual v0 tOne))),
    (p2 symEqual v0 (p2 symTimes v0 v1),
     p2 symOr (p2 symEqual v0 tZero) (p2 symAnd (p1 symNumberp v0) (p2 symEqual v1 tOne))),
    (p2 symEqual (p2 symTimes v0 v1) tOne,
     p2 symAnd (p1 symNot (p2 symEqual v0 tZero))
       (p2 symAnd (p1 symNot (p2 symEqual v1 tZero))
         (p2 symAnd (p1 symNumberp v0)
           (p2 symAnd (p1 symNumberp v1)
             (p2 symAnd (p2 symEqual (p1 symSub1 v0) tZero)
                        (p2 symEqual (p1 symSub1 v1) tZero)))))),
    (p2 symEqual (p2 symDifference v0 v1) (p2 symDifference v2 v1),
     p3 symIf (p2 symLessp v0 v1) (p1 symNot (p2 symLessp v1 v2))
       (p3 symIf (p2 symLessp v2 v1) (p1 symNot (p2 symLessp v1 v0))
         (p2 symEqual (p1 symFix v0) (p1 symFix v2)))),
    (p2 symEqual (p2 symLessp v0 v1) v2,
     p3 symIf (p2 symLessp v0 v1) (p2 symEqual tTrue v2) (p2 symEqual tFalse v2)),
    (p2 symEqual v0 v0, tTrue),
    (p2 symEqual tTrue tFalse, tFalse),
    (p2 symEqual tFalse tTrue, tFalse) ]

def lemmasPlus : List (Term × Term) :=
  [ (p2 symPlus (p2 symPlus v0 v1) v2, p2 symPlus v0 (p2 symPlus v1 v2)),
    (p2 symPlus (p2 symRemainder v0 v1) (p2 symTimes v1 (p2 symQuotient v0 v1)), p1 symFix v0),
    (p2 symPlus v0 (p1 symAdd1 v1), p3 symIf (p1 symNumberp v1) (p1 symAdd1 (p2 symPlus v0 v1)) (p1 symAdd1 v0)),
    (p2 symPlus v0 tZero, p1 symFix v0),
    (p2 symPlus tZero v0, p1 symFix v0) ]

def lemmasDifference : List (Term × Term) :=
  [ (p2 symDifference v0 v0, tZero),
    (p2 symDifference (p2 symPlus v0 v1) v0, p1 symFix v1),
    (p2 symDifference (p2 symPlus v1 v0) v0, p1 symFix v1),
    (p2 symDifference (p2 symPlus v0 v1) (p2 symPlus v0 v2), p2 symDifference v1 v2),
    (p2 symDifference (p2 symTimes v1 v2) (p2 symTimes v1 v0), p2 symTimes v1 (p2 symDifference v2 v0)),
    (p2 symDifference (p1 symAdd1 (p2 symPlus v1 v2)) v2, p1 symAdd1 v1),
    (p2 symDifference (p1 symAdd1 (p1 symAdd1 v0)) tTwo, p1 symFix v0) ]

def lemmasTimes : List (Term × Term) :=
  [ (p2 symTimes v0 (p2 symPlus v1 v2), p2 symPlus (p2 symTimes v0 v1) (p2 symTimes v0 v2)),
    (p2 symTimes (p2 symTimes v0 v1) v2, p2 symTimes v0 (p2 symTimes v1 v2)),
    (p2 symTimes v0 (p2 symDifference v2 v3), p2 symDifference (p2 symTimes v2 v0) (p2 symTimes v3 v0)),
    (p2 symTimes v0 (p1 symAdd1 v1), p3 symIf (p1 symNumberp v1) (p2 symPlus v0 (p2 symTimes v0 v1)) (p1 symFix v0)) ]

def lemmasRemainder : List (Term × Term) :=
  [ (p2 symRemainder v0 tOne, tZero),
    (p2 symRemainder v0 v0, tZero),
    (p2 symRemainder (p2 symTimes v0 v1) v0, tZero),
    (p2 symRemainder (p2 symTimes v0 v1) v1, tZero) ]

def lemmasQuotient : List (Term × Term) :=
  [ (p2 symQuotient (p2 symPlus v0 (p2 symPlus v0 v1)) tTwo, p2 symPlus v0 (p2 symQuotient v1 tTwo)),
    (p2 symQuotient (p2 symTimes v1 v0) v1, p3 symIf (p1 symZerop v1) tZero (p1 symFix v0)) ]

def lemmasLessp : List (Term × Term) :=
  [ (p2 symLessp (p2 symRemainder v0 v1) v1, p1 symNot (p1 symZerop v1)),
    (p2 symLessp (p2 symQuotient v0 v1) v0,
     p2 symAnd (p1 symNot (p1 symZerop v0))
       (p3 symIf (p1 symZerop v1) tTrue (p1 symNot (p2 symEqual v1 tOne)))),
    (p2 symLessp (p2 symRemainder v0 v1) v0,
     p2 symAnd (p1 symNot (p1 symZerop v1))
       (p2 symAnd (p1 symNot (p1 symZerop v0)) (p1 symNot (p2 symLessp v0 v1)))),
    (p2 symLessp (p2 symPlus v0 v1) (p2 symPlus v0 v2), p2 symLessp v1 v2),
    (p2 symLessp (p2 symTimes v0 v2) (p2 symTimes v1 v2), p2 symAnd (p1 symNot (p1 symZerop v2)) (p2 symLessp v0 v1)),
    (p2 symLessp v1 (p2 symPlus v0 v1), p1 symNot (p1 symZerop v0)) ]

def lemmasZerop : List (Term × Term) :=
  [ (p1 symZerop v0, p2 symEqual v0 tZero) ]

def lemmasFix : List (Term × Term) :=
  [ (p1 symFix v0, p3 symIf (p1 symNumberp v0) v0 tZero) ]

def lemmasNumberp : List (Term × Term) :=
  [ (p1 symNumberp (p2 symPlus v0 v1), tTrue),
    (p1 symNumberp (p2 symTimes v0 v1), tTrue),
    (p1 symNumberp (p2 symDifference v0 v1), tTrue),
    (p1 symNumberp (p2 symRemainder v0 v1), tTrue),
    (p1 symNumberp (p2 symQuotient v0 v1), tTrue),
    (p1 symNumberp (p1 symLength v0), tTrue),
    (p1 symNumberp (p1 symAdd1 v0), tTrue),
    (p1 symNumberp tZero, tTrue) ]

def lemmasAppend : List (Term × Term) :=
  [ (p2 symAppend (p2 symAppend v0 v1) v2, p2 symAppend v0 (p2 symAppend v1 v2)),
    (p2 symAppend v0 tNil, v0) ]

def lemmasReverse : List (Term × Term) :=
  [ (p1 symReverse (p2 symAppend v0 v1), p2 symAppend (p1 symReverse v1) (p1 symReverse v0)),
    (p1 symReverse tNil, tNil) ]

def lemmasMember : List (Term × Term) :=
  [ (p2 symMember v0 (p2 symAppend v1 v2), p2 symOr (p2 symMember v0 v1) (p2 symMember v0 v2)),
    (p2 symMember v0 (p1 symReverse v1), p2 symMember v0 v1),
    (p2 symMember v0 tNil, tFalse) ]

def lemmasLength : List (Term × Term) :=
  [ (p1 symLength (p1 symReverse v0), p1 symLength v0),
    (p1 symLength (p2 symAppend v0 v1), p2 symPlus (p1 symLength v0) (p1 symLength v1)) ]

def lemmasFor (head : Nat) : List (Term × Term) :=
  if head == symImplies then lemmasImplies
  else if head == symAnd then lemmasAnd
  else if head == symOr then lemmasOr
  else if head == symNot then lemmasNot
  else if head == symIff then lemmasIff
  else if head == symBoolean then lemmasBoolean
  else if head == symIf then lemmasIf
  else if head == symEqual then lemmasEqual
  else if head == symPlus then lemmasPlus
  else if head == symDifference then lemmasDifference
  else if head == symTimes then lemmasTimes
  else if head == symRemainder then lemmasRemainder
  else if head == symQuotient then lemmasQuotient
  else if head == symLessp then lemmasLessp
  else if head == symZerop then lemmasZerop
  else if head == symFix then lemmasFix
  else if head == symNumberp then lemmasNumberp
  else if head == symAppend then lemmasAppend
  else if head == symReverse then lemmasReverse
  else if head == symMember then lemmasMember
  else if head == symLength then lemmasLength
  else []

/-! ### Rewriting & Tautology Prover -/

def rewriteWithLemmas (rewr : Term → Term) (term : Term) : List (Term × Term) → Term
  | [] => term
  | (lhs, rhs) :: rest =>
    match oneWayUnify1 [] lhs term with
    | some s => rewr (applySubst s rhs)
    | none => rewriteWithLemmas rewr term rest

def rewrite : Nat → Term → Term
  | 0, t => t
  | _ + 1, .var v => .var v
  | fuel + 1, .prop h args =>
    let rec mapArgs : List Term → List Term
      | [] => []
      | a :: as => rewrite fuel a :: mapArgs as
    let t' := Term.prop h (mapArgs args)
    rewriteWithLemmas (rewrite fuel) t' (lemmasFor h)

def memTerm (x : Term) : List Term → Bool
  | [] => false
  | y :: ys => termEq x y || memTerm x ys

def truep (x : Term) (lst : List Term) : Bool :=
  match x with
  | .prop h [] => if h == symTrue then true else memTerm x lst
  | _ => memTerm x lst

def falsep (x : Term) (lst : List Term) : Bool :=
  match x with
  | .prop h [] => if h == symFalse then true else memTerm x lst
  | _ => memTerm x lst

def tautologyp : Nat → Term → List Term → List Term → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, trueLst, falseLst =>
    if truep x trueLst then true
    else if falsep x falseLst then false
    else
      match x with
      | .prop h [a, b, c] =>
        if h == symIf then
          if truep a trueLst then tautologyp fuel b trueLst falseLst
          else if falsep a falseLst then tautologyp fuel c trueLst falseLst
          else tautologyp fuel b (a :: trueLst) falseLst &&
               tautologyp fuel c trueLst (a :: falseLst)
        else false
      | _ => false

def tautp (t : Term) : Bool × Nat :=
  let r := rewrite 128 t
  (tautologyp 256 r [] [], termSize r)

/-! ### Classic Gabriel Boyer Test Formulas -/

def gabrielSubst : List (Nat × Term) :=
  [ (0, p1 symF (p2 symPlus (p2 symPlus tA tB) (p2 symPlus tC tZero))),
    (1, p1 symF (p2 symTimes (p2 symTimes tA tB) (p2 symPlus tC tD))),
    (2, p1 symF (p1 symReverse (p2 symAppend (p2 symAppend tA tB) tNil))),
    (3, p2 symEqual (p2 symPlus tA tB) (p2 symDifference tX tY)),
    (4, p2 symLessp (p2 symRemainder tA tB) (p2 symMember tA (p1 symLength tB))) ]

def gabrielFormula : Term :=
  p2 symImplies
    (p2 symAnd (p2 symImplies v0 v1)
      (p2 symAnd (p2 symImplies v1 v2)
        (p2 symAnd (p2 symImplies v2 v3)
                   (p2 symImplies v3 v4))))
    (p2 symImplies v0 v4)

def contrapositiveFormula : Term :=
  p2 symImplies
    (p2 symAnd (p2 symImplies v0 v1) (p2 symImplies v1 v2))
    (p2 symImplies (p1 symNot v2) (p1 symNot v0))

def nonTautFormula : Term :=
  p2 symImplies
    (p2 symAnd (p2 symImplies v0 v1) (p2 symImplies v2 v3))
    (p2 symImplies v0 v4)

def mkObligation (idx : Nat) : Term :=
  match idx % 3 with
  | 0 => applySubst gabrielSubst gabrielFormula
  | 1 => applySubst gabrielSubst contrapositiveFormula
  | _ => applySubst gabrielSubst nonTautFormula

def runIters : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    let (ok, sz) := tautp (mkObligation idx)
    let step := sz * 3 + (if ok then 1 else 0)
    runIters fuel (idx + 1) (acc + step)

def entryAux (n : Nat) : Nat :=
  let iters := if n == 0 then 1 else n
  runIters iters 0 0

end BoyerBench

/-- Pure benchmark entry: Gabriel Boyer-Moore tautology prover over `n` obligations. -/
def entry (n : Nat) : Nat := BoyerBench.entryAux n

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: boyer N"; pure 1
