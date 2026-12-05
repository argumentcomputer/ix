import IxCC.Fir.Syntax

/-! # Dead Join-Point Erasure on FIR (`IxCCAiur.DeadJpErase`)

Drops unreferenced `.jp j ps r b k` declarations bottom-up from FIR function bodies before
`PolyShapeInfer` and `TypedLower`.

Front-end inlining can leave unreferenced `.jp` declarations behind when all call sites of a
join point are inlined into enclosing `case` arms. If left in FIR, `PolyShapeInfer`'s unseen
join-parameter fallback assigns `.any` to dead join-point parameters and walks the dead body,
poisoning live callees and data types with `Obj` boxing, and `TypedLower` emits dead `Prog::j*`
chips for them.

Because erasure runs bottom-up (erasing `k` to `k'` before testing whether `j` occurs free in
`k'`), transitively dead join points are removed in a single linear pass.

Semantic preservation (`evalCall (eraseProgram P).1 k f vs = evalCall P k f vs`, exact two-way
equality for all fuel `k`, functions `f`, and arguments `vs`) is proved in
`IxCCAiur.DeadJpEraseProof`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.DeadJpErase

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program)

mutual

/-- True iff `j` occurs as a free `.jmp j _` inside `c`, respecting `Fir.eval` scoping:
`j'` is always bound in the continuation `k`, and is bound in the body `b` iff `r = true`
(since a non-recursive join point evaluates `b` with `e.after rest = rest`, so any jump to `j'`
inside `b` targets an outer binding of `j'`). -/
def codeHasJmp (j : JoinId) : Code → Bool
  | .bind _ _ k => codeHasJmp j k
  | .jp j' _ r b k =>
    (if r && j' == j then false else codeHasJmp j b) ||
    (if j' == j then false else codeHasJmp j k)
  | .jmp j' _ => j' == j
  | .case _ alts d => altsHasJmp j alts || optHasJmp j d
  | .ret _ | .tcall _ _ | .trap => false

/-- True iff `j` occurs free in any alternative of `alts`. -/
def altsHasJmp (j : JoinId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasJmp j b || altsHasJmp j rest

/-- True iff `j` occurs free in an optional default branch `d`. -/
def optHasJmp (j : JoinId) : Option Code → Bool
  | none => false
  | some c => codeHasJmp j c

end

mutual

/-- Bottom-up dead join-point erasure on FIR code: drops `.jp j ps r b k` whenever `j` has no
free `.jmp j _` in the already-erased continuation `eraseCode k`. -/
def eraseCode : Code → Code
  | .bind x r k => .bind x r (eraseCode k)
  | .jp j ps r b k =>
    let k' := eraseCode k
    if !codeHasJmp j k' then k'
    else .jp j ps r (eraseCode b) k'
  | .case x alts d => .case x (eraseAlts alts) (eraseOpt d)
  | c => c

/-- Apply `eraseCode` to each `case` alternative body. -/
def eraseAlts : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (eraseCode b) :: eraseAlts rest

/-- Apply `eraseCode` to an optional `case` default branch. -/
def eraseOpt : Option Code → Option Code
  | none => none
  | some c => some (eraseCode c)

end

mutual

/-- Single-pass dead join-point erasure returning both the erased code and the count of dropped
`.jp` declarations. -/
def eraseCodeCount : Code → Code × Nat
  | .bind x r k =>
    let (k', n) := eraseCodeCount k
    (.bind x r k', n)
  | .jp j ps r b k =>
    let (k', nk) := eraseCodeCount k
    if !codeHasJmp j k' then (k', nk + 1)
    else
      let (b', nb) := eraseCodeCount b
      (.jp j ps r b' k', nk + nb)
  | .case x alts d =>
    let (alts', na) := eraseAltsCount alts
    let (d', nd) := eraseOptCount d
    (.case x alts' d', na + nd)
  | c => (c, 0)

def eraseAltsCount : List Alt → List Alt × Nat
  | [] => ([], 0)
  | .mk key b :: rest =>
    let (b', n1) := eraseCodeCount b
    let (rest', n2) := eraseAltsCount rest
    (.mk key b' :: rest', n1 + n2)

def eraseOptCount : Option Code → Option Code × Nat
  | none => (none, 0)
  | some c =>
    let (c', n) := eraseCodeCount c
    (some c', n)

end

/-- Erase dead join points from one FIR function, preserving its key, parameters, and var count. -/
def eraseFun (fd : Fun) : Fun :=
  { fd with body := eraseCode fd.body }

/-- Counting counterpart of `eraseFun`. -/
def eraseFunCount (fd : Fun) : Fun × Nat :=
  let (body', n) := eraseCodeCount fd.body
  ({ fd with body := body' }, n)

/-- Map a counting function over a `Src.NatMap`, summing the counts. -/
def mapCountNatMap {α β : Type} (f : α → β × Nat) : Src.NatMap α → Src.NatMap β × Nat
  | .leaf => (.leaf, 0)
  | .node v z o =>
    let (v', nv) := match v with
      | none => (none, 0)
      | some a => let (b, n) := f a; (some b, n)
    let (z', nz) := mapCountNatMap f z
    let (o', no) := mapCountNatMap f o
    (.node v' z' o', nv + nz + no)

/-- Erase all dead join points from every function in `P`, returning `(P', erasedCount)`.
Preserves `size`, `exports`, `ctors`, `known`, and every function's `key`, `params`, and `vars`. -/
def eraseProgram (P : Program) : Program × Nat :=
  let (funs', n) := mapCountNatMap eraseFunCount P.funs
  ({ P with funs := funs' }, n)

/-! ### Positive and Negative `#guard` Regression Controls -/

private def deadJpSample : Code :=
  .jp 0 [1] false (.ret (.var 1)) (.ret (.lit (.nat 42)))

private def liveJpSample : Code :=
  .jp 0 [1] false (.ret (.var 1)) (.jmp 0 [.lit (.nat 7)])

private def transitiveDeadJpSample : Code :=
  .jp 0 [1] false (.ret (.var 1))
    (.jp 1 [2] false (.jmp 0 [.var 2]) (.ret (.lit (.nat 9))))

private def recLiveJpSample : Code :=
  .jp 0 [1] true (.jmp 0 [.var 1]) (.jmp 0 [.lit (.nat 1)])

private def shadowedNonRecSample : Code :=
  .jp 0 [1] false (.ret (.var 1))
    (.jp 0 [2] false (.jmp 0 [.var 2]) (.jmp 0 [.lit (.nat 3)]))

private def shadowedDeadInnerSample : Code :=
  .jp 0 [1] false (.ret (.var 1))
    (.jp 0 [2] false (.ret (.var 2)) (.ret (.lit (.nat 5))))

example : eraseCodeCount deadJpSample = (.ret (.lit (.nat 42)), 1) := rfl
example : eraseCodeCount liveJpSample = (liveJpSample, 0) := rfl
example : eraseCodeCount transitiveDeadJpSample = (.ret (.lit (.nat 9)), 2) := rfl
example : eraseCodeCount recLiveJpSample = (recLiveJpSample, 0) := rfl
-- Non-recursive inner `jp 0` jumping to outer `jp 0` must keep BOTH join points!
example : eraseCodeCount shadowedNonRecSample = (shadowedNonRecSample, 0) := rfl
-- Both unused shadowed `jp 0`s are dropped bottom-up.
example : eraseCodeCount shadowedDeadInnerSample = (.ret (.lit (.nat 5)), 2) := rfl

end IxCC.AiurBackend.DeadJpErase
