import IxCC.Src.Table.NatEntry
import IxCC.Src.Sort
import IxCC.Cfg.Rc.NatCells
import IxCC.Recheck.Produce
import IxCC.Src.AutoHints

/-! # The `Nat` library of a counted-cells compile (`IxCC.Recheck.NatLib`)

Which constants are the slow entries of the `Nat` primitives, and how they join the program.

* `check` selects, per primitive, the entry the program proves to be that primitive
  (`Src.Table.checkNatEntry`: a safe level-monomorphic theorem stating the canonical equation,
  with a standard axiom closure). Candidates come from an untrusted statement scan
  (`Src.AutoHints.discoverNatLib`); `check` sorts them itself and takes, per primitive, the least
  passing one by address, so its result depends only on the program and the candidate set, which
  the producer and a replay both recompute from the admitted environment.
* `attach` appends the selected entries to the program's roots after the user's roots, before
  the front, so that each has a function; they are internal: the cells lowering wraps and exports
  only the user's roots.
* `prepare` reads the candidates into the program (`reread`: entries by statement, theorems with
  their proofs, over the environment the kernel already accepted), then runs `check` and
  `attach`, and withdraws every unfolding proposal that would replace a selected entry's body
  (`rewritesEntry`), so that each entry is compiled from its own definition.
* `repChecked` refuses (`natlib.rep`) a built table that binds a representation primitive
  without its equations (`natRepMissing`).
* `slow` maps each primitive to its entry's function, and `slowChecked` refuses an entry whose
  arity is not the primitive's (`natlib.abi`) and a program whose user code applies a primitive
  with no entry (`natlib.missing`, `missing`). -/

set_option autoImplicit false

namespace IxCC.Recheck.NatLib

open IxCC.Ixon

/-- A selected entry: the primitive, the entry constant and the theorem stating its equation. -/
structure Entry where
  op : Lam.Prim
  entry : Src.CId
  thm : Src.CId
  deriving DecidableEq, Repr, Inhabited

/-- The order `check` takes candidates in: by entry address, then theorem address. -/
def candLt (x y : Ixon.Address × Ixon.Address) : Bool :=
  match x.1.cmpBytes y.1 with
  | .lt => true
  | .eq => x.2.cmpBytes y.2 == .lt
  | .gt => false

/-- One candidate, given the entries selected so far: selected when both addresses are read,
its statement is the canonical equation of an operation no earlier candidate took, its entry is
no root of `p`, and `checkNatEntry` accepts; otherwise a diagnostic naming the operation where
there is one. -/
def step (p : Src.Program) (acc : List Entry × List (Option Lam.Prim × String))
    (cand : Ixon.Address × Ixon.Address) : List Entry × List (Option Lam.Prim × String) :=
  let (E, diags) := acc
  match p.lookup cand.1, p.lookup cand.2 with
  | some c, some t =>
    match Src.Table.natEntryOp? p c t with
    | none =>
      (E, diags ++ [(none, s!"natlib.statement: theorem {cand.2} states no entry equation")])
    | some op =>
      if E.any (·.op == op) then acc
      else if p.roots.any (·.2 == c) then
        (E, diags ++ [(some op,
          s!"natlib.rootIsEntry: {op.name}: entry {cand.1} is a root of the program")])
      else
        match Src.Table.checkNatEntry p op c t with
        | .ok () => (E ++ [{ op, entry := c, thm := t }], diags)
        | .error m => (E, diags ++ [(some op, m)])
  | _, _ => (E, diags ++ [(none, s!"natlib.statement: candidate {cand.1} / {cand.2} is not read")])

/-- **The selected entries** of `p` among the candidates `cands` (`(entry, theorem)` addresses),
at most one per operation, in the order of the sorted candidates, with the diagnostics of the
candidates refused. Independent of the order of `cands`. -/
def check (p : Src.Program) (cands : List (Ixon.Address × Ixon.Address)) :
    List Entry × List (Option Lam.Prim × String) :=
  (Src.msort candLt cands).foldl (step p) ([], [])

/-- `p` with the entries appended to its roots, after the user's roots. -/
def attach (p : Src.Program) (E : List Entry) : Src.Program :=
  { p with roots := p.roots ++ E.map fun e => (p.addr e.entry, e.entry) }

/-- The slow entries of a program whose first `nUser` exports are the user's roots and whose
next exports are the functions of `E`'s entries, in order (`attach`). -/
def slow (E : List Entry) (exports : List Fir.FunId) (nUser : Nat) : Rt.NatCells.NatSlow where
  entry op := ((E.zip (exports.drop nUser)).find? (·.1.op == op)).map (·.2)

/-- The `Nat` primitives an instruction may take a slow edge for: a `Nat` primitive, and the
`natSucc` peel of a natural (`natPred`'s entry, `Rt.NatCells.projCells`). -/
def usedRhs (succ : Option Key.CtorKey) : Fir.Rhs → List Lam.Prim
  | .prim op _ => if Rt.NatCells.natPrims.contains op then [op] else []
  | .proj _ c _ => if succ == some c then [.natPred] else []
  | _ => []

mutual
/-- The primitives of a body that may take a slow edge (`usedRhs`). -/
def usedCode (succ : Option Key.CtorKey) : Fir.Code → List Lam.Prim
  | .bind _ r k => usedRhs succ r ++ usedCode succ k
  | .jp _ _ _ b k => usedCode succ b ++ usedCode succ k
  | .case _ alts d => usedAlts succ alts ++ usedOpt succ d
  | .jmp .. | .ret _ | .tcall .. | .trap => []
def usedAlts (succ : Option Key.CtorKey) : List Fir.Alt → List Lam.Prim
  | [] => []
  | .mk _ b :: rest => usedCode succ b ++ usedAlts succ rest
def usedOpt (succ : Option Key.CtorKey) : Option Fir.Code → List Lam.Prim
  | none => []
  | some c => usedCode succ c
end

/-- A primitive that a function reachable from `users` applies (`usedCode`) and that has no slow
entry in `S`: a superset of the primitives whose slow edge the cells lowering emits there. -/
def missing (F : Fir.Program) (users : List Fir.FunId) (S : Rt.NatCells.NatSlow) :
    Option Lam.Prim :=
  (Cfg.Rc.NatCells.reachFrom F users).toList.findSome? fun (f, _) =>
    ((F.fun? f).map fun fd => usedCode F.known.natSucc fd.body).bind fun ops =>
      ops.find? fun op => (S.entry op).isNone

/-- The entry of a primitive whose function does not take the primitive's arity. -/
def abiRefusal (F : Fir.Program) (S : Rt.NatCells.NatSlow) : Option String :=
  Rt.NatCells.natPrims.findSome? fun op => (S.entry op).bind fun g =>
    if ((F.fun? g).map (·.params.length)) == some op.arity then none
    else some s!"natlib.abi: the entry f{g} of {op.name} does not take {op.arity} arguments"

/-- **The checked slow entries** of the front `F`, whose first `nUser` exports are the user's
roots and whose next ones are `E`'s entries: `slow`, refused when an entry's arity is not its
primitive's (`natlib.abi`) or when a function the user's roots reach applies a primitive with no
entry (`natlib.missing`, naming the diagnostics of that primitive's refused candidates). -/
def slowChecked (F : Fir.Program) (E : List Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) : Except Err Rt.NatCells.NatSlow := do
  let S := slow E F.exports nUser
  if let some m := abiRefusal F S then throw { stage := .rt, code := "natlib.abi", message := m }
  if let some op := missing F (F.exports.take nUser) S then
    let why := (diags.filter (·.1 == some op)).map (·.2)
    throw { stage := .rt, code := "natlib.missing"
            message := s!"{op.name}: the closure carries no checked library entry for this \
              primitive{if why.isEmpty then "" else s!" ({"; ".intercalate why})"}" }
  pure S

/-- `inp` read again with the candidates `cands` among its seeds (`Seeds.withNatLib`), over the
environment and kernel acceptance ingress already established: the same roots, pins and
faithful reading (`Reading.build`) as `Recheck.ingressHints`. -/
def reread (inp : Input) (cands : Array (Ixon.Address × Ixon.Address)) : Except Err Input := do
  let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let seeds := (Src.Ingress.Seeds.of inp.hints pins).withNatLib cands
  let records ← (Src.Ingress.reach inp.env seeds).mapError fun m =>
    { stage := .ingress, code := "decode", message := m }
  let p ← (Src.Ingress.readConsts inp.env records (inp.hints.roots.map (·.1))).mapError fun m =>
    { stage := .ingress, code := "ingress", message := m }
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build inp.kernel.acc p).mapError fun m =>
    { stage := .ingress, code := "faithful", message := m }
  pure { inp with program := p, kernel := { inp.kernel with rd } }

/-- The representation primitives the program's table binds, each with whether it is bound in
primitive mode (its own constant in the theorem slot: no table theorem, `Table.checkArrayEntry`). -/
def natRepBindings (p : Src.Program) : List (Src.ArrayOp × Bool) :=
  (List.range p.size).filterMap fun c =>
    match p.table.resolveOf c with
    | some (.array op thm) => if op.isNatRep then some (op, thm == c) else none
    | _ => none

/-- **The representation equations a closure lacks**, by library name, when its table binds a
representation primitive: the successor and `cons` equations as the table theorems of `toLimbs`
and `ofLimbs` (bound in primitive mode otherwise), and the zero and `nil` equations among the
environment's theorems (`eqns`, from `Src.AutoHints.discoverNatRepEqns`: primitive and number of
leading `∀`s). The grounding (`natRepB`) needs all four. -/
def natRepMissing (p : Src.Program) (eqns : Unit → List (Src.ArrayOp × Nat)) : List String :=
  let bs := natRepBindings p
  if bs.isEmpty then []
  else
    let unbound (op : Src.ArrayOp) (name : String) : List String :=
      if bs.any fun b => b.1 == op && b.2 then [name] else []
    let es := eqns ()
    let absent (op : Src.ArrayOp) (name : String) : List String :=
      if es.contains (op, 0) then [] else [name]
    unbound .toLimbs "IxCC.NatRep.toLimbs_succ_eqn" ++
      unbound .ofLimbs "IxCC.NatRep.ofLimbs_cons_eqn" ++
      absent .toLimbs "IxCC.NatRep.toLimbs_zero_eqn" ++
      absent .ofLimbs "IxCC.NatRep.ofLimbs_nil_eqn"

/-- **The `natlib.rep` refusal**: with entries `E` selected, `src` (a program whose table is
built, `Src.Table.build`) is refused when its table binds a representation primitive and the
closure of `inp` lacks one of the representation equations (`natRepMissing`). -/
def repChecked (inp : Input) (E : List Entry) (src : Src.Program) : Except Err Unit := do
  if E.isEmpty then return
  let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let missingRep := natRepMissing src fun _ => Src.AutoHints.discoverNatRepEqns inp.env pins
  unless missingRep.isEmpty do
    throw { stage := .rt, code := "natlib.rep"
            message := s!"the closure carries no {", ".intercalate missingRep} (the \
              representation equations of IxCC.NatRep.toLimbs and ofLimbs, which the library's \
              entries reach)" }

/-- Whether `prop` is an unfolding proposal (`.eqn`) about one of the entries `E` of `p` whose
theorem's right side does not mention the entry. Accepted, it would replace the entry's body (its
own implementation) by that right side: for the entry's correctness theorem
(`NatEntry.gcd a b = Nat.gcd a b`, `add a b = a + b`), by the very primitive whose slow edge calls
the entry. A right side that mentions the entry is a recursive unfolding, not such a replacement;
a theorem `p` does not read as an equation is refused by `Src.Table.build` either way. -/
def rewritesEntry (p : Src.Program) (E : List Entry) (prop : Src.Proposal) : Bool :=
  prop.kind == .eqn &&
    match p.lookup prop.subject with
    | none => false
    | some c =>
      E.any (·.entry == c) &&
        match (prop.theorem?.bind p.lookup).bind p.decl? with
        | some (.thm _ _ ty _) =>
          match Src.Table.eqApp? p ty.pis.2 with
          | some (_, _, rhs) => !rhs.mentions c
          | none => true
        | _ => true

/-- What `prepare` gives: the input whose program has the entries as roots after the user's
`nUser` roots, the entries, and the diagnostics of the candidates refused. -/
structure Prepared where
  input : Input
  entries : List Entry
  nUser : Nat
  diags : List (Option Lam.Prim × String)

/-- **The input of a counted-cells compile**: the candidates of the admitted environment
(`Src.AutoHints.discoverNatLib`), read into the program (`reread`), selected (`check`) and
attached as roots after the user's (`attach`), with the proposals that would replace a selected
entry's body withdrawn (`rewritesEntry`), whether discovered or read from a sidecar. -/
def prepare (inp : Input) : Except Err Prepared := do
  let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let cands := Src.AutoHints.discoverNatLib inp.env pins
  let inp ← reread inp cands
  let (entries, diags) := check inp.program cands.toList
  let proposals := inp.hints.proposals.filter fun prop => !rewritesEntry inp.program entries prop
  let nUser := inp.program.roots.length
  pure { input := { inp with program := attach inp.program entries
                             hints := { inp.hints with proposals } }
         entries, nUser, diags }

end IxCC.Recheck.NatLib
