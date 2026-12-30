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
  `attach`, and withdraws every unfolding proposal that would replace the code of a function the
  entries reach (`libraryOf`, `libraryProposals`) by anything but its own unfolding, so that
  the library is compiled from its own definitions.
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

private def stepC (p : Src.Program)
    (st : (List Entry × List (Option Lam.Prim × String)) × Src.Table.RefsCache)
    (cand : Ixon.Address × Ixon.Address) :
    (List Entry × List (Option Lam.Prim × String)) × Src.Table.RefsCache :=
  let ((E, diags), cache) := st
  match p.lookup cand.1, p.lookup cand.2 with
  | some c, some t =>
    match Src.Table.natEntryOp? p c t with
    | none =>
      ((E, diags ++ [(none, s!"natlib.statement: theorem {cand.2} states no entry equation")]), cache)
    | some op =>
      if E.any (·.op == op) then ((E, diags), cache)
      else if p.roots.any (·.2 == c) then
        ((E, diags ++ [(some op,
          s!"natlib.rootIsEntry: {op.name}: entry {cand.1} is a root of the program")]), cache)
      else
        let (res, cache') := Src.Table.checkNatEntryC p cache op c t
        match res with
        | .ok () => ((E ++ [{ op, entry := c, thm := t }], diags), cache')
        | .error m => ((E, diags ++ [(some op, m)]), cache')
  | _, _ => ((E, diags ++ [(none, s!"natlib.statement: candidate {cand.1} / {cand.2} is not read")]), cache)

private theorem stepC_eq (p : Src.Program) (acc : List Entry × List (Option Lam.Prim × String))
    (cache : Src.Table.RefsCache) (cand : Ixon.Address × Ixon.Address)
    (hcache : Src.Table.RefsCacheOk p cache) :
    (stepC p (acc, cache) cand).1 = step p acc cand ∧
      Src.Table.RefsCacheOk p (stepC p (acc, cache) cand).2 := by
  obtain ⟨E, diags⟩ := acc
  unfold stepC step
  dsimp only
  cases p.lookup cand.1 with
  | none => exact ⟨rfl, hcache⟩
  | some c =>
    cases p.lookup cand.2 with
    | none => exact ⟨rfl, hcache⟩
    | some t =>
      simp only
      cases Src.Table.natEntryOp? p c t with
      | none => exact ⟨rfl, hcache⟩
      | some op =>
        simp only
        cases E.any (·.op == op) with
        | true => simp only [↓reduceIte, true_and]; exact hcache
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases p.roots.any (·.2 == c) with
          | true => simp only [↓reduceIte, true_and]; exact hcache
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h := Src.Table.checkNatEntryC_eq p cache op c t hcache
            generalize hc : Src.Table.checkNatEntryC p cache op c t = r at h ⊢
            obtain ⟨res, cache'⟩ := r
            dsimp only at h ⊢
            rw [h.1]
            cases Src.Table.checkNatEntry p op c t with
            | ok u => cases u; exact ⟨rfl, h.2⟩
            | error m => exact ⟨rfl, h.2⟩

private theorem foldl_stepC_eq (p : Src.Program) :
    ∀ (cs : List (Ixon.Address × Ixon.Address))
      (acc : List Entry × List (Option Lam.Prim × String))
      (cache : Src.Table.RefsCache),
      Src.Table.RefsCacheOk p cache →
      (cs.foldl (stepC p) (acc, cache)).1 = cs.foldl (step p) acc
  | [], _, _, _ => rfl
  | cand :: rest, acc, cache, hcache => by
    simp only [List.foldl_cons]
    have h := stepC_eq p acc cache cand hcache
    rw [← h.1]
    exact foldl_stepC_eq p rest (stepC p (acc, cache) cand).1 (stepC p (acc, cache) cand).2 h.2

/-- Cached `NatLib.check` sharing one parallel-built `RefsCache` across all candidate axiom-closure walks. -/
def checkFast (p : Src.Program) (cands : List (Ixon.Address × Ixon.Address)) :
    List Entry × List (Option Lam.Prim × String) :=
  ((Src.msort candLt cands).foldl (stepC p) (([], []), Src.Table.RefsCache.parBuild p)).1

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext p cands
  unfold check checkFast
  exact (foldl_stepC_eq p (Src.msort candLt cands) ([], []) (Src.Table.RefsCache.parBuild p)
    (Src.Table.RefsCacheOk.parBuild p)).symm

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
  let roots := (inp.hints.roots.toList.map (·.1)).toArray
  let p ← (Src.Ingress.readConsts inp.env records roots).mapError fun m =>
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

/-- The constants `t` mentions, added to `acc`. -/
def termConsts : Src.Term → Src.NatSet → Src.NatSet
  | .const c _, acc => acc.insert c
  | .app f a _ _, acc => termConsts a (termConsts f acc)
  | .lam _ d t, acc | .pi _ d t, acc => termConsts t (termConsts d acc)
  | .letE _ _ _ t v b, acc => termConsts b (termConsts v (termConsts t acc))
  | .proj s _ e, acc => termConsts e (acc.insert s)
  | _, acc => acc

/-- The constants the value of the definition `c` mentions: none for any other declaration, and
none for a value whose tree exceeds `Src.Table.maxBodyNodes`, which bounds the walk (the callees
of such a value then keep their proposals). -/
def valueConsts (p : Src.Program) (c : Src.CId) : Src.NatSet :=
  match p.decl? c with
  | some (.defn _ _ _ _ v) =>
    if v.nodesLe Src.Table.maxBodyNodes then termConsts v .leaf else .leaf
  | _ => .leaf

/-- Breadth-first closure of `seen` from `frontier` (both already in `seen`) under
`valueConsts`, for at most `fuel` rounds; each round that continues adds a constant. -/
def libraryLoop (p : Src.Program) : Nat → Src.NatSet → List Src.CId → Src.NatSet
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, frontier =>
    let found : Src.NatSet := frontier.foldl (init := .leaf) fun acc c =>
      (Src.NatMap.toList (valueConsts p c)).foldl (fun acc (d, _) => acc.insert d) acc
    let new := (Src.NatMap.toList found).filterMap fun (d, _) =>
      if seen.contains d then none else some d
    libraryLoop p fuel (new.foldl Src.NatSet.insert seen) new

/-- **The `Nat` library** of `p` for the entries `E`: the constants the entries reach through
definition values (`valueConsts`), the entries included. A theorem, type or inductive is not
followed; a definition mentioned only inside a proof within a value is included. Whatever the
names, a constant of the program is in it exactly when an entry's code can call it. -/
def libraryOf (p : Src.Program) (E : List Entry) : Src.NatSet :=
  let roots := E.map (·.entry)
  libraryLoop p (p.size + 1) (Src.NatSet.ofList roots) roots

/-- Whether the constant `d` of `p` runs no code of its own: a theorem (a proof), an inductive type
or a constructor. -/
def codeless (p : Src.Program) (d : Src.CId) : Bool :=
  match p.decl? d with
  | some (.thm ..) | some (.induct ..) | some (.ctor ..) => true
  | _ => false

/-- Whether the constant `d` of `p` is a recursor. -/
def isRecursor (p : Src.Program) (d : Src.CId) : Bool :=
  match p.decl? d with
  | some (.recr ..) => true
  | _ => false

/-- Whether the definition `d` of `p` is a `casesOn` (`Src.Table.casesOnShape`,
`Src.Table.sparseCasesShape`): a recursor applied to select a case, without recursion. -/
def casesShaped (p : Src.Program) (d : Src.CId) : Bool :=
  (Src.Table.casesOnShape p d).isSome || (Src.Table.sparseCasesShape p d).isSome

/-- Breadth-first search from `frontier` (already in `seen`) through definition values
(`valueConsts`), entering no `casesOn` (`casesShaped`), for at most `fuel` rounds: whether a
value it enters mentions a recursor. -/
def recursorLoop (p : Src.Program) : Nat → Src.NatSet → List Src.CId → Bool
  | 0, _, _ | _, _, [] => false
  | fuel + 1, seen, frontier =>
    let found : Src.NatSet := frontier.foldl (init := .leaf) fun acc c =>
      if casesShaped p c then acc
      else (Src.NatMap.toList (valueConsts p c)).foldl (fun acc (d, _) => acc.insert d) acc
    let found := Src.NatMap.toList found
    found.any (fun (d, _) => isRecursor p d) ||
      let new := found.filterMap fun (d, _) => if seen.contains d then none else some d
      recursorLoop p fuel (new.foldl Src.NatSet.insert seen) new

/-- Whether running the constant `h` of `p` can run a recursor: `h` is one, or a recursor is
mentioned by a definition value reached from `h` through definition values without entering a
`casesOn` (`recursorLoop`). Recursion machinery passes this (`Nat.brecOn`, `WellFounded.Nat.fix`
through its fuelled loop), and so does every recursive function. -/
def runsRecursor (p : Src.Program) (h : Src.CId) : Bool :=
  isRecursor p h || recursorLoop p (p.size + 1) (Src.NatSet.ofList [h]) [h]

/-- Whether `t` mentions only constants that run no code (`codeless`). -/
def onlyCodeless (p : Src.Program) (t : Src.Term) : Bool :=
  (Src.NatMap.toList (termConsts t .leaf)).all fun (d, _) => codeless p d

/-- The value of the definition `c` of `p` under its leading λs, as `h args` with a constant
head `h` other than `c`; `none` for any other value, declaration, or a value whose tree exceeds
`Src.Table.maxBodyNodes`. -/
def valueCall? (p : Src.Program) (c : Src.CId) : Option (Src.CId × List Src.Term.Arg) :=
  match p.decl? c with
  | some (.defn _ _ _ _ v) =>
    if v.nodesLe Src.Table.maxBodyNodes then
      match v.lams.2.spine with
      | (.const h _, args) => if h != c then some (h, args) else none
      | _ => none
    else none
  | _ => none

/-- Whether one of `args`, given to the constant `h` of `p`, sits at a parameter whose declared
domain in `h`'s type is a function type (`Π`) and mentions a constant that runs code: the
argument is code handed to `h` as a function. -/
def passesCode (p : Src.Program) (h : Src.CId) (args : List Src.Term.Arg) : Bool :=
  match p.decl? h with
  | some d =>
    (args.zip d.type.pis.1).any fun ((a, _, _), (_, dom)) =>
      (match dom with | .pi .. => true | _ => false) && !onlyCodeless p a
  | none => false

/-- **Whether the definition `c` of `p` is recursive by its value**, for at most `fuel` steps of
the second case: its value under its leading λs is `h args` (`valueCall?`) and either
* `h` runs a recursor (`runsRecursor`) and some argument hands `h` code as a function
  (`passesCode`): `c`'s body is the functional of recursion machinery (`T.brecOn` with `c._f`,
  `WellFounded.Nat.fix` with a λ, a recursor with its minor premises); or
* every argument mentions only constants that run no code (`onlyCodeless`: variables,
  constructors, types, proofs) and `h` is recursive by its value: `c` only passes its arguments
  on, possibly packed into constructors, as `f` does to `f._unary`.

A definition whose value calls a recursive function with computed data arguments
(`normalize xs := normalizeLoop xs xs.size`), or forwards its own function argument to a loop
(`WellFounded.Nat.fix`, whose `F` is a variable), is not recursive by its value. Each step of the
second case moves to the value of `h`; when `fuel` runs out the answer is `false`
(`ownUnfolding?` gives `p.size + 1`, more than any chain of distinct constants). -/
def recursiveByValue (p : Src.Program) : Nat → Src.CId → Bool
  | 0, _ => false
  | fuel + 1, c =>
    match valueCall? p c with
    | none => false
    | some (h, args) =>
      (passesCode p h args && runsRecursor p h) ||
        (args.all (fun (a, _, _) => onlyCodeless p a) && recursiveByValue p fuel h)

/-- How an unfolding proposal about a function `c` of the library `L` of `p` stands: `some (c, ty)`
with its theorem's statement `ty` when it is `c`'s own unfolding, `none` otherwise. Its own
unfolding is an equation `Src.Table.checkEqn` accepts about a function recursive by its value
(`recursiveByValue`), whose right side mentions `c` (a recursive unfolding) and no constant that
runs code (`codeless`) outside `L` but `c`: a recursive definition's `eq_def` calls what the
definition's code calls. Anything else would replace `c`'s code by that right side: an entry's
correctness theorem (`NatEntry.gcd a b = Nat.gcd a b`) by the primitive whose slow edge calls the
entry, a helper's specification (`cmpLoop a b k = compare (toNatPrefix a k) (toNatPrefix b k)`)
by computations on naturals the library exists to avoid, a recursive lemma about a definition
that is not recursive (`normalize xs = if … then normalize xs.pop else xs`) by a recursion the
definition does not have. -/
def ownUnfolding? (p : Src.Program) (L : Src.NatSet) (c : Src.CId) (prop : Src.Proposal) :
    Option (Src.CId × Src.Term) := do
  let t ← prop.theorem?.bind p.lookup
  let some (.thm _ _ ty _) := p.decl? t | none
  let (_, _, rhs) ← Src.Table.eqApp? p ty.pis.2
  guard (rhs.mentions c && (Src.NatMap.toList (termConsts rhs .leaf)).all fun (d, _) =>
    d == c || L.contains d || codeless p d)
  guard (recursiveByValue p (p.size + 1) c)
  guard (Src.Table.checkEqn p c t).isOk
  pure (c, ty)

/-- Per-program memoization caches for `libraryProposals` (`valueConsts`, `casesShaped`,
`runsRecursor`, and `recursiveByValue`), avoiding repeated BFS traversals across proposals. -/
private structure LibPropCache where
  valConsts : Array (Option (List Src.CId))
  cases : Array (Option Bool)
  runsRec : Array (Option Bool)
  recByVal : Array (Option Bool)

private def LibPropCache.empty (n : Nat) : LibPropCache :=
  { valConsts := Array.replicate n none
    cases := Array.replicate n none
    runsRec := Array.replicate n none
    recByVal := Array.replicate n none }

private def valueConstsCached (p : Src.Program) (m : LibPropCache) (c : Src.CId) :
    List Src.CId × LibPropCache :=
  match m.valConsts[c]? with
  | some (some xs) => (xs, m)
  | _ =>
    let xs := (Src.NatMap.toList (valueConsts p c)).map (·.1)
    let arr' := if h : c < m.valConsts.size then m.valConsts.set c (some xs) h else m.valConsts
    (xs, { m with valConsts := arr' })

private def casesShapedCached (p : Src.Program) (m : LibPropCache) (c : Src.CId) :
    Bool × LibPropCache :=
  match m.cases[c]? with
  | some (some b) => (b, m)
  | _ =>
    let b := casesShaped p c
    let arr' := if h : c < m.cases.size then m.cases.set c (some b) h else m.cases
    (b, { m with cases := arr' })

private def runsRecursorCached (p : Src.Program) (m : LibPropCache) (h : Src.CId) :
    Bool × LibPropCache :=
  match m.runsRec[h]? with
  | some (some b) => (b, m)
  | _ =>
    let (b, m') :=
      if isRecursor p h then (true, m)
      else Id.run do
        let mut seen : Array Bool := Array.replicate p.size false
        if hlt : h < seen.size then seen := seen.set h true hlt
        let mut frontier : List Src.CId := [h]
        let mut m := m
        let mut hit := false
        for _ in [0:p.size + 1] do
          if frontier.isEmpty then break
          let mut next : List Src.CId := []
          for c in frontier do
            let (isC, m1) := casesShapedCached p m c
            m := m1
            if isC then continue
            let (ds, m2) := valueConstsCached p m c
            m := m2
            for d in ds do
              if isRecursor p d then
                hit := true
                break
              if hlt : d < seen.size then
                if !seen[d] then
                  seen := seen.set d true hlt
                  next := d :: next
            if hit then break
          if hit then break
          frontier := next
        return (hit, m)
    let arr' := if hlt : h < m'.runsRec.size then m'.runsRec.set h (some b) hlt else m'.runsRec
    (b, { m' with runsRec := arr' })

private def recursiveByValueCached (p : Src.Program) :
    Nat → LibPropCache → Src.CId → Bool × LibPropCache
  | 0, m, _ => (false, m)
  | fuel + 1, m, c =>
    match m.recByVal[c]? with
    | some (some b) => (b, m)
    | _ =>
      let (b, m') :=
        match valueCall? p c with
        | none => (false, m)
        | some (h, args) =>
          let (hit1, m1) :=
            if passesCode p h args then runsRecursorCached p m h else (false, m)
          if hit1 then (true, m1)
          else if args.all (fun (a, _, _) => onlyCodeless p a) then
            recursiveByValueCached p fuel m1 h
          else (false, m1)
      let arr' := if hlt : c < m'.recByVal.size then m'.recByVal.set c (some b) hlt else m'.recByVal
      (b, { m' with recByVal := arr' })

/-- `ownUnfolding?` with a prebuilt address index, `LibPropCache`, and a threaded `RefsCache`. -/
private def ownUnfoldingC? (p : Src.Program) (index : Src.AddrMap Src.CId)
    (cache : Src.Table.RefsCache) (lp : LibPropCache) (L : Src.NatSet) (c : Src.CId)
    (prop : Src.Proposal) :
    Option (Src.CId × Src.Term) × Src.Table.RefsCache × LibPropCache :=
  match prop.theorem?.bind index.get? with
  | none => (none, cache, lp)
  | some t =>
    match p.decl? t with
    | some (.thm _ _ ty _) =>
      match Src.Table.eqApp? p ty.pis.2 with
      | none => (none, cache, lp)
      | some (_, _, rhs) =>
        if !(rhs.mentions c && (Src.NatMap.toList (termConsts rhs .leaf)).all fun (d, _) =>
            d == c || L.contains d || codeless p d) then
          (none, cache, lp)
        else
          let (isRec, lp') := recursiveByValueCached p (p.size + 1) lp c
          if !isRec then
            (none, cache, lp')
          else
            let (res, cache') := Src.Table.checkEqnC p cache c t
            (if res.isOk then some (c, ty) else none, cache', lp')
    | _ => (none, cache, lp)

/-- Precomputed expected `Nat.beq`/`Nat.ble` RHS terms for the 12 fixed-width word decisions,
resolved in `O(1)` via `index` (eliminating `O(props * p.size)` `Program.lookup` scans). -/
private def precomputeDecWordBoolRhss (p : Src.Program) (index : Src.AddrMap Src.CId) :
    List Src.Term :=
  let lookupPin (pin : Option Nat) : Option Src.CId :=
    pin.bind fun n => index.get? (Src.Pinned.addrOfNat n)
  let beqC? := lookupPin (p.known.pins.prim? .beq)
  let bleC? := lookupPin (p.known.pins.prim? .ble)
  let succC? := p.known.natSucc
  Src.Width.all.flatMap fun w =>
    match lookupPin (p.known.pins.wordOp? w .toNat) with
    | none => []
    | some toNatC =>
      let a : Src.Term := .app (.const toNatC []) (.var 1) .strict .rel
      let b : Src.Term := .app (.const toNatC []) (.var 0) .strict .rel
      let tEq := beqC?.map fun beqC =>
        .app (.app (.const beqC []) a .strict .rel) b .strict .rel
      let tLt := bleC?.bind fun bleC => succC?.map fun succC =>
        .app (.app (.const bleC []) (.app (.const succC []) a .strict .rel) .strict .rel) b .strict .rel
      let tLe := bleC?.map fun bleC =>
        .app (.app (.const bleC []) a .strict .rel) b .strict .rel
      [tEq, tLt, tLe].filterMap id

/-- Whether an `.eqn` proposal states a fixed-width word decision equation
(`UInt{8,16,32,64}.dec{Eq,Lt,Le} = @Decidable.intro _ (Nat.beq/ble (toNat _) (toNat _)) _`):
kept even when the `Nat` library reaches the decision constant so word comparisons inside
`IxMP` do not unfold through `BitVec.toNat` → `Fin.val (2^w)` → `Nat.pow`. -/
private def isWordDecPropFast (p : Src.Program) (index : Src.AddrMap Src.CId)
    (expectedBools : List Src.Term) (prop : Src.Proposal) : Bool :=
  match prop.theorem?.bind index.get? with
  | none => false
  | some t =>
    match p.decl? t with
    | some (.thm _ 0 ty _) =>
      match Src.Table.eqApp? p ty.pis.2 with
      | some (_, _, rhs) =>
        match rhs.spine with
        | (.const decIntro [], [(_, _, _), (boolTerm, _, _), (_, _, _)]) =>
          match p.table.resolveOf decIntro, p.decl? decIntro with
          | none, some (.ctor true 0 _ 0 1 2 _) =>
            expectedBools.any fun eb => boolTerm.eqv eb
          | _, _ => false
        | _ => false
      | none => false
    | _ => false

/-- **The proposals a counted-cells compile keeps** of `props`, for the library `L` of `p`
(`libraryOf`). A proposal that is no unfolding (`.eqn`), or whose subject is not in `L`, is kept.
An unfolding proposal about a function `c` of `L` is kept only when it is `c`'s own unfolding
(`ownUnfolding?`) and every other own unfolding of `c` among `props` states the same equation;
otherwise it is withdrawn, so that `c` is compiled from its value or from that one equation,
whatever the order of `props` and the theorems' addresses.

What the rule does not see, since it decides by statements and not by names:
* a function of `L` that is recursive, whose closure carries no own unfolding of it but carries a
  closed form, is compiled from its value;
* a recursive equation about a function recursive by its value (`recursiveByValue`) that calls
  only functions of `L` but is not the definition's `eq_def` is kept as an own unfolding, and two
  such equations about one function that state different equations withdraw both;
* `recursiveByValue` reads the shape of the value, not the elaborator's record of a recursion: a
  definition that hands a function with code to a recursive higher-order function
  (`List.foldl (fun …) …`) counts as recursive by its value, so a recursive lemma about it is
  kept: the library's descent gate then refuses the compile unless the lemma's recursion has a
  descent rule, and the function's code still comes from a checked equation, never from a
  statement that is not a theorem;
* `L` is closed under the constants definition values mention, proofs inside them included
  (`libraryOf`), so a definition the library also calls from elsewhere, such as a core function,
  is in `L` and keeps only its own unfolding for every caller. -/
def libraryProposals (p : Src.Program) (L : Src.NatSet) (props : Array Src.Proposal) :
    Array Src.Proposal :=
  let index := Src.Table.addrIndex p
  let expectedBools := precomputeDecWordBoolRhss p index
  let about (prop : Src.Proposal) : Option Src.CId :=
    if prop.kind == .eqn then
      match (index.get? prop.subject).filter L.contains with
      | some c => if !isWordDecPropFast p index expectedBools prop then some c else none
      | none => none
    else none
  let (infoRev, _, _) := props.toList.foldl
    (init := ([], Src.Table.RefsCache.parBuild p, LibPropCache.empty p.size))
    fun (acc, cache, lp) prop =>
      match about prop with
      | none => ((prop, none) :: acc, cache, lp)
      | some c =>
        let (o, cache', lp') := ownUnfoldingC? p index cache lp L c prop
        ((prop, some o) :: acc, cache', lp')
  let info := infoRev.reverse
  let own := info.filterMap fun (_, o) => o.bind id
  (info.filterMap fun
    | (prop, none) => some prop
    | (_, some none) => none
    | (prop, some (some (c, ty))) =>
      if own.all fun (d, ty') => d != c || ty'.eqv ty then some prop else none).toArray

/-- Collect the constants `t` mentions and whether `t` contains a `Nat` literal outside the
immediate word range (`Rt.natWord n = none`, which `Cfg.Rc.NatCells.Box` lowers via `.natAdd`). -/
def termConstsAndBig : Src.Term → Src.NatSet × Bool → Src.NatSet × Bool
  | .const c _, (acc, big) => (acc.insert c, big)
  | .natLit n, (acc, big) => (acc, big || (Rt.natWord n).isNone)
  | .app f a _ _, st => termConstsAndBig a (termConstsAndBig f st)
  | .lam _ d t, st | .pi _ d t, st => termConstsAndBig t (termConstsAndBig d st)
  | .letE _ _ _ t v b, st => termConstsAndBig b (termConstsAndBig v (termConstsAndBig t st))
  | .proj s _ e, (acc, big) => termConstsAndBig e (acc.insert s, big)
  | _, st => st

/-- Walk one constant `c` during the conservative user-root reachability scan: returns
`some (found, big)` extending `(acc, big)`, or `none` if any inspected term exceeds its node
budget. Stops expanding definitions that `checkPrim` resolves to a pinned `Nat` primitive so
those primitives do not pull in their Lean definitions' `Nat.rec`/`Nat.pred`/`Nat.add` bodies. -/
private def neededStepConst (p : Src.Program) (eqnMap csimpMap guessMap : Src.NatMap (List Src.CId))
    (c : Src.CId) (st : Src.NatSet × Bool) : Option (Src.NatSet × Bool) := do
  let isCheckedPrim :=
    match Src.Pinned.primAt? p.known.pins (p.addr c) with
    | some po => (Src.Table.checkPrim p c po Src.PrimOp.all).isOk
    | none => false
  if isCheckedPrim then
    pure st
  else
    let st ← match p.decl? c with
      | some (.defn _ _ _ _ v) =>
        if v.nodesLe Src.Table.maxBodyNodes then pure (termConstsAndBig v st) else none
      | some (.recr _ _ _ _ _ _ _ ind rules _) =>
        let st := (st.1.insert ind, st.2)
        rules.foldlM (init := st) fun acc r =>
          if r.rhs.nodesLe Src.Table.maxBodyNodes then pure (termConstsAndBig r.rhs acc) else none
      | some (.ctor _ _ ind _ _ _ _) =>
        pure (st.1.insert ind, st.2)
      | _ => pure st
    let st ← (eqnMap.getD c []).foldlM (init := st) fun acc thm =>
      match p.decl? thm with
      | some (.thm _ _ ty _) =>
        if ty.nodesLe Src.Table.maxTermNodes then pure (termConstsAndBig ty acc) else none
      | _ => pure acc
    let st := (csimpMap.getD c []).foldl (fun (s, b) g => (s.insert g, b)) st
    let st := (guessMap.getD c []).foldl (fun (s, b) chk => (s.insert chk, b)) st
    pure st

/-- Fuel-bounded BFS collecting all constants reachable from `frontier` (already in `seen`) along
definition values, recursor rules, and sidecar proposals, plus whether any reached term holds a
big `Nat` literal (`none` on budget or fuel exhaustion). -/
private def neededLoop (p : Src.Program) (eqnMap csimpMap guessMap : Src.NatMap (List Src.CId)) :
    Nat → Src.NatSet → List Src.CId → Bool → Option (Src.NatSet × Bool)
  | _, seen, [], big => some (seen, big)
  | 0, _, _ :: _, _ => none
  | fuel + 1, seen, frontier, big => do
    let (found, big') ← frontier.foldlM (init := (.leaf, big)) fun acc c =>
      neededStepConst p eqnMap csimpMap guessMap c acc
    let new := (Src.NatMap.toList found).filterMap fun (d, _) =>
      if seen.contains d then none else some d
    neededLoop p eqnMap csimpMap guessMap fuel (new.foldl Src.NatSet.insert seen) new big'

/-- Conservative over-approximation of the `Nat` primitives whose slow entries the user roots of
`p` can consult after table resolution, erasure, ANF (`natBle` → `natBlt`), `Own.Plain.NatDemand`
(dead `natLor x 0` guards on `Nat`- and narrow-word-demanded projections/loads),
`Own.Plain.LoopUnroll` (array-loop `natBle`/`natSub`/`natBeq` guards), and `Box` (big literals →
`natAdd`, `natSucc` / `Nat` recursors → `natAdd` + `natPred`). Returns `none` if any inspected
term exceeds its node budget or BFS fuel runs out, signalling the caller to keep all discovered
`Nat` library entries. -/
def neededOps? (p : Src.Program) (props : Array Src.Proposal) : Option (List Lam.Prim) := do
  let index := Src.Table.addrIndex p
  let (eqnMap, csimpMap, guessMap) := props.foldl
    (init := ((.leaf : Src.NatMap (List Src.CId)), (.leaf : Src.NatMap (List Src.CId)),
      (.leaf : Src.NatMap (List Src.CId))))
    fun (em, cm, gm) prop =>
      match index.get? prop.subject with
      | none => (em, cm, gm)
      | some f =>
        match prop.kind with
        | .eqn =>
          match prop.theorem?.bind index.get? with
          | some t => (em.insert f (t :: em.getD f []), cm, gm)
          | none => (em, cm, gm)
        | .csimp =>
          match prop.target?.bind index.get? with
          | some g => (em, cm.insert f (g :: cm.getD f []), gm)
          | none => (em, cm, gm)
        | .guess =>
          match prop.checker?.bind index.get? with
          | some chk => (em, cm, gm.insert f (chk :: gm.getD f []))
          | none => (em, cm, gm)
        | _ => (em, cm, gm)
  let roots := p.roots.map (·.2)
  let (seen, bigLit) ← neededLoop p eqnMap csimpMap guessMap (p.size + 1)
    (Src.NatSet.ofList roots) roots false
  let pins := p.known.pins
  let mut ops : List Lam.Prim := if bigLit then [.natAdd] else []
  for (c, _) in Src.NatMap.toList seen do
    if let some po := Src.Pinned.primAt? pins (p.addr c) then
      ops := Lam.Prim.ofSrc po :: ops
      if po == .ble then
        ops := .natBlt :: ops
    if let some (w, wo) := Src.Pinned.wordAt? pins (p.addr c) then
      if w != .w64 && wo != .ofNat then
        ops := .natLor :: ops
    if p.known.natSucc == some c then
      ops := .natAdd :: .natPred :: ops
    if let some (.recr _ _ _ _ _ _ _ ind _ _) := p.decl? c then
      if p.known.nat == some ind then
        ops := .natPred :: .natAdd :: ops
  if !ops.isEmpty then
    ops := .natLor :: ops
  if ops.contains .natBlt && p.known.arrayMk.isSome then
    ops := .natBle :: .natSub :: .natBeq :: ops
  if ops.contains .natMod || ops.contains .natDiv then
    ops := .natBle :: .natBlt :: .natSub :: .natBeq :: ops
  pure (Rt.NatCells.natPrims.filter ops.contains)

/-- What `prepare` gives: the input whose program has the entries as roots after the user's
`nUser` roots, the entries, and the diagnostics of the candidates refused. -/
structure Prepared where
  input : Input
  entries : List Entry
  nUser : Nat
  diags : List (Option Lam.Prim × String)

/-- **The input of a counted-cells compile**: the `Nat` primitives reachable from the user roots
(`neededOps?`), their candidates discovered in the admitted environment
(`Src.AutoHints.discoverNatLib`), read into the program (`reread`), selected (`check`) and
attached as roots after the user's (`attach`), with the unfolding proposals about the library's
functions reduced to their own unfoldings (`libraryOf`, `libraryProposals`), whether discovered or
read from a sidecar. -/
def prepare (inp : Input) : Except Err Prepared := do
  let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let needed? := neededOps? inp.program inp.hints.proposals
  let cands := match needed? with
    | some [] => #[]
    | some ops =>
      let prims := pins.prims.filter fun (po, _) =>
        ops.any fun op => Src.Table.natEntryPrimOp? op == some po
      Src.AutoHints.discoverNatLib inp.env { pins with prims }
    | none => Src.AutoHints.discoverNatLib inp.env pins
  let inp ← reread inp cands
  let (entries, diags) := check inp.program cands.toList
  let entries := match needed? with
    | some ops => entries.filter fun e => ops.contains e.op
    | none => entries
  let proposals := libraryProposals inp.program (libraryOf inp.program entries) inp.hints.proposals
  let nUser := inp.program.roots.length
  pure { input := { inp with program := attach inp.program entries
                             hints := { inp.hints with proposals } }
         entries, nUser, diags }

end IxCC.Recheck.NatLib
