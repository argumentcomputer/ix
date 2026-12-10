import IxCC.Own.Plain.Owned

/-! # Auto-Dispatched Ownership Checking (O2 Deep Uniqueness Live Wiring)

Extends plain-RC ownership checking so array-free programs may pass either the ownership checker
at the producer's triple (`checkOwnedJ` at `ownSigs`) OR the deep-uniqueness ownership checker
(`checkDeepOwned`) with deterministically inferred `(duns, jUniqsMap, jDunsMap)`, without altering
the `ixcc/own-plain/3` certificate wire format. Array-using programs (`firHasArrPrim F = true`)
behave identically to `checkOwnedJ` at `ownSigs`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

mutual
/-- Whether a FIR code fragment contains any array primitive (`Lam.Prim.arr`). -/
def codeHasArrPrim : Fir.Code → Bool
  | .bind _ rhs k => rhs.isArrPrim || codeHasArrPrim k
  | .jp _ _ _ b k => codeHasArrPrim b || codeHasArrPrim k
  | .case _ alts d => altsHasArrPrim alts || optHasArrPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHasArrPrim : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasArrPrim b || altsHasArrPrim rest

def optHasArrPrim : Option Fir.Code → Bool
  | none => false
  | some c => codeHasArrPrim c
end

/-- Whether any numbered function in `F` contains an array primitive (`Lam.Prim.arr`).
Matches `Fir.Program.hasArrPrim` identically without introducing an upward import from `Own.Plain`
into `Cfg.Rc`. -/
def firHasArrPrim (F : Fir.Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => codeHasArrPrim fd.body
    | none => false

mutual
private def seedJUniqAuto : Code → JUniq → JUniq
  | .act _ k, acc | .bind _ _ k, acc | .reset _ _ _ _ _ k, acc
  | .reuse _ _ _ _ _ k, acc | .dropSlot _ k, acc | .ensureUnique _ _ k, acc =>
    seedJUniqAuto k acc
  | .jp j ps _ _ body k, acc =>
    let acc1 := acc.insert j (ps.map fun _ => true)
    let acc2 := seedJUniqAuto body acc1
    seedJUniqAuto k acc2
  | .case _ alts dflt, acc =>
    let acc1 := seedJUniqAutoAlts alts acc
    seedJUniqAutoOpt dflt acc1
  | .jmp .., acc | .ret .., acc | .tcall .., acc | .trap, acc => acc

private def seedJUniqAutoAlts : List Alt → JUniq → JUniq
  | [], acc => acc
  | .mk _ body :: rest, acc => seedJUniqAutoAlts rest (seedJUniqAuto body acc)

private def seedJUniqAutoOpt : Option Code → JUniq → JUniq
  | none, acc => acc
  | some c, acc => seedJUniqAuto c acc
end

/-- Deterministic deep-uniqueness + join-point mask inference from `(F, candidate, borrows, uniqs)`
alone (zero certificate format change; always validated fail-closed by `checkDeepOwned`). -/
def inferDeepAuto (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    DunSigs × Src.NatMap JUniq × Src.NatMap JDun :=
  let jUniqsMap : Src.NatMap JUniq := (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, candidate.get? f with
    | some fd, some body =>
      let Γ0 := Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
      let ju := inferJUniq Γ0 body borrows uniqs F.ctors F.known
      match ju with
      | .leaf => acc
      | _ => acc.insert f ju
    | _, _ => acc
  let (duns, jDunsMap) := inferDun F candidate borrows uniqs jUniqsMap
  if checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells then
    (duns, jUniqsMap, jDunsMap)
  else
    let seedMap : Src.NatMap JUniq := (List.range F.size).foldl (init := .leaf) fun acc f =>
      match candidate.get? f with
      | some body =>
        let ju := seedJUniqAuto body .leaf
        match ju with
        | .leaf => acc
        | _ => acc.insert f ju
      | none => acc
    let (duns2, jDuns2) := inferDun F candidate borrows uniqs seedMap
    (duns2, jDuns2, jDuns2)

/-- Unified ownership checker (O2 live wiring): accepts any map accepted by `checkOwnedJ` at the
producer's triple `ownSigs`, OR (on array-free programs in `programDomain F`) by `checkDeepOwned`
under deterministically inferred deep-uniqueness signatures (`inferDeepAuto`), with zero
certificate format changes and identical behavior on array-using programs
(`firHasArrPrim F = true`). -/
def checkOwnedAuto (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  if checkOwnedJ F candidate borrows uniqs natCells
      (ownSigs F candidate borrows uniqs natCells) then
    true
  else if firHasArrPrim F then false
  else
    let (duns, jUniqsMap, jDunsMap) := inferDeepAuto F candidate borrows uniqs natCells
    programDomain F &&
      checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells

/-- Contract-aware unified ownership checker: accepts any map accepted by `checkContractOwnedJ` at
`ownSigs`, OR (on array-free programs in `contractProgramDomain F`) by `checkDeepOwned` under
`inferDeepAuto`. -/
def checkContractOwnedAuto (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  if checkContractOwnedJ F candidate borrows uniqs natCells
      (ownSigs F candidate borrows uniqs natCells) then
    true
  else if firHasArrPrim F then false
  else
    let (duns, jUniqsMap, jDunsMap) := inferDeepAuto F candidate borrows uniqs natCells
    checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells

end IxCC.Own.Plain
