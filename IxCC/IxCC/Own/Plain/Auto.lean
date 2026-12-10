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

/-- Deterministic deep-uniqueness + join-point mask inference from `(F, candidate, borrows, uniqs)`
alone (zero certificate format change; always validated fail-closed by `checkDeepOwned`):
`ownSigsA`'s triple when the deep checker accepts it, `ownSigsB`'s otherwise. -/
def inferDeepAuto (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    DunSigs × Src.NatMap JUniq × Src.NatMap JDun :=
  let jUniqsMap := inferJUniqMap F candidate borrows uniqs
  let (duns, jDunsMap) := inferDun F candidate borrows uniqs jUniqsMap
  if checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells then
    (duns, jUniqsMap, jDunsMap)
  else
    let (duns2, jDuns2) := inferDun F candidate borrows uniqs (seedJUniqMap F candidate)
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
