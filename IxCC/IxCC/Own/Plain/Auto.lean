import IxCC.Own.Plain.Owned

/-! # The plain-RC ownership gate

`checkOwnedAuto` and `checkContractOwnedAuto` are the ownership checker at the producer's
signature triple (`checkOwnedJ` / `checkContractOwnedJ` at `ownSigs`). `inferDeepAuto` supplies
the deep-uniqueness signatures the `@[no_rc]` and `@[in_place]` checkers run under. -/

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
`ownSigsA`'s triple when the deep checker accepts it, otherwise `inferDun` over the seeded join
masks (`seedJUniqMap`), whose join deep masks serve as the join `@[unique]` masks too. -/
def inferDeepAuto (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    DunSigs × Src.NatMap JUniq × Src.NatMap JDun :=
  let jUniqsMap := inferJUniqMap F candidate borrows uniqs natCells
  let (duns, jDunsMap) := inferDun F candidate borrows uniqs jUniqsMap natCells
  if checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells then
    (duns, jUniqsMap, jDunsMap)
  else
    let (duns2, jDuns2) := inferDun F candidate borrows uniqs (seedJUniqMap F candidate) natCells
    (duns2, jDuns2, jDuns2)

/-- The ownership gate: `checkOwnedJ` at the producer's triple `ownSigs`. -/
def checkOwnedAuto (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  checkOwnedJ F candidate borrows uniqs natCells (ownSigs F candidate borrows uniqs natCells)

/-- The contract-aware ownership gate: `checkContractOwnedJ` at `ownSigs`. -/
def checkContractOwnedAuto (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Bool :=
  checkContractOwnedJ F candidate borrows uniqs natCells
    (ownSigs F candidate borrows uniqs natCells)

end IxCC.Own.Plain
