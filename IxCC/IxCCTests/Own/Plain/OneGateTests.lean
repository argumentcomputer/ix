import IxCC.Cfg.Rc.Proof.Auto
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.Owned.Program

/-! # One ownership gate, one plain-RC lowering (`IxCCTests.Own.Plain.OneGateTests`)

Pins the shape of the plain-RC admission and lowering:
1. The ownership gate `checkOwnedAuto` / `checkContractOwnedAuto` is the one checker
   (`checkOwnedJ` / `checkContractOwnedJ`) at the producer's triple `ownSigs`, and the RC program
   gate `checkScopedProgramAuto` is `checkScopedProgram`.
2. `Public.lowerUnifiedAuto` is `ArrayPublic.lower`, and `Public.usesArrLowering` is `true`.
3. `ownSigs` offers triple A when it passes `sigsAccepted` and triple C otherwise.
4. Axiom fences for the bridges above. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.OneGateTests

open IxCC IxCC.Own.Plain

/-! ## 1. The ownership gate -/

example (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (nc : Bool) :
    checkOwnedAuto F candidate borrows uniqs nc =
      checkOwnedJ F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc) := rfl

example (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (nc : Bool) :
    checkContractOwnedAuto F candidate borrows uniqs nc =
      checkContractOwnedJ F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc) :=
  rfl

example (F : Fir.Program) (bodies : Src.NatMap Code) (P : Cfg.Rc.Program) (borrows : BorrowSigs)
    (uniqs : UniqSigs) :
    Cfg.Rc.checkScopedProgramAuto F bodies P borrows uniqs =
      Cfg.Rc.checkScopedProgram F bodies P borrows uniqs :=
  Cfg.Rc.checkScopedProgramAuto_eq F bodies P borrows uniqs

/-! ## 2. The plain-RC lowering -/

example (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Code) (P : Cfg.Rc.Program)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (ll : Rt.Rc.Array.ListLayout) :
    Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll =
      Cfg.Rc.ArrayPublic.lower config F bodies P borrows uniqs ll :=
  Cfg.Rc.Public.lowerUnifiedAuto_eq config F bodies P borrows uniqs ll

example (F : Fir.Program) (bodies : Src.NatMap Code) (borrows : BorrowSigs) (uniqs : UniqSigs) :
    Cfg.Rc.Public.usesArrLowering F bodies borrows uniqs = true :=
  Cfg.Rc.Public.usesArrLowering_eq_true F bodies borrows uniqs

/-! ## 3. The producer's signature triple -/

example (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (nc : Bool) :
    ownSigs F candidate borrows uniqs nc =
      if sigsAccepted F candidate borrows uniqs nc (ownSigsA F candidate borrows uniqs) then
        ownSigsA F candidate borrows uniqs
      else ownSigsC F candidate borrows uniqs nc := rfl

/-! ## 4. Axiom fences -/

/-- info: 'IxCC.Cfg.Rc.checkScopedProgramAuto_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.checkScopedProgramAuto_eq

/-- info: 'IxCC.Cfg.Rc.Public.lowerUnifiedAuto_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Public.lowerUnifiedAuto_eq

/-- info: 'IxCC.Own.Plain.checkOwnedAuto_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkOwnedAuto_cases

end IxCCTests.Own.Plain.OneGateTests
