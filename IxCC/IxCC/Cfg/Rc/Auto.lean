import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Certificate
import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Native
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.ArrayPublic

/-! # The RC program gate and the plain-RC lowering

`checkProgramAuto` admits an RC Cfg candidate whose ownership certificate passes
`Own.Plain.checkOwnedAuto` (the ownership checker at the producer's signature triple) and which
equals the generated program. `Public.lowerUnifiedAuto` is the one plain-RC lowering entry,
`ArrayPublic.lower`. Neither changes the `ixcc/own-plain/3` certificate format or `RcRawCert`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc

/-- Program gate using `Own.Plain.checkOwnedAuto`. -/
def checkProgramAuto (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (candidate : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  Own.Plain.checkOwnedAuto F bodies borrows uniqs &&
    match generate F bodies candidate.raw with
    | none => false
    | some expected => programEq expected candidate

/-- Scoped dense-source program gate using `checkProgramAuto`. -/
def checkScopedProgramAuto (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  checkProgramAuto F bodies P borrows uniqs && programNames F bodies && sourceDense F

namespace Public

/-- Whether `lowerUnifiedAuto` takes the array lowering `ArrayPublic.lower`: always. The replays
select the array runtime environment (`arrEnv`) through it. -/
def usesArrLowering (_F : Fir.Program) (_bodies : Src.NatMap Own.Plain.Code)
    (_borrows : Own.Plain.BorrowSigs := .leaf) (_uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  true

/-- Certified plain-RC public lowering: `ArrayPublic.lower` (width-parametric raw registers,
`Gen.decArr`). -/
def lowerUnifiedAuto (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered :=
  ArrayPublic.lower config F bodies P borrows uniqs ll

end Public
end IxCC.Cfg.Rc
