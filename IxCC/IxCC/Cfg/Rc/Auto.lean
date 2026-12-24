import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Certificate
import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Lir.Gc

/-! # The RC program gate and the plain-RC lowering

`checkProgramAuto` admits an RC Cfg candidate whose ownership certificate passes
`Own.Plain.checkOwnedAuto` (the ownership checker at the producer's signature triple) and which
equals the generated program. `Public.lowerUnifiedAuto` is the one plain-RC lowering entry:
`ArrayPublic.lower`, then `Public.Lowered.stub`, which replaces every runtime procedure and
source function the program's entries do not reach with a `trap` stub (`Lir.Gc.stubUnreachable`,
ids unchanged). Neither changes the `ixcc/own-plain/3` certificate format or `RcRawCert`. -/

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

/-- The entries the stub pass keeps everything reachable from: `main`, every `.sysvExport`
function (the source roots, `cx_init`, `cx_drop`) and, for a program with array primitives,
the boxed `Array.ofList` wrapper `ArrayNative.arrOpWrapperId l 10`. That wrapper is an entry
because the `--stdin` entry `RcReplay.bytesArrEntry`, which `RcReplay.wrapBytesProgram`
appends after lowering, calls it whether or not the program itself does. -/
def stubRoots (F : Fir.Program) (l : Native.Layout) (p : Lir.Program) : List Lir.FunId :=
  Lir.Gc.exportRoots p ++ (if F.hasArrPrim then [ArrayNative.arrOpWrapperId l 10] else [])

/-- `lowered` with every function its `stubRoots` do not reach replaced by a one-block `trap`
stub. Ids, interfaces, roots, `init` and `drop` are unchanged. -/
def Lowered.stub (F : Fir.Program) (l : Native.Layout) (lowered : Lowered) : Lowered :=
  { lowered with
    runtime := { lowered.runtime with
      program := Lir.Gc.stubUnreachable (stubRoots F l lowered.runtime.program)
        lowered.runtime.program } }

/-- Certified plain-RC public lowering: `ArrayPublic.lower` (width-parametric raw registers,
`Gen.decArr`), then `Lowered.stub`. -/
def lowerUnifiedAuto (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered :=
  (ArrayPublic.lower config F bodies P borrows uniqs ll).map
    (Lowered.stub F ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩)

end Public
end IxCC.Cfg.Rc
