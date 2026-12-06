import IxCC.Cfg.Rc.Proof.Native.Activation
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.InitialStages
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.CheckN

/-! Static admission and the precise recursive claim for whole-code
composition. The claim contains concrete activation and heap invariants;
it is not assumed by admission or by the final driver. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Procs

structure CodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (natCells : Bool := false) : Prop where
  /-- The program gate with the ownership checker in the mode (`checkScopedProgramN`; today's
  gate at the default, `CodeAdmission.scopedProgram`). -/
  gate : checkScopedProgramN natCells F bodies P borrows uniqs = true
  consuming : consumeAll P = .ok pairs
  lowering : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
    (List.range P.base.size) = .ok functions
  switches : Rt.checkSwitches P.base = .ok ()
  rawChecked : Raw.rawOk P.raw (consumed P pairs) = true

/-- The default mode's admission passed today's program gate. -/
theorem CodeAdmission.scopedProgram {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs) :
    checkScopedProgram F bodies P borrows uniqs = true :=
  admission.gate

theorem CodeAdmission.rawOk {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {natCells : Bool}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells) :
    Raw.rawOk P.raw (consumed P pairs) = true :=
  admission.rawChecked

theorem CodeAdmission.of_public {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (accepted : Public.lower config F bodies P borrows uniqs = .ok lowered) :
    ∃ main pairs functions, CodeAdmission F bodies P config pairs functions borrows uniqs ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := Public.Spec.lower_parts accepted
  obtain ⟨main, pairs, functions, _, switches, entry, _, consuming, rawChecked, lowering, _⟩ :=
    lower_parts native
  exact ⟨main, pairs, functions, ⟨checked, consuming, lowering, switches, rawChecked⟩, entry⟩

/-- Recursive code simulation at a source clock, over the Own code and the typing context. Every
physical continuation starts at the exact current Cfg/native cursor, with all source and caller
ownership represented in the given heap; the source side runs the code's erasure. Older native
caller frames remain literal until an actual return instruction resumes one. -/
def PhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (natCells : Bool := false) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap natCells) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    Activation F P pairs (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      H addresses external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (!Own.Plain.mapHasEnsureUnique bodies) →
    HeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ResultAt P pairs (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      H addresses external context base limit regionBytes clock
      {mem := memory, ctx := context, stack := target :: callers} callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv (!Own.Plain.mapHasEnsureUnique bodies)

end IxCC.Cfg.Rc.Native.Spec
