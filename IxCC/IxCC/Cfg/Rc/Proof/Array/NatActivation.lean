import IxCC.Cfg.Rc.ArrayNatLower
import IxCC.Cfg.Rc.Proof.Array.NatSlowStep
import IxCC.Cfg.Rc.Proof.Array.NatSwitchProj

/-! # Unified BigNat RC Proof Foundation (`IxCC.Cfg.Rc.Proof.Array.NatActivation`)

Defines the tables, program-interface contract (`ArrNatProgramOk`), lowering decomposition &
`ProgSim` transfer (`arrayNatLower_parts`, `arrayNatLowerPublic_parts`, `arrNat_programOk_of_lower`,
`arrNat_accepted_eval_transfer`), and activation/heap/result relations (`ArrNatConsumedCursor`,
`ArrNatFrameState`, `ArrNatHeapState`, `ArrNatActivation`, `ArrNatReturned`, `ArrNatResultAt`,
`ArrNatCodeAdmission`, `ArrNatPhysicalAtClock`, `ArrNatPhysicalCode`) for the unified
arbitrary-precision `Nat` RC route (`ArrayNatLower`).

Crucially, `ArrNatProgramOk` abstracts over ANY `lp : Lir.Program` that holds the lowered source
functions, unified RC wrappers/procedures (`Procs.inc`, `Gen.decArr`, `Gen.alloc`), runtime
`natPowBig`/`natGcdBig` dispatchers, and `SlowEntriesRc lp E (boolValOf T)` — so the whole-code
simulation in `NatSound.lean` applies both to `ArrayNatLower.lowerPublic` and directly to lane N3's
linked programs. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Unified BigNat Lowering Tables -/

/-- Lowering tables on the unified arbitrary-precision `Nat` RC route: `arrTablesOf P pairs`
with `natSlow := NatLower.slowOf E`. -/
def arrNatTablesOf (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries) : RTables :=
  NatLower.tablesWith (some E) (arrTablesOf P pairs)

@[simp] theorem arrNatTablesOf_ctors (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).ctors = P.base.ctors := rfl

@[simp] theorem arrNatTablesOf_known (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).known = P.base.known := rfl

@[simp] theorem arrNatTablesOf_bools (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).bools = (arrTablesOf P pairs).bools := rfl

@[simp] theorem arrNatTablesOf_natPow (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).natPow = (layoutOf P).init + 1 := rfl

@[simp] theorem arrNatTablesOf_natGcd (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).natGcd = (layoutOf P).init + 2 := rfl

@[simp] theorem arrNatTablesOf_natSlow (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : (arrNatTablesOf P pairs E).natSlow = NatLower.slowOf E := rfl

@[simp] theorem arrNatTablesOf_rawVar (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f x : Nat) : (arrNatTablesOf P pairs E).rawVar f x = false := rfl

@[simp] theorem arrNatTablesOf_rawRet (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f : Nat) : (arrNatTablesOf P pairs E).rawRet f = false := rfl

@[simp] theorem arrNatTablesOf_rawParams (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f n : Nat) :
    (arrNatTablesOf P pairs E).rawParams f n = [] := rfl

theorem arrNatTablesOf_operandsAt (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f callee n : Nat) (args : List Fir.Arg) :
    Rt.Lower.operandsAt f ((arrNatTablesOf P pairs E).rawParams callee n) args =
      Rt.Lower.operands f args := by
  rw [arrNatTablesOf_rawParams]
  exact Rt.Proof.operandsAt_tagged (by simp)

theorem arrNatTablesOf_boolsOk (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : Rt.Proof.BoolsOk (arrNatTablesOf P pairs E) :=
  arrTablesOf_boolsOk P pairs

theorem arrNatTablesOf_ownTables (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) : Rt.Proof.ownTables (arrNatTablesOf P pairs E) = P.base.tables := rfl

theorem arrNat_fused_false (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (fd : Cfg.Fun) (x : Nat) :
    ¬ Rt.Proof.Fused (arrNatTablesOf P pairs E) fd x :=
  fused_slowOf_false (arrNatTablesOf_natSlow P pairs E) fd x

theorem arrNat_fusedDone (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (fd : Cfg.Fun) (b : Cfg.Block) (fr : Cfg.Frame) :
    Rt.Proof.FusedDone (arrNatTablesOf P pairs E) fd b fr :=
  fusedDone_slowOf (arrNatTablesOf_natSlow P pairs E) fd b fr

/-! ## Section 2: General `Lir.Program` Interface (`ArrNatProgramOk`) -/

/-- General contract on a lowered/linked `Lir.Program` `lp` for the unified arbitrary-precision
`Nat` RC route. Holds for `ArrayNatLower.lower` / `lowerPublic` (given `SlowEntriesRc`) AND for
any linked `Lir.Program` that keeps the lowered source functions and unified RC runtime in place. -/
structure ArrNatProgramOk (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (lp : Lir.Program) : Prop where
  source : ∀ f, f < P.base.size → ∃ original fd func starts,
    P.base.fun? f = some original ∧
    ArrayNative.consumeFunction P (layoutOf P) original = .ok fd ∧
    (consumed P pairs).fun? f = some fd ∧
    lp.funcs[f]? = some func ∧
    Rt.Proof.Lowered (arrNatTablesOf P pairs E) f fd func starts
  incWrap : lp.funcs[(layoutOf P).incWrapper]? = some (incrementWrapper (layoutOf P).incProc)
  decWrap : lp.funcs[(layoutOf P).decWrapper]? = some (decrementWrapper (layoutOf P).decProc)
  allocWrap : ∀ i (c : Lam.CtorInfo), (layoutOf P).ctors[i]? = some c →
    lp.funcs[(layoutOf P).allocWrapper i]? =
      some (allocationWrapper ((layoutOf P).allocProc i) c.arity)
  incProc : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc
  decProc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr
  allocProc : ∀ i (c : Lam.CtorInfo), (layoutOf P).ctors[i]? = some c →
    lp.funcs[(layoutOf P).allocProc i]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))
  natPowProc : lp.funcs[(arrNatTablesOf P pairs E).natPow]? = some (Rt.Procs.natPowBig E.pow)
  natGcdProc : lp.funcs[(arrNatTablesOf P pairs E).natGcd]? = some (Rt.Procs.natGcdBig E.gcd)
  slowEntries : SlowEntriesRc lp E (boolValOf (arrNatTablesOf P pairs E))

/-! ## Section 3: `ArrayNatLower` Staging, Lookup Lemmas, and `ProgSim` Transfer -/

/-- Unsplit public unified-BigNat `Lir.Program` with `cx_drop` appended. -/
def rawPublicArrNatProgram (l : Layout) (E : NatLower.Entries) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  let base := ArrayNatLower.rawProgram l E funcs main ll
  { base with funcs := base.funcs.push (Public.dropWrapper l.decProc) }

/-- Runtime function suffix of `rawPublicArrNatProgram` (after the `P.base.size` source functions). -/
def arrNatRuntimeFunctions (l : Layout) (E : NatLower.Entries) (ll : ListLayout := {}) :
    List Lir.Func :=
  ArrayNative.wrappers l ++ ArrayNative.procedures l ++
    [Rt.Procs.cxInit, Rt.Procs.natPowBig E.pow, Rt.Procs.natGcdBig E.gcd] ++
    ArrayNative.arrayProcs l ll ++ [Public.dropWrapper l.decProc]

theorem rawPublicArrNatProgram_funcs (l : Layout) (E : NatLower.Entries) (funcs : List Lir.Func)
    (main : Nat) {ll : ListLayout} :
    (rawPublicArrNatProgram l E funcs main ll).funcs.toList =
      funcs ++ arrNatRuntimeFunctions l E ll := by
  simp [rawPublicArrNatProgram, ArrayNatLower.rawProgram, arrNatRuntimeFunctions, List.append_assoc]

theorem rawPublicArrNatProgram_get (l : Layout) (E : NatLower.Entries) (funcs : List Lir.Func)
    (main f : Nat) {ll : ListLayout} :
    (rawPublicArrNatProgram l E funcs main ll).funcs[f]? =
      if f < funcs.length then funcs[f]?
      else (arrNatRuntimeFunctions l E ll)[f - funcs.length]? := by
  rw [← Array.getElem?_toList, rawPublicArrNatProgram_funcs]
  split
  · next hf => exact List.getElem?_append_left hf
  · next hf => exact List.getElem?_append_right (Nat.le_of_not_lt hf)

/-- Unpruned raw lowered source function `f` on the unified BigNat RC route. -/
def arrNatRawSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrNatTablesOf P pairs E) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1, blocks := raw.toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

/-- Pruned (pre-split) lowered source function `f` on the unified BigNat RC route. -/
def arrNatPrunedSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrNatTablesOf P pairs E) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1
      blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

/-- Staged public `Lir.Program` parameterized by the source-function family. -/
def arrNatSourceStage (P : Program) (E : NatLower.Entries) (source : Nat → Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  rawPublicArrNatProgram (layoutOf P) E ((List.range P.base.size).map source) main ll

theorem arrNatSourceStage_get (P : Program) (E : NatLower.Entries) (source : Nat → Lir.Func)
    (main f : Nat) {ll : ListLayout} :
    (arrNatSourceStage P E source main ll).funcs[f]? =
      if f < P.base.size then some (source f)
      else (arrNatRuntimeFunctions (layoutOf P) E ll)[f - P.base.size]? := by
  rw [arrNatSourceStage, rawPublicArrNatProgram_get]
  simp only [List.length_map, List.length_range]
  split
  · next hf => simp [hf]
  · rfl

private theorem natSuffix_at {α : Type} (before after : List α) (i : Nat) :
    (before ++ after)[before.length + i]? = after[i]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem arrNatRaw_inc_wrapper {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.incWrapper]? =
      some (incrementWrapper l.incProc) := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.incWrapper < l.sourceCount := by simp [Layout.incWrapper]
  rw [ite_eq_right hlt]
  simp only [Layout.incWrapper, Nat.sub_self, arrNatRuntimeFunctions,
    ArrayNative.wrappers, List.append_assoc, List.cons_append, List.getElem?_cons_zero]

theorem arrNatRaw_dec_wrapper {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.decWrapper]? =
      some (decrementWrapper l.decProc) := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.decWrapper < l.sourceCount := by simp [Layout.decWrapper]
  rw [ite_eq_right hlt]
  simp only [Layout.decWrapper, Nat.add_sub_cancel_left, arrNatRuntimeFunctions,
    ArrayNative.wrappers, List.append_assoc, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero]

theorem arrNatRaw_alloc_wrapper {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main i : Nat) {c : Lam.CtorInfo}
    (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.allocWrapper i]? =
      some (allocationWrapper (l.allocProc i) c.arity) := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.allocWrapper i < l.sourceCount := by simp [Layout.allocWrapper]; omega
  simp only [hlt, ↓reduceIte]
  have hsub : l.allocWrapper i - l.sourceCount = 2 + i := by simp [Layout.allocWrapper]; omega
  rw [hsub]
  simp only [arrNatRuntimeFunctions, List.append_assoc]
  have hi : 2 + i < (ArrayNative.wrappers l).length := by
    rw [arrWrappers_length]; have := (List.getElem?_eq_some_iff.mp hc).1; omega
  rw [List.getElem?_append_left hi]
  simp only [ArrayNative.wrappers]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_zipIdx, hc]

theorem arrNatRaw_inc_proc {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.incProc]? = some Rt.Rc.Procs.inc := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.incProc < l.sourceCount := by simp [Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrNatRuntimeFunctions, List.append_assoc]
  rw [show l.incProc - l.sourceCount = (ArrayNative.wrappers l).length + 0 by
    rw [arrWrappers_length]; simp [Layout.incProc]; omega, natSuffix_at]
  simp [ArrayNative.procedures]

theorem arrNatRaw_dec_proc {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.decProc < l.sourceCount := by simp [Layout.decProc, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrNatRuntimeFunctions, List.append_assoc]
  rw [show l.decProc - l.sourceCount = (ArrayNative.wrappers l).length + 1 by
    rw [arrWrappers_length]; simp [Layout.decProc, Layout.incProc]; omega, natSuffix_at]
  simp [ArrayNative.procedures]

theorem arrNatRaw_alloc_proc {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main i : Nat) {c : Lam.CtorInfo}
    (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.allocProc i]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag)) := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.allocProc i < l.sourceCount := by simp [Layout.allocProc, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrNatRuntimeFunctions, List.append_assoc]
  rw [show l.allocProc i - l.sourceCount = (ArrayNative.wrappers l).length + (2 + i) by
    rw [arrWrappers_length]; simp [Layout.allocProc, Layout.incProc]; omega, natSuffix_at]
  have hi : 2 + i < (ArrayNative.procedures l).length := by
    rw [arrProcedures_length]; have := (List.getElem?_eq_some_iff.mp hc).1; omega
  rw [List.getElem?_append_left hi]
  simp only [ArrayNative.procedures]
  rw [List.getElem?_append_right (by simp)]
  simp [hc]

private theorem arrNatRaw_after_procs {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main k : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.init + k]? =
      ([Rt.Procs.cxInit, Rt.Procs.natPowBig E.pow, Rt.Procs.natGcdBig E.gcd] ++
        ArrayNative.arrayProcs l ll ++ [Public.dropWrapper l.decProc])[k]? := by
  rw [rawPublicArrNatProgram_get, hlen]
  have hlt : ¬ l.init + k < l.sourceCount := by simp [Layout.init, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrNatRuntimeFunctions, List.append_assoc]
  rw [show l.init + k - l.sourceCount =
      (ArrayNative.wrappers l).length + ((ArrayNative.procedures l).length + k) by
    rw [arrWrappers_length, arrProcedures_length]; simp [Layout.init, Layout.incProc]; omega,
    natSuffix_at, natSuffix_at]

theorem arrNatRaw_init {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.init]? = some Rt.Procs.cxInit := by
  simpa using arrNatRaw_after_procs hlen main 0 ll

theorem arrNatRaw_natPow {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.init + 1]? =
      some (Rt.Procs.natPowBig E.pow) := by
  simpa using arrNatRaw_after_procs hlen main 1 ll

theorem arrNatRaw_natGcd {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[l.init + 2]? =
      some (Rt.Procs.natGcdBig E.gcd) := by
  simpa using arrNatRaw_after_procs hlen main 2 ll

theorem arrNatRaw_drop {l : Layout} {E : NatLower.Entries} {funcs : List Lir.Func}
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrNatProgram l E funcs main ll).funcs[(ArrayNatLower.rawProgram l E funcs main ll).funcs.size]? =
      some (Public.dropWrapper l.decProc) := by
  simp [rawPublicArrNatProgram]

/-- Decompose an accepted `ArrayNatLower.lower` run into its verified gates and receipts. -/
theorem arrayNatLower_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Rt.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (accepted : ArrayNatLower.lower config F bodies P E borrows uniqs ll = .ok lowered) :
    ∃ main pairs funcs,
      checkScopedProgram F bodies P borrows uniqs = true ∧
      !P.base.ctors.any (·.key == .arr) = true ∧
      P.base.known.natZero ≠ some .arr ∧ P.base.known.natSucc ≠ some .arr ∧
      ll.ok = true ∧
      Rt.checkSwitches P.base = .ok () ∧
      P.base.exports.head? = some main ∧
      (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true ∧
      ArrayNative.consumeAll P = .ok pairs ∧
      NatLower.noSuccProj (consumed P pairs) = true ∧
      Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
        (List.range P.base.size) = .ok funcs ∧
      funcs.length = P.base.size ∧
      lowered.program = (ArrayNatLower.rawProgram (layoutOf P) E funcs main ll).splitCriticalEdges ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.roots = rootsOf config P ∧
      lowered.program.check = .ok () := by
  unfold ArrayNatLower.lower at accepted
  cases hsc : checkScopedProgram F bodies P borrows uniqs with
  | false => simp [hsc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
    simp only [hsc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at accepted
    cases hraw : (P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty) with
    | false => simp [hraw, throw, throwThe, MonadExceptOf.throw] at accepted
    | true =>
      simp only [hraw, ↓reduceIte] at accepted
      cases hna : (!P.base.ctors.any (·.key == .arr)) with
      | false => simp [hna, throw, throwThe, MonadExceptOf.throw] at accepted
      | true =>
        simp only [hna, ↓reduceIte] at accepted
        cases hkn : (P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr) with
        | false => simp [hkn, throw, throwThe, MonadExceptOf.throw] at accepted
        | true =>
          simp only [hkn, ↓reduceIte] at accepted
          simp only [Bool.and_eq_true, bne_iff_ne] at hkn
          cases hll : ll.ok with
          | false => simp [hll, throw, throwThe, MonadExceptOf.throw] at accepted
          | true =>
            simp only [hll, ↓reduceIte] at accepted
            cases hsw : Rt.checkSwitches P.base with
            | error _ => simp [hsw, Except.mapError] at accepted
            | ok u =>
              cases u
              simp only [hsw, Except.mapError] at accepted
              cases hm : P.base.exports.head? with
              | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at accepted
              | some main =>
                simp only [hm] at accepted
                split at accepted
                · next hokProp =>
                  have hok : ((layoutOf P).ctors.all fun c =>
                      (CellLayout.ofFields c.arity c.tag).ok) = true := hokProp
                  cases hca : ArrayNative.consumeAll P with
                  | error _ => simp [hca] at accepted
                  | ok pairs =>
                    simp only [hca] at accepted
                    cases hnsp : NatLower.noSuccProj (consumed P pairs) with
                    | false =>
                      have hfa : NatLower.noSuccProj { P.base with funs := Src.NatMap.ofList pairs } = false := hnsp
                      simp [hfa, throw, throwThe, MonadExceptOf.throw] at accepted
                    | true =>
                      have hta : NatLower.noSuccProj { P.base with funs := Src.NatMap.ofList pairs } = true := hnsp
                      simp only [hta, ↓reduceIte] at accepted
                      split at accepted
                      · cases accepted
                      · next funcs hmapOk =>
                        split at hmapOk
                        · cases hmapOk
                        · next hfn' =>
                          cases hmapOk
                          have hfn : Rt.Lower.functions (arrNatTablesOf P pairs E)
                              (consumed P pairs) (rootsOf config P) (List.range P.base.size) =
                              .ok funcs := by
                            simpa [arrNatTablesOf, arrTablesOf, consumed, rootsOf, layoutOf,
                              List.map_map] using hfn'
                          split at accepted
                          · cases accepted
                          · next u' hchk' =>
                            cases u'
                            simp only [Except.ok.injEq] at accepted
                            subst lowered
                            have hchk : (ArrayNatLower.rawProgram (layoutOf P) E funcs main ll).splitCriticalEdges.check =
                                .ok () := hchk'
                            have hlen : funcs.length = P.base.size := by
                              simpa using (Rt.Proof.functions_spec hfn).1
                            exact ⟨main, pairs, funcs, rfl, by simpa using hna, hkn.1, hkn.2, rfl,
                              rfl, rfl, hok, rfl, hnsp, hfn, hlen, rfl, rfl, rfl, rfl, rfl, hchk⟩
                · cases accepted

theorem arrayNatLowerPublic_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered) :
    ∃ original, ArrayNatLower.lower config F bodies P E borrows uniqs ll = .ok original ∧
      lowered = Public.Spec.assemble original (layoutOf P) ∧
      lowered.runtime.program.check = .ok () := by
  unfold ArrayNatLower.lowerPublic at accepted
  cases hn : ArrayNatLower.lower config F bodies P E borrows uniqs ll with
  | error _ => simp [hn, bind, Except.bind] at accepted
  | ok original =>
    simp only [hn, bind, Except.bind, pure, Except.pure] at accepted
    cases hc : (Public.Spec.assemble original (layoutOf P)).runtime.program.check with
    | error _ =>
      simp [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted; cases accepted
    | ok u =>
      cases u
      simp only [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted
      simp only [Except.ok.injEq] at accepted
      subst lowered
      exact ⟨original, rfl, rfl, hc⟩

theorem layout_ctors_tag_le {P : Program}
    (hok : (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true) :
    ∀ c ∈ P.base.ctors, c.arity > 0 → c.tag ≤ Rt.maxTag := by
  intro c hc har
  have hmem : c ∈ (layoutOf P).ctors := by
    simp only [layoutOf, List.mem_filter, decide_eq_true_eq]
    exact ⟨hc, har⟩
  have hcellOk := List.all_eq_true.mp hok c hmem
  simp only [Rt.Rc.CellLayout.ok, Rt.Rc.CellLayout.ofFields, Bool.and_eq_true] at hcellOk
  exact of_decide_eq_true hcellOk.1.2

theorem arrNat_programOk_of_lower {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {})
    (hslow : SlowEntriesRc
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) main ll) E
      (boolValOf (arrNatTablesOf P pairs E))) :
    ArrNatProgramOk P pairs E
      (arrNatSourceStage P E (arrNatRawSource config P pairs E) main ll) where
  source := by
    intro f hf
    obtain ⟨original, fd, hsource, hconsume, hlookup⟩ := arrConsumeAll_entry consuming hf
    obtain ⟨fd', target, hlookup', htarget, _⟩ :=
      (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
    rw [hlookup] at hlookup'; cases hlookup'
    obtain ⟨params, raw, hraw, _, _⟩ := Rt.Proof.function_spec htarget
    obtain ⟨starts, hlayout⟩ := Rt.Proof.functionRaw_lowered hraw
      s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
    refine ⟨original, fd, arrNatRawSource config P pairs E f, starts,
      hsource, hconsume, hlookup, ?_, ?_⟩
    · rw [arrNatSourceStage_get, ite_eq_left hf]
    · simpa [arrNatRawSource, hlookup, hraw] using hlayout
  incWrap := arrNatRaw_inc_wrapper (by simp [layoutOf]) main ll
  decWrap := arrNatRaw_dec_wrapper (by simp [layoutOf]) main ll
  allocWrap := fun i c hc => arrNatRaw_alloc_wrapper (by simp [layoutOf]) main i hc ll
  incProc := arrNatRaw_inc_proc (by simp [layoutOf]) main ll
  decProc := arrNatRaw_dec_proc (by simp [layoutOf]) main ll
  allocProc := fun i c hc => arrNatRaw_alloc_proc (by simp [layoutOf]) main i hc ll
  natPowProc := arrNatRaw_natPow (by simp [layoutOf]) main ll
  natGcdProc := arrNatRaw_natGcd (by simp [layoutOf]) main ll
  slowEntries := hslow

def arrNatSourcePruneLabels (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    match (consumed P pairs).fun? f with
    | none => Eq
    | some fd => match Rt.Lower.functionRaw (arrNatTablesOf P pairs E) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept raw (Rt.Lower.reachable raw)
  else Eq

def arrNatSourceSplitLabels (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then Lir.splitRel (arrNatPrunedSource config P pairs E f) else Eq

theorem arrNatSource_raw_pruned {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {funcs : List Lir.Func}
    (lowered : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrNatSourceStage P E (arrNatRawSource config P pairs E) main ll)
      (arrNatSourceStage P E (arrNatPrunedSource config P pairs E) main ll)
      (arrNatSourcePruneLabels P pairs E) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrNatSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := Rt.Proof.function_spec hfunction
      refine ⟨arrNatPrunedSource config P pairs E f, ?_, ?_⟩
      · rw [arrNatSourceStage_get, ite_eq_left hf]
      · have blocks : (arrNatRawSource config P pairs E f).blocks = raw.toArray := by
          simp [arrNatRawSource, hfd, hraw]
        have equal : arrNatPrunedSource config P pairs E f =
            { arrNatRawSource config P pairs E f with
              blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
          simp [arrNatRawSource, arrNatPrunedSource, hfd, hraw]
        rw [equal, show arrNatSourcePruneLabels P pairs E f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrNatSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (Public.Spec.raw_blocks_nonempty hraw)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrNatSourceStage_get, ite_eq_right hf]; exact lookup
      · simpa [arrNatSourcePruneLabels, hf] using Lir.funcSim_refl source

theorem arrNatSource_pruned_split {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries} {funcs : List Lir.Func}
    (lowered : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrNatSourceStage P E (arrNatPrunedSource config P pairs E) main ll)
      (rawPublicArrNatProgram (layoutOf P) E funcs main ll)
      (arrNatSourceSplitLabels config P pairs E) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (Rt.Proof.functions_spec lowered).1
    intro f source lookup
    rw [arrNatSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := Rt.Proof.function_spec hfunction
      refine ⟨target, ?_, ?_⟩
      · rw [rawPublicArrNatProgram_get, length, ite_eq_left hf]; exact index
      · have result : target = (arrNatPrunedSource config P pairs E f).splitCriticalEdges := by
          simpa [arrNatPrunedSource, hfd, hraw] using equal
        rw [result]
        simpa [arrNatSourceSplitLabels, hf] using Lir.split_sim (arrNatPrunedSource config P pairs E f)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrNatProgram_get, length, ite_eq_right hf]; exact lookup
      · simpa [arrNatSourceSplitLabels, hf] using Lir.funcSim_refl source

/-- Same-clock non-stuck evaluation transfer from `arrNatSourceStage` to the final
`ArrayNatLower.lowerPublic` program. -/
theorem arrNat_accepted_eval_transfer {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {E : NatLower.Entries}
    {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayNatLower.lowerPublic config F bodies P E borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (arrNatTablesOf P pairs E) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word)
    (clock : Nat)
    (regular : Lir.eval (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll)
      clock words memory context ≠ .stuck) :
    Lir.eval { lowered.runtime.program with main := root } clock words memory context =
      Lir.eval (arrNatSourceStage P E (arrNatRawSource config P pairs E) root ll)
        clock words memory context := by
  obtain ⟨original, native, rfl, _⟩ := arrayNatLowerPublic_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, hca', _, hfn', _, hprog, _⟩ :=
    arrayNatLower_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have h1 := program_eval_transfer (arrNatSource_raw_pruned hfn root ll) clock words memory context regular
  have h2 := program_eval_transfer (arrNatSource_pruned_split hfn root ll) clock words memory context
    (by rw [h1]; exact regular)
  have hsplit : { (Public.Spec.assemble original (layoutOf P)).runtime.program with main := root } =
      (rawPublicArrNatProgram (layoutOf P) E funcs root ll).splitCriticalEdges := by
    have hbase : original.program =
        (ArrayNatLower.rawProgram (layoutOf P) E funcs main' ll).splitCriticalEdges := hprog
    have hdropSplit : (Public.dropWrapper (layoutOf P).decProc).splitCriticalEdges =
        Public.dropWrapper (layoutOf P).decProc :=
      Public.Spec.drop_split (layoutOf P).decProc
    simp only [Public.Spec.assemble, rawPublicArrNatProgram, hbase, Lir.Program.splitCriticalEdges_eq,
      ArrayNatLower.rawProgram, Array.map_push, hdropSplit]
  have h3 := program_eval_transfer
    (hsplit ▸ Public.Spec.program_split (rawPublicArrNatProgram (layoutOf P) E funcs root ll))
    clock words memory context (by rw [h2, h1]; exact regular)
  exact h3.trans (h2.trans h1)

/-! ## Section 4: Static Non-`Nat` Primitive Guard Helpers -/

theorem progHasNonNatPrim_fun {F : Fir.Program} (hno : ArrayNatLower.progHasNonNatPrim F = false)
    {f : Nat} {fd : Fir.Fun} (hr : f < F.size) (hf : F.fun? f = some fd) :
    ArrayNatLower.codeHasNonNatPrim fd.body = false := by
  unfold ArrayNatLower.progHasNonNatPrim at hno
  cases h : ArrayNatLower.codeHasNonNatPrim fd.body with
  | false => rfl
  | true =>
    exfalso
    have hany : (List.range F.size).any (fun f => match F.fun? f with
        | some fd => ArrayNatLower.codeHasNonNatPrim fd.body | none => false) = true :=
      List.any_eq_true.mpr ⟨f, List.mem_range.mpr hr, by simp [hf, h]⟩
    exact Bool.noConfusion (hany.symm.trans hno)

theorem codeHasNonNatPrim_bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code}
    (h : ArrayNatLower.codeHasNonNatPrim (.bind x rhs k) = false) :
    ArrayNatLower.rhsHasNonNatPrim rhs = false ∧ ArrayNatLower.codeHasNonNatPrim k = false := by
  simpa [ArrayNatLower.codeHasNonNatPrim, Bool.or_eq_false_iff] using h

theorem rhsHasNonNatPrim_prim_isNat {op : Lam.Prim} {args : List Fir.Arg}
    (h : ArrayNatLower.rhsHasNonNatPrim (.prim op args) = false) :
    op.isArr = false ∧ op.isWord = false := by
  cases op <;> simp [ArrayNatLower.rhsHasNonNatPrim, Lam.Prim.isArr, Lam.Prim.isWord] at h ⊢

theorem codeHasNonNatPrim_jp {j : Fir.JoinId} {ps : List Fir.Var} {rec : Bool} {b k : Fir.Code}
    (h : ArrayNatLower.codeHasNonNatPrim (.jp j ps rec b k) = false) :
    ArrayNatLower.codeHasNonNatPrim b = false ∧ ArrayNatLower.codeHasNonNatPrim k = false := by
  simpa [ArrayNatLower.codeHasNonNatPrim, Bool.or_eq_false_iff] using h

theorem codeHasNonNatPrim_case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code}
    (h : ArrayNatLower.codeHasNonNatPrim (.case x alts d) = false) :
    ArrayNatLower.altsHaveNonNatPrim alts = false ∧ ArrayNatLower.optHasNonNatPrim d = false := by
  simpa [ArrayNatLower.codeHasNonNatPrim, Bool.or_eq_false_iff] using h

theorem codeHasNonNatPrim_ownCase {key : Key.CtorKey} {alts : List Own.Plain.Alt}
    {d : Option Own.Plain.Code} {body : Own.Plain.Code}
    (h : ArrayNatLower.codeHasNonNatPrim
      (Own.Plain.eraseCode (.case 0 alts d)) = false)
    (hsel : ownCase key alts d = some body) :
    ArrayNatLower.codeHasNonNatPrim (Own.Plain.eraseCode body) = false := by
  obtain ⟨hal, hd⟩ := codeHasNonNatPrim_case h
  induction alts with
  | nil =>
    cases d with
    | none => simp [ownCase] at hsel
    | some db =>
      simp only [ownCase, Option.some.injEq] at hsel
      subst hsel
      simpa [Own.Plain.eraseOpt, ArrayNatLower.optHasNonNatPrim] using hd
  | cons a rest ih =>
    cases a with
    | mk tag abody =>
      simp only [Own.Plain.eraseAlts, ArrayNatLower.altsHaveNonNatPrim, Bool.or_eq_false_iff] at hal
      simp only [ownCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih (by simp [Own.Plain.eraseCode, ArrayNatLower.codeHasNonNatPrim, hal.2, hd]) hsel hal.2

theorem lookupJ_hasNonNatPrim {j : Fir.JoinId} {js : List Fir.JEntry} {entry : Fir.JEntry}
    {rest : List Fir.JEntry}
    (hjs : ∀ je ∈ js, ArrayNatLower.codeHasNonNatPrim je.body = false)
    (hfind : Fir.lookupJ j js = some (entry, rest)) :
    ArrayNatLower.codeHasNonNatPrim entry.body = false ∧
      ∀ je ∈ entry.after rest, ArrayNatLower.codeHasNonNatPrim je.body = false := by
  induction js with
  | nil => simp [Fir.lookupJ] at hfind
  | cons hd tl ih =>
    simp only [Fir.lookupJ] at hfind
    split at hfind
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨rfl, rfl⟩ := hfind
      have hhd := hjs hd List.mem_cons_self
      have htl : ∀ je ∈ tl, ArrayNatLower.codeHasNonNatPrim je.body = false :=
        fun je hje => hjs je (List.mem_cons_of_mem _ hje)
      refine ⟨hhd, fun je hje => ?_⟩
      unfold Fir.JEntry.after at hje
      split at hje
      · rcases List.mem_cons.mp hje with rfl | hmem
        · exact hhd
        · exact htl je hmem
      · exact htl je hje
    · exact ih (fun je hje => hjs je (List.mem_cons_of_mem _ hje)) hfind

/-! ## Section 5: Unified BigNat Cursor, Frame, Heap, Activation, and Result Relations -/

/-- Consumed cursor for `ArrayNative.consume` over `arrNatTablesOf P pairs E`. -/
def ArrNatConsumedCursor (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (lp : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame) : Prop :=
  ∃ rest, source.rest.mapM (ArrayNative.consume P (layoutOf P)) = .ok rest ∧
    Cursor (arrNatTablesOf P pairs E) (consumed P pairs) lp { source with rest } target

theorem ArrNatConsumedCursor.withEnvs {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrNatConsumedCursor P pairs E lp source target)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    ArrNatConsumedCursor P pairs E lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } := by
  obtain ⟨rest, lowering, position⟩ := cursor
  exact ⟨rest, lowering, position.withEnvs sourceEnv targetEnv destinations⟩

theorem ArrNatConsumedCursor.next {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrNatConsumedCursor P pairs E lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail) :
    ∃ actual rest,
      ArrayNative.consume P (layoutOf P) instruction = .ok actual ∧
      tail.mapM (ArrayNative.consume P (layoutOf P)) = .ok rest ∧
      Cursor (arrNatTablesOf P pairs E) (consumed P pairs) lp
        { source with rest := actual :: rest } target := by
  obtain ⟨rest, lowering, position⟩ := cursor
  rw [head, List.mapM_cons] at lowering
  cases hc : ArrayNative.consume P (layoutOf P) instruction with
  | error _ => simp [hc, bind, Except.bind] at lowering
  | ok actual =>
    cases ht : tail.mapM (ArrayNative.consume P (layoutOf P)) with
    | error _ => simp [hc, ht, bind, Except.bind] at lowering
    | ok remaining =>
      simp only [hc, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowering
      subst rest
      exact ⟨actual, remaining, rfl, rfl, position⟩

theorem ArrNatConsumedCursor.call {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrNatConsumedCursor P pairs E lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (consuming : ArrayNative.consume P (layoutOf P) instruction = .ok (.bind x (.fir (.call callee args))))
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ operands function block,
      Rt.Lower.operands source.fn args = .ok (some operands) ∧
      lp.funcs[target.fn]? = some function ∧ function.blocks[target.label]? = some block ∧
      ∃ position : target.pos < block.body.size,
        block.body[target.pos] = .call [x] callee operands ∧
        ArrNatConsumedCursor P pairs E lp { source with rest := tail } { target with pos := target.pos + 1 }) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨actual, rest, hc, ht, position⟩ := cursor.next head
  rw [consuming] at hc; cases hc
  rcases position.call rfl mem context callers with success | failed
  · obtain ⟨operands, function, block, hop, hf, hb, hp, hs, next⟩ := success
    have hop' : Rt.Lower.operands source.fn args = .ok (some operands) := by
      rw [arrNatTablesOf_operandsAt] at hop; exact hop
    exact .inl ⟨operands, function, block, hop', hf, hb, hp, hs, rest, ht, next⟩
  · exact .inr failed

/-- Concrete frame invariant on the unified BigNat RC route (all registers tagged, no fused vars). -/
structure ArrNatFrameState (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (lp : Lir.Program) (addresses : AddressMap) (heapSize bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : ArrNatConsumedCursor P pairs E lp source target
  words : FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function)
    bound source.env target.env
  bounded : Own.Plain.EnvBounded heapSize source.env
  compatible : ArrFusedCtorOk (arrNatTablesOf P pairs E)
    (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) source.env

theorem ArrNatFrameState.placeFresh {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program}
    {addresses : AddressMap} {oldSize newSize bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : ArrNatFrameState P pairs E lp addresses oldSize bound function source target)
    (growth : oldSize ≤ newSize) (address : Lir.Word) :
    ArrNatFrameState P pairs E lp (placeAddr addresses oldSize address) newSize bound function
      source target :=
  ⟨before.lookup, before.cursor,
    before.words.placeFresh before.bounded address,
    before.bounded.mono growth, before.compatible⟩

/-- Unified heap invariant on the unified BigNat RC route (admits user ctors, arrays, AND
natural leaf cells `Own.natBody n`). -/
structure ArrNatHeapState (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  ready : UnifiedAllocatorReady H addresses mem (Own.Rc.holdRoots external roots)
    context base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  compatible : ArrNatHeapCtorOk (arrNatTablesOf P pairs E) H
  extent : limit.toNat - base.toNat ≤ regionBytes

/-- Combined source/native activation invariant on the unified BigNat RC route. -/
structure ArrNatActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (lp : Lir.Program) (H : Own.Heap) (addresses : AddressMap)
    (external : Nat → Nat) (live : List Fir.Var) (Γ : Ctx) (Δ : JCtx)
    (sourceEnv : Fir.Env) (ownedEnv : Own.Env) (roots : List Own.RVal)
    (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry) (ownedJoins : List Own.Plain.JEntry)
    (code : Own.Plain.Code) (bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := []) : Prop where
  owned : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv roots
    lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
  typed : checkCode Δ Γ code borrows uniqs retUniq F.ctors F.known = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : ArrNatFrameState P pairs E lp addresses H.size bound function source target
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  onlyNatPrims : ArrayNatLower.codeHasNonNatPrim (Own.Plain.eraseCode code) = false
  joinsOnlyNatPrims : ∀ je ∈ sourceJoins, ArrayNatLower.codeHasNonNatPrim je.body = false

theorem ArrNatActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    (before : ArrNatActivation F P pairs E lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs retUniq priv
      rslots slotVals) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    ArrFusedCtorOk (arrNatTablesOf P pairs E) (Rt.Proof.Fused (arrNatTablesOf P pairs E) function) ownedEnv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.words.restrict sub,
    fun x v hx => before.frame.bounded x v (sub x v hx),
    before.frame.compatible.restrict sub⟩

theorem ArrNatActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool} {body cont : Own.Plain.Code}
    {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    (before : ArrNatActivation F P pairs E lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs retUniq priv rslots slotVals) :
    ArrNatActivation F P pairs E lp H addresses external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  obtain ⟨hbodyNP, hcontNP⟩ := codeHasNonNatPrim_jp before.onlyNatPrims
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, ?_, before.running, hcontNP, ?_⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact hbodyNP
    · exact before.joinsOnlyNatPrims je hmem

/-- Returned physical state on the unified BigNat RC route. -/
structure ArrNatReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (lp : Lir.Program) (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False) where
  heap : Own.Heap
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : ArrNatHeapState P pairs E heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  represented : valueWord addresses value = some word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrNatTablesOf P pairs E) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  privPreserved : Own.Plain.PrivPreserved origin heap priv
  retNoPriv : ∀ k, priv k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value

def ArrNatReturned.preheap {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {logical : Fir.Val} {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (after : ArrNatReturned P pairs E lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq priv)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁) :
    ArrNatReturned P pairs E lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  privPreserved := hpriv.trans after.privPreserved
  retNoPriv := after.retNoPriv
  uniqRet := after.uniqRet }

def ArrNatReturned.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    (after : ArrNatReturned P pairs E lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv)
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors)
    (hpriv : ∀ l, priv' l → priv l) :
    ArrNatReturned P pairs E lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' priv' := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible, preserved := after.preserved, reachable := after.reachable
  history := after.history
  privPreserved := after.privPreserved.mono hpriv
  retNoPriv := fun k hk => after.retNoPriv k (hpriv k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc⟩ := hret hr; subst hc; exact after.uniqRet hr1 }

/-- Result relation for the physical whole-code induction on the unified BigNat RC route. -/
def ArrNatResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (lp : Lir.Program) (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : ArrNatReturned P pairs E lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq priv,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          { mem := after.memory, ctx := context, stack := after.frame :: callers }) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .timeout => Sem.Forward.TimeoutOrFail (Lir.semStep lp) initial clock
  | .resource _ => Sem.Fails (Lir.semStep lp) initial
  | .stuck => True

theorem ArrNatResultAt.of_fails {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (failed : Sem.Fails (Lir.semStep lp) initial) :
    ArrNatResultAt P pairs E lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq priv := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem ArrNatResultAt.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors)
    (hpriv : ∀ l, priv' l → priv l)
    (execution : ArrNatResultAt P pairs E lp H₀ addresses₀ external context base limit regionBytes
      clock initial callers result ctors retUniq priv) :
    ArrNatResultAt P pairs E lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' priv' := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hret hpriv, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem ArrNatResultAt.prefix {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes clock₀ clock₁ cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : ArrNatResultAt P pairs E lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq priv) :
    ArrNatResultAt P pairs E lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq priv := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hpriv history, cost + more, trace.trans rest⟩
    · exact .inr (fails_prefix trace failed)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (fails_prefix trace failed)
  | timeout =>
    exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
  | resource _ => exact fails_prefix trace execution
  | stuck => trivial

theorem ArrNatResultAt.charge {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes clock cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame}
    {body : Nat → Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (next : ∀ smaller, clock = smaller + 1 →
      ArrNatResultAt P pairs E lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq priv) :
    ArrNatResultAt P pairs E lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (match clock with | 0 => .timeout | smaller + 1 => body smaller) ctors retUniq priv := by
  cases clock with
  | zero => exact Sem.Forward.TimeoutOrFail.star trace fun h => by omega
  | succ smaller =>
    exact ArrNatResultAt.prefix trace reachable hpriv history (by omega) (next smaller rfl)

theorem ArrNatReturned.finish {P : Program} {pairs : List (Nat × Cfg.Fun)} {E : NatLower.Entries}
    {lp : Lir.Program} {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (after : ArrNatReturned P pairs E lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv)
    {initial : Lir.State} {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp) initial cost
      { mem := after.memory, ctx := context, stack := [after.frame] }) :
    Sem.Reaches (Lir.semStep lp) initial cost (.ok ([after.word], after.memory)) := by
  obtain ⟨_, _, _, _, hfnR, hblkR, hposR, htermR, hevalR⟩ := after.terminator
  have hdone : Lir.step lp { mem := after.memory, ctx := context, stack := [after.frame] } =
      .done [after.word] after.memory :=
    Lir.step_ret_done hfnR hblkR hposR htermR (by simp [Lir.evalArgs, hevalR])
  exact Sem.Reaches.of_final trace (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)

/-- Complete returned physical output witness on the unified BigNat RC route. -/
def ArrNatReturnedOutput (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries)
    (lp : Lir.Program) (origin : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ returned : ArrNatReturned P pairs E lp origin addresses external context base limit regionBytes logical,
    output = ([returned.word], returned.memory)

theorem ArrNatResultAt.eval_forward {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {origin : Own.Heap} {addresses : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat} {result : Sem.Result Fir.Val}
    (execution : ArrNatResultAt P pairs E lp origin addresses external context base limit regionBytes
      clock initial [] result) (regular : result ≠ .timeout) :
    ∃ targetClock, Sem.Result.Refines
      (ArrNatReturnedOutput P pairs E lp origin addresses external context base limit regionBytes)
      result (Lir.eval lp targetClock words memory context) := by
  have runs := Lir.runs_eval initialized
  have failed : Sem.Fails (Lir.semStep lp) initial →
      ∃ targetClock, Sem.Result.Refines
        (ArrNatReturnedOutput P pairs E lp origin addresses external context base limit regionBytes)
        result (Lir.eval lp targetClock words memory context) := by
    intro failure
    obtain ⟨targetClock, resource, reached⟩ := Sem.Forward.reaches_of_fails failure
    exact ⟨targetClock, by rw [runs.eq reached]; exact .resource resource⟩
  cases result with
  | ok logical =>
    rcases execution with ⟨returned, cost, trace⟩ | failure
    · exact ⟨cost, by rw [runs.eq (returned.finish trace)]; exact .ok ⟨returned, rfl⟩⟩
    · exact failed failure
  | timeout => exact False.elim (regular rfl)
  | resource resource => exact failed execution
  | trap =>
    rcases execution with ⟨cost, final, trace, trapped⟩ | failure
    · have finalStep := Lir.semStep_trap.2 trapped
      have reached : Sem.Reaches (Lir.semStep lp) initial cost .trap :=
        .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
      exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
    · exact failed failure
  | stuck => exact ⟨0, .stuck⟩

theorem ArrNatResultAt.eval_timeout {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {origin : Own.Heap} {addresses : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat}
    (execution : ArrNatResultAt P pairs E lp origin addresses external context base limit regionBytes
      clock initial [] .timeout) :
    Lir.eval lp clock words memory context = .timeout ∨
      ∃ resource, Lir.eval lp clock words memory context = .resource resource := by
  rcases execution with timeout | ⟨resource, failure⟩
  · exact .inl ((Lir.runs_eval initialized).eq timeout)
  · exact .inr ⟨resource, (Lir.runs_eval initialized).eq failure⟩

theorem arrNatResultAt_eval_sim_succ {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {E : NatLower.Entries} {lp : Lir.Program} {origin : Own.Heap} {addresses : AddressMap}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      ArrNatResultAt P pairs E lp origin addresses external context base limit regionBytes
        clock initial [] (source (clock + 1))) :
    Sem.Sim (ArrNatReturnedOutput P pairs E lp origin addresses external context base limit regionBytes)
      Nat.succ source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact ArrNatResultAt.eval_forward initialized execution regular
  timeout clock timedOut := by
    obtain ⟨initial, initialized, execution⟩ := physical clock
    rw [timedOut] at execution
    exact ArrNatResultAt.eval_timeout initialized execution

/-- Static admission contract for the unified arbitrary-precision `Nat` RC route.
Works over ANY `lp : Lir.Program` satisfying `ArrNatProgramOk P pairs E lp`. -/
structure ArrNatCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (pairs : List (Nat × Cfg.Fun)) (E : NatLower.Entries) (lp : Lir.Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Prop where
  scopedProgram : checkScopedProgram F bodies P borrows uniqs = true
  noArrCtor : !P.base.ctors.any (·.key == .arr) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  tagsFit : ∀ c ∈ P.base.ctors, c.arity > 0 → c.tag ≤ Rt.maxTag
  consuming : ArrayNative.consumeAll P = .ok pairs
  noSuccProj : NatLower.noSuccProj (consumed P pairs) = true
  switches : Rt.checkSwitches P.base = .ok ()
  onlyNatPrims : ArrayNatLower.progHasNonNatPrim F = false
  programOk : ArrNatProgramOk P pairs E lp

/-- Inductive simulation hypothesis at a source clock on the unified BigNat RC route. -/
def ArrNatPhysicalAtClock (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (lp : Lir.Program) (clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrNatActivation F P pairs E lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals →
    ArrNatHeapState P pairs E H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrNatResultAt P pairs E lp H addresses external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv

/-- Single-code slice of `ArrNatPhysicalAtClock`. -/
def ArrNatPhysicalCode (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (E : NatLower.Entries) (lp : Lir.Program) (clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrNatActivation F P pairs E lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals →
    ArrNatHeapState P pairs E H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrNatResultAt P pairs E lp H addresses external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv

end IxCC.Cfg.Rc.Proof.Array
