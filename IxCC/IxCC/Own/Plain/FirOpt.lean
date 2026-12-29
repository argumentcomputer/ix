import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.TailAssoc
import IxCC.Own.Plain.UnboxProd
import IxCC.Own.Plain.ArityRaise
import IxCC.Own.Plain.SmallInline
import IxCC.Own.Plain.CtorFold
import IxCC.Own.Plain.UnboxReturn
import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.ProjHoist
import IxCC.Own.Plain.LoopUnroll
import IxCC.Own.Plain.ArrLitFuse
import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.PreLoopAlias
import IxCC.Own.Plain.WordToNatFuse
import IxCC.Own.Plain.UntailBorrow
import IxCC.Own.Plain.AlphaRename
import IxCC.Own.Plain.Check
import IxCC.Own.Plain.Par

/-! # Combined certified FIR optimization pipeline (`IxCC.Own.Plain.FirOpt`)

Composes the formally proved `Fir.Program → Fir.Program` passes before ownership placement:
1. `Own.Plain.Sink`: sinks pure bindings into branches;
2. `Own.Plain.CafHoist`: hoists 0-arity pure CAFs (direct or bundled) to program exports;
3. `Own.Plain.TailAssoc`: associative/commutative accumulator introduction (`TRE`) for self-recursive scalar arithmetic functions;
4. `Own.Plain.UnboxProd`: loop-carried constructed-product worker-wrapper unboxing;
5. `Own.Plain.ArityRaise`: worker-wrapper arity raising for non-escaping single-constructor record/struct parameters (two rounds);
6. `Own.Plain.SmallInline`: non-recursive DAG small-helper & single-use inliner (2 bottom-up rounds);
   it and `UnboxReturn` are the passes that copy a function's body into its callers, and both
   consult the copy gate `A` (`CopyGate.mayCopy`): asserted code is copied only into callers whose
   assertions subsume it. The passes that create workers (`TailAssoc`, `UnboxProd`, `ArityRaise`,
   `UnboxProd`'s return workers) key them `.worker`/`.spec` of the original key or keep that key,
   so a worker keeps its origin and is checked under its origin's assertions;
7. `Own.Plain.UnboxReturn`: multi-value return unboxing for small single-constructor record returns;
8. `Own.Plain.SpecInline`: join-point constructor parameter unpacking and dead constructor cleanup;
9. `Own.Plain.ProjHoist`: join-point hoisting, known-constructor `jp` case-inlining, top-down single-constructor `jp` unpacking, dominated `.proj` CSE, and pre-call canonical-constructor `.proj` hoisting;
10. `Own.Plain.Sink` (second pass): sinks constructor allocations left dead on hot arms after unboxing/inlining/folding;
11. `Own.Plain.LoopUnroll`: guard-hoisted constant-bound counted-loop straight-line specialization (`2 ≤ N ≤ 16`);
12. `Own.Plain.ArrLitFuse`: fuses single-use literal `List.nil`/`List.cons` → `arrOfList` chains (`≤ 32`) into direct `arrEmpty`/`arrReplicate` + `arrSet` builders and drops dead cons spines;
13. `Own.Plain.NatDemand`: static Nat-demand immediate narrowing for borrowed loads (`arrGet`/`proj`);
14. `Own.Plain.PreLoopAlias`: introduces fresh SSA aliases before mutating loop/self-recursive calls for `ensureUnique`;
15. `Own.Plain.WordToNatFuse`: folds `UInt*.toNat` directly into raw comparisons (`natBeq`/`natBle`/`natBlt`) and word `ofNat` narrowing;
16. `Own.Plain.UntailBorrow`: untails non-self acyclic borrow-poisoning tail calls so read-only callees retain `@borrowed` parameters;
17. `Own.Plain.AlphaRename`: restores monotone binder IDs and tight `fd.vars` bounds for `Cfg.Rc`.

`Own.Plain.Sink.run` and `Own.Plain.Sink.run_sim` remain untouched for existing callers and
fence tests. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir (Program)

/-- Run the certified FIR optimization pipeline, preserving surface contract metadata
(`contracts`, `result`, `letContracts`) for contract-aware ownership analysis and
written-contract enforcement (`writtenHonoured`). -/
def runRaw (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  AlphaRename.run (UntailBorrow.run (WordToNatFuse.run (PreLoopAlias.run (NatDemand.run (ArrLitFuse.run (LoopUnroll.run (Sink.run
    (CtorFold.run (UnboxProd.step (CtorFold.run (ProjHoist.run (SpecInline.run (UnboxReturn.run A (CtorFold.run (SmallInline.run A (ArityRaise.run
      (UnboxProd.run (TailAssoc.run (CafHoist.run (Sink.run P))))))))))))))))))))

/-- Run the certified FIR optimization pipeline and normalize surface contract metadata
via `plainLowerFir` (identity whenever `programDomain = true`) so contract-annotated
programs enter the plain-RC checker/lowering pipeline while preserving exact `Fir.firRun`
semantics. -/
def run (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  plainLowerFir (runRaw A P)

/-! ## Deterministic `workers`-way parallel `FirOpt` pipeline (`runRawPar` / `runPar`) -/

private theorem alphaMapWithKeyAux_eq_par {α β : Type} (f : Nat → α → β) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      AlphaRename.mapWithKeyAux f k w m = Par.mapWithKeyAux f k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [AlphaRename.mapWithKeyAux, Par.mapWithKeyAux,
      alphaMapWithKeyAux_eq_par f k (2 * w) z, alphaMapWithKeyAux_eq_par f (k + w) (2 * w) o]

private theorem untailMapWithKeyAux_eq_par {α β : Type} (f : Nat → α → β) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      UntailBorrow.mapWithKeyAux f k w m = Par.mapWithKeyAux f k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [UntailBorrow.mapWithKeyAux, Par.mapWithKeyAux,
      untailMapWithKeyAux_eq_par f k (2 * w) z, untailMapWithKeyAux_eq_par f (k + w) (2 * w) o]

/-- Parallel `PreLoopAlias.run` (parallelizes `wrapAliases` across `workers` tasks). -/
def preLoopAliasPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let P1 := PreLoopAlias.promoteJoinCaps P
  let fMasks := PreLoopAlias.programMutMasks P1
  let funs' := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1)
    (PreLoopAlias.rewriteFun fMasks) P1.funs
  { P1 with funs := funs' }

theorem preLoopAlias_par_eq (workers : Nat) (P : Fir.Program) :
    preLoopAliasPar workers P = PreLoopAlias.run P := by
  unfold preLoopAliasPar PreLoopAlias.run PreLoopAlias.wrapAliases
  simp only [Par.parMapWithKeyNatMap_eq, ← alphaMapWithKeyAux_eq_par]

/-- Parallel `WordToNatFuse.run`. -/
def wordToNatFusePar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let funs' := Par.parMapNatMap workers (fun fd => fd.vars + 1) WordToNatFuse.fuseFun P.funs
  { P with funs := funs' }

theorem wordToNatFuse_par_eq (workers : Nat) (P : Fir.Program) :
    wordToNatFusePar workers P = WordToNatFuse.run P := by
  unfold wordToNatFusePar WordToNatFuse.run
  rw [Par.parMapNatMap_eq]

/-- Parallel `UntailBorrow.run`: parallelizes `buildAdj` and runs `canBorrows`/`mustBorrows`
concurrently via `Task.spawn` before parallel `rewriteFun`. -/
def untailBorrowPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  if workers ≤ 1 then
    UntailBorrow.run P
  else
    let adj := UntailBorrow.buildAdj P
    let expSet := P.exports.foldl (fun s f => s.insert f) .leaf
    let tCan := Task.spawn fun _ => UntailBorrow.inferOptBorrows P adj expSet false
    let mustBorrows := UntailBorrow.inferOptBorrows P adj expSet true
    let canBorrows := tCan.get
    let funs' := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1)
      (UntailBorrow.rewriteFun P adj expSet canBorrows mustBorrows) P.funs
    { P with funs := funs' }

theorem untailBorrow_par_eq (workers : Nat) (P : Fir.Program) :
    untailBorrowPar workers P = UntailBorrow.run P := by
  unfold untailBorrowPar UntailBorrow.run
  split
  · rfl
  · simp only [Par.parMapWithKeyNatMap_eq, ← untailMapWithKeyAux_eq_par]
    rfl

/-- Parallel `AlphaRename.run`. -/
def alphaRenamePar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let funs' := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1)
    AlphaRename.renameFun P.funs
  { P with funs := funs' }

theorem alphaRename_par_eq (workers : Nat) (P : Fir.Program) :
    alphaRenamePar workers P = AlphaRename.run P := by
  unfold alphaRenamePar AlphaRename.run
  rw [Par.parMapWithKeyNatMap_eq, ← alphaMapWithKeyAux_eq_par]

/-- Pure per-function pre-filter for `TailAssoc`: returns `false` whenever `fd` cannot
possibly satisfy `TailAssoc.specOk` for any `worker`/`workerKey`, avoiding `O(F^2)`
`freshWorkerKey` / `Q.funList` scans on ineligible functions. -/
def tailAssocMayConvert (f : Fir.FunId) (fd : Fir.Fun) : Bool :=
  fd.params.length ≤ 10 &&
  fd.params.all (·.2 == .tobj) &&
  TailAssoc.allDistinct (fd.params.map (·.1)) &&
  !TailAssoc.funHasWrittenContracts fd &&
  let ops := TailAssoc.dedupOps (TailAssoc.collectOps fd.body)
  ops.any fun op => TailAssoc.checkReturnsInDomain f fd.params.length op [] fd.body

private theorem tailAssoc_findSpec_none_of_not_mayConvert (Q : Fir.Program) (f : Fir.FunId)
    (fd : Fir.Fun) (hfun : Q.fun? f = some fd) (hno : tailAssocMayConvert f fd = false) :
    TailAssoc.findSpec Q f = none := by
  unfold TailAssoc.findSpec
  rw [hfun]
  dsimp only
  unfold tailAssocMayConvert at hno
  have hspecFalse : ∀ (op : TailAssoc.AssocOp),
      op ∈ TailAssoc.dedupOps (TailAssoc.collectOps fd.body) →
      ∀ (wKey : Key.GKey) (mode : TailAssoc.SafetyMode),
        TailAssoc.specOk Q { orig := f, op, worker := Q.size, workerKey := wKey, mode } = false := by
    intro op hop wKey mode
    unfold TailAssoc.specOk
    rw [hfun]
    dsimp only
    cases h1 : decide (fd.params.length ≤ 10)
    · simp
    · cases h2 : fd.params.all (·.2 == .tobj)
      · simp
      · cases h3 : TailAssoc.allDistinct (fd.params.map (·.1))
        · simp
        · cases h4 : !TailAssoc.funHasWrittenContracts fd
          · simp
          · simp only [h1, h2, h3, h4, Bool.true_and] at hno
            have hret : TailAssoc.checkReturnsInDomain f fd.params.length op [] fd.body = false := by
              cases hr : TailAssoc.checkReturnsInDomain f fd.params.length op [] fd.body
              · rfl
              · exfalso
                have hmem : (TailAssoc.dedupOps (TailAssoc.collectOps fd.body)).any
                    (fun op => TailAssoc.checkReturnsInDomain f fd.params.length op [] fd.body) = true :=
                  List.any_eq_true.mpr ⟨op, hop, hr⟩
                rw [hmem] at hno; cases hno
            simp [hret]
  have hgo : ∀ (decIdx? : Option Nat) (ops : List TailAssoc.AssocOp),
      (∀ op ∈ ops, ∀ (wKey : Key.GKey) (mode : TailAssoc.SafetyMode),
        TailAssoc.specOk Q { orig := f, op, worker := Q.size, workerKey := wKey, mode } = false) →
      ops.findSome? (fun op =>
        let domCand : TailAssoc.Spec :=
          { orig := f, op, worker := Q.size, workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length,
            mode := .domSafe }
        if TailAssoc.specOk Q domCand then some domCand
        else match decIdx? with
          | some decIdx =>
            let decCand : TailAssoc.Spec :=
              { orig := f, op, worker := Q.size,
                workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length,
                mode := .decSafe decIdx }
            if TailAssoc.specOk Q decCand then some decCand else none
          | none => none) = none := by
    intro decIdx? ops hops
    induction ops with
    | nil => rfl
    | cons op rest ih =>
      simp only [List.findSome?_cons]
      have hd := hops op (List.mem_cons_self ..)
      rw [hd _ .domSafe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases decIdx? with
      | none => exact ih fun o ho => hops o (List.mem_cons_of_mem _ ho)
      | some decIdx =>
        dsimp only
        rw [hd _ (.decSafe decIdx)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih fun o ho => hops o (List.mem_cons_of_mem _ ho)
  exact hgo (TailAssoc.findDecIdx f fd) _ hspecFalse

private theorem get?_setF_ne {α : Type} :
    ∀ (fuel : Nat) (m : Src.NatMap α) (k j : Nat) (x : Option α),
      k < fuel → j ≠ k → (Src.NatMap.setF fuel m k x).get? j = m.get? j
  | 0, _, _, _, _, hk, _ => by omega
  | fuel + 1, m, k, j, x, hk, hne => by
    rw [Src.NatMap.setF_succ_eq]
    cases m with
    | leaf =>
      by_cases hk0 : k = 0
      · subst hk0
        have hj0 : (j == 0) = false := beq_false_of_ne hne
        simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
          Bool.false_eq_true]
        split <;> rfl
      · have hk0b : (k == 0) = false := beq_false_of_ne hk0
        simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
        by_cases hk2 : k % 2 = 0
        · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
          by_cases hj0 : j = 0
          · simp [hj0]; rfl
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hj2 : j % 2 = 0
            · simp only [hj2, beq_self_eq_true, ↓reduceIte]
              exact get?_setF_ne fuel .leaf (k / 2) (j / 2) x (by omega) (by omega)
            · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
              simp only [hj2b, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hk2b : (k % 2 == 0) = false := beq_false_of_ne hk2
          simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
          by_cases hj0 : j = 0
          · simp [hj0]; rfl
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hj2 : j % 2 = 0
            · simp only [hj2, beq_self_eq_true, ↓reduceIte]; rfl
            · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
              simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
              exact get?_setF_ne fuel .leaf (k / 2) (j / 2) x (by omega) (by omega)
    | node v z o =>
      by_cases hk0 : k = 0
      · subst hk0
        have hj0 : (j == 0) = false := beq_false_of_ne hne
        simp only [beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq, Src.NatMap.parts, hj0,
          Bool.false_eq_true]
      · have hk0b : (k == 0) = false := beq_false_of_ne hk0
        simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.parts]
        by_cases hk2 : k % 2 = 0
        · simp only [hk2, beq_self_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
          by_cases hj0 : j = 0
          · simp [hj0]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hj2 : j % 2 = 0
            · simp only [hj2, beq_self_eq_true, ↓reduceIte]
              exact get?_setF_ne fuel z (k / 2) (j / 2) x (by omega) (by omega)
            · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
              simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
        · have hk2b : (k % 2 == 0) = false := beq_false_of_ne hk2
          simp only [hk2b, Bool.false_eq_true, ↓reduceIte, Src.NatMap.get?_node_eq]
          by_cases hj0 : j = 0
          · simp [hj0]
          · have hj0b : (j == 0) = false := beq_false_of_ne hj0
            simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hj2 : j % 2 = 0
            · simp only [hj2, beq_self_eq_true, ↓reduceIte]
            · have hj2b : (j % 2 == 0) = false := beq_false_of_ne hj2
              simp only [hj2b, Bool.false_eq_true, ↓reduceIte]
              exact get?_setF_ne fuel o (k / 2) (j / 2) x (by omega) (by omega)

private theorem tailAssoc_findSpec_orig (Q : Fir.Program) (f : Fir.FunId) (spec : TailAssoc.Spec)
    (h : TailAssoc.findSpec Q f = some spec) : spec.orig = f := by
  unfold TailAssoc.findSpec at h
  cases hfun : Q.fun? f with
  | none => rw [hfun] at h; cases h
  | some fd =>
    rw [hfun] at h; dsimp only at h
    have hgo : ∀ (decIdx? : Option Nat) (ops : List TailAssoc.AssocOp),
        ops.findSome? (fun op =>
          let domCand : TailAssoc.Spec :=
            { orig := f, op, worker := Q.size,
              workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length, mode := .domSafe }
          if TailAssoc.specOk Q domCand then some domCand
          else match decIdx? with
            | some decIdx =>
              let decCand : TailAssoc.Spec :=
                { orig := f, op, worker := Q.size,
                  workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length,
                  mode := .decSafe decIdx }
              if TailAssoc.specOk Q decCand then some decCand else none
            | none => none) = some spec → spec.orig = f := by
      intro decIdx? ops hops
      induction ops with
      | nil => cases hops
      | cons op rest ih =>
        simp only [List.findSome?_cons] at hops
        cases hdom : TailAssoc.specOk Q
            { orig := f, op, worker := Q.size,
              workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length, mode := .domSafe } with
        | true =>
          simp only [hdom, ↓reduceIte] at hops
          cases hops; rfl
        | false =>
          simp only [hdom, Bool.false_eq_true, ↓reduceIte] at hops
          cases decIdx? with
          | none =>
            dsimp only at hops
            exact ih hops
          | some decIdx =>
            dsimp only at hops
            cases hdecOk : TailAssoc.specOk Q
                { orig := f, op, worker := Q.size,
                  workerKey := TailAssoc.freshWorkerKey Q fd.key fd.params.length,
                  mode := .decSafe decIdx } with
            | true =>
              simp only [hdecOk, ↓reduceIte] at hops
              cases hops; rfl
            | false =>
              simp only [hdecOk, Bool.false_eq_true, ↓reduceIte] at hops
              exact ih hops
    exact hgo (TailAssoc.findDecIdx f fd) _ h

private theorem tailAssoc_stepOne_preserves_other (Q : Fir.Program) (f g : Fir.FunId)
    (hne : g ≠ f) (hlt : g < Q.size) :
    (TailAssoc.stepOne Q f).fun? g = Q.fun? g ∧ g < (TailAssoc.stepOne Q f).size := by
  unfold TailAssoc.stepOne
  cases hfind : TailAssoc.findSpec Q f with
  | none => exact ⟨rfl, hlt⟩
  | some spec =>
    dsimp only
    cases hok : TailAssoc.specOk Q spec with
    | false => exact ⟨rfl, hlt⟩
    | true =>
      simp only [↓reduceIte]
      have horig : spec.orig = f := tailAssoc_findSpec_orig Q f spec hfind
      unfold TailAssoc.specOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      have hwf : spec.worker = Q.size := hok.1.1.1.2
      unfold TailAssoc.applySpec
      cases hfs : Q.fun? spec.orig with
      | none => exact ⟨rfl, hlt⟩
      | some fd =>
        constructor
        · unfold Fir.Program.fun?
          dsimp only
          unfold Src.NatMap.insert
          have hgneW : g ≠ spec.worker := by rw [hwf]; exact Nat.ne_of_lt hlt
          have hgneO : g ≠ spec.orig := by rw [horig]; exact hne
          rw [get?_setF_ne _ _ _ g _ (Nat.lt_succ_self _) hgneW,
              get?_setF_ne _ _ _ g _ (Nat.lt_succ_self _) hgneO]
        · exact Nat.lt_succ_of_lt hlt

/-- Parallel `TailAssoc.run`: pre-filters candidates in parallel across `workers` tasks and
only runs `TailAssoc.stepOne` on functions that can actually convert. -/
def tailAssocPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let cands : Array Bool :=
    Par.parMapRangeWeighted workers (fun f => match P.fun? f with | some fd => fd.vars + 1 | none => 0)
      P.size fun f =>
        match P.fun? f with
        | some fd => tailAssocMayConvert f fd
        | none => false
  (List.range P.size).foldl (init := P) fun Q f =>
    if cands[f]?.getD false then TailAssoc.stepOne Q f else Q

private theorem tailAssoc_foldl_eq (P : Fir.Program) (cands : Array Bool)
    (hcands : ∀ f, f < P.size →
      cands[f]?.getD false = match P.fun? f with | some fd => tailAssocMayConvert f fd | none => false) :
    ∀ (fs : List Fir.FunId) (Q : Fir.Program),
      fs.Pairwise (· ≠ ·) →
      (∀ f ∈ fs, f < P.size ∧ f < Q.size ∧ Q.fun? f = P.fun? f) →
      fs.foldl (fun Q f => if cands[f]?.getD false then TailAssoc.stepOne Q f else Q) Q =
        fs.foldl TailAssoc.stepOne Q
  | [], _, _, _ => rfl
  | f :: rest, Q, hpw, hinv => by
    simp only [List.foldl_cons]
    have hpw' := List.pairwise_cons.mp hpw
    have hf := hinv f (List.mem_cons_self ..)
    have hstep : (if cands[f]?.getD false then TailAssoc.stepOne Q f else Q) = TailAssoc.stepOne Q f := by
      rw [hcands f hf.1]
      cases hpf : P.fun? f with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold TailAssoc.stepOne TailAssoc.findSpec
        rw [hf.2.2, hpf]
      | some fd =>
        cases hmay : tailAssocMayConvert f fd with
        | true => simp [hmay]
        | false =>
          simp only [hmay, Bool.false_eq_true, ↓reduceIte]
          unfold TailAssoc.stepOne
          rw [tailAssoc_findSpec_none_of_not_mayConvert Q f fd (hf.2.2.trans hpf) hmay]
    rw [hstep]
    apply tailAssoc_foldl_eq P cands hcands rest (TailAssoc.stepOne Q f) hpw'.2
    intro g hg
    have hg0 := hinv g (List.mem_cons_of_mem _ hg)
    have hne : g ≠ f := fun heq => hpw'.1 g hg heq.symm
    have hpres := tailAssoc_stepOne_preserves_other Q f g hne hg0.2.1
    exact ⟨hg0.1, hpres.2, hpres.1.trans hg0.2.2⟩

private theorem pairwise_range_ne (n : Nat) : (List.range n).Pairwise (· ≠ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_singleton.mp hb
    omega

theorem tailAssoc_par_eq (workers : Nat) (P : Fir.Program) :
    tailAssocPar workers P = TailAssoc.run P := by
  unfold tailAssocPar TailAssoc.run
  dsimp only
  rw [Par.parMapRangeWeighted_eq]
  apply tailAssoc_foldl_eq P _ _ (List.range P.size) P (pairwise_range_ne P.size)
  · intro f hf
    have hlt := List.mem_range.mp hf
    exact ⟨hlt, hlt, rfl⟩
  · intro f hlt
    simp [hlt]

/-- Fused parallel `SpecInline → ProjHoist.jpFoldProg` (12 per-function passes in 1 barrier). -/
private def specJpFoldPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let funs' := Par.parMapNatMap workers (fun fd => fd.vars + 1)
    (fun fd => ProjHoist.jpFoldFun P.known (SpecInline.runFun P.known fd)) P.funs
  { P with funs := funs' }

private theorem specJpFold_par_eq (workers : Nat) (P : Fir.Program) :
    specJpFoldPar workers P = ProjHoist.jpFoldProg (SpecInline.run P) := by
  unfold specJpFoldPar
  rw [SpecInline.run_eq_map, ProjHoist.jpFoldProg_eq_map, Par.parMapNatMap_eq, Par.natMap_map_map]

/-- Fused parallel `CtorFold → Sink → LoopUnroll → ArrLitFuse → NatDemand`
(10 per-function passes in 1 single `Task.spawn` barrier). -/
private def postUnboxFusedPar (workers : Nat) (P : Fir.Program) : Fir.Program :=
  let listCtors := Fir.listCtors P.ctors P.known
  let f : Fir.FunId → Fir.Fun → Fir.Fun := fun fid fd =>
    let fd1 := Sink.sinkFun (CtorFold.runFun P.ctors P.known fd)
    let fd2 := LoopUnroll.unrollFun P fid fd1
    let fd3 := match listCtors with
      | some (nilC, consC) => ArrLitFuse.fuseFun nilC consC fd2
      | none => fd2
    NatDemand.transformFun fd3
  { P with funs := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1) f P.funs }

private theorem loopUnroll_mapFunsIdx_eq_par (f : Fir.FunId → Fir.Fun → Fir.Fun) :
    ∀ (base w : Nat) (m : Src.NatMap Fir.Fun),
      LoopUnroll.mapFunsIdx f base w m = Par.mapWithKeyAux f base w m
  | _, _, .leaf => rfl
  | base, w, .node v z o => by
    simp only [LoopUnroll.mapFunsIdx, Par.mapWithKeyAux,
      loopUnroll_mapFunsIdx_eq_par f base (2 * w) z,
      loopUnroll_mapFunsIdx_eq_par f (base + w) (2 * w) o]

private theorem loopUnroll_unrollFun_funs_irrel (P : Fir.Program) (funs' : Src.NatMap Fir.Fun)
    (fid : Fir.FunId) (fd : Fir.Fun) :
    LoopUnroll.unrollFun { P with funs := funs' } fid fd = LoopUnroll.unrollFun P fid fd := by
  unfold LoopUnroll.unrollFun LoopUnroll.boolKeys?
  rfl

private theorem postUnboxFused_par_eq (workers : Nat) (P : Fir.Program) :
    postUnboxFusedPar workers P =
      NatDemand.run (ArrLitFuse.run (LoopUnroll.run (Sink.run (CtorFold.run P)))) := by
  unfold postUnboxFusedPar NatDemand.run ArrLitFuse.run LoopUnroll.run Sink.run
  rw [CtorFold.run_eq_map]
  dsimp only
  rw [Par.parMapWithKeyNatMap_eq, Par.natMap_map_map, loopUnroll_mapFunsIdx_eq_par]
  have hlu : Par.mapWithKeyAux
      (LoopUnroll.unrollFun { P with funs := P.funs.map (fun x => Sink.sinkFun (CtorFold.runFun P.ctors P.known x)) }) 0 1
      (P.funs.map (fun x => Sink.sinkFun (CtorFold.runFun P.ctors P.known x))) =
      Par.mapWithKeyAux (fun fid fd => LoopUnroll.unrollFun P fid (Sink.sinkFun (CtorFold.runFun P.ctors P.known fd))) 0 1 P.funs :=
    Par.map_mapWithKeyAux _ _ 0 1 P.funs
  rw [hlu]
  cases hc : Fir.listCtors P.ctors P.known with
  | none =>
    dsimp only
    rw [Par.mapWithKeyAux_map]
  | some p =>
    rcases p with ⟨nilC, consC⟩
    dsimp only
    rw [Par.mapWithKeyAux_map, Par.mapWithKeyAux_map]

/-- Deterministic `workers`-way parallel `FirOpt.runRaw`: executes every per-function
FIR optimization pass across `workers` LPT-balanced tasks via `Task.spawn` with fused
pass pipelines (`specJpFoldPar`, `postUnboxFusedPar`) minimizing barrier and RC overhead,
provably identical to `runRaw` (`runRaw_par_eq`). -/
def runRawPar (workers : Nat) (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  alphaRenamePar workers (untailBorrowPar workers (wordToNatFusePar workers
    (preLoopAliasPar workers (postUnboxFusedPar workers
      (UnboxProd.step (CtorFold.runPar workers (ProjHoist.projHoistProgPar workers
        (specJpFoldPar workers (UnboxReturn.run A (CtorFold.runPar workers (SmallInline.run A (ArityRaise.run
          (UnboxProd.runPar workers (tailAssocPar workers (CafHoist.runPar workers
            (Sink.runPar workers P))))))))))))))))

theorem runRaw_par_eq (workers : Nat) (A : CopyGate.Gate) (P : Fir.Program) :
    runRawPar workers A P = runRaw A P := by
  unfold runRawPar runRaw
  simp only [alphaRename_par_eq, untailBorrow_par_eq, wordToNatFuse_par_eq,
    preLoopAlias_par_eq, postUnboxFused_par_eq, CtorFold.run_par_eq,
    ProjHoist.projHoistProg_par_eq, specJpFold_par_eq,
    UnboxProd.run_par_eq, tailAssoc_par_eq, CafHoist.run_par_eq, Sink.run_par_eq]
  rfl

/-- Deterministic `workers`-way parallel `FirOpt.run`, provably identical to `run` (`run_par_eq`). -/
def runPar (workers : Nat) (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  plainLowerFirPar workers (runRawPar workers A P)

theorem run_par_eq (workers : Nat) (A : CopyGate.Gate) (P : Fir.Program) :
    runPar workers A P = run A P := by
  unfold runPar run
  rw [plainLowerFir_par_eq, runRaw_par_eq]

end IxCC.Own.Plain.FirOpt
