import Aiur.Mutable.Semantics

set_option backward.do.legacy false

/-! # Mutable Aiur Evaluator & Semantics Correctness (`Aiur.Mutable.EvalCorrectness`)

Main certified theorems:
1. `evalExprWith_sound`: executable evaluation implies `ExactEvalExpr` (and `EvalExpr`).
2. `exactEvalExpr_complete`: hint-free `ExactEvalExpr` implies `∃ fuel, evalExprWith ... = .ok ...`.
3. `evalFn_preserves_wellTyped`: well-typed programs preserve `MutHeap.WellFormed`,
   `MutRam.WellFormed`, monotone heap prefix `heap <+: heap'`, monotone RAM length
   `ram.length ≤ ram'.length`, RAM cell type invariance
   `∀ i < ram.length, (ram'[i]?).map MutValue.type = (ram[i]?).map MutValue.type`,
   and the declared return type.
4. `pure_preserves_ram`: any `EvalFn` call to a pure (`isMutable = false`) function in a
   typechecked program leaves `ram` identically unchanged (`ram' = ram`).
-/

namespace Aiur.Mutable

variable {F : Type} {program : MutProgram F} {hints : MutHintProvider F program.enums}

namespace MutEvaluation

theorem bind_ok {first : MutEvaluation F α} {next : α → MutEvaluation F β}
    {before after : MutStore F} {result : β} :
    (first >>= next) before = .ok (result, after) ↔
      ∃ value middle, first before = .ok (value, middle) ∧
        next value middle = .ok (result, after) := by
  cases executed : first before with
  | error _ => simp [StateT.bind, bind, Except.bind, executed]
  | ok output =>
      rcases output with ⟨value, middle⟩
      simp only [StateT.bind, bind, Except.bind, executed, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨value, middle, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h

@[simp] theorem pure_ok {value result : α} {before after : MutStore F} :
    (pure value : MutEvaluation F α) before = .ok (result, after) ↔
      value = result ∧ before = after := by
  simp [pure, StateT.pure, Except.pure]

theorem lift_ok {computation : Except MutEvalError α} {value : α} {before after : MutStore F} :
    (liftM computation : MutEvaluation F α) before = .ok (value, after) ↔
      computation = .ok value ∧ before = after := by
  cases computation with
  | error error =>
      change (Except.error error : Except MutEvalError _) = .ok (value, after) ↔ _
      simp
  | ok result =>
      change Except.ok (result, before) = (Except.ok (value, after) : Except MutEvalError _) ↔ _
      simp only [Except.ok.injEq, Prod.mk.injEq]

@[simp] theorem lift_apply (computation : Except MutEvalError α) (store : MutStore F) :
    (liftM computation : MutEvaluation F α) store = computation.map (fun value => (value, store)) := by
  cases computation <;> rfl

@[simp] theorem get_apply (store : MutStore F) :
    (get : MutEvaluation F (MutStore F)) store = .ok (store, store) := rfl

@[simp] theorem throw_apply (error : MutEvalError) (store : MutStore F) :
    (throw error : MutEvaluation F α) store = .error error := rfl

end MutEvaluation

/-! ### 1. Soundness of Executable Evaluator (`evalExprWith_sound`) -/

private theorem evalArgs_of_mapM_exact [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {fuel : Nat}
    (sound : ∀ expr before result after,
      evalExprWith program hints natDec locals fuel expr before = .ok (result, after) →
        ExactEvalExpr program locals expr before result after)
    {args : List (MutExpr F)} {values : List (MutSourceValue F)} {before after : MutStore F}
    (executed : args.mapM (evalExprWith program hints natDec locals fuel) before = .ok (values, after)) :
    ExactEvalArgs program locals args before values after := by
  induction args generalizing before values with
  | nil =>
      obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp executed
      exact .nil
  | cons head tail ih =>
      rw [List.mapM_cons] at executed
      obtain ⟨value, middle, headRun, rest⟩ := MutEvaluation.bind_ok.mp executed
      obtain ⟨results, last, tailRun, finished⟩ := MutEvaluation.bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp finished
      exact .cons (sound head before value middle headRun) (ih tailRun)

/-- Every successful run of the fueled evaluator `evalExprWith` has an exact-address
fuel-free big-step derivation `ExactEvalExpr`. -/
theorem evalExprWith_sound [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {fuel : Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (executed : evalExprWith program hints natDec locals fuel expr before = .ok (result, after)) :
    ExactEvalExpr program locals expr before result after := by
  induction fuel generalizing locals expr before result after with
  | zero => simp [evalExprWith] at executed
  | succ fuel ih =>
      cases expr with
      | literal value =>
          obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp executed
          exact .literal
      | var name =>
          cases found : locals.find? (·.1 == name) with
          | none => simp [evalExprWith, found, MutEvaluation.throw_apply] at executed
          | some binding =>
              rcases binding with ⟨key, value⟩
              have same : key = name := by simpa using List.find?_some found
              subst key
              simp only [evalExprWith, found] at executed
              obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp executed
              exact .var found
      | tuple items =>
          simp only [evalExprWith] at executed
          obtain ⟨values, middle, itemsRun, finished⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp finished
          exact .tuple (evalArgs_of_mapM_exact (fun _ _ _ _ h => ih h) itemsRun)
      | construct name ctor items =>
          simp only [evalExprWith] at executed
          obtain ⟨values, middle, itemsRun, finished⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp finished
          exact .construct (evalArgs_of_mapM_exact (fun _ _ _ _ h => ih h) itemsRun)
      | project value index =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, operation⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨projected, rfl⟩ := MutEvaluation.lift_ok.mp operation
          exact .project (ih operand) projected
      | letValue pattern value body =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, rest⟩ := MutEvaluation.bind_ok.mp executed
          cases matched : pattern.bindings input with
          | none => simp [matched] at rest
          | some bindings =>
              exact .letValue (ih operand) matched (ih (by simpa only [matched] using rest))
      | store value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, stored⟩ := MutEvaluation.bind_ok.mp executed
          rcases middle with ⟨midHeap, midRam⟩
          have same : (.ptr input.type midHeap.length, (midHeap ++ [input], midRam)) =
              (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, set, StateT.set,
              pure, StateT.pure, Except.pure, Except.bind] using stored
          cases same
          exact .store (ih operand)
      | load value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, loaded⟩ := MutEvaluation.bind_ok.mp executed
          rcases middle with ⟨midHeap, midRam⟩
          have lifted : (liftM (loadValue midHeap input) : MutEvaluation F _) (midHeap, midRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using loaded
          obtain ⟨loadOK, rfl⟩ := MutEvaluation.lift_ok.mp lifted
          exact .load (ih operand) loadOK
      | alloc value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, stored⟩ := MutEvaluation.bind_ok.mp executed
          rcases middle with ⟨midHeap, midRam⟩
          have same : (.mutPtr input.type midRam.length, (midHeap, midRam ++ [input])) =
              (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, set, StateT.set,
              pure, StateT.pure, Except.pure, Except.bind] using stored
          cases same
          exact .alloc (ih operand)
      | read value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, loaded⟩ := MutEvaluation.bind_ok.mp executed
          rcases middle with ⟨midHeap, midRam⟩
          have lifted : (liftM (readRam midRam input) : MutEvaluation F _) (midHeap, midRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using loaded
          obtain ⟨readOK, rfl⟩ := MutEvaluation.lift_ok.mp lifted
          exact .read (ih operand) readOK
      | write ptrExpr valExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨ptrVal, middle, ptrRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨val, last, valRun, rest⟩ := MutEvaluation.bind_ok.mp rest
          rcases last with ⟨lastHeap, lastRam⟩
          have rest' : (liftM (writeRam lastRam ptrVal val) >>= fun ram' =>
              set (lastHeap, ram') >>= fun _ =>
                (pure (.tuple []) : MutEvaluation F (MutSourceValue F))) (lastHeap, lastRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using rest
          obtain ⟨ram', st', writeLift, setRest⟩ := MutEvaluation.bind_ok.mp rest'
          obtain ⟨writeOK, rfl⟩ := MutEvaluation.lift_ok.mp writeLift
          have same : (.tuple [], (lastHeap, ram')) = (result, after) := by
            simpa [bind, StateT.bind, set, StateT.set, pure, StateT.pure, Except.pure,
              Except.bind] using setRest
          cases same
          exact .write (ih ptrRun) (ih valRun) writeOK
      | allocSlice initExpr lenExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨initVal, middle, initRun, rest1⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨lenVal, last, lenRun, rest2⟩ := MutEvaluation.bind_ok.mp rest1
          obtain ⟨n, st', decLift, rest3⟩ := MutEvaluation.bind_ok.mp rest2
          obtain ⟨decOK, rfl⟩ := MutEvaluation.lift_ok.mp decLift
          obtain ⟨rfl, hnBound⟩ := decodeFieldNat_ok decOK
          rcases last with ⟨midHeap, midRam⟩
          have same : (allocSliceRam midRam initVal n).1 = result ∧
              (midHeap, (allocSliceRam midRam initVal n).2) = after := by
            have h' : ((allocSliceRam midRam initVal n).1,
                (midHeap, (allocSliceRam midRam initVal n).2)) = (result, after) := by
              simpa [bind, StateT.bind, MutEvaluation.get_apply, set, StateT.set,
                pure, StateT.pure, Except.pure, Except.bind] using rest3
            exact Prod.mk.inj h'
          rw [allocSliceRam_eq] at same
          rcases same with ⟨rfl, rfl⟩
          exact .allocSlice (ih initRun) (ih lenRun) hnBound
      | sliceLen sliceExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨sliceVal, last, sliceRun, opRun⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨lenOK, rfl⟩ := MutEvaluation.lift_ok.mp opRun
          obtain ⟨target, base, len, rfl, rfl⟩ := sliceLenVal_ok.mp lenOK
          exact .sliceLen (ih sliceRun)
      | sliceRead sliceExpr idxExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨sliceVal, middle, sliceRun, rest1⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨idxVal, last, idxRun, rest2⟩ := MutEvaluation.bind_ok.mp rest1
          obtain ⟨idx, st', decLift, rest3⟩ := MutEvaluation.bind_ok.mp rest2
          obtain ⟨decOK, rfl⟩ := MutEvaluation.lift_ok.mp decLift
          obtain ⟨rfl, hidxBound⟩ := decodeFieldNat_ok decOK
          rcases last with ⟨lastHeap, lastRam⟩
          have lifted : (liftM (sliceReadRam lastRam sliceVal idx) : MutEvaluation F _) (lastHeap, lastRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using rest3
          obtain ⟨readOK, rfl⟩ := MutEvaluation.lift_ok.mp lifted
          obtain ⟨target, base, len, rfl, hIn, hGet, hTy⟩ := sliceReadRam_ok.mp readOK
          exact .sliceRead (ih sliceRun) (ih idxRun) hidxBound hIn hGet hTy
      | sliceWrite sliceExpr idxExpr valExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨sliceVal, mid1, sliceRun, rest1⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨idxVal, mid2, idxRun, rest2⟩ := MutEvaluation.bind_ok.mp rest1
          obtain ⟨val, last, valRun, rest3⟩ := MutEvaluation.bind_ok.mp rest2
          obtain ⟨idx, st', decLift, rest4⟩ := MutEvaluation.bind_ok.mp rest3
          obtain ⟨decOK, rfl⟩ := MutEvaluation.lift_ok.mp decLift
          obtain ⟨rfl, hidxBound⟩ := decodeFieldNat_ok decOK
          rcases last with ⟨lastHeap, lastRam⟩
          have rest' : (liftM (sliceWriteRam lastRam sliceVal idx val) >>= fun ram' =>
              set (lastHeap, ram') >>= fun _ =>
                (pure (.tuple []) : MutEvaluation F (MutSourceValue F))) (lastHeap, lastRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using rest4
          obtain ⟨ram', st'', writeLift, setRest⟩ := MutEvaluation.bind_ok.mp rest'
          obtain ⟨writeOK, rfl⟩ := MutEvaluation.lift_ok.mp writeLift
          obtain ⟨target, base, len, existing, rfl, hIn, hCell, hExTy, hValTy, rfl⟩ :=
            sliceWriteRam_ok.mp writeOK
          have same : (.tuple [], (lastHeap, lastRam.set (base + idx) val)) = (result, after) := by
            simpa [bind, StateT.bind, set, StateT.set, pure, StateT.pure, Except.pure,
              Except.bind] using setRest
          cases same
          exact .sliceWrite (ih sliceRun) (ih idxRun) (ih valRun) hidxBound hIn hCell hExTy hValTy
      | sliceSub sliceExpr startExpr lenExpr =>
          simp only [evalExprWith] at executed
          obtain ⟨sliceVal, mid1, sliceRun, rest1⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨startVal, mid2, startRun, rest2⟩ := MutEvaluation.bind_ok.mp rest1
          obtain ⟨lenVal, last, lenRun, rest3⟩ := MutEvaluation.bind_ok.mp rest2
          obtain ⟨startIdx, st1, startDecLift, rest4⟩ := MutEvaluation.bind_ok.mp rest3
          obtain ⟨startDecOK, rfl⟩ := MutEvaluation.lift_ok.mp startDecLift
          obtain ⟨rfl, hStartBound⟩ := decodeFieldNat_ok startDecOK
          obtain ⟨newLen, st2, lenDecLift, opRun⟩ := MutEvaluation.bind_ok.mp rest4
          obtain ⟨lenDecOK, rfl⟩ := MutEvaluation.lift_ok.mp lenDecLift
          obtain ⟨rfl, hLenBound⟩ := decodeFieldNat_ok lenDecOK
          obtain ⟨subOK, rfl⟩ := MutEvaluation.lift_ok.mp opRun
          obtain ⟨target, base, len, rfl, hIn, rfl⟩ := sliceSubVal_ok.mp subOK
          exact .sliceSub (ih sliceRun) (ih startRun) (ih lenRun) hStartBound hLenBound hIn
      | hint type key channel =>
          simp only [evalExprWith] at executed
          obtain ⟨_, _, keyRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨value, _, supplied, finished⟩ := MutEvaluation.bind_ok.mp rest
          obtain ⟨_, rfl⟩ := MutEvaluation.lift_ok.mp supplied
          obtain ⟨rfl, rfl⟩ := MutEvaluation.pure_ok.mp finished
          exact .hint (ih keyRun) value.property
      | neg value =>
          simp only [evalExprWith] at executed
          obtain ⟨_, _, operand, operation⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨negated, rfl⟩ := MutEvaluation.lift_ok.mp operation
          exact .neg (ih operand) negated
      | binary op left right =>
          simp only [evalExprWith] at executed
          obtain ⟨_, _, leftRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨_, _, rightRun, operation⟩ := MutEvaluation.bind_ok.mp rest
          obtain ⟨operationOK, rfl⟩ := MutEvaluation.lift_ok.mp operation
          exact .binary (ih leftRun) (ih rightRun) operationOK
      | assertEq assertion left right =>
          simp only [evalExprWith] at executed
          obtain ⟨_, _, leftRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨_, _, rightRun, operation⟩ := MutEvaluation.bind_ok.mp rest
          obtain ⟨operationOK, rfl⟩ := MutEvaluation.lift_ok.mp operation
          exact .assertEq (ih leftRun) (ih rightRun) operationOK
      | ptrEq left right =>
          simp only [evalExprWith] at executed
          obtain ⟨lv, _, leftRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨rv, last, rightRun, operation⟩ := MutEvaluation.bind_ok.mp rest
          rcases last with ⟨lastHeap, lastRam⟩
          have lifted : (liftM (evalPtrEq lastHeap lv rv) : MutEvaluation F _) (lastHeap, lastRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using operation
          obtain ⟨opOK, rfl⟩ := MutEvaluation.lift_ok.mp lifted
          obtain ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := evalPtrEq_ok.mp opOK
          exact .ptrEq (ih leftRun) (ih rightRun) h1 h2
      | mutPtrEq left right =>
          simp only [evalExprWith] at executed
          obtain ⟨lv, _, leftRun, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨rv, last, rightRun, operation⟩ := MutEvaluation.bind_ok.mp rest
          rcases last with ⟨lastHeap, lastRam⟩
          have lifted : (liftM (evalMutPtrEq lastRam lv rv) : MutEvaluation F _) (lastHeap, lastRam) =
              .ok (result, after) := by
            simpa [bind, StateT.bind, MutEvaluation.get_apply, Except.bind] using operation
          obtain ⟨opOK, rfl⟩ := MutEvaluation.lift_ok.mp lifted
          obtain ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := evalMutPtrEq_ok.mp opOK
          exact .mutPtrEq (ih leftRun) (ih rightRun) h1 h2
      | call name args =>
          simp only [evalExprWith] at executed
          obtain ⟨values, _, arguments, rest⟩ := MutEvaluation.bind_ok.mp executed
          obtain ⟨⟨bindings, body⟩, _, prepared, called⟩ := MutEvaluation.bind_ok.mp rest
          obtain ⟨prepareOK, rfl⟩ := MutEvaluation.lift_ok.mp prepared
          exact .call (evalArgs_of_mapM_exact (fun _ _ _ _ h => ih h) arguments)
            (.intro prepareOK (ih called))
      | matchValue scrutinee arms =>
          simp only [evalExprWith] at executed
          obtain ⟨input, _, operand, rest⟩ := MutEvaluation.bind_ok.mp executed
          cases selected : selectArm input arms with
          | none => simp [selected] at rest
          | some binding =>
              rcases binding with ⟨bindings, body⟩
              exact .matchValue (ih operand) selected (ih (by simpa only [selected] using rest))

/-- Every successful run of `evalExprWith` implies general big-step `EvalExpr`. -/
theorem evalExprWith_sound_eval [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {fuel : Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (executed : evalExprWith program hints natDec locals fuel expr before = .ok (result, after)) :
    EvalExpr program locals expr before result after :=
  (evalExprWith_sound executed).toEvalExpr

/-! ### 2. Completeness of Exact Big-Step Evaluation (`exactEvalExpr_complete`) -/

theorem ExactEvalExpr.eventually_runs [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} (hNat : natDec.Complete)
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {result : MutSourceValue F}
    {before after : MutStore F}
    (evaluates : ExactEvalExpr program locals expr before result after)
    (safe : program.noHints = true) :
    expr.noHints = true →
    ∃ minimum, ∀ fuel, minimum ≤ fuel →
      evalExprWith program hints natDec locals fuel expr before = .ok (result, after) := by
  induction evaluates using ExactEvalExpr.rec
    (motive_2 := fun locals exprs before values after _ =>
      (∀ expr ∈ exprs, expr.noHints = true) →
        ∃ minimum, ∀ fuel, minimum ≤ fuel →
          exprs.mapM (evalExprWith program hints natDec locals fuel) before = .ok (values, after))
    (motive_3 := fun name args before result after _ =>
      ∃ minimum, ∀ fuel, minimum ≤ fuel → ∃ locals expr,
        prepareCall program name args = .ok (locals, expr) ∧
          evalExprWith program hints natDec locals fuel expr before = .ok (result, after)) with
  | literal =>
      intro _
      refine ⟨1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel => rfl
  | var found =>
      intro _
      refine ⟨1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel => simp [evalExprWith, found, pure, StateT.pure, Except.pure]
  | tuple _ ih | construct _ ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), bind, StateT.bind,
            pure, StateT.pure, Except.bind, Except.pure]
  | project _ projected ih | neg _ projected ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), projected, bind, StateT.bind,
            Except.bind, MutEvaluation.lift_apply, Except.map]
  | store _ ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), bind, StateT.bind, Except.bind,
            MutEvaluation.get_apply, set, StateT.set, pure, StateT.pure, Except.pure]
  | load _ loaded ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), loaded, bind, StateT.bind,
            Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply, Except.map]
  | alloc _ ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), bind, StateT.bind, Except.bind,
            MutEvaluation.get_apply, set, StateT.set, pure, StateT.pure, Except.pure]
  | read _ loaded ih =>
      intro exprSafe
      obtain ⟨minimum, runs⟩ := ih (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨minimum + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, runs fuel (by omega), loaded, bind, StateT.bind,
            Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply, Except.map]
  | write _ _ written ptrIH valIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨pMin, pRuns⟩ := ptrIH exprSafe.1
      obtain ⟨vMin, vRuns⟩ := valIH exprSafe.2
      refine ⟨max pMin vMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, pRuns fuel (by omega), vRuns fuel (by omega), written,
            bind, StateT.bind, Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply,
            Except.map, set, StateT.set, pure, StateT.pure, Except.pure]
  | allocSlice _ _ hLen initIH lenIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨iMin, iRuns⟩ := initIH exprSafe.1
      obtain ⟨lMin, lRuns⟩ := lenIH exprSafe.2
      have hDec := decodeFieldNat_of_complete hNat hLen
      refine ⟨max iMin lMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, iRuns fuel (by omega), lRuns fuel (by omega), hDec,
            allocSliceRam_eq, bind, StateT.bind, Except.bind, MutEvaluation.get_apply,
            MutEvaluation.lift_apply, Except.map, set, StateT.set, pure, StateT.pure, Except.pure]
  | sliceLen _ sliceIH =>
      intro exprSafe
      obtain ⟨sMin, sRuns⟩ := sliceIH (by simpa [MutExpr.noHints] using exprSafe)
      refine ⟨sMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, sRuns fuel (by omega), sliceLenVal, bind, StateT.bind,
            Except.bind, MutEvaluation.lift_apply, Except.map]
  | @sliceRead _ _ _ _ _ _ _ target base len idx _ _ hIdxB hIn hLoaded hTyped sliceIH idxIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨sMin, sRuns⟩ := sliceIH exprSafe.1
      obtain ⟨iMin, iRuns⟩ := idxIH exprSafe.2
      have hDec := decodeFieldNat_of_complete hNat hIdxB
      have hRead : sliceReadRam _ (.mutSlice target base len) idx = .ok _ :=
        sliceReadRam_ok.mpr ⟨target, base, len, rfl, hIn, hLoaded, hTyped⟩
      refine ⟨max sMin iMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, sRuns fuel (by omega), iRuns fuel (by omega), hDec, hRead,
            bind, StateT.bind, Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply,
            Except.map]
  | @sliceWrite _ _ _ _ _ _ _ _ _ target base len idx existing _ _ _ hIdxB hIn hCell hExTy hValTy sliceIH idxIH valIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨sMin, sRuns⟩ := sliceIH exprSafe.1.1
      obtain ⟨iMin, iRuns⟩ := idxIH exprSafe.1.2
      obtain ⟨vMin, vRuns⟩ := valIH exprSafe.2
      have hDec := decodeFieldNat_of_complete hNat hIdxB
      have hWrite : sliceWriteRam _ (.mutSlice target base len) idx _ = .ok _ :=
        sliceWriteRam_ok.mpr ⟨target, base, len, existing, rfl, hIn, hCell, hExTy, hValTy, rfl⟩
      refine ⟨max (max sMin iMin) vMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, sRuns fuel (by omega), iRuns fuel (by omega), vRuns fuel (by omega),
            hDec, hWrite, bind, StateT.bind, Except.bind, MutEvaluation.get_apply,
            MutEvaluation.lift_apply, Except.map, set, StateT.set, pure, StateT.pure, Except.pure]
  | @sliceSub _ _ _ _ _ _ _ _ target base len start newLen _ _ _ hSB hLB hIn sliceIH startIH lenIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨sMin, sRuns⟩ := sliceIH exprSafe.1.1
      obtain ⟨stMin, stRuns⟩ := startIH exprSafe.1.2
      obtain ⟨lMin, lRuns⟩ := lenIH exprSafe.2
      have hStartDec := decodeFieldNat_of_complete hNat hSB
      have hLenDec := decodeFieldNat_of_complete hNat hLB
      have hSub : sliceSubVal (F := F) (.mutSlice target base len) start newLen =
          .ok (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) :=
        sliceSubVal_ok.mpr ⟨target, base, len, rfl, hIn, rfl⟩
      refine ⟨max (max sMin stMin) lMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, sRuns fuel (by omega), stRuns fuel (by omega), lRuns fuel (by omega),
            hStartDec, hLenDec, hSub, bind, StateT.bind, Except.bind, MutEvaluation.lift_apply,
            Except.map]
  | hint => intro impossible; simp [MutExpr.noHints] at impossible
  | binary _ _ computed leftIH rightIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨lMin, lRuns⟩ := leftIH exprSafe.1
      obtain ⟨rMin, rRuns⟩ := rightIH exprSafe.2
      refine ⟨max lMin rMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, lRuns fuel (by omega), rRuns fuel (by omega), computed,
            bind, StateT.bind, Except.bind, MutEvaluation.lift_apply, Except.map]
  | assertEq _ _ equal leftIH rightIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨lMin, lRuns⟩ := leftIH exprSafe.1
      obtain ⟨rMin, rRuns⟩ := rightIH exprSafe.2
      refine ⟨max lMin rMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, lRuns fuel (by omega), rRuns fuel (by omega), equal,
            bind, StateT.bind, Except.bind, MutEvaluation.lift_apply, Except.map]
  | @ptrEq _ _ _ _ _ _ target a₁ a₂ _ _ h1 h2 leftIH rightIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨lMin, lRuns⟩ := leftIH exprSafe.1
      obtain ⟨rMin, rRuns⟩ := rightIH exprSafe.2
      have hop : evalPtrEq (F := F) _ (.ptr target a₁) (.ptr target a₂) =
          .ok (.field (if a₁ = a₂ then 1 else 0)) :=
        evalPtrEq_ok.mpr ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩
      refine ⟨max lMin rMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, lRuns fuel (by omega), rRuns fuel (by omega), hop,
            bind, StateT.bind, Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply,
            Except.map]
  | @mutPtrEq _ _ _ _ _ _ target a₁ a₂ _ _ h1 h2 leftIH rightIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨lMin, lRuns⟩ := leftIH exprSafe.1
      obtain ⟨rMin, rRuns⟩ := rightIH exprSafe.2
      have hop : evalMutPtrEq (F := F) _ (.mutPtr target a₁) (.mutPtr target a₂) =
          .ok (.field (if a₁ = a₂ then 1 else 0)) :=
        evalMutPtrEq_ok.mpr ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩
      refine ⟨max lMin rMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [evalExprWith, lRuns fuel (by omega), rRuns fuel (by omega), hop,
            bind, StateT.bind, Except.bind, MutEvaluation.get_apply, MutEvaluation.lift_apply,
            Except.map]
  | letValue _ matched _ valueIH bodyIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨vMin, vRuns⟩ := valueIH exprSafe.1
      obtain ⟨bMin, bRuns⟩ := bodyIH exprSafe.2
      refine ⟨max vMin bMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simpa [evalExprWith, vRuns fuel (by omega), matched, bind, StateT.bind, Except.bind]
            using bRuns fuel (by omega)
  | matchValue _ selected _ valueIH bodyIH =>
      intro exprSafe
      simp only [MutExpr.noHints, Bool.and_eq_true] at exprSafe
      obtain ⟨vMin, vRuns⟩ := valueIH exprSafe.1
      obtain ⟨bMin, bRuns⟩ := bodyIH (selectArm_noHints (by simpa using exprSafe.2) selected)
      refine ⟨max vMin bMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          simpa [evalExprWith, vRuns fuel (by omega), selected, bind, StateT.bind, Except.bind]
            using bRuns fuel (by omega)
  | call _ _ argsIH callIH =>
      intro exprSafe
      obtain ⟨aMin, aRuns⟩ := argsIH (by simpa [MutExpr.noHints] using exprSafe)
      obtain ⟨cMin, cRuns⟩ := callIH
      refine ⟨max aMin cMin + 1, fun fuel enough => ?_⟩
      cases fuel with
      | zero => omega
      | succ fuel =>
          obtain ⟨locals, expr, prepared, bodyRun⟩ := cRuns fuel (by omega)
          simpa [evalExprWith, aRuns fuel (by omega), prepared, bind, StateT.bind, Except.bind,
            MutEvaluation.lift_apply, Except.map] using bodyRun
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons _ _ headIH tailIH =>
      rename_i exprSafe
      obtain ⟨hMin, hRuns⟩ := headIH (exprSafe _ (by simp))
      obtain ⟨tMin, tRuns⟩ := tailIH (fun e h => exprSafe e (by simp [h]))
      refine ⟨max hMin tMin, fun fuel enough => ?_⟩
      simp [List.mapM_cons, hRuns fuel (by omega), tRuns fuel (by omega),
        bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  | intro prepared _ bodyIH =>
      obtain ⟨minimum, runs⟩ := bodyIH (prepareCall_noHints safe prepared)
      exact ⟨minimum, fun fuel enough => ⟨_, _, prepared, runs fuel enough⟩⟩

/-- Completeness: any hint-free `ExactEvalExpr` derivation executes to the same
result and store `(heap, ram)` in `evalExprWith` for some finite fuel,
given a `natDec` complete below `sliceBound`. -/
theorem exactEvalExpr_complete [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} (hNat : natDec.Complete)
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {result : MutSourceValue F}
    {before after : MutStore F}
    (evaluates : ExactEvalExpr program locals expr before result after)
    (safe : program.noHints = true) (exprSafe : expr.noHints = true) :
    ∃ fuel, evalExprWith program hints natDec locals fuel expr before = .ok (result, after) := by
  obtain ⟨minimum, runs⟩ := evaluates.eventually_runs (hints := hints) hNat safe exprSafe
  exact ⟨minimum, runs minimum (Nat.le_refl _)⟩

theorem run_eq_ok_iff [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F}
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {result : MutSourceValue F} {store : MutStore F} :
    run program name args fuel hints natDec = .ok (result, store) ↔
      typecheck program = .ok () ∧ checkEntry program name = .ok () ∧ ∃ locals expr,
        prepareCall program name args = .ok (locals, expr) ∧
        evalExprWith program hints natDec locals fuel expr ([], []) = .ok (result, store) := by
  cases checked : typecheck program with
  | error _ => simp [run, checked, bind, Except.bind]
  | ok finished =>
      cases finished
      cases entry : checkEntry program name with
      | error _ => simp [run, checked, entry, bind, Except.bind]
      | ok finished =>
          cases finished
          cases prepared : prepareCall program name args with
          | error _ => simp [run, checked, entry, prepared, bind, Except.bind]
          | ok binding =>
              rcases binding with ⟨locals, expr⟩
              simp only [run, checked, entry, prepared, bind, Except.bind,
                Except.ok.injEq, Prod.mk.injEq, true_and]
              constructor
              · intro executed; exact ⟨locals, expr, ⟨rfl, rfl⟩, executed⟩
              · rintro ⟨_, _, ⟨rfl, rfl⟩, executed⟩; exact executed

theorem eval_eq_ok_iff [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F}
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat} {result : MutSourceValue F} :
    eval program name args fuel hints natDec = .ok result ↔
      ∃ store, run program name args fuel hints natDec = .ok (result, store) := by
  cases executed : run program name args fuel hints natDec with
  | error _ => simp [eval, executed, Except.map]
  | ok pair => cases pair; simp [eval, executed, Except.map]

/-- Successful `run` implies `typecheck`, `checkEntry`, and `ExactEvalFn` (and `EvalCall`). -/
theorem run_sound [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F}
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat}
    {result : MutSourceValue F} {store : MutStore F}
    (executed : run program name args fuel hints natDec = .ok (result, store)) :
    typecheck program = .ok () ∧ checkEntry program name = .ok () ∧
      ExactEvalFn program name args ([], []) result store := by
  obtain ⟨htc, hentry, _, _, hprep, hbody⟩ := run_eq_ok_iff.mp executed
  exact ⟨htc, hentry, .intro hprep (evalExprWith_sound hbody)⟩

theorem eval_sound [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F}
    {name : String} {args : List (MutSourceValue F)} {fuel : Nat} {result : MutSourceValue F}
    (executed : eval program name args fuel hints natDec = .ok result) :
    EvalCall program name args result := by
  obtain ⟨store, hrun⟩ := eval_eq_ok_iff.mp executed
  obtain ⟨_, hentry, hexact⟩ := run_sound hrun
  exact ⟨hentry, store, hexact.toEvalFn⟩

theorem exactEvalFn_complete [Field F] [DecidableEq F]
    {natDec : MutNatDecoder F} (hNat : natDec.Complete)
    (checked : typecheck program = .ok ())
    {name : String} (entry : checkEntry program name = .ok ())
    {args : List (MutSourceValue F)} {result : MutSourceValue F} {store : MutStore F}
    (evaluates : ExactEvalFn program name args ([], []) result store)
    (safe : program.noHints = true) :
    ∃ fuel, run program name args fuel hints natDec = .ok (result, store) := by
  cases evaluates with
  | intro prepared body =>
      obtain ⟨fuel, hrun⟩ := exactEvalExpr_complete (hints := hints) hNat body safe
        (prepareCall_noHints safe prepared)
      exact ⟨fuel, run_eq_ok_iff.mpr ⟨checked, entry, _, _, prepared, hrun⟩⟩

/-! ### 3. Type & Store Invariant Preservation (`evalFn_preserves_wellTyped`) -/

mutual
  private theorem evalExpr_constant_toExpr [Field F] [DecidableEq F]
      {locals : MutEnvironment F Nat} {c : MutConstant F} {before after : MutStore F}
      {result : MutSourceValue F}
      (h : EvalExpr program locals c.toExpr before result after) :
      result = c.toValue ∧ after = before := by
    cases c with
    | field x =>
        simp only [MutConstant.toExpr] at h
        cases h
        exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
    | ptr _ a => exact Empty.elim a
    | mutPtr _ a => exact Empty.elim a
    | mutSlice _ b _ => exact Empty.elim b
    | tuple items =>
        simp only [MutConstant.toExpr] at h
        cases h with
        | tuple hargs =>
            obtain ⟨rfl, rfl⟩ := evalArgs_constants_toExpr hargs
            exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
    | construct name ctor args =>
        simp only [MutConstant.toExpr] at h
        cases h with
        | construct hargs =>
            obtain ⟨rfl, rfl⟩ := evalArgs_constants_toExpr hargs
            exact ⟨by simp [MutConstant.toValue, MutValue.mapAddress], rfl⟩
  termination_by sizeOf c

  private theorem evalArgs_constants_toExpr [Field F] [DecidableEq F]
      {locals : MutEnvironment F Nat} {cs : List (MutConstant F)} {before after : MutStore F}
      {values : List (MutSourceValue F)}
      (h : EvalArgs program locals (cs.map MutConstant.toExpr) before values after) :
      values = cs.map MutConstant.toValue ∧ after = before := by
    cases cs with
    | nil =>
        cases h
        exact ⟨rfl, rfl⟩
    | cons c cs =>
        cases h with
        | cons hhead htail =>
            obtain ⟨rfl, rfl⟩ := evalExpr_constant_toExpr hhead
            obtain ⟨rfl, rfl⟩ := evalArgs_constants_toExpr htail
            exact ⟨rfl, rfl⟩
  termination_by sizeOf cs
end

/-- Combined store-evolution invariant preserved by every well-typed evaluation step:
both `heap` and `ram` remain well-formed, `heap` grows monotonically (`heap <+: heap'`),
and `ram` satisfies `MutRam.TypePreserving ram ram'`. -/
def StorePreserved (decls : MutDeclarations) (before after : MutStore F) : Prop :=
  after.1.WellFormed decls ∧
  after.2.WellFormed decls ∧
  before.1 <+: after.1 ∧
  MutRam.TypePreserving before.2 after.2

private theorem StorePreserved.refl {decls : MutDeclarations} {store : MutStore F}
    (h1 : store.1.WellFormed decls) (h2 : store.2.WellFormed decls) :
    StorePreserved decls store store :=
  ⟨h1, h2, List.prefix_refl _, MutRam.TypePreserving.refl _⟩

private theorem StorePreserved.trans {decls : MutDeclarations} {s₁ s₂ s₃ : MutStore F}
    (h₁₂ : StorePreserved decls s₁ s₂) (h₂₃ : StorePreserved decls s₂ s₃) :
    StorePreserved decls s₁ s₃ :=
  ⟨h₂₃.1, h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.trans h₂₃.2.2.2⟩

/-- Mutual typing and store-preservation induction over `EvalExpr` / `EvalArgs` / `EvalFn`. -/
theorem evalExpr_preserves_wellTyped [Field F] [DecidableEq F]
    (checked : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (evaluated : EvalExpr program locals expr before result after) :
    locals.WellFormed program.enums →
    before.1.WellFormed program.enums →
    before.2.WellFormed program.enums →
    ∀ caller allowMut type,
      inferType program caller allowMut (environmentTypes locals) expr = .ok type →
      result.type = type ∧ result.wellFormed program.enums = true ∧
        StorePreserved program.enums before after := by
  induction evaluated using EvalExpr.rec
    (motive_2 := fun locals exprs before values after _ =>
      locals.WellFormed program.enums →
      before.1.WellFormed program.enums →
      before.2.WellFormed program.enums →
      ∀ caller allowMut types,
        inferTypes program caller allowMut (environmentTypes locals) exprs = .ok types →
        values.map MutValue.type = types ∧
          (∀ v ∈ values, v.wellFormed program.enums = true) ∧
          StorePreserved program.enums before after)
    (motive_3 := fun name args before result after _ =>
      before.1.WellFormed program.enums →
      before.2.WellFormed program.enums →
      ∀ sig, program.findSignature? name = some sig →
        result.type = sig.result ∧ result.wellFormed program.enums = true ∧
          StorePreserved program.enums before after) with
  | literal =>
      intro _ hH hR caller allowMut type hty
      refine ⟨?_, by simp, StorePreserved.refl hH hR⟩
      simpa [inferType, MutValue.type, pure, Except.pure] using hty
  | var lookup =>
      intro hL hH hR caller allowMut type hty
      refine ⟨?_, hL _ (List.mem_of_find?_eq_some lookup), StorePreserved.refl hH hR⟩
      simpa [inferType, environmentTypes, List.find?_map, Function.comp_def, lookup,
        pure, Except.pure] using hty
  | tuple _ ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨types, itemsRun, finished⟩ := Aiur.except_bind_ok.mp hty
      obtain rfl := Aiur.except_pure_ok.mp finished
      obtain ⟨shape, valuesFormed, hStore⟩ := ih hL hH hR caller allowMut types itemsRun
      exact ⟨by simp [MutValue.type, shape], (MutValue.wellFormed_tuple _ _).mpr valuesFormed, hStore⟩
  | @construct locals exprs before values after name ctor _ ih =>
      intro hL hH hR caller allowMut type hty
      cases found : program.enums.findConstructor? name ctor with
      | none => simp [inferType, found] at hty
      | some definition =>
          simp only [inferType, found] at hty
          split at hty
          · simp [bind, Except.bind] at hty
          · rename_i arity
            obtain ⟨types, argsRun, rest⟩ := Aiur.except_bind_ok.mp hty
            obtain ⟨finished, typesRun, rest⟩ := Aiur.except_bind_ok.mp rest
            cases finished
            obtain rfl := Aiur.except_pure_ok.mp rest
            obtain ⟨shape, valuesFormed, hStore⟩ := ih hL hH hR caller allowMut types argsRun
            have length : definition.fields.length = types.length := by
              have len := inferTypes_length argsRun
              have arity : exprs.length = definition.fields.length := by simpa using arity
              omega
            have combined := congrArg (fun r : Except MutCheckError PUnit => r >>= fun _ =>
              (pure () : Except MutCheckError Unit)) typesRun
            have typesEq := requireTypes_ok (caller := caller) length
              (by simpa only [bind, Except.bind, pure, Except.pure] using combined)
            refine ⟨by simp [MutValue.type], (MutValue.wellFormed_construct _ _ _ _).mpr ?_, hStore⟩
            exact ⟨definition, found, shape.trans typesEq.symm, valuesFormed⟩
  | @project locals expr before input after index result _ projected ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨inputType, inputRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨inputShape, inputFormed, hStore⟩ := ih hL hH hR caller allowMut inputType inputRun
      cases input with
      | field | ptr | mutPtr | mutSlice | construct => cases projected
      | tuple values =>
          simp only [MutValue.type] at inputShape
          subst inputType
          cases found : (values.map MutValue.type)[index]? with
          | none => simp [found] at rest
          | some itemType =>
              simp only [found, Aiur.except_pure_ok] at rest
              subst type
              cases source : values[index]? with
              | none => simp [projectValue, source] at projected
              | some value =>
                  simp [projectValue, source, pure, Except.pure] at projected
                  subst result
                  refine ⟨?_, (MutValue.wellFormed_tuple _ _).mp inputFormed _
                    (List.mem_of_getElem? source), hStore⟩
                  simpa [List.getElem?_map, source] using found
  | letValue _ matched _ valueIH bodyIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨valueType, valueRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨bindingTypes, patternRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨shape, inputFormed, hStore1⟩ := valueIH hL hH hR caller allowMut valueType valueRun
      have bindings := patternTypes_bindings (caller := caller)
        (by rw [shape]; exact checkPattern_types patternRun) inputFormed matched
      obtain ⟨resType, resFormed, hStore2⟩ := bodyIH
        (MutEnvironment.wellFormed_append.mpr
          ⟨MutPattern.bindings_wellFormed inputFormed matched, hL⟩)
        hStore1.1 hStore1.2.1 caller allowMut type
        (by simpa only [environmentTypes_append, bindings] using rest)
      exact ⟨resType, resFormed, hStore1.trans hStore2⟩
  | store _ ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨inputType, inputRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨shape, inputFormed, hStore⟩ := ih hL hH hR caller allowMut inputType inputRun
      refine ⟨by simp [MutValue.type, shape], by simp, ?_⟩
      refine ⟨MutHeap.wellFormed_append_singleton hStore.1 inputFormed, hStore.2.1, ?_, hStore.2.2.2⟩
      exact hStore.2.2.1.trans (List.prefix_append _ _)
  | load _ loaded ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨inputType, inputRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨inputShape, _, hStore⟩ := ih hL hH hR caller allowMut inputType inputRun
      obtain ⟨target, addr, rfl, hget, hresTy⟩ := loadValue_ok loaded
      simp only [MutValue.type] at inputShape
      subst inputType
      obtain rfl := Aiur.except_pure_ok.mp rest
      exact ⟨hresTy, hStore.1 _ (List.mem_of_getElem? hget), hStore⟩
  | alloc _ ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨inputType, inputRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain rfl := Aiur.except_pure_ok.mp rest
        obtain ⟨shape, inputFormed, hStore⟩ := ih hL hH hR caller allowMut inputType inputRun
        refine ⟨by simp [MutValue.type, shape], by simp, ?_⟩
        refine ⟨hStore.1, MutRam.wellFormed_append_singleton hStore.2.1 inputFormed, hStore.2.2.1, ?_⟩
        exact hStore.2.2.2.trans (MutRam.TypePreserving.append_singleton _ _)
  | read _ loaded ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨inputType, inputRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain ⟨inputShape, _, hStore⟩ := ih hL hH hR caller allowMut inputType inputRun
        obtain ⟨target, addr, rfl, hget, hresTy⟩ := readRam_ok loaded
        simp only [MutValue.type] at inputShape
        subst inputType
        obtain rfl := Aiur.except_pure_ok.mp rest
        exact ⟨hresTy, hStore.2.1 _ (List.mem_of_getElem? hget), hStore⟩
  | write _ _ written ptrIH valIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨ptrTy, ptrRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain ⟨ptrShape, _, hStore1⟩ := ptrIH hL hH hR caller allowMut ptrTy ptrRun
        obtain ⟨target, addr, existing, rfl, hget, hexTy, hvalTy, rfl⟩ := writeRam_ok written
        simp only [MutValue.type] at ptrShape
        subst ptrTy
        obtain ⟨valTy, valRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain rfl := Aiur.except_pure_ok.mp rest
        obtain ⟨_, valFormed, hStore2⟩ := valIH hL hStore1.1 hStore1.2.1 caller allowMut valTy valRun
        have hStore12 := hStore1.trans hStore2
        refine ⟨by simp [MutValue.type], by simp, ?_⟩
        refine ⟨hStore12.1, MutRam.wellFormed_set hStore12.2.1 valFormed, hStore12.2.2.1, ?_⟩
        exact hStore12.2.2.2.trans
          (MutRam.TypePreserving.set_same_type hget (hvalTy.trans hexTy.symm))
  | allocSlice _ _ _ initIH lenIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨initTy, initRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain ⟨lenTy, lenRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain rfl := Aiur.except_pure_ok.mp rest
        obtain ⟨initShape, initFormed, hStore1⟩ := initIH hL hH hR caller allowMut initTy initRun
        obtain ⟨_, _, hStore2⟩ := lenIH hL hStore1.1 hStore1.2.1 caller allowMut lenTy lenRun
        have hStore12 := hStore1.trans hStore2
        refine ⟨by simp [MutValue.type, initShape], by simp, ?_⟩
        refine ⟨hStore12.1, MutRam.wellFormed_append_replicate hStore12.2.1 initFormed,
          hStore12.2.2.1, ?_⟩
        exact hStore12.2.2.2.trans (MutRam.TypePreserving.append_replicate _ _ _)
  | sliceLen _ sliceIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨sTy, sliceRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨sShape, _, hStore⟩ := sliceIH hL hH hR caller allowMut sTy sliceRun
      simp only [MutValue.type] at sShape
      subst sTy
      obtain rfl := Aiur.except_pure_ok.mp rest
      exact ⟨by simp [MutValue.type], by simp, hStore⟩
  | sliceRead _ _ _ _ loaded typed sliceIH idxIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨sTy, sliceRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain ⟨sShape, _, hStore1⟩ := sliceIH hL hH hR caller allowMut sTy sliceRun
        simp only [MutValue.type] at sShape
        subst sTy
        obtain ⟨idxTy, idxRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain rfl := Aiur.except_pure_ok.mp rest
        obtain ⟨_, _, hStore2⟩ := idxIH hL hStore1.1 hStore1.2.1 caller allowMut idxTy idxRun
        have hStore12 := hStore1.trans hStore2
        exact ⟨typed, hStore12.2.1 _ (List.mem_of_getElem? loaded), hStore12⟩
  | sliceWrite _ _ _ _ _ cell existingTyped valueTyped sliceIH idxIH valIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      split at hty
      · simp [bind, Except.bind] at hty
      · obtain ⟨sTy, sliceRun, rest⟩ := Aiur.except_bind_ok.mp hty
        obtain ⟨sShape, _, hStore1⟩ := sliceIH hL hH hR caller allowMut sTy sliceRun
        simp only [MutValue.type] at sShape
        subst sTy
        obtain ⟨idxTy, idxRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨valTy, valRun, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
        obtain rfl := Aiur.except_pure_ok.mp rest
        obtain ⟨_, _, hStore2⟩ := idxIH hL hStore1.1 hStore1.2.1 caller allowMut idxTy idxRun
        have hStore12 := hStore1.trans hStore2
        obtain ⟨_, valFormed, hStore3⟩ := valIH hL hStore12.1 hStore12.2.1 caller allowMut valTy valRun
        have hStore123 := hStore12.trans hStore3
        refine ⟨by simp [MutValue.type], by simp, ?_⟩
        refine ⟨hStore123.1, MutRam.wellFormed_set hStore123.2.1 valFormed, hStore123.2.2.1, ?_⟩
        exact hStore123.2.2.2.trans
          (MutRam.TypePreserving.set_same_type cell (valueTyped.trans existingTyped.symm))
  | sliceSub _ _ _ _ _ _ sliceIH startIH lenIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨sTy, sliceRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨sShape, _, hStore1⟩ := sliceIH hL hH hR caller allowMut sTy sliceRun
      simp only [MutValue.type] at sShape
      subst sTy
      obtain ⟨stTy, startRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨lTy, lenRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore2⟩ := startIH hL hStore1.1 hStore1.2.1 caller allowMut stTy startRun
      have hStore12 := hStore1.trans hStore2
      obtain ⟨_, _, hStore3⟩ := lenIH hL hStore12.1 hStore12.2.1 caller allowMut lTy lenRun
      exact ⟨by simp [MutValue.type], by simp, hStore12.trans hStore3⟩
  | hint _ typed ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨keyTy, keyRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨rfl, _⟩ := checkHintType_ok rest
      obtain ⟨_, _, hStore⟩ := ih hL hH hR caller allowMut keyTy keyRun
      simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at typed
      exact ⟨by simp [typed.1], by simp [typed.2], hStore⟩
  | @neg locals expr before input after result _ operation ih =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨inTy, inRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore⟩ := ih hL hH hR caller allowMut inTy inRun
      cases input with
      | field _ => cases operation; exact ⟨by simp [MutValue.type], by simp, hStore⟩
      | tuple | ptr | mutPtr | mutSlice | construct => cases operation
  | @binary locals lhs before x middle rhs y after op result _ _ operation leftIH rightIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨lTy, lRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨rTy, rRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore1⟩ := leftIH hL hH hR caller allowMut lTy lRun
      obtain ⟨_, _, hStore2⟩ := rightIH hL hStore1.1 hStore1.2.1 caller allowMut rTy rRun
      cases x with
      | tuple | ptr | mutPtr | mutSlice | construct => cases operation
      | field _ =>
          cases y with
          | tuple | ptr | mutPtr | mutSlice | construct => cases operation
          | field _ =>
              cases op <;> simp only [evalBinOp] at operation
              all_goals first
                | (split at operation <;> cases operation;
                    exact ⟨by simp [MutValue.type], by simp, hStore1.trans hStore2⟩)
                | (cases operation;
                    exact ⟨by simp [MutValue.type], by simp, hStore1.trans hStore2⟩)
  | @assertEq locals lhs before x middle rhs y after assertion result _ _ operation leftIH rightIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨lTy, lRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨rTy, rRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore1⟩ := leftIH hL hH hR caller allowMut lTy lRun
      obtain ⟨_, _, hStore2⟩ := rightIH hL hStore1.1 hStore1.2.1 caller allowMut rTy rRun
      have resultUnit := (evalAssertEq_ok.mp operation).2.2
      subst result
      exact ⟨by simp [MutValue.type], by simp, hStore1.trans hStore2⟩
  | ptrEq _ _ _ _ _ leftIH rightIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨lTy, lRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨lShape, _, hStore1⟩ := leftIH hL hH hR caller allowMut lTy lRun
      simp only [MutValue.type] at lShape
      subst lTy
      obtain ⟨rTy, rRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore2⟩ := rightIH hL hStore1.1 hStore1.2.1 caller allowMut rTy rRun
      exact ⟨by simp [MutValue.type], by simp, hStore1.trans hStore2⟩
  | mutPtrEq _ _ _ _ leftIH rightIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨lTy, lRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨lShape, _, hStore1⟩ := leftIH hL hH hR caller allowMut lTy lRun
      simp only [MutValue.type] at lShape
      subst lTy
      obtain ⟨rTy, rRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨_, _, hStore2⟩ := rightIH hL hStore1.1 hStore1.2.1 caller allowMut rTy rRun
      exact ⟨by simp [MutValue.type], by simp, hStore1.trans hStore2⟩
  | @call locals args before values middle name result after _ _ argsIH callIH =>
      intro hL hH hR caller allowMut type hty
      cases found : program.findSignature? name with
      | none => simp [inferType, found] at hty
      | some sig =>
          simp only [inferType, found] at hty
          split at hty
          · simp [bind, Except.bind] at hty
          · split at hty
            · simp [bind, Except.bind] at hty
            · obtain ⟨argTys, argsRun, rest⟩ := Aiur.except_bind_ok.mp hty
              obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp rest
              obtain rfl := Aiur.except_pure_ok.mp rest
              obtain ⟨_, _, hStore1⟩ := argsIH hL hH hR caller allowMut argTys argsRun
              obtain ⟨resTy, resFormed, hStore2⟩ :=
                callIH hStore1.1 hStore1.2.1 sig found
              exact ⟨resTy, resFormed, hStore1.trans hStore2⟩
  | @matchValue locals expr before input middle arms bindings body result after _ selected _ valueIH bodyIH =>
      intro hL hH hR caller allowMut type hty
      simp only [inferType] at hty
      obtain ⟨inTy, inRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨shape, inputFormed, hStore1⟩ := valueIH hL hH hR caller allowMut inTy inRun
      cases arms with
      | nil => simp [selectArm] at selected
      | cons arm arms =>
          rcases arm with ⟨pattern, branch⟩
          obtain ⟨bindingTypes, patternRun, rest⟩ := Aiur.except_bind_ok.mp rest
          obtain ⟨branchType, branchRun, rest⟩ := Aiur.except_bind_ok.mp rest
          obtain ⟨finished, armsRun, rest⟩ := Aiur.except_bind_ok.mp rest
          cases finished
          obtain rfl := Aiur.except_pure_ok.mp rest
          have allChecked : checkArms program caller allowMut (environmentTypes locals) input.type
              branchType ((pattern, branch) :: arms) = .ok () := by
            rw [shape]
            simp [checkArms, patternRun, branchRun, requireType, armsRun, bind, Except.bind]
          obtain ⟨resTy, resFormed, hStore2⟩ := bodyIH
            (MutEnvironment.wellFormed_append.mpr ⟨selectArm_wellFormed inputFormed selected, hL⟩)
            hStore1.1 hStore1.2.1 caller allowMut branchType
            (by simpa only [environmentTypes_append] using
              checkArms_selected allChecked inputFormed selected)
          exact ⟨resTy, resFormed, hStore1.trans hStore2⟩
  | nil =>
      rename_i _ hH hR _ _ types hty
      simp only [inferTypes, Aiur.except_pure_ok] at hty
      subst types
      exact ⟨rfl, by simp, StorePreserved.refl hH hR⟩
  | cons _ _ headIH tailIH =>
      rename_i hL hH hR caller allowMut types hty
      simp only [inferTypes] at hty
      obtain ⟨headTy, headRun, rest⟩ := Aiur.except_bind_ok.mp hty
      obtain ⟨tailTys, tailRun, rest⟩ := Aiur.except_bind_ok.mp rest
      obtain rfl := Aiur.except_pure_ok.mp rest
      obtain ⟨hHeadTy, hHeadWF, hStore1⟩ := headIH hL hH hR caller allowMut headTy headRun
      obtain ⟨hTailTys, hTailWF, hStore2⟩ :=
        tailIH hL hStore1.1 hStore1.2.1 caller allowMut tailTys tailRun
      exact ⟨by simp [hHeadTy, hTailTys], by simpa [hHeadWF] using hTailWF, hStore1.trans hStore2⟩
  | @intro name args locals expr before result after prepared body bodyIH =>
      rename_i hH hR sig hsig
      rcases prepareCall_spec prepared with fnCase | mapCase
      · obtain ⟨fn, hfn, hparamTys, hargsWF, rfl, rfl⟩ := fnCase
        have hsigEq : sig = ⟨fn.params, fn.result, fn.isMutable⟩ := by
          simp only [MutProgram.findSignature?, hfn, Option.some.injEq] at hsig
          exact hsig.symm
        subst hsigEq
        have hfnTy := typecheck_function_ok checked (List.mem_of_find?_eq_some hfn)
        have hEnvTy := environmentTypes_zip_args hparamTys
        have hEnvWF := wellFormed_zip_args (names := fn.params.map Prod.fst) hargsWF
        exact bodyIH hEnvWF hH hR fn.name fn.isMutable fn.result (by rwa [hEnvTy])
      · obtain ⟨c, hfnNone, hlookup, rfl, rfl⟩ := mapCase
        obtain ⟨map, hmap, hhasType⟩ := lookupMap_spec hlookup
        have hsigEq : sig = ⟨map.params, map.result, false⟩ := by
          simp only [MutProgram.findSignature?, hfnNone, hmap, Option.map_some,
            Option.some.injEq] at hsig
          exact hsig.symm
        subst hsigEq
        obtain ⟨rfl, rfl⟩ := evalExpr_constant_toExpr body
        simp only [MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hhasType
        exact ⟨by simp [hhasType.1], by simp [hhasType.2], StorePreserved.refl hH hR⟩

/-- Main type & RAM-invariance preservation theorem for `EvalFn`:
if `typecheck program = .ok ()`, well-formed `heap` and `ram`, then any `EvalFn`
preserves `heap` and `ram` well-formedness, grows `heap` monotonically (`heap <+: heap'`),
grows `ram.length` monotonically (`ram.length ≤ ram'.length`), preserves the `MutTy` of
every existing RAM cell, and produces a well-formed result of the declared return type. -/
theorem evalFn_preserves_wellTyped [Field F] [DecidableEq F]
    (checked : typecheck program = .ok ())
    {name : String} {sig : MutSignature}
    (found : program.findSignature? name = some sig)
    {args : List (MutSourceValue F)}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {result : MutSourceValue F}
    (hHeap : heap.WellFormed program.enums)
    (hRam : ram.WellFormed program.enums)
    (evaluated : EvalFn program name args (heap, ram) result (heap', ram')) :
    result.type = sig.result ∧
    result.wellFormed program.enums = true ∧
    heap'.WellFormed program.enums ∧
    ram'.WellFormed program.enums ∧
    heap <+: heap' ∧
    ram.length ≤ ram'.length ∧
    ∀ i < ram.length, (ram'[i]?).map MutValue.type = (ram[i]?).map MutValue.type := by
  cases evaluated with
  | intro prepared body =>
      rcases prepareCall_spec prepared with fnCase | mapCase
      · obtain ⟨fn, hfn, hparamTys, hargsWF, rfl, rfl⟩ := fnCase
        have hsigEq : sig = ⟨fn.params, fn.result, fn.isMutable⟩ := by
          simp only [MutProgram.findSignature?, hfn, Option.some.injEq] at found
          exact found.symm
        subst hsigEq
        have hfnTy := typecheck_function_ok checked (List.mem_of_find?_eq_some hfn)
        have hEnvTy := environmentTypes_zip_args hparamTys
        have hEnvWF := wellFormed_zip_args (names := fn.params.map Prod.fst) hargsWF
        obtain ⟨hResTy, hResWF, hH', hR', hPref, hLen, hInv⟩ :=
          evalExpr_preserves_wellTyped checked body hEnvWF hHeap hRam
            fn.name fn.isMutable fn.result (by rwa [hEnvTy])
        exact ⟨hResTy, hResWF, hH', hR', hPref, hLen, hInv⟩
      · obtain ⟨c, hfnNone, hlookup, rfl, rfl⟩ := mapCase
        obtain ⟨map, hmap, hhasType⟩ := lookupMap_spec hlookup
        have hsigEq : sig = ⟨map.params, map.result, false⟩ := by
          simp only [MutProgram.findSignature?, hfnNone, hmap, Option.map_some,
            Option.some.injEq] at found
          exact found.symm
        subst hsigEq
        obtain ⟨rfl, hstore⟩ := evalExpr_constant_toExpr body
        cases hstore
        simp only [MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hhasType
        exact ⟨by simp [hhasType.1], by simp [hhasType.2], hHeap, hRam,
          List.prefix_refl _, Nat.le_refl _, fun _ _ => rfl⟩

/-! ### 4. Pure Function RAM Preservation (`pure_preserves_ram`) -/

/-- Any `EvalExpr` of an effect-pure expression in a typechecked program leaves `ram`
identically unchanged. -/
theorem evalExpr_pure_preserves_ram [Field F] [DecidableEq F]
    (checked : typecheck program = .ok ())
    {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (evaluated : EvalExpr program locals expr before result after)
    (hpure : expr.PureSafe program) :
    after.2 = before.2 := by
  revert hpure
  induction evaluated using EvalExpr.rec
    (motive_2 := fun _ exprs before _ after _ =>
      (∀ e ∈ exprs, e.PureSafe program) → after.2 = before.2)
    (motive_3 := fun name _ before _ after _ =>
      (∀ sig, program.findSignature? name = some sig → sig.isMutable = false) →
        after.2 = before.2) with
  | literal | var => intro _; rfl
  | nil => rfl
  | tuple _ ih | construct _ ih => intro hp; exact ih (by simpa [MutExpr.PureSafe] using hp)
  | project _ _ ih | store _ ih | load _ _ ih | sliceLen _ ih | hint _ _ ih | neg _ _ ih =>
      intro hp; exact ih (by simpa [MutExpr.PureSafe] using hp)
  | alloc _ _ | read _ _ _ | write _ _ _ _ _
  | allocSlice _ _ _ _ _ | sliceRead _ _ _ _ _ _ _ _
  | sliceWrite _ _ _ _ _ _ _ _ _ _ _ => intro hp; simp [MutExpr.PureSafe] at hp
  | sliceSub _ _ _ _ _ _ sIH stIH lIH =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      exact (lIH hp.2.2).trans ((stIH hp.2.1).trans (sIH hp.1))
  | letValue _ _ _ vIH bIH | binary _ _ _ vIH bIH | assertEq _ _ _ vIH bIH
  | ptrEq _ _ _ _ _ vIH bIH | mutPtrEq _ _ _ _ vIH bIH =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      exact (bIH hp.2).trans (vIH hp.1)
  | call _ _ aIH cIH =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      exact (cIH hp.1).trans (aIH hp.2)
  | matchValue _ selected _ vIH bIH =>
      intro hp
      simp only [MutExpr.PureSafe] at hp
      obtain ⟨pat, hmem⟩ := selectArm_mem selected
      exact (bIH (hp.2 (pat, _) hmem)).trans (vIH hp.1)
  | cons _ _ hIH tIH =>
      rename_i hp
      exact (tIH (fun e he => hp e (List.mem_cons_of_mem _ he))).trans
        (hIH (hp _ List.mem_cons_self))
  | @intro name args _ _ _ _ _ prepared _ bodyIH =>
      rename_i hp
      rcases prepareCall_spec prepared with fnCase | mapCase
      · obtain ⟨fn, hfn, _, _, _, rfl⟩ := fnCase
        have hmut : fn.isMutable = false := by
          apply hp ⟨fn.params, fn.result, fn.isMutable⟩
          simp [MutProgram.findSignature?, hfn]
        have htc := typecheck_function_ok checked (List.mem_of_find?_eq_some hfn)
        rw [hmut] at htc
        exact bodyIH (inferType_pure_safe htc)
      · obtain ⟨c, _, _, _, rfl⟩ := mapCase
        exact bodyIH (c.toExpr_pureSafe program)

/-- Any `EvalFn` call to a pure (`isMutable = false`) function in a typechecked program
leaves `ram` identically unchanged (`ram' = ram`). -/
theorem pure_preserves_ram [Field F] [DecidableEq F]
    (checked : typecheck program = .ok ())
    {name : String} {fn : MutFunction F}
    (found : program.findFunction? name = some fn)
    (hpure : fn.isMutable = false)
    {args : List (MutSourceValue F)}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {result : MutSourceValue F}
    (evaluated : EvalFn program name args (heap, ram) result (heap', ram')) :
    ram' = ram := by
  cases evaluated with
  | intro prepared body =>
      rcases prepareCall_spec prepared with fnCase | mapCase
      · obtain ⟨fn', hfn', _, _, _, rfl⟩ := fnCase
        rw [found] at hfn'
        cases hfn'
        have htc := typecheck_function_ok checked (List.mem_of_find?_eq_some found)
        rw [hpure] at htc
        exact evalExpr_pure_preserves_ram checked body (inferType_pure_safe htc)
      · obtain ⟨_, hnone, _, _, _⟩ := mapCase
        rw [found] at hnone
        cases hnone

end Aiur.Mutable
