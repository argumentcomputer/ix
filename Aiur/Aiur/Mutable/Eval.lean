import Aiur.Mutable.Runtime

set_option backward.do.legacy false

/-! # Mutable Aiur Fueled Evaluator (`Aiur.Mutable.Eval`)

Executable fueled evaluator threading `MutStore F := MutHeap F × MutRam F`
through expressions, immutable ROM `store`/`load`, mutable RAM `alloc`/`read`/`write`,
mutable RAM slices `allocSlice`/`sliceLen`/`sliceRead`/`sliceWrite`/`sliceSub`,
and function/map calls.
-/

namespace Aiur.Mutable

abbrev MutEvaluation (F : Type) := StateT (MutStore F) (Except MutEvalError)

/-- Eager fueled evaluation threading `(heap, ram)` through expressions and calls. -/
def evalExprWith [Field F] [DecidableEq F] (program : MutProgram F)
    (hints : MutHintProvider F program.enums) (natDec : MutNatDecoder F)
    (locals : MutEnvironment F Nat) :
    Nat → MutExpr F → MutEvaluation F (MutSourceValue F)
  | 0, _ => throw .outOfFuel
  | fuel + 1, expr => do
      match expr with
      | .literal value => return .field value
      | .var name =>
          let some (_, value) := locals.find? (·.1 == name) | throw (.unboundVariable name)
          return value
      | .tuple items => return .tuple (← items.mapM (evalExprWith program hints natDec locals fuel))
      | .construct name ctor args =>
          return .construct name ctor (← args.mapM (evalExprWith program hints natDec locals fuel))
      | .project value index =>
          liftM (projectValue (← evalExprWith program hints natDec locals fuel value) index)
      | .letValue pattern value body =>
          let value ← evalExprWith program hints natDec locals fuel value
          let some bindings := pattern.bindings value | throw .patternMismatch
          evalExprWith program hints natDec (bindings ++ locals) fuel body
      | .store value =>
          let value ← evalExprWith program hints natDec locals fuel value
          let (heap, ram) ← get
          set (heap ++ [value], ram)
          return .ptr value.type heap.length
      | .load pointer =>
          let pointer ← evalExprWith program hints natDec locals fuel pointer
          let (heap, _) ← get
          liftM (loadValue heap pointer)
      | .alloc value =>
          let value ← evalExprWith program hints natDec locals fuel value
          let (heap, ram) ← get
          set (heap, ram ++ [value])
          return .mutPtr value.type ram.length
      | .read pointer =>
          let pointer ← evalExprWith program hints natDec locals fuel pointer
          let (_, ram) ← get
          liftM (readRam ram pointer)
      | .write pointer value =>
          let pointer ← evalExprWith program hints natDec locals fuel pointer
          let value ← evalExprWith program hints natDec locals fuel value
          let (heap, ram) ← get
          let ram' ← liftM (writeRam ram pointer value)
          set (heap, ram')
          return .tuple []
      | .allocSlice init len =>
          let initVal ← evalExprWith program hints natDec locals fuel init
          let lenVal ← evalExprWith program hints natDec locals fuel len
          let n ← liftM (decodeFieldNat natDec lenVal)
          let (heap, ram) ← get
          let (sliceVal, ram') := allocSliceRam ram initVal n
          set (heap, ram')
          return sliceVal
      | .sliceLen slice =>
          let sliceVal ← evalExprWith program hints natDec locals fuel slice
          liftM (sliceLenVal sliceVal)
      | .sliceRead slice index =>
          let sliceVal ← evalExprWith program hints natDec locals fuel slice
          let idxVal ← evalExprWith program hints natDec locals fuel index
          let idx ← liftM (decodeFieldNat natDec idxVal)
          let (_, ram) ← get
          liftM (sliceReadRam ram sliceVal idx)
      | .sliceWrite slice index value =>
          let sliceVal ← evalExprWith program hints natDec locals fuel slice
          let idxVal ← evalExprWith program hints natDec locals fuel index
          let val ← evalExprWith program hints natDec locals fuel value
          let idx ← liftM (decodeFieldNat natDec idxVal)
          let (heap, ram) ← get
          let ram' ← liftM (sliceWriteRam ram sliceVal idx val)
          set (heap, ram')
          return .tuple []
      | .sliceSub slice start len =>
          let sliceVal ← evalExprWith program hints natDec locals fuel slice
          let startVal ← evalExprWith program hints natDec locals fuel start
          let lenVal ← evalExprWith program hints natDec locals fuel len
          let startIdx ← liftM (decodeFieldNat natDec startVal)
          let newLen ← liftM (decodeFieldNat natDec lenVal)
          liftM (sliceSubVal sliceVal startIdx newLen)
      | .hint type key channel =>
          let key ← evalExprWith program hints natDec locals fuel key
          let value ← liftM ((hints channel key type).mapError MutEvalError.hint)
          return value.val.toValue
      | .neg value => liftM (evalNeg (← evalExprWith program hints natDec locals fuel value))
      | .binary op left right =>
          liftM (evalBinOp op
            (← evalExprWith program hints natDec locals fuel left)
            (← evalExprWith program hints natDec locals fuel right))
      | .assertEq assertion left right =>
          liftM (evalAssertEq assertion
            (← evalExprWith program hints natDec locals fuel left)
            (← evalExprWith program hints natDec locals fuel right))
      | .ptrEq left right =>
          let lv ← evalExprWith program hints natDec locals fuel left
          let rv ← evalExprWith program hints natDec locals fuel right
          let (heap, _) ← get
          liftM (evalPtrEq heap lv rv)
      | .mutPtrEq left right =>
          let lv ← evalExprWith program hints natDec locals fuel left
          let rv ← evalExprWith program hints natDec locals fuel right
          let (_, ram) ← get
          liftM (evalMutPtrEq ram lv rv)
      | .call name args =>
          let values ← args.mapM (evalExprWith program hints natDec locals fuel)
          let (bindings, body) ← liftM (prepareCall program name values)
          evalExprWith program hints natDec bindings fuel body
      | .matchValue scrutinee arms =>
          let value ← evalExprWith program hints natDec locals fuel scrutinee
          let some (bindings, body) := selectArm value arms | throw .noMatchingArm
          evalExprWith program hints natDec (bindings ++ locals) fuel body

abbrev evalExpr [Field F] [DecidableEq F] (program : MutProgram F)
    (natDec : MutNatDecoder F) (locals : MutEnvironment F Nat)
    (fuel : Nat) (expr : MutExpr F) :
    MutEvaluation F (MutSourceValue F) :=
  evalExprWith program MutHintProvider.unavailable natDec locals fuel expr

/-- Entry execution starts from empty immutable heap and empty mutable RAM `([], [])`,
and requires typechecking plus pointer-free entry parameter types. -/
def run [Field F] [DecidableEq F] (program : MutProgram F) (name : String)
    (args : List (MutSourceValue F)) (fuel : Nat := 1000)
    (hints : MutHintProvider F program.enums := MutHintProvider.unavailable)
    (natDec : MutNatDecoder F := MutNatDecoder.none) :
    Except MutEvalError (MutSourceValue F × MutStore F) := do
  match typecheck program with
  | .error error => throw (.invalidProgram error)
  | .ok () => pure ()
  match checkEntry program name with
  | .error error => throw (.invalidProgram error)
  | .ok () => pure ()
  let (bindings, body) ← prepareCall program name args
  evalExprWith program hints natDec bindings fuel body ([], [])

def eval [Field F] [DecidableEq F] (program : MutProgram F) (name : String)
    (args : List (MutSourceValue F)) (fuel : Nat := 1000)
    (hints : MutHintProvider F program.enums := MutHintProvider.unavailable)
    (natDec : MutNatDecoder F := MutNatDecoder.none) :
    Except MutEvalError (MutSourceValue F) :=
  (run program name args fuel hints natDec).map Prod.fst

end Aiur.Mutable
