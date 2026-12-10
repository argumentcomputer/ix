import Aiur.Generic.Preparation
import Aiur.Generic.Equality
import Aiur.Generic.ValueTyping
import Aiur.Generic.Simulation
import Aiur.Generic.SourceSimulation
import Aiur.Generic.LoweringTypes
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Generic

def callableNames (p : Aiur.Program α) : List String := p.functions.map (·.name) ++ p.maps.map (·.name)

/-- Every condition is a finite syntactic/type check. In particular this does
not ask a validator to decide semantic equivalence. -/
def Valid [DecidableEq F] (s : Source F) (p : Aiur.Program F) (entries : List String) : Prop :=
  typecheck p = .ok () ∧
  p.tables = s.tables.tables ∧ p.maps = s.tables.maps ∧
  (∀ n ∈ callableNames p, s.compilerFunction? n = p.findFunction? n) ∧
  (∀ d ∈ p.enums, s.program.enum? d.name = some d) ∧
  closedEnums p.enums ∧
  (∀ fn ∈ p.functions, (∀ param ∈ fn.params, knownType p.enums param.2 = true) ∧
    Engine.inScope (callableNames p) (knownType p.enums) fn.body = true) ∧
  (∀ n ∈ entries, n ∈ callableNames p ∧ s.checkEntry n = .ok () ∧ Aiur.checkEntry p n = .ok ())

deriving instance DecidableEq for Aiur.Table

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) (entries : List String) :
    Decidable (Valid s p entries) := by unfold Valid; infer_instance

/-- Every source call in every selected instance is in the finite cache.
This check sees source arrays and pointer patterns; it does not lower a body. -/
def SourceClosed [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p, ((s.program.sourceFunction? n).all fun fn =>
    SourceSemantics.inScope (callableNames p) (fun _ => true) fn.types fn.body) = true

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (SourceClosed s p) := by
  unfold SourceClosed
  infer_instance

/-- Source functions and maps must retain the same lookup priority. This is a
finite syntax check, including for manually constructed `Source` values. -/
def LoweringReady [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p,
    (s.program.sourceFunction? n).isSome = (s.compilerFunction? n).isSome

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (LoweringReady s p) := by
  unfold LoweringReady; infer_instance

def TypedLowering [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Prop :=
  ∀ n ∈ callableNames p, ((s.program.sourceFunction? n).all fun fn =>
    match Preparation.expression s.program (s.program.consts.length + 1) fn.types fn.body with
    | .error _ => false
    | .ok prepared => match ControlLower.function prepared (fn.params.map Prod.fst) with
      | .error _ => false
      | .ok body => (body.checkLowerTypes p [] fn.params).isSome) = true

instance [DecidableEq F] (s : Source F) (p : Aiur.Program F) : Decidable (TypedLowering s p) := by
  unfold TypedLowering; infer_instance

/-- The artifact retains its public entrypoint whitelist. Reachable helpers
are deliberately not made public merely by being present in `program`. -/
structure Specialized [DecidableEq F] (s : Source F) (entries : List String) where
  program : Aiur.Program F
  valid : Valid s program entries
  sourceClosed : SourceClosed s program
  loweringReady : LoweringReady s program
  typedLowering : TypedLowering s program

end Aiur.Generic
