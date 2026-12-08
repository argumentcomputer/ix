import Aiur.Generic.NativeSoundness
import Aiur.Generic.CallsClaimed

set_option autoImplicit false

/-!
# Source reflection records the constrained calls

`Specialized.native_sound` reflects a core evaluation of the specialized program to a source
derivation, discharging every call by induction on the core evaluation. The source calls are the
core calls: lowering keeps callee, arguments and heap. `Specialized.native_sound_obs` does the same
from a core evaluation whose every call satisfies a constraint, and gives an *observed* source
derivation (`ObsFn`) whose every recorded call satisfies it.

`OpenSource.EvalExpr.observeOk` closes an open source evaluation whose call premises are observed
derivations satisfying the constraint, recording each call.
-/

namespace Aiur.Generic

open SourceSemantics

variable {F : Type} [Field F] [DecidableEq F]

/-- An observed source call: the call satisfies `ok`, and has an observed derivation whose every
recorded call satisfies `ok`. -/
def ObsOk (world : SourceSemantics.World F) (ok : String → List (SourceValue F) → Heap F → Prop) :
    CallRelation F :=
  fun name args before result after => ok name args before ∧
    ∃ calls, ObsFn world name args before result after calls ∧ ∀ c ∈ calls, ok c.name c.args c.heap

namespace OpenSource

variable {world : SourceSemantics.World F} {ok : String → List (SourceValue F) → Heap F → Prop}

private theorem ok_append {left right : List (Call F)}
    (first : ∀ c ∈ left, ok c.name c.args c.heap) (second : ∀ c ∈ right, ok c.name c.args c.heap) :
    ∀ c ∈ left ++ right, ok c.name c.args c.heap := by
  intro c member
  rcases List.mem_append.mp member with member | member
  · exact first c member
  · exact second c member

private theorem ok_call {left right : List (Call F)} {name : String} {args : List (SourceValue F)}
    {heap : Heap F} (first : ∀ c ∈ left, ok c.name c.args c.heap) (holds : ok name args heap)
    (second : ∀ c ∈ right, ok c.name c.args c.heap) :
    ∀ c ∈ left ++ (⟨name, args, heap⟩ : Call F) :: right, ok c.name c.args c.heap := by
  refine ok_append first ?_
  intro c member
  rcases List.mem_cons.mp member with rfl | member
  · exact holds
  · exact second c member

/-- **Closing an open evaluation over observed calls records them.** -/
theorem EvalExpr.observeOk {types : Types} {locals : Environment F Nat} {expr : Expr F}
    {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world (ObsOk world ok) types locals expr before result after) :
    ∃ calls, ObsExpr world types locals expr before result after calls ∧
      ∀ c ∈ calls, ok c.name c.args c.heap := by
  induction h using EvalExpr.rec
    (motive_2 := fun types locals exprs before values after _ =>
      ∃ calls, ObsArgs world types locals exprs before values after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap)
    (motive_3 := fun types locals expr before target result after _ =>
      ∃ calls, ObsExit world types locals expr before target result after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap)
    (motive_4 := fun types locals exprs before target result after _ =>
      ∃ calls, ObsArgsExit world types locals exprs before target result after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap) with
  | block _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .block h, g⟩
  | blockExit _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .blockExit h, g⟩
  | literal => exact ⟨[], .literal, by simp⟩
  | var lookup => exact ⟨[], .var lookup, by simp⟩
  | global lookup interpreted _ ih =>
      obtain ⟨c, h, g⟩ := ih; exact ⟨c, .global lookup interpreted h, g⟩
  | tuple _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .tuple h, g⟩
  | array _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .array h, g⟩
  | «repeat» _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .«repeat» h, g⟩
  | index _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .index h projected, g⟩
  | slice _ sliced ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .slice h sliced, g⟩
  | builtin _ applied ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .builtin h applied, g⟩
  | update _ updated ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .update h updated, g⟩
  | record _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .record h, g⟩
  | member _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .member h projected, g⟩
  | construct _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .construct h, g⟩
  | constructAs _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .constructAs h, g⟩
  | project _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .project h projected, g⟩
  | letValue _ matched _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .letValue h₁ matched h₂, ok_append g₁ g₂⟩
  | store _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .store h, g⟩
  | load _ loaded ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .load h loaded, g⟩
  | hint _ typed ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .hint h typed, g⟩
  | neg _ operation ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .neg h operation, g⟩
  | binary _ _ operation ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .binary h₁ h₂ operation, ok_append g₁ g₂⟩
  | call _ callee ih =>
      obtain ⟨c₁, h₁, g₁⟩ := ih
      obtain ⟨holds, c₂, h₂, g₂⟩ := callee
      exact ⟨_, .call h₁ h₂, ok_call g₁ holds g₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .matchValue h₁ selected h₂, ok_append g₁ g₂⟩
  | nil => exact ⟨[], .nil, by simp⟩
  | cons _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .cons h₁ h₂, ok_append g₁ g₂⟩
  | exit _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .exit h, g⟩
  | exitPayload _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .exitPayload h, g⟩
  | fromBlock different _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromBlock different h, g⟩
  | fromGlobal lookup interpreted _ ih =>
      obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromGlobal lookup interpreted h, g⟩
  | fromTuple _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromTuple h, g⟩
  | fromArray _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromArray h, g⟩
  | fromRepeat _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromRepeat h, g⟩
  | fromIndex _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromIndex h, g⟩
  | fromSlice _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromSlice h, g⟩
  | fromBuiltin _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromBuiltin h, g⟩
  | fromUpdate _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromUpdate h, g⟩
  | fromRecord _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromRecord h, g⟩
  | fromMember _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromMember h, g⟩
  | fromConstruct _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromConstruct h, g⟩
  | fromConstructAs _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromConstructAs h, g⟩
  | fromProject _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromProject h, g⟩
  | fromLetValue _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromLetValue h, g⟩
  | letBody _ matched _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .letBody h₁ matched h₂, ok_append g₁ g₂⟩
  | fromStore _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromStore h, g⟩
  | fromLoad _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromLoad h, g⟩
  | fromHint _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromHint h, g⟩
  | fromNeg _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromNeg h, g⟩
  | binaryLeft _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .binaryLeft h, g⟩
  | binaryRight _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .binaryRight h₁ h₂, ok_append g₁ g₂⟩
  | fromCall _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromCall h, g⟩
  | fromMatchValue _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromMatchValue h, g⟩
  | matchBody _ selected _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .matchBody h₁ selected h₂, ok_append g₁ g₂⟩
  | head _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .head h, g⟩
  | tail _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .tail h₁ h₂, ok_append g₁ g₂⟩

/-- `EvalExpr.observeOk` for abrupt evaluation. -/
theorem EvalExit.observeOk {types : Types} {locals : Environment F Nat} {expr : Expr F}
    {before after : Heap F} {target : ExitTarget} {result : SourceValue F}
    (h : EvalExit world (ObsOk world ok) types locals expr before target result after) :
    ∃ calls, ObsExit world types locals expr before target result after calls ∧
      ∀ c ∈ calls, ok c.name c.args c.heap := by
  induction h using EvalExit.rec
    (motive_1 := fun types locals expr before result after _ =>
      ∃ calls, ObsExpr world types locals expr before result after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap)
    (motive_2 := fun types locals exprs before values after _ =>
      ∃ calls, ObsArgs world types locals exprs before values after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap)
    (motive_4 := fun types locals exprs before target result after _ =>
      ∃ calls, ObsArgsExit world types locals exprs before target result after calls ∧
        ∀ c ∈ calls, ok c.name c.args c.heap) with
  | block _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .block h, g⟩
  | blockExit _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .blockExit h, g⟩
  | literal => exact ⟨[], .literal, by simp⟩
  | var lookup => exact ⟨[], .var lookup, by simp⟩
  | global lookup interpreted _ ih =>
      obtain ⟨c, h, g⟩ := ih; exact ⟨c, .global lookup interpreted h, g⟩
  | tuple _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .tuple h, g⟩
  | array _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .array h, g⟩
  | «repeat» _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .«repeat» h, g⟩
  | index _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .index h projected, g⟩
  | slice _ sliced ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .slice h sliced, g⟩
  | builtin _ applied ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .builtin h applied, g⟩
  | update _ updated ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .update h updated, g⟩
  | record _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .record h, g⟩
  | member _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .member h projected, g⟩
  | construct _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .construct h, g⟩
  | constructAs _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .constructAs h, g⟩
  | project _ projected ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .project h projected, g⟩
  | letValue _ matched _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .letValue h₁ matched h₂, ok_append g₁ g₂⟩
  | store _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .store h, g⟩
  | load _ loaded ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .load h loaded, g⟩
  | hint _ typed ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .hint h typed, g⟩
  | neg _ operation ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .neg h operation, g⟩
  | binary _ _ operation ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .binary h₁ h₂ operation, ok_append g₁ g₂⟩
  | call _ callee ih =>
      obtain ⟨c₁, h₁, g₁⟩ := ih
      obtain ⟨holds, c₂, h₂, g₂⟩ := callee
      exact ⟨_, .call h₁ h₂, ok_call g₁ holds g₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .matchValue h₁ selected h₂, ok_append g₁ g₂⟩
  | nil => exact ⟨[], .nil, by simp⟩
  | cons _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .cons h₁ h₂, ok_append g₁ g₂⟩
  | exit _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .exit h, g⟩
  | exitPayload _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .exitPayload h, g⟩
  | fromBlock different _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromBlock different h, g⟩
  | fromGlobal lookup interpreted _ ih =>
      obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromGlobal lookup interpreted h, g⟩
  | fromTuple _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromTuple h, g⟩
  | fromArray _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromArray h, g⟩
  | fromRepeat _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromRepeat h, g⟩
  | fromIndex _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromIndex h, g⟩
  | fromSlice _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromSlice h, g⟩
  | fromBuiltin _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromBuiltin h, g⟩
  | fromUpdate _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromUpdate h, g⟩
  | fromRecord _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromRecord h, g⟩
  | fromMember _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromMember h, g⟩
  | fromConstruct _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromConstruct h, g⟩
  | fromConstructAs _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromConstructAs h, g⟩
  | fromProject _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromProject h, g⟩
  | fromLetValue _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromLetValue h, g⟩
  | letBody _ matched _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .letBody h₁ matched h₂, ok_append g₁ g₂⟩
  | fromStore _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromStore h, g⟩
  | fromLoad _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromLoad h, g⟩
  | fromHint _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromHint h, g⟩
  | fromNeg _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromNeg h, g⟩
  | binaryLeft _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .binaryLeft h, g⟩
  | binaryRight _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .binaryRight h₁ h₂, ok_append g₁ g₂⟩
  | fromCall _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromCall h, g⟩
  | fromMatchValue _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .fromMatchValue h, g⟩
  | matchBody _ selected _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .matchBody h₁ selected h₂, ok_append g₁ g₂⟩
  | head _ ih => obtain ⟨c, h, g⟩ := ih; exact ⟨c, .head h, g⟩
  | tail _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁, g₁⟩ := ih₁; obtain ⟨c₂, h₂, g₂⟩ := ih₂
      exact ⟨_, .tail h₁ h₂, ok_append g₁ g₂⟩

/-- Constants evaluate without calls under any call premise. -/
theorem constant_evaluates_open {calls : CallRelation F}
    (value : Constant F) (types : SourceSemantics.Types) (locals : Environment F Nat)
    (heap : Heap F) :
    EvalExpr world calls types locals (constantExpr value) heap value.toValue heap := by
  have children (values : List (Constant F))
      (smaller : ∀ v ∈ values, sizeOf v < sizeOf value) :
      EvalArgs world calls types locals (values.map constantExpr) heap
        (values.map (Value.mapAddress Empty.elim)) heap := by
    induction values with
    | nil => exact .nil
    | cons v vs ih =>
        exact .cons (constant_evaluates_open v types locals heap)
          (ih (fun x hx => smaller x (by simp [hx])))
  cases value with
  | field => simp only [constantExpr, Constant.toValue, Value.mapAddress]; exact .literal
  | ptr _ address => exact Empty.elim address
  | tuple values =>
      simpa only [constantExpr, Constant.toValue, Value.mapAddress] using
        EvalExpr.tuple (children values (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
  | construct name ctor values =>
      simpa only [constantExpr, Constant.toValue, Value.mapAddress, SourceSemantics.instanceName,
        Option.getD_some, List.map_nil, Instance.symbol, List.isEmpty_nil, ↓reduceIte] using
        EvalExpr.construct (name := name) (args := some []) (ctor := ctor)
          (children values (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
termination_by sizeOf value
decreasing_by exact smaller _ (by simp)

end OpenSource

variable {entries : List String} {s : Source F}

/-- `Specialized.prepare_sound` into an observed source derivation whose every recorded call, and
the call itself, satisfy `ok`. -/
theorem Specialized.prepare_sound_obs (q : Specialized s entries) {calls : CallRelation F}
    {ok : String → List (SourceValue F) → Heap F → Prop}
    (closed : ∀ n args b v a, calls n args b v a → Aiur.EvalFn q.program n args b v a)
    (reflect : ∀ n args b v a, calls n args b v a → b.Good q.program.enums →
      (∀ arg ∈ args, arg.Good q.program.enums) → ObsOk s.world ok n args b v a)
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {locals : Environment F Nat} {expr : Aiur.Expr F}
    (holds : ok name args before)
    (reachable : name ∈ callableNames q.program)
    (prepared : (Engine.World.ofProgram q.program).prepare name args = .ok (locals, expr))
    (evaluated : OpenCore.EvalExpr (.ofProgram q.program) calls locals expr before result after)
    (heapGood : before.Good q.program.enums)
    (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    ObsOk s.world ok name args before result after := by
  have prepared := (q.coreAgreement.prepare name reachable args locals expr).mpr prepared
  cases compiled : s.compilerFunction? name with
  | none =>
      have sourceAbsent : s.program.sourceFunction? name = none := by
        have ready := q.loweringReady name reachable
        cases found : s.program.sourceFunction? name with
        | none => rfl
        | some _ => simp [found, compiled] at ready
      simp only [Source.coreWorld, compiled, except_bind_ok, except_pure_ok, Prod.mk.injEq] at prepared
      obtain ⟨value, found, rfl, rfl⟩ := prepared
      obtain ⟨rfl, rfl⟩ := Aiur.EvalExpr.constant_result value (evaluated.toProgram closed)
      obtain ⟨cs, observed, good⟩ :=
        (OpenSource.constant_evaluates_open (world := s.world) (calls := ObsOk s.world ok)
          value [] [] after).observeOk
      exact ⟨holds, cs, .intro (types := []) (locals := []) (expr := constantExpr value)
        (by simp [Source.world, sourceWorld, sourceAbsent, found, bind, Except.bind, pure,
          Except.pure]) observed, good⟩
  | some core =>
      obtain ⟨source, preparedBody, body, found, expanded, control, safe, params, bodyEq⟩ :=
        Source.compilerFunction_spec compiled
      have check := q.typedLowering name reachable
      simp only [found, Option.all_some, expanded, control] at check
      cases bodyChecked : body.checkLowerTypes q.program [] source.params with
      | none => simp [bodyChecked] at check
      | some _ =>
          simp only [Source.coreWorld, compiled, prepareFunction, params] at prepared
          split at prepared
          · rename_i valid
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj prepared)
            rw [bodyEq] at evaluated
            have localsGood : Environment.Good q.program.enums ((source.params.map Prod.fst).zip args) :=
              fun binding member => argsGood binding.2 (List.of_mem_zip member).2
            have native := lowering_sound (source := s.world) q.valid.1 closed reflect
              (fun t ht v hv => (q.coreAgreement.hint t ht v).mpr hv)
              body [] _ _ _ _ safe
              (by rw [parameterTypes source.params args valid.1]; exact bodyChecked)
              evaluated heapGood localsGood
            rcases (ControlLower.function_correct control).mp native with normal | abrupt
            · have original := (SourceSemantics.expression_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _).mpr normal
              obtain ⟨cs, observed, good⟩ := original.observeOk
              exact ⟨holds, cs, .intro (by simp only [Source.world, sourceWorld, found,
                SourceFunction.prepare, if_pos valid]) observed, good⟩
            · have original := (SourceSemantics.exit_preparation_open_iff s.program s.world
                (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _ _).mpr abrupt
              obtain ⟨cs, observed, good⟩ := original.observeOk
              exact ⟨holds, cs, .returned (by simp only [Source.world, sourceWorld, found,
                SourceFunction.prepare, if_pos valid]) observed, good⟩
          · cases prepared

/-- **Source reflection records the constrained calls**: a core evaluation of the specialized
program whose every call satisfies `ok` reflects to an observed source derivation whose every
recorded call satisfies `ok`. -/
theorem Specialized.native_sound_obs (q : Specialized s entries)
    {okCore : CallRelation F} {ok : String → List (SourceValue F) → Heap F → Prop}
    (weaker : ∀ n args b v a, okCore n args b v a → ok n args b)
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (reachable : name ∈ callableNames q.program)
    (evaluated : Engine.EvalFnOk (.ofProgram q.program) okCore name args before result after)
    (heapGood : before.Good q.program.enums) (argsGood : ∀ arg ∈ args, arg.Good q.program.enums) :
    ∃ calls, ObsFn s.world name args before result after calls ∧
      ∀ c ∈ calls, ok c.name c.args c.heap := by
  let calls : CallRelation F := fun n args b v a =>
    Aiur.EvalFn q.program n args b v a ∧
      (b.Good q.program.enums → (∀ arg ∈ args, arg.Good q.program.enums) →
        ObsOk s.world ok n args b v a)
  have restricted := evaluated.scoped q.coreAgreement.symm.closed reachable
  have conclusion : calls name args before result after := restricted calls
    (fun _ _ _ _ _ _ _ holds prepared body =>
      ⟨Engine.core_iff.mp (.intro prepared (body.mapCalls fun _ _ _ _ _ h =>
          Engine.core_iff.mpr h.1).close),
        fun hg ag => q.prepare_sound_obs (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.2)
          (weaker _ _ _ _ _ holds.2) holds.1 prepared body hg ag⟩)
  obtain ⟨-, cs, observed, good⟩ := conclusion.2 heapGood argsGood
  exact ⟨cs, observed, good⟩

/-- `Specialized.native_entry_sound`, observed, with the constraint on every recorded call. -/
theorem Specialized.native_entry_sound_obs (q : Specialized s entries)
    {okCore : CallRelation F} {ok : String → List (SourceValue F) → Heap F → Prop}
    (weaker : ∀ n args b v a, okCore n args b v a → ok n args b)
    {name : String} (selected : name ∈ entries) {args : List (SourceValue F)} {heap : Heap F}
    {result : SourceValue F}
    (evaluated : Engine.EvalFnOk (.ofProgram q.program) okCore name args [] result heap) :
    ∃ calls, ObsFn s.world name args [] result heap calls ∧
      ∀ c ∈ calls, ok c.name c.args c.heap := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  have core := Engine.core_iff.mp evaluated.toEvalFn
  exact q.native_sound_obs weaker root.1 evaluated (by simp [Heap.Good]) (fun arg member =>
    ⟨(core.publicArguments root.2.2 arg member).2,
      Value.pointerNames_of_free (core.public_pointerFree root.2.2 arg member)⟩)

end Aiur.Generic
