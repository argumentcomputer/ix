import Aiur.Mutable.Eval

/-! # Mutable Aiur Big-Step Semantics (`Aiur.Mutable.Semantics`)

Defines:
- `HeapValueEq`: structural value equivalence unfolding immutable `ptr` cells through `MutHeap F`
  (mutable `mutPtr` and `mutSlice` values are never unfolded and compare only by literal identity).
- `EvalExpr` / `EvalArgs` / `EvalFn`: fuel-free big-step evaluation over `MutStore F := MutHeap F × MutRam F`,
  where `ptrEq` is one-way sound via `HeapValueEq` on the immutable heap, and `mutPtrEq` uses exact
  RAM address equality (`a₁ = a₂`).
- `ExactEvalExpr` / `ExactEvalArgs` / `ExactEvalFn`: exact-address big-step evaluation where both
  `ptrEq` and `mutPtrEq` use exact address equality (matching `evalExprWith`).
-/

namespace Aiur.Mutable

/-- Structural value equivalence unfolding immutable `ptr` cells through `heap`.
Mutable `mutPtr` and `mutSlice` values are never unfolded; they match only via `refl` (exact identity). -/
inductive HeapValueEq (heap : MutHeap F) : MutSourceValue F → MutSourceValue F → Prop where
  | refl (v : MutSourceValue F) : HeapValueEq heap v v
  | tuple (items : List.Forall₂ (HeapValueEq heap) xs ys) :
      HeapValueEq heap (.tuple xs) (.tuple ys)
  | construct (items : List.Forall₂ (HeapValueEq heap) xs ys) :
      HeapValueEq heap (.construct name ctor xs) (.construct name ctor ys)
  | ptr {target : MutTy} {s₁ s₂ : MutSourceValue F} {a₁ a₂ : Nat}
      (h₁ : heap[a₁]? = some s₁) (h₂ : heap[a₂]? = some s₂)
      (ht₁ : s₁.type = target) (ht₂ : s₂.type = target)
      (contents : HeapValueEq heap s₁ s₂) :
      HeapValueEq heap (.ptr target a₁) (.ptr target a₂)

theorem HeapValueEq.mono {heap larger : MutHeap F} {x y : MutSourceValue F}
    (grows : heap <+: larger) (eq : HeapValueEq heap x y) : HeapValueEq larger x y := by
  induction eq using HeapValueEq.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (HeapValueEq larger) xs ys) with
  | refl v => exact .refl v
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr h₁ h₂ ht₁ ht₂ _ ih =>
      obtain ⟨rest, rfl⟩ := grows
      exact .ptr
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1]; exact h₁)
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₂).1]; exact h₂)
        ht₁ ht₂ ih
  | nil => exact .nil
  | cons _ _ h t => exact .cons h t

theorem HeapValueEq.symm {heap : MutHeap F} {x y : MutSourceValue F}
    (eq : HeapValueEq heap x y) : HeapValueEq heap y x := by
  induction eq using HeapValueEq.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (HeapValueEq heap) ys xs) with
  | refl v => exact .refl v
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr h₁ h₂ ht₁ ht₂ _ ih => exact .ptr h₂ h₁ ht₂ ht₁ ih
  | nil => exact .nil
  | cons _ _ h t => exact .cons h t

theorem HeapValueEq.load [DecidableEq F] {heap : MutHeap F} {target : MutTy} {a₁ a₂ : Nat}
    {v₁ v₂ : MutSourceValue F}
    (eq : HeapValueEq heap (.ptr target a₁) (.ptr target a₂))
    (l₁ : loadValue heap (.ptr target a₁) = .ok v₁)
    (l₂ : loadValue heap (.ptr target a₂) = .ok v₂) :
    HeapValueEq heap v₁ v₂ := by
  cases eq with
  | refl => rw [l₁] at l₂; cases l₂; exact .refl _
  | ptr h₁ h₂ ht₁ ht₂ contents =>
      simp only [loadValue, h₁, h₂, ht₁, ht₂, ne_eq, not_true_eq_false, ↓reduceIte,
        pure, Except.pure] at l₁ l₂
      cases l₁; cases l₂; exact contents

theorem HeapValueEq.eq_of_pointerFree {heap : MutHeap F} {x y : MutSourceValue F}
    (eq : HeapValueEq heap x y) (free : x.pointerFree = true) : x = y := by
  induction eq using HeapValueEq.rec
    (motive_2 := fun xs ys _ => (∀ v ∈ xs, v.pointerFree = true) → xs = ys) with
  | refl => rfl
  | tuple _ ih =>
      congr 1; apply ih
      simpa [MutValue.pointerFree] using free
  | construct _ ih =>
      congr 1; apply ih
      simpa [MutValue.pointerFree] using free
  | ptr => simp [MutValue.pointerFree] at free
  | nil => rfl
  | cons _ _ h t =>
      rename_i hall
      exact congrArg₂ List.cons (h (hall _ (by simp))) (t (fun v hv => hall v (by simp [hv])))

theorem HeapValueEq.mutSlice_iff {heap : MutHeap F} {target : MutTy} {base len : Nat}
    {v : MutSourceValue F} :
    HeapValueEq heap (.mutSlice target base len) v ↔ v = .mutSlice target base len := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl _

mutual
  /-- Fuel-free big-step evaluation over `(MutHeap F × MutRam F)`.
  `ptrEq` uses one-way `HeapValueEq` on the immutable heap; `mutPtrEq` uses exact address equality. -/
  inductive EvalExpr [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → MutExpr F → MutStore F → MutSourceValue F → MutStore F → Prop where
    | literal : EvalExpr program locals (.literal value) store (.field value) store
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        EvalExpr program locals (.var name) store value store
    | tuple (items : EvalArgs program locals exprs before values after) :
        EvalExpr program locals (.tuple exprs) before (.tuple values) after
    | construct (items : EvalArgs program locals exprs before values after) :
        EvalExpr program locals (.construct name ctor exprs) before
          (.construct name ctor values) after
    | project (value : EvalExpr program locals expr before input after)
        (projected : projectValue input index = .ok result) :
        EvalExpr program locals (.project expr index) before result after
    | letValue (value : EvalExpr program locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : EvalExpr program (bindings ++ locals) rest middle result after) :
        EvalExpr program locals (.letValue pattern expr rest) before result after
    | store (value : EvalExpr program locals expr before input (midHeap, midRam)) :
        EvalExpr program locals (.store expr) before
          (.ptr input.type midHeap.length) (midHeap ++ [input], midRam)
    | load (pointer : EvalExpr program locals expr before input after)
        (loaded : loadValue after.1 input = .ok result) :
        EvalExpr program locals (.load expr) before result after
    | alloc (value : EvalExpr program locals expr before input (midHeap, midRam)) :
        EvalExpr program locals (.alloc expr) before
          (.mutPtr input.type midRam.length) (midHeap, midRam ++ [input])
    | read (pointer : EvalExpr program locals expr before input after)
        (loaded : readRam after.2 input = .ok result) :
        EvalExpr program locals (.read expr) before result after
    | write (pointer : EvalExpr program locals ptrExpr before ptrVal middle)
        (value : EvalExpr program locals valExpr middle val after)
        (written : writeRam after.2 ptrVal val = .ok ram') :
        EvalExpr program locals (.write ptrExpr valExpr) before (.tuple []) (after.1, ram')
    | allocSlice {len : Nat}
        (init : EvalExpr program locals initExpr before initVal middle)
        (lenE : EvalExpr program locals lenExpr middle (.field (len : F)) (midHeap, midRam))
        (lenBound : len < sliceBound) :
        EvalExpr program locals (.allocSlice initExpr lenExpr) before
          (.mutSlice initVal.type (if len = 0 then 0 else midRam.length) len)
          (midHeap, midRam ++ List.replicate len initVal)
    | sliceLen {target : MutTy} {base len : Nat}
        (slice : EvalExpr program locals sliceExpr before (.mutSlice target base len) after) :
        EvalExpr program locals (.sliceLen sliceExpr) before (.field (len : F)) after
    | sliceRead {target : MutTy} {base len idx : Nat}
        (slice : EvalExpr program locals sliceExpr before (.mutSlice target base len) middle)
        (index : EvalExpr program locals idxExpr middle (.field (idx : F)) after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (loaded : after.2[base + idx]? = some result)
        (typed : result.type = target) :
        EvalExpr program locals (.sliceRead sliceExpr idxExpr) before result after
    | sliceWrite {target : MutTy} {base len idx : Nat} {existing : MutSourceValue F}
        (slice : EvalExpr program locals sliceExpr before (.mutSlice target base len) mid1)
        (index : EvalExpr program locals idxExpr mid1 (.field (idx : F)) mid2)
        (value : EvalExpr program locals valExpr mid2 val after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (cell : after.2[base + idx]? = some existing)
        (existingTyped : existing.type = target)
        (valueTyped : val.type = target) :
        EvalExpr program locals (.sliceWrite sliceExpr idxExpr valExpr) before
          (.tuple []) (after.1, after.2.set (base + idx) val)
    | sliceSub {target : MutTy} {base len start newLen : Nat}
        (slice : EvalExpr program locals sliceExpr before (.mutSlice target base len) mid1)
        (startE : EvalExpr program locals startExpr mid1 (.field (start : F)) mid2)
        (lenE : EvalExpr program locals lenExpr mid2 (.field (newLen : F)) after)
        (startBound : start < sliceBound)
        (lenBound : newLen < sliceBound)
        (inBounds : start + newLen ≤ len) :
        EvalExpr program locals (.sliceSub sliceExpr startExpr lenExpr) before
          (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) after
    | hint (key : EvalExpr program locals expr before input after)
        {value : MutConstant F} (typed : value.WellTyped program.enums type) :
        EvalExpr program locals (.hint type expr channel) before value.toValue after
    | neg (value : EvalExpr program locals expr before input after)
        (operation : evalNeg input = .ok result) :
        EvalExpr program locals (.neg expr) before result after
    | binary (left : EvalExpr program locals lhs before x middle)
        (right : EvalExpr program locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        EvalExpr program locals (.binary op lhs rhs) before result after
    | assertEq (left : EvalExpr program locals lhs before x middle)
        (right : EvalExpr program locals rhs middle y after)
        (operation : evalAssertEq assertion x y = .ok result) :
        EvalExpr program locals (.assertEq assertion lhs rhs) before result after
    | ptrEq {target : MutTy} {a₁ a₂ : Nat} {equal : Bool}
        (left : EvalExpr program locals lhs before (.ptr target a₁) middle)
        (right : EvalExpr program locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.1.length)
        (inBounds₂ : a₂ < after.1.length)
        (sound : equal = true → HeapValueEq after.1 (.ptr target a₁) (.ptr target a₂)) :
        EvalExpr program locals (.ptrEq lhs rhs) before (.field (if equal then 1 else 0)) after
    | mutPtrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : EvalExpr program locals lhs before (.mutPtr target a₁) middle)
        (right : EvalExpr program locals rhs middle (.mutPtr target a₂) after)
        (inBounds₁ : a₁ < after.2.length)
        (inBounds₂ : a₂ < after.2.length) :
        EvalExpr program locals (.mutPtrEq lhs rhs) before
          (.field (if a₁ = a₂ then 1 else 0)) after
    | call (arguments : EvalArgs program locals args before values middle)
        (callee : EvalFn program name values middle result after) :
        EvalExpr program locals (.call name args) before result after
    | matchValue (value : EvalExpr program locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : EvalExpr program (bindings ++ locals) body middle result after) :
        EvalExpr program locals (.matchValue expr arms) before result after

  inductive EvalArgs [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → List (MutExpr F) → MutStore F →
      List (MutSourceValue F) → MutStore F → Prop where
    | nil : EvalArgs program locals [] store [] store
    | cons (head : EvalExpr program locals expr before value middle)
        (tail : EvalArgs program locals exprs middle values after) :
        EvalArgs program locals (expr :: exprs) before (value :: values) after

  inductive EvalFn [Field F] [DecidableEq F] (program : MutProgram F) :
      String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop where
    | intro (prepared : prepareCall program name args = .ok (locals, expr))
        (body : EvalExpr program locals expr before result after) :
        EvalFn program name args before result after
end

mutual
  /-- Exact-address big-step evaluation: both `ptrEq` and `mutPtrEq` use exact address equality,
  matching the reference fueled evaluator `evalExprWith`. -/
  inductive ExactEvalExpr [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → MutExpr F → MutStore F → MutSourceValue F → MutStore F → Prop where
    | literal : ExactEvalExpr program locals (.literal value) store (.field value) store
    | var (found : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr program locals (.var name) store value store
    | tuple (items : ExactEvalArgs program locals exprs before values after) :
        ExactEvalExpr program locals (.tuple exprs) before (.tuple values) after
    | construct (items : ExactEvalArgs program locals exprs before values after) :
        ExactEvalExpr program locals (.construct name ctor exprs) before
          (.construct name ctor values) after
    | project (value : ExactEvalExpr program locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr program locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr program locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : ExactEvalExpr program (bindings ++ locals) rest middle result after) :
        ExactEvalExpr program locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr program locals expr before input (midHeap, midRam)) :
        ExactEvalExpr program locals (.store expr) before
          (.ptr input.type midHeap.length) (midHeap ++ [input], midRam)
    | load (pointer : ExactEvalExpr program locals expr before input after)
        (loaded : loadValue after.1 input = .ok result) :
        ExactEvalExpr program locals (.load expr) before result after
    | alloc (value : ExactEvalExpr program locals expr before input (midHeap, midRam)) :
        ExactEvalExpr program locals (.alloc expr) before
          (.mutPtr input.type midRam.length) (midHeap, midRam ++ [input])
    | read (pointer : ExactEvalExpr program locals expr before input after)
        (loaded : readRam after.2 input = .ok result) :
        ExactEvalExpr program locals (.read expr) before result after
    | write (pointer : ExactEvalExpr program locals ptrExpr before ptrVal middle)
        (value : ExactEvalExpr program locals valExpr middle val after)
        (written : writeRam after.2 ptrVal val = .ok ram') :
        ExactEvalExpr program locals (.write ptrExpr valExpr) before (.tuple []) (after.1, ram')
    | allocSlice {len : Nat}
        (init : ExactEvalExpr program locals initExpr before initVal middle)
        (lenE : ExactEvalExpr program locals lenExpr middle (.field (len : F)) (midHeap, midRam))
        (lenBound : len < sliceBound) :
        ExactEvalExpr program locals (.allocSlice initExpr lenExpr) before
          (.mutSlice initVal.type (if len = 0 then 0 else midRam.length) len)
          (midHeap, midRam ++ List.replicate len initVal)
    | sliceLen {target : MutTy} {base len : Nat}
        (slice : ExactEvalExpr program locals sliceExpr before (.mutSlice target base len) after) :
        ExactEvalExpr program locals (.sliceLen sliceExpr) before (.field (len : F)) after
    | sliceRead {target : MutTy} {base len idx : Nat}
        (slice : ExactEvalExpr program locals sliceExpr before (.mutSlice target base len) middle)
        (index : ExactEvalExpr program locals idxExpr middle (.field (idx : F)) after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (loaded : after.2[base + idx]? = some result)
        (typed : result.type = target) :
        ExactEvalExpr program locals (.sliceRead sliceExpr idxExpr) before result after
    | sliceWrite {target : MutTy} {base len idx : Nat} {existing : MutSourceValue F}
        (slice : ExactEvalExpr program locals sliceExpr before (.mutSlice target base len) mid1)
        (index : ExactEvalExpr program locals idxExpr mid1 (.field (idx : F)) mid2)
        (value : ExactEvalExpr program locals valExpr mid2 val after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (cell : after.2[base + idx]? = some existing)
        (existingTyped : existing.type = target)
        (valueTyped : val.type = target) :
        ExactEvalExpr program locals (.sliceWrite sliceExpr idxExpr valExpr) before
          (.tuple []) (after.1, after.2.set (base + idx) val)
    | sliceSub {target : MutTy} {base len start newLen : Nat}
        (slice : ExactEvalExpr program locals sliceExpr before (.mutSlice target base len) mid1)
        (startE : ExactEvalExpr program locals startExpr mid1 (.field (start : F)) mid2)
        (lenE : ExactEvalExpr program locals lenExpr mid2 (.field (newLen : F)) after)
        (startBound : start < sliceBound)
        (lenBound : newLen < sliceBound)
        (inBounds : start + newLen ≤ len) :
        ExactEvalExpr program locals (.sliceSub sliceExpr startExpr lenExpr) before
          (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) after
    | hint (key : ExactEvalExpr program locals keyExpr before keyValue after)
        {value : MutConstant F} (typed : value.WellTyped program.enums type) :
        ExactEvalExpr program locals (.hint type keyExpr channel) before value.toValue after
    | neg (value : ExactEvalExpr program locals expr before input after)
        (negated : evalNeg input = .ok result) :
        ExactEvalExpr program locals (.neg expr) before result after
    | binary (left : ExactEvalExpr program locals lhs before leftValue middle)
        (right : ExactEvalExpr program locals rhs middle rightValue after)
        (computed : evalBinOp op leftValue rightValue = .ok result) :
        ExactEvalExpr program locals (.binary op lhs rhs) before result after
    | assertEq (left : ExactEvalExpr program locals lhs before leftValue middle)
        (right : ExactEvalExpr program locals rhs middle rightValue after)
        (equal : evalAssertEq assertion leftValue rightValue = .ok result) :
        ExactEvalExpr program locals (.assertEq assertion lhs rhs) before result after
    | ptrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : ExactEvalExpr program locals lhs before (.ptr target a₁) middle)
        (right : ExactEvalExpr program locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.1.length) (inBounds₂ : a₂ < after.1.length) :
        ExactEvalExpr program locals (.ptrEq lhs rhs) before
          (.field (if a₁ = a₂ then 1 else 0)) after
    | mutPtrEq {target : MutTy} {a₁ a₂ : Nat}
        (left : ExactEvalExpr program locals lhs before (.mutPtr target a₁) middle)
        (right : ExactEvalExpr program locals rhs middle (.mutPtr target a₂) after)
        (inBounds₁ : a₁ < after.2.length) (inBounds₂ : a₂ < after.2.length) :
        ExactEvalExpr program locals (.mutPtrEq lhs rhs) before
          (.field (if a₁ = a₂ then 1 else 0)) after
    | call (arguments : ExactEvalArgs program locals args before values middle)
        (callee : ExactEvalFn program name values middle result after) :
        ExactEvalExpr program locals (.call name args) before result after
    | matchValue (value : ExactEvalExpr program locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : ExactEvalExpr program (bindings ++ locals) body middle result after) :
        ExactEvalExpr program locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (program : MutProgram F) :
      MutEnvironment F Nat → List (MutExpr F) → MutStore F →
      List (MutSourceValue F) → MutStore F → Prop where
    | nil : ExactEvalArgs program locals [] store [] store
    | cons (head : ExactEvalExpr program locals expr before value middle)
        (tail : ExactEvalArgs program locals exprs middle values after) :
        ExactEvalArgs program locals (expr :: exprs) before (value :: values) after

  inductive ExactEvalFn [Field F] [DecidableEq F] (program : MutProgram F) :
      String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop where
    | intro (prepared : prepareCall program name args = .ok (locals, expr))
        (body : ExactEvalExpr program locals expr before result after) :
        ExactEvalFn program name args before result after
end

theorem ExactEvalExpr.toEvalExpr [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalExpr program locals expr before result after) :
    EvalExpr program locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun l es b vs a _ => EvalArgs program l es b vs a)
    (motive_3 := fun n as b r a _ => EvalFn program n as b r a) with
  | literal => exact .literal
  | var found => exact .var found
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ p ih => exact .project ih p
  | letValue _ m _ vIH bIH => exact .letValue vIH m bIH
  | store _ ih => exact .store ih
  | load _ l ih => exact .load ih l
  | alloc _ ih => exact .alloc ih
  | read _ r ih => exact .read ih r
  | write _ _ w pIH vIH => exact .write pIH vIH w
  | allocSlice _ _ hLen iIH lIH => exact .allocSlice iIH lIH hLen
  | sliceLen _ sIH => exact .sliceLen sIH
  | sliceRead _ _ hB hIn hL hT sIH iIH => exact .sliceRead sIH iIH hB hIn hL hT
  | sliceWrite _ _ _ hB hIn hC hET hVT sIH iIH vIH =>
      exact .sliceWrite sIH iIH vIH hB hIn hC hET hVT
  | sliceSub _ _ _ hSB hLB hIn sIH stIH lIH =>
      exact .sliceSub sIH stIH lIH hSB hLB hIn
  | hint _ t ih => exact .hint ih t
  | neg _ n ih => exact .neg ih n
  | binary _ _ op lIH rIH => exact .binary lIH rIH op
  | assertEq _ _ eq lIH rIH => exact .assertEq lIH rIH eq
  | ptrEq _ _ h1 h2 lIH rIH =>
      split_ifs with heq
      · subst heq
        exact EvalExpr.ptrEq (equal := true) lIH rIH h1 h2 (fun _ => .refl _)
      · exact EvalExpr.ptrEq (equal := false) lIH rIH h1 h2 (fun h => by cases h)
  | mutPtrEq _ _ h1 h2 lIH rIH => exact .mutPtrEq lIH rIH h1 h2
  | call _ _ aIH cIH => exact .call aIH cIH
  | matchValue _ sel _ vIH bIH => exact .matchValue vIH sel bIH
  | nil => exact .nil
  | cons _ _ hIH tIH => exact .cons hIH tIH
  | intro prep _ bIH => exact .intro prep bIH

theorem ExactEvalArgs.toEvalArgs [Field F] [DecidableEq F] {program : MutProgram F}
    {locals : MutEnvironment F Nat} {exprs : List (MutExpr F)} {before after : MutStore F}
    {values : List (MutSourceValue F)}
    (h : ExactEvalArgs program locals exprs before values after) :
    EvalArgs program locals exprs before values after := by
  have h' := (ExactEvalExpr.tuple h).toEvalExpr
  cases h'
  assumption

theorem ExactEvalFn.toEvalFn [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalFn program name args before result after) :
    EvalFn program name args before result after := by
  cases h with
  | intro prep body => exact .intro prep body.toEvalExpr

/-- Exact-address function evaluation refines general big-step function evaluation. -/
theorem evalFn_of_exact [Field F] [DecidableEq F] {program : MutProgram F}
    {name : String} {args : List (MutSourceValue F)} {before after : MutStore F}
    {result : MutSourceValue F}
    (h : ExactEvalFn program name args before result after) :
    EvalFn program name args before result after :=
  h.toEvalFn

/-- Public entry call starts from empty heap and empty RAM `([], [])`. -/
def EvalCall [Field F] [DecidableEq F] (program : MutProgram F)
    (name : String) (args : List (MutSourceValue F)) (result : MutSourceValue F) : Prop :=
  checkEntry program name = .ok () ∧ ∃ store, EvalFn program name args ([], []) result store

end Aiur.Mutable
