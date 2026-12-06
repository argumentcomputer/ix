import IxCCAiur.Fib
import IxCCAiur.CompiledCert
import IxCCAiur.Sq7Bridge
import Aiur.Artifact
import Aiur.Optimized.CheckedLayout
import Aiur.Optimized.Physical
import Aiur.Optimized.Depth.Structural
import Aiur.Optimized.Grouping.Plan
import Aiur.Generic.ExactSemantics

/-! # Concrete Kernel-Verified `K1.fib` Backend Certificate & Forward Simulation (`IxCCAiur.Sq8FibCert`)

Closes `S8-05` part 3 and `S8-01` (concrete `fib` end-to-end witness) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Section 1 — Pure-`Nat` Kernel Extraction of `Fib.fibTypedLowered`**:
   Extracts `Fib.fibTypedLowered.lowered.tier = .byte256` and
   `Fib.fibTypedLowered.lowered.program = fibSpecProgram`, proving
   `Fib.fibTypedModule = fibSpecMod` strictly inside Lean's kernel.
2. **Section 2 — Concrete `Generic.Source` / `Modules.Prepared` & `TypedWorld.checkTypedWorld`**:
   Constructs `fibSource : Aiur.Generic.Source G`, proves
   `fibGenericPrepare_ok : Aiur.Generic.prepare fibQualProg = .ok fibSource` and
   `fibTypedWorld_source_ok : TypedWorld.checkTypedWorld fibSource Fib.fibTypedLowered.lowered = true`
   unconditionally, and constructs `fibPrepared : Aiur.Modules.Prepared Fib.fibTypedModule`.
3. **Section 3 — Concrete Compiled Circuits, Physical Deduplication, Depth-Grouped Plan & `TypedCert`**:
   Constructs `fibSpecialized`, `fibInlined`, `fibArtifact`, `fibGenericArtifact`,
   `fibPhysicalMod`, `fibDcfg`, `fibMeasures`, `fibPlanMod`, proves
   `fibDepthPlanMod_ok : fibPhysicalMod.checkDepthPlan fibGenericArtifact.inlined.program fibDcfg fibMeasures fibPlanMod = true`
   unconditionally, proves **100% unconditional zero-hypothesis backward soundness** on `fibPlanMod`
   (`fib_concrete_source_backward_eq_K1_fib`), and assembles `fibTypedCert` +
   `fib_concrete_typedCert_backward_eq_K1_fib`.
4. **Section 4 — Concrete Forward Simulation (`S8-01`) & `K1.fib 5 = 5` Witness**:
   Proves unconditional source-level forward simulation (`fib_source_forward_exact_of_K1_fib`,
   `fib_source_forward_checkMemo_of_K1_fib`, `fib_5_source_checkMemo`) and module-level forward
   simulation (`fib_typed_forward_exact_of_K1_fib`, `fib_typed_forward_of_K1_fib`,
   `fib_typed_forward_checkMemo_of_K1_fib`, `fib_5_exactEvalFn`, `fib_5_checkMemo`) for every
   `x : Nat` with `K1.fib x < 2 ^ 56`.
5. **Section 5 — Axiom Hygiene Fences**:
   Pins every flagship theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Note on `Aiur.Modules.Ref` `BEq`: `Aiur/Aiur/Modules/AST.lean:10` derives `BEq` on the nested
inductive `Modules.Ref`, which Lean compiles as `opaque Aiur.Modules.instBEqRef.beq`. Exactly
as in `Sq6Bridge.sq6_forward_modules_nonvacuous`, the source/artifact/physical/depth-plan
witnesses and backward/forward theorems (`fibSource`, `fibGenericArtifact`, `fibPhysicalMod`,
`fibPlanMod`, `fib_concrete_source_backward_eq_K1_fib`, `fib_source_forward_exact_of_K1_fib`,
`fib_source_forward_checkMemo_of_K1_fib`, `fib_5_source_checkMemo`) are **100% unconditional**,
while the `Modules.Prepared` / `CompiledCert.TypedCert` wrappers parameterize by the
1-line BEq-reflexivity predicate `hRefRefl : ∀ r : Modules.Ref, (r == r) = true` (and `fibTypedCert`
additionally takes canonical `.ixa` package bytes `(bytes : ByteArray)` with
`hBytes : CompiledCert.encodeCheckedPlan ... = .ok bytes` for `artifactBytesValid`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Sq8FibCert

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Optimized
open IxCC.AiurBackend Lower

private abbrev G : Type := Claim.G

/-! ## Section 1: Sound Polymorphic AST Equality Checker & Kernel Extraction of `Fib.fibTypedLowered` -/

private def builtinEq : Aiur.Generic.Builtin → Aiur.Generic.Builtin → Bool
  | .ascribe a, .ascribe b => decide (a = b)
  | .debug a, .debug b => decide (a = b)
  | .assertEq a, .assertEq b => decide (a = b)
  | .ptrEq, .ptrEq => true
  | _, _ => false

private theorem builtinEq_sound {a b : Aiur.Generic.Builtin} (h : builtinEq a b = true) : a = b := by
  match a, b with
  | .ascribe x, .ascribe y =>
    simp only [builtinEq, decide_eq_true_eq] at h; rw [h]
  | .debug x, .debug y =>
    simp only [builtinEq, decide_eq_true_eq] at h; rw [h]
  | .assertEq x, .assertEq y =>
    simp only [builtinEq, decide_eq_true_eq] at h; rw [h]
  | .ptrEq, .ptrEq => rfl
  | .ascribe _, .debug _ | .ascribe _, .assertEq _ | .ascribe _, .ptrEq
  | .debug _, .ascribe _ | .debug _, .assertEq _ | .debug _, .ptrEq
  | .assertEq _, .ascribe _ | .assertEq _, .debug _ | .assertEq _, .ptrEq
  | .ptrEq, .ascribe _ | .ptrEq, .debug _ | .ptrEq, .assertEq _ => cases h

private def patEq {α : Type} [DecidableEq α] : Aiur.Generic.Pattern α → Aiur.Generic.Pattern α → Bool
  | .wildcard, .wildcard => true
  | .bind a, .bind b => decide (a = b)
  | .literal a, .literal b => decide (a = b)
  | .array xs, .array ys => patListEq xs ys
  | .tuple xs, .tuple ys => patListEq xs ys
  | _, _ => false
where
  patListEq : List (Aiur.Generic.Pattern α) → List (Aiur.Generic.Pattern α) → Bool
    | [], [] => true
    | x :: xs, y :: ys => patEq x y && patListEq xs ys
    | _, _ => false

private theorem patListEq_sound_aux {α : Type} [DecidableEq α]
    (bound : Nat)
    (ihPat : ∀ (u v : Aiur.Generic.Pattern α), sizeOf u < bound → patEq u v = true → u = v)
    {xs ys : List (Aiur.Generic.Pattern α)}
    (hsz : ∀ x ∈ xs, sizeOf x < bound)
    (h : patEq.patListEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons u us ih =>
    cases ys with
    | nil => cases h
    | cons v vs =>
      simp only [patEq.patListEq, Bool.and_eq_true] at h
      rw [ihPat u v (hsz u (List.mem_cons_self ..)) h.1,
        ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) h.2]

private theorem patEq_sound {α : Type} [DecidableEq α] (a b : Aiur.Generic.Pattern α)
    (h : patEq a b = true) : a = b := by
  match a, b with
  | .wildcard, .wildcard => rfl
  | .bind x, .bind y => simp only [patEq, decide_eq_true_eq] at h; rw [h]
  | .literal x, .literal y => simp only [patEq, decide_eq_true_eq] at h; rw [h]
  | .tuple xs, .tuple ys =>
    have hl := patListEq_sound_aux (sizeOf (Aiur.Generic.Pattern.tuple xs))
      (fun u v hu hEq => patEq_sound u v hEq)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Generic.Pattern.tuple.sizeOf_spec]; omega) h
    rw [hl]
  | .array xs, .array ys =>
    have hl := patListEq_sound_aux (sizeOf (Aiur.Generic.Pattern.array xs))
      (fun u v hu hEq => patEq_sound u v hEq)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Generic.Pattern.array.sizeOf_spec]; omega) h
    rw [hl]
  | .wildcard, .bind _ | .wildcard, .literal _ | .wildcard, .global _ _ | .wildcard, .record _ _
  | .wildcard, .orElse _ _ _ | .wildcard, .load _ | .wildcard, .tuple _ | .wildcard, .array _
  | .wildcard, .repeat _ _ | .wildcard, .construct _ _ _ | .wildcard, .constructAs _ _ _ _
  | .bind _, .wildcard | .bind _, .literal _ | .bind _, .global _ _ | .bind _, .record _ _
  | .bind _, .orElse _ _ _ | .bind _, .load _ | .bind _, .tuple _ | .bind _, .array _
  | .bind _, .repeat _ _ | .bind _, .construct _ _ _ | .bind _, .constructAs _ _ _ _
  | .literal _, .wildcard | .literal _, .bind _ | .literal _, .global _ _ | .literal _, .record _ _
  | .literal _, .orElse _ _ _ | .literal _, .load _ | .literal _, .tuple _ | .literal _, .array _
  | .literal _, .repeat _ _ | .literal _, .construct _ _ _ | .literal _, .constructAs _ _ _ _
  | .tuple _, .wildcard | .tuple _, .bind _ | .tuple _, .literal _ | .tuple _, .global _ _
  | .tuple _, .record _ _ | .tuple _, .orElse _ _ _ | .tuple _, .load _ | .tuple _, .array _
  | .tuple _, .repeat _ _ | .tuple _, .construct _ _ _ | .tuple _, .constructAs _ _ _ _
  | .array _, .wildcard | .array _, .bind _ | .array _, .literal _ | .array _, .global _ _
  | .array _, .record _ _ | .array _, .orElse _ _ _ | .array _, .load _ | .array _, .tuple _
  | .array _, .repeat _ _ | .array _, .construct _ _ _ | .array _, .constructAs _ _ _ _
  | .global _ _, _ | .record _ _, _ | .orElse _ _ _, _ | .load _, _
  | .repeat _ _, _ | .construct _ _ _, _ | .constructAs _ _ _ _, _ => cases h
termination_by sizeOf a
decreasing_by
  all_goals exact hu

private def exprEq {α : Type} [DecidableEq α] : Aiur.Generic.Expr α → Aiur.Generic.Expr α → Bool
  | .literal a, .literal b => decide (a = b)
  | .var a, .var b => decide (a = b)
  | .tuple xs, .tuple ys => exprListEq xs ys
  | .builtin op1 xs, .builtin op2 ys => builtinEq op1 op2 && exprListEq xs ys
  | .letValue p1 v1 b1, .letValue p2 v2 b2 => patEq p1 p2 && exprEq v1 v2 && exprEq b1 b2
  | .hint t1 e1 c1, .hint t2 e2 c2 => decide (t1 = t2) && exprEq e1 e2 && decide (c1 = c2)
  | .binary op1 a1 b1, .binary op2 a2 b2 => decide (op1 = op2) && exprEq a1 a2 && exprEq b1 b2
  | .call f1 t1 xs, .call f2 t2 ys => decide (f1 = f2) && decide (t1 = t2) && exprListEq xs ys
  | .matchValue s1 a1, .matchValue s2 a2 => exprEq s1 s2 && armListEq a1 a2
  | _, _ => false
where
  exprListEq : List (Aiur.Generic.Expr α) → List (Aiur.Generic.Expr α) → Bool
    | [], [] => true
    | x :: xs, y :: ys => exprEq x y && exprListEq xs ys
    | _, _ => false
  armListEq : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) →
      List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
    | [], [] => true
    | (p1, e1) :: xs, (p2, e2) :: ys => patEq p1 p2 && exprEq e1 e2 && armListEq xs ys
    | _, _ => false

private theorem exprListEq_sound_aux {α : Type} [DecidableEq α]
    (bound : Nat)
    (ihExpr : ∀ (u v : Aiur.Generic.Expr α), sizeOf u < bound → exprEq u v = true → u = v)
    {xs ys : List (Aiur.Generic.Expr α)}
    (hsz : ∀ x ∈ xs, sizeOf x < bound)
    (h : exprEq.exprListEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons u us ih =>
    cases ys with
    | nil => cases h
    | cons v vs =>
      simp only [exprEq.exprListEq, Bool.and_eq_true] at h
      rw [ihExpr u v (hsz u (List.mem_cons_self ..)) h.1,
        ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) h.2]

private theorem armListEq_sound_aux {α : Type} [DecidableEq α]
    (bound : Nat)
    (ihExpr : ∀ (u v : Aiur.Generic.Expr α), sizeOf u < bound → exprEq u v = true → u = v)
    {xs ys : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)}
    (hsz : ∀ p ∈ xs, sizeOf p.2 < bound)
    (h : exprEq.armListEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons u us ih =>
    cases ys with
    | nil => cases h
    | cons v vs =>
      rcases u with ⟨p1, e1⟩
      rcases v with ⟨p2, e2⟩
      simp only [exprEq.armListEq, Bool.and_eq_true] at h
      rw [patEq_sound p1 p2 h.1.1,
        ihExpr e1 e2 (hsz (p1, e1) (List.mem_cons_self ..)) h.1.2,
        ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) h.2]

private theorem exprEq_sound_aux {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (a b : Aiur.Generic.Expr α), sizeOf a ≤ n → exprEq a b = true → a = b
  | 0, a, _, hsz, _ => by cases a <;> simp at hsz
  | n + 1, a, b, hsz, h => by
    have ih : ∀ u v : Aiur.Generic.Expr α, sizeOf u < sizeOf a → exprEq u v = true → u = v :=
      fun u v hu hEq => exprEq_sound_aux n u v (by omega) hEq
    cases a <;> cases b <;> try cases h
    · simp only [exprEq, decide_eq_true_eq] at h; rw [h]
    · simp only [exprEq, decide_eq_true_eq] at h; rw [h]
    · rename_i xs ys
      have hl := exprListEq_sound_aux (sizeOf (Aiur.Generic.Expr.tuple xs)) ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Generic.Expr.tuple.sizeOf_spec]; omega) h
      rw [hl]
    · rename_i op1 xs op2 ys
      simp only [exprEq, Bool.and_eq_true] at h
      have hop := builtinEq_sound h.1
      have hl := exprListEq_sound_aux (sizeOf (Aiur.Generic.Expr.builtin op1 xs)) ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Generic.Expr.builtin.sizeOf_spec]; omega) h.2
      rw [hop, hl]
    · rename_i p1 v1 b1 p2 v2 b2
      simp only [exprEq, Bool.and_eq_true] at h
      rw [patEq_sound p1 p2 h.1.1,
        ih v1 v2 (by simp [Aiur.Generic.Expr.letValue.sizeOf_spec]; omega) h.1.2,
        ih b1 b2 (by simp [Aiur.Generic.Expr.letValue.sizeOf_spec]) h.2]
    · rename_i t1 e1 c1 t2 e2 c2
      simp only [exprEq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1.1, ih e1 e2 (by simp [Aiur.Generic.Expr.hint.sizeOf_spec]; omega) h.1.2, h.2]
    · rename_i op1 a1 b1 op2 a2 b2
      simp only [exprEq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1.1,
        ih a1 a2 (by simp [Aiur.Generic.Expr.binary.sizeOf_spec]; omega) h.1.2,
        ih b1 b2 (by simp [Aiur.Generic.Expr.binary.sizeOf_spec]) h.2]
    · rename_i f1 t1 xs f2 t2 ys
      simp only [exprEq, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl := exprListEq_sound_aux (sizeOf (Aiur.Generic.Expr.call f1 t1 xs)) ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Generic.Expr.call.sizeOf_spec]; omega) h.2
      rw [h.1.1, h.1.2, hl]
    · rename_i s1 a1 s2 a2
      simp only [exprEq, Bool.and_eq_true] at h
      have hs := ih s1 s2 (by simp [Aiur.Generic.Expr.matchValue.sizeOf_spec]; omega) h.1
      have ha := armListEq_sound_aux (sizeOf (Aiur.Generic.Expr.matchValue s1 a1)) ih
        (fun p hp => by
          have := List.sizeOf_lt_of_mem hp
          cases p; simp [Aiur.Generic.Expr.matchValue.sizeOf_spec] at this ⊢; omega) h.2
      rw [hs, ha]

private theorem exprEq_sound {α : Type} [DecidableEq α] (a b : Aiur.Generic.Expr α)
    (h : exprEq a b = true) : a = b :=
  exprEq_sound_aux (sizeOf a) a b (Nat.le_refl _) h

private def fnEq {α : Type} [DecidableEq α] (a b : Aiur.Generic.Function α) : Bool :=
  decide (a.name = b.name) && decide (a.typeParams = b.typeParams) &&
  decide (a.params = b.params) && decide (a.result = b.result) &&
  exprEq a.body b.body && decide (a.isInline = b.isInline)

private theorem fnEq_sound {α : Type} [DecidableEq α] {a b : Aiur.Generic.Function α}
    (h : fnEq a b = true) : a = b := by
  cases a; cases b
  simp only [fnEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, rfl⟩
  rw [exprEq_sound _ _ hb]

private def ctorDeclEq (a b : Aiur.Generic.ConstructorDecl) : Bool :=
  decide (a.name = b.name) && decide (a.fields = b.fields)

private def listEqBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqBy eq xs ys
  | _, _ => false

private theorem listEqBy_sound {α : Type} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true → a = b) {xs ys : List α} (h : listEqBy eq xs ys = true) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons a rest ih =>
    cases ys with
    | nil => cases h
    | cons b rest' =>
      simp only [listEqBy, Bool.and_eq_true] at h
      rw [heq a b h.1, ih h.2]

private def enumDeclEq (a b : Aiur.Generic.EnumDecl) : Bool :=
  decide (a.name = b.name) && decide (a.typeParams = b.typeParams) &&
  listEqBy ctorDeclEq a.constructors b.constructors

private theorem enumDeclEq_sound {a b : Aiur.Generic.EnumDecl} (h : enumDeclEq a b = true) : a = b := by
  cases a; cases b
  simp only [enumDeclEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, hc⟩
  congr 1
  exact listEqBy_sound (fun x y hxy => by
    cases x; cases y; simp only [ctorDeclEq, Bool.and_eq_true, decide_eq_true_eq] at hxy
    rw [hxy.1, hxy.2]) hc

/-- Exact `Nat`-level Generic Aiur program produced by `TypedLower.lowerProgram` on `K1.fib`. -/
def fibSpecProgram : Aiur.Generic.Program Nat := {
  enums := [{ name := "E33", constructors := [{ name := "C2", fields := [] }] }]
  functions := [
    { name := "main0"
      params := [("x0", .field)]
      result := .field
      body := .call "f0" (some []) [
        .letValue .wildcard (.call "check_u56" (some []) [.var "x0"]) (.var "x0")] },
    { name := "f0"
      params := [("l0", .field)]
      result := .field
      body := .call "f1" (some []) [.var "l0"] },
    { name := "f1"
      params := [("l1", .field)]
      result := .field
      body := .matchValue (.var "l1") [
        (.literal 0, .literal 0),
        (.wildcard,
          .letValue (.bind "l2") (.binary .sub (.var "l1") (.literal 1))
            (.matchValue (.var "l2") [
              (.literal 0, .literal 1),
              (.wildcard,
                .letValue (.bind "l3") (.binary .sub (.var "l1") (.literal 2))
                  (.letValue (.bind "l4") (.call "f1" (some []) [.var "l3"])
                    (.letValue (.bind "l5") (.binary .sub (.var "l1") (.literal 1))
                      (.letValue (.bind "l6") (.call "f1" (some []) [.var "l5"])
                        (.letValue (.bind "l8")
                          (.letValue (.bind "l7") (.binary .add (.var "l4") (.var "l6"))
                            (.letValue .wildcard (.call "check_u56" (some []) [.var "l7"]) (.var "l7")))
                          (.var "l8"))))))
            ]))
      ] },
    TypedLower.checkU8Fn false,
    TypedLower.checkU56Fn false
  ]
}

private def isFibSpecProgram (p : Aiur.Generic.Program Nat) : Bool :=
  listEqBy fnEq p.functions fibSpecProgram.functions &&
  listEqBy enumDeclEq p.enums fibSpecProgram.enums &&
  p.structs.isEmpty && p.tables.isEmpty && p.maps.isEmpty && p.aliases.isEmpty && p.consts.isEmpty

private theorem isFibSpecProgram_eq {p : Aiur.Generic.Program Nat} (h : isFibSpecProgram p = true) :
    p = fibSpecProgram := by
  cases p with
  | mk fns enums structs tables maps aliases consts =>
    simp only [isFibSpecProgram, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hf, he⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [listEqBy_sound (fun _ _ h => fnEq_sound h) hf,
      listEqBy_sound (fun _ _ h => enumDeclEq_sound h) he]
    rfl

private def fibSpecCheck : Except IxCC.Recheck.Err IxCC.Recheck.FrontFir → Bool
  | .error _ => false
  | .ok f =>
    let sc := IxCC.Fir.ShapeInfer.infer f.fir (TypedRep.shapeInferConfig f.src)
    match TypedLower.lowerProgram f.fir sc {} with
    | .error _ => false
    | .ok lp => (lp.tier == .byte256) && isFibSpecProgram lp.program

set_option maxRecDepth 1000000 in
/-- Kernel evaluation verifying that `Fib.fibTypedLowered.lowered` has tier `.byte256`
and exact generic Aiur program `fibSpecProgram`. -/
theorem fibSpecCheck_ok :
    fibSpecCheck (IxCC.Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg
      IxCCTests.Recheck.Artifacts.Fib.program IxCCTests.Recheck.Artifacts.Fib.cert) = true := by
  decide +kernel

private theorem fibTypedLowered_shapeCert_eq :
    Fib.fibTypedLowered.shapeCert =
      IxCC.Fir.ShapeInfer.infer Fib.fibTypedLowered.front.fir
        (TypedRep.shapeInferConfig Fib.fibTypedLowered.front.src) := by
  have hf := Fib.fibTypedLowered.frontEq
  generalize Fib.fibTypedLowered.front = f0 at hf ⊢
  conv_lhs => unfold Fib.fibTypedLowered
  split
  · rename_i heq; exact absurd (heq.symm.trans hf) (by simp)
  · rename_i f heq
    have hff : f = f0 := Except.ok.inj (heq.symm.trans hf)
    rw [← hff]
    dsimp only
    split
    · split
      · exfalso; rename_i hnc hlow
        have h := Fib.typedLowerSummary_fib; rw [heq] at h
        simp only [Fib.typedLowerSummary, Bool.and_eq_true] at h
        have h2 := h.2
        rw [hlow] at h2; cases h2
      · split
        · exfalso; rename_i hnc lp hlow hret
          have h := Fib.typedLowerSummary_fib; rw [heq] at h
          simp only [Fib.typedLowerSummary, Bool.and_eq_true] at h
          have h2 := h.2
          rw [hlow] at h2; dsimp only at h2; rw [hret] at h2; cases h2
        · split
          · dsimp only
          · exfalso; rename_i hnc lp hlow retRep hret hfn
            have h := Fib.typedLowerSummary_fib; rw [heq] at h
            simp only [Fib.typedLowerSummary, Bool.and_eq_true] at h
            have h2 := h.2
            rw [hlow] at h2; dsimp only at h2; rw [hret] at h2; exact hfn h2
    · exfalso; rename_i hnc
      have h := Fib.typedLowerSummary_fib; rw [heq] at h
      simp only [Fib.typedLowerSummary, Bool.and_eq_true] at h
      exact hnc h.1

theorem fibTypedLowered_tier_and_program :
    Fib.fibTypedLowered.lowered.tier = .byte256 ∧
    Fib.fibTypedLowered.lowered.program = fibSpecProgram := by
  have h := fibSpecCheck_ok
  rw [Fib.fibTypedLowered.frontEq] at h
  dsimp only [fibSpecCheck] at h
  rw [← fibTypedLowered_shapeCert_eq, Fib.fibTypedLowered.loweredEq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, isFibSpecProgram_eq h.2⟩

/-- Computable Goldilocks Formal Aiur module matching `Fib.fibTypedModule`. -/
def fibSpecMod : Aiur.Modules.Program G :=
  (TypedLower.u8ByteModule.append
    { modules := [{ name := moduleName, body := .definitions { program := fibSpecProgram } }] }).toField G

theorem fibTypedModule_eq : Fib.fibTypedModule = fibSpecMod := by
  unfold Fib.fibTypedModule TypedLower.linkedProgram fibSpecMod
  rw [fibTypedLowered_tier_and_program.1, fibTypedLowered_tier_and_program.2]

/-! ## Section 2: Concrete `Generic.Source`, `TypedWorld.checkTypedWorld` & `Modules.Prepared` -/

private def fibCheckU56GenericBody : Aiur.Generic.Expr Nat :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (.var "x") "bytes_le")
    (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
      (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                  (.letValue .wildcard
                    (.builtin (.assertEq { message := some "u56: top byte must be zero" }) [.var "b7", .literal 0])
                    (.letValue .wildcard
                      (.builtin (.assertEq { message := some "u56: bytes do not recompose" })
                        [.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                              (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
                                (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
                                  (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
                                    (.binary .mul (.literal 281474976710656) (.var "b6"))))))),
                         .var "x"])
                      (.tuple []))))))))))

private theorem checkU56_eq :
    TypedLower.checkU56Fn false =
      { name := "check_u56", params := [("x", .field)], result := .tuple [],
        body := fibCheckU56GenericBody } :=
  fnEq_sound (by decide +kernel)

private def fibQualFnsNat : List (Aiur.Generic.Function Nat) := [
  { name := "Prog::main0"
    params := [("x0", .field)]
    result := .field
    body := .call "Prog::f0" (some []) [
      .letValue .wildcard (.call "Prog::check_u56" (some []) [.var "x0"]) (.var "x0")] },
  { name := "Prog::f0"
    params := [("l0", .field)]
    result := .field
    body := .call "Prog::f1" (some []) [.var "l0"] },
  { name := "Prog::f1"
    params := [("l1", .field)]
    result := .field
    body := .matchValue (.var "l1") [
      (.literal 0, .literal 0),
      (.wildcard,
        .letValue (.bind "l2") (.binary .sub (.var "l1") (.literal 1))
          (.matchValue (.var "l2") [
            (.literal 0, .literal 1),
            (.wildcard,
              .letValue (.bind "l3") (.binary .sub (.var "l1") (.literal 2))
                (.letValue (.bind "l4") (.call "Prog::f1" (some []) [.var "l3"])
                  (.letValue (.bind "l5") (.binary .sub (.var "l1") (.literal 1))
                    (.letValue (.bind "l6") (.call "Prog::f1" (some []) [.var "l5"])
                      (.letValue (.bind "l8")
                        (.letValue (.bind "l7") (.binary .add (.var "l4") (.var "l6"))
                          (.letValue .wildcard (.call "Prog::check_u56" (some []) [.var "l7"]) (.var "l7")))
                        (.var "l8"))))))
          ]))
    ] },
  { name := "Prog::check_u8"
    params := [("x", .field)]
    result := .tuple []
    isInline := true
    body := .call "U8Byte::check" (some []) [.var "x"] },
  { name := "Prog::check_u56"
    params := [("x", .field)]
    result := .tuple []
    body := fibCheckU56GenericBody }
]

private def fibQualFns : List (Aiur.Generic.Function G) :=
  fibQualFnsNat.map fun func => { func with body := func.body.map Nat.cast }

private def u8ByteInputExprs : List (Aiur.Generic.Expr G) :=
  (List.range 256).map fun (x : Nat) => (Aiur.Generic.Expr.tuple [.literal (x : G)] : Aiur.Generic.Expr G)

private def u8ByteUnitExprs : List (Aiur.Generic.Expr G) :=
  List.replicate 256 (Aiur.Generic.Expr.tuple [] : Aiur.Generic.Expr G)

/-- Qualified Goldilocks Generic Aiur program assembled from `U8Byte` and `Prog`. -/
def fibQualProg : Aiur.Generic.Program G := {
  enums := [{ name := "Prog::E33", constructors := [{ name := "C2", fields := [] }] }]
  tables := [
    { name := "U8Byte::byte_inputs", rowType := .tuple [.field], rows := u8ByteInputExprs },
    { name := "U8Byte::byte_units", rowType := .tuple [], rows := u8ByteUnitExprs }
  ]
  maps := [
    { name := "U8Byte::check"
      params := [("x", .field)]
      result := .tuple []
      input := "U8Byte::byte_inputs"
      output := "U8Byte::byte_units" }
  ]
  functions := fibQualFns
}

private def u8ByteInputRows : List (Aiur.Constant G) :=
  (List.range 256).map fun (x : Nat) => (Aiur.Value.tuple [.field (x : G)] : Aiur.Constant G)

private def u8ByteUnitRows : List (Aiur.Constant G) :=
  List.replicate 256 (Aiur.Value.tuple [] : Aiur.Constant G)

def fibStaticTables : Aiur.Program G := {
  functions := []
  enums := []
  tables := [
    { name := "U8Byte::byte_inputs", rowType := .tuple [.field], rows := u8ByteInputRows },
    { name := "U8Byte::byte_units", rowType := .tuple [], rows := u8ByteUnitRows }
  ]
  maps := [
    { name := "U8Byte::check"
      params := [("x", .field)]
      result := .tuple []
      input := "U8Byte::byte_inputs"
      output := "U8Byte::byte_units" }
  ]
}

private theorem natCast_G_inj_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : (a : G) = (b : G)) : a = b := by
  have hv := congrArg ZMod.val h
  have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
  have ha' : a < Aiur.Library.U32.Goldilocks.modulus := by omega
  have hb' : b < Aiur.Library.U32.Goldilocks.modulus := by omega
  rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  exact hv

private theorem u8ByteRows_nodup : u8ByteInputRows.Nodup := by
  unfold u8ByteInputRows
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb h
  simp only [List.mem_range] at ha hb
  exact natCast_G_inj_lt256 ha hb (by simpa using h)

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (k : Nat) (p : α × Nat), p ∈ xs.zipIdx k → p.1 ∈ xs
  | [], _, _, h => by simp at h
  | a :: rest, k, p, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx rest (k + 1) p htl)

private theorem checkTable_forIn_ok {α : Type} {xs : List α}
    {f : α → Except Aiur.CheckError Unit}
    (hf : ∀ x ∈ xs, f x = .ok ()) :
    (forIn xs PUnit.unit fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    rw [hf a (List.mem_cons_self ..)]
    exact ih fun x hx => hf x (List.mem_cons_of_mem _ hx)

private theorem fibStaticTables_checkTables : Aiur.checkTables fibStaticTables = .ok () := by
  have hcnF : Aiur.Ty.checkNames [] .field = .ok () := by unfold Aiur.Ty.checkNames; rfl
  have hpfT1 : Aiur.Ty.pointerFree [] (.tuple [.field]) = true := by decide +kernel
  have hpfT0 : Aiur.Ty.pointerFree [] (.tuple []) = true := by decide +kernel
  have htab0 : Aiur.checkTable fibStaticTables
      { name := "U8Byte::byte_inputs", rowType := .tuple [.field], rows := u8ByteInputRows } = .ok () := by
    unfold Aiur.checkTable
    have hfor :
        (forIn (u8ByteInputRows.zipIdx) PUnit.unit fun entry _ => do
          Aiur.checkTableRow fibStaticTables
            { name := "U8Byte::byte_inputs", rowType := .tuple [.field], rows := u8ByteInputRows } entry
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
      refine checkTable_forIn_ok fun entry hentry => ?_
      have hmem := mem_of_mem_zipIdx u8ByteInputRows 0 entry hentry
      simp only [u8ByteInputRows, List.mem_map, List.mem_range] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      rcases entry with ⟨row, index⟩
      dsimp only at hx
      rw [← hx]
      unfold Aiur.checkTableRow
      simp only [fibStaticTables, Aiur.Value.type, Aiur.Value.wellFormed,
        List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
    have hpre : ((Aiur.Ty.tuple [.field]).checkNames fibStaticTables.enums).mapError
        Aiur.CheckError.invalidDeclarations = .ok () := by
      unfold Aiur.Ty.checkNames
      simp only [fibStaticTables, List.forIn_cons, List.forIn_nil, hcnF, Except.mapError,
        bind, Except.bind, pure, Except.pure]
    have hpf : Aiur.requirePointerFree fibStaticTables.enums "table 'U8Byte::byte_inputs'"
        (.tuple [.field]) = .ok () := by
      unfold Aiur.requirePointerFree
      simp only [fibStaticTables, hpfT1, ↓reduceIte]
    simp only [bind, Except.bind] at hfor ⊢
    rw [show (toString "table '" ++ toString "U8Byte::byte_inputs" ++ toString "'") =
        "table 'U8Byte::byte_inputs'" from rfl, hpre, hpf]
    dsimp only
    rw [hfor]; rfl
  have htab1 : Aiur.checkTable fibStaticTables
      { name := "U8Byte::byte_units", rowType := .tuple [], rows := u8ByteUnitRows } = .ok () := by
    unfold Aiur.checkTable
    have hfor :
        (forIn (u8ByteUnitRows.zipIdx) PUnit.unit fun entry _ => do
          Aiur.checkTableRow fibStaticTables
            { name := "U8Byte::byte_units", rowType := .tuple [], rows := u8ByteUnitRows } entry
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
      refine checkTable_forIn_ok fun entry hentry => ?_
      have hmem := mem_of_mem_zipIdx u8ByteUnitRows 0 entry hentry
      simp only [u8ByteUnitRows, List.mem_replicate] at hmem
      rcases entry with ⟨row, index⟩
      dsimp only at hmem
      rw [hmem.2]
      unfold Aiur.checkTableRow
      simp only [fibStaticTables, Aiur.Value.type, Aiur.Value.wellFormed,
        List.map_nil, List.all_nil, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
    have hpre : ((Aiur.Ty.tuple []).checkNames fibStaticTables.enums).mapError
        Aiur.CheckError.invalidDeclarations = .ok () := by
      unfold Aiur.Ty.checkNames
      simp only [fibStaticTables, List.forIn_nil, Except.mapError, bind, Except.bind, pure, Except.pure]
    have hpf : Aiur.requirePointerFree fibStaticTables.enums "table 'U8Byte::byte_units'"
        (.tuple []) = .ok () := by
      unfold Aiur.requirePointerFree
      simp only [fibStaticTables, hpfT0, ↓reduceIte]
    simp only [bind, Except.bind] at hfor ⊢
    rw [show (toString "table '" ++ toString "U8Byte::byte_units" ++ toString "'") =
        "table 'U8Byte::byte_units'" from rfl, hpre, hpf]
    dsimp only
    rw [hfor]; rfl
  have hmap : Aiur.checkMap fibStaticTables
      { name := "U8Byte::check", params := [("x", .field)], result := .tuple [],
        input := "U8Byte::byte_inputs", output := "U8Byte::byte_units" } = .ok () := by
    unfold Aiur.checkMap
    have hnd : Aiur.tableRowsNodup u8ByteInputRows = true := by
      rw [Aiur.tableRowsNodup_eq]
      exact decide_eq_true u8ByteRows_nodup
    have hlen : (u8ByteInputRows.length != u8ByteUnitRows.length) = false := by
      simp only [u8ByteInputRows, u8ByteUnitRows, List.length_map, List.length_range, List.length_replicate]
      decide
    have hcnT0 : Aiur.Ty.checkNames [] (.tuple []) = .ok () := by
      unfold Aiur.Ty.checkNames; simp only [List.forIn_nil, bind, Except.bind, pure, Except.pure]
    have hfdX : Aiur.findDuplicate ["x"] [] = none := by decide
    dsimp only [fibStaticTables, Aiur.Program.findTable?, List.find?]
    simp only [beq_self_eq_true, show ("U8Byte::byte_inputs" == "U8Byte::byte_units") = false from rfl,
      List.forIn_cons, List.forIn_nil, hcnF, hcnT0, Except.mapError, Aiur.requirePointerFree,
      Aiur.requireType, hpfT1, hpfT0, List.map_cons, List.map_nil, hfdX, Bool.false_eq_true, ↓reduceIte,
      hlen, hnd, Bool.not_true, bind, Except.bind, pure, Except.pure]
  unfold Aiur.checkTables
  have hdup : Aiur.findDuplicate (fibStaticTables.tables.map (·.name)) [] = none := by decide
  rw [hdup]
  have ht01 : (forIn fibStaticTables.tables PUnit.unit fun (t : Aiur.Table G) _ => do
      Aiur.checkTable fibStaticTables t; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    refine checkTable_forIn_ok fun t ht => ?_
    simp only [fibStaticTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact htab0
    · exact htab1
  have hm0 : (forIn fibStaticTables.maps PUnit.unit fun (m : Aiur.MapDecl) _ => do
      Aiur.checkMap fibStaticTables m; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    refine checkTable_forIn_ok fun m hm => ?_
    simp only [fibStaticTables, List.mem_singleton] at hm
    subst hm
    exact hmap
  simp only [bind, Except.bind, pure, Except.pure] at ht01 hm0 ⊢
  rw [ht01]; dsimp only
  rw [hm0]

theorem fibStaticTables_tc : Aiur.typecheck fibStaticTables = .ok () := by
  unfold Aiur.typecheck
  rw [fibStaticTables_checkTables]
  rfl

/-- Concrete Goldilocks `Aiur.Generic.Source G` for `Fib.fibTypedModule`. -/
def fibSource : Aiur.Generic.Source G :=
  { program := fibQualProg, tables := fibStaticTables, tablesChecked := fibStaticTables_tc }

private theorem checkId_ok {s : String}
    (h1 : s.isEmpty = false) (h2 : decide ('$' ∈ s.toList) = false) :
    Aiur.Generic.checkIdentifier s = .ok () := by
  unfold Aiur.Generic.checkIdentifier
  rw [String.contains_char_eq, h1, h2]
  rfl

private theorem mapM_ok_eq {α β : Type} {xs : List α} {f : α → Except String β} {g : α → β}
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, List.map_cons, bind, Except.bind, pure, Except.pure]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem mapM_ok_id {α : Type} {xs : List α} {f : α → Except String α}
    (h : ∀ x ∈ xs, f x = .ok x) : xs.mapM f = .ok xs := by
  simpa only [List.map_id] using mapM_ok_eq (g := id) h

private theorem mapM_elaborate_byte_inputs_of_check (p : Aiur.Generic.Program G)
    (hchk : ((List.range 256).all fun (x : Nat) =>
      match Aiur.Generic.elaborateExpr p [] [] (.tuple [.literal (x : G)]) (.tuple [.field]) with
      | .ok e => exprEq e (.tuple [.literal (x : G)])
      | .error _ => false) = true) :
    (u8ByteInputExprs.mapM fun row => Aiur.Generic.elaborateExpr p [] [] row (.tuple [.field])) =
      .ok u8ByteInputExprs := by
  have h := mapM_ok_eq
    (xs := u8ByteInputExprs)
    (f := fun row => Aiur.Generic.elaborateExpr p [] [] row (.tuple [.field]))
    (g := id) (by
      intro row hmem
      simp only [u8ByteInputExprs, List.mem_map] at hmem
      obtain ⟨x, hx, rfl⟩ := hmem
      have h1 := List.all_eq_true.mp hchk x hx
      cases hres : Aiur.Generic.elaborateExpr p [] [] (.tuple [.literal (x : G)]) (.tuple [.field]) with
      | error e => rw [hres] at h1; cases h1
      | ok e =>
        rw [hres] at h1
        exact congrArg Except.ok (exprEq_sound _ _ h1))
  simpa only [List.map_id] using h

private theorem mapM_elaborate_byte_units_of_check (p : Aiur.Generic.Program G)
    (hchk : (match Aiur.Generic.elaborateExpr p [] [] (.tuple []) (.tuple []) with
      | .ok e => exprEq e (.tuple [])
      | .error _ => false) = true) :
    (u8ByteUnitExprs.mapM fun row => Aiur.Generic.elaborateExpr p [] [] row (.tuple [])) =
      .ok u8ByteUnitExprs := by
  have hrow : Aiur.Generic.elaborateExpr p [] [] (.tuple []) (.tuple []) = .ok (.tuple []) := by
    cases hres : Aiur.Generic.elaborateExpr p [] [] (.tuple []) (.tuple []) with
    | error e => rw [hres] at hchk; cases hchk
    | ok e => rw [hres] at hchk; exact congrArg Except.ok (exprEq_sound _ _ hchk)
  have h := mapM_ok_eq
    (xs := u8ByteUnitExprs)
    (f := fun row => Aiur.Generic.elaborateExpr p [] [] row (.tuple []))
    (g := id) (by intro row hmem; simp only [u8ByteUnitExprs, List.mem_replicate] at hmem; rw [hmem.2]; exact hrow)
  simpa only [List.map_id] using h

private theorem elaborate_fibQualProg_fn_all :
    ∀ func ∈ fibQualProg.functions,
      Aiur.Generic.elaborateExpr fibQualProg func.typeParams func.params func.body func.result true =
        .ok func.body := by
  have hchk :
      (fibQualProg.functions.all fun (func : Aiur.Generic.Function G) =>
        match Aiur.Generic.elaborateExpr fibQualProg func.typeParams func.params func.body func.result true with
        | .ok b => exprEq b func.body
        | .error _ => false) = true := by
    decide +kernel
  intro func hmem
  have h1 := List.all_eq_true.mp hchk func hmem
  cases hres : Aiur.Generic.elaborateExpr fibQualProg func.typeParams func.params func.body func.result true with
  | error e => rw [hres] at h1; cases h1
  | ok b => rw [hres] at h1; exact congrArg Except.ok (exprEq_sound _ _ h1)

private theorem expandAliases_tables_ok (enums : List Aiur.Generic.EnumDecl) :
    (fibQualProg.tables.mapM (Aiur.Generic.Aliases.expandTable enums [] [])) = .ok fibQualProg.tables := by
  have hchk0 :
      (u8ByteInputExprs.mapM (Aiur.Generic.Aliases.checkExprTypes enums [] [])) =
        .ok (u8ByteInputExprs.map fun _ => ()) :=
    mapM_ok_eq fun row hmem => by
      simp only [u8ByteInputExprs, List.mem_map] at hmem
      obtain ⟨x, _, rfl⟩ := hmem
      simp only [Aiur.Generic.Aliases.checkExprTypes, List.mapM_cons, List.mapM_nil,
        bind, Except.bind, pure, Except.pure]
  have hexp0 : (u8ByteInputExprs.mapM (Aiur.Generic.Aliases.expandExpr [])) = .ok u8ByteInputExprs := by
    have h := mapM_ok_eq (xs := u8ByteInputExprs) (f := Aiur.Generic.Aliases.expandExpr []) (g := id) fun row hmem => by
      simp only [u8ByteInputExprs, List.mem_map] at hmem
      obtain ⟨x, _, rfl⟩ := hmem
      simp only [Aiur.Generic.Aliases.expandExpr, List.mapM_cons, List.mapM_nil,
        bind, Except.bind, pure, Except.pure, id]
    simpa only [List.map_id] using h
  have hchk1 :
      (u8ByteUnitExprs.mapM (Aiur.Generic.Aliases.checkExprTypes enums [] [])) =
        .ok (u8ByteUnitExprs.map fun _ => ()) :=
    mapM_ok_eq fun row hmem => by
      simp only [u8ByteUnitExprs, List.mem_replicate] at hmem
      rw [hmem.2]
      simp only [Aiur.Generic.Aliases.checkExprTypes, List.mapM_nil, bind, Except.bind, pure, Except.pure]
  have hexp1 : (u8ByteUnitExprs.mapM (Aiur.Generic.Aliases.expandExpr [])) = .ok u8ByteUnitExprs := by
    have h := mapM_ok_eq (xs := u8ByteUnitExprs) (f := Aiur.Generic.Aliases.expandExpr []) (g := id) fun row hmem => by
      simp only [u8ByteUnitExprs, List.mem_replicate] at hmem
      rw [hmem.2]
      simp only [Aiur.Generic.Aliases.expandExpr, List.mapM_nil, bind, Except.bind, pure, Except.pure, id]
    simpa only [List.map_id] using h
  have hcs0 : Aiur.Generic.Aliases.checkSurfaceType enums [] [] (.tuple [.field]) = .ok () := by
    unfold Aiur.Generic.Aliases.checkSurfaceType
    simp only [List.forIn_cons, List.forIn_nil, Aiur.Generic.Aliases.checkSurfaceType,
      bind, Except.bind, pure, Except.pure]
  have hcs1 : Aiur.Generic.Aliases.checkSurfaceType enums [] [] (.tuple []) = .ok () := by
    unfold Aiur.Generic.Aliases.checkSurfaceType
    simp only [List.forIn_nil, bind, Except.bind, pure, Except.pure]
  have het0 : Aiur.Generic.Aliases.expandType [] (.tuple [.field]) = .ok (.tuple [.field]) := by
    unfold Aiur.Generic.Aliases.expandType
    simp only [List.mapM_cons, List.mapM_nil, Aiur.Generic.Aliases.expandType,
      bind, Except.bind, pure, Except.pure]
  have het1 : Aiur.Generic.Aliases.expandType [] (.tuple []) = .ok (.tuple []) := by
    unfold Aiur.Generic.Aliases.expandType
    simp only [List.mapM_nil, bind, Except.bind, pure, Except.pure]
  dsimp only [fibQualProg]
  simp only [List.mapM_cons, List.mapM_nil, Aiur.Generic.Aliases.expandTable,
    hcs0, hcs1, het0, het1, hchk0, hexp0, hchk1, hexp1,
    bind, Except.bind, pure, Except.pure]

private theorem expandAliases_of_pieces {p : Aiur.Generic.Program G}
    (hFns : (p.functions.mapM (Aiur.Generic.Aliases.expandFunction p.nominals [] [])) = .ok p.functions)
    (hEnums : p.enums = fibQualProg.enums)
    (hStructs : p.structs = [])
    (hTabs : p.tables = fibQualProg.tables)
    (hMaps : p.maps = fibQualProg.maps)
    (hAliases : p.aliases = [])
    (hConsts : p.consts = []) :
    Aiur.Generic.expandAliases p = .ok p := by
  have hnom : p.nominals = fibQualProg.enums := by
    unfold Aiur.Generic.Program.nominals; simp only [hEnums, hStructs, List.map_nil, List.append_nil]
  have hres : Aiur.Generic.Aliases.resolveDeclarations p = .ok [] := by
    unfold Aiur.Generic.Aliases.resolveDeclarations
    rw [hnom, hAliases]
    dsimp only [fibQualProg]
    have hfd : Aiur.findDuplicate (List.map (fun (x : Aiur.Generic.EnumDecl) => x.name)
        [{ name := "Prog::E33", constructors := [{ name := "C2", fields := [] }] }] ++ []) [] = none := by decide
    simp only [List.map_nil, hfd, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rfl
  unfold Aiur.Generic.expandAliases
  simp only [hres, bind, Except.bind]
  unfold Aiur.Generic.Aliases.expandProgram
  simp only [hAliases, bind, Except.bind, pure, Except.pure]
  rw [hFns, hTabs, expandAliases_tables_ok]
  simp only [hEnums, hStructs, hMaps, hConsts]
  have he : (fibQualProg.enums.mapM (Aiur.Generic.Aliases.expandEnum p.nominals [] [])) = .ok fibQualProg.enums := by
    dsimp only [fibQualProg]
    simp only [List.mapM_cons, List.mapM_nil, Aiur.Generic.Aliases.expandEnum,
      List.forM, bind, Except.bind, pure, Except.pure]
  have hm : (fibQualProg.maps.mapM (Aiur.Generic.Aliases.expandMap p.nominals [] [])) = .ok fibQualProg.maps := by
    have hcsF : Aiur.Generic.Aliases.checkSurfaceType p.nominals [] [] .field = .ok () := by
      unfold Aiur.Generic.Aliases.checkSurfaceType; rfl
    have hcs0 : Aiur.Generic.Aliases.checkSurfaceType p.nominals [] [] (.tuple []) = .ok () := by
      unfold Aiur.Generic.Aliases.checkSurfaceType; simp only [List.forIn_nil, bind, Except.bind, pure, Except.pure]
    have hetF : Aiur.Generic.Aliases.expandType [] .field = .ok .field := by
      unfold Aiur.Generic.Aliases.expandType; rfl
    have het0 : Aiur.Generic.Aliases.expandType [] (.tuple []) = .ok (.tuple []) := by
      unfold Aiur.Generic.Aliases.expandType; simp only [List.mapM_nil, bind, Except.bind, pure, Except.pure]
    dsimp only [fibQualProg]
    simp only [List.mapM_cons, List.mapM_nil, Aiur.Generic.Aliases.expandMap,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forM, hcsF, hcs0, hetF, het0,
      bind, Except.bind, pure, Except.pure]
  rw [he, hm]
  simp only [List.mapM_nil]
  cases p
  simp only at hEnums hStructs hTabs hMaps hAliases hConsts
  simp only [hEnums, hStructs, hTabs, hMaps, hAliases, hConsts]
  rfl

private theorem elaborate_prog_of_pieces {p : Aiur.Generic.Program G}
    (hAc : Aiur.Generic.Consts.checkAcyclic p = .ok ())
    (hExp : Aiur.Generic.expandAliases p = .ok p)
    (hDup1 : Aiur.findDuplicate (p.functions.map (·.name) ++ p.maps.map (·.name)) [] = none)
    (hDup2 : Aiur.findDuplicate (p.enums.map (·.name)) [] = none)
    (hStructs : p.structs = [])
    (hConsts : p.consts = [])
    (hEnums : p.enums = [{ name := "Prog::E33", constructors := [{ name := "C2", fields := [] }] }])
    (hEnumsRest :
      (do
        let decls ← Aiur.Generic.collectEnums p [] 1024 [] ["Prog::E33"]
        (Aiur.checkDeclarations decls).mapError toString) = .ok ())
    (hFns : ∀ func ∈ p.functions,
      Aiur.Generic.checkIdentifier func.name = .ok () ∧
      Aiur.Generic.checkParams func.typeParams = .ok () ∧
      Aiur.findDuplicate (func.params.map Prod.fst) [] = none ∧
      (func.params.map Prod.snd ++ [func.result]).forM (Aiur.Generic.checkType p func.typeParams) = .ok () ∧
      Aiur.Generic.elaborateExpr p func.typeParams func.params func.body func.result true = .ok func.body)
    (hTabs : p.tables = fibQualProg.tables)
    (hT0 : ((List.range 256).all fun (x : Nat) =>
      match Aiur.Generic.elaborateExpr p [] [] (.tuple [.literal (x : G)]) (.tuple [.field]) with
      | .ok e => exprEq e (.tuple [.literal (x : G)])
      | .error _ => false) = true)
    (hT1 : (match Aiur.Generic.elaborateExpr p [] [] (.tuple []) (.tuple []) with
      | .ok e => exprEq e (.tuple [])
      | .error _ => false) = true)
    (hMaps : p.maps = fibQualProg.maps)
    (hGC : Aiur.Generic.checkGenericCycles p = .ok ())
    (hIC : Aiur.Generic.checkInlineCycles p = .ok ()) :
    Aiur.Generic.elaborate p = .ok p := by
  have hIdE : Aiur.Generic.checkIdentifier "Prog::E33" = .ok () := checkId_ok rfl (by decide)
  have hIdC : Aiur.Generic.checkIdentifier "C2" = .ok () := checkId_ok rfl (by decide)
  have hIdChk : Aiur.Generic.checkIdentifier "U8Byte::check" = .ok () := checkId_ok rfl (by decide)
  have hcp0 : Aiur.Generic.checkParams [] = .ok () := rfl
  have hfdC : Aiur.findDuplicate ["C2"] [] = none := by decide
  have hsym : (Aiur.Generic.Instance.mk "Prog::E33" []).symbol = "Prog::E33" := rfl
  have hTabsOk :
      (p.tables.mapM fun (t : Aiur.Generic.Table G) => do
        Aiur.Generic.checkType p [] t.rowType
        Aiur.Generic.checkPointerFree p s!"table '{t.name}'" 1024 [] t.rowType
        let rows ← t.rows.mapM fun row => Aiur.Generic.elaborateExpr p [] [] row t.rowType
        return { t with rows }) = .ok p.tables := by
    have hctF : Aiur.Generic.checkType p [] .field = .ok () := by
      unfold Aiur.Generic.checkType; rfl
    have hct0 : Aiur.Generic.checkType p [] (.tuple [.field]) = .ok () := by
      unfold Aiur.Generic.checkType
      simp only [List.forIn_cons, List.forIn_nil, hctF, bind, Except.bind, pure, Except.pure]
    have hct1 : Aiur.Generic.checkType p [] (.tuple []) = .ok () := by
      unfold Aiur.Generic.checkType; simp only [List.forIn_nil, bind, Except.bind, pure, Except.pure]
    have hpf0 : Aiur.Generic.checkPointerFree p "table 'U8Byte::byte_inputs'" 1024 [] (.tuple [.field]) = .ok () := rfl
    have hpf1 : Aiur.Generic.checkPointerFree p "table 'U8Byte::byte_units'" 1024 [] (.tuple []) = .ok () := rfl
    rw [hTabs]
    dsimp only [fibQualProg]
    simp only [List.mapM_cons, List.mapM_nil,
      show (toString "table '" ++ toString "U8Byte::byte_inputs" ++ toString "'") =
        "table 'U8Byte::byte_inputs'" from rfl,
      show (toString "table '" ++ toString "U8Byte::byte_units" ++ toString "'") =
        "table 'U8Byte::byte_units'" from rfl,
      hct0, hct1, hpf0, hpf1,
      mapM_elaborate_byte_inputs_of_check p hT0, mapM_elaborate_byte_units_of_check p hT1,
      bind, Except.bind, pure, Except.pure]
  have hcit : Aiur.Generic.checkInlineType p 1024 [] (.named "Prog::E33" []) = .ok () := by
    unfold Aiur.Generic.checkInlineType
    simp only [Aiur.Generic.Program.findEnum?, Aiur.Generic.Program.nominals, hEnums, hStructs,
      List.map_nil, List.append_nil, List.find?, beq_self_eq_true, Aiur.Generic.arguments,
      List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rfl
  have hc1 : Aiur.Generic.checkType p [] .field = .ok () := by
    unfold Aiur.Generic.checkType; rfl
  have hc2 : Aiur.Generic.checkType p [] (.tuple []) = .ok () := by
    unfold Aiur.Generic.checkType; simp only [List.forIn_nil, bind, Except.bind, pure, Except.pure]
  have hp1 : Aiur.Generic.checkPointerFree p "map 'U8Byte::check'" 1024 [] .field = .ok () := rfl
  have hp2 : Aiur.Generic.checkPointerFree p "map 'U8Byte::check'" 1024 [] (.tuple []) = .ok () := rfl
  have hMaps' : p.maps =
      [⟨"U8Byte::check", [("x", .field)], .tuple [], "U8Byte::byte_inputs", "U8Byte::byte_units"⟩] := hMaps
  have hTabsFind1 :
      p.tables.find? (fun (t : Aiur.Generic.Table G) => t.name == "U8Byte::byte_inputs") =
        some ⟨"U8Byte::byte_inputs", .tuple [.field], u8ByteInputExprs⟩ := by
    rw [hTabs]; rfl
  have hTabsFind2 :
      p.tables.find? (fun (t : Aiur.Generic.Table G) => t.name == "U8Byte::byte_units") =
        some ⟨"U8Byte::byte_units", .tuple [], u8ByteUnitExprs⟩ := by
    rw [hTabs]; rfl
  unfold Aiur.Generic.elaborate
  simp only [bind, Except.bind, pure, Except.pure] at hTabsOk ⊢
  rw [hAc]; dsimp only
  rw [hExp]; dsimp only
  rw [hDup1]; dsimp only
  rw [hDup2]; dsimp only
  simp only [hStructs, hConsts, List.forIn_nil, pure, Except.pure]
  rw [hEnums]
  simp only [List.forIn_cons, List.forIn_nil, List.map_cons, List.map_nil, List.forM,
    hIdE, hIdC, hcp0, hfdC,
    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    show ("Prog::E33" == "Field") = false from rfl, hcit, hsym,
    bind, Except.bind, pure, Except.pure]
  cases hcol : Aiur.Generic.collectEnums p [] 1024 [] ["Prog::E33"] with
  | error e => simp [hcol, bind, Except.bind] at hEnumsRest
  | ok decls =>
    simp only [hcol, bind, Except.bind] at hEnumsRest ⊢
    rw [hEnumsRest]; dsimp only
    rw [mapM_ok_id (xs := p.functions) fun func hmem => by
      rcases hFns func hmem with ⟨h1, h2, h3, h4, h5⟩
      simp only [h1, h2, h3, h4, h5]]
    dsimp only
    rw [hTabsOk]; dsimp only
    rw [hMaps']
    simp only [List.forIn_cons, List.forIn_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.forM,
      hIdChk, hTabsFind1, hTabsFind2,
      show (toString "map '" ++ toString "U8Byte::check" ++ toString "'") = "map 'U8Byte::check'" from rfl,
      hc1, hc2, hp1, hp2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    have hpEq :
        ({ functions := p.functions,
           enums := [{ name := "Prog::E33", constructors := [{ name := "C2", fields := [] }] }],
           structs := [], tables := p.tables,
           maps := [⟨"U8Byte::check", [("x", .field)], .tuple [], "U8Byte::byte_inputs", "U8Byte::byte_units"⟩],
           aliases := p.aliases, consts := [] } : Aiur.Generic.Program G) = p := by
      rw [← hEnums, ← hStructs, ← hMaps', ← hConsts]
    rw [hpEq, hGC]; dsimp only
    rw [hIC]

private theorem elaborate_fibQualProg_ok : Aiur.Generic.elaborate fibQualProg = .ok fibQualProg := by
  have hIdM : Aiur.Generic.checkIdentifier "Prog::main0" = .ok () := checkId_ok rfl (by decide)
  have hIdF0 : Aiur.Generic.checkIdentifier "Prog::f0" = .ok () := checkId_ok rfl (by decide)
  have hIdF1 : Aiur.Generic.checkIdentifier "Prog::f1" = .ok () := checkId_ok rfl (by decide)
  have hIdU8 : Aiur.Generic.checkIdentifier "Prog::check_u8" = .ok () := checkId_ok rfl (by decide)
  have hIdU56 : Aiur.Generic.checkIdentifier "Prog::check_u56" = .ok () := checkId_ok rfl (by decide)
  have hExpFns :
      (fibQualProg.functions.mapM (Aiur.Generic.Aliases.expandFunction fibQualProg.nominals [] [])) =
        .ok fibQualProg.functions := by
    have hchk :
        (fibQualFns.all fun (func : Aiur.Generic.Function G) =>
          match Aiur.Generic.Aliases.expandFunction fibQualProg.nominals [] [] func with
          | .ok f' => fnEq f' func
          | .error _ => false) = true := by
      decide +kernel
    have h := mapM_ok_eq (xs := fibQualFns)
      (f := Aiur.Generic.Aliases.expandFunction fibQualProg.nominals [] []) (g := id) fun func hmem => by
      have h1 := List.all_eq_true.mp hchk func hmem
      cases hr : Aiur.Generic.Aliases.expandFunction fibQualProg.nominals [] [] func with
      | error e => rw [hr] at h1; cases h1
      | ok f' => rw [hr] at h1; exact congrArg Except.ok (fnEq_sound h1)
    change (fibQualFns.mapM (Aiur.Generic.Aliases.expandFunction fibQualProg.nominals [] [])) = .ok fibQualFns
    simpa only [List.map_id] using h
  have hExp : Aiur.Generic.expandAliases fibQualProg = .ok fibQualProg :=
    expandAliases_of_pieces hExpFns rfl rfl rfl rfl rfl rfl
  have hFnsOk : ∀ func ∈ fibQualProg.functions,
      Aiur.Generic.checkIdentifier func.name = .ok () ∧
      Aiur.Generic.checkParams func.typeParams = .ok () ∧
      Aiur.findDuplicate (func.params.map Prod.fst) [] = none ∧
      (func.params.map Prod.snd ++ [func.result]).forM
        (Aiur.Generic.checkType fibQualProg func.typeParams) = .ok () ∧
      Aiur.Generic.elaborateExpr fibQualProg func.typeParams func.params func.body func.result true =
        .ok func.body := by
    intro func hmem
    have hbody := elaborate_fibQualProg_fn_all func hmem
    have h1 : Aiur.Generic.checkIdentifier func.name = .ok () := by
      dsimp only [fibQualProg, fibQualFns, fibQualFnsNat] at hmem
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨f0, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact hIdM
      · exact hIdF0
      · exact hIdF1
      · exact hIdU8
      · exact hIdU56
    have h2 : (do
        Aiur.Generic.checkParams func.typeParams
        if let some n := Aiur.findDuplicate (func.params.map Prod.fst) [] then
          throw s!"duplicate parameter '{n}'"
        (func.params.map Prod.snd ++ [func.result]).forM
          (Aiur.Generic.checkType fibQualProg func.typeParams)) = .ok () := by
      have hall : (fibQualFns.all fun (fn0 : Aiur.Generic.Function G) =>
          match (do
            Aiur.Generic.checkParams fn0.typeParams
            if let some n := Aiur.findDuplicate (fn0.params.map Prod.fst) [] then
              throw s!"duplicate parameter '{n}'"
            (fn0.params.map Prod.snd ++ [fn0.result]).forM
              (Aiur.Generic.checkType fibQualProg fn0.typeParams)) with
          | .ok () => true | .error _ => false) = true := by decide +kernel
      have hfn := List.all_eq_true.mp hall func hmem
      cases hr : (do
        Aiur.Generic.checkParams func.typeParams
        if let some n := Aiur.findDuplicate (func.params.map Prod.fst) [] then
          throw s!"duplicate parameter '{n}'"
        (func.params.map Prod.snd ++ [func.result]).forM
          (Aiur.Generic.checkType fibQualProg func.typeParams)) with
      | ok u => cases u; rfl
      | error e => rw [hr] at hfn; cases hfn
    simp only [bind, Except.bind] at h2
    cases hp : Aiur.Generic.checkParams func.typeParams with
    | error e => rw [hp] at h2; cases h2
    | ok u =>
      cases u
      rw [hp] at h2
      cases hd : Aiur.findDuplicate (func.params.map Prod.fst) [] with
      | some n => rw [hd] at h2; cases h2
      | none =>
        rw [hd] at h2
        exact ⟨h1, rfl, rfl, h2, hbody⟩
  refine elaborate_prog_of_pieces
    (by decide +kernel) hExp
    (by decide) (by decide) rfl rfl rfl (by decide +kernel) hFnsOk rfl
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

private theorem elaborate_fibQualProg_static_ok :
    Aiur.Generic.elaborate { fibQualProg with functions := [] } =
      .ok { fibQualProg with functions := [] } :=
  elaborate_prog_of_pieces
    (by decide +kernel)
    (expandAliases_of_pieces rfl rfl rfl rfl rfl rfl rfl)
    (by decide) (by decide) rfl rfl rfl (by decide +kernel) (fun _ h => nomatch h) rfl
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem fibGenericPrepare_ok : Aiur.Generic.prepare fibQualProg = .ok fibSource := by
  unfold Aiur.Generic.prepare
  have hLoad :
      (forIn fibQualProg.functions PUnit.unit fun (func : Aiur.Generic.Function G) _ => do
        Aiur.Generic.checkLoadPatterns fibQualProg func.name func.body
        pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    decide +kernel
  have hPT : Aiur.Generic.prepareTemplates { fibQualProg with functions := [] } =
      .ok { fibQualProg with functions := [] } := by
    unfold Aiur.Generic.prepareTemplates
    have hEC : Aiur.Generic.expandConsts { fibQualProg with functions := [] } =
        .ok { fibQualProg with functions := [] } := by
      have hc0 : (u8ByteInputExprs.mapM (Aiur.Generic.Consts.expandExpr [] [])) = .ok u8ByteInputExprs := by
        have h := mapM_ok_eq (xs := u8ByteInputExprs) (f := Aiur.Generic.Consts.expandExpr [] []) (g := id) fun r hr => by
          simp only [u8ByteInputExprs, List.mem_map] at hr
          obtain ⟨x, _, rfl⟩ := hr
          simp only [Aiur.Generic.Consts.expandExpr, List.mapM_cons, List.mapM_nil,
            bind, Except.bind, pure, Except.pure, id]
        simpa only [List.map_id] using h
      have hc1 : (u8ByteUnitExprs.mapM (Aiur.Generic.Consts.expandExpr [] [])) = .ok u8ByteUnitExprs := by
        have h := mapM_ok_eq (xs := u8ByteUnitExprs) (f := Aiur.Generic.Consts.expandExpr [] []) (g := id) fun r hr => by
          simp only [u8ByteUnitExprs, List.mem_replicate] at hr
          rw [hr.2]
          simp only [Aiur.Generic.Consts.expandExpr, List.mapM_nil, bind, Except.bind, pure, Except.pure, id]
        simpa only [List.map_id] using h
      have hcd : Aiur.Generic.Consts.checkDeclarations { fibQualProg with functions := [] } = .ok () := by decide
      have hrd : Aiur.Generic.Consts.resolveDeclarations { fibQualProg with functions := [] } = .ok [] := by
        unfold Aiur.Generic.Consts.resolveDeclarations
        simp only [hcd, bind, Except.bind]
        rfl
      unfold Aiur.Generic.expandConsts
      simp only [hrd, bind, Except.bind]
      unfold Aiur.Generic.Consts.expandProgram
      dsimp only [fibQualProg]
      simp only [List.mapM_cons, List.mapM_nil, hc0, hc1, bind, Except.bind, pure, Except.pure]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hEC]; dsimp only
    rw [elaborate_fibQualProg_static_ok]; dsimp only
    rfl
  have hSP : Aiur.Generic.staticProgram { fibQualProg with functions := [] } = .ok fibStaticTables := by
    unfold Aiur.Generic.staticProgram
    have hrows0 :
        (u8ByteInputExprs.mapM Aiur.Generic.constantOfSource) = .ok u8ByteInputRows := by
      have h := mapM_ok_eq
        (xs := u8ByteInputExprs)
        (f := Aiur.Generic.constantOfSource)
        (g := fun e => match e with | .tuple [.literal v] => .tuple [.field v] | _ => .tuple [])
        (by
          intro row hmem
          simp only [u8ByteInputExprs, List.mem_map] at hmem
          obtain ⟨x, _, rfl⟩ := hmem
          simp only [Aiur.Generic.constantOfSource, List.mapM_cons, List.mapM_nil,
            bind, Except.bind, pure, Except.pure])
      rw [h]
      simp only [u8ByteInputExprs, u8ByteInputRows, List.map_map, Function.comp_def]
    have hrows1 :
        (u8ByteUnitExprs.mapM Aiur.Generic.constantOfSource) = .ok u8ByteUnitRows := by
      have h := mapM_ok_eq
        (xs := u8ByteUnitExprs)
        (f := Aiur.Generic.constantOfSource)
        (g := fun _ => (Aiur.Value.tuple [] : Aiur.Constant G))
        (by
          intro row hmem
          simp only [u8ByteUnitExprs, List.mem_replicate] at hmem
          rw [hmem.2]
          simp only [Aiur.Generic.constantOfSource, List.mapM_nil, bind, Except.bind, pure, Except.pure])
      rw [h]
      simp only [u8ByteUnitExprs, u8ByteUnitRows, List.map_replicate]
    have hce : Aiur.Generic.collectEnums { fibQualProg with functions := [] } [] 1024 [] [] = .ok [] := rfl
    dsimp only [fibQualProg, fibStaticTables]
    simp only [List.mapM_cons, List.mapM_nil, hrows0, hrows1,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, Aiur.Generic.Ty.toCore, Aiur.Generic.coreTypeNames,
      bind, Except.bind, pure, Except.pure]
    change (match Aiur.Generic.collectEnums { fibQualProg with functions := [] } [] 1024 [] [] with
      | Except.error err => Except.error err
      | Except.ok enums => Except.ok { functions := [], enums := enums, tables := fibStaticTables.tables, maps := fibStaticTables.maps }) =
      Except.ok fibStaticTables
    rw [hce]; rfl
  simp only [bind, Except.bind, pure, Except.pure] at hLoad ⊢
  rw [elaborate_fibQualProg_ok]; dsimp only
  rw [hLoad]; dsimp only
  rw [hPT]; dsimp only
  rw [hSP]; dsimp only
  simp only [fibStaticTables_tc, ↓reduceDIte]
  rfl

-- `Modules.splitPath` helper proofs for concrete paths in `fibSpecMod`.
private theorem splitPath_u8check : Modules.splitPath "U8Byte::check" = ["U8Byte", "check"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_main0 : Modules.splitPath "Prog::main0" = ["Prog", "main0"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_f0 : Modules.splitPath "f0" = ["f0"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_f1 : Modules.splitPath "f1" = ["f1"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_check_u56 : Modules.splitPath "check_u56" = ["check_u56"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_byte_inputs : Modules.splitPath "byte_inputs" = ["byte_inputs"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private theorem splitPath_byte_units : Modules.splitPath "byte_units" = ["byte_units"] := by
  unfold Modules.splitPath; dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

private def fibU8ProgQual : Aiur.Generic.Program G :=
  { functions := [], tables := fibQualProg.tables, maps := fibQualProg.maps }

private def fibProgOnlyQual : Aiur.Generic.Program G :=
  { fibQualProg with tables := [], maps := [] }

private def fibU8Lookup : Modules.Access → String → Except String String
  | _, path =>
    if path == "byte_inputs" then .ok "U8Byte::byte_inputs"
    else if path == "byte_units" then .ok "U8Byte::byte_units"
    else .error "unused"

private theorem fib_u8_relocated :
    Modules.rewrite (Modules.Ref.mk "U8Byte" []).symbol fibU8Lookup
      (TypedLower.u8ByteProgram.map Nat.cast : Aiur.Generic.Program G) = Except.ok fibU8ProgQual := by
  have hmap0 :
      (List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → G))
        (List.map (fun (x : Nat) => (Aiur.Generic.Expr.tuple [.literal x] : Aiur.Generic.Expr Nat)) (List.range 256))) =
      u8ByteInputExprs := by
    simp only [u8ByteInputExprs, List.map_map, Function.comp_def, Aiur.Generic.Expr.map, List.map_cons, List.map_nil]
  have hmap1 :
      (List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → G))
        (List.replicate 256 (Aiur.Generic.Expr.tuple [] : Aiur.Generic.Expr Nat))) =
      u8ByteUnitExprs := by
    simp only [u8ByteUnitExprs, List.map_replicate, Aiur.Generic.Expr.map, List.map_nil]
  have hre0 :
      (u8ByteInputExprs.mapM (Modules.reexpr fibU8Lookup [])) =
      Except.ok u8ByteInputExprs := by
    have h := mapM_ok_eq
      (xs := u8ByteInputExprs)
      (f := Modules.reexpr fibU8Lookup [])
      (g := id)
      (by
        intro r hr
        simp only [u8ByteInputExprs, List.mem_map] at hr
        obtain ⟨x, _, rfl⟩ := hr
        simp only [Modules.reexpr, List.attach_cons, List.attach_nil, List.map_nil,
          List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure, id])
    simpa only [List.map_id] using h
  have hre1 :
      (u8ByteUnitExprs.mapM (Modules.reexpr fibU8Lookup [])) =
      Except.ok u8ByteUnitExprs := by
    have h := mapM_ok_eq
      (xs := u8ByteUnitExprs)
      (f := Modules.reexpr fibU8Lookup [])
      (g := id)
      (by
        intro r hr
        simp only [u8ByteUnitExprs, List.mem_replicate] at hr
        rw [hr.2]
        simp only [Modules.reexpr, List.attach_nil, List.mapM_nil, bind, Except.bind, pure, Except.pure, id])
    simpa only [List.map_id] using h
  have hrtF : Modules.retype (fibU8Lookup .type) .field = .ok .field := by
    unfold Modules.retype; rfl
  have hrt0 : Modules.retype (fibU8Lookup .type) (.tuple [.field]) = .ok (.tuple [.field]) := by
    unfold Modules.retype
    simp only [List.attach_cons, List.attach_nil, List.map_nil, List.mapM_cons, List.mapM_nil, hrtF,
      bind, Except.bind, pure, Except.pure]
  have hrt1 : Modules.retype (fibU8Lookup .type) (.tuple []) = .ok (.tuple []) := by
    unfold Modules.retype
    simp only [List.attach_nil, List.mapM_nil, bind, Except.bind, pure, Except.pure]
  have hsymU : (Modules.Ref.mk "U8Byte" []).symbol = "U8Byte" := by simp [Modules.Ref.symbol]
  unfold Modules.rewrite fibU8ProgQual
  dsimp only [TypedLower.u8ByteProgram, fibQualProg, Aiur.Generic.Program.map, Modules.rename]
  simp only [hsymU, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    hmap0, hmap1, hre0, hre1, hrt0, hrt1, hrtF, fibU8Lookup,
    beq_self_eq_true, show ("byte_units" == "byte_inputs") = false from rfl, ↓reduceIte,
    Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
  rfl

private def fibProgLookup : Modules.Access → String → Except String String
  | _, path =>
    if path == "f0" then .ok "Prog::f0"
    else if path == "f1" then .ok "Prog::f1"
    else if path == "check_u56" then .ok "Prog::check_u56"
    else if path == "U8Byte::check" then .ok "U8Byte::check"
    else .error "unused"

private theorem fib_prog_relocated :
    Modules.rewrite (Modules.Ref.mk "Prog" []).symbol fibProgLookup
      (fibSpecProgram.map Nat.cast : Aiur.Generic.Program G) = Except.ok fibProgOnlyQual := by
  have hchk :
      (match Modules.rewrite (Modules.Ref.mk "Prog" []).symbol fibProgLookup
          (fibSpecProgram.map Nat.cast : Aiur.Generic.Program G) with
      | .ok p =>
        listEqBy fnEq p.functions fibProgOnlyQual.functions &&
        listEqBy enumDeclEq p.enums fibProgOnlyQual.enums &&
        p.structs.isEmpty && p.tables.isEmpty && p.maps.isEmpty &&
        p.aliases.isEmpty && p.consts.isEmpty
      | .error _ => false) = true := by
    decide +kernel
  cases hr : Modules.rewrite (Modules.Ref.mk "Prog" []).symbol fibProgLookup
      (fibSpecProgram.map Nat.cast : Aiur.Generic.Program G) with
  | error e => rw [hr] at hchk; cases hchk
  | ok p =>
    rw [hr] at hchk
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hf, he⟩, hs⟩, ht⟩, hm⟩, ha⟩, hc⟩ := hchk
    have hf' := listEqBy_sound (fun _ _ => fnEq_sound) hf
    have he' := listEqBy_sound (fun _ _ => enumDeclEq_sound) he
    cases p
    simp only at hf' he' hs ht hm ha hc
    simp only [Except.ok.injEq, fibProgOnlyQual, fibQualProg] at hf' he' ⊢
    simp only [hf', he', hs, ht, hm, ha, hc]

private theorem ref_contains_of_refl {r : Modules.Ref} {xs : List Modules.Ref}
    (hmem : r ∈ xs) (hrefl : ∀ x : Modules.Ref, (x == x) = true) : xs.contains r = true := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.contains_cons, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Or.inl (hrefl r)
    · exact Or.inr (ih htl)

/-- Concrete `Modules.Assembly` for `fibSpecMod` (given BEq reflexivity for `Modules.Ref`). -/
def fibAssembly (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) : Modules.Assembly fibSpecMod where
  instances := [.mk "U8Byte" [], .mk "Prog" []]
  fragments := {
    values := [
      { key := .mk "U8Byte" []
        decl := { name := "U8Byte", body := .definitions { program := TypedLower.u8ByteProgram.map Nat.cast } }
        definitions := { program := TypedLower.u8ByteProgram.map Nat.cast }
        found := rfl
        body := rfl
        arity := rfl
        names := {
          lookup := fibU8Lookup
          valid := fun _ path name hok => by
            have hsymU : (Modules.Ref.mk "U8Byte" []).symbol = "U8Byte" := by simp [Modules.Ref.symbol]
            have hclU : ([Modules.Ref.mk "U8Byte" [], Modules.Ref.mk "Prog" []]).contains (.mk "U8Byte" []) = true :=
              ref_contains_of_refl (by simp) hRefRefl
            unfold fibU8Lookup at hok
            cases hbi : (path == "byte_inputs") with
            | true =>
              have hp : path = "byte_inputs" := beq_iff_eq.mp hbi; subst hp
              simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              refine ⟨.mk "U8Byte" [], ?_, hclU⟩
              simpa [Modules.rename, hsymU] using
                (Modules.NameDenotes.local (p := fibSpecMod) (owner := .mk "U8Byte" []) (bindings := [])
                  splitPath_byte_inputs)
            | false =>
              simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hok
              cases hbu : (path == "byte_units") with
              | true =>
                have hp : path = "byte_units" := beq_iff_eq.mp hbu; subst hp
                simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                refine ⟨.mk "U8Byte" [], ?_, hclU⟩
                simpa [Modules.rename, hsymU] using
                  (Modules.NameDenotes.local (p := fibSpecMod) (owner := .mk "U8Byte" []) (bindings := [])
                    splitPath_byte_units)
              | false => simp [hbu] at hok
        }
        program := fibU8ProgQual
        relocated := fib_u8_relocated },
      { key := .mk "Prog" []
        decl := { name := "Prog", body := .definitions { program := fibSpecProgram.map Nat.cast } }
        definitions := { program := fibSpecProgram.map Nat.cast }
        found := rfl
        body := rfl
        arity := rfl
        names := {
          lookup := fibProgLookup
          valid := fun _ path name hok => by
            have hsymP : (Modules.Ref.mk "Prog" []).symbol = "Prog" := by simp [Modules.Ref.symbol]
            have hsymU : (Modules.Ref.mk "U8Byte" []).symbol = "U8Byte" := by simp [Modules.Ref.symbol]
            have hclP : ([Modules.Ref.mk "U8Byte" [], Modules.Ref.mk "Prog" []]).contains (.mk "Prog" []) = true :=
              ref_contains_of_refl (by simp) hRefRefl
            have hclU : ([Modules.Ref.mk "U8Byte" [], Modules.Ref.mk "Prog" []]).contains (.mk "U8Byte" []) = true :=
              ref_contains_of_refl (by simp) hRefRefl
            unfold fibProgLookup at hok
            cases hf0 : (path == "f0") with
            | true =>
              have hp : path = "f0" := beq_iff_eq.mp hf0; subst hp
              simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              refine ⟨.mk "Prog" [], ?_, hclP⟩
              simpa [Modules.rename, hsymP] using
                (Modules.NameDenotes.local (p := fibSpecMod) (owner := .mk "Prog" []) (bindings := []) splitPath_f0)
            | false =>
              simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hok
              cases hf1 : (path == "f1") with
              | true =>
                have hp : path = "f1" := beq_iff_eq.mp hf1; subst hp
                simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                refine ⟨.mk "Prog" [], ?_, hclP⟩
                simpa [Modules.rename, hsymP] using
                  (Modules.NameDenotes.local (p := fibSpecMod) (owner := .mk "Prog" []) (bindings := []) splitPath_f1)
              | false =>
                simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hok
                cases hchk : (path == "check_u56") with
                | true =>
                  have hp : path = "check_u56" := beq_iff_eq.mp hchk; subst hp
                  simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                  refine ⟨.mk "Prog" [], ?_, hclP⟩
                  simpa [Modules.rename, hsymP] using
                    (Modules.NameDenotes.local (p := fibSpecMod) (owner := .mk "Prog" []) (bindings := []) splitPath_check_u56)
                | false =>
                  simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hok
                  cases hu8 : (path == "U8Byte::check") with
                  | true =>
                    have hp : path = "U8Byte::check" := beq_iff_eq.mp hu8; subst hp
                    simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                    refine ⟨.mk "U8Byte" [], ?_, hclU⟩
                    have hq : Modules.NameDenotes fibSpecMod (.mk "Prog" []) [] "U8Byte::check"
                        (.mk "U8Byte" []) (Modules.rename (Modules.Ref.mk "U8Byte" []).symbol "check") :=
                      .qualified (ref := .mk "U8Byte" []) (member := "check")
                        (by simpa [hsymU] using splitPath_u8check)
                        (.definitions
                          (decl := { name := "U8Byte", body := .definitions { program := TypedLower.u8ByteProgram.map Nat.cast } })
                          (definitions := { program := TypedLower.u8ByteProgram.map Nat.cast })
                          rfl rfl .nil rfl)
                    simpa [Modules.rename, hsymU] using hq
                  | false => simp [hu8] at hok
        }
        program := fibProgOnlyQual
        relocated := fib_prog_relocated }
    ]
    covers := rfl
  }
  program := fibQualProg
  assembled := by
    dsimp only [Modules.combine, Modules.append, fibU8ProgQual, fibProgOnlyQual, List.foldl]
    have hcomb : ∀ (p : Aiur.Generic.Program G),
        { functions := ([] ++ []) ++ p.functions
          enums := ([] ++ []) ++ p.enums
          structs := ([] ++ []) ++ p.structs
          tables := ([] ++ p.tables) ++ []
          maps := ([] ++ p.maps) ++ []
          aliases := ([] ++ []) ++ p.aliases
          consts := ([] ++ []) ++ p.consts : Aiur.Generic.Program G } = p := fun ⟨_, _, _, _, _, _, _⟩ => by
      simp only [List.nil_append, List.append_nil]
    exact hcomb fibQualProg

/-- Concrete `Modules.Selection` resolving `"Prog::main0"` to `"Prog::main0"`. -/
def fibMainSelection (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Modules.Selection fibSpecMod (fibAssembly hRefRefl).instances where
  external := "Prog::main0"
  resolved := {
    target := .mk "Prog" []
    name := "Prog::main0"
    denotes := by
      have hsym : (Modules.Ref.mk "Prog" []).symbol = "Prog" := by simp [Modules.Ref.symbol]
      have hren : Modules.rename (Modules.Ref.mk "Prog" []).symbol "main0" = "Prog::main0" := by
        simp [Modules.rename, hsym]
      have hq : Modules.NameDenotes fibSpecMod (.mk "" []) [] "Prog::main0"
          (.mk "Prog" []) (Modules.rename (Modules.Ref.mk "Prog" []).symbol "main0") :=
        .qualified (ref := .mk "Prog" []) (member := "main0")
          (by simpa [hsym] using splitPath_main0)
          (.definitions
            (decl := { name := "Prog", body := .definitions { program := fibSpecProgram.map Nat.cast } })
            (definitions := { program := fibSpecProgram.map Nat.cast })
            rfl rfl .nil rfl)
      rwa [hren] at hq
    closed := ref_contains_of_refl (by simp [fibAssembly]) hRefRefl
  }

/-- Concrete `Modules.Prepared` for `fibSpecMod`. -/
def fibPreparedMod (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) : Modules.Prepared fibSpecMod :=
  ⟨⟨fibAssembly hRefRefl, fibSource, fibGenericPrepare_ok⟩, [fibMainSelection hRefRefl]⟩

private theorem u8Byte_lookupMap_ok {b : Nat} (hb : b < 256) :
    Aiur.lookupMap (Address := Nat) fibSource.tables "U8Byte::check" [.field (b : G)] = .ok (.tuple []) := by
  unfold Aiur.lookupMap
  dsimp only [fibSource, fibStaticTables, Aiur.Program.findMap?, List.find?]
  simp only [beq_self_eq_true, List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil,
    Aiur.Value.type, Aiur.Value.wellFormed, ne_eq, not_true_eq_false, Bool.not_true,
    bind, Except.bind, pure, Except.pure]
  have hconst : (Aiur.Value.tuple [.field (b : G)] : Aiur.Value G Nat).toConstant? =
      some (.tuple [.field (b : G)]) := by
    simp only [Aiur.Value.toConstant?, List.mapM_cons, List.mapM_nil, bind, Option.bind, pure,
      Functor.map, Option.map]
  have hrows :
      fibStaticTables.mapRows
        { name := "U8Byte::check", params := [("x", .field)], result := .tuple [],
          input := "U8Byte::byte_inputs", output := "U8Byte::byte_units" } =
      u8ByteInputRows.zip u8ByteUnitRows := by
    unfold Aiur.Program.mapRows Aiur.Program.findTable?
    dsimp only [fibStaticTables, List.find?]
    simp only [beq_self_eq_true, show ("U8Byte::byte_inputs" == "U8Byte::byte_units") = false from rfl]
  have hmemZip : ((Aiur.Value.tuple [.field (b : G)] : Aiur.Constant G), (Aiur.Value.tuple [] : Aiur.Constant G)) ∈
      u8ByteInputRows.zip u8ByteUnitRows := by
    have hlen : b < (u8ByteInputRows.zip u8ByteUnitRows).length := by
      simp only [List.length_zip, u8ByteInputRows, u8ByteUnitRows, List.length_map,
        List.length_range, List.length_replicate, Nat.min_self]; exact hb
    have hget : (u8ByteInputRows.zip u8ByteUnitRows)[b]'hlen =
        (.tuple [.field (b : G)], .tuple []) := by
      simp only [List.getElem_zip, u8ByteInputRows, u8ByteUnitRows, List.getElem_map,
        List.getElem_range, List.getElem_replicate]
    rw [← hget]
    exact List.getElem_mem hlen
  have hfind :
      (u8ByteInputRows.zip u8ByteUnitRows).find? (fun row => decide (row.1 = .tuple [.field (b : G)])) =
        some (.tuple [.field (b : G)], .tuple []) := by
    cases hf : (u8ByteInputRows.zip u8ByteUnitRows).find?
        (fun row => decide (row.1 = .tuple [.field (b : G)])) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf _ hmemZip
      simp at hnone
    | some pair =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some (p := fun row : Aiur.Constant G × Aiur.Constant G =>
        decide (row.1 = .tuple [.field (b : G)])) hf
      have h1 : pair.1 = .tuple [.field (b : G)] := of_decide_eq_true hpred
      have h2mem := (List.of_mem_zip hmem).2
      simp only [u8ByteUnitRows, List.mem_replicate] at h2mem
      rcases pair with ⟨p1, p2⟩
      dsimp only at h1 h2mem
      rw [h1, h2mem.2]
  rw [hconst]
  dsimp only
  have hrows' :
      Aiur.Program.mapRows
        { functions := [], enums := [],
          tables := [
            { name := "U8Byte::byte_inputs", rowType := .tuple [.field], rows := u8ByteInputRows },
            { name := "U8Byte::byte_units", rowType := .tuple [], rows := u8ByteUnitRows }
          ],
          maps := [
            { name := "U8Byte::check", params := [("x", .field)], result := .tuple [],
              input := "U8Byte::byte_inputs", output := "U8Byte::byte_units" }
          ] }
        { name := "U8Byte::check", params := [("x", .field)], result := .tuple [],
          input := "U8Byte::byte_inputs", output := "U8Byte::byte_units" } =
      u8ByteInputRows.zip u8ByteUnitRows := hrows
  rw [hrows', hfind]
  simp only [Aiur.Value.hasType, Aiur.Value.type, Aiur.Value.wellFormed,
    List.map_nil, List.all_nil, decide_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem u8ByteUnitRows_eq_range :
    u8ByteUnitRows = (List.range 256).map fun (_ : Nat) => (Aiur.Value.tuple [] : Aiur.Constant G) := by
  rw [List.map_const', List.length_range]; rfl

/-- **Unconditional `TypedWorld.checkTypedWorld` witness on `fibSource` for `Fib.fibTypedLowered`.** -/
theorem fibTypedWorld_source_ok :
    TypedWorld.checkTypedWorld fibSource Fib.fibTypedLowered.lowered = true := by
  unfold TypedWorld.checkTypedWorld
  rw [fibTypedLowered_tier_and_program.1, fibTypedLowered_tier_and_program.2]
  dsimp only
  have htab : TypedWorld.checkU8ByteTable fibSource = true := by
    unfold TypedWorld.checkU8ByteTable World.checkNoFunction World.checkMap World.checkTable
    dsimp only [fibSource, fibStaticTables, Aiur.Program.findTable?, Aiur.Program.findMap?,
      Aiur.Generic.Program.findFunction?, List.find?]
    simp only [Bool.and_eq_true, beq_self_eq_true,
      show ("U8Byte::byte_inputs" == "U8Byte::byte_units") = false from rfl,
      decide_eq_true_eq]
    exact ⟨⟨⟨by decide, by decide⟩, rfl⟩, u8ByteUnitRows_eq_range⟩
  have hfns : World.checkFunctions fibSource fibSpecProgram = true := by decide +kernel
  simp only [htab, hfns, Bool.and_self]

/-! ## Section 3: Concrete Compiled Circuits, Physical Deduplication, Depth-Grouped Plan & `TypedCert` -/

private def fibMain0Core : Aiur.Function G := {
  name := "Prog::main0"
  params := [("x0", .field)]
  result := .field
  body := .call "Prog::f0" [
    .letValue .wildcard (.call "Prog::check_u56" [.var "x0"]) (.var "x0")]
}

private def fibF0Core : Aiur.Function G := {
  name := "Prog::f0"
  params := [("l0", .field)]
  result := .field
  body := .call "Prog::f1" [.var "l0"]
}

private def fibF1Core : Aiur.Function G := {
  name := "Prog::f1"
  params := [("l1", .field)]
  result := .field
  body := .matchValue (.var "l1") [
    (.literal 0, .literal 0),
    (.wildcard,
      .letValue (.bind "l2") (.binary .sub (.var "l1") (.literal 1))
        (.matchValue (.var "l2") [
          (.literal 0, .literal 1),
          (.wildcard,
            .letValue (.bind "l3") (.binary .sub (.var "l1") (.literal 2))
              (.letValue (.bind "l4") (.call "Prog::f1" [.var "l3"])
                (.letValue (.bind "l5") (.binary .sub (.var "l1") (.literal 1))
                  (.letValue (.bind "l6") (.call "Prog::f1" [.var "l5"])
                    (.letValue (.bind "l8")
                      (.letValue (.bind "l7") (.binary .add (.var "l4") (.var "l6"))
                        (.letValue .wildcard (.call "Prog::check_u56" [.var "l7"]) (.var "l7")))
                      (.var "l8"))))))
        ]))
  ]
}

private def fibCheckU56Core : Aiur.Function G := {
  name := "Prog::check_u56"
  params := [("x", .field)]
  result := .tuple []
  body :=
    .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.tuple [.field, .field, .field, .field, .field, .field, .field, .field])
        (.var "x") "bytes_le")
      (.letValue .wildcard (.call "U8Byte::check" [.var "b0"])
        (.letValue .wildcard (.call "U8Byte::check" [.var "b1"])
          (.letValue .wildcard (.call "U8Byte::check" [.var "b2"])
            (.letValue .wildcard (.call "U8Byte::check" [.var "b3"])
              (.letValue .wildcard (.call "U8Byte::check" [.var "b4"])
                (.letValue .wildcard (.call "U8Byte::check" [.var "b5"])
                  (.letValue .wildcard (.call "U8Byte::check" [.var "b6"])
                    (.letValue .wildcard
                      (.letValue (.tuple [.bind "$assertLeft", .bind "$assertRight"])
                        (.tuple [.var "b7", .literal 0])
                        (.assertEq { message := some "u56: top byte must be zero" }
                          (.var "$assertLeft") (.var "$assertRight")))
                      (.letValue .wildcard
                        (.letValue (.tuple [.bind "$assertLeft", .bind "$assertRight"])
                          (.tuple [
                            .binary .add (.var "b0")
                              (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                                (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                                  (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
                                    (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
                                      (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
                                        (.binary .mul (.literal 281474976710656) (.var "b6"))))))),
                            .var "x"])
                          (.assertEq { message := some "u56: bytes do not recompose" }
                            (.var "$assertLeft") (.var "$assertRight")))
                        (.tuple []))))))))))
}

/-- Core specialized Aiur program for `K1.fib` (`Prog::main0`, `Prog::f0`, `Prog::f1`, `Prog::check_u56`). -/
def fibCoreProgram : Aiur.Program G := {
  tables := fibStaticTables.tables
  maps := fibStaticTables.maps
  functions := [fibMain0Core, fibF0Core, fibF1Core, fibCheckU56Core]
}

theorem fibCoreProgram_tc : Aiur.typecheck fibCoreProgram = .ok () := by
  unfold Aiur.typecheck
  have hdecl : (Aiur.checkDeclarations fibCoreProgram.enums).mapError Aiur.CheckError.invalidDeclarations = .ok () := rfl
  have hdup : Aiur.findDuplicate (fibCoreProgram.functions.map (·.name) ++ fibCoreProgram.maps.map (·.name)) [] = none := by
    decide
  have htabs : Aiur.checkTables fibCoreProgram = .ok () :=
    (Aiur.checkTables_eq_of_fields (p := fibStaticTables) (q := fibCoreProgram) rfl rfl rfl).trans
      fibStaticTables_checkTables
  have hfns : (forIn fibCoreProgram.functions PUnit.unit fun (func : Aiur.Function G) _ => do
      Aiur.checkFunction fibCoreProgram func
      pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    decide +kernel
  simp only [bind, Except.bind, pure, Except.pure] at hfns ⊢
  rw [hdecl, hdup, htabs, hfns]

private theorem fib_prep_expr_all :
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualProg.functions[0]).body =
      .ok (fibQualProg.functions[0]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualProg.functions[1]).body =
      .ok (fibQualProg.functions[1]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualProg.functions[2]).body =
      .ok (fibQualProg.functions[2]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualProg.functions[4]).body =
      .ok (fibQualProg.functions[4]).body) := by
  change
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualFns[0]).body = .ok (fibQualFns[0]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualFns[1]).body = .ok (fibQualFns[1]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualFns[2]).body = .ok (fibQualFns[2]).body) ∧
    (Generic.Preparation.expression fibQualProg 1 [] (fibQualFns[4]).body = .ok (fibQualFns[4]).body)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Generic.Preparation.expression, Generic.Preparation.pattern,
      pure, Except.pure, bind, Except.bind]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Generic.Preparation.expression, pure, Except.pure, bind, Except.bind]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Generic.Preparation.expression, Generic.Preparation.pattern,
      pure, Except.pure, bind, Except.bind]
  · simp [fibQualFns, fibQualFnsNat, fibCheckU56GenericBody,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      Generic.Preparation.expression, Generic.Preparation.pattern, Generic.Builtin.subst,
      pure, Except.pure, bind, Except.bind]

private theorem fib_ctrl_all :
    (Generic.ControlLower.function (fibQualProg.functions[0]).body ((fibQualProg.functions[0]).params.map Prod.fst) =
      .ok (fibQualProg.functions[0]).body) ∧
    (Generic.ControlLower.function (fibQualProg.functions[1]).body ((fibQualProg.functions[1]).params.map Prod.fst) =
      .ok (fibQualProg.functions[1]).body) ∧
    (Generic.ControlLower.function (fibQualProg.functions[2]).body ((fibQualProg.functions[2]).params.map Prod.fst) =
      .ok (fibQualProg.functions[2]).body) ∧
    (Generic.ControlLower.function (fibQualProg.functions[4]).body ((fibQualProg.functions[4]).params.map Prod.fst) =
      .ok (fibQualProg.functions[4]).body) := by
  change
    (Generic.ControlLower.function (fibQualFns[0]).body ((fibQualFns[0]).params.map Prod.fst) = .ok (fibQualFns[0]).body) ∧
    (Generic.ControlLower.function (fibQualFns[1]).body ((fibQualFns[1]).params.map Prod.fst) = .ok (fibQualFns[1]).body) ∧
    (Generic.ControlLower.function (fibQualFns[2]).body ((fibQualFns[2]).params.map Prod.fst) = .ok (fibQualFns[2]).body) ∧
    (Generic.ControlLower.function (fibQualFns[4]).body ((fibQualFns[4]).params.map Prod.fst) = .ok (fibQualFns[4]).body)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Generic.ControlLower.function, Generic.ControlLower.hasControl, pure, Except.pure]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Generic.ControlLower.function, Generic.ControlLower.hasControl, pure, Except.pure]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Generic.ControlLower.function, Generic.ControlLower.hasControl, pure, Except.pure]
  · simp [fibQualFns, fibQualFnsNat, fibCheckU56GenericBody,
      Aiur.Generic.Expr.map,
      Generic.ControlLower.function, Generic.ControlLower.hasControl, pure, Except.pure]

private theorem fib_lowerSafe_all :
    ((fibQualProg.functions[0]).body.lowerSafe []) ∧
    ((fibQualProg.functions[1]).body.lowerSafe []) ∧
    ((fibQualProg.functions[2]).body.lowerSafe []) ∧
    ((fibQualProg.functions[4]).body.lowerSafe []) := by
  change
    ((fibQualFns[0]).body.lowerSafe []) ∧
    ((fibQualFns[1]).body.lowerSafe []) ∧
    ((fibQualFns[2]).body.lowerSafe []) ∧
    ((fibQualFns[4]).body.lowerSafe [])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Generic.Expr.lowerSafe, Generic.PatternLowering.LetSafe,
      Generic.Pattern.toCore?]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Generic.Expr.lowerSafe]
  · simp [fibQualFns, fibQualFnsNat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Generic.Expr.lowerSafe, Generic.PatternLowering.LetSafe,
      Generic.PatternLowering.MatchSafe, Generic.Pattern.toCore?]
  · simp [fibQualFns, fibQualFnsNat, fibCheckU56GenericBody,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      Generic.Expr.lowerSafe, Generic.PatternLowering.LetSafe, Generic.Pattern.toCore?]

private theorem fib_lowerBody_all :
    ((fibQualProg.functions[0]).body.lower [] = fibMain0Core.body) ∧
    ((fibQualProg.functions[1]).body.lower [] = fibF0Core.body) ∧
    ((fibQualProg.functions[2]).body.lower [] = fibF1Core.body) ∧
    ((fibQualProg.functions[4]).body.lower [] = fibCheckU56Core.body) := by
  change
    ((fibQualFns[0]).body.lower [] = fibMain0Core.body) ∧
    ((fibQualFns[1]).body.lower [] = fibF0Core.body) ∧
    ((fibQualFns[2]).body.lower [] = fibF1Core.body) ∧
    ((fibQualFns[4]).body.lower [] = fibCheckU56Core.body)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fibQualFns, fibQualFnsNat, fibMain0Core,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Generic.Expr.lower,
      Generic.PatternLowering.lowerLet, Generic.Pattern.toCore?, Generic.Instance.symbol]
  · simp [fibQualFns, fibQualFnsNat, fibF0Core,
      Aiur.Generic.Expr.map, Generic.Expr.lower, Generic.Instance.symbol]
  · simp [fibQualFns, fibQualFnsNat, fibF1Core,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Generic.Expr.lower,
      Generic.PatternLowering.lowerLet, Generic.PatternLowering.lowerMatch,
      Generic.Pattern.toCore?, Generic.Instance.symbol]
  · simp [fibQualFns, fibQualFnsNat, fibCheckU56GenericBody, fibCheckU56Core,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      Generic.Expr.lower, Generic.PatternLowering.lowerLet, Generic.Pattern.toCore?,
      Generic.BuiltinLowering.expression, Generic.Instance.symbol, Generic.Ty.toCore]

private theorem fib_compilerFunction_eq :
    (fibSource.compilerFunction? "Prog::main0" = some fibMain0Core) ∧
    (fibSource.compilerFunction? "Prog::f0" = some fibF0Core) ∧
    (fibSource.compilerFunction? "Prog::f1" = some fibF1Core) ∧
    (fibSource.compilerFunction? "Prog::check_u56" = some fibCheckU56Core) ∧
    (fibSource.compilerFunction? "U8Byte::check" = none) := by
  have hc : fibQualProg.consts.length + 1 = 1 := rfl
  have htsF : (Generic.Ty.subst [] Generic.Ty.field).toCore = Aiur.Ty.field := by
    simp only [Generic.Ty.subst, Generic.Ty.toCore]
  have htsU : (Generic.Ty.subst [] (Generic.Ty.tuple [])).toCore = Aiur.Ty.tuple [] := by
    simp only [Generic.Ty.subst, Generic.Ty.toCore, List.map_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Generic.Source.compilerFunction? Generic.Preparation.function
    have hof : Generic.Instance.ofSymbol "Prog::main0" = .ok ⟨"Prog::main0", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::main0" = some fibQualProg.functions[0] := rfl
    simp only [fibSource, hof, bind, Except.bind, hfind, hc]
    have harg : Generic.arguments fibQualProg.functions[0].typeParams [] = .ok [] := rfl
    rw [harg]
    simp only [fib_prep_expr_all.1, fib_ctrl_all.1, decide_eq_true fib_lowerSafe_all.1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, fib_lowerBody_all.1,
      pure, Except.pure, Except.toOption]
    change some ({ name := (Generic.Instance.mk "Prog::main0" []).symbol
                   params := [("x0", (Generic.Ty.subst [] .field).toCore)]
                   result := (Generic.Ty.subst [] .field).toCore
                   body := fibMain0Core.body } : Aiur.Function G) = some fibMain0Core
    rw [htsF]; rfl
  · unfold Generic.Source.compilerFunction? Generic.Preparation.function
    have hof : Generic.Instance.ofSymbol "Prog::f0" = .ok ⟨"Prog::f0", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::f0" = some fibQualProg.functions[1] := rfl
    simp only [fibSource, hof, bind, Except.bind, hfind, hc]
    have harg : Generic.arguments fibQualProg.functions[1].typeParams [] = .ok [] := rfl
    rw [harg]
    simp only [fib_prep_expr_all.2.1, fib_ctrl_all.2.1, decide_eq_true fib_lowerSafe_all.2.1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, fib_lowerBody_all.2.1,
      pure, Except.pure, Except.toOption]
    change some ({ name := (Generic.Instance.mk "Prog::f0" []).symbol
                   params := [("l0", (Generic.Ty.subst [] .field).toCore)]
                   result := (Generic.Ty.subst [] .field).toCore
                   body := fibF0Core.body } : Aiur.Function G) = some fibF0Core
    rw [htsF]; rfl
  · unfold Generic.Source.compilerFunction? Generic.Preparation.function
    have hof : Generic.Instance.ofSymbol "Prog::f1" = .ok ⟨"Prog::f1", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::f1" = some fibQualProg.functions[2] := rfl
    simp only [fibSource, hof, bind, Except.bind, hfind, hc]
    have harg : Generic.arguments fibQualProg.functions[2].typeParams [] = .ok [] := rfl
    rw [harg]
    simp only [fib_prep_expr_all.2.2.1, fib_ctrl_all.2.2.1, decide_eq_true fib_lowerSafe_all.2.2.1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, fib_lowerBody_all.2.2.1,
      pure, Except.pure, Except.toOption]
    change some ({ name := (Generic.Instance.mk "Prog::f1" []).symbol
                   params := [("l1", (Generic.Ty.subst [] .field).toCore)]
                   result := (Generic.Ty.subst [] .field).toCore
                   body := fibF1Core.body } : Aiur.Function G) = some fibF1Core
    rw [htsF]; rfl
  · unfold Generic.Source.compilerFunction? Generic.Preparation.function
    have hof : Generic.Instance.ofSymbol "Prog::check_u56" = .ok ⟨"Prog::check_u56", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::check_u56" = some fibQualProg.functions[4] := rfl
    simp only [fibSource, hof, bind, Except.bind, hfind, hc]
    have harg : Generic.arguments fibQualProg.functions[4].typeParams [] = .ok [] := rfl
    rw [harg]
    simp only [fib_prep_expr_all.2.2.2, fib_ctrl_all.2.2.2, decide_eq_true fib_lowerSafe_all.2.2.2,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, fib_lowerBody_all.2.2.2,
      pure, Except.pure, Except.toOption]
    change some ({ name := (Generic.Instance.mk "Prog::check_u56" []).symbol
                   params := [("x", (Generic.Ty.subst [] .field).toCore)]
                   result := (Generic.Ty.subst [] (.tuple [])).toCore
                   body := fibCheckU56Core.body } : Aiur.Function G) = some fibCheckU56Core
    rw [htsF, htsU]; rfl
  · rfl

private theorem fib_sourceFn_eq :
    (fibSource.program.sourceFunction? "Prog::main0" = some ⟨[], [("x0", .field)], fibQualProg.functions[0].body⟩) ∧
    (fibSource.program.sourceFunction? "Prog::f0" = some ⟨[], [("l0", .field)], fibQualProg.functions[1].body⟩) ∧
    (fibSource.program.sourceFunction? "Prog::f1" = some ⟨[], [("l1", .field)], fibQualProg.functions[2].body⟩) ∧
    (fibSource.program.sourceFunction? "Prog::check_u56" = some ⟨[], [("x", .field)], fibQualProg.functions[4].body⟩) ∧
    (fibSource.program.sourceFunction? "U8Byte::check" = none) := by
  have htsF : (Generic.Ty.subst [] Generic.Ty.field).toCore = Aiur.Ty.field := by
    simp only [Generic.Ty.subst, Generic.Ty.toCore]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold Generic.Program.sourceFunction?
    have hof : Generic.Instance.ofSymbol "Prog::main0" = .ok ⟨"Prog::main0", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::main0" = some fibQualProg.functions[0] := rfl
    have harg : Generic.arguments fibQualProg.functions[0].typeParams [] = .ok [] := rfl
    simp only [fibSource, hof, hfind, harg, Except.toOption, bind, Option.bind, pure]
    change some (Generic.SourceFunction.mk [] [("x0", (Generic.Ty.subst [] .field).toCore)]
      fibQualProg.functions[0].body) = _
    rw [htsF]
  · unfold Generic.Program.sourceFunction?
    have hof : Generic.Instance.ofSymbol "Prog::f0" = .ok ⟨"Prog::f0", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::f0" = some fibQualProg.functions[1] := rfl
    have harg : Generic.arguments fibQualProg.functions[1].typeParams [] = .ok [] := rfl
    simp only [fibSource, hof, hfind, harg, Except.toOption, bind, Option.bind, pure]
    change some (Generic.SourceFunction.mk [] [("l0", (Generic.Ty.subst [] .field).toCore)]
      fibQualProg.functions[1].body) = _
    rw [htsF]
  · unfold Generic.Program.sourceFunction?
    have hof : Generic.Instance.ofSymbol "Prog::f1" = .ok ⟨"Prog::f1", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::f1" = some fibQualProg.functions[2] := rfl
    have harg : Generic.arguments fibQualProg.functions[2].typeParams [] = .ok [] := rfl
    simp only [fibSource, hof, hfind, harg, Except.toOption, bind, Option.bind, pure]
    change some (Generic.SourceFunction.mk [] [("l1", (Generic.Ty.subst [] .field).toCore)]
      fibQualProg.functions[2].body) = _
    rw [htsF]
  · unfold Generic.Program.sourceFunction?
    have hof : Generic.Instance.ofSymbol "Prog::check_u56" = .ok ⟨"Prog::check_u56", []⟩ := rfl
    have hfind : fibQualProg.findFunction? "Prog::check_u56" = some fibQualProg.functions[4] := rfl
    have harg : Generic.arguments fibQualProg.functions[4].typeParams [] = .ok [] := rfl
    simp only [fibSource, hof, hfind, harg, Except.toOption, bind, Option.bind, pure]
    change some (Generic.SourceFunction.mk [] [("x", (Generic.Ty.subst [] .field).toCore)]
      fibQualProg.functions[4].body) = _
    rw [htsF]

private theorem fib_checkLowerTypes_all :
    (((fibQualProg.functions[0]).body.checkLowerTypes fibCoreProgram [] [("x0", .field)]).isSome = true) ∧
    (((fibQualProg.functions[1]).body.checkLowerTypes fibCoreProgram [] [("l0", .field)]).isSome = true) ∧
    (((fibQualProg.functions[2]).body.checkLowerTypes fibCoreProgram [] [("l1", .field)]).isSome = true) ∧
    (((fibQualProg.functions[4]).body.checkLowerTypes fibCoreProgram [] [("x", .field)]).isSome = true) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Concrete `Generic.Specialized` certificate for `fibSource` at entry `["Prog::main0"]`. -/
def fibSpecialized : Generic.Specialized fibSource ["Prog::main0"] where
  program := fibCoreProgram
  valid := by
    refine ⟨fibCoreProgram_tc, rfl, rfl, ?_, by simp [fibCoreProgram], by simp [Generic.closedEnums, fibCoreProgram], ?_, ?_⟩
    · intro n hn
      simp only [Generic.callableNames, fibCoreProgram, fibMain0Core, fibF0Core, fibF1Core,
        fibCheckU56Core, fibStaticTables, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · rw [fib_compilerFunction_eq.1]; rfl
      · rw [fib_compilerFunction_eq.2.1]; rfl
      · rw [fib_compilerFunction_eq.2.2.1]; rfl
      · rw [fib_compilerFunction_eq.2.2.2.1]; rfl
      · rw [fib_compilerFunction_eq.2.2.2.2]; rfl
    · decide +kernel
    · decide +kernel
  sourceClosed := by decide +kernel
  loweringReady := by
    intro n hn
    simp only [Generic.callableNames, fibCoreProgram, fibMain0Core, fibF0Core, fibF1Core,
      fibCheckU56Core, fibStaticTables, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · rw [fib_compilerFunction_eq.1]; rfl
    · rw [fib_compilerFunction_eq.2.1]; rfl
    · rw [fib_compilerFunction_eq.2.2.1]; rfl
    · rw [fib_compilerFunction_eq.2.2.2.1]; rfl
    · rw [fib_compilerFunction_eq.2.2.2.2]; rfl
  typedLowering := by
    intro n hn
    simp only [Generic.callableNames, fibCoreProgram, fibMain0Core, fibF0Core, fibF1Core,
      fibCheckU56Core, fibStaticTables, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    have hlen : fibQualProg.consts.length + 1 = 1 := rfl
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · rw [fib_sourceFn_eq.1]; dsimp only [fibSource]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [fib_prep_expr_all.1]; dsimp only
      have hp0 : ["x0"] = (fibQualProg.functions[0]).params.map Prod.fst := rfl
      rw [hp0, fib_ctrl_all.1]; exact fib_checkLowerTypes_all.1
    · rw [fib_sourceFn_eq.2.1]; dsimp only [fibSource]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [fib_prep_expr_all.2.1]; dsimp only
      have hp1 : ["l0"] = (fibQualProg.functions[1]).params.map Prod.fst := rfl
      rw [hp1, fib_ctrl_all.2.1]; exact fib_checkLowerTypes_all.2.1
    · rw [fib_sourceFn_eq.2.2.1]; dsimp only [fibSource]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [fib_prep_expr_all.2.2.1]; dsimp only
      have hp2 : ["l1"] = (fibQualProg.functions[2]).params.map Prod.fst := rfl
      rw [hp2, fib_ctrl_all.2.2.1]; exact fib_checkLowerTypes_all.2.2.1
    · rw [fib_sourceFn_eq.2.2.2.1]; dsimp only [fibSource]
      simp only [Option.all_some, hlen, List.map_cons, List.map_nil]
      rw [fib_prep_expr_all.2.2.2]; dsimp only
      have hp4 : ["x"] = (fibQualProg.functions[4]).params.map Prod.fst := rfl
      rw [hp4, fib_ctrl_all.2.2.2]; exact fib_checkLowerTypes_all.2.2.2
    · rw [fib_sourceFn_eq.2.2.2.2]; rfl

private def exprToTree : Aiur.Expr G → Inlining.Tree G
  | .literal x => .literal x
  | .var n => .var n
  | .tuple xs => .tuple (xs.attach.map fun ⟨x, _⟩ => exprToTree x)
  | .construct n c xs => .construct n c (xs.attach.map fun ⟨x, _⟩ => exprToTree x)
  | .project x i => .project (exprToTree x) i
  | .store x => .store (exprToTree x)
  | .load x => .load (exprToTree x)
  | .hint t x ch => .hint t (exprToTree x) ch
  | .neg x => .neg (exprToTree x)
  | .binary op x y => .binary op (exprToTree x) (exprToTree y)
  | .assertEq a x y => .assertEq a (exprToTree x) (exprToTree y)
  | .ptrEq x y => .ptrEq (exprToTree x) (exprToTree y)
  | .letValue p x b => .letValue p (exprToTree x) (exprToTree b)
  | .matchValue x arms =>
      .matchValue (exprToTree x) (arms.attach.map fun ⟨(p, b), _⟩ => (p, exprToTree b))
  | .call n xs => .call n (xs.attach.map fun ⟨x, _⟩ => exprToTree x)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_all; omega)

private def fibInliningBodies : Inlining.Bodies G :=
  fibCoreProgram.functions.map fun f => (f.name, exprToTree f.body)

private theorem fibInlineNames_eq : fibSpecialized.inlineNames = [] := by decide +kernel

private theorem map_attach_eq_self {α : Type} {f : α → α} :
    ∀ (l : List α), (∀ x ∈ l, f x = x) → (l.attach.map fun ⟨x, _⟩ => f x) = l
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
      h a (List.mem_cons_self ..)]
    exact congrArg (a :: ·) (map_attach_eq_self rest fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem exprToTree_target_aux :
    ∀ (n : Nat) (e : Aiur.Expr G), sizeOf e ≤ n → (exprToTree e).target = e
  | 0, e, hsz => by cases e <;> simp at hsz
  | n + 1, e, hsz => by
    have ih : ∀ u : Aiur.Expr G, sizeOf u < sizeOf e → (exprToTree u).target = u :=
      fun u hu => exprToTree_target_aux n u (by omega)
    cases e with
    | literal _ | var _ => simp only [exprToTree, Inlining.Tree.target]
    | tuple xs =>
      simp only [exprToTree, Inlining.Tree.target, List.map_map, Function.comp_def]
      exact congrArg Aiur.Expr.tuple (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.tuple.sizeOf_spec]; omega))
    | construct nm c xs =>
      simp only [exprToTree, Inlining.Tree.target, List.map_map, Function.comp_def]
      exact congrArg (Aiur.Expr.construct nm c) (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.construct.sizeOf_spec]; omega))
    | project x i =>
      simp only [exprToTree, Inlining.Tree.target, ih x (by simp [Aiur.Expr.project.sizeOf_spec]; omega)]
    | store x =>
      simp only [exprToTree, Inlining.Tree.target, ih x (by simp [Aiur.Expr.store.sizeOf_spec])]
    | load x =>
      simp only [exprToTree, Inlining.Tree.target, ih x (by simp [Aiur.Expr.load.sizeOf_spec])]
    | hint t x ch =>
      simp only [exprToTree, Inlining.Tree.target, ih x (by simp [Aiur.Expr.hint.sizeOf_spec]; omega)]
    | neg x =>
      simp only [exprToTree, Inlining.Tree.target, ih x (by simp [Aiur.Expr.neg.sizeOf_spec])]
    | binary op x y =>
      simp only [exprToTree, Inlining.Tree.target,
        ih x (by simp [Aiur.Expr.binary.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.binary.sizeOf_spec])]
    | assertEq a x y =>
      simp only [exprToTree, Inlining.Tree.target,
        ih x (by simp [Aiur.Expr.assertEq.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.assertEq.sizeOf_spec])]
    | ptrEq x y =>
      simp only [exprToTree, Inlining.Tree.target,
        ih x (by simp [Aiur.Expr.ptrEq.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.ptrEq.sizeOf_spec])]
    | letValue p x b =>
      simp only [exprToTree, Inlining.Tree.target,
        ih x (by simp [Aiur.Expr.letValue.sizeOf_spec]; omega),
        ih b (by simp [Aiur.Expr.letValue.sizeOf_spec])]
    | matchValue x arms =>
      simp only [exprToTree, Inlining.Tree.target, List.map_map, Function.comp_def,
        ih x (by simp [Aiur.Expr.matchValue.sizeOf_spec]; omega)]
      congr 1
      exact map_attach_eq_self (f := fun (arm : Aiur.Pattern G × Aiur.Expr G) => (arm.1, (exprToTree arm.2).target))
        arms fun ⟨p, b⟩ hp => by
          dsimp only
          rw [ih b (by have := List.sizeOf_lt_of_mem hp; simp [Aiur.Expr.matchValue.sizeOf_spec] at this ⊢; omega)]
    | call nm xs =>
      simp only [exprToTree, Inlining.Tree.target, List.map_map, Function.comp_def]
      exact congrArg (Aiur.Expr.call nm) (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.call.sizeOf_spec]; omega))

private theorem exprToTree_target (e : Aiur.Expr G) : (exprToTree e).target = e :=
  exprToTree_target_aux (sizeOf e) e (Nat.le_refl _)

private theorem exprToTree_source_aux :
    ∀ (n : Nat) (e : Aiur.Expr G), sizeOf e ≤ n → (exprToTree e).source = e
  | 0, e, hsz => by cases e <;> simp at hsz
  | n + 1, e, hsz => by
    have ih : ∀ u : Aiur.Expr G, sizeOf u < sizeOf e → (exprToTree u).source = u :=
      fun u hu => exprToTree_source_aux n u (by omega)
    cases e with
    | literal _ | var _ => simp only [exprToTree, Inlining.Tree.source]
    | tuple xs =>
      simp only [exprToTree, Inlining.Tree.source, List.map_map, Function.comp_def]
      exact congrArg Aiur.Expr.tuple (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.tuple.sizeOf_spec]; omega))
    | construct nm c xs =>
      simp only [exprToTree, Inlining.Tree.source, List.map_map, Function.comp_def]
      exact congrArg (Aiur.Expr.construct nm c) (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.construct.sizeOf_spec]; omega))
    | project x i =>
      simp only [exprToTree, Inlining.Tree.source, ih x (by simp [Aiur.Expr.project.sizeOf_spec]; omega)]
    | store x =>
      simp only [exprToTree, Inlining.Tree.source, ih x (by simp [Aiur.Expr.store.sizeOf_spec])]
    | load x =>
      simp only [exprToTree, Inlining.Tree.source, ih x (by simp [Aiur.Expr.load.sizeOf_spec])]
    | hint t x ch =>
      simp only [exprToTree, Inlining.Tree.source, ih x (by simp [Aiur.Expr.hint.sizeOf_spec]; omega)]
    | neg x =>
      simp only [exprToTree, Inlining.Tree.source, ih x (by simp [Aiur.Expr.neg.sizeOf_spec])]
    | binary op x y =>
      simp only [exprToTree, Inlining.Tree.source,
        ih x (by simp [Aiur.Expr.binary.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.binary.sizeOf_spec])]
    | assertEq a x y =>
      simp only [exprToTree, Inlining.Tree.source,
        ih x (by simp [Aiur.Expr.assertEq.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.assertEq.sizeOf_spec])]
    | ptrEq x y =>
      simp only [exprToTree, Inlining.Tree.source,
        ih x (by simp [Aiur.Expr.ptrEq.sizeOf_spec]; omega),
        ih y (by simp [Aiur.Expr.ptrEq.sizeOf_spec])]
    | letValue p x b =>
      simp only [exprToTree, Inlining.Tree.source,
        ih x (by simp [Aiur.Expr.letValue.sizeOf_spec]; omega),
        ih b (by simp [Aiur.Expr.letValue.sizeOf_spec])]
    | matchValue x arms =>
      simp only [exprToTree, Inlining.Tree.source, List.map_map, Function.comp_def,
        ih x (by simp [Aiur.Expr.matchValue.sizeOf_spec]; omega)]
      congr 1
      exact map_attach_eq_self (f := fun (arm : Aiur.Pattern G × Aiur.Expr G) => (arm.1, (exprToTree arm.2).source))
        arms fun ⟨p, b⟩ hp => by
          dsimp only
          rw [ih b (by have := List.sizeOf_lt_of_mem hp; simp [Aiur.Expr.matchValue.sizeOf_spec] at this ⊢; omega)]
    | call nm xs =>
      simp only [exprToTree, Inlining.Tree.source, List.map_map, Function.comp_def]
      exact congrArg (Aiur.Expr.call nm) (map_attach_eq_self xs fun x hx =>
        ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.call.sizeOf_spec]; omega))

private theorem exprToTree_source (e : Aiur.Expr G) : (exprToTree e).source = e :=
  exprToTree_source_aux (sizeOf e) e (Nat.le_refl _)

private theorem exprToTree_safe_nil_aux (p : Aiur.Program G) :
    ∀ (n : Nat) (e : Aiur.Expr G), sizeOf e ≤ n → (exprToTree e).Safe p []
  | 0, e, hsz => by cases e <;> simp at hsz
  | n + 1, e, hsz => by
    have ih : ∀ u : Aiur.Expr G, sizeOf u < sizeOf e → (exprToTree u).Safe p [] :=
      fun u hu => exprToTree_safe_nil_aux p n u (by omega)
    cases e with
    | literal _ | var _ => simp only [exprToTree, Inlining.Tree.Safe]
    | tuple xs =>
      simp only [exprToTree, Inlining.Tree.Safe, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      rintro _ ⟨x, hx, rfl⟩
      exact ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.tuple.sizeOf_spec]; omega)
    | construct nm c xs =>
      simp only [exprToTree, Inlining.Tree.Safe, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      rintro _ ⟨x, hx, rfl⟩
      exact ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.construct.sizeOf_spec]; omega)
    | project x _ =>
      simp only [exprToTree, Inlining.Tree.Safe]; exact ih x (by simp [Aiur.Expr.project.sizeOf_spec]; omega)
    | store x =>
      simp only [exprToTree, Inlining.Tree.Safe]; exact ih x (by simp [Aiur.Expr.store.sizeOf_spec])
    | load x =>
      simp only [exprToTree, Inlining.Tree.Safe]; exact ih x (by simp [Aiur.Expr.load.sizeOf_spec])
    | hint _ x _ =>
      simp only [exprToTree, Inlining.Tree.Safe]; exact ih x (by simp [Aiur.Expr.hint.sizeOf_spec]; omega)
    | neg x =>
      simp only [exprToTree, Inlining.Tree.Safe]; exact ih x (by simp [Aiur.Expr.neg.sizeOf_spec])
    | binary _ x y =>
      simp only [exprToTree, Inlining.Tree.Safe]
      exact ⟨ih x (by simp [Aiur.Expr.binary.sizeOf_spec]; omega), ih y (by simp [Aiur.Expr.binary.sizeOf_spec])⟩
    | assertEq _ x y =>
      simp only [exprToTree, Inlining.Tree.Safe]
      exact ⟨ih x (by simp [Aiur.Expr.assertEq.sizeOf_spec]; omega), ih y (by simp [Aiur.Expr.assertEq.sizeOf_spec])⟩
    | ptrEq x y =>
      simp only [exprToTree, Inlining.Tree.Safe]
      exact ⟨ih x (by simp [Aiur.Expr.ptrEq.sizeOf_spec]; omega), ih y (by simp [Aiur.Expr.ptrEq.sizeOf_spec])⟩
    | letValue _ x y =>
      simp only [exprToTree, Inlining.Tree.Safe]
      exact ⟨ih x (by simp [Aiur.Expr.letValue.sizeOf_spec]; omega), ih y (by simp [Aiur.Expr.letValue.sizeOf_spec])⟩
    | matchValue x arms =>
      simp only [exprToTree, Inlining.Tree.Safe, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      refine ⟨ih x (by simp [Aiur.Expr.matchValue.sizeOf_spec]; omega), ?_⟩
      rintro _ ⟨⟨pat, b⟩, hb, rfl⟩
      exact ih b (by have := List.sizeOf_lt_of_mem hb; simp [Aiur.Expr.matchValue.sizeOf_spec] at this ⊢; omega)
    | call nm xs =>
      simp only [exprToTree, Inlining.Tree.Safe, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      refine ⟨by simp, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ih x (by have := List.sizeOf_lt_of_mem hx; simp [Aiur.Expr.call.sizeOf_spec]; omega)

private theorem exprToTree_safe_nil (p : Aiur.Program G) (e : Aiur.Expr G) :
    (exprToTree e).Safe p [] :=
  exprToTree_safe_nil_aux p (sizeOf e) e (Nat.le_refl _)

private theorem fibInliningBodies_body {f : Aiur.Function G} (hf : f ∈ fibCoreProgram.functions) :
    fibInliningBodies.body f.name = exprToTree f.body := by
  simp only [fibCoreProgram, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    simp [fibInliningBodies, Inlining.Bodies.body, fibCoreProgram,
      fibMain0Core, fibF0Core, fibF1Core, fibCheckU56Core]

private theorem fibInlined_program_eq :
    fibInliningBodies.program fibCoreProgram [] = fibCoreProgram := by
  have hfn : (fibInliningBodies.program fibCoreProgram []).functions = fibCoreProgram.functions := by
    simp only [Inlining.Bodies.program, List.contains_nil, Bool.not_false, List.filter_true]
    have : ∀ l : List (Aiur.Function G), (∀ f ∈ l, f ∈ fibCoreProgram.functions) →
        l.map (fun f => { f with body := (fibInliningBodies.body f.name).target }) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons f rest ih =>
        simp only [List.map_cons, fibInliningBodies_body (hl f (List.mem_cons_self ..)),
          exprToTree_target]
        exact congrArg (f :: ·) (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
    exact this fibCoreProgram.functions (fun _ h => h)
  change { fibCoreProgram with functions := (fibInliningBodies.program fibCoreProgram []).functions } = fibCoreProgram
  rw [hfn]

/-- Concrete identity `Inlining.Prepared` certificate (`inlineNames = []`). -/
def fibInlined : Inlining.Prepared fibSpecialized.program fibSpecialized.inlineNames ["Prog::main0"] where
  bodies := fibInliningBodies
  checked := fibCoreProgram_tc
  valid := by
    rw [fibInlineNames_eq]
    change fibInliningBodies.Valid fibCoreProgram [] ["Prog::main0"]
    unfold Inlining.Bodies.Valid
    rw [fibInlined_program_eq]
    refine ⟨fibCoreProgram_tc, ?_, ?_⟩
    · intro f hf
      rw [fibInliningBodies_body hf]
      refine ⟨exprToTree_source f.body, exprToTree_safe_nil fibCoreProgram f.body, ?_, ?_⟩
      · have hchk : (fibCoreProgram.functions.all fun (fn0 : Aiur.Function G) =>
            decide ((exprToTree fn0.body).checkTypes fibCoreProgram fn0.params = some fn0.result)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk f hf)
      · rw [exprToTree_target]
        have hsc : (fibCoreProgram.functions.all fun (fn0 : Aiur.Function G) =>
            Engine.inScope (callableNames fibCoreProgram) (knownType fibCoreProgram.enums) fn0.body) = true := by
          decide +kernel
        exact List.all_eq_true.mp hsc f hf
    · decide +kernel

private theorem fibInlined_prog : fibInlined.program = fibCoreProgram := by
  change fibInliningBodies.program fibCoreProgram fibSpecialized.inlineNames = fibCoreProgram
  rw [fibInlineNames_eq]
  exact fibInlined_program_eq

/-- Clean `Optimized.Config` using identity column allocation and identity deduplication. -/
def simpleOptCfg : Aiur.Optimized.Config := {
  maxDegree := 3
  shareAuxiliaries := false
  eliminateSelectors := false
  propagateScopes := false
  simplifyConstraints := false
  propagateValues := false
  mergeLookups := false
  deduplicate := false
}

/-- Identity column layout mapping every witness `i < n` to column `i`. -/
def idLayout (n : Nat) : ColumnLayout := {
  columnOf := ((List.range n).map some).toArray
  occupants := ((List.range n).map fun i => [i]).toArray
}

private theorem idLayout_column {n i : Nat} (hi : i < n) : (idLayout n).column i = i := by
  simp [idLayout, ColumnLayout.column, hi]

private theorem idLayout_alloc_cert {chip : ScopedChip G}
    (hctrl : Control.Certificate chip)
    (hocc : ∀ site ∈ Allocation.occurrences chip,
      (idLayout chip.roles.size).column site.1 < (idLayout chip.roles.size).occupants.size ∧
      Allocation.Owned chip site)
    (hbound : ∀ i ∈ Allocation.usedIds chip, i < chip.roles.size) :
    Allocation.Certificate chip (idLayout chip.roles.size) := by
  refine ⟨hctrl, hocc, ?_⟩
  intro i hi j hj hcol
  rw [idLayout_column (hbound i hi), idLayout_column (hbound j hj)] at hcol
  exact Or.inl hcol

/-- List-based executable checker for `Control.Certificate` (avoids `Index.build` `Std.HashMap`). -/
private def checkControlCertList (chip : ScopedChip G) : Bool :=
  decide (Polynomial.Identical (chip.activation 0) (.const 1)) &&
  chip.choices.toList.all (fun ch => decide (Control.Choice.Checked chip ch)) &&
  (List.range chip.scopes.size).all (fun id => decide (Control.ParentChecked chip id))

private theorem checkControlCertList_sound {chip : ScopedChip G}
    (h : checkControlCertList chip = true) : Control.Certificate chip := by
  simp only [checkControlCertList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private structure BuiltFibChip (f : Aiur.Function G) where
  sc : ScopedChip G
  compOk : Compiler.function fibCoreProgram simpleOptCfg f (f.name == "Prog::main0") = .ok sc
  cl : CheckedLayout sc

private def buildFibChip (f : Aiur.Function G)
    (hcomp : (match Compiler.function fibCoreProgram simpleOptCfg f (f.name == "Prog::main0") with
      | .ok sc =>
        match preDegree simpleOptCfg sc with
        | .ok pre =>
          let lay := idLayout pre.chip.roles.size
          let ch := emitChip pre.chip lay
          checkControlCertList pre.chip &&
          decide (∀ site ∈ Allocation.occurrences pre.chip,
            lay.column site.1 < lay.occupants.size ∧ Allocation.Owned pre.chip site) &&
          decide (∀ i ∈ Allocation.usedIds pre.chip, i < pre.chip.roles.size) &&
          ch.wellFormed
        | .error _ => false
      | .error _ => false) = true) : BuiltFibChip f :=
  match hc : Compiler.function fibCoreProgram simpleOptCfg f (f.name == "Prog::main0") with
  | .error _ => by exfalso; rw [hc] at hcomp; cases hcomp
  | .ok sc =>
    match hp : preDegree simpleOptCfg sc with
    | .error _ => by exfalso; rw [hc] at hcomp; dsimp only at hcomp; rw [hp] at hcomp; cases hcomp
    | .ok pre =>
      let lay := idLayout pre.chip.roles.size
      let phys := emitChip pre.chip lay
      have hparts :
          Control.Certificate pre.chip ∧
          (∀ site ∈ Allocation.occurrences pre.chip,
            lay.column site.1 < lay.occupants.size ∧ Allocation.Owned pre.chip site) ∧
          (∀ i ∈ Allocation.usedIds pre.chip, i < pre.chip.roles.size) ∧
          phys.wellFormed = true := by
        rw [hc] at hcomp; dsimp only at hcomp; rw [hp] at hcomp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomp
        exact ⟨checkControlCertList_sound hcomp.1.1.1, hcomp.1.1.2, hcomp.1.2, hcomp.2⟩
      { sc := sc
        compOk := hc
        cl := {
          logical := pre.chip
          layout := lay
          chip := phys
          equivalent := realizes_emit pre.equivalent
            (idLayout_alloc_cert hparts.1 hparts.2.1 hparts.2.2.1) hparts.2.2.2
          name_eq := pre.name_eq
          inputTypes := by simp [phys, emitChip, pre.inputs_eq]
          outputType := by simp [phys, emitChip, pre.output_eq]
        } }

set_option maxRecDepth 1000000 in
private def fibBuilt0 : BuiltFibChip fibCoreProgram.functions[0] :=
  buildFibChip fibCoreProgram.functions[0] (by decide +kernel)

set_option maxRecDepth 1000000 in
private def fibBuilt1 : BuiltFibChip fibCoreProgram.functions[1] :=
  buildFibChip fibCoreProgram.functions[1] (by decide +kernel)

set_option maxRecDepth 1000000 in
private def fibBuilt2 : BuiltFibChip fibCoreProgram.functions[2] :=
  buildFibChip fibCoreProgram.functions[2] (by decide +kernel)

set_option maxRecDepth 1000000 in
private def fibBuilt3 : BuiltFibChip fibCoreProgram.functions[3] :=
  buildFibChip fibCoreProgram.functions[3] (by decide +kernel)

private def fibLayouts : List (LaidOutChip G) :=
  [fibBuilt0.cl.toLaidOutChip, fibBuilt1.cl.toLaidOutChip,
   fibBuilt2.cl.toLaidOutChip, fibBuilt3.cl.toLaidOutChip]

private def fibCircuitSystem : Circuit.System G :=
  { chips := fibLayouts.map (·.chip)
    enums := fibCoreProgram.enums
    tables := fibCoreProgram.tables
    maps := fibCoreProgram.maps }

private theorem chip_rename_id (c : Circuit.Chip G) :
    c.rename (Dedup.rename []) = c := by
  have hr : Dedup.rename [] = id := funext fun s => by simp [Dedup.rename]
  cases c with
  | mk name inputs output numVars constraints sends memory =>
    simp only [Circuit.Chip.rename, hr, id_eq]
    congr 1
    induction sends with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.map_cons, ih]

private theorem encodeMapEntry_channel {enums : Aiur.Declarations} {nm : String}
    {entry : Aiur.MapEntry G} {msg : Circuit.Message G}
    (h : Circuit.encodeMapEntry enums nm entry = some msg) : msg.channel = nm := by
  unfold Circuit.encodeMapEntry at h
  simp only [bind, Option.bind, pure] at h
  cases h1 : entry.args.mapM (fun value => Value.encode enums value.toValue) with
  | none => rw [h1] at h; cases h
  | some args =>
    rw [h1] at h; dsimp only at h
    cases h2 : Value.encode enums entry.result.toValue with
    | none => rw [h2] at h; cases h
    | some res =>
      rw [h2] at h; dsimp only at h
      cases h
      rfl

private theorem identity_dedup_cert {sys : Circuit.System G} {entries : List String}
    (hfind : sys.chips.all (fun c => decide (sys.findChip? c.name = some c)) = true)
    (hmaps : sys.maps.all (fun m => (sys.findChip? m.name).isNone) = true)
    (hchk : Circuit.checkChips [] sys.chips = .ok ()) :
    Dedup.Certificate sys sys [] entries := by
  have hr : ∀ s, Dedup.rename [] s = s := fun s => by simp [Dedup.rename]
  refine ⟨by simp, ?_, ?_, rfl, ?_, rfl, hchk, hchk, fun e _ => hr e⟩
  · intro c hc
    rw [hr, chip_rename_id]
    exact of_decide_eq_true (List.all_eq_true.mp hfind c hc)
  · intro c hc
    rw [of_decide_eq_true (List.all_eq_true.mp hfind c hc)]
    rfl
  · intro claim hclaim
    simp only [Circuit.System.mapClaims, List.mem_flatMap, List.mem_filterMap] at hclaim
    obtain ⟨m, hm, entry, _, henc⟩ := hclaim
    rw [encodeMapEntry_channel henc]
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hmaps m hm)

private theorem fibCircuitSystem_checkChips :
    Circuit.checkChips [] fibCircuitSystem.chips = .ok () := by
  have h : (match Circuit.checkChips [] fibCircuitSystem.chips with | .ok () => true | .error _ => false) = true := by
    decide +kernel
  cases hc : Circuit.checkChips [] fibCircuitSystem.chips with
  | ok u => cases u; rfl
  | error e => rw [hc] at h; cases h

/-- Concrete `Aiur.Optimized.Artifact G` for `fibCoreProgram`. -/
def fibArtifact : Aiur.Optimized.Artifact G where
  config := simpleOptCfg
  entries := ["Prog::main0"]
  layouts := fibLayouts
  system := fibCircuitSystem
  representatives := []
  unmerged := fibCircuitSystem
  deduplication := identity_dedup_cert (by decide +kernel) (by decide +kernel) fibCircuitSystem_checkChips
  degreeBound := by
    have h : (fibCircuitSystem.chips.all fun chip =>
        decide (chip.stats.maxConstraintDegree ≤ simpleOptCfg.maxDegree ∧
                chip.stats.maxLookupDegree ≤ 2 ∧ chip.maxLookupGuardDegree ≤ 1)) = true := by
      decide +kernel
    exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- Concrete `GenericArtifact` for `fibSpecialized`. -/
def fibGenericArtifact : GenericArtifact fibSpecialized where
  inlined := fibInlined
  artifact := fibArtifact
  config := simpleOptCfg
  valid := by
    rw [fibInlined_prog]
    refine ⟨fibCoreProgram_tc, rfl, rfl, ?_, ?_, rfl⟩
    · intro n hn
      simp only [List.mem_singleton] at hn; subst hn
      simp [fibCoreProgram, fibMain0Core, Aiur.Program.findFunction?]
    · refine List.Forall₂.cons
        ⟨simpleOptCfg, fibBuilt0.sc, fibBuilt0.cl, Nat.le_refl 3, Nat.le_refl 3, fibBuilt0.compOk, rfl⟩
        (List.Forall₂.cons
          ⟨simpleOptCfg, fibBuilt1.sc, fibBuilt1.cl, Nat.le_refl 3, Nat.le_refl 3, fibBuilt1.compOk, rfl⟩
          (List.Forall₂.cons
            ⟨simpleOptCfg, fibBuilt2.sc, fibBuilt2.cl, Nat.le_refl 3, Nat.le_refl 3, fibBuilt2.compOk, rfl⟩
            (List.Forall₂.cons
              ⟨simpleOptCfg, fibBuilt3.sc, fibBuilt3.cl, Nat.le_refl 3, Nat.le_refl 3, fibBuilt3.compOk, rfl⟩
              List.Forall₂.nil)))

/-- Concrete `ModulesArtifact` for `fibPreparedMod`. -/
def fibCompiledMod (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    ModulesArtifact (fibPreparedMod hRefRefl) :=
  ⟨fibSpecialized, fibGenericArtifact⟩

/-- List-based executable checker for `Circuit.Erasure.Compatible` (avoids `Std.HashMap` in kernel). -/
private def checkErasureCompatList (sys : Circuit.System G) : Bool :=
  sys.chips.all (fun c =>
    c.sends.all fun call =>
      match sys.findChip? call.channel with
      | none => true
      | some target =>
        decide ((call.args.map Circuit.Erasure.shape, Circuit.Erasure.shape call.result) =
          Circuit.Erasure.signature target)) &&
  sys.chips.all (fun c =>
    c.memory.all fun lookup =>
      decide ((sys.enums.layout lookup.value.type).toOption.map Layout.width =
        some lookup.value.words.length))

private theorem checkErasureCompatList_sound {sys : Circuit.System G}
    (h : checkErasureCompatList sys = true) : Circuit.Erasure.Compatible sys := by
  simp only [checkErasureCompatList, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro c hc call hcall target hfind
    have h1 := h.1 c hc call hcall
    rw [hfind] at h1
    exact of_decide_eq_true h1
  · intro c hc lookup hmem
    exact of_decide_eq_true (h.2 c hc lookup hmem)

private theorem fibPhys_checkChips :
    Circuit.checkChips [] (Circuit.Erasure.system fibCircuitSystem).chips = .ok () := by
  have h : (match Circuit.checkChips [] (Circuit.Erasure.system fibCircuitSystem).chips with
      | .ok () => true | .error _ => false) = true := by
    decide +kernel
  cases hc : Circuit.checkChips [] (Circuit.Erasure.system fibCircuitSystem).chips with
  | ok u => cases u; rfl
  | error e => rw [hc] at h; cases h

/-- Concrete `Physical.Prepared` certificate for `fibGenericArtifact.artifact`. -/
def fibPhysicalMod : Physical.Prepared fibGenericArtifact.artifact where
  compatible := checkErasureCompatList_sound (by decide +kernel)
  merged := {
    toResult := Dedup.identity (Circuit.Erasure.system fibCircuitSystem)
    certificate := identity_dedup_cert (by decide +kernel) (by decide +kernel) fibPhys_checkChips
  }
  faithful := by
    have hfind : (Circuit.Erasure.system fibCircuitSystem).chips.all
        (fun c => decide ((Circuit.Erasure.system fibCircuitSystem).findChip? c.name = some c)) = true := by
      decide +kernel
    intro chip hmem
    have hf := of_decide_eq_true (List.all_eq_true.mp hfind chip hmem)
    change ((Circuit.Erasure.system fibCircuitSystem).findChip? chip.name).map
      (Circuit.Chip.rename (Dedup.rename [])) = some chip
    rw [hf, Option.map_some, chip_rename_id]
  mapShaped := by decide +kernel

/-- Concrete depth configuration for `fib` (`Prog::f1` is structurally decreasing on arg 0, so
`limbs = []`, `bits = 0`, all call slots `.plain`, and zero recursive depth counters). -/
def fibDcfg : Depth.Config := {
  limbs := []
  plans := [
    ("Prog::main0", { recursive := false, slots := [.plain, .plain] }),
    ("Prog::f0", { recursive := false, slots := [.plain] }),
    ("Prog::f1", { recursive := false, slots := [.plain, .plain, .plain] }),
    ("Prog::check_u56", { recursive := false, slots := List.replicate 7 .plain })
  ]
  ranks := [("Prog::main0", 3), ("Prog::f0", 2), ("Prog::f1", 1), ("Prog::check_u56", 0)]
  structural := ["Prog::f1"]
}

/-- Concrete structural descent plan proving `Prog::f1` decreases parameter 0 (`down 0`). -/
def fibMeasures : Depth.Structural.Plan :=
  [("Prog::f1", { measure := .down 0, order := 0 })]

/-- Concrete callable-id assignment for `fib`'s 5 callables. -/
def fibId : String → Except String Nat
  | "Prog::main0" => .ok 0
  | "Prog::f0" => .ok 1
  | "Prog::f1" => .ok 2
  | "Prog::check_u56" => .ok 3
  | "U8Byte::check" => .ok 4
  | s => .error s!"unknown callable {s}"

/-- Concrete grouping plan (`singles = all 4 depth-lifted chips`, `groups = []`). -/
def fibPlanMod : Grouping.Plan (Depth.system fibDcfg fibPhysicalMod.system) fibId where
  singles := (Depth.system fibDcfg fibPhysicalMod.system).chips
  groups := []
  certificate := Grouping.checkPlanCertificate_sound (by decide +kernel)

/-- **Unconditional `Physical.Prepared.checkDepthPlan` witness on `fibPlanMod`.** -/
theorem fibDepthPlanMod_ok :
    fibPhysicalMod.checkDepthPlan fibGenericArtifact.inlined.program fibDcfg fibMeasures fibPlanMod = true := by
  change fibPhysicalMod.checkDepthPlan fibInlined.program fibDcfg fibMeasures fibPlanMod = true
  unfold Physical.Prepared.checkDepthPlan
  rw [fibInlined_prog]
  decide +kernel

private theorem fibPlanMod_names_nodup :
    (Aiur.Tiling.Grouped.circuitNames fibPlanMod).Nodup := by
  decide +kernel

private theorem fibDcfg_recursive_false (s : String) : fibDcfg.recursive s = false := by
  unfold Depth.Config.recursive Depth.Config.plan fibDcfg
  simp only [List.lookup]
  split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem fibDcfg_exactExclusive (rom : Aiur.WireROM G) :
    Depth.ExactExclusive fibDcfg fibPhysicalMod.system rom := by
  intro chip _ row _ i j hi hj _ _ _ hrec
  rw [fibDcfg_recursive_false] at hrec
  cases hrec

private theorem fibDcfg_maxSccHeight_zero {rom : Aiur.WireROM G} :
    (∀ {m : Circuit.Message G} (t : Circuit.Derivation fibPhysicalMod.system rom m),
      Depth.maxSccHeight fibDcfg t = 0) ∧
    (∀ {ms : List (Circuit.Message G)} (ts : Circuit.Derivations fibPhysicalMod.system rom ms),
      Depth.forestMaxSccHeight fibDcfg ts = 0) := by
  refine ⟨?_, ?_⟩
  · intro m t
    induction t using Circuit.Derivation.rec
      (motive_2 := fun ms ts => Depth.forestMaxSccHeight fibDcfg ts = 0) with
    | table _ => rfl
    | node chip row lookup valid children ih =>
      simp [Depth.maxSccHeight, Depth.sccHeight, fibDcfg_recursive_false, ih]
    | nil => rfl
    | cons hd tl ih1 ih2 =>
      simp [Depth.forestMaxSccHeight, ih1, ih2]
  · intro ms ts
    induction ts using Circuit.Derivations.rec
      (motive_1 := fun m t => Depth.maxSccHeight fibDcfg t = 0) with
    | table _ => rfl
    | node chip row lookup valid children ih =>
      simp [Depth.maxSccHeight, Depth.sccHeight, fibDcfg_recursive_false, ih]
    | nil => rfl
    | cons hd tl ih1 ih2 =>
      simp [Depth.forestMaxSccHeight, ih1, ih2]

private theorem fibDcfg_depthCap (rom : Aiur.WireROM G) {msg : Circuit.Message G}
    (hder : Circuit.Derives fibPhysicalMod.system rom msg) :
    ∃ t : Circuit.Derivation fibPhysicalMod.system rom msg,
      Depth.maxSccHeight fibDcfg t ≤ 2 ^ fibDcfg.bits := by
  obtain ⟨t⟩ := hder
  refine ⟨t, ?_⟩
  rw [fibDcfg_maxSccHeight_zero.1 t]
  exact Nat.zero_le _

private theorem qualified_entry0 : Lower.qualified (Lower.entryName 0) = "Prog::main0" := by
  decide +kernel

/-- **100% UNCONDITIONAL ZERO-HYPOTHESIS Backward Soundness for `K1.fib` (`S8-05` part 3)**:
given ANY valid `checkMemo` trace accepted by the concrete depth-grouped plan `fibPlanMod`
asserting `Prog::main0(x) = y`, **`y.val = K1.fib x.val`** — with ZERO compiler, `prepared`,
`hw`, `tcert`, `hRefRefl`, or source-progress hypotheses! -/
theorem fib_concrete_source_backward_eq_K1_fib
    {x y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase fibDcfg root =
      Aiur.Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩)
    (outside : root.channel ∉ fibDcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : fibPlanMod.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues fibSpecialized.program.enums wires (Aiur.entryValues [.field x]))
    (decoded : output.decode fibSpecialized.program.enums = some (.field y)) :
    y.val = K1.fib x.val := by
  obtain ⟨certified, bits, activated⟩ :=
    Physical.Prepared.checkDepthPlan_sound fibDepthPlanMod_ok
  have hchar : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : G) ≠ 0 := by
    intro n hpos hle h0
    have hv := congrArg ZMod.val h0
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  obtain ⟨value, heap, hev, hrep⟩ :=
    fibPhysicalMod.depth_grouped_activated_heap_sound fibGenericArtifact certified bits fibPlanMod
      activated (by simp) valid signed rooted outside bound hchar checked arguments decoded
  obtain ⟨⟨g, hexp⟩, hcov⟩ := Fib.front Fib.fibTypedLowered.frontEq
  have hev' : SourceSemantics.EvalFn fibSource.world (Lower.qualified (Lower.entryName 0))
      [.field x] [] value heap := by
    rw [qualified_entry0]
    exact hev
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    TypedClaim.typed_entry_source_sound_checked
      Fib.fibTypedLowered.frontEq Fib.fibTypedLowered.natCoreOk Fib.fibTypedLowered.loweredEq
      TypedGadgets.fieldCompatible64_goldilocks fibTypedWorld_source_ok hexp hev'
      (fun ns' hargs' => by
        have hlen : ns'.length = 1 := by
          have := congrArg List.length hargs'; simp at this; omega
        cases ns' with
        | nil => simp at hlen
        | cons a rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil => exact Fib.neverStuck Fib.fibTypedLowered.frontEq a)
  have hretEq : TypedRep.repOf Fib.fibTypedLowered.front.fir Fib.fibTypedLowered.shapeCert
      (TypedRep.scanFeatures Fib.fibTypedLowered.front.fir)
      (Fib.fibTypedLowered.shapeCert.fn g).ret = Fib.fibTypedLowered.retRep := by
    have h1 := Fib.fibTypedLowered.retRepEq
    rw [hrepGet, Option.some.injEq] at h1
    exact h1
  rw [hretEq] at htvr
  have hnsEq : ns = [x.val] := by
    cases ns with
    | nil => simp at hargs
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hargs
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Value.field.injEq, and_true] at hargs
        have ha : a < natLimit := hns a (List.mem_cons_self ..)
        have hv := congrArg ZMod.val hargs
        have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
        have hnl : natLimit = 2 ^ 56 := rfl
        rw [ZMod.val_natCast_of_lt (by omega)] at hv
        rw [hv]
  subst hnsEq
  obtain ⟨k, v, hrun, hobsEq⟩ := hsrc (hcov x.val)
  obtain ⟨n, hn, rfl, hny⟩ := TypedClaim.result_fieldNat Fib.fibTypedLowered.retRepFieldNat htvr hrep
  have hy : y.val = n := by
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    have hnl : natLimit = 2 ^ 56 := rfl
    rw [← hny, ZMod.val_natCast_of_lt (by omega)]
  have hobs : Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) v = some (.nat y.val) := by
    rw [hy]
    exact hobsEq
  exact Fib.obs_nat_eq_K1_fib Fib.fibTypedLowered.frontEq hrun hobs

/-! ## Section 4: Concrete Forward Simulation (`S8-01`) on `fibSource` & `fibPrepared` -/

private theorem u8Byte_check_exact {b : Nat} (hb : b < 256) :
    SourceSemantics.ExactEvalFn fibSource.world "U8Byte::check" [.field (b : G)] [] (.tuple []) [] := by
  have hprep : fibSource.world.prepare "U8Byte::check" [.field (b : G)] = .ok ([], [], .tuple []) := by
    simp only [Generic.Source.world, Generic.sourceWorld]
    have hsf : fibSource.program.sourceFunction? "U8Byte::check" = none := rfl
    rw [hsf]
    simp only [bind, Except.bind, pure, Except.pure, u8Byte_lookupMap_ok hb,
      Aiur.Generic.constantExpr, List.map_nil]
  exact .intro hprep (.tuple .nil)

private theorem nat_u56_bytes_recompose {n : Nat} (hn : n < 2 ^ 56) :
    let b0 := n % 256
    let b1 := (n / 256) % 256
    let b2 := (n / 65536) % 256
    let b3 := (n / 16777216) % 256
    let b4 := (n / 4294967296) % 256
    let b5 := (n / 1099511627776) % 256
    let b6 := (n / 281474976710656) % 256
    b0 + (256 * b1 + (65536 * b2 + (16777216 * b3 + (4294967296 * b4 +
      (1099511627776 * b5 + 281474976710656 * b6))))) = n := by
  dsimp only
  omega

private theorem fib_prepare_fn (nm : String) (v : G)
    {pnm : String} {body : Aiur.Generic.Expr G}
    (hsf : fibSource.program.sourceFunction? nm = some ⟨[], [(pnm, .field)], body⟩) :
    fibSource.world.prepare nm [.field v] = .ok ([], [(pnm, .field v)], body) := by
  simp only [Generic.Source.world, Generic.sourceWorld, hsf, Generic.SourceFunction.prepare,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    Value.type, Aiur.Generic.wellFormed, id_eq, List.all_cons, List.all_nil,
    Bool.and_true, and_self, ↓reduceIte]

private theorem matchPat_wildcard {v : Aiur.SourceValue G} :
    fibSource.world.matchPattern [] [] .wildcard v = .ok (some []) := by
  simp only [SourceSemantics.World.matchPattern, SourceSemantics.matchPatternWith, pure, Except.pure]

private theorem matchPat_bind {nm : String} {v : Aiur.SourceValue G} :
    fibSource.world.matchPattern [] [] (.bind nm) v = .ok (some [(nm, v)]) := by
  simp only [SourceSemantics.World.matchPattern, SourceSemantics.matchPatternWith, pure, Except.pure]

private theorem instanceName_empty (nm : String) :
    SourceSemantics.instanceName [] nm (some []) = nm := by
  simp [SourceSemantics.instanceName, Generic.Instance.symbol]

private theorem call_exact {locals : Aiur.Environment G Nat} {nm : String}
    {args : List (Aiur.Generic.Expr G)} {vals : List (Aiur.SourceValue G)} {res : Aiur.SourceValue G}
    (ha : SourceSemantics.ExactEvalArgs fibSource.world [] locals args [] vals [])
    (hf : SourceSemantics.ExactEvalFn fibSource.world nm vals [] res []) :
    SourceSemantics.ExactEvalExpr fibSource.world [] locals (.call nm (some []) args) [] res [] :=
  .call ha (by rw [instanceName_empty]; exact hf)

private theorem assertEq_exact {a : Aiur.Assertion} {x y : G} (h : x = y) :
    Aiur.Generic.Builtin.evalExact ([] : Aiur.Heap G) (.assertEq a) [.field x, .field y] (.tuple []) := by
  subst h
  change Aiur.evalAssertEq a (.field x) (.field x) = .ok (.tuple [])
  rw [Aiur.evalAssertEq, Aiur.Value.pointerFree.eq_1]
  simp

private theorem evalBinOp_sub_eq {a b c : G} (h : a - b = c) :
    Aiur.evalBinOp (Address := Nat) .sub (.field a) (.field b) = .ok (.field c) := by
  rw [← h]; rfl

private theorem evalBinOp_add_eq {a b c : G} (h : a + b = c) :
    Aiur.evalBinOp (Address := Nat) .add (.field a) (.field b) = .ok (.field c) := by
  rw [← h]; rfl

private theorem matchPat_lit0_hit :
    fibSource.world.matchPattern [] [] (.literal (0 : G)) (.field (0 : G)) = .ok (some []) := by
  simp [SourceSemantics.World.matchPattern, SourceSemantics.matchPatternWith, Aiur.Pattern.bindings]

private theorem matchPat_lit0_miss {v : G} (hne : v ≠ 0) :
    fibSource.world.matchPattern [] [] (.literal (0 : G)) (.field v) = .ok none := by
  simp [SourceSemantics.World.matchPattern, SourceSemantics.matchPatternWith,
    Aiur.Pattern.bindings, hne.symm]

private theorem selectArm_lit0_hit {e0 e1 : Aiur.Generic.Expr G} :
    SourceSemantics.selectArm fibSource.world [] [] (.field (0 : G))
      [(.literal (0 : G), e0), (.wildcard, e1)] = .ok (some ([], e0)) := by
  simp [SourceSemantics.selectArm, matchPat_lit0_hit, bind, Except.bind, pure, Except.pure]

private theorem selectArm_lit0_miss {v : G} (hne : v ≠ 0) {e0 e1 : Aiur.Generic.Expr G} :
    SourceSemantics.selectArm fibSource.world [] [] (.field v)
      [(.literal (0 : G), e0), (.wildcard, e1)] = .ok (some ([], e1)) := by
  simp [SourceSemantics.selectArm, matchPat_lit0_miss hne, matchPat_wildcard,
    bind, Except.bind, pure, Except.pure]

private def fibMain0BodyG : Aiur.Generic.Expr G :=
  .call "Prog::f0" (some []) [
    .letValue .wildcard (.call "Prog::check_u56" (some []) [.var "x0"]) (.var "x0")]

private def fibF0BodyG : Aiur.Generic.Expr G :=
  .call "Prog::f1" (some []) [.var "l0"]

private def fibF1BodyG : Aiur.Generic.Expr G :=
  .matchValue (.var "l1") [
    (.literal 0, .literal 0),
    (.wildcard,
      .letValue (.bind "l2") (.binary .sub (.var "l1") (.literal 1))
        (.matchValue (.var "l2") [
          (.literal 0, .literal 1),
          (.wildcard,
            .letValue (.bind "l3") (.binary .sub (.var "l1") (.literal 2))
              (.letValue (.bind "l4") (.call "Prog::f1" (some []) [.var "l3"])
                (.letValue (.bind "l5") (.binary .sub (.var "l1") (.literal 1))
                  (.letValue (.bind "l6") (.call "Prog::f1" (some []) [.var "l5"])
                    (.letValue (.bind "l8")
                      (.letValue (.bind "l7") (.binary .add (.var "l4") (.var "l6"))
                        (.letValue .wildcard (.call "Prog::check_u56" (some []) [.var "l7"]) (.var "l7")))
                      (.var "l8"))))))
        ]))
  ]

private def fibCheckU56BodyG : Aiur.Generic.Expr G :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (.var "x") "bytes_le")
    (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b0"])
      (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b1"])
        (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b2"])
          (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b3"])
            (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b4"])
              (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b5"])
                (.letValue .wildcard (.call "U8Byte::check" (some []) [.var "b6"])
                  (.letValue .wildcard
                    (.builtin (.assertEq { message := some "u56: top byte must be zero" }) [.var "b7", .literal 0])
                    (.letValue .wildcard
                      (.builtin (.assertEq { message := some "u56: bytes do not recompose" })
                        [.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                              (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
                                (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
                                  (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
                                    (.binary .mul (.literal 281474976710656) (.var "b6"))))))),
                         .var "x"])
                      (.tuple []))))))))))

private theorem fibMain0BodyG_eq : fibQualProg.functions[0].body = fibMain0BodyG :=
  exprEq_sound _ _ (by decide +kernel)

private theorem fibF0BodyG_eq : fibQualProg.functions[1].body = fibF0BodyG :=
  exprEq_sound _ _ (by decide +kernel)

private theorem fibF1BodyG_eq : fibQualProg.functions[2].body = fibF1BodyG :=
  exprEq_sound _ _ (by decide +kernel)

private theorem fibCheckU56BodyG_eq : fibQualProg.functions[4].body = fibCheckU56BodyG :=
  exprEq_sound _ _ (by decide +kernel)

private theorem check_u56_exact {n : Nat} (hn : n < 2 ^ 56) :
    SourceSemantics.ExactEvalFn fibSource.world "Prog::check_u56" [.field (n : G)] [] (.tuple []) [] := by
  let b0 : Nat := n % 256
  let b1 : Nat := (n / 256) % 256
  let b2 : Nat := (n / 65536) % 256
  let b3 : Nat := (n / 16777216) % 256
  let b4 : Nat := (n / 4294967296) % 256
  let b5 : Nat := (n / 1099511627776) % 256
  let b6 : Nat := (n / 281474976710656) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by omega)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by omega)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by omega)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by omega)
  have hb4 : b4 < 256 := Nat.mod_lt _ (by omega)
  have hb5 : b5 < 256 := Nat.mod_lt _ (by omega)
  have hb6 : b6 < 256 := Nat.mod_lt _ (by omega)
  let hintConst : Aiur.Constant G :=
    .tuple [.field (b0 : G), .field (b1 : G), .field (b2 : G), .field (b3 : G),
            .field (b4 : G), .field (b5 : G), .field (b6 : G), .field (0 : G)]
  have htyped : fibSource.world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore hintConst = true := by
    simp [Generic.Source.world, Generic.sourceWorld, Aiur.Generic.Ty.toCore,
      hintConst, Aiur.Generic.hasType, Aiur.Generic.wellFormed, Aiur.Value.type]
  have hmp8 : fibSource.world.matchPattern [] []
      (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
               .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) hintConst.toValue =
      .ok (some [("b0", .field (b0 : G)), ("b1", .field (b1 : G)), ("b2", .field (b2 : G)),
                 ("b3", .field (b3 : G)), ("b4", .field (b4 : G)), ("b5", .field (b5 : G)),
                 ("b6", .field (b6 : G)), ("b7", .field (0 : G))]) := by
    simp [hintConst, Aiur.Constant.toValue, Aiur.Value.mapAddress,
      SourceSemantics.World.matchPattern, SourceSemantics.matchPatternWith,
      SourceSemantics.matchListWith, bind, Except.bind, pure, Except.pure]
  have hprep : fibSource.world.prepare "Prog::check_u56" [.field (n : G)] =
      .ok ([], [("x", .field (n : G))], fibCheckU56BodyG) := by
    have hp := fib_prepare_fn "Prog::check_u56" (n : G) fib_sourceFn_eq.2.2.2.1
    rwa [fibCheckU56BodyG_eq] at hp
  refine .intro hprep ?_
  dsimp only [fibCheckU56BodyG]
  refine .letValue (.hint (.var rfl) (value := hintConst) htyped) hmp8 ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb0)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb1)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb2)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb3)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb4)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb5)) matchPat_wildcard ?_
  refine .letValue (call_exact (.cons (.var rfl) .nil) (u8Byte_check_exact hb6)) matchPat_wildcard ?_
  refine .letValue (.builtin (.cons (.var rfl) (.cons .literal .nil)) (assertEq_exact rfl)) matchPat_wildcard ?_
  have hrecompG :
      ((b0 : G) + ((256 : G) * (b1 : G) + ((65536 : G) * (b2 : G) +
        ((16777216 : G) * (b3 : G) + ((4294967296 : G) * (b4 : G) +
          ((1099511627776 : G) * (b5 : G) + (281474976710656 : G) * (b6 : G))))))) = (n : G) := by
    have hnat :
        b0 + (256 * b1 + (65536 * b2 + (16777216 * b3 + (4294967296 * b4 +
          (1099511627776 * b5 + 281474976710656 * b6))))) = n :=
      nat_u56_bytes_recompose hn
    have hcast := congrArg (fun k : Nat => (k : G)) hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  refine .letValue (.builtin
    (.cons
      (.binary (.var rfl)
        (.binary (.binary .literal (.var rfl) rfl)
          (.binary (.binary .literal (.var rfl) rfl)
            (.binary (.binary .literal (.var rfl) rfl)
              (.binary (.binary .literal (.var rfl) rfl)
                (.binary (.binary .literal (.var rfl) rfl)
                  (.binary .literal (.var rfl) rfl)
                  rfl)
                rfl)
              rfl)
            rfl)
          rfl)
        rfl)
      (.cons (.var rfl) .nil))
    (assertEq_exact hrecompG)) matchPat_wildcard ?_
  exact .tuple .nil

private theorem lt_u56_of_fib_lt_u56 {n : Nat} (h : K1.fib n < 2 ^ 56) : n < 2 ^ 56 := by
  by_cases hsmall : n < 100
  · omega
  · exfalso
    have hmono : ∀ a b, a ≤ b → K1.fib a ≤ K1.fib b := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | @step c hle ih =>
        cases c with
        | zero => exact Nat.le_trans ih (by decide)
        | succ d =>
          change K1.fib a ≤ K1.fib (d + 2)
          have hrec : K1.fib (d + 2) = K1.fib d + K1.fib (d + 1) := rfl
          omega
    have h100 : 2 ^ 56 ≤ K1.fib 100 := by decide
    have := hmono 100 n (by omega)
    omega

private theorem fib_f1_exact :
    ∀ x : Nat, K1.fib x < 2 ^ 56 →
      SourceSemantics.ExactEvalFn fibSource.world "Prog::f1" [.field (x : G)] []
        (.field (K1.fib x : G)) [] := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hbound
    have hlt : x < 2 ^ 56 := lt_u56_of_fib_lt_u56 hbound
    have hprep : fibSource.world.prepare "Prog::f1" [.field (x : G)] =
        .ok ([], [("l1", .field (x : G))], fibF1BodyG) := by
      have hp := fib_prepare_fn "Prog::f1" (x : G) fib_sourceFn_eq.2.2.1
      rwa [fibF1BodyG_eq] at hp
    refine .intro hprep ?_
    dsimp only [fibF1BodyG]
    match x with
    | 0 =>
      refine .matchValue (.var rfl) selectArm_lit0_hit ?_
      exact .literal
    | 1 =>
      have hne0 : (1 : G) ≠ (0 : G) := by decide
      refine .matchValue (.var rfl) (selectArm_lit0_miss hne0) ?_
      have hsub : (1 : G) - (1 : G) = (0 : G) := sub_self (1 : G)
      refine .letValue (.binary (.var rfl) .literal (evalBinOp_sub_eq hsub)) matchPat_bind ?_
      refine .matchValue (.var rfl) selectArm_lit0_hit ?_
      exact .literal
    | m + 2 =>
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
      have hne0 : ((m + 2 : Nat) : G) ≠ (0 : G) := by
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      have hsub1 : ((m + 2 : Nat) : G) - (1 : G) = ((m + 1 : Nat) : G) := by
        push_cast; ring
      have hne1 : ((m + 1 : Nat) : G) ≠ (0 : G) := by
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
        omega
      have hsub2 : ((m + 2 : Nat) : G) - (2 : G) = (m : G) := by
        push_cast; ring
      have hfEq : K1.fib (m + 2) = K1.fib m + K1.fib (m + 1) := rfl
      have hm0 : K1.fib m < 2 ^ 56 := by omega
      have hm1 : K1.fib (m + 1) < 2 ^ 56 := by omega
      have ev0 := ih m (by omega) hm0
      have ev1 := ih (m + 1) (by omega) hm1
      refine .matchValue (.var rfl) (selectArm_lit0_miss hne0) ?_
      refine .letValue (.binary (.var rfl) .literal (evalBinOp_sub_eq hsub1)) matchPat_bind ?_
      refine .matchValue (.var rfl) (selectArm_lit0_miss hne1) ?_
      refine .letValue (.binary (.var rfl) .literal (evalBinOp_sub_eq hsub2)) matchPat_bind ?_
      refine .letValue (call_exact (.cons (.var rfl) .nil) ev0) matchPat_bind ?_
      refine .letValue (.binary (.var rfl) .literal (evalBinOp_sub_eq hsub1)) matchPat_bind ?_
      refine .letValue (call_exact (.cons (.var rfl) .nil) ev1) matchPat_bind ?_
      have hsum : (K1.fib m : G) + (K1.fib (m + 1) : G) = (K1.fib (m + 2) : G) := by
        rw [hfEq, Nat.cast_add]
      refine .letValue
        (.letValue (.binary (.var rfl) (.var rfl) (evalBinOp_add_eq hsum)) matchPat_bind
          (.letValue (call_exact (.cons (.var rfl) .nil) (check_u56_exact hbound)) matchPat_wildcard (.var rfl)))
        matchPat_bind
        (.var rfl)

private theorem fib_f0_exact {x : Nat} (hbound : K1.fib x < 2 ^ 56) :
    SourceSemantics.ExactEvalFn fibSource.world "Prog::f0" [.field (x : G)] []
      (.field (K1.fib x : G)) [] := by
  have hprep : fibSource.world.prepare "Prog::f0" [.field (x : G)] =
      .ok ([], [("l0", .field (x : G))], fibF0BodyG) := by
    have hp := fib_prepare_fn "Prog::f0" (x : G) fib_sourceFn_eq.2.1
    rwa [fibF0BodyG_eq] at hp
  refine .intro hprep ?_
  dsimp only [fibF0BodyG]
  exact call_exact (.cons (.var rfl) .nil) (fib_f1_exact x hbound)

/-- **100% Unconditional Source-Level Forward Simulation for `K1.fib` (`S8-01`)**:
for every `x : Nat` with `K1.fib x < 2 ^ 56`, `fibSource.world` evaluates `Prog::main0(x)`
to `K1.fib x` with zero heap allocation (`[]`). -/
theorem fib_source_forward_exact_of_K1_fib (x : Nat) (hbound : K1.fib x < 2 ^ 56) :
    SourceSemantics.ExactEvalFn fibSource.world "Prog::main0" [.field (x : G)] []
      (.field (K1.fib x : G)) [] := by
  have hlt : x < 2 ^ 56 := lt_u56_of_fib_lt_u56 hbound
  have hprep : fibSource.world.prepare "Prog::main0" [.field (x : G)] =
      .ok ([], [("x0", .field (x : G))], fibMain0BodyG) := by
    have hp := fib_prepare_fn "Prog::main0" (x : G) fib_sourceFn_eq.1
    rwa [fibMain0BodyG_eq] at hp
  refine .intro hprep ?_
  dsimp only [fibMain0BodyG]
  exact call_exact
    (.cons (.letValue (call_exact (.cons (.var rfl) .nil) (check_u56_exact hlt)) matchPat_wildcard (.var rfl)) .nil)
    (fib_f0_exact hbound)

/-- **100% Unconditional Forward Simulation into `fibPlanMod.checkMemo` (`S8-01` → Square 7)**:
for EVERY `x : Nat` with `K1.fib x < 2 ^ 56` (zero resource or `hRefRefl` hypotheses!),
produces a valid `WidthROM`, wires, output, lifted root, and trace rows accepted by
`fibPlanMod.checkMemo` for `Prog::main0(x) = K1.fib x`. -/
theorem fib_source_forward_checkMemo_of_K1_fib (x : Nat) (hbound : K1.fib x < 2 ^ 56) :
    ∃ encode : Nat → G,
      let wrom := WidthROM.ofHeapEncode [] encode fibSpecialized.program.enums
      ∃ wires output liftedRoot rows,
        DecodesValues fibGenericArtifact.system.enums wires (entryValues [.field (x : G)]) ∧
        output.decode fibGenericArtifact.system.enums = some (.field (K1.fib x : G)) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        Depth.erase fibDcfg liftedRoot =
          Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        liftedRoot.channel ∉ fibDcfg.names ∧
        fibPlanMod.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () := by
  have hcap : ([] : Heap G).length ≤ Fintype.card G := Nat.zero_le _
  obtain ⟨encode, hdistinct⟩ := Aiur.heap_address_embedding ([] : Heap G) hcap
  obtain ⟨wires, output, hdec, hout, hwromValid, hsigned, hderPhys, _, _⟩ :=
    fibGenericArtifact.physical_heap_complete_exact fibPhysicalMod (by simp)
      (fib_source_forward_exact_of_K1_fib x hbound) encode hdistinct
  obtain ⟨certified, _, activated⟩ := Physical.Prepared.checkDepthPlan_sound fibDepthPlanMod_ok
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  obtain ⟨origChip, hfound⟩ :=
    Option.isSome_iff_exists.mp (fibGenericArtifact.valid.entry_chip (name := "Prog::main0") (by simp))
  have hnotCfg : "Prog::main0" ∉ fibDcfg.names := by decide
  set wrom := WidthROM.ofHeapEncode [] encode fibSpecialized.program.enums
  obtain ⟨tree, hbudget⟩ := fibDcfg_depthCap (Circuit.Erasure.rawROM wrom) hderPhys
  have hexact := Depth.exactSlotsBalanced_of_exactExclusive hfacts
    (fibDcfg_exactExclusive (Circuit.Erasure.rawROM wrom)) tree
  have hderDepth := Depth.derives_complete_of_depthCertified certified tree hbudget hexact
  set d := Depth.sccHeight fibDcfg tree
  set liftedRoot :=
    Depth.liftMessage fibDcfg d
      (Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩)
  have hctx := fibPhysicalMod.depth_checkContext hfacts
    (root := ⟨"Prog::main0", wires, output⟩) hwromValid hfound d
  obtain ⟨liftedTree⟩ := hderDepth
  obtain ⟨rows, _, _, hcheck⟩ :=
    fibPlanMod.checkMemo_complete_unit activated fibPlanMod_names_nodup hctx liftedTree
  refine ⟨encode, wires, output, liftedRoot, rows, hdec, by simpa [Value.mapAddress] using hout,
    hwromValid, hsigned, Depth.erase_liftMessage fibDcfg d _, ?_, hcheck⟩
  simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg

/-- **100% Unconditional concrete numeric witness (`K1.fib 5 = 5`) through `fibPlanMod.checkMemo`.** -/
theorem fib_5_source_checkMemo :
    ∃ encode : Nat → G,
      let wrom := WidthROM.ofHeapEncode [] encode fibSpecialized.program.enums
      ∃ wires output liftedRoot rows,
        DecodesValues fibGenericArtifact.system.enums wires (entryValues [.field (5 : G)]) ∧
        output.decode fibGenericArtifact.system.enums = some (.field (5 : G)) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        Depth.erase fibDcfg liftedRoot =
          Circuit.Erasure.message fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        liftedRoot.channel ∉ fibDcfg.names ∧
        fibPlanMod.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () := by
  have h5 : K1.fib 5 = 5 := rfl
  have h := fib_source_forward_checkMemo_of_K1_fib 5 (by decide)
  rwa [h5] at h

/-! ## Bundled Module-Level Transport onto `Fib.fibTypedModule` & `CompiledCert.TypedCert` -/

private structure FibBackendBundle (m : Aiur.Modules.Program G) where
  prepared : Aiur.Modules.Prepared m
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system fibDcfg physical.system) fibId
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program fibDcfg fibMeasures plan = true
  entry : Aiur.Modules.Selection m prepared.environment.assembly.instances
  selected : prepared.find? "Prog::main0" = some entry
  entryNameEq : entry.resolved.name = Lower.qualified (Lower.entryName 0)
  worldOk : TypedWorld.checkTypedWorld prepared.environment.source Fib.fibTypedLowered.lowered = true
  planNamesNodup : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
  evalMain : ∀ x : Nat, K1.fib x < 2 ^ 56 →
    prepared.ExactEvalFn (Lower.qualified (Lower.entryName 0))
      [.field (x : G)] (.field (K1.fib x : G)) []
  excl : ∀ rom : Aiur.WireROM G, Depth.ExactExclusive fibDcfg physical.system rom
  depthCap : ∀ (rom : Aiur.WireROM G) {msg : Circuit.Message G},
    Circuit.Derives physical.system rom msg →
    ∃ t : Circuit.Derivation physical.system rom msg,
      Depth.maxSccHeight fibDcfg t ≤ 2 ^ fibDcfg.bits

private def fibBackendSpec (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    FibBackendBundle fibSpecMod where
  prepared := fibPreparedMod hRefRefl
  compiled := fibCompiledMod hRefRefl
  physical := fibPhysicalMod
  plan := fibPlanMod
  depthPlanOk := fibDepthPlanMod_ok
  entry := fibMainSelection hRefRefl
  selected := rfl
  entryNameEq := qualified_entry0.symm
  worldOk := fibTypedWorld_source_ok
  planNamesNodup := fibPlanMod_names_nodup
  evalMain := fun x hbound =>
    ⟨fibMainSelection hRefRefl, by rw [qualified_entry0]; rfl, fib_source_forward_exact_of_K1_fib x hbound⟩
  excl := fibDcfg_exactExclusive
  depthCap := fibDcfg_depthCap

@[irreducible]
private noncomputable def fibBackend (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    FibBackendBundle Fib.fibTypedModule :=
  fibTypedModule_eq.symm ▸ fibBackendSpec hRefRefl

/-- **Concrete, kernel-verified `Aiur.Modules.Prepared` witness for `Fib.fibTypedModule`.** -/
noncomputable def fibPrepared (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Aiur.Modules.Prepared Fib.fibTypedModule :=
  (fibBackend hRefRefl).prepared

/-- **Concrete kernel-verified `TypedWorld.checkTypedWorld` witness for `Fib.fibTypedModule`.** -/
theorem fibTypedWorld_ok (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    TypedWorld.checkTypedWorld (fibPrepared hRefRefl).environment.source Fib.fibTypedLowered.lowered = true :=
  (fibBackend hRefRefl).worldOk

/-- **Concrete compiled `Aiur.Optimized.ModulesArtifact` for `fibPrepared`.** -/
noncomputable def fibCompiled (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Aiur.Optimized.ModulesArtifact (fibPrepared hRefRefl) :=
  (fibBackend hRefRefl).compiled

/-- **Concrete `Aiur.Optimized.Physical.Prepared` witness for `fibCompiled.circuit.artifact`.** -/
noncomputable def fibPhysical (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Aiur.Optimized.Physical.Prepared (fibCompiled hRefRefl).circuit.artifact :=
  (fibBackend hRefRefl).physical

/-- **Concrete depth-grouped `Aiur.Optimized.Grouping.Plan` for `fibPhysical`.** -/
noncomputable def fibPlan (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system fibDcfg (fibPhysical hRefRefl).system) fibId :=
  (fibBackend hRefRefl).plan

/-- **Concrete kernel-verified `Physical.Prepared.checkDepthPlan` witness for `fibPlan`.** -/
theorem fibDepthPlan_ok (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    (fibPhysical hRefRefl).checkDepthPlan (fibCompiled hRefRefl).circuit.inlined.program
      fibDcfg fibMeasures (fibPlan hRefRefl) = true :=
  (fibBackend hRefRefl).depthPlanOk

/-- **Concrete `Aiur.Modules.Selection` entry for `Prog::main0` on `Fib.fibTypedModule`.** -/
noncomputable def fibMainEntry (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    Aiur.Modules.Selection Fib.fibTypedModule (fibPrepared hRefRefl).environment.assembly.instances :=
  (fibBackend hRefRefl).entry

/-- **Concrete `CompiledCert.TypedCert` for `Fib.fibTypedLowered` (`K1.fib`)**:
discharges EVERY compiler, world-check, optimization, physical deduplication, depth-plan,
and entry-selection obligation strictly inside Lean's kernel, parameterized by the
canonical `.ixa` program package bytes `bytes` and `encodeCheckedPlan` proof `hBytes`. -/
noncomputable def fibTypedCert (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (bytes : ByteArray)
    (hBytes : CompiledCert.encodeCheckedPlan (fibCompiled hRefRefl) (fibPhysical hRefRefl)
      fibDcfg fibMeasures (fibPlan hRefRefl) = .ok bytes) :
    CompiledCert.TypedCert
      (P := Fib.fibTypedLowered.front.fir)
      (shapeCert := Fib.fibTypedLowered.shapeCert)
      (sched := {})
      (lp := Fib.fibTypedLowered.lowered)
      (fibPrepared hRefRefl) 0 where
  lowered := Fib.fibTypedLowered.loweredEq
  natCoreOk := Fib.fibTypedLowered.natCoreOk
  worldOk := fibTypedWorld_ok hRefRefl
  id := fibId
  compiled := fibCompiled hRefRefl
  physical := fibPhysical hRefRefl
  dcfg := fibDcfg
  measures := fibMeasures
  plan := fibPlan hRefRefl
  depthPlanOk := fibDepthPlan_ok hRefRefl
  external := "Prog::main0"
  entry := fibMainEntry hRefRefl
  selected := (fibBackend hRefRefl).selected
  entryNameEq := (fibBackend hRefRefl).entryNameEq
  artifactKind := .program
  artifactBytes := bytes
  artifactBytesValid := hBytes
  artifactDigest := Ixon.Address.blake3Pure bytes
  digestEq := rfl

/-- **ZERO-COMPILER-HYPOTHESIS Backward Soundness on `(fibCompiled, fibPlan)` (`S8-05` part 3)**:
given ANY valid `checkMemo` trace accepted by `fibPlan hRefRefl` asserting `Prog::main0(x) = y`,
**`y.val = K1.fib x.val`** (definitionally matching `(fibTypedCert hRefRefl bytes hBytes)`). -/
theorem fib_concrete_typedCert_backward_eq_K1_fib
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    {x y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed (fibCompiled hRefRefl).circuit.system
      ⟨(fibMainEntry hRefRefl).resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase fibDcfg root =
      Aiur.Circuit.Erasure.message (fibCompiled hRefRefl).circuit.system
        ⟨(fibMainEntry hRefRefl).resolved.name, wires, output⟩)
    (outside : root.channel ∉ fibDcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : (fibPlan hRefRefl).checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues (fibCompiled hRefRefl).specialized.program.enums wires
      (Aiur.entryValues [.field x]))
    (decoded : output.decode (fibCompiled hRefRefl).specialized.program.enums = some (.field y)) :
    y.val = K1.fib x.val := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound (fibDepthPlan_ok hRefRefl)
  exact Fib.fib_typed_accepted_eq_K1_fib (fibPrepared hRefRefl) (fibTypedWorld_ok hRefRefl)
    ⟨fibId, fibCompiled hRefRefl, fibPhysical hRefRefl, fibDcfg, fibPlan hRefRefl,
      "Prog::main0", fibMainEntry hRefRefl, rom, wires, output, root, rows, certified, bits,
      activated, (fibBackend hRefRefl).selected, (fibBackend hRefRefl).entryNameEq, valid, signed,
      rooted, outside, bound, checked, arguments, decoded⟩

/-- **Concrete Module-Level Forward Simulation for `K1.fib` (exact heap `[]`)**:
for every `x : Nat` with `K1.fib x < 2 ^ 56`, `fibPrepared` evaluates `Prog::main0(x)`
to `K1.fib x` with zero heap allocation (`heap = []`). -/
theorem fib_typed_forward_exact_of_K1_fib
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (x : Nat) (hbound : K1.fib x < 2 ^ 56) :
    (fibPrepared hRefRefl).ExactEvalFn (Lower.qualified (Lower.entryName 0))
      [.field (x : G)] (.field (K1.fib x : G)) [] :=
  (fibBackend hRefRefl).evalMain x hbound

/-- **Concrete Module-Level Forward Simulation for `K1.fib` (`S8-01`)**:
for every `x : Nat` with `K1.fib x < 2 ^ 56`, there exists a final heap `h'` such that
`fibPrepared.ExactEvalFn "Prog::main0" [.field (x : G)] (.field (K1.fib x : G)) h'`. -/
theorem fib_typed_forward_of_K1_fib
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (x : Nat) (hbound : K1.fib x < 2 ^ 56) :
    ∃ h', (fibPrepared hRefRefl).ExactEvalFn (Lower.qualified (Lower.entryName 0))
      [.field (x : G)] (.field (K1.fib x : G)) h' :=
  ⟨[], fib_typed_forward_exact_of_K1_fib hRefRefl x hbound⟩

/-- **Concrete Forward Simulation into `(fibPlan hRefRefl).checkMemo` (`S8-01` → Square 7)**:
for EVERY `x : Nat` with `K1.fib x < 2 ^ 56` (zero resource-bound hypotheses!),
produces a valid `WidthROM`, wires, output, lifted root, and trace rows accepted by
`(fibPlan hRefRefl).checkMemo` (definitionally `(fibTypedCert hRefRefl bytes hBytes).plan.checkMemo`)
for `Prog::main0(x) = K1.fib x`. -/
theorem fib_typed_forward_checkMemo_of_K1_fib
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (x : Nat) (hbound : K1.fib x < 2 ^ 56) :
    ∃ entry, (fibPrepared hRefRefl).find? (Lower.qualified (Lower.entryName 0)) = some entry ∧
      ∃ encode : Nat → G,
        let wrom := WidthROM.ofHeapEncode [] encode (fibCompiled hRefRefl).specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues (fibCompiled hRefRefl).circuit.system.enums wires
            (entryValues [.field (x : G)]) ∧
          output.decode (fibCompiled hRefRefl).circuit.system.enums =
            some (.field (K1.fib x : G)) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed (fibCompiled hRefRefl).circuit.system
            ⟨entry.resolved.name, wires, output⟩ ∧
          Depth.erase fibDcfg liftedRoot =
            Circuit.Erasure.message (fibCompiled hRefRefl).circuit.system
              ⟨entry.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ fibDcfg.names ∧
          (fibPlan hRefRefl).checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () := by
  have hcap : ([] : Heap G).length ≤ Fintype.card G := Nat.zero_le _
  obtain ⟨entry, hfind, encode, wires, output, liftedRoot, rows,
    hdec, hout, hvalid, hsigned, herase, houtCfg, hcheck, _, _⟩ :=
    Sq7Bridge.modulesArtifact_depth_grouped_checkMemo_complete_exact
      (fibCompiled hRefRefl) (fibPhysical hRefRefl) (fibPlan hRefRefl)
      (fibDepthPlan_ok hRefRefl) (fibBackend hRefRefl).planNamesNodup
      (fib_typed_forward_exact_of_K1_fib hRefRefl x hbound)
      hcap (fibBackend hRefRefl).excl (fun {_} _ _ {_} {_} _ _ _ hder => (fibBackend hRefRefl).depthCap _ hder)
  exact ⟨entry, hfind, encode, wires, output, liftedRoot, rows,
    hdec, by simpa [Value.mapAddress] using hout, hvalid, hsigned, herase, houtCfg, hcheck⟩

/-- **Concrete numeric witness (`K1.fib 5 = 5`) through `fibPrepared.ExactEvalFn`.** -/
theorem fib_5_exactEvalFn (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    (fibPrepared hRefRefl).ExactEvalFn (Lower.qualified (Lower.entryName 0))
      [.field (5 : G)] (.field (5 : G)) [] := by
  have h5 : K1.fib 5 = 5 := rfl
  have h := fib_typed_forward_exact_of_K1_fib hRefRefl 5 (by decide)
  rwa [h5] at h

/-- **Concrete numeric witness (`K1.fib 5 = 5`) through `(fibPlan hRefRefl).checkMemo`.** -/
theorem fib_5_checkMemo (hRefRefl : ∀ r : Modules.Ref, (r == r) = true) :
    ∃ entry, (fibPrepared hRefRefl).find? (Lower.qualified (Lower.entryName 0)) = some entry ∧
      ∃ encode : Nat → G,
        let wrom := WidthROM.ofHeapEncode [] encode (fibCompiled hRefRefl).specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues (fibCompiled hRefRefl).circuit.system.enums wires
            (entryValues [.field (5 : G)]) ∧
          output.decode (fibCompiled hRefRefl).circuit.system.enums = some (.field (5 : G)) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed (fibCompiled hRefRefl).circuit.system
            ⟨entry.resolved.name, wires, output⟩ ∧
          Depth.erase fibDcfg liftedRoot =
            Circuit.Erasure.message (fibCompiled hRefRefl).circuit.system
              ⟨entry.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ fibDcfg.names ∧
          (fibPlan hRefRefl).checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () := by
  have h5 : K1.fib 5 = 5 := rfl
  have h := fib_typed_forward_checkMemo_of_K1_fib hRefRefl 5 (by decide)
  rwa [h5] at h

/-! ## Section 5: Axiom Hygiene Fences -/

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fibTypedModule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibTypedModule_eq

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fibTypedWorld_source_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibTypedWorld_source_ok

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fibDepthPlanMod_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibDepthPlanMod_ok

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_concrete_source_backward_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_concrete_source_backward_eq_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_source_forward_exact_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_source_forward_exact_of_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_source_forward_checkMemo_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_source_forward_checkMemo_of_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_5_source_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_5_source_checkMemo

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fibTypedWorld_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibTypedWorld_ok

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fibDepthPlan_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibDepthPlan_ok

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_concrete_typedCert_backward_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_concrete_typedCert_backward_eq_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_typed_forward_exact_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_typed_forward_exact_of_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_typed_forward_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_typed_forward_of_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_typed_forward_checkMemo_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_typed_forward_checkMemo_of_K1_fib

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_5_exactEvalFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_5_exactEvalFn

/-- info: 'IxCC.AiurBackend.Sq8FibCert.fib_5_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fib_5_checkMemo

end IxCC.AiurBackend.Sq8FibCert
