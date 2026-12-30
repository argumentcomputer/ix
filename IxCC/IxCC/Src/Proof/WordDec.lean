import IxCC.Src.Table.Word
import IxCC.Src.Proof.Unfold

/-! # Refinement soundness for lowered fixed-width word decisions (`WordOp.decEq/decLt/decLe`)

Proves that lowering `UInt{8,16,32,64}.decEq`, `decLt`, and `decLe` via `.eqn` entries whose
bodies have the form `Table.decWordBody` (`@Decidable.intro _ (decWordBoolRhs p w op) _`):

1. **Zero `natPow` / `natMul` / `natDiv` / `natMod` (`decWordBoolRhs_mentions`,
   `decWordBoolRhs_no_natPow`):** every constant mentioned by `decWordBoolRhs p w op` is strictly
   among `UIntN.toNat`, `Nat.beq`, `Nat.ble`, and `Nat.succ`.
2. **Exact `SrcEval` refinement (`eval_decWordBoolRhs_eq`, `eval_decWordBody_eq`,
   `run_decWord_eq`):** on any valid word towers `va`, `vb` (`p.asWord? w va = some a`,
   `p.asWord? w vb = some b`), evaluating `decWordBody` (or running `f` resolved to `.eqn thm body`)
   produces `@Decidable.intro` whose `Bool` field is `p.boolValue resBool`, where
   `WordOp.eval w op a b = .dec resBool`, and `p.asBool? boolVal = some resBool`.
3. **Validator soundness (`checkDecWord_sound`):** every entry accepted by `Table.checkDecWord`
   passes `Table.checkEqn` and matches `Table.matchDecWordRhs`.

All proofs use only standard Lean axioms (`⊆ [propext, Classical.choice, Quot.sound]`), with
zero `sorry`, `native_decide`, or `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.Src.Proof.WordDec

open IxCC.Src
open IxCC.Src.Table
open IxCC.Sem (Result later later_succ)

/-- Program & unfolding-table preconditions for evaluating lowered word decisions at width `w`. -/
structure DecWordEnv (p : Program) (w : Width) (decIntro : CId) : Type where
  toNatC : CId
  thmToNat : CId
  hToNatPin : wordOpId p w .toNat = some toNatC
  hToNatRes : p.table.resolveOf toNatC = some (.word w .toNat thmToNat)
  beqC : CId
  hBeqPin : natOpId p .beq = some beqC
  hBeqRes : p.table.resolveOf beqC = some (.prim .beq)
  bleC : CId
  hBlePin : natOpId p .ble = some bleC
  hBleRes : p.table.resolveOf bleC = some (.prim .ble)
  succC : CId
  natInd : CId
  succTy : Term
  hSuccPin : p.known.natSucc = some succC
  hSuccRes : p.table.resolveOf succC = none
  hSuccDecl : p.decl? succC = some (.ctor true 0 natInd 1 0 1 succTy)
  hSuccNotZero : some succC ≠ p.known.natZero
  decInd : CId
  decTy : Term
  hDecRes : p.table.resolveOf decIntro = none
  hDecDecl : p.decl? decIntro = some (.ctor true 0 decInd 0 1 2 decTy)
  hDecNotZero : some decIntro ≠ p.known.natZero
  hDecNotSucc : some decIntro ≠ p.known.natSucc

/-- The boolean decision computed by `WordOp.eval w op a b` for `op ∈ [.decEq, .decLt, .decLe]`. -/
def decWordSpec : WordOp → Nat → Nat → Option Bool
  | .decEq, a, b => some (a == b)
  | .decLt, a, b => some (decide (a < b))
  | .decLe, a, b => some (decide (a ≤ b))
  | _, _, _ => none

theorem decWordSpec_eq_wordOp_eval (w : Width) (op : WordOp) (a b : Nat)
    (hdec : op.isDecision = true) :
    ∃ resBool, decWordSpec op a b = some resBool ∧ WordOp.eval w op a b = .dec resBool := by
  cases op with
  | decEq => exact ⟨a == b, rfl, rfl⟩
  | decLt => exact ⟨decide (a < b), rfl, rfl⟩
  | decLe => exact ⟨decide (a ≤ b), rfl, rfl⟩
  | _ => simp [WordOp.isDecision] at hdec

/-! ## Constant-mention bound (zero `natPow` / `natMul` / `natDiv` / `natMod`) -/

/-- Every constant mentioned by `decWordBoolRhs p w op` is one of `toNat`, `beq`, `ble`, or `natSucc`. -/
theorem decWordBoolRhs_mentions {p : Program} {w : Width} {op : WordOp} {t : Term}
    (ht : decWordBoolRhs p w op = some t) {c : CId} (hm : t.mentions c = true) :
    wordOpId p w .toNat = some c ∨
    natOpId p .beq = some c ∨
    natOpId p .ble = some c ∨
    p.known.natSucc = some c := by
  unfold decWordBoolRhs at ht
  cases htn : wordOpId p w .toNat with
  | none => simp [htn] at ht
  | some toNatC =>
    rw [htn] at ht
    cases op with
    | decEq =>
      cases hbeq : natOpId p .beq with
      | none => simp [hbeq] at ht
      | some beqC =>
        simp only [hbeq, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at ht
        subst ht
        simp only [Term.mentions, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, or_false] at hm
        rcases hm with (rfl | rfl) | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inl rfl
    | decLt =>
      cases hble : natOpId p .ble with
      | none => simp [hble] at ht
      | some bleC =>
        cases hsucc : p.known.natSucc with
        | none => simp [hble, hsucc] at ht
        | some succC =>
          simp only [hble, hsucc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at ht
          subst ht
          simp only [Term.mentions, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, or_false] at hm
          rcases hm with (rfl | rfl | rfl) | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inl rfl
    | decLe =>
      cases hble : natOpId p .ble with
      | none => simp [hble] at ht
      | some bleC =>
        simp only [hble, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at ht
        subst ht
        simp only [Term.mentions, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, or_false] at hm
        rcases hm with (rfl | rfl) | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inl rfl
    | _ => simp at ht

/-- `decWordBoolRhs p w op` never mentions any forbidden constant `badC` (such as `Nat.pow`,
`Nat.mul`, `Nat.div`, or `Nat.mod`) distinct from `toNat`, `beq`, `ble`, and `natSucc`. -/
theorem decWordBoolRhs_no_natPow {p : Program} {w : Width} {op : WordOp} {t : Term}
    (ht : decWordBoolRhs p w op = some t) {badC : CId}
    (h1 : wordOpId p w .toNat ≠ some badC)
    (h2 : natOpId p .beq ≠ some badC)
    (h3 : natOpId p .ble ≠ some badC)
    (h4 : p.known.natSucc ≠ some badC) :
    t.mentions badC = false := by
  cases hm : t.mentions badC with
  | false => rfl
  | true =>
    rcases decWordBoolRhs_mentions ht hm with hc | hc | hc | hc
    · exact absurd hc h1
    · exact absurd hc h2
    · exact absurd hc h3
    · exact absurd hc h4

/-! ## `SrcEval` step lemmas for `toNat`, `Nat.succ`, `Nat.beq`, `Nat.ble`, `Decidable.intro` -/

private theorem eval_toNat_app {p : Program} {w : Width} {toNatC thmToNat : CId}
    (hRes : p.table.resolveOf toNatC = some (.word w .toNat thmToNat))
    {k : Nat} {ρ : Env} {e : Term} {v : Value} {n : Nat}
    (he : eval p k [] ρ e = .ok v) (hw : p.asWord? w v = some n) :
    eval p k [] ρ (.app (.const toNatC []) e .strict .rel) = .ok (.lit n) := by
  have harity : p.headArity (.word w .toNat) = 1 := by
    simp [Program.headArity, WordOp.srcArity, WordOp.isDivWide, WordOp.arity]
  rw [eval_app, eval_const, List.map_nil, evalConst_eq, hRes]
  dsimp only
  rw [headValue_eq]
  simp only [harity, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Result.bind, Rel.irrAt, Rel.irrWhen, PropWhen.holds, he, apply_pap, List.nil_append,
    List.length_singleton, beq_self_eq_true]
  rw [fire_word]
  have hslots : Program.wordForceSlots w .toNat [.val v] = some [.val v] := by
    simp [Program.wordForceSlots, WordOp.isDivWide]
  rw [hslots]
  dsimp only
  rw [forceAll_cons, force_val, forceAll_nil]
  simp [Result.bind, Program.wordValue, WordOp.arity, hw, WordOp.eval, Program.wordResult]

private theorem eval_succ_app {p : Program} {succC natInd : CId} {succTy : Term}
    (hPin : p.known.natSucc = some succC)
    (hRes : p.table.resolveOf succC = none)
    (hDecl : p.decl? succC = some (.ctor true 0 natInd 1 0 1 succTy))
    (hNotZero : some succC ≠ p.known.natZero)
    {k : Nat} {ρ : Env} {e : Term} {n : Nat}
    (he : eval p k [] ρ e = .ok (.lit n)) :
    eval p k [] ρ (.app (.const succC []) e .strict .rel) = .ok (.lit (n + 1)) := by
  have harity : p.headArity (.ctor succC) = 1 := by
    simp [Program.headArity, hDecl]
  rw [eval_app, eval_const, List.map_nil, evalConst_eq, hRes, hDecl]
  dsimp only
  rw [headValue_eq]
  simp only [harity, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Result.bind, Rel.irrAt, Rel.irrWhen, PropWhen.holds, he, apply_pap, List.nil_append,
    List.length_singleton, beq_self_eq_true]
  rw [fire_ctor, hDecl]
  simp only [List.drop_zero, List.take_zero, forceAll_cons, force_val, forceAll_nil, Result.bind,
    ctorResult]
  have hnz : (some succC == p.known.natZero) = false := beq_false_of_ne hNotZero
  have hns : (some succC == p.known.natSucc) = true := by rw [hPin]; exact beq_self_eq_true _
  simp [hnz, hns]

private theorem eval_prim2_app {p : Program} {opC : CId} {op : PrimOp}
    (hAr : op.arity = 2)
    (hRes : p.table.resolveOf opC = some (.prim op))
    {k : Nat} {ρ : Env} {e1 e2 : Term} {x y : Nat}
    (h1 : eval p k [] ρ e1 = .ok (.lit x))
    (h2 : eval p k [] ρ e2 = .ok (.lit y)) :
    eval p k [] ρ (.app (.app (.const opC []) e1 .strict .rel) e2 .strict .rel) =
      match op.eval2 x y with
      | .nat n => .ok (.lit n)
      | .bool b => p.boolValue b := by
  have harity : p.headArity (.prim op) = 2 := by simp [Program.headArity, hAr]
  rw [eval_app, eval_app, eval_const, List.map_nil, evalConst_eq, hRes]
  dsimp only
  rw [headValue_eq]
  simp only [harity, show (2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Result.bind, Rel.irrAt, Rel.irrWhen, PropWhen.holds, h1, apply_pap, List.nil_append,
    List.length_cons, List.length_nil, show (1 == 2) = false from rfl,
    show (1 < 2) from by decide, h2, List.cons_append, beq_self_eq_true]
  rw [fire_prim, forceAll_cons, force_val, forceAll_cons, force_val, forceAll_nil]
  simp [Result.bind, primValue, litArgs, PrimOp.evalLits, hAr]
  cases op.eval2 x y <;> rfl

/-! ## Main refinement soundness theorems -/

/-- **`decWordBoolRhs` evaluates to the exact `WordOp.eval` boolean** at every clock `k` on any
pair of valid word towers `(va, vb)`. -/
theorem eval_decWordBoolRhs_eq {p : Program} {w : Width} {decIntro : CId}
    (env : DecWordEnv p w decIntro) {op : WordOp} {boolRhs : Term}
    (hRhs : decWordBoolRhs p w op = some boolRhs)
    {va vb : Value} {a b : Nat}
    (ha : p.asWord? w va = some a) (hb : p.asWord? w vb = some b) (k : Nat) :
    ∃ resBool, WordOp.eval w op a b = .dec resBool ∧
      eval p k [] [.val vb, .val va] boolRhs = p.boolValue resBool := by
  have hvar1 : eval p k [] [.val vb, .val va] (.var 1) = .ok va := by
    rw [eval_var]; simp [force_val]
  have hvar0 : eval p k [] [.val vb, .val va] (.var 0) = .ok vb := by
    rw [eval_var]; simp [force_val]
  have htoA : eval p k [] [.val vb, .val va] (.app (.const env.toNatC []) (.var 1) .strict .rel) =
      .ok (.lit a) := eval_toNat_app env.hToNatRes hvar1 ha
  have htoB : eval p k [] [.val vb, .val va] (.app (.const env.toNatC []) (.var 0) .strict .rel) =
      .ok (.lit b) := eval_toNat_app env.hToNatRes hvar0 hb
  unfold decWordBoolRhs at hRhs
  rw [env.hToNatPin] at hRhs
  cases op with
  | decEq =>
    simp only [env.hBeqPin, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hRhs
    subst hRhs
    refine ⟨a == b, rfl, ?_⟩
    simpa [PrimOp.eval2] using eval_prim2_app (op := .beq) rfl env.hBeqRes htoA htoB
  | decLt =>
    simp only [env.hBlePin, env.hSuccPin, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hRhs
    subst hRhs
    have hsuccA : eval p k [] [.val vb, .val va]
        (.app (.const env.succC []) (.app (.const env.toNatC []) (.var 1) .strict .rel) .strict .rel) =
        .ok (.lit (a + 1)) :=
      eval_succ_app env.hSuccPin env.hSuccRes env.hSuccDecl env.hSuccNotZero htoA
    refine ⟨decide (a < b), rfl, ?_⟩
    have hlt : decide (a + 1 ≤ b) = decide (a < b) := by
      by_cases h : a < b <;> simp [h, Nat.succ_le_iff]
    simpa [PrimOp.eval2, hlt] using eval_prim2_app (op := .ble) rfl env.hBleRes hsuccA htoB
  | decLe =>
    simp only [env.hBlePin, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hRhs
    subst hRhs
    refine ⟨decide (a ≤ b), rfl, ?_⟩
    simpa [PrimOp.eval2] using eval_prim2_app (op := .ble) rfl env.hBleRes htoA htoB
  | _ => simp at hRhs

/-- **`decWordBody` refines `WordOp.eval` under `SrcEval`**: applying the lowered decision closure
to two valid word towers `(va, vb)` evaluates in 2 β-steps to `@Decidable.intro` carrying
`p.boolValue resBool`, where `WordOp.eval w op a b = .dec resBool`. -/
theorem eval_decWordBody_eq {p : Program} {w : Width} {decIntro : CId}
    (env : DecWordEnv p w decIntro) {op : WordOp} {propTerm proofTerm body : Term}
    (hBody : decWordBody p w op decIntro propTerm proofTerm = some body)
    {va vb : Value} {a b : Nat}
    (ha : p.asWord? w va = some a) (hb : p.asWord? w vb = some b) (k1 k : Nat) :
    ∃ resBool, WordOp.eval w op a b = .dec resBool ∧
      ((eval p k1 [] [] body).bind fun fv => applyAll p (k + 1) fv [.val va, .val vb]) =
        (p.boolValue resBool).bind fun boolVal =>
          .ok (.con decIntro [] [.val (.irr (some propTerm) [.val vb, .val va] [])]
            [boolVal, .irr (some proofTerm) [.val vb, .val va] []]) := by
  unfold decWordBody at hBody
  cases hty : pinnedId p (p.known.pins.wordTypes.lookup w) with
  | none => simp [hty] at hBody
  | some tyC =>
    cases hbr : decWordBoolRhs p w op with
    | none => simp [hty, hbr] at hBody
    | some boolRhs =>
      simp only [hty, hbr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hBody
      subst hBody
      obtain ⟨resBool, hEvalOp, hEvalBool⟩ := eval_decWordBoolRhs_eq env hbr ha hb k
      refine ⟨resBool, hEvalOp, ?_⟩
      -- Peel the 2 λs and fire 2 β-steps (`applyAll` runs each `apply` at `k + 1` → body at `k`).
      rw [eval_lam]
      simp only [Result.bind, applyAll_cons, applyAll_nil, apply_clo,
        PropWhen.allowsBeta, PropWhen.holds, Bool.not_false, ↓reduceIte, later_succ, eval_lam]
      -- Now evaluate `@Decidable.intro propTerm boolRhs proofTerm` at clock `k`.
      have hDecArity : p.headArity (.ctor decIntro) = 3 := by
        simp [Program.headArity, env.hDecDecl]
      have hnz : (some decIntro == p.known.natZero) = false := beq_false_of_ne env.hDecNotZero
      have hns : (some decIntro == p.known.natSucc) = false := beq_false_of_ne env.hDecNotSucc
      rw [eval_app, eval_app, eval_app, eval_const, List.map_nil, evalConst_eq, env.hDecRes,
        env.hDecDecl]
      dsimp only
      rw [headValue_eq]
      simp only [hDecArity, show (3 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Result.bind, Rel.irrAt, Rel.irrWhen, Rel.prf, PropWhen.always, PropWhen.holds,
        List.all_nil, apply_pap, List.nil_append, List.length_cons, List.length_nil,
        show (1 == 3) = false from rfl, show (1 < 3) from by decide, hEvalBool]
      cases hbv : p.boolValue resBool with
      | ok boolVal =>
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          Nat.zero_add, show (2 == 3) = false from rfl, show (2 < 3) from by decide,
          Bool.false_eq_true, ↓reduceIte]
        rw [apply_pap]
        simp only [hDecArity, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          Nat.zero_add, beq_self_eq_true, ↓reduceIte]
        rw [fire_ctor, env.hDecDecl]
        simp [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          forceAll_cons, force_val, forceAll_nil, Result.bind, ctorResult, hnz, hns]
      | trap => rfl
      | stuck => rfl
      | timeout => rfl
      | resource => rfl

/-- **End-to-end `Src.run` refinement soundness** for a constant `f` lowered via `.eqn thm body`
where `body` is `decWordBody p w op decIntro propTerm proofTerm`: running `f` on valid word
towers `(va, vb)` at clock `k + 1` returns `@Decidable.intro` carrying `p.boolValue resBool`,
and when `boolTrue`/`boolFalse` are distinct pins, `p.asBool?` recovers `resBool` verbatim. -/
theorem run_decWord_eq {p : Program} {w : Width} {f thm decIntro : CId}
    (env : DecWordEnv p w decIntro) {op : WordOp} {propTerm proofTerm body : Term}
    (hEntry : p.table.resolveOf f = some (.eqn thm body))
    (hBody : decWordBody p w op decIntro propTerm proofTerm = some body)
    {va vb : Value} {a b : Nat}
    (ha : p.asWord? w va = some a) (hb : p.asWord? w vb = some b) (k : Nat) :
    ∃ resBool, WordOp.eval w op a b = .dec resBool ∧
      run p (k + 1) f [va, vb] =
        (p.boolValue resBool).bind fun boolVal =>
          .ok (.con decIntro [] [.val (.irr (some propTerm) [.val vb, .val va] [])]
            [boolVal, .irr (some proofTerm) [.val vb, .val va] []]) := by
  obtain ⟨resBool, hOp, hEval⟩ := eval_decWordBody_eq env hBody ha hb k k
  refine ⟨resBool, hOp, ?_⟩
  rw [run_eq, evalConst_eq, hEntry]
  dsimp only
  rw [later_succ]
  simpa [List.map] using hEval

/-- `Program.asBool?` recovers `b` from `p.boolValue b` whenever `boolTrue` and `boolFalse` are
distinct pinned constants. -/
theorem asBool?_boolValue {p : Program} {bTrue bFalse : CId}
    (ht : p.known.boolTrue = some bTrue) (hf : p.known.boolFalse = some bFalse)
    (hne : bTrue ≠ bFalse) (b : Bool) :
    ∃ v, p.boolValue b = .ok v ∧ p.asBool? v = some b := by
  cases b
  · refine ⟨.con bFalse [] [] [], by simp [Program.boolValue, hf], ?_⟩
    have hft : (some bFalse == some bTrue) = false :=
      beq_false_of_ne (fun h => hne (Option.some.inj h).symm)
    simp [Program.asBool?, ht, hf, hft]
  · refine ⟨.con bTrue [] [] [], by simp [Program.boolValue, ht], ?_⟩
    simp [Program.asBool?, ht]

/-- **Soundness of `Table.checkDecWord`**: any entry accepted by `checkDecWord p f w op thm`
is a validated `.eqn thm' body` passing `checkEqn p f thm` for a decision operation `op` whose
2-binder RHS matches `matchDecWordRhs p w op`. -/
theorem checkDecWord_sound {p : Program} {f thm : CId} {w : Width} {op : WordOp} {entry : Resolve}
    (h : checkDecWord p f w op thm = .ok entry) :
    op.isDecision = true ∧
    ∃ thm' body, entry = .eqn thm' body ∧
      checkEqn p f thm = .ok (.eqn thm' body) ∧
      ∃ bs rhs decIntro propTerm proofTerm,
        Table.peelLams 2 body = some (bs, rhs) ∧
        matchDecWordRhs p w op rhs = some (decIntro, propTerm, proofTerm) := by
  unfold checkDecWord at h
  cases hd : op.isDecision with
  | false =>
    rw [hd] at h
    cases h
  | true =>
    rw [hd] at h
    simp only [↓reduceIte, bind, Except.bind] at h
    cases hce : checkEqn p f thm with
    | error e => rw [hce] at h; cases h
    | ok e =>
      rw [hce] at h
      cases e with
      | eqn thm' body =>
        dsimp only at h
        cases hpl : Table.peelLams 2 body with
        | none => rw [hpl] at h; cases h
        | some pr =>
          obtain ⟨bs, rhs⟩ := pr
          rw [hpl] at h
          cases hm : matchDecWordRhs p w op rhs with
          | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
          | some triple =>
            obtain ⟨decIntro, propTerm, proofTerm⟩ := triple
            simp only [hm, Option.isSome_some, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at h
            subst h
            exact ⟨rfl, thm', body, rfl, rfl, bs, rhs, decIntro, propTerm, proofTerm, hpl, hm⟩
      | _ => cases h

end IxCC.Src.Proof.WordDec
