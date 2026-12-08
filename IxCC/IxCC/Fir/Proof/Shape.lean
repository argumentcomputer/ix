import IxCC.Fir.Shape
import IxCC.Fir.Proof.Unfold
import IxCC.Src.Proof.NatMap

/-!
# Soundness of the shape checker at `Fir` (`IxCC.Fir.Proof.Shape`)

Design note: `plans/ONE-PIPELINE.md`, section 2.3.

* `leSound`: weakening (`Shape.le`) is sound.
* `primOkSound`: the rules for today's primitives are sound: a word operation returns a word of
  its result width, a `Nat` operation a literal, and the range rules their bounds.
* `rhsSound`, `evalSound`: checked code, run in an environment and under a join stack that
  have their shapes, returns a value of the function's result shape.
* `checkSound`, `codeSound`: the statements of `IxCC.Fir.Shape`, from the rules (`Checked`).
* `check_checked`: the Boolean checker implies the rules; `check_sound`, `check_codeSound`:
  the two together, the form a back end reads.
* `arrOk_sound`, `arrOkSound_fir`: the array rules `ArrOk` are sound in a model whose arrays the
  reader reads back, in particular at Fir's (`arrEnc`); `rhsSound` reads them through `RhsOk.arr`,
  and the checker decides them (`arrOk`: `arrShape_ok`, `arrOk_rhsOk`).

`rhsSound`, `evalSound`, `codeSound`, `checkSound` and the `check_*` forms are stated at Fir's
array reader `arrEnc`, the one Fir's values use (the array rules read arrays as Fir holds them);
`leSound`, `primOkSound`, `callSound`, `arrOk_sound` and the lemmas that read no right-hand side
hold at every reader.
-/

set_option autoImplicit false

namespace IxCC.Fir.Proof.Shape

open IxCC.Shape
open IxCC.Fir
open IxCC.Fir.Shape
open IxCC.Sem (Result later)

/-! ## Outcomes -/

theorem ofOption_ok {α : Type} {o : Option α} {v : α} (h : Result.ofOption o = .ok v) :
    o = some v := by
  cases o with
  | none => cases h
  | some x => cases h; rfl

theorem bind_ok {α β : Type} {r : Result α} {f : α → Result β} {v : β}
    (h : r.bind f = .ok v) : ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | timeout => cases h
  | resource _ => cases h
  | trap => cases h
  | stuck => cases h

/-! ## Weakening -/

theorem valOk_natLt_inv {cert : ShapeCert} {enc : ArrEnc} {b : Nat} {v : Val}
    (h : ValOk cert enc (.natLt b) v) : ∃ n, v = .lit (.nat n) ∧ n < b := by
  cases h with
  | natLt hn => exact ⟨_, rfl, hn⟩

theorem valOk_nat_inv {cert : ShapeCert} {enc : ArrEnc} {v : Val}
    (h : ValOk cert enc .nat v) : ∃ n, v = .lit (.nat n) := by
  cases h with
  | nat n => exact ⟨n, rfl⟩

theorem valOk_word_inv {cert : ShapeCert} {enc : ArrEnc} {w : Src.Width} {v : Val}
    (h : ValOk cert enc (.word w) v) : ∃ n, v = .lit (.nat n) ∧ n < w.size := by
  cases h with
  | word hn => exact ⟨_, rfl, hn⟩

/-- **Weakening is sound.** -/
theorem leSound (enc : ArrEnc) : LeSound enc := by
  intro cert σ
  induction σ with
  | any =>
    intro τ v hle _
    cases τ with
    | any => exact .any v
    | _ => simp [Shape.le] at hle
  | irr =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | irr => exact hv
    | _ => simp [Shape.le] at hle
  | nat =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | nat => exact hv
    | _ => simp [Shape.le] at hle
  | natLt a =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | nat =>
      obtain ⟨n, rfl, _⟩ := valOk_natLt_inv hv
      exact .nat n
    | natLt b =>
      simp only [Shape.le, decide_eq_true_eq] at hle
      obtain ⟨n, rfl, hn⟩ := valOk_natLt_inv hv
      exact .natLt (Nat.lt_of_lt_of_le hn hle)
    | word w =>
      simp only [Shape.le, decide_eq_true_eq] at hle
      obtain ⟨n, rfl, hn⟩ := valOk_natLt_inv hv
      exact .word (Nat.lt_of_lt_of_le hn hle)
    | _ => simp [Shape.le] at hle
  | enum i =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | enum j =>
      simp [Shape.le] at hle
      subst hle
      exact hv
    | _ => simp [Shape.le] at hle
  | data d =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | data d' =>
      simp [Shape.le] at hle
      subst hle
      exact hv
    | _ => simp [Shape.le] at hle
  | fn a b _ _ =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | fn c d =>
      simp [Shape.le] at hle
      obtain ⟨rfl, rfl⟩ := hle
      exact hv
    | _ => simp [Shape.le] at hle
  | inter a b _ _ =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | inter c d =>
      simp [Shape.le] at hle
      obtain ⟨rfl, rfl⟩ := hle
      exact hv
    | _ => simp [Shape.le] at hle
  | word w =>
    intro τ v hle hv
    obtain ⟨n, rfl, hn⟩ := valOk_word_inv hv
    cases τ with
    | any => exact .any _
    | nat => exact .nat n
    | natLt b =>
      simp only [Shape.le, decide_eq_true_eq] at hle
      exact .natLt (Nat.lt_of_lt_of_le hn hle)
    | word w' =>
      have hw : w = w' := by simpa [Shape.le] using hle
      subst hw
      exact .word hn
    | _ => simp [Shape.le] at hle
  | arr e n ih =>
    intro τ v hle hv
    cases τ with
    | any => exact .any v
    | arr e' n' =>
      simp only [Shape.le, Bool.and_eq_true, Bool.or_eq_true] at hle
      obtain ⟨he, hn⟩ := hle
      cases hv with
      | arr hxs hall hlen =>
        refine .arr hxs (fun x hx => ih e' x he (hall x hx)) ?_
        intro m hm
        rcases hn with hn | hn
        · rw [hm] at hn
          cases hn
        · have hnn : n' = n := by simpa using hn
          exact hlen m (hnn ▸ hm)
    | _ => simp [Shape.le] at hle

/-- A value whose shape weakens to a bound is a literal below it. -/
theorem valOk_le_natLt {cert : ShapeCert} {enc : ArrEnc} {σ : Shape} {a : Nat} {v : Val}
    (hle : σ.le (.natLt a) = true) (hv : ValOk cert enc σ v) : ∃ n, v = .lit (.nat n) ∧ n < a :=
  valOk_natLt_inv (leSound enc cert _ _ _ hle hv)

/-! ## Lists of values -/

theorem valsOk_get {cert : ShapeCert} {enc : ArrEnc} :
    ∀ (σs : List Shape) (vs : List Val), ValsOk cert enc σs vs →
      ∀ (i : Nat) (σ : Shape) (v : Val), σs[i]? = some σ → vs[i]? = some v → ValOk cert enc σ v
  | [], _, _, _, _, _, hσ, _ => by simp at hσ
  | _ :: σs, _, h, i, σ, v, hσ, hv => by
    cases h with
    | cons h1 h2 =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hv
        subst hσ
        subst hv
        exact h1
      | succ i =>
        simp only [List.getElem?_cons_succ] at hσ hv
        exact valsOk_get σs _ h2 i σ v hσ hv

/-! ## Environments -/

theorem envOk_insert {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} {ρ : Env}
    (h : EnvOk cert enc fs ρ) {x : Var} {v : Val} (hv : ValOk cert enc (fs.var x) v) :
    EnvOk cert enc fs (ρ.insert x v) := by
  intro y w hy
  rw [Src.NatMap.get?_insert] at hy
  split at hy
  · rename_i heq
    subst heq
    cases hy
    exact hv
  · exact h y w hy

theorem envOk_leaf (cert : ShapeCert) (enc : ArrEnc) (fs : FunShapes) :
    EnvOk cert enc fs .leaf := by
  intro x v h
  cases h

theorem envOk_bindAll {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} :
    ∀ (xs : List Var) (σs : List Shape) (vs : List Val) (ρ : Env),
      EnvOk cert enc fs ρ → ParamsOk fs xs σs → ValsOk cert enc σs vs →
      EnvOk cert enc fs (Fir.bindAll ρ xs vs)
  | [], _, _, _, hρ, hp, hv => by
    cases hp
    cases hv
    exact hρ
  | x :: xs, _, _, ρ, hρ, hp, hv => by
    cases hp with
    | cons hp' =>
      cases hv with
      | cons hv1 hv2 =>
        exact envOk_bindAll xs _ _ (ρ.insert x _) (envOk_insert hρ hv1) hp' hv2

/-! ## Operands -/

theorem argSound {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} {ρ : Env}
    (hρ : EnvOk cert enc fs ρ) {a : Arg} {σ : Shape} {v : Val} (h : ArgOk fs a σ)
    (hv : a.eval ρ = some v) : ValOk cert enc σ v := by
  cases h with
  | var hle => exact leSound enc cert _ _ _ hle (hρ _ _ hv)
  | nat hle =>
    simp only [Arg.eval, Option.some.injEq] at hv
    subst hv
    exact leSound enc cert _ _ _ hle (.natLt (Nat.lt_succ_self _))
  | str => exact .any v
  | erased hle =>
    simp only [Arg.eval, Option.some.injEq] at hv
    subst hv
    exact leSound enc cert _ _ _ hle .irr

theorem argsSound {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} {ρ : Env}
    (hρ : EnvOk cert enc fs ρ) :
    ∀ (as : List Arg) (σs : List Shape) (vs : List Val), ArgsOk fs as σs →
      evalArgs ρ as = some vs → ValsOk cert enc σs vs
  | [], _, _, h, hv => by
    cases h
    simp only [evalArgs, Option.some.injEq] at hv
    subst hv
    exact .nil
  | a :: as, _, _, h, hv => by
    cases h with
    | cons ha has =>
      rw [evalArgs_cons] at hv
      cases hae : a.eval ρ with
      | none => rw [hae] at hv; cases hv
      | some w =>
        rw [hae] at hv
        cases hrest : evalArgs ρ as with
        | none => rw [hrest] at hv; cases hv
        | some ws =>
          rw [hrest] at hv
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hv
          subst hv
          exact .cons (argSound hρ ha hae) (argsSound hρ as _ ws has hrest)

/-! ## Primitives -/

/-- A successful scalar primitive (`op.isArr = false`) read literals and returned what
`Lam.Prim.sem` says: a literal, or a Boolean. -/
theorem primResult_ok_inv {P : Program} {op : Lam.Prim} {vs : List Val} {v : Val}
    (hp : op.isArr = false) (h : primResult P op vs = .ok v) :
    ∃ ns, natArgs vs = some ns ∧
      ((∃ n, op.sem ns = some (.nat n) ∧ v = .lit (.nat n)) ∨ ∃ b, op.sem ns = some (.bool b)) := by
  simp only [primResult] at h
  rw [arrResult_of_not_arr hp] at h
  cases hns : natArgs vs with
  | none => simp [hns] at h
  | some ns =>
    simp only [hns] at h
    refine ⟨ns, rfl, ?_⟩
    cases hsem : op.sem ns with
    | none => simp [hsem] at h
    | some r =>
      simp only [hsem] at h
      cases r with
      | nat n =>
        cases h
        exact .inl ⟨n, rfl, rfl⟩
      | bool b => exact .inr ⟨b, rfl⟩

theorem sem_word (w : Src.Width) (op : Src.WordOp) (ns : List Nat) :
    (Lam.Prim.word w op).sem ns = Lam.wordSem w op ns := rfl

theorem not_or_true {x y : Bool} (h : ¬(x || y) = true) : y = false := by
  cases x <;> cases y <;> simp_all

theorem eval_word_width {w : Src.Width} {op : Src.WordOp} {a b : Nat} {w' : Src.Width} {n : Nat}
    (h : Src.WordOp.eval w op a b = .word w' n) : w' = op.resultWidth w := by
  cases op with
  | convert w'' =>
    simp only [Src.WordOp.eval] at h
    split at h <;>
      · simp only [Src.WordResult.word.injEq] at h
        exact h.1.symm
  | _ => simp [Src.WordOp.eval] at h <;> exact h.1.symm

theorem eval_nat_inv {w : Src.Width} {op : Src.WordOp} {a b n : Nat}
    (h : Src.WordOp.eval w op a b = .nat n) : op = .toNat ∧ n = a := by
  cases op with
  | convert w'' =>
    simp only [Src.WordOp.eval] at h
    split at h <;> cases h
  | toNat =>
    simp [Src.WordOp.eval] at h
    exact ⟨rfl, h.symm⟩
  | _ => simp [Src.WordOp.eval] at h

theorem eval_dec_inv {w : Src.Width} {op : Src.WordOp} {a b : Nat} {d : Bool}
    (h : Src.WordOp.eval w op a b = .dec d) : op.isDecision = true := by
  cases op with
  | convert w'' =>
    simp only [Src.WordOp.eval] at h
    split at h <;> cases h
  | decEq => rfl
  | decLt => rfl
  | decLe => rfl
  | _ => simp [Src.WordOp.eval] at h

/-- The number a one- or two-operand word operation returns is below its result width's size. -/
theorem eval_val_lt (w : Src.Width) (op : Src.WordOp) (a b : Nat) (hdec : op.isDecision = false)
    (ha : op = .ofNat ∨ a < w.size) (hb : b < w.size) :
    (op.eval w a b).val < (op.resultWidth w).size := by
  cases hr : op.eval w a b with
  | word w' n =>
    have hlt := Src.WordOp.eval_word_lt w op a b ha hb w' n hr
    have hw : w' = op.resultWidth w := eval_word_width hr
    rw [← hw]
    exact hlt
  | nat n =>
    obtain ⟨hop, hn⟩ := eval_nat_inv hr
    subst hop
    subst hn
    rcases ha with ha | ha
    · cases ha
    · exact ha
  | dec d =>
    have hd := eval_dec_inv hr
    rw [hd] at hdec
    cases hdec

theorem eval3_word {w : Src.Width} {op : Src.WordOp} {a b c : Nat} {r : Src.WordResult}
    (h : Src.WordOp.eval3 w op a b c = some r) : ∃ n, r = .word w n ∧ op.resultWidth w = w := by
  cases op with
  | divWideQ =>
    simp only [Src.WordOp.eval3] at h
    split at h
    · cases h
      exact ⟨_, rfl, rfl⟩
    · cases h
  | divWideR =>
    simp only [Src.WordOp.eval3] at h
    split at h
    · cases h
      exact ⟨_, rfl, rfl⟩
    · cases h
  | _ => first | (cases h; exact ⟨_, rfl, rfl⟩) | cases h

/-- **A word primitive returns a word of its result width**, whatever it is given. -/
theorem wordSem_lt {w : Src.Width} {op : Src.WordOp} :
    ∀ (ns : List Nat) (r : Src.PrimResult), Lam.wordSem w op ns = some r →
      ∃ n, r = .nat n ∧ n < (op.resultWidth w).size
  | [], _, h => by simp [Lam.wordSem] at h
  | [a], _, h => by
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · rename_i hnd hcond
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        cases h
        exact ⟨_, rfl, eval_val_lt w op a 0 (not_or_true hnd) hcond w.size_pos⟩
      · cases h
  | [a, b], _, h => by
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · rename_i hnd hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases h
        exact ⟨_, rfl, eval_val_lt w op a b (not_or_true hnd) (.inr hcond.1) hcond.2⟩
      · cases h
  | [a, b, c], _, h => by
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases he : Src.WordOp.eval3 w op a b c with
        | none => rw [he] at h; cases h
        | some wr =>
          rw [he] at h
          cases h
          obtain ⟨n, hwr, hrw⟩ := eval3_word he
          subst hwr
          refine ⟨n, rfl, ?_⟩
          rw [hrw]
          exact Src.WordOp.eval3_word_lt w op a b c hcond.1.1 hcond.1.2 hcond.2 w n he
      · cases h
  | _ :: _ :: _ :: _ :: _, _, h => by simp [Lam.wordSem] at h

/-- A literal has the shape `natPrimResult` gives. -/
theorem natPrimResult_lit (cert : ShapeCert) (enc : ArrEnc) (op : Lam.Prim) (n : Nat) :
    ValOk cert enc (natPrimResult op) (.lit (.nat n)) := by
  cases op <;> first | exact .nat n | exact .any _

/-- Only a comparison returns a Boolean, and of a comparison nothing is recorded. -/
theorem sem_bool_any {op : Lam.Prim} {ns : List Nat} {b : Bool}
    (hsem : op.sem ns = some (.bool b)) : natPrimResult op = .any := by
  cases op <;> first
    | rfl
    | (exfalso
       rcases ns with _ | ⟨a, _ | ⟨b', _ | ⟨c, rest⟩⟩⟩ <;> cases hsem)

theorem prim2_inv {P : Program} {op : Lam.Prim} {v : Val} {n1 n2 r : Nat}
    (h : primResult P op [.lit (.nat n1), .lit (.nat n2)] = .ok v)
    (hsem : op.sem [n1, n2] = some (.nat r)) : v = .lit (.nat r) := by
  simp [primResult, natArgs, hsem] at h
  exact h.symm

theorem prim1_inv {P : Program} {op : Lam.Prim} {v : Val} {n1 r : Nat}
    (h : primResult P op [.lit (.nat n1)] = .ok v)
    (hsem : op.sem [n1] = some (.nat r)) : v = .lit (.nat r) := by
  simp [primResult, natArgs, hsem] at h
  exact h.symm

/-- Two operands, the left one below a bound. -/
theorem valsOk_left {cert : ShapeCert} {enc : ArrEnc} {σ τ : Shape} {a : Nat} {vs : List Val}
    (hσ : σ.le (.natLt a) = true) (hvs : ValsOk cert enc [σ, τ] vs) :
    ∃ n1 v2, vs = [.lit (.nat n1), v2] ∧ n1 < a ∧ ValOk cert enc τ v2 := by
  cases hvs with
  | cons h1 hrest =>
    cases hrest with
    | cons h2 hnil =>
      cases hnil
      obtain ⟨n1, rfl, hn1⟩ := valOk_le_natLt hσ h1
      exact ⟨n1, _, rfl, hn1, h2⟩

/-- Two operands, each below a bound. -/
theorem valsOk_both {cert : ShapeCert} {enc : ArrEnc} {σ τ : Shape} {a b : Nat} {vs : List Val}
    (hσ : σ.le (.natLt a) = true) (hτ : τ.le (.natLt b) = true)
    (hvs : ValsOk cert enc [σ, τ] vs) :
    ∃ n1 n2, vs = [.lit (.nat n1), .lit (.nat n2)] ∧ n1 < a ∧ n2 < b := by
  obtain ⟨n1, v2, rfl, hn1, h2⟩ := valsOk_left hσ hvs
  obtain ⟨n2, rfl, hn2⟩ := valOk_le_natLt hτ h2
  exact ⟨n1, n2, rfl, hn1, hn2⟩

/-- A primitive that returned on a literal on the left returned on two literals. -/
theorem prim_right_lit {P : Program} {op : Lam.Prim} {n1 : Nat} {v2 v : Val}
    (hp : op.isArr = false) (h : primResult P op [.lit (.nat n1), v2] = .ok v) :
    ∃ n2, v2 = .lit (.nat n2) := by
  obtain ⟨ns, hns, _⟩ := primResult_ok_inv hp h
  cases v2 with
  | lit l =>
    cases l with
    | nat n2 => exact ⟨n2, rfl⟩
    | str s => simp [natArgs] at hns
  | ctor c fs => simp [natArgs] at hns
  | erased => simp [natArgs] at hns

theorem mul_lt_mul_of_lt {a b c d : Nat} (h1 : a < c) (h2 : b < d) : a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt h1))
    (Nat.mul_lt_mul_of_pos_left h2 (Nat.zero_lt_of_lt h1))

/-- **The rules for today's primitives are sound.** -/
theorem primOkSound (cert : ShapeCert) (enc : ArrEnc) : PrimOkSound cert enc := by
  intro P op σs τ vs v hok hvs hres
  cases hok with
  | word =>
    obtain ⟨ns, _, hsem | hsem⟩ := primResult_ok_inv rfl hres
    · obtain ⟨n, hsem, rfl⟩ := hsem
      rw [sem_word] at hsem
      obtain ⟨m, hm, hlt⟩ := wordSem_lt ns _ hsem
      cases hm
      exact .natLt hlt
    · obtain ⟨b, hsem⟩ := hsem
      rw [sem_word] at hsem
      obtain ⟨m, hm, _⟩ := wordSem_lt ns _ hsem
      cases hm
  | natAny _ =>
    cases hpa : op.isArr
    case true =>
      obtain ⟨aop, rfl⟩ := Lam.Prim.isArr_eq_true hpa
      exact .any v
    obtain ⟨ns, _, hsem | hsem⟩ := primResult_ok_inv hpa hres
    · obtain ⟨n, _, rfl⟩ := hsem
      exact natPrimResult_lit cert enc _ n
    · obtain ⟨b, hsem⟩ := hsem
      rw [sem_bool_any hsem]
      exact .any v
  | add hσ hτ =>
    obtain ⟨n1, n2, rfl, hn1, hn2⟩ := valsOk_both hσ hτ hvs
    have hv := prim2_inv hres (r := n1 + n2) rfl
    subst hv
    exact .natLt (Nat.add_lt_add hn1 hn2)
  | mul hσ hτ =>
    obtain ⟨n1, n2, rfl, hn1, hn2⟩ := valsOk_both hσ hτ hvs
    have hv := prim2_inv hres (r := n1 * n2) rfl
    subst hv
    exact .natLt (mul_lt_mul_of_lt hn1 hn2)
  | sub hσ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := n1 - n2) rfl
    subst hv
    exact .natLt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn1)
  | div hσ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := if n2 == 0 then 0 else n1 / n2) rfl
    subst hv
    refine .natLt (Nat.lt_of_le_of_lt ?_ hn1)
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  | mod hσ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := if n2 == 0 then n1 else n1 % n2) rfl
    subst hv
    refine .natLt (Nat.lt_of_le_of_lt ?_ hn1)
    split
    · exact Nat.le_refl _
    · exact Nat.mod_le _ _
  | modBound _ hσ _ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := if n2 == 0 then n1 else n1 % n2) rfl
    subst hv
    refine .natLt (Nat.lt_of_le_of_lt ?_ hn1)
    split
    · exact Nat.le_refl _
    · exact Nat.mod_le _ _
  | land hσ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := n1 &&& n2) rfl
    subst hv
    exact .natLt (Nat.lt_of_le_of_lt Nat.and_le_left hn1)
  | shr hσ =>
    obtain ⟨n1, v2, rfl, hn1, _⟩ := valsOk_left hσ hvs
    obtain ⟨n2, rfl⟩ := prim_right_lit rfl hres
    have hv := prim2_inv hres (r := if n1.log2 < n2 then 0 else n1 / 2 ^ n2) rfl
    subst hv
    refine .natLt (Nat.lt_of_le_of_lt ?_ hn1)
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  | pred hσ =>
    cases hvs with
    | cons h1 hnil =>
      cases hnil
      obtain ⟨n1, rfl, hn1⟩ := valOk_le_natLt hσ h1
      have hv := prim1_inv hres (r := n1 - 1) rfl
      subst hv
      exact .natLt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn1)

/-! ## Array primitives

The typed rules `ArrOk` are sound in any value model whose numbers are literals and whose arrays
the reader reads back (`arrOk_sound`), so at Fir's model and reader (`arrOkSound_fir`). Elements
are opaque to every operation: a result's elements are among its operands' (`mem_extractList`,
`mem_copySliceList`). -/

theorem valsOk_cons_inv {cert : ShapeCert} {enc : ArrEnc} {σ : Shape} {σs : List Shape}
    {vs : List Val} (h : ValsOk cert enc (σ :: σs) vs) :
    ∃ v vs', vs = v :: vs' ∧ ValOk cert enc σ v ∧ ValsOk cert enc σs vs' := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem valsOk_nil_inv {cert : ShapeCert} {enc : ArrEnc} {vs : List Val}
    (h : ValsOk cert enc [] vs) : vs = [] := by
  cases h
  rfl

theorem valOk_arr_inv {cert : ShapeCert} {enc : ArrEnc} {e : Shape} {len : Option Nat} {v : Val}
    (h : ValOk cert enc (.arr e len) v) :
    ∃ xs, enc.asArr v = some xs ∧ (∀ x, x ∈ xs → ValOk cert enc e x) ∧
      (∀ n, len = some n → xs.length = n) := by
  cases h with
  | arr ha he hl => exact ⟨_, ha, he, hl⟩

theorem mem_extractList {α : Type} {xs : List α} {start stop : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.extractList xs start stop) : x ∈ xs := by
  unfold Src.ArraySpec.extractList at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem mem_copySliceList {α : Type} {xs ys : List α} {srcOff destOff len : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.copySliceList xs srcOff ys destOff len) : x ∈ xs ∨ x ∈ ys := by
  simp only [Src.ArraySpec.copySliceList, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inr (mem_extractList h)
  · exact .inl (mem_extractList h)
  · exact .inr (mem_extractList h)

/-- An operation other than `size`, `get`, `toList` and `ofLimbs` that returns, returns an
array. -/
theorem eval_ok_arr {M : Sem.ValModel Val} {op : Src.ArrOp} {vs : List Val} {v : Val}
    (h1 : op ≠ .size) (h2 : op ≠ .get) (h3 : op ≠ .toList) (h4 : op ≠ .ofLimbs)
    (h : op.eval M vs = .ok v) :
    ∃ ys, v = M.arr ys := by
  cases op <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | skip
  all_goals
    unfold Src.ArrOp.eval at h
    repeat' split at h
    all_goals first | contradiction | exact ⟨_, (Result.ok.inj h).symm⟩

/-- **The array rules are sound** in a value model whose numbers are literals and whose arrays
`enc` reads back. (`ArrOkSound` asks a `Lawful` model; `List` values are not read here.) -/
theorem arrOk_sound (cert : ShapeCert) (enc : ArrEnc) (M : Sem.ValModel Val)
    (harr : ∀ xs, M.asArr (M.arr xs) = some xs) (henc : M.asArr = enc.asArr)
    (hnat : M.nat = fun n => .lit (.nat n)) :
    ∀ (op : Src.ArrOp) (σs : List Shape) (τ : Shape) (vs : List Val) (v : Val),
      ArrOk op σs τ → ValsOk cert enc σs vs → op.eval M vs = .ok v → ValOk cert enc τ v := by
  have mk : ∀ {e : Shape} {len : Option Nat} (ys : List Val),
      (∀ y, y ∈ ys → ValOk cert enc e y) → (∀ n, len = some n → ys.length = n) →
      ValOk cert enc (.arr e len) (M.arr ys) :=
    fun ys he hl => .arr (by rw [← henc]; exact harr ys) he hl
  intro op σs τ vs v hok hvs hev
  cases hok with
  | empty =>
    obtain ⟨c, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    cases hc : M.asNat c with
    | none => simp [Src.ArrOp.eval, hc] at hev
    | some _ =>
      simp only [Src.ArrOp.eval, hc, Result.ok.injEq] at hev
      subst hev
      exact mk [] (fun _ h => by simp at h) (fun _ h => by cases h; rfl)
  | replicate hle =>
    obtain ⟨c, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨x, vs, rfl, hx, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    cases hc : M.asNat c with
    | none => simp [Src.ArrOp.eval, hc] at hev
    | some _ =>
      simp only [Src.ArrOp.eval, hc, Result.ok.injEq] at hev
      subst hev
      refine mk _ (fun y hy => ?_) (fun _ h => by cases h)
      rw [List.eq_of_mem_replicate hy]
      exact leSound enc cert _ _ _ hle hx
  | sizeKnown =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, -, hl⟩ := valOk_arr_inv ha
    simp only [Src.ArrOp.eval, henc, hxs, hnat, Result.ok.injEq] at hev
    subst hev
    have := hl _ rfl
    exact .natLt (by omega)
  | size =>
    obtain ⟨a, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    cases ha : M.asArr a with
    | none => simp [Src.ArrOp.eval, ha] at hev
    | some _ =>
      simp only [Src.ArrOp.eval, ha, hnat, Result.ok.injEq] at hev
      subst hev
      exact .nat _
  | get =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨i, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, -⟩ := valOk_arr_inv ha
    cases hi : M.asNat i with
    | none => simp [Src.ArrOp.eval, henc, hxs, hi] at hev
    | some j =>
      cases hj : xs[j]? with
      | none => simp [Src.ArrOp.eval, henc, hxs, hi, hj] at hev
      | some x =>
        simp only [Src.ArrOp.eval, henc, hxs, hi, hj, Result.ok.injEq] at hev
        subst hev
        exact he x (List.mem_of_getElem? hj)
  | set hle =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨i, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨x, vs, rfl, hx, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, hl⟩ := valOk_arr_inv ha
    cases hi : M.asNat i with
    | none => simp [Src.ArrOp.eval, henc, hxs, hi] at hev
    | some j =>
      simp only [Src.ArrOp.eval, henc, hxs, hi] at hev
      split at hev
      · simp only [Result.ok.injEq] at hev
        subst hev
        refine mk _ (fun y hy => ?_) (fun n h => by rw [List.length_set]; exact hl n h)
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact he y hy
        · exact leSound enc cert _ _ _ hle hx
      · cases hev
  | push hle =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨x, vs, rfl, hx, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, hl⟩ := valOk_arr_inv ha
    simp only [Src.ArrOp.eval, henc, hxs, Result.ok.injEq] at hev
    subst hev
    refine mk _ (fun y hy => ?_) (fun m h => ?_)
    · rcases List.mem_append.1 hy with hy | hy
      · exact he y hy
      · rw [List.mem_singleton.1 hy]
        exact leSound enc cert _ _ _ hle hx
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [hl k hk]
  | pop =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, hl⟩ := valOk_arr_inv ha
    simp only [Src.ArrOp.eval, henc, hxs, Result.ok.injEq] at hev
    subst hev
    refine mk _ (fun y hy => he y ?_) (fun m h => ?_)
    · rw [List.dropLast_eq_take] at hy
      exact List.mem_of_mem_take hy
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [List.length_dropLast, hl k hk]
  | append =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨b, vs, rfl, hb, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, -⟩ := valOk_arr_inv ha
    obtain ⟨ys, hys, he', -⟩ := valOk_arr_inv hb
    simp only [Src.ArrOp.eval, henc, hxs, hys, Result.ok.injEq] at hev
    subst hev
    refine mk _ (fun y hy => ?_) (fun _ h => by cases h)
    rcases List.mem_append.1 hy with hy | hy
    · exact he y hy
    · exact he' y hy
  | extract =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨s, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨t, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, -⟩ := valOk_arr_inv ha
    cases hs : M.asNat s with
    | none => simp [Src.ArrOp.eval, henc, hxs, hs] at hev
    | some _ =>
      cases ht : M.asNat t with
      | none => simp [Src.ArrOp.eval, henc, hxs, hs, ht] at hev
      | some _ =>
        simp only [Src.ArrOp.eval, henc, hxs, hs, ht, Result.ok.injEq] at hev
        subst hev
        exact mk _ (fun y hy => he y (mem_extractList hy)) (fun _ h => by cases h)
  | copySlice =>
    obtain ⟨a, vs, rfl, ha, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨o1, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨b, vs, rfl, hb, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨o2, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain ⟨ln, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    obtain ⟨xs, hxs, he, -⟩ := valOk_arr_inv ha
    obtain ⟨ys, hys, he', -⟩ := valOk_arr_inv hb
    cases h1 : M.asNat o1 with
    | none => simp [Src.ArrOp.eval, henc, hxs, hys, h1] at hev
    | some _ =>
      cases h2 : M.asNat o2 with
      | none => simp [Src.ArrOp.eval, henc, hxs, hys, h1, h2] at hev
      | some _ =>
        cases h3 : M.asNat ln with
        | none => simp [Src.ArrOp.eval, henc, hxs, hys, h1, h2, h3] at hev
        | some _ =>
          simp only [Src.ArrOp.eval, henc, hxs, hys, h1, h2, h3, Result.ok.injEq] at hev
          subst hev
          refine mk _ (fun y hy => ?_) (fun _ h => by cases h)
          rcases mem_copySliceList hy with hy | hy
          · exact he y hy
          · exact he' y hy
  | toLimbs =>
    obtain ⟨a, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    cases ha : M.asNat a with
    | none => simp [Src.ArrOp.eval, ha] at hev
    | some n =>
      simp only [Src.ArrOp.eval, ha, Result.ok.injEq] at hev
      subst hev
      refine mk _ (fun y hy => ?_) (fun _ h => by cases h)
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      rw [hnat]
      exact .natLt (NatRep.limbsFuel_lt n n l hl)
  | ofLimbs =>
    obtain ⟨a, vs, rfl, -, hvs⟩ := valsOk_cons_inv hvs
    obtain rfl := valsOk_nil_inv hvs
    cases ha : M.asArr a with
    | none => simp [Src.ArrOp.eval, ha] at hev
    | some xs =>
      cases hl : Src.ArrOp.limbVals M.asNat xs with
      | none => simp [Src.ArrOp.eval, ha, hl] at hev
      | some ls =>
        simp only [Src.ArrOp.eval, ha, hl, hnat, Result.ok.injEq] at hev
        subst hev
        exact .nat _
  | arrAny h1 h2 h3 h4 =>
    obtain ⟨ys, rfl⟩ := eval_ok_arr h1 h2 h3 h4 hev
    exact mk ys (fun y _ => .any y) (fun _ h => by cases h)
  | any => exact .any v

/-- `ArrOkSound` as the statement module states it (a `Lawful` model). -/
theorem arrOkSound (cert : ShapeCert) (enc : ArrEnc) (M : Sem.ValModel Val) :
    ArrOkSound cert enc M :=
  fun hM henc hnat => arrOk_sound cert enc M hM.asArr_arr henc hnat

theorem modelOf_asArr_arr (lc : Option (CtorInfo × CtorInfo)) (xs : List Val) :
    (Fir.modelOf lc).asArr ((Fir.modelOf lc).arr xs) = some xs := by
  simp [Fir.modelOf, Val.asArr, arrInfo]

theorem model_asArr_arr (xs : List Val) : Fir.model.asArr (Fir.model.arr xs) = some xs :=
  modelOf_asArr_arr none xs

/-- **The array rules are sound at Fir's model and reader.** -/
theorem arrOkSound_fir_of (cert : ShapeCert) (lc : Option (CtorInfo × CtorInfo)) :
    ∀ (op : Src.ArrOp) (σs : List Shape) (τ : Shape) (vs : List Val) (v : Val),
      ArrOk op σs τ → ValsOk cert arrEnc σs vs → op.eval (Fir.modelOf lc) vs = .ok v →
      ValOk cert arrEnc τ v :=
  arrOk_sound cert arrEnc (Fir.modelOf lc) (modelOf_asArr_arr lc) rfl rfl

theorem arrOkSound_fir (cert : ShapeCert) :
    ∀ (op : Src.ArrOp) (σs : List Shape) (τ : Shape) (vs : List Val) (v : Val),
      ArrOk op σs τ → ValsOk cert arrEnc σs vs → op.eval Fir.model vs = .ok v →
      ValOk cert arrEnc τ v :=
  arrOkSound_fir_of cert none

/-- An array primitive that returns, returns a value of its rule's shape at Fir's reader: the
fact the `arr` case of `rhsSound` will read. -/
theorem primResult_arrOk (P : Program) (cert : ShapeCert) {op : Src.ArrOp} {σs : List Shape}
    {τ : Shape} {vs : List Val} {v : Val} (hok : ArrOk op σs τ) (hvs : ValsOk cert arrEnc σs vs)
    (h : primResult P (.arr op) vs = .ok v) : ValOk cert arrEnc τ v := by
  rw [primResult_arr] at h
  exact arrOkSound_fir_of cert (listCtors P.ctors P.known) op σs τ vs v hok hvs h

theorem valOk_asList_elems {cert : ShapeCert} {enc : ArrEnc} {d : Nat} {D : DataDecl Key.CtorKey}
    {nilC consC : CtorInfo} {e : Shape}
    (hwf : cert.WF) (hD : cert.data? d = some D)
    (hcons : (consC.key, [e, .data d]) ∈ D.ctors) :
    ∀ {v : Val} {xs : List Val}, ValOk cert enc (.data d) v → Val.asList nilC consC v = some xs →
      ∀ x ∈ xs, ValOk cert enc e x
  | .ctor _ [], _, _, has => by
    simp only [Val.asList] at has
    split at has
    · cases has; intro _ h; cases h
    · cases has
  | .ctor c [hd, tl], xs, hv, has => by
    simp only [Val.asList] at has
    split at has
    · rename_i hc
      subst hc
      cases htl : Val.asList nilC c tl with
      | none => simp [htl] at has
      | some rest =>
        simp only [htl, Option.map_some, Option.some.injEq] at has
        subst has
        cases hv with
        | data hD' hmem hfs =>
          rw [hD] at hD'; cases hD'
          have hfl := hwf _ _ hD _ _ _ hmem hcons
          subst hfl
          cases hfs with
          | cons hhd hfs2 =>
            cases hfs2 with
            | cons htlOk _ =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hhd
              · exact valOk_asList_elems hwf hD hcons htlOk htl x hx
    · cases has
  | .ctor _ [_], _, _, has => by cases has
  | .ctor _ (_ :: _ :: _ :: _), _, _, has => by cases has
  | .lit _, _, _, has => by cases has
  | .erased, _, _, has => by cases has

theorem valOk_ofList_data {cert : ShapeCert} {enc : ArrEnc} {d : Nat} {D : DataDecl Key.CtorKey}
    {nilC consC : CtorInfo} {e : Shape}
    (hD : cert.data? d = some D)
    (hnil : (nilC.key, []) ∈ D.ctors) (hcons : (consC.key, [e, .data d]) ∈ D.ctors) :
    ∀ {xs : List Val}, (∀ x ∈ xs, ValOk cert enc e x) →
      ValOk cert enc (.data d) (Val.ofList nilC consC xs)
  | [], _ => .data hD hnil .nil
  | x :: _, hall =>
    .data hD hcons
      (.cons (hall x List.mem_cons_self)
        (.cons (valOk_ofList_data hD hnil hcons fun y hy => hall y (List.mem_cons_of_mem _ hy)) .nil))

/-! ## Right-hand sides -/

theorem evalRhs_ctor_ok {P : Program} {ρ : Env} {c : CtorInfo} {as : List Arg} {v : Val}
    (h : evalRhs P ρ (.ctor c as) = .ok v) : ∃ vs, evalArgs ρ as = some vs ∧ v = .ctor c vs := by
  simp only [evalRhs] at h
  cases hvs : evalArgs ρ as with
  | none => simp [hvs] at h
  | some vs =>
    simp only [hvs] at h
    by_cases hlen : vs.length = c.arity
    · rw [ite_eq_left hlen] at h
      cases h
      exact ⟨vs, rfl, rfl⟩
    · rw [ite_eq_right hlen] at h
      cases h

theorem evalRhs_proj_ok {P : Program} {ρ : Env} {x : Var} {c : Key.CtorKey} {i : Nat} {v : Val}
    (h : evalRhs P ρ (.proj x c i) = .ok v) :
    ∃ vx c' fields, ρ.get? x = some vx ∧ vx.asCtor P.known = some (c', fields) ∧ c' = c ∧
      fields[i]? = some v := by
  simp only [evalRhs] at h
  cases hx : ρ.get? x with
  | none => simp [hx] at h
  | some vx =>
    simp only [hx] at h
    cases hc : vx.asCtor P.known with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨c', fields⟩ := p
      simp only [hc] at h
      by_cases hcc : c' = c
      · rw [ite_eq_left hcc] at h
        exact ⟨vx, c', fields, rfl, hc, hcc, ofOption_ok h⟩
      · rw [ite_eq_right hcc] at h
        cases h

theorem evalRhs_prim_ok {P : Program} {ρ : Env} {op : Lam.Prim} {as : List Arg} {v : Val}
    (h : evalRhs P ρ (.prim op as) = .ok v) :
    ∃ vs, evalArgs ρ as = some vs ∧ primResult P op vs = .ok v := by
  simp only [evalRhs] at h
  cases hvs : evalArgs ρ as with
  | none => simp [hvs] at h
  | some vs =>
    simp only [hvs] at h
    exact ⟨vs, rfl, h⟩

theorem asCtor_zero (K : Lam.Known) :
    Val.asCtor K (.lit (.nat 0)) = K.natZero.map (·, []) := rfl

theorem asCtor_succ (K : Lam.Known) (n : Nat) :
    Val.asCtor K (.lit (.nat (n + 1))) = K.natSucc.map (·, [.lit (.nat n)]) := rfl

theorem boolPrim_sem_bool {op : Lam.Prim} {ns : List Nat} {r : Src.PrimResult}
    (hb : isBoolPrim op = true) (hsem : op.sem ns = some r) : ∃ b, r = .bool b := by
  cases op <;> simp [isBoolPrim] at hb
  all_goals
    cases ns with
    | nil => simp [Lam.Prim.sem] at hsem
    | cons a rest =>
      cases rest with
      | nil => simp [Lam.Prim.sem] at hsem
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
          subst hsem
          exact ⟨_, rfl⟩
        | cons _ _ => simp [Lam.Prim.sem] at hsem

theorem boolVal_ok_inv {P : Program} {b : Bool} {v : Val}
    (h : boolVal P b = some v) :
    ∃ c : CtorInfo, v = .ctor c [] ∧
      ((b = true ∧ P.known.boolTrue = some c.key) ∨ (b = false ∧ P.known.boolFalse = some c.key)) := by
  cases b with
  | true =>
    simp only [boolVal, ↓reduceIte] at h
    cases ht : P.known.boolTrue with
    | none => simp [ht] at h
    | some k =>
      simp only [ht] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        subst h
        have hk : ci.key = k := by
          unfold Program.ctorInfo? CtorInfo.ofKey at hc
          cases hf : P.ctors.find? (·.key == k) with
          | none => simp [hf] at hc
          | some e =>
            simp only [hf, Option.map_some, Option.some.injEq] at hc
            subst hc
            rfl
        exact ⟨ci, rfl, .inl ⟨rfl, hk ▸ rfl⟩⟩
  | false =>
    simp only [boolVal, Bool.false_eq_true, ↓reduceIte] at h
    cases hf0 : P.known.boolFalse with
    | none => simp [hf0] at h
    | some k =>
      simp only [hf0] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        subst h
        have hk : ci.key = k := by
          unfold Program.ctorInfo? CtorInfo.ofKey at hc
          cases hf : P.ctors.find? (·.key == k) with
          | none => simp [hf] at hc
          | some e =>
            simp only [hf, Option.map_some, Option.some.injEq] at hc
            subst hc
            rfl
        exact ⟨ci, rfl, .inr ⟨rfl, hk ▸ rfl⟩⟩

/-- **A checked right-hand side yields a value of its shape** (a call is not a right-hand side
of `evalRhs`: it is stuck there, and `evalSound` treats it). -/
theorem rhsSound {P : Program} {cert : ShapeCert} {fs : FunShapes} {ρ : Env}
    (hwf : cert.WF) (hρ : EnvOk cert arrEnc fs ρ) {r : Rhs} {σ : Shape}
    (h : RhsOk P cert fs r σ) {v : Val} (hv : evalRhs P ρ r = .ok v) : ValOk cert arrEnc σ v := by
  induction h generalizing v with
  | arg ha => exact argSound hρ ha (ofOption_ok hv)
  | ctorData hD hmem hargs =>
    obtain ⟨vs, hvs, rfl⟩ := evalRhs_ctor_ok hv
    exact .data hD hmem (argsSound hρ _ _ _ hargs hvs)
  | ctorEnum hE hmem =>
    obtain ⟨vs, hvs, rfl⟩ := evalRhs_ctor_ok hv
    simp only [evalArgs, Option.some.injEq] at hvs
    subst hvs
    exact .enum hE hmem
  | ctorFn hkey =>
    obtain ⟨vs, _, rfl⟩ := evalRhs_ctor_ok hv
    exact .fn hkey
  | ctorAny => exact .any v
  | projData hx hD hmem hi =>
    obtain ⟨vx, c', fields, hget, hctor, hcc, hfi⟩ := evalRhs_proj_ok hv
    have hvx := hρ _ _ hget
    rw [hx] at hvx
    cases hvx with
    | data hD' hmem' hfields =>
      simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, hf⟩ := hctor
      rw [hD] at hD'
      cases hD'
      have hfl := hwf _ _ hD _ _ _ hmem (by rw [← hcc, ← hk]; exact hmem')
      rw [hfl] at hi
      rw [← hf] at hfi
      exact valsOk_get _ _ hfields _ _ _ hi hfi
  | projNatLt _ hle =>
    obtain ⟨vx, c', fields, hget, hctor, _, hfi⟩ := evalRhs_proj_ok hv
    obtain ⟨n, rfl, hn⟩ := valOk_le_natLt hle (hρ _ _ hget)
    cases n with
    | zero =>
      rw [asCtor_zero] at hctor
      cases hz : P.known.natZero with
      | none => rw [hz] at hctor; cases hctor
      | some z =>
        rw [hz] at hctor
        cases hctor
        simp at hfi
    | succ m =>
      rw [asCtor_succ] at hctor
      cases hs : P.known.natSucc with
      | none => rw [hs] at hctor; cases hctor
      | some s =>
        rw [hs] at hctor
        cases hctor
        simp at hfi
        subst hfi
        exact .natLt (Nat.lt_of_succ_lt hn)
  | projNat _ hle =>
    obtain ⟨vx, c', fields, hget, hctor, _, hfi⟩ := evalRhs_proj_ok hv
    obtain ⟨n, rfl⟩ := valOk_nat_inv (leSound arrEnc cert _ _ _ hle (hρ _ _ hget))
    cases n with
    | zero =>
      rw [asCtor_zero] at hctor
      cases hz : P.known.natZero with
      | none => rw [hz] at hctor; cases hctor
      | some z =>
        rw [hz] at hctor
        cases hctor
        simp at hfi
    | succ m =>
      rw [asCtor_succ] at hctor
      cases hs : P.known.natSucc with
      | none => rw [hs] at hctor; cases hctor
      | some s =>
        rw [hs] at hctor
        cases hctor
        simp at hfi
        subst hfi
        exact .nat m
  | projAny => exact .any v
  | prim hargs hprim =>
    obtain ⟨vs, hvs, hres⟩ := evalRhs_prim_ok hv
    exact primOkSound cert arrEnc P _ _ _ _ _ hprim (argsSound hρ _ _ _ hargs hvs) hres
  | @primBool op _ _ _ _ _ hbp hE htt hff httm hffm =>
    obtain ⟨vs, _, hres⟩ := evalRhs_prim_ok hv
    have hna : arrResult (listCtors P.ctors P.known) op vs = .stuck := by
      cases op <;> simp [isBoolPrim, arrResult] at hbp ⊢
    simp only [primResult] at hres
    cases hns : natArgs vs with
    | none => simp [hns, hna] at hres
    | some ns =>
      simp only [hns] at hres
      cases hsem : op.sem ns with
      | none => simp [hsem, hna] at hres
      | some res =>
        obtain ⟨b, rfl⟩ := boolPrim_sem_bool hbp hsem
        simp only [hsem] at hres
        obtain ⟨ci, rfl, ⟨rfl, hkt⟩ | ⟨rfl, hkf⟩⟩ := boolVal_ok_inv (ofOption_ok hres)
        · rw [htt, Option.some.injEq] at hkt
          exact .enum hE (hkt ▸ httm)
        · rw [hff, Option.some.injEq] at hkf
          exact .enum hE (hkf ▸ hffm)
  | primAny => exact .any v
  | arr hargs harr =>
    obtain ⟨vs, hvs, hres⟩ := evalRhs_prim_ok hv
    exact primResult_arrOk P cert harr (argsSound hρ _ _ _ hargs hvs) hres
  | @arrOfList a _ _ nilC consC _ ha hlc hD _ hcons =>
    obtain ⟨vs, hvs, hres⟩ := evalRhs_prim_ok hv
    rw [primResult_arr] at hres
    simp only [evalArgs_cons, evalArgs_nil, Option.map_some] at hvs
    cases hva : a.eval ρ with
    | none => simp [hva] at hvs
    | some va =>
      simp only [hva, Option.bind_some, Option.some.injEq] at hvs
      subst hvs
      have hvaOk := argSound hρ ha hva
      simp only [Src.ArrOp.eval, Fir.modelOf, hlc] at hres
      cases has : Val.asList nilC consC va with
      | none => simp [has] at hres
      | some xs =>
        simp only [has, Result.ok.injEq] at hres
        subst hres
        exact .arr (modelOf_asArr_arr (some (nilC, consC)) xs)
          (valOk_asList_elems hwf hD hcons hvaOk has) (fun _ h => by cases h)
  | @arrToList a _ _ _ _ _ _ ha hlc hD hnil hcons =>
    obtain ⟨vs, hvs, hres⟩ := evalRhs_prim_ok hv
    rw [primResult_arr] at hres
    simp only [evalArgs_cons, evalArgs_nil, Option.map_some] at hvs
    cases hva : a.eval ρ with
    | none => simp [hva] at hvs
    | some va =>
      simp only [hva, Option.bind_some, Option.some.injEq] at hvs
      subst hvs
      have hvaOk := argSound hρ ha hva
      simp only [Src.ArrOp.eval, Fir.modelOf, hlc] at hres
      cases hvaOk with
      | arr hxs hall _ =>
        have hxs' : Val.asArr va = some _ := hxs
        simp only [hxs', Result.ok.injEq] at hres
        subst hres
        exact valOk_ofList_data hD hnil hcons hall
  | call _ => cases hv
  | weaken _ hle ih => exact leSound arrEnc cert _ _ _ hle (ih hv)

/-- What a checked call says: its arguments have the callee's parameter shapes, and the
callee's result has the binder's shape. -/
theorem rhsOk_call_inv (enc : ArrEnc) {P : Program} {cert : ShapeCert} {fs : FunShapes}
    {g : FunId} {as : List Arg} {τ : Shape} (h : RhsOk P cert fs (.call g as) τ) :
    ArgsOk fs as (cert.fn g).params ∧
      ∀ v, ValOk cert enc (cert.fn g).ret v → ValOk cert enc τ v := by
  generalize hr : Rhs.call g as = r at h
  induction h with
  | call hargs =>
    cases hr
    exact ⟨hargs, fun _ hv => hv⟩
  | weaken _ hle ih =>
    obtain ⟨ha, hf⟩ := ih hr
    exact ⟨ha, fun v hv => leSound enc cert _ _ _ hle (hf v hv)⟩
  | _ => cases hr

/-! ## Branch narrowing (`caseNatBound`) and Code -/

theorem refineVar_ret (fs : FunShapes) (x : Var) (bound : Nat) :
    (fs.refineVar x bound).ret = fs.ret := by
  unfold FunShapes.refineVar
  dsimp only
  split <;> rfl

theorem refineVar_joins (fs : FunShapes) (x : Var) (bound : Nat) :
    (fs.refineVar x bound).joins = fs.joins := by
  unfold FunShapes.refineVar
  dsimp only
  split <;> rfl

theorem refineVar_join (fs : FunShapes) (x : Var) (bound : Nat) (j : JoinId) :
    (fs.refineVar x bound).join j = fs.join j := by
  simp only [FunShapes.join, refineVar_joins]

theorem refineVar_var_ne (fs : FunShapes) {x z : Var} (bound : Nat) (hne : z ≠ x) :
    (fs.refineVar x bound).var z = fs.var z := by
  unfold FunShapes.refineVar
  dsimp only
  split
  · simp only [FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte]
  · rfl

theorem refineVar_le (fs : FunShapes) (x : Var) (bound : Nat) (z : Var) :
    ((fs.refineVar x bound).var z).le (fs.var z) = true := by
  unfold FunShapes.refineVar
  dsimp only
  split
  · rename_i hcond
    rw [Bool.and_eq_true] at hcond
    by_cases hz : z = x
    · subst hz
      simpa only [FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert, ↓reduceIte,
        Option.getD_some] using hcond.1
    · simp only [FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert, hz, ↓reduceIte]
      exact Shape.le_refl _
  · exact Shape.le_refl _

theorem refineVar_valOk {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} {x : Var}
    {bound n : Nat} (hv : ValOk cert enc (fs.var x) (.lit (.nat n))) (hlt : n < bound) :
    ValOk cert enc ((fs.refineVar x bound).var x) (.lit (.nat n)) := by
  unfold FunShapes.refineVar
  dsimp only
  split
  · simp only [FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert, ↓reduceIte, Option.getD_some]
    exact .natLt hlt
  · exact hv

theorem envOk_refineVar {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} {ρ : Env} {x : Var}
    {bound n : Nat} (hρ : EnvOk cert enc fs ρ) (hx : ρ.get? x = some (.lit (.nat n)))
    (hlt : n < bound) : EnvOk cert enc (fs.refineVar x bound) ρ := by
  intro y v hy
  by_cases hyx : y = x
  · subst hyx
    rw [hx] at hy
    cases hy
    exact refineVar_valOk (hρ y (.lit (.nat n)) hx) hlt
  · rw [refineVar_var_ne fs bound hyx]
    exact hρ y v hy

theorem jStackOk_of_ret_joins {P : Program} {cert : ShapeCert} {enc : ArrEnc}
    {fs fs' : FunShapes} {J : List JEntry}
    (hret : fs.ret = fs'.ret) (hjoins : fs.joins = fs'.joins)
    (hJ : JStackOk P cert enc fs J) : JStackOk P cert enc fs' J := by
  induction hJ with
  | nil => exact .nil
  | cons hr hj henv hparams hbody _ ih =>
    exact .cons (hr.trans hret) (hj.trans hjoins) henv hparams hbody ih

private theorem primResult_bool_inv {P : Program} {op : Lam.Prim} {n1 n2 : Nat} {b : Bool}
    {rv : Val} (hsem : op.sem [n1, n2] = some (.bool b))
    (hp : op.isArr = false)
    (hres : primResult P op [.lit (.nat n1), .lit (.nat n2)] = .ok rv) :
    boolVal P b = some rv := by
  simp only [primResult] at hres
  rw [arrResult_of_not_arr hp] at hres
  simp only [natArgs, Option.map_some, hsem] at hres
  exact ofOption_ok hres

theorem natBound_sound {P : Program} {ρ : Env} {op : Lam.Prim} {args : List Arg}
    {fact : NatBoundFact} {rv : Val} {key : Key.CtorKey} {flds : List Val}
    (hfact : natBoundOfPrim op args = some fact)
    (hboolNe : P.known.boolTrue ≠ P.known.boolFalse)
    (hrhs : evalRhs P ρ (.prim op args) = .ok rv)
    (hasc : rv.asCtor P.known = some (key, flds))
    (hmatch : fact.matchesKey P.known key = true) :
    ∃ n, ρ.get? fact.var = some (.lit (.nat n)) ∧ n < fact.bound := by
  obtain ⟨vs, hvs, hres⟩ := evalRhs_prim_ok hrhs
  have hdecide : ∀ (b : Bool), boolVal P b = some rv → b = fact.onTrue := by
    intro b hbv
    obtain ⟨ci, rfl, hbi⟩ := boolVal_ok_inv hbv
    simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasc
    obtain ⟨rfl, _⟩ := hasc
    unfold NatBoundFact.matchesKey at hmatch
    cases hon : fact.onTrue <;> simp only [hon, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hmatch
    · rcases hbi with ⟨rfl, hkt⟩ | ⟨rfl, _⟩
      · exact absurd (hkt.trans hmatch.symm) hboolNe
      · rfl
    · rcases hbi with ⟨rfl, _⟩ | ⟨rfl, hkf⟩
      · rfl
      · exact absurd (hmatch.trans hkf.symm) hboolNe
  unfold natBoundOfPrim at hfact
  split at hfact <;> cases hfact
  · rename_i x k
    simp only [evalArgs_cons, evalArgs_nil, Arg.eval, Option.bind_some, Option.map_some] at hvs
    cases hx : ρ.get? x with
    | none => simp [hx] at hvs
    | some vx =>
      simp only [hx, Option.bind_some, Option.some.injEq] at hvs
      subst hvs
      obtain ⟨ns, hns, _⟩ := primResult_ok_inv rfl hres
      cases vx with
      | lit l =>
        cases l with
        | nat n =>
          have hbv := primResult_bool_inv (b := decide (n < k))
            (by simp [Lam.Prim.sem]) rfl hres
          have hdec := hdecide _ hbv
          exact ⟨n, rfl, by simpa using hdec⟩
        | str _ => simp [natArgs] at hns
      | _ => simp [natArgs] at hns
  · rename_i x k
    simp only [evalArgs_cons, evalArgs_nil, Arg.eval, Option.bind_some, Option.map_some] at hvs
    cases hx : ρ.get? x with
    | none => simp [hx] at hvs
    | some vx =>
      simp only [hx, Option.bind_some, Option.some.injEq] at hvs
      subst hvs
      obtain ⟨ns, hns, _⟩ := primResult_ok_inv rfl hres
      cases vx with
      | lit l =>
        cases l with
        | nat n =>
          have hbv := primResult_bool_inv (b := decide (n ≤ k)) rfl rfl hres
          have hdec := hdecide _ hbv
          have hle : n ≤ k := by simpa using hdec
          exact ⟨n, rfl, by dsimp only; omega⟩
        | str _ => simp [natArgs] at hns
      | _ => simp [natArgs] at hns
  · rename_i k x
    simp only [evalArgs_cons, evalArgs_nil, Arg.eval, Option.bind_some, Option.map_some] at hvs
    cases hx : ρ.get? x with
    | none => simp [hx] at hvs
    | some vx =>
      simp only [hx, Option.bind_some, Option.map_some, Option.some.injEq] at hvs
      subst hvs
      obtain ⟨ns, hns, _⟩ := primResult_ok_inv rfl hres
      cases vx with
      | lit l =>
        cases l with
        | nat n =>
          have hbv := primResult_bool_inv (b := decide (k < n))
            (by simp [Lam.Prim.sem]) rfl hres
          have hdec := hdecide _ hbv
          have hnot : ¬ (k < n) := by simpa using hdec
          exact ⟨n, rfl, by dsimp only; omega⟩
        | str _ => simp [natArgs] at hns
      | _ => simp [natArgs] at hns
  · rename_i k x
    simp only [evalArgs_cons, evalArgs_nil, Arg.eval, Option.bind_some, Option.map_some] at hvs
    cases hx : ρ.get? x with
    | none => simp [hx] at hvs
    | some vx =>
      simp only [hx, Option.bind_some, Option.map_some, Option.some.injEq] at hvs
      subst hvs
      obtain ⟨ns, hns, _⟩ := primResult_ok_inv rfl hres
      cases vx with
      | lit l =>
        cases l with
        | nat n =>
          have hbv := primResult_bool_inv (b := decide (k ≤ n)) rfl rfl hres
          have hdec := hdecide _ hbv
          have hnot : ¬ (k ≤ n) := by simpa using hdec
          exact ⟨n, rfl, by dsimp only; omega⟩
        | str _ => simp [natArgs] at hns
      | _ => simp [natArgs] at hns

theorem lookupJ_ok {P : Program} {cert : ShapeCert} {enc : ArrEnc} {fs : FunShapes} :
    ∀ {j : JoinId} {J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackOk P cert enc fs J → lookupJ j J = some (e, rest) →
      ∃ fs_e, fs_e.ret = fs.ret ∧ fs_e.joins = fs.joins ∧
        e.id = j ∧ EnvOk cert enc fs_e e.env ∧ ParamsOk fs_e e.params (fs_e.join j) ∧
        CodeOk P cert fs_e e.body ∧ JStackOk P cert enc fs rest
  | _, [], _, _, _, h => by cases h
  | j, e' :: J', e, rest, hJ, h => by
    cases hJ with
    | cons hret hjoins henv hparams hbody hrest =>
      simp only [lookupJ] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [heq] at hparams
        exact ⟨_, hret, hjoins, heq, henv, hparams, hbody, hrest⟩
      · exact lookupJ_ok hrest h

/-- Entering a checked function on arguments of its parameter shapes, given soundness of
bodies at every smaller clock. -/
theorem callSound {enc : ArrEnc} {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {k : Nat}
    (ih : ∀ m, m < k → ∀ (fs : FunShapes) (ρ : Env) (c : Code) (v : Val),
      EnvOk cert enc fs ρ → CodeOk P cert fs c → eval P m ρ [] c = .ok v →
      ValOk cert enc fs.ret v)
    {g : FunId} {vs : List Val} {rv : Val} (hvs : ValsOk cert enc (cert.fn g).params vs)
    (hcall : evalCall P k g vs = .ok rv) : ValOk cert enc (cert.fn g).ret rv := by
  rw [evalCall_eq] at hcall
  obtain ⟨gd, hgd, hcall⟩ := bind_ok hcall
  have hgd := ofOption_ok hgd
  obtain ⟨hgp, hgb⟩ := hchk.funs g gd hgd
  simp only [callFun] at hcall
  by_cases hlen : vs.length = gd.params.length
  · rw [ite_eq_left hlen] at hcall
    cases k with
    | zero => simp [later] at hcall
    | succ k0 =>
      simp only [later] at hcall
      exact ih k0 (Nat.lt_succ_self k0) (cert.fn g) _ gd.body rv
        (envOk_bindAll _ _ _ .leaf (envOk_leaf cert enc _) hgp hvs) hgb hcall
  · rw [ite_eq_right hlen] at hcall
    cases hcall

private theorem evalSound_aux (P : Program) (cert : ShapeCert)
    (hchk : Checked P cert) :
    ∀ (k : Nat) (w : Nat) (fs : FunShapes) (ρ : Env) (J : List JEntry) (c : Code) (v : Val),
      c.size + jweight J ≤ w →
      EnvOk cert arrEnc fs ρ →
      JStackOk P cert arrEnc fs J →
      CodeOk P cert fs c →
      eval P k ρ J c = .ok v →
      ValOk cert arrEnc fs.ret v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have ihc : ∀ m, m < k → ∀ (fs : FunShapes) (ρ : Env) (c : Code) (v : Val),
        EnvOk cert arrEnc fs ρ → CodeOk P cert fs c → eval P m ρ [] c = .ok v →
        ValOk cert arrEnc fs.ret v := fun m hm fs ρ c v hρ hc he =>
      ihk m hm (c.size + jweight []) fs ρ [] c v (Nat.le_refl _) hρ .nil hc he
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro fs ρ J c v hle hρ hJ hc heval
      cases c with
      | trap =>
        rw [eval_trap] at heval
        cases heval
      | ret a =>
        rw [eval_ret] at heval
        cases hc with
        | ret ha => exact argSound hρ ha (ofOption_ok heval)
      | bind x rhs k' =>
        cases hc with
        | bind hrhs hk' =>
          have hlt : k'.size + jweight J < w := by
            simp only [Code.size] at hle
            omega
          by_cases hcall : ∃ g as, rhs = .call g as
          · obtain ⟨g, as, rfl⟩ := hcall
            rw [eval_bindCall] at heval
            obtain ⟨vs, hvs, heval⟩ := bind_ok heval
            have hvs := ofOption_ok hvs
            obtain ⟨rv, hcallv, heval⟩ := bind_ok heval
            obtain ⟨hargs, hret⟩ := rhsOk_call_inv arrEnc hrhs
            have hrv := callSound hchk ihc (argsSound hρ _ _ _ hargs hvs) hcallv
            exact ihw _ hlt fs (ρ.insert x rv) J k' v (Nat.le_refl _)
              (envOk_insert hρ (hret rv hrv)) hJ hk' heval
          · rw [eval_bindRhs P k ρ J x rhs k' (fun g as h => hcall ⟨g, as, h⟩)] at heval
            obtain ⟨rv, hr, heval⟩ := bind_ok heval
            exact ihw _ hlt fs (ρ.insert x rv) J k' v (Nat.le_refl _)
              (envOk_insert hρ (rhsSound hchk.wf hρ hrhs hr)) hJ hk' heval
        | caseNatBound hfact hne hboolNe hrhs haltsB hd =>
          rename_i op args fact alts d
          rw [eval_bindRhs P k ρ J x (.prim op args) (.case x alts d) (fun _ _ h => by cases h)] at heval
          obtain ⟨rv, hr, heval⟩ := bind_ok heval
          have hρ' : EnvOk cert arrEnc fs (ρ.insert x rv) :=
            envOk_insert hρ (rhsSound hchk.wf hρ hrhs hr)
          rw [eval_case] at heval
          obtain ⟨vx, hvx, heval⟩ := bind_ok heval
          have hvx := ofOption_ok hvx
          simp only [Src.NatMap.get?_insert, ↓reduceIte, Option.some.injEq] at hvx
          subst hvx
          cases hasc : rv.asCtor P.known with
          | none => simp [hasc] at heval
          | some pair =>
            obtain ⟨key, flds⟩ := pair
            simp only [hasc] at heval
            have hwalk : ∀ (as' : List Alt), AltsOkBound P cert fs fact as' →
                Code.altsSize as' + Code.optSize d + 3 + jweight J ≤ w →
                evalAlts P k (ρ.insert x rv) J key as' d = .ok v → ValOk cert arrEnc fs.ret v := by
              intro as'
              induction as' with
              | nil =>
                intro _ hsz he
                rw [evalAlts_nil] at he
                cases d with
                | none => cases he
                | some dc =>
                  cases hd with
                  | present hdc =>
                    have hlt : dc.size + jweight J < w := by
                      simp only [Code.altsSize, Code.optSize] at hsz
                      omega
                    exact ihw _ hlt fs (ρ.insert x rv) J dc v (Nat.le_refl _) hρ' hJ hdc he
              | cons a rest ihA =>
                intro hca hsz he
                cases a with
                | mk akey abody =>
                  cases hca with
                  | cons hb hr_alts =>
                    rw [evalAlts_cons] at he
                    by_cases hkey : akey = key
                    · rw [ite_eq_left hkey] at he
                      have hlt : abody.size + jweight J < w := by
                        simp only [Code.altsSize] at hsz
                        omega
                      subst hkey
                      cases hmatch : fact.matchesKey P.known akey with
                      | false =>
                        simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
                        exact ihw _ hlt fs (ρ.insert x rv) J abody v (Nat.le_refl _) hρ' hJ hb he
                      | true =>
                        simp only [hmatch, ↓reduceIte] at hb
                        obtain ⟨n, hget, hltN⟩ := natBound_sound hfact hboolNe hr hasc hmatch
                        have hget' : (ρ.insert x rv).get? fact.var = some (.lit (.nat n)) := by
                          rw [Src.NatMap.get?_insert, ite_eq_right hne]
                          exact hget
                        have hρRef := envOk_refineVar hρ' hget' hltN
                        have hJRef := jStackOk_of_ret_joins
                          (refineVar_ret fs fact.var fact.bound).symm
                          (refineVar_joins fs fact.var fact.bound).symm hJ
                        have hres := ihw _ hlt (fs.refineVar fact.var fact.bound)
                          (ρ.insert x rv) J abody v (Nat.le_refl _) hρRef hJRef hb he
                        rwa [refineVar_ret] at hres
                    · rw [ite_eq_right hkey] at he
                      refine ihA hr_alts ?_ he
                      simp only [Code.altsSize] at hsz ⊢
                      omega
            exact hwalk alts haltsB (by simpa only [Code.size] using hle) heval
      | jp j ps isRec body k' =>
        rw [eval_jp] at heval
        cases hc with
        | jp hps hbody hk' =>
          have hlt : k'.size + jweight
              ({ id := j, charged := false, env := ρ, params := ps, body := body,
                 isRec := isRec } :: J) < w := by
            simp only [Code.size] at hle
            simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
            omega
          exact ihw _ hlt fs ρ _ k' v (Nat.le_refl _) hρ (.cons rfl rfl hρ hps hbody hJ) hk' heval
      | jmp j as =>
        rw [eval_jmp] at heval
        cases hc with
        | jmp hargs =>
          obtain ⟨p, hlu, heval⟩ := bind_ok heval
          have hlu := ofOption_ok hlu
          obtain ⟨e, rest⟩ := p
          obtain ⟨vs, hvs, heval⟩ := bind_ok heval
          have hvs := ofOption_ok hvs
          obtain ⟨fs_e, hret_e, hjoins_e, hid, henv, hparams, hbody, hrest⟩ := lookupJ_ok hJ hlu
          have hρ' := envOk_bindAll _ _ _ e.env henv hparams
            (by
              have hvsOk := argsSound hρ _ _ _ hargs hvs
              simpa only [FunShapes.join, hjoins_e] using hvsOk)
          have hrest_e : JStackOk P cert arrEnc fs_e rest :=
            jStackOk_of_ret_joins hret_e.symm hjoins_e.symm hrest
          have hJ' : JStackOk P cert arrEnc fs_e (e.after rest) := by
            unfold JEntry.after
            split
            · exact .cons rfl rfl henv (by rw [hid]; exact hparams) hbody hrest_e
            · exact hrest_e
          simp only [jumpTo] at heval
          by_cases hlen : vs.length = e.params.length
          · rw [ite_eq_left hlen] at heval
            by_cases hch : e.charged = true
            · rw [ite_eq_left hch] at heval
              cases k with
              | zero => simp [later] at heval
              | succ k0 =>
                simp only [later] at heval
                have hres := ihk k0 (Nat.lt_succ_self k0) (e.body.size + jweight (e.after rest))
                  fs_e _ (e.after rest) e.body v (Nat.le_refl _) hρ' hJ' hbody heval
                rwa [hret_e] at hres
            · rw [ite_eq_right hch] at heval
              have hchf : e.charged = false := Bool.eq_false_iff.2 hch
              have hw := lookupJ_weight j hlu
              have hafter := JEntry.jweight_after e rest
              have hlt : e.body.size + jweight (e.after rest) < w := by
                simp only [Code.size] at hle
                simp only [JEntry.weight, hchf, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              have hres := ihw _ hlt fs_e _ (e.after rest) e.body v (Nat.le_refl _) hρ' hJ' hbody heval
              rwa [hret_e] at hres
          · rw [ite_eq_right hlen] at heval
            cases heval
      | case x alts d =>
        rw [eval_case] at heval
        cases hc with
        | case halts hd =>
          obtain ⟨vx, _, heval⟩ := bind_ok heval
          cases hasc : vx.asCtor P.known with
          | none => simp [hasc] at heval
          | some pair =>
            obtain ⟨key, flds⟩ := pair
            simp only [hasc] at heval
            have hwalk : ∀ (as' : List Alt), AltsOk P cert fs as' →
                Code.altsSize as' + Code.optSize d + 2 + jweight J ≤ w →
                evalAlts P k ρ J key as' d = .ok v → ValOk cert arrEnc fs.ret v := by
              intro as'
              induction as' with
              | nil =>
                intro _ hsz he
                rw [evalAlts_nil] at he
                cases d with
                | none => cases he
                | some dc =>
                  cases hd with
                  | present hdc =>
                    have hlt : dc.size + jweight J < w := by
                      simp only [Code.altsSize, Code.optSize] at hsz
                      omega
                    exact ihw _ hlt fs ρ J dc v (Nat.le_refl _) hρ hJ hdc he
              | cons a rest ihA =>
                intro hca hsz he
                cases a with
                | mk akey abody =>
                  cases hca with
                  | cons hb hr =>
                    rw [evalAlts_cons] at he
                    by_cases hkey : akey = key
                    · rw [ite_eq_left hkey] at he
                      have hlt : abody.size + jweight J < w := by
                        simp only [Code.altsSize] at hsz
                        omega
                      exact ihw _ hlt fs ρ J abody v (Nat.le_refl _) hρ hJ hb he
                    · rw [ite_eq_right hkey] at he
                      refine ihA hr ?_ he
                      simp only [Code.altsSize] at hsz ⊢
                      omega
            exact hwalk alts halts (by simpa only [Code.size] using hle) heval
      | tcall g as =>
        rw [eval_tcall] at heval
        cases hc with
        | tcall hargs hret =>
          obtain ⟨vs, hvs, heval⟩ := bind_ok heval
          have hvs := ofOption_ok hvs
          exact leSound arrEnc cert _ _ _ hret
            (callSound hchk ihc (argsSound hρ _ _ _ hargs hvs) heval)

/-- **Checked code is sound from any point of a body**: run in an environment and under a join
stack that have their shapes, it returns a value of the function's result shape. This is the
form a back end's simulation carries. -/
theorem evalSound {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {fs : FunShapes} {k : Nat} {ρ : Env} {J : List JEntry} {c : Code} {v : Val}
    (hρ : EnvOk cert arrEnc fs ρ) (hJ : JStackOk P cert arrEnc fs J) (hc : CodeOk P cert fs c)
    (heval : eval P k ρ J c = .ok v) : ValOk cert arrEnc fs.ret v :=
  evalSound_aux P cert hchk k (c.size + jweight J) fs ρ J c v (Nat.le_refl _) hρ hJ hc heval

/-- **`CodeSound`**: the instance at a function's entry. -/
theorem codeSound : CodeSound arrEnc :=
  fun _ _ hchk _ _ _ _ _ hρ hc heval => evalSound hchk hρ .nil hc heval

/-- **`CheckSound`: soundness of the shape rules.** A checked program, run from arguments that
have a function's parameter shapes, returns a value that has its result shape, at every
clock. -/
theorem checkSound : CheckSound arrEnc := by
  intro P cert hchk f k args v _ hargs hrun
  rw [run_eq] at hrun
  exact callSound hchk (fun _ _ _ _ _ _ hρ hc he => evalSound hchk hρ .nil hc he) hargs hrun

/-! ## The Boolean checker implies the rules -/

theorem argOk_sound {fs : FunShapes} {a : Arg} {σ : Shape} (h : argOk fs a σ = true) :
    ArgOk fs a σ := by
  cases a with
  | var x => exact .var h
  | lit l =>
    cases l with
    | nat n => exact .nat h
    | str s =>
      simp only [argOk, beq_iff_eq] at h
      subst h
      exact .str
  | erased => exact .erased h

theorem argsOk_sound {fs : FunShapes} :
    ∀ (as : List Arg) (σs : List Shape), argsOk fs as σs = true → ArgsOk fs as σs
  | [], [], _ => .nil
  | a :: as, σ :: σs, h => by
    simp only [argsOk, Bool.and_eq_true] at h
    exact .cons (argOk_sound h.1) (argsOk_sound as σs h.2)
  | [], _ :: _, h => by simp [argsOk] at h
  | _ :: _, [], h => by simp [argsOk] at h

theorem paramsOk_sound {fs : FunShapes} :
    ∀ (xs : List Var) (σs : List Shape), paramsOk fs xs σs = true → ParamsOk fs xs σs
  | [], [], _ => .nil
  | x :: xs, σ :: σs, h => by
    simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact .cons (paramsOk_sound xs σs h2)
  | [], _ :: _, h => by simp [paramsOk] at h
  | _ :: _, [], h => by simp [paramsOk] at h

theorem argShape_ok (fs : FunShapes) (a : Arg) : ArgOk fs a (argShape fs a) := by
  cases a with
  | var x => exact .var (Shape.le_refl _)
  | lit l =>
    cases l with
    | nat n => exact .nat (Shape.le_refl _)
    | str s => exact .str
  | erased => exact .erased (Shape.le_refl _)

theorem argShapes_ok (fs : FunShapes) : ∀ as : List Arg, ArgsOk fs as (as.map (argShape fs))
  | [] => .nil
  | a :: as => .cons (argShape_ok fs a) (argShapes_ok fs as)

theorem bound2_inv {σs : List Shape} {a b : Nat} (h : bound2 σs = some (a, b)) :
    σs = [.natLt a, .natLt b] := by
  unfold bound2 at h
  split at h
  · cases h
    rfl
  · cases h

theorem boundL_inv {σs : List Shape} {a : Nat} (h : boundL σs = some a) :
    ∃ τ, σs = [.natLt a, τ] := by
  unfold boundL at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

theorem bound1_inv {σs : List Shape} {a : Nat} (h : bound1 σs = some a) : σs = [.natLt a] := by
  unfold bound1 at h
  split at h
  · cases h
    rfl
  · cases h

/-- The shape `primShape` computes is one the rules give. -/
theorem primShape_ok (op : Lam.Prim) (σs : List Shape) : PrimOk op σs (primShape op σs) := by
  cases op with
  | word w wop => exact .word
  | natAdd =>
    cases hb : bound2 σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some p =>
      obtain ⟨a, b⟩ := p
      have hσ := bound2_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .add (Shape.le_refl _) (Shape.le_refl _)
  | natMul =>
    cases hb : bound2 σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some p =>
      obtain ⟨a, b⟩ := p
      have hσ := bound2_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .mul (Shape.le_refl _) (Shape.le_refl _)
  | natSub =>
    cases hb : boundL σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      obtain ⟨τ, hσ⟩ := boundL_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .sub (Shape.le_refl _)
  | natDiv =>
    cases hb : boundL σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      obtain ⟨τ, hσ⟩ := boundL_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .div (Shape.le_refl _)
  | natMod =>
    cases hb : boundL σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      obtain ⟨τ, hσ⟩ := boundL_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .mod (Shape.le_refl _)
  | natLand =>
    cases hb : boundL σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      obtain ⟨τ, hσ⟩ := boundL_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .land (Shape.le_refl _)
  | natShr =>
    cases hb : boundL σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      obtain ⟨τ, hσ⟩ := boundL_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .shr (Shape.le_refl _)
  | natPred =>
    cases hb : bound1 σs with
    | none =>
      simp only [primShape, hb]
      exact .natAny rfl
    | some a =>
      have hσ := bound1_inv hb
      subst hσ
      simp only [primShape, hb]
      exact .pred (Shape.le_refl _)
  | _ => exact .natAny rfl

theorem ctorFields_mem {D : DataDecl Key.CtorKey} {c : Key.CtorKey} {fl : List Shape}
    (h : ctorFields D c = some fl) : (c, fl) ∈ D.ctors := by
  unfold ctorFields at h
  cases hf : D.ctors.find? (·.1 == c) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    cases h
    have hmem : e ∈ D.ctors := List.mem_of_find?_eq_some hf
    have hk : e.1 = c := by simpa using List.find?_some hf
    have he : e = (c, e.2) := by rw [← hk]
    rw [he] at hmem
    exact hmem

theorem isClo_inv {k : Key.CtorKey} (h : isClo k = true) : ∃ g n, k = .clo g n := by
  cases k with
  | src c => cases h
  | clo g n => exact ⟨g, n, rfl⟩
  | arr => cases h

theorem ctorOk_sound {P : Program} {cert : ShapeCert} {fs : FunShapes} {c : CtorInfo}
    {args : List Arg} {τ : Shape} (h : ctorOk cert fs c args τ = true) :
    RhsOk P cert fs (.ctor c args) τ := by
  cases τ with
  | any => exact .ctorAny
  | data d =>
    simp only [ctorOk] at h
    cases hD : cert.data? d with
    | none => simp [hD] at h
    | some D =>
      simp only [hD] at h
      cases hf : ctorFields D c.key with
      | none => simp [hf] at h
      | some fl =>
        simp only [hf] at h
        exact .ctorData hD (ctorFields_mem hf) (argsOk_sound _ _ h)
  | enum ind =>
    simp only [ctorOk, Bool.and_eq_true] at h
    obtain ⟨hemp, hk⟩ := h
    have hnil : args = [] := by simpa using hemp
    subst hnil
    cases hE : cert.enum? ind with
    | none => simp [hE] at hk
    | some ks =>
      simp only [hE] at hk
      exact .ctorEnum hE (by simpa using hk)
  | fn a b =>
    simp only [ctorOk] at h
    obtain ⟨g, n, hk⟩ := isClo_inv h
    exact .ctorFn hk
  | _ => simp [ctorOk] at h

theorem projShape_ok {P : Program} {cert : ShapeCert} {fs : FunShapes} {x : Var}
    {c : Key.CtorKey} {i : Nat} {σ : Shape} (h : projShape P cert fs x c i = some σ) :
    RhsOk P cert fs (.proj x c i) σ := by
  unfold projShape at h
  split at h
  · rename_i d hx
    cases hD : cert.data? d with
    | none => simp [hD] at h
    | some D =>
      simp only [hD] at h
      cases hf : ctorFields D c with
      | none => simp [hf] at h
      | some fl =>
        simp only [hf] at h
        exact .projData hx hD (ctorFields_mem hf) h
  · rename_i a hx
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hs, hi⟩ := hcond
      subst hi
      exact .projNatLt hs (by rw [hx]; exact Shape.le_refl _)
    · cases h
  · rename_i w hx
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hs, hi⟩ := hcond
      subst hi
      exact .projNatLt hs (by rw [hx]; exact Shape.word_le_natLt w)
    · cases h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hle, hs⟩, hi⟩ := hcond
      subst hi
      exact .projNat hs hle
    · cases h

/-- The shape `arrShape` computes is one the array rules give. -/
theorem arrShape_ok (op : Src.ArrOp) (σs : List Shape) : ArrOk op σs (arrShape op σs) := by
  have fb : ∀ {o : Src.ArrOp}, o ≠ .size → o ≠ .get → o ≠ .toList → o ≠ .ofLimbs →
      ArrOk o σs (.arr .any none) :=
    fun h1 h2 h3 h4 => .arrAny h1 h2 h3 h4
  cases op <;> dsimp only [arrShape]
  case toLimbs =>
    split
    · exact .toLimbs
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case ofLimbs =>
    split
    · exact .ofLimbs
    · exact .any
  case empty =>
    split
    · exact .empty
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case replicate =>
    split
    · exact .replicate (Shape.le_refl _)
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case size =>
    split
    · exact .sizeKnown
    · exact .size
    · exact .any
  case get =>
    split
    · exact .get
    · exact .any
  case set =>
    split
    · split
      · exact .set ‹_›
      · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case push =>
    split
    · split
      · exact .push ‹_›
      · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case pop =>
    split
    · exact .pop
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case append =>
    split
    · split
      · subst_vars
        exact .append
      · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case extract =>
    split
    · exact .extract
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case copySlice =>
    split
    · split
      · subst_vars
        exact .copySlice
      · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
    · exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case ofList => exact fb (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
  case toList => exact .any

/-- What `arrOk` accepts is a right-hand side the rules give. -/
theorem arrOk_rhsOk {P : Program} {cert : ShapeCert} {fs : FunShapes} {op : Src.ArrOp}
    {args : List Arg} {σs : List Shape} {τ : Shape} (hargs : ArgsOk fs args σs)
    (h : arrOk op σs τ = true) : RhsOk P cert fs (.prim (.arr op) args) τ := by
  have hw : ∀ e : Shape, (Shape.arr e (some 0)).le (.arr e none) = true := fun e => by
    simp [Shape.le, Shape.le_refl]
  unfold arrOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .weaken (.arr hargs (arrShape_ok op σs)) h
  · split at h
    · exact .arr hargs .empty
    · exact .weaken (.arr hargs .empty) (hw _)
    · exact .arr hargs (.replicate h)
    · cases h

theorem primRhsOk_of_not_arr {op : Lam.Prim} (hp : op.isArr = false) (σs : List Shape)
    (τ : Shape) : primRhsOk op σs τ = (primShape op σs).le τ := by
  cases op <;> first | rfl | cases hp

theorem listDataElem?_sound {P : Program} {cert : ShapeCert} {d : Nat} {e : Shape}
    (h : listDataElem? P cert d = some e) :
    ∃ nilC consC D, Fir.listCtors P.ctors P.known = some (nilC, consC) ∧
      cert.data? d = some D ∧ (nilC.key, []) ∈ D.ctors ∧ (consC.key, [e, .data d]) ∈ D.ctors := by
  unfold listDataElem? at h
  cases hlc : Fir.listCtors P.ctors P.known with
  | none => simp [hlc] at h
  | some lc =>
    obtain ⟨nilC, consC⟩ := lc
    cases hD : cert.data? d with
    | none => simp [hlc, hD] at h
    | some D =>
      simp only [hlc, hD] at h
      cases hfn : ctorFields D nilC.key with
      | none => simp [hfn] at h
      | some flN =>
        cases flN with
        | cons _ _ => simp [hfn] at h
        | nil =>
          cases hfc : ctorFields D consC.key with
          | none => simp [hfn, hfc] at h
          | some flC =>
            simp only [hfn, hfc] at h
            match flC, h with
            | [e', .data d'], h =>
              cases hd : (d' == d) with
              | false => simp [hd] at h
              | true =>
                have hdeq : d' = d := beq_iff_eq.mp hd
                subst hdeq
                simp only [hd, ↓reduceIte, Option.some.injEq] at h
                subst h
                exact ⟨nilC, consC, D, rfl, rfl, ctorFields_mem hfn, ctorFields_mem hfc⟩

theorem arrListOk_sound {P : Program} {cert : ShapeCert} {fs : FunShapes} {op : Lam.Prim}
    {args : List Arg} {τ : Shape} (h : arrListOk P cert fs op args τ = true) :
    RhsOk P cert fs (.prim op args) τ := by
  unfold arrListOk at h
  split at h
  · rename_i a e
    cases ha : argShape fs a with
    | data d =>
      simp only [ha] at h
      cases hl : listDataElem? P cert d with
      | none => simp [hl] at h
      | some e' =>
        simp only [hl] at h
        obtain ⟨nilC, consC, D, hlc, hD, hnil, hcons⟩ := listDataElem?_sound hl
        have harg : ArgOk fs a (.data d) := ha ▸ argShape_ok fs a
        have hle : (Shape.arr e' none).le (.arr e none) = true := by simp [Shape.le, h]
        exact .weaken (.arrOfList harg hlc hD hnil hcons) hle
    | _ => simp [ha] at h
  · rename_i a d
    cases ha : argShape fs a with
    | arr e' n =>
      simp only [ha] at h
      cases hl : listDataElem? P cert d with
      | none => simp [hl] at h
      | some e =>
        simp only [hl] at h
        obtain ⟨nilC, consC, D, hlc, hD, hnil, hcons⟩ := listDataElem?_sound hl
        have harg : ArgOk fs a (.arr e none) := by
          have h0 := argShape_ok fs a
          rw [ha] at h0
          cases a with
          | var x =>
            simp only [argShape] at ha
            exact .var (by rw [ha]; simp [Shape.le, h])
          | lit l => cases l <;> simp [argShape] at ha
          | erased => simp [argShape] at ha
        exact .arrToList harg hlc hD hnil hcons
    | _ => simp [ha] at h
  · cases h

/-- `rhsOk` decides a rule. -/
theorem rhsOk_sound {P : Program} {cert : ShapeCert} {fs : FunShapes} {r : Rhs} {τ : Shape}
    (h : rhsOk P cert fs r τ = true) : RhsOk P cert fs r τ := by
  cases r with
  | arg a => exact .arg (argOk_sound h)
  | ctor c args => exact ctorOk_sound h
  | proj x c i =>
    simp only [rhsOk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · subst h
      exact .projAny
    · cases hp : projShape P cert fs x c i with
      | none => simp [hp] at h
      | some σ =>
        simp only [hp] at h
        exact .weaken (projShape_ok hp) h
  | prim op args =>
    simp only [rhsOk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · subst h
      exact .primAny
    · cases τ with
      | enum ind =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hbp, hbo⟩ := h
        unfold boolEnumOk at hbo
        cases hE : cert.enum? ind with
        | none => simp [hE] at hbo
        | some ks =>
          cases htt : P.known.boolTrue with
          | none => simp [hE, htt] at hbo
          | some tt =>
            cases hff : P.known.boolFalse with
            | none => simp [hE, htt, hff] at hbo
            | some ff =>
              simp only [hE, htt, hff, Bool.and_eq_true] at hbo
              exact .primBool hbp hE htt hff (by simpa using hbo.1) (by simpa using hbo.2)
      | _ => simp at h
    · exact arrListOk_sound h
    · cases hp : op.isArr
      · rw [primRhsOk_of_not_arr hp] at h
        exact .weaken (.prim (argShapes_ok fs args) (primShape_ok op _)) h
      · obtain ⟨aop, rfl⟩ := Lam.Prim.isArr_eq_true hp
        exact arrOk_rhsOk (argShapes_ok fs args) h
  | call g args =>
    simp only [rhsOk, Bool.and_eq_true] at h
    exact .weaken (.call (argsOk_sound _ _ h.1)) h.2

mutual

/-- `codeOk` decides `CodeOk`. -/
theorem codeOk_sound (P : Program) (cert : ShapeCert) (fs : FunShapes) :
    ∀ (c : Code), codeOk P cert fs c = true → CodeOk P cert fs c
  | .bind x (.prim op args) (.case b alts d), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hr, hk⟩ := h
    by_cases hbx : (b == x && P.known.boolTrue != P.known.boolFalse) = true
    · rw [ite_eq_left hbx] at hk
      rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbx
      obtain ⟨rfl, hboolNe⟩ := hbx
      cases hfact : natBoundOfPrim op args with
      | none =>
        simp only [hfact, Bool.and_eq_true] at hk
        exact .bind (rhsOk_sound hr)
          (.case (altsOk_sound P cert fs alts hk.1) (optOk_sound P cert fs d hk.2))
      | some fact =>
        simp only [hfact] at hk
        by_cases hne : (fact.var != b) = true
        · rw [ite_eq_left hne, Bool.and_eq_true] at hk
          exact .caseNatBound hfact (bne_iff_ne.1 hne) hboolNe (rhsOk_sound hr)
            (altsOkBound_sound P cert fs fact alts hk.1) (optOk_sound P cert fs d hk.2)
        · rw [ite_eq_right hne, Bool.and_eq_true] at hk
          exact .bind (rhsOk_sound hr)
            (.case (altsOk_sound P cert fs alts hk.1) (optOk_sound P cert fs d hk.2))
    · rw [ite_eq_right hbx, Bool.and_eq_true] at hk
      exact .bind (rhsOk_sound hr)
        (.case (altsOk_sound P cert fs alts hk.1) (optOk_sound P cert fs d hk.2))
  | .bind x (.prim op args) (.bind x' r' k'), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs _ h.2)
  | .bind x (.prim op args) (.jp j ps isRec body k'), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs _ h.2)
  | .bind x (.prim op args) (.jmp j as), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs _ h.2)
  | .bind x (.prim op args) (.ret a), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs _ h.2)
  | .bind x (.prim op args) (.tcall g as), h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs _ h.2)
  | .bind x (.prim op args) .trap, h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) .trap
  | .bind x (.arg a) k, h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs k h.2)
  | .bind x (.ctor c args) k, h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs k h.2)
  | .bind x (.proj y c i) k, h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs k h.2)
  | .bind x (.call g args) k, h => by
    unfold codeOk at h
    rw [Bool.and_eq_true] at h
    exact .bind (rhsOk_sound h.1) (codeOk_sound P cert fs k h.2)
  | .jp j ps isRec body k, h => by
    simp only [codeOk, Bool.and_eq_true] at h
    exact .jp (paramsOk_sound _ _ h.1.1) (codeOk_sound P cert fs body h.1.2)
      (codeOk_sound P cert fs k h.2)
  | .jmp j args, h => by
    simp only [codeOk] at h
    exact .jmp (argsOk_sound _ _ h)
  | .case x alts d, h => by
    simp only [codeOk, Bool.and_eq_true] at h
    exact .case (altsOk_sound P cert fs alts h.1) (optOk_sound P cert fs d h.2)
  | .ret a, h => by
    simp only [codeOk] at h
    exact .ret (argOk_sound h)
  | .tcall g args, h => by
    simp only [codeOk, Bool.and_eq_true] at h
    exact .tcall (argsOk_sound _ _ h.1) h.2
  | .trap, _ => .trap

theorem altsOk_sound (P : Program) (cert : ShapeCert) (fs : FunShapes) :
    ∀ (alts : List Alt), altsOk P cert fs alts = true → AltsOk P cert fs alts
  | [], _ => .nil
  | .mk key body :: rest, h => by
    simp only [altsOk, Bool.and_eq_true] at h
    exact .cons (codeOk_sound P cert fs body h.1) (altsOk_sound P cert fs rest h.2)

theorem altsOkBound_sound (P : Program) (cert : ShapeCert) (fs : FunShapes) (fact : NatBoundFact) :
    ∀ (alts : List Alt), altsOkBound P cert fs fact alts = true → AltsOkBound P cert fs fact alts
  | [], _ => .nil
  | .mk key body :: rest, h => by
    simp only [altsOkBound, Bool.and_eq_true] at h
    exact .cons
      (codeOk_sound P cert (if fact.matchesKey P.known key then fs.refineVar fact.var fact.bound else fs)
        body h.1)
      (altsOkBound_sound P cert fs fact rest h.2)

theorem optOk_sound (P : Program) (cert : ShapeCert) (fs : FunShapes) :
    ∀ (d : Option Code), optOk P cert fs d = true → OptOk P cert fs d
  | none, _ => .absent
  | some c, h => by
    simp only [optOk] at h
    exact .present (codeOk_sound P cert fs c h)

end

theorem ctorsOk_sound :
    ∀ (l : List (Key.CtorKey × List Shape)), ctorsOk l = true →
      ∀ (c : Key.CtorKey) (fl fl' : List Shape), (c, fl) ∈ l → (c, fl') ∈ l → fl = fl'
  | [], _, _, _, _, h, _ => by cases h
  | e :: rest, hok, c, fl, fl', h1, h2 => by
    have hand : (!(rest.any (·.1 == e.1)) && ctorsOk rest) = true := hok
    rw [Bool.and_eq_true] at hand
    obtain ⟨hno, hrest⟩ := hand
    have hno' : ∀ fl'', (e.1, fl'') ∉ rest := by
      intro fl'' hm
      have hany : rest.any (·.1 == e.1) = true :=
        List.any_eq_true.2 ⟨(e.1, fl''), hm, by simp⟩
      rw [hany] at hno
      cases hno
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · have hk : e.1 = c := by rw [← h1]
      exact absurd h2 (by rw [← hk]; exact hno' fl')
    · have hk : e.1 = c := by rw [← h2]
      exact absurd h1 (by rw [← hk]; exact hno' fl)
    · exact ctorsOk_sound rest hrest c fl fl' h1 h2

theorem wfOk_sound {cert : ShapeCert} (h : wfOk cert = true) : cert.WF := by
  intro d D hD c fl fl' h1 h2
  have hmem : D ∈ cert.datas := List.mem_of_getElem? hD
  exact ctorsOk_sound D.ctors (List.all_eq_true.1 h D hmem) c fl fl' h1 h2

/-- **The Boolean checker implies the rules.** -/
theorem check_checked {P : Program} {cert : ShapeCert} (h : check P cert = true) :
    Checked P cert := by
  have hand : (wfOk cert && P.funs.toList.all fun e => funOk P cert e.1 e.2) = true := h
  rw [Bool.and_eq_true] at hand
  refine ⟨wfOk_sound hand.1, ?_⟩
  intro f fd hfd
  have hmem : (f, fd) ∈ P.funs.toList := Src.NatMap.mem_toList hfd
  have hf : (paramsOk (cert.fn f) (fd.params.map (·.1)) (cert.fn f).params &&
      codeOk P cert (cert.fn f) fd.body) = true := List.all_eq_true.1 hand.2 (f, fd) hmem
  rw [Bool.and_eq_true] at hf
  exact ⟨paramsOk_sound _ _ hf.1, codeOk_sound P cert _ _ hf.2⟩

/-- **The checker is sound**: an accepted certificate states true facts of every run of every
function, at Fir's array reader (`arrEnc`). -/
theorem check_sound {P : Program} {cert : ShapeCert} (h : check P cert = true) :
    ShapeSound P cert arrEnc :=
  checkSound P cert (check_checked h)

/-- The checker is sound from inside a body. -/
theorem check_codeSound {P : Program} {cert : ShapeCert}
    (h : check P cert = true) {fs : FunShapes} {k : Nat} {ρ : Env} {c : Code} {v : Val}
    (hρ : EnvOk cert arrEnc fs ρ) (hc : CodeOk P cert fs c) (heval : eval P k ρ [] c = .ok v) :
    ValOk cert arrEnc fs.ret v :=
  codeSound P cert (check_checked h) fs k ρ c v hρ hc heval

end IxCC.Fir.Proof.Shape
