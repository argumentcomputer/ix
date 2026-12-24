import IxCCAiur.ConstFoldOversizedProof
import IxCCAiur.StructuredEntry
import IxCCAiur.StructuredEntryExports

/-! # Certified Backward Soundness of FIR Constant Folding (`IxCCAiur.ConstFoldProof`)

Certifies the full FIR constant-folding pre-pass executed by `Driver.lowerTyped` when
`constFold = true`:

```
PBase  ──foldOversizedNatCmp──▶  P_ov  ──foldWord64──▶  PWork
```

1. **Strict 64-Bit Word Check & `foldWord64` Backward Soundness (`word64StrictProgramOk`,
   `evalCall_foldWord64_backward`)**:
   Audits all 6 rewrites in `GuessLower.foldWord64`:
   - `natMod · 2^64 → .word .w64 .ofNat`, bitwise `natLand`/`natLor`/`natXor → .word .w64`,
     and 2-step / 3-step modular subtraction (`foldWord64SubStep?` / `foldWord64VarSubStep?`
     `→ .word .w64 .sub`) are unconditionally backward-sound because `Lam.wordSem` enforces
     `< 2^64` at runtime.
   - Dropping `.word .w64 .toNat` or `.natMod · (≥ 2^64)` is backward-sound only when the
     operand is strictly `< 2^64` (`isStrictWord64Arg`, excluding unbounded `Shape.nat`).
   Under `Fir.Shape.check P cert = true` and `word64StrictProgramOk P cert = true`, every
   accepted call of `foldWord64 P cert` at clock `k` lifts back to `P` at the exact same clock `k`.
2. **Composed Pass & Proof-Carrying Step (`constFoldProg`, `checkConstFold`, `ConstFoldStep`)**:
   Composes `evalCall_foldWord64_backward` with `evalCall_foldOversizedNatCmp_backward`
   (from `IxCCAiur.ConstFoldOversizedProof`) into `run_constFold_backward` and `ConstFoldStep`,
   preserving `ctors`, `known`, `size`, and `exports` and lifting `Fir.run (functionsOnly PWork)`
   to `Fir.run (functionsOnly PBase)` with clock slack `constFoldFuelSlack cf`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ConstFoldProof

open IxCC
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env JEntry
  evalArgs evalRhs evalAlts evalCall lookupJ bindAll jweight primResult boolVal)
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk JStackOk CodeOk AltsOk OptOk Checked
  arrEnc)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.GuessLower (closedCallFuel foldOversizedNatCmp
  foldWord64 foldWord64Rhs foldWord64SubArgs? foldWord64SubStep? foldWord64VarSubStep?
  foldWord64Code foldWord64Alts foldWord64Opt
  isWord64Arg argReadsVar rhsReadsVar codeReadsVar altsReadsVar optReadsVar)
open private GuessLowerProof.eval_congr_unused from IxCCAiur.GuessLowerProof

private theorem arg_eval_congr {ρ₁ ρ₂ : Env} {x : Var}
    (hρ : ∀ z, z ≠ x → ρ₁.get? z = ρ₂.get? z) {a : Arg}
    (hno : argReadsVar x a = false) : a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var z =>
    simp only [argReadsVar, beq_eq_false_iff_ne] at hno
    exact hρ z hno
  | lit _ | erased => rfl

/-! ## Section 1: Strict 64-Bit Word Check & `foldWord64` Backward Soundness -/

/-- Strict `< 2^64` shape predicate: excludes unbounded `Shape.nat` so dropping `UInt64.toNat`
or `natMod · (≥ 2^64)` is strictly sound even in arbitrary-precision `BigNat` programs. -/
def isStrictWord64Shape : Shape → Bool
  | .natLt b => b ≤ 2 ^ 64
  | .word _ => true
  | _ => false

/-- Strict `< 2^64` argument predicate under `fsh`. -/
def isStrictWord64Arg (fsh : FunShapes) : Arg → Bool
  | .lit (.nat n) => n < 2 ^ 64
  | .var x => isStrictWord64Shape (fsh.var x)
  | _ => false

/-- Decidable check ensuring `foldWord64Rhs` only drops `.word .w64 .toNat` or
`.natMod · (≥ 2^64)` when the operand is strictly `< 2^64` under `fsh`. All other `foldWord64`
rewrites (`ofNat`, `land`, `lor`, `xor`, `sub`) enforce `< 2^64` dynamically at runtime. -/
def word64StrictRhsOk (fsh : FunShapes) (y : Var) : Rhs → Bool
  | .prim (.word .w64 .toNat) [a] =>
    !(isWord64Arg fsh a && IxCC.Fir.Shape.argOk fsh a (fsh.var y)) || isStrictWord64Arg fsh a
  | .prim .natMod [a, .lit (.nat m)] =>
    !(2 ^ 64 ≤ m && isWord64Arg fsh a && IxCC.Fir.Shape.argOk fsh a (fsh.var y)) || isStrictWord64Arg fsh a
  | _ => true

mutual

def word64StrictCodeOk (fsh : FunShapes) : Code → Bool
  | .bind y r k => word64StrictRhsOk fsh y r && word64StrictCodeOk fsh k
  | .jp _ _ _ b k => word64StrictCodeOk fsh b && word64StrictCodeOk fsh k
  | .case _ alts d => word64StrictAltsOk fsh alts && word64StrictOptOk fsh d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def word64StrictAltsOk (fsh : FunShapes) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => word64StrictCodeOk fsh b && word64StrictAltsOk fsh rest

def word64StrictOptOk (fsh : FunShapes) : Option Code → Bool
  | none => true
  | some c => word64StrictCodeOk fsh c

end

/-- Program-level strict 64-bit word check for `GuessLower.foldWord64`. -/
def word64StrictProgramOk (P : Program) (cert : ShapeCert) : Bool :=
  P.funList.all fun (fid, fd) => word64StrictCodeOk (cert.fn fid) fd.body

private inductive JStackWord64Strict (fsh : FunShapes) : List JEntry → Prop
  | nil : JStackWord64Strict fsh []
  | cons {e : JEntry} {rest : List JEntry} :
      word64StrictCodeOk fsh e.body = true →
      JStackWord64Strict fsh rest →
      JStackWord64Strict fsh (e :: rest)

private theorem jStackWord64Strict_lookupJ {fsh : FunShapes} {j : JoinId} {J : List JEntry}
    (h : JStackWord64Strict fsh J) {e : JEntry} {rest : List JEntry}
    (hL : lookupJ j J = some (e, rest)) :
    word64StrictCodeOk fsh e.body = true ∧ JStackWord64Strict fsh rest := by
  induction h with
  | nil => simp [lookupJ] at hL
  | cons hb hrest ih =>
    unfold lookupJ at hL
    split at hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact ⟨hb, hrest⟩
    · exact ih hL

private theorem jStackWord64Strict_after {fsh : FunShapes} {e : JEntry} {rest : List JEntry}
    (hb : word64StrictCodeOk fsh e.body = true) (hrest : JStackWord64Strict fsh rest) :
    JStackWord64Strict fsh (e.after rest) := by
  unfold JEntry.after
  split
  · exact .cons hb hrest
  · exact hrest

private theorem strictWord64Arg_eval {cert : ShapeCert} {fsh : FunShapes}
    {ρ : Env} {a : Arg} {v : Fir.Val}
    (hρ : EnvOk cert arrEnc fsh ρ)
    (hSt : isStrictWord64Arg fsh a = true)
    (hev : a.eval ρ = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isStrictWord64Arg, decide_eq_true_eq] at hSt
      simp only [Arg.eval, Option.some.injEq] at hev
      exact ⟨n, hSt, hev.symm⟩
    | str _ => simp [isStrictWord64Arg] at hSt
  | var x =>
    simp only [isStrictWord64Arg] at hSt
    have hv := hρ x v hev
    cases hsh : fsh.var x with
    | natLt b =>
      rw [hsh] at hv hSt
      simp only [isStrictWord64Shape, decide_eq_true_eq] at hSt
      cases hv with
      | natLt hlt => exact ⟨_, Nat.lt_of_lt_of_le hlt hSt, rfl⟩
    | word w =>
      rw [hsh] at hv
      cases hv with
      | word hlt => cases w <;> exact ⟨_, Nat.lt_of_lt_of_le hlt (by decide), rfl⟩
    | _ => rw [hsh] at hSt; simp [isStrictWord64Shape] at hSt
  | erased => simp [isStrictWord64Arg] at hSt

private theorem evalRhs_word64_bin_inv {P : Program} {ρ : Env} {wop : IxCC.Src.WordOp}
    (har : wop.arity = 2) (hdec : wop.isDecision = false)
    {a b : Arg} {v : Fir.Val}
    (hev : evalRhs P ρ (.prim (.word .w64 wop) [a, b]) = .ok v) :
    ∃ na nb : Nat, na < 2 ^ 64 ∧ nb < 2 ^ 64 ∧
      a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
      v = .lit (.nat (wop.eval .w64 na nb).val) := by
  simp only [evalRhs, evalArgs] at hev
  cases ha : a.eval ρ with
  | none => simp [ha] at hev
  | some va =>
    simp only [ha] at hev
    cases hb : b.eval ρ with
    | none => simp [hb] at hev
    | some vb =>
      simp only [hb] at hev
      cases va with
      | lit la =>
        cases la with
        | nat na =>
          cases vb with
          | lit lb =>
            cases lb with
            | nat nb =>
              have hcond : (wop.arity != 2 || wop.isDecision) = false := by simp [har, hdec]
              by_cases hlt : na < 2 ^ 64 ∧ nb < 2 ^ 64
              · have hsem : Prim.sem (.word .w64 wop) [na, nb] =
                    some (IxCC.Src.PrimResult.nat (wop.eval .w64 na nb).val) := by
                  simp only [Prim.sem, Lam.wordSem, hcond, IxCC.Src.Width.size, IxCC.Src.Width.bits,
                    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hlt,
                    and_self]
                simp only [primResult, Fir.natArgs, Option.map_some, hsem,
                  IxCC.Sem.Result.ok.injEq] at hev
                exact ⟨na, nb, hlt.1, hlt.2, rfl, rfl, hev.symm⟩
              · have hsem : Prim.sem (.word .w64 wop) [na, nb] = none := by
                  simp only [Prim.sem, Lam.wordSem, hcond, IxCC.Src.Width.size, IxCC.Src.Width.bits,
                    Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, Bool.and_eq_true]
                  intro h; exact absurd ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩ hlt
                simp only [primResult, Fir.natArgs, Option.map_some, hsem, Fir.arrResult] at hev
                cases hev
            | str _ => simp [primResult, Fir.natArgs, Fir.arrResult] at hev
          | ctor _ _ | erased => simp [primResult, Fir.natArgs, Fir.arrResult] at hev
        | str _ => simp [primResult, Fir.natArgs, Fir.arrResult] at hev
      | ctor _ _ | erased => simp [primResult, Fir.natArgs, Fir.arrResult] at hev

private theorem w64_sub_ok_inv {P : Program} {ρ : Env} {a b : Arg} {v : Fir.Val}
    (hev : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .ok v) :
    ∃ na nb : Nat, na < 2 ^ 64 ∧ nb < 2 ^ 64 ∧
      a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
      v = .lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) :=
  evalRhs_word64_bin_inv (wop := .sub) rfl rfl hev

private theorem evalRhs_foldWord64Rhs_backward {P : Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {y : Var} {r : Rhs} {v : Fir.Val}
    (hρ : EnvOk cert arrEnc fsh ρ)
    (hSt : word64StrictRhsOk fsh y r = true)
    (hev : evalRhs P ρ (foldWord64Rhs fsh y r) = .ok v) :
    evalRhs P ρ r = .ok v := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hev
  | prim op as =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => exact hev
      | w64 =>
        cases wop with
        | toNat =>
          rcases as with _ | ⟨a, _ | _⟩
          · exact hev
          · unfold foldWord64Rhs at hev; dsimp only at hev
            split at hev
            · next hc =>
              simp only [word64StrictRhsOk, hc, Bool.not_true, Bool.false_or] at hSt
              simp only [evalRhs] at hev
              cases ha : a.eval ρ with
              | none => simp [ha, IxCC.Sem.Result.ofOption] at hev
              | some va =>
                simp only [ha, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hev
                subst hev
                obtain ⟨n, hn, rfl⟩ := strictWord64Arg_eval hρ hSt ha
                have hdec : decide (n < 2 ^ 64) = true := decide_eq_true hn
                have hsem : Prim.sem (.word .w64 .toNat) [n] = some (IxCC.Src.PrimResult.nat n) := by
                  show (if false then none else if false || decide (n < 2 ^ 64) then
                    some (IxCC.Src.PrimResult.nat n) else none) = some (IxCC.Src.PrimResult.nat n)
                  rw [hdec]; rfl
                simp only [evalRhs, evalArgs, ha, primResult, Fir.natArgs, Option.map_some, hsem]
            · exact hev
          · exact hev
        | _ => exact hev
    | natMod =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · exact hev
      · cases b with
        | lit lb =>
          cases lb with
          | nat m =>
            unfold foldWord64Rhs at hev; dsimp only at hev
            split at hev
            · next hc =>
              simp only [word64StrictRhsOk, hc, Bool.not_true, Bool.false_or] at hSt
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [evalRhs] at hev
              cases ha : a.eval ρ with
              | none => simp [ha, IxCC.Sem.Result.ofOption] at hev
              | some va =>
                simp only [ha, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hev
                subst hev
                obtain ⟨n, hn, rfl⟩ := strictWord64Arg_eval hρ hSt ha
                have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
                have hsem : Prim.sem .natMod [n, m] = some (IxCC.Src.PrimResult.nat n) := by
                  show some (IxCC.Src.PrimResult.nat (if (m == 0) = true then n else n % m)) =
                    some (IxCC.Src.PrimResult.nat n)
                  rw [hmod]; cases (m == 0) <;> rfl
                have hlitM : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp only [evalRhs, evalArgs, ha, hlitM, primResult, Fir.natArgs,
                  Option.map_some, hsem]
            · split at hev
              · next hc2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                obtain ⟨rfl, _⟩ := hc2
                have hlit64 : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                simp only [evalRhs, evalArgs, hlit64] at hev ⊢
                cases ha : a.eval ρ with
                | none => simp [ha] at hev
                | some va =>
                  simp only [ha] at hev ⊢
                  cases va with
                  | lit lv =>
                    cases lv with
                    | nat n =>
                      have hsemW : Prim.sem (.word .w64 .ofNat) [n] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      have hsemM : Prim.sem .natMod [n, 2 ^ 64] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      simp only [primResult, Fir.natArgs, Option.map_some, hsemW, hsemM] at hev ⊢
                      exact hev
                    | str _ => simp [primResult, Fir.natArgs, Fir.arrResult] at hev
                  | ctor _ _ | erased => simp [primResult, Fir.natArgs, Fir.arrResult] at hev
              · exact hev
          | str _ => exact hev
        | var _ | erased => exact hev
      · simp only [foldWord64Rhs] at hev; exact hev
    | natLand =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · exact hev
      · unfold foldWord64Rhs at hev; dsimp only at hev
        split at hev
        · obtain ⟨na, nb, _, _, ha, hb, rfl⟩ := evalRhs_word64_bin_inv (wop := .land) rfl rfl hev
          have hsem : Prim.sem .natLand [na, nb] = some (IxCC.Src.PrimResult.nat (na &&& nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some, hsem]
          rfl
        · exact hev
      · exact hev
    | natLor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · exact hev
      · unfold foldWord64Rhs at hev; dsimp only at hev
        split at hev
        · obtain ⟨na, nb, _, _, ha, hb, rfl⟩ := evalRhs_word64_bin_inv (wop := .lor) rfl rfl hev
          have hsem : Prim.sem .natLor [na, nb] = some (IxCC.Src.PrimResult.nat (na ||| nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some, hsem]
          rfl
        · exact hev
      · exact hev
    | natXor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · exact hev
      · unfold foldWord64Rhs at hev; dsimp only at hev
        split at hev
        · obtain ⟨na, nb, _, _, ha, hb, rfl⟩ := evalRhs_word64_bin_inv (wop := .xor) rfl rfl hev
          have hsem : Prim.sem .natXor [na, nb] = some (IxCC.Src.PrimResult.nat (na ^^^ nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some, hsem]
          rfl
        · exact hev
      · exact hev
    | natPow =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · simp only [foldWord64Rhs] at hev; exact hev
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs at hev; dsimp only at hev
                split at hev
                · simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption,
                    IxCC.Sem.Result.ok.injEq] at hev
                  subst hev
                  have hsem : Prim.sem .natPow [na, nb] =
                      some (IxCC.Src.PrimResult.nat (na ^ nb)) := rfl
                  simp only [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs,
                    Option.map_some, hsem]
                · exact hev
              | str _ => exact hev
            | var _ | erased => exact hev
          | str _ => exact hev
        | var _ | erased => exact hev
      · simp only [foldWord64Rhs] at hev; exact hev
    | natShl =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact hev
      · simp only [foldWord64Rhs] at hev; exact hev
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs at hev; dsimp only at hev
                split at hev
                · simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption,
                    IxCC.Sem.Result.ok.injEq] at hev
                  subst hev
                  have hsem : Prim.sem .natShl [na, nb] =
                      some (IxCC.Src.PrimResult.nat (Nat.shiftLeft na nb)) := by
                    show some (IxCC.Src.PrimResult.nat (na * 2 ^ nb)) =
                      some (IxCC.Src.PrimResult.nat (na <<< nb))
                    rw [Nat.shiftLeft_eq]
                  simp only [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs,
                    Option.map_some, hsem]
                · exact hev
              | str _ => exact hev
            | var _ | erased => exact hev
          | str _ => exact hev
        | var _ | erased => exact hev
      · simp only [foldWord64Rhs] at hev; exact hev
    | _ => exact hev

private theorem rhsReadsVar_foldWord64Rhs (fsh : FunShapes) (y z : Var) (r : Rhs)
    (h : rhsReadsVar z r = false) :
    rhsReadsVar z (foldWord64Rhs fsh y r) = false := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact h
  | prim op as =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => exact h
      | w64 =>
        cases wop with
        | toNat =>
          rcases as with _ | ⟨a, _ | _⟩
          · exact h
          · unfold foldWord64Rhs; dsimp only
            split
            · simp only [rhsReadsVar, List.any_cons, List.any_nil, Bool.or_false] at h ⊢; exact h
            · exact h
          · exact h
        | _ => exact h
    | natMod =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact h
      · exact h
      · cases b with
        | lit lb =>
          cases lb with
          | nat m =>
            unfold foldWord64Rhs; dsimp only
            split
            · simp only [rhsReadsVar, List.any_cons, List.any_nil, argReadsVar, Bool.or_false] at h ⊢; exact h
            · split
              · simp only [rhsReadsVar, List.any_cons, List.any_nil, argReadsVar, Bool.or_false] at h ⊢; exact h
              · exact h
          | str _ => exact h
        | var _ | erased => exact h
      · simp only [foldWord64Rhs]; exact h
    | natLand | natLor | natXor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact h
      · exact h
      · unfold foldWord64Rhs; dsimp only; split <;> exact h
      · exact h
    | natPow | natShl =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact h
      · simp only [foldWord64Rhs]; exact h
      · cases a with
        | lit la =>
          cases la with
          | nat _ =>
            cases b with
            | lit lb =>
              cases lb with
              | nat _ =>
                unfold foldWord64Rhs; dsimp only
                split
                · rfl
                · exact h
              | str _ => exact h
            | var _ | erased => exact h
          | str _ => exact h
        | var _ | erased => exact h
      · simp only [foldWord64Rhs]; exact h
    | _ => exact h

private theorem foldWord64SubArgs?_reads {fsh : FunShapes} {c1 c2 a : Arg} {kLit : Nat} {z : Var}
    (hStep : foldWord64SubArgs? fsh c1 c2 = some (a, kLit))
    (h1 : argReadsVar z c1 = false) (h2 : argReadsVar z c2 = false) :
    argReadsVar z a = false := by
  cases c1 with
  | lit lc1 =>
    cases lc1 with
    | nat c =>
      cases c2 with
      | lit lc2 =>
        cases lc2 with
        | nat c' =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · cases hStep; exact h2
          · split at hStep
            · cases hStep; rfl
            · cases hStep
        | str _ =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · cases hStep; exact h2
          · cases hStep
      | var _ | erased =>
        simp only [foldWord64SubArgs?] at hStep
        split at hStep
        · cases hStep; exact h2
        · cases hStep
    | str _ =>
      cases c2 with
      | lit lc2 =>
        cases lc2 with
        | nat _ =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · cases hStep; exact h1
          · cases hStep
        | str _ => simp [foldWord64SubArgs?] at hStep
      | var _ | erased => simp [foldWord64SubArgs?] at hStep
  | var _ | erased =>
    cases c2 with
    | lit lc2 =>
      cases lc2 with
      | nat _ =>
        simp only [foldWord64SubArgs?] at hStep
        split at hStep
        · cases hStep; exact h1
        · cases hStep
      | str _ => simp [foldWord64SubArgs?] at hStep
    | var _ | erased => simp [foldWord64SubArgs?] at hStep

private theorem foldWord64SubArgs?_arith {fsh : FunShapes} {c1 c2 a : Arg} {kLit : Nat}
    (hStep : foldWord64SubArgs? fsh c1 c2 = some (a, kLit)) :
    ∃ c : Nat, c < 2 ^ 64 ∧ kLit < 2 ^ 64 ∧ 2 ^ 64 - kLit = c ∧
      ((c1 = .lit (.nat c) ∧ c2 = a) ∨ (c1 = a ∧ c2 = .lit (.nat c))) := by
  cases c1 with
  | lit lc1 =>
    cases lc1 with
    | nat c =>
      cases c2 with
      | lit lc2 =>
        cases lc2 with
        | nat c' =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · next hc =>
            cases hStep
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨c, hc.1.2, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
          · split at hStep
            · next hc' =>
              cases hStep
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
              exact ⟨c', hc'.1.2, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
            · cases hStep
        | str _ =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · next hc =>
            cases hStep
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨c, hc.1.2, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
          · cases hStep
      | var _ | erased =>
        simp only [foldWord64SubArgs?] at hStep
        split at hStep
        · next hc =>
          cases hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨c, hc.1.2, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
        · cases hStep
    | str _ =>
      cases c2 with
      | lit lc2 =>
        cases lc2 with
        | nat c =>
          simp only [foldWord64SubArgs?] at hStep
          split at hStep
          · next hc =>
            cases hStep
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨c, hc.1.2, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
          · cases hStep
        | str _ => simp [foldWord64SubArgs?] at hStep
      | var _ | erased => simp [foldWord64SubArgs?] at hStep
  | var _ | erased =>
    cases c2 with
    | lit lc2 =>
      cases lc2 with
      | nat c =>
        simp only [foldWord64SubArgs?] at hStep
        split at hStep
        · next hc =>
          cases hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨c, hc.1.2, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
        · cases hStep
      | str _ => simp [foldWord64SubArgs?] at hStep
    | var _ | erased => simp [foldWord64SubArgs?] at hStep

private theorem foldWord64VarSubStep?_arith {fsh : FunShapes} {w m1 u y u' m2 : Nat}
    {b c1 c2 a : Arg} {k' : Code}
    (hStep : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a) :
    m1 = 2 ^ 64 ∧ m2 = 2 ^ 64 ∧ u' = u ∧ w ≠ u ∧ w ≠ y ∧ u ≠ y ∧
    codeReadsVar w k' = false ∧ codeReadsVar u k' = false ∧
    argReadsVar w a = false ∧
    ((c1 = .var w ∧ c2 = a) ∨ (c2 = .var w ∧ c1 = a)) := by
  unfold foldWord64VarSubStep? at hStep
  split at hStep
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hwu⟩, hwy⟩, huy⟩, hNoW⟩, hNoU⟩, _⟩, _⟩ := hc
    split at hStep
    · next h1 =>
      cases hStep
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      exact ⟨rfl, rfl, rfl, hwu, hwy, huy, hNoW, hNoU, h1.1.2, Or.inl ⟨h1.1.1, rfl⟩⟩
    · split at hStep
      · next h2 =>
        cases hStep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        exact ⟨rfl, rfl, rfl, hwu, hwy, huy, hNoW, hNoU, h2.1.2, Or.inr ⟨h2.1.1, rfl⟩⟩
      · cases hStep
  · cases hStep

/-- Inductive view of `GuessLower.foldWord64Code` exposing the exact input/output shape
for every arm without nested `split` mismatches. -/
private inductive FoldWord64CodeView (fsh : FunShapes) : Code → Code → Prop
  | varSubMod (w m1 : Nat) (b : Arg) (u : Var) (c1 c2 : Arg) (y u' m2 : Nat) (k' : Code) (a : Arg) :
      foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a →
      FoldWord64CodeView fsh
        (.bind w (.prim .natSub [.lit (.nat m1), b])
          (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m2)]) k')))
        (.bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k'))
  | varSubOfNat (w m1 : Nat) (b : Arg) (u : Var) (c1 c2 : Arg) (y u' : Nat) (k' : Code) (a : Arg) :
      foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' (2 ^ 64) k' = some a →
      FoldWord64CodeView fsh
        (.bind w (.prim .natSub [.lit (.nat m1), b])
          (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim (.word .w64 .ofNat) [.var u']) k')))
        (.bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k'))
  | constSub (u : Var) (c1 c2 : Arg) (y u' m : Nat) (k' : Code) (a : Arg) (kLit : Nat) :
      foldWord64SubStep? fsh u c1 c2 y u' m k' = some (a, kLit) →
      FoldWord64CodeView fsh
        (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k'))
        (.bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) (foldWord64Code fsh k'))
  | constSubNone (u : Var) (c1 c2 : Arg) (y u' m : Nat) (k' : Code) :
      FoldWord64CodeView fsh
        (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k'))
        (.bind u (.prim .natAdd [c1, c2])
          (.bind y (foldWord64Rhs fsh y (.prim .natMod [.var u', .lit (.nat m)]))
            (foldWord64Code fsh k')))
  | bind (y : Var) (r : Rhs) (k : Code) :
      FoldWord64CodeView fsh (.bind y r k) (.bind y (foldWord64Rhs fsh y r) (foldWord64Code fsh k))
  | jp (j : JoinId) (ps : List Var) (isRec : Bool) (b k : Code) :
      FoldWord64CodeView fsh (.jp j ps isRec b k) (.jp j ps isRec (foldWord64Code fsh b) (foldWord64Code fsh k))
  | case (x : Var) (alts : List Alt) (d : Option Code) :
      FoldWord64CodeView fsh (.case x alts d) (.case x (foldWord64Alts fsh alts) (foldWord64Opt fsh d))
  | jmp (j : JoinId) (as : List Arg) :
      FoldWord64CodeView fsh (.jmp j as) (.jmp j as)
  | ret (a : Arg) :
      FoldWord64CodeView fsh (.ret a) (.ret a)
  | tcall (g : FunId) (as : List Arg) :
      FoldWord64CodeView fsh (.tcall g as) (.tcall g as)
  | trap :
      FoldWord64CodeView fsh .trap .trap

private theorem foldWord64Code_view (fsh : FunShapes) (c : Code) :
    FoldWord64CodeView fsh c (foldWord64Code fsh c) := by
  rw [foldWord64Code.eq_def]
  split
  · next w m1 b u c1 c2 y u' m2 k' =>
    cases h : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' with
    | some a => exact .varSubMod w m1 b u c1 c2 y u' m2 k' a h
    | none => exact .bind w _ _
  · next w m1 b u c1 c2 y u' k' =>
    cases h : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' (2 ^ 64) k' with
    | some a => exact .varSubOfNat w m1 b u c1 c2 y u' k' a h
    | none => exact .bind w _ _
  · next u c1 c2 y u' m k' =>
    cases h : foldWord64SubStep? fsh u c1 c2 y u' m k' with
    | some ak => exact .constSub u c1 c2 y u' m k' ak.1 ak.2 h
    | none => exact .constSubNone u c1 c2 y u' m k'
  · next y r k _ _ _ => exact .bind y r k
  · next j ps isRec b k => exact .jp j ps isRec b k
  · next x alts d => exact .case x alts d
  · next _ _ _ hBind hJp hCase =>
    cases c with
    | jmp j as => exact .jmp j as
    | ret a => exact .ret a
    | tcall g as => exact .tcall g as
    | trap => exact .trap
    | bind y r k => exact absurd rfl (hBind y r k)
    | jp j ps isRec b k => exact absurd rfl (hJp j ps isRec b k)
    | case x alts d => exact absurd rfl (hCase x alts d)

private theorem readsVar_foldWord64_aux (fsh : FunShapes) (z : Var) :
    ∀ (n : Nat),
      (∀ c : Code, c.size ≤ n → codeReadsVar z c = false →
        codeReadsVar z (foldWord64Code fsh c) = false) ∧
      (∀ alts : List Alt, Code.altsSize alts + 1 ≤ n → altsReadsVar z alts = false →
        altsReadsVar z (foldWord64Alts fsh alts) = false) ∧
      (∀ d : Option Code, Code.optSize d + 1 ≤ n → optReadsVar z d = false →
        optReadsVar z (foldWord64Opt fsh d) = false)
  | 0 => ⟨fun c hle _ => by have := Code.size_pos c; omega,
          fun _ hle _ => by omega, fun _ hle _ => by omega⟩
  | n + 1 =>
    let ⟨ihC, ihA, ihO⟩ := readsVar_foldWord64_aux fsh z n
    ⟨fun c hle h => by
      have hV := foldWord64Code_view fsh c
      generalize hc' : foldWord64Code fsh c = c' at hV ⊢
      clear hc'
      cases hV with
      | varSubMod w m1 b u c1 c2 y u' m2 k' a hstep =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hOrd⟩ := foldWord64VarSubStep?_arith hstep
        simp only [codeReadsVar, rhsReadsVar, List.any_cons, List.any_nil, argReadsVar,
          Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
        refine ⟨⟨?_, h.1⟩, ihC k' (by simp only [Code.size] at hle; omega) h.2.2.2⟩
        rcases hOrd with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact h.2.1.2
        · exact h.2.1.1
      | varSubOfNat w m1 b u c1 c2 y u' k' a hstep =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hOrd⟩ := foldWord64VarSubStep?_arith hstep
        simp only [codeReadsVar, rhsReadsVar, List.any_cons, List.any_nil, argReadsVar,
          Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
        refine ⟨⟨?_, h.1⟩, ihC k' (by simp only [Code.size] at hle; omega) h.2.2.2⟩
        rcases hOrd with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact h.2.1.2
        · exact h.2.1.1
      | constSub u c1 c2 y u' m k' a kLit hstep =>
        unfold foldWord64SubStep? at hstep
        split at hstep
        · simp only [codeReadsVar, rhsReadsVar, List.any_cons, List.any_nil, argReadsVar,
            Bool.or_false, Bool.or_eq_false_iff] at h ⊢
          exact ⟨foldWord64SubArgs?_reads hstep h.1.1 h.1.2,
            ihC k' (by simp only [Code.size] at hle; omega) h.2.2⟩
        · cases hstep
      | constSubNone u c1 c2 y u' m k' =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨h.1, rhsReadsVar_foldWord64Rhs fsh y z _ h.2.1,
          ihC k' (by simp only [Code.size] at hle; omega) h.2.2⟩
      | bind y r k =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨rhsReadsVar_foldWord64Rhs fsh y z r h.1,
          ihC k (by simp only [Code.size] at hle; omega) h.2⟩
      | jp j ps isRec b k =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨ihC b (by simp only [Code.size] at hle; omega) h.1,
          ihC k (by simp only [Code.size] at hle; omega) h.2⟩
      | case x alts d =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨⟨h.1.1, ihA alts (by simp only [Code.size] at hle; omega) h.1.2⟩,
          ihO d (by simp only [Code.size] at hle; omega) h.2⟩
      | jmp _ _ | ret _ | tcall _ _ | trap => exact h,
     fun alts hle h => by
      cases alts with
      | nil => rw [foldWord64Alts.eq_def]; rfl
      | cons alt rest =>
        cases alt with
        | mk k b =>
          rw [foldWord64Alts.eq_def]
          simp only [altsReadsVar, Bool.or_eq_false_iff] at h ⊢
          exact ⟨ihC b (by simp only [Code.altsSize] at hle; omega) h.1,
            ihA rest (by have := Code.size_pos b; simp only [Code.altsSize] at hle; omega) h.2⟩,
     fun d hle h => by
      cases d with
      | none => rw [foldWord64Opt.eq_def]; rfl
      | some c =>
        rw [foldWord64Opt.eq_def]
        simp only [optReadsVar] at h ⊢
        exact ihC c (by simp only [Code.optSize] at hle; omega) h⟩

private theorem codeReadsVar_foldWord64Code (fsh : FunShapes) (z : Var)
    (c : Code) (h : codeReadsVar z c = false) :
    codeReadsVar z (foldWord64Code fsh c) = false :=
  (readsVar_foldWord64_aux fsh z c.size).1 c (Nat.le_refl _) h

private theorem foldWord64_backward_aux
    {P : Program} {cert : ShapeCert}
    (hchecked : Checked P cert)
    (hstrict : word64StrictProgramOk P cert = true) :
    ∀ (k : Nat),
      (∀ (f : FunId) (vs : List Fir.Val) (v : Fir.Val),
        ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall (foldWord64 P cert) k f vs = .ok v →
        evalCall P k f vs = .ok v) ∧
      (∀ (n : Nat) (folded : Bool) (fsh fsc : FunShapes)
         (ρ : Env) (J J' : List JEntry) (c c' : Code) (v : Fir.Val),
        c'.size + jweight J' ≤ n →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ →
        JStackRefines P cert arrEnc fsh J →
        CodeOk P cert fsc c →
        (if folded then
          JStackWord64Strict fsh J ∧ word64StrictCodeOk fsh c = true ∧
          c' = foldWord64Code fsh c ∧ JStackRel (foldWord64Code fsh) J J'
        else
          c' = c ∧ J' = J) →
        Fir.eval (foldWord64 P cert) k ρ J' c' = .ok v →
        Fir.eval P k ρ J c = .ok v) ∧
      (∀ (n : Nat) (folded : Bool) (fsh fsc : FunShapes)
         (ρ : Env) (J J' : List JEntry) (key : CtorKey) (alts alts' : List Alt)
         (d d' : Option Code) (v : Fir.Val),
        Code.altsSize alts' + Code.optSize d' + jweight J' + 1 ≤ n →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ →
        JStackRefines P cert arrEnc fsh J →
        (∀ b, Alt.mk key b ∈ alts → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
          EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b) →
        OptOk P cert fsc d →
        (if folded then
          JStackWord64Strict fsh J ∧ word64StrictAltsOk fsh alts = true ∧
          word64StrictOptOk fsh d = true ∧
          alts' = foldWord64Alts fsh alts ∧ d' = foldWord64Opt fsh d ∧
          JStackRel (foldWord64Code fsh) J J'
        else
          alts' = alts ∧ d' = d ∧ J' = J) →
        evalAlts (foldWord64 P cert) k ρ J' key alts' d' = .ok v →
        evalAlts P k ρ J key alts d = .ok v) := by
  set P_w := foldWord64 P cert
  have hK : P_w.known = P.known := rfl
  have hC : P_w.ctors = P.ctors := rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihK =>
    have hCall : ∀ (f : FunId) (vs : List Fir.Val) (v : Fir.Val),
        ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall P_w k f vs = .ok v →
        evalCall P k f vs = .ok v := by
      intro f vs v hvs hcall
      cases k with
      | zero =>
        rw [evalCall.eq_def] at hcall
        cases hf : P_w.fun? f with
        | none => simp [hf] at hcall
        | some fd => simp only [hf] at hcall; split at hcall <;> cases hcall
      | succ k' =>
        rw [evalCall.eq_def] at hcall
        rw [foldWord64_fun?] at hcall
        by_cases hlt : f < P.size
        · simp only [hlt, ↓reduceIte] at hcall
          cases hfun : P.fun? f with
          | none => simp [hfun] at hcall
          | some fd =>
            simp only [hfun, Option.map_some] at hcall
            split at hcall
            · next hlen =>
              obtain ⟨hPOk, hBodyOk⟩ := hchecked.funs f fd hfun
              have hEnv0 : EnvOk cert arrEnc (cert.fn f) (bindAll .leaf (fd.params.map Prod.fst) vs) :=
                Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf (Fir.Proof.Shape.envOk_leaf _ _ _) hPOk hvs
              have hStFd : word64StrictCodeOk (cert.fn f) fd.body = true :=
                List.all_eq_true.mp hstrict (f, fd) ((mem_funList_iff P f fd).mpr ⟨hlt, hfun⟩)
              have hEval := (ihK k' (Nat.lt_succ_self k')).2.1
                ((foldWord64Code (cert.fn f) fd.body).size + jweight []) true
                (cert.fn f) (cert.fn f) _ [] [] fd.body (foldWord64Code (cert.fn f) fd.body) v (Nat.le_refl _)
                (ShapesRefine.refl _) hEnv0 .nil hBodyOk ⟨.nil, hStFd, rfl, .nil⟩ hcall
              rw [evalCall.eq_def, hfun]
              simp only [hlen, ↓reduceIte]
              exact hEval
            · simp at hcall
        · simp only [hlt, ↓reduceIte] at hcall
          cases hfun : P.fun? f with
          | none => simp [hfun] at hcall
          | some fd =>
            simp only [hfun] at hcall
            split at hcall
            · next hlen =>
              obtain ⟨hPOk, hBodyOk⟩ := hchecked.funs f fd hfun
              have hEnv0 : EnvOk cert arrEnc (cert.fn f) (bindAll .leaf (fd.params.map Prod.fst) vs) :=
                Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf (Fir.Proof.Shape.envOk_leaf _ _ _) hPOk hvs
              have hEval := (ihK k' (Nat.lt_succ_self k')).2.1
                (fd.body.size + jweight []) false
                (cert.fn f) (cert.fn f) _ [] [] fd.body fd.body v (Nat.le_refl _)
                (ShapesRefine.refl _) hEnv0 .nil hBodyOk ⟨rfl, rfl⟩ hcall
              rw [evalCall.eq_def, hfun]
              simp only [hlen, ↓reduceIte]
              exact hEval
            · simp at hcall
    refine ⟨hCall, ?_⟩
    have hInner : ∀ (n : Nat),
        (∀ (folded : Bool) (fsh fsc : FunShapes)
           (ρ : Env) (J J' : List JEntry) (c c' : Code) (v : Fir.Val),
          c'.size + jweight J' ≤ n →
          ShapesRefine cert arrEnc fsc fsh →
          EnvOk cert arrEnc fsc ρ →
          JStackRefines P cert arrEnc fsh J →
          CodeOk P cert fsc c →
          (if folded then
            JStackWord64Strict fsh J ∧ word64StrictCodeOk fsh c = true ∧
            c' = foldWord64Code fsh c ∧ JStackRel (foldWord64Code fsh) J J'
          else
            c' = c ∧ J' = J) →
          Fir.eval P_w k ρ J' c' = .ok v →
          Fir.eval P k ρ J c = .ok v) ∧
        (∀ (folded : Bool) (fsh fsc : FunShapes)
           (ρ : Env) (J J' : List JEntry) (key : CtorKey) (alts alts' : List Alt)
           (d d' : Option Code) (v : Fir.Val),
          Code.altsSize alts' + Code.optSize d' + jweight J' + 1 ≤ n →
          ShapesRefine cert arrEnc fsc fsh →
          EnvOk cert arrEnc fsc ρ →
          JStackRefines P cert arrEnc fsh J →
          (∀ b, Alt.mk key b ∈ alts → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
            EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b) →
          OptOk P cert fsc d →
          (if folded then
            JStackWord64Strict fsh J ∧ word64StrictAltsOk fsh alts = true ∧
            word64StrictOptOk fsh d = true ∧
            alts' = foldWord64Alts fsh alts ∧ d' = foldWord64Opt fsh d ∧
            JStackRel (foldWord64Code fsh) J J'
          else
            alts' = alts ∧ d' = d ∧ J' = J) →
          evalAlts P_w k ρ J' key alts' d' = .ok v →
          evalAlts P k ρ J key alts d = .ok v) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ _ _ _ _ _ _ c' _ hle _ _ _ _ _ _ => by have := Code.size_pos c'; omega,
                fun _ _ _ _ _ _ _ _ _ _ _ _ hle _ _ _ _ _ _ _ => by omega⟩
      | succ n ih =>
        constructor
        · intro folded fsh fsc ρ J J' c c' v hle hR hρ hJ hOk hRel hEv
          have hBodyAfter : ∀ (fl : Bool) (ρ1 : Env) (y : Var) (r : Rhs)
              (kBody kBody' : Code) (rv : Fir.Val),
              kBody'.size + jweight J' ≤ n →
              EnvOk cert arrEnc fsc ρ1 →
              CodeOk P cert fsc (.bind y r kBody) →
              evalRhs P ρ1 r = .ok rv →
              (if fl then
                JStackWord64Strict fsh J ∧ word64StrictCodeOk fsh kBody = true ∧
                kBody' = foldWord64Code fsh kBody ∧ JStackRel (foldWord64Code fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P_w k (ρ1.insert y rv) J' kBody' = .ok v →
              Fir.eval P k (ρ1.insert y rv) J kBody = .ok v := by
            intro fl ρ1 y r kBody kBody' rv hle1 hρ1 hOk1 hEvR hSub hEv1
            cases hOk1 with
            | bind hRhsOk hKOk =>
              have hρ' := Fir.Proof.Shape.envOk_insert hρ1
                (Fir.Proof.Shape.rhsSound hchecked.wf hρ1 hRhsOk hEvR)
              exact ih.1 fl fsh fsc (ρ1.insert y rv) J J' kBody kBody' v hle1 hR hρ' hJ hKOk hSub hEv1
            | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hRhsOk halts hd =>
              have hρ' := Fir.Proof.Shape.envOk_insert hρ1
                (Fir.Proof.Shape.rhsSound hchecked.wf hρ1 hRhsOk hEvR)
              have hk' : ∃ alts' d', kBody' = .case y alts' d' ∧
                  (if fl then
                    JStackWord64Strict fsh J ∧ word64StrictAltsOk fsh alts = true ∧
                    word64StrictOptOk fsh d = true ∧
                    alts' = foldWord64Alts fsh alts ∧ d' = foldWord64Opt fsh d ∧
                    JStackRel (foldWord64Code fsh) J J'
                  else
                    alts' = alts ∧ d' = d ∧ J' = J) := by
                cases fl with
                | false =>
                  obtain ⟨rfl, hJeq⟩ := hSub
                  exact ⟨alts, d, rfl, rfl, rfl, hJeq⟩
                | true =>
                  obtain ⟨hJS, hSt, rfl, hJR⟩ := hSub
                  simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
                  exact ⟨_, _, by simp only [foldWord64Code], hJS, hSt.1, hSt.2, rfl, rfl, hJR⟩
              obtain ⟨alts', d', rfl, hRel'⟩ := hk'
              rw [Fir.eval.eq_def] at hEv1 ⊢
              dsimp only at hEv1 ⊢
              simp only [IxCC.Src.NatMap.get?_insert_self, hK] at hEv1 ⊢
              cases hct : rv.asCtor P.known with
              | none => simp [hct] at hEv1
              | some kf =>
                simp only [hct] at hEv1 ⊢
                exact ih.2 fl fsh fsc (ρ1.insert y rv) J J' kf.1 alts alts' d d' v
                  (by simp only [Code.size] at hle1; omega) hR hρ' hJ
                  (fun _ hmem => caseNatBound_arm_refines hR hρ' hfact hne hboolNe hEvR hct halts hmem)
                  hd hRel' hEv1
          have hCallBind : ∀ (x : Var) (g : FunId) (as : List Arg) (kBody kBody' : Code),
              c = .bind x (.call g as) kBody →
              c' = .bind x (.call g as) kBody' →
              (if folded then
                JStackWord64Strict fsh J ∧ word64StrictCodeOk fsh kBody = true ∧
                kBody' = foldWord64Code fsh kBody ∧ JStackRel (foldWord64Code fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P k ρ J c = .ok v := by
            intro x g as kBody kBody' hc hc' hSub
            subst hc hc'
            cases hOk with
            | bind hRhsOk hKOk =>
              rw [Fir.eval.eq_def] at hEv ⊢
              dsimp only at hEv ⊢
              cases hArgs : evalArgs ρ as with
              | none => simp [hArgs] at hEv
              | some vsArgs =>
                simp only [hArgs] at hEv ⊢
                cases hCalW : evalCall P_w k g vsArgs with
                | ok rv =>
                  simp only [hCalW] at hEv
                  obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hRhsOk
                  have hValsArgs := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                  have hCalOrig := hCall g vsArgs rv hValsArgs hCalW
                  rw [hCalOrig]
                  have hRvOk : ValOk cert arrEnc (fsc.var x) rv :=
                    hRetImp rv (callSound_checked hchecked hValsArgs hCalOrig)
                  exact ih.1 folded fsh fsc (ρ.insert x rv) J J' kBody kBody' v
                    (by simp only [Code.size] at hle; omega)
                    hR (Fir.Proof.Shape.envOk_insert hρ hRvOk) hJ hKOk hSub hEv
                | timeout | resource _ | trap | stuck => simp [hCalW] at hEv
          have hPlainBind : ∀ (x : Var) (r r' : Rhs) (kBody kBody' : Code),
              (∀ g as, r ≠ .call g as) →
              (∀ g as, r' ≠ .call g as) →
              c = .bind x r kBody →
              c' = .bind x r' kBody' →
              (∀ rv, evalRhs P_w ρ r' = .ok rv → evalRhs P ρ r = .ok rv) →
              (if folded then
                JStackWord64Strict fsh J ∧ word64StrictCodeOk fsh kBody = true ∧
                kBody' = foldWord64Code fsh kBody ∧ JStackRel (foldWord64Code fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P k ρ J c = .ok v := by
            intro x r r' kBody kBody' hnr hnr' hc hc' hRhsImp hSub
            subst hc hc'
            rw [eval_bind_nonCall hnr'] at hEv
            rw [eval_bind_nonCall hnr]
            cases hEvR' : evalRhs P_w ρ r' with
            | ok rv =>
              rw [hEvR'] at hEv
              simp only [IxCC.Sem.Result.bind_ok] at hEv
              have hEvR := hRhsImp rv hEvR'
              rw [hEvR, IxCC.Sem.Result.bind_ok]
              exact hBodyAfter folded ρ x r kBody kBody' rv
                (by simp only [Code.size] at hle; omega) hρ hOk hEvR hSub hEv
            | timeout | resource _ | trap | stuck =>
              rw [hEvR'] at hEv; simp [IxCC.Sem.Result.bind] at hEv
          have hVarSubBack : ∀ (w m1 u y u' m2 : Nat) (b c1 c2 a : Arg) (k' : Code) (r3 : Rhs),
              c = .bind w (.prim .natSub [.lit (.nat m1), b])
                    (.bind u (.prim .natAdd [c1, c2]) (.bind y r3 k')) →
              (r3 = .prim .natMod [.var u', .lit (.nat m2)] ∨
                (r3 = .prim (.word .w64 .ofNat) [.var u'] ∧ m2 = 2 ^ 64)) →
              c' = .bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k') →
              foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a →
              folded = true →
              JStackWord64Strict fsh J →
              word64StrictCodeOk fsh k' = true →
              JStackRel (foldWord64Code fsh) J J' →
              Fir.eval P k ρ J c = .ok v := by
            intro w m1 u y u' m2 b c1 c2 a k' r3 hc hr3 hc' hstep hfol hJS hStK' hJR
            subst hc hc' hfol
            cases hOk with
            | bind hWOk hK1 =>
              cases hK1 with
              | bind hUOk hK2 =>
                cases hK2 with
                | caseNatBound hfact =>
                  exfalso
                  rcases hr3 with h | ⟨h, _⟩ <;> cases h <;> simp [Fir.Shape.natBoundOfPrim] at hfact
                | bind hYOk hK'Ok =>
                  obtain ⟨rfl, rfl, huEq, hwu, hwy, huy, hNoW, hNoU, hNoA, hOrd⟩ :=
                    foldWord64VarSubStep?_arith hstep
                  subst u'
                  rw [Fir.eval_bind_prim] at hEv
                  cases hSubEv : evalRhs P_w ρ (.prim (.word .w64 .sub) [a, b]) with
                  | ok rvy =>
                    rw [hSubEv, IxCC.Sem.Result.bind_ok] at hEv
                    obtain ⟨na, nb, hna, hnb, haEval, hbEval, rfl⟩ := w64_sub_ok_inv hSubEv
                    have hSub264 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) =
                        .ok (.lit (.nat (2 ^ 64 - nb))) := by
                      have hlit64 : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                      have hsem : Prim.sem .natSub [2 ^ 64, nb] = some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb)) := rfl
                      simp only [evalRhs, evalArgs, hlit64, hbEval, primResult, Fir.natArgs,
                        Option.map_some, hsem]
                    set ρ₁ : Env := ρ.insert w (.lit (.nat (2 ^ 64 - nb)))
                    have hρ₁ := Fir.Proof.Shape.envOk_insert hρ (Fir.Proof.Shape.rhsSound hchecked.wf hρ hWOk hSub264)
                    have haEval₁ : a.eval ρ₁ = some (.lit (.nat na)) := by
                      rw [arg_eval_congr (ρ₂ := ρ) (x := w) (fun z hne => IxCC.Src.NatMap.get?_insert_ne _ _ hne) hNoA]
                      exact haEval
                    have hwEval₁ : (Arg.var w).eval ρ₁ = some (.lit (.nat (2 ^ 64 - nb))) := by
                      simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
                    have hAddEv : evalRhs P ρ₁ (.prim .natAdd [c1, c2]) =
                        .ok (.lit (.nat (2 ^ 64 - nb + na))) := by
                      rcases hOrd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · have hsem : Prim.sem .natAdd [2 ^ 64 - nb, na] =
                            some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := rfl
                        simp only [evalRhs, evalArgs, hwEval₁, haEval₁, primResult, Fir.natArgs,
                          Option.map_some, hsem]
                      · have hsem : Prim.sem .natAdd [na, 2 ^ 64 - nb] =
                            some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := by
                          show some (IxCC.Src.PrimResult.nat (na + (2 ^ 64 - nb))) =
                            some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na))
                          rw [Nat.add_comm]
                        simp only [evalRhs, evalArgs, hwEval₁, haEval₁, primResult, Fir.natArgs,
                          Option.map_some, hsem]
                    set ρ₂ : Env := ρ₁.insert u (.lit (.nat (2 ^ 64 - nb + na)))
                    have hρ₂ := Fir.Proof.Shape.envOk_insert hρ₁ (Fir.Proof.Shape.rhsSound hchecked.wf hρ₁ hUOk hAddEv)
                    have huEval₂ : (Arg.var u).eval ρ₂ = some (.lit (.nat (2 ^ 64 - nb + na))) := by
                      simp [Arg.eval, ρ₂, IxCC.Src.NatMap.get?_insert_self]
                    have hR3Ev : evalRhs P ρ₂ r3 = .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
                      rcases hr3 with rfl | ⟨rfl, _⟩
                      · have hlit64 : (Arg.lit (.nat (2 ^ 64))).eval ρ₂ = some (.lit (.nat (2 ^ 64))) := rfl
                        have hsem : Prim.sem .natMod [2 ^ 64 - nb + na, 2 ^ 64] =
                            some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
                        simp only [evalRhs, evalArgs, huEval₂, hlit64, primResult, Fir.natArgs,
                          Option.map_some, hsem]
                      · have hsem : Prim.sem (.word .w64 .ofNat) [2 ^ 64 - nb + na] =
                            some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
                        simp only [evalRhs, evalArgs, huEval₂, primResult, Fir.natArgs,
                          Option.map_some, hsem]
                    set ρ₃ : Env := ρ₂.insert y (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64)))
                    have hρ₃ := Fir.Proof.Shape.envOk_insert hρ₂ (Fir.Proof.Shape.rhsSound hchecked.wf hρ₂ hYOk hR3Ev)
                    have hEvCongr : Fir.eval P_w k ρ₃ J' (foldWord64Code fsh k') = .ok v := by
                      have h1 : Fir.eval P_w k ρ₃ J' (foldWord64Code fsh k') =
                          Fir.eval P_w k (ρ₁.insert y (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64)))) J' (foldWord64Code fsh k') := by
                        apply GuessLowerProof.eval_congr_unused (x := u)
                        · intro z hzu
                          by_cases hzy : z = y
                          · subst hzy; simp [ρ₃, IxCC.Src.NatMap.get?_insert_self]
                          · simp only [ρ₃, ρ₂, IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzu]
                        · exact codeReadsVar_foldWord64Code fsh u k' hNoU
                      rw [h1, ← hEv]
                      apply GuessLowerProof.eval_congr_unused (x := w)
                      · intro z hzw
                        by_cases hzy : z = y
                        · subst hzy; simp [IxCC.Src.NatMap.get?_insert_self]
                        · simp only [ρ₁, IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                            IxCC.Src.NatMap.get?_insert_ne _ _ hzw]
                      · exact codeReadsVar_foldWord64Code fsh w k' hNoW
                    have hOrigK' := ih.1 true fsh fsc ρ₃ J J' k' (foldWord64Code fsh k') v
                      (by simp only [Code.size] at hle; omega) hR hρ₃ hJ hK'Ok ⟨hJS, hStK', rfl, hJR⟩ hEvCongr
                    rw [Fir.eval_bind_prim, hSub264, IxCC.Sem.Result.bind_ok]
                    rw [Fir.eval_bind_prim, hAddEv, IxCC.Sem.Result.bind_ok]
                    have hnr3 : ∀ g as, r3 ≠ .call g as := by
                      rcases hr3 with rfl | ⟨rfl, _⟩ <;> intro _ _ h <;> cases h
                    rw [eval_bind_nonCall hnr3, hR3Ev, IxCC.Sem.Result.bind_ok]
                    exact hOrigK'
                  | timeout | resource _ | trap | stuck =>
                    rw [hSubEv] at hEv; simp [IxCC.Sem.Result.bind] at hEv
          cases folded with
          | false =>
            obtain ⟨hEqC, hEqJ⟩ := hRel
            subst c'; subst J'
            cases c with
            | bind x r kBody =>
              cases r with
              | call g as => exact hCallBind x g as kBody kBody rfl rfl ⟨rfl, rfl⟩
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                exact hPlainBind x _ _ kBody kBody (by intro _ _ h; cases h) (by intro _ _ h; cases h)
                  rfl rfl (fun _ he => by rwa [evalRhs_same_meta hK hC] at he) ⟨rfl, rfl⟩
            | jp j ps isRec b kBody =>
              cases hOk with
              | jp hPOk hBOk hKOk =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                refine ih.1 false fsh fsc ρ _ _ kBody kBody v ?_ hR hρ (.cons hR hρ hPOk hBOk hJ) hKOk ⟨rfl, rfl⟩ hEv
                simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte, Code.size] at hle ⊢; omega
            | jmp j as =>
              cases hOk with
              | jmp hArgsOk =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                split at hEv
                · next e rest vsArgs hL hArgs =>
                  split at hEv
                  · next hlen =>
                    simp only [hlen, ↓reduceIte]
                    obtain ⟨fsE, hRE, heId, heEnv, heP, heB, hRestOk⟩ := JStackRefines.lookupJ hJ hL
                    have hValsArgs : ValsOk cert arrEnc (fsE.join j) vsArgs := by
                      rw [hRE.join j, ← hR.join j]; exact Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                    have hEnvBody := Fir.Proof.Shape.envOk_bindAll _ _ _ _ heEnv heP hValsArgs
                    have hAfterOk := jStackRefines_after hRE heEnv (heId.symm ▸ heP) heB hRestOk
                    split at hEv
                    · next hch =>
                      simp only [hch]
                      cases k with
                      | zero => simp at hEv
                      | succ k' =>
                        exact (ihK k' (Nat.lt_succ_self k')).2.1
                          (e.body.size + jweight (e.after rest)) false fsh fsE _ _ _ e.body e.body v
                          (Nat.le_refl _) hRE hEnvBody hAfterOk heB ⟨rfl, rfl⟩ hEv
                    · next hch =>
                      simp only [hch]
                      have hm := Fir.jump_measure hL (by simpa using hch)
                      exact ih.1 false fsh fsE _ _ _ e.body e.body v
                        (by simp only [Code.size] at hle hm; omega) hRE hEnvBody hAfterOk heB ⟨rfl, rfl⟩ hEv
                  · simp at hEv
                · cases hEv
            | case x alts d =>
              cases hOk with
              | case hAOk hDOk =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                cases hx : ρ.get? x with
                | none => simp [hx] at hEv
                | some vx =>
                  simp only [hx, hK] at hEv ⊢
                  cases hct : vx.asCtor P.known with
                  | none => simp [hct] at hEv
                  | some kf =>
                    simp only [hct] at hEv ⊢
                    exact ih.2 false fsh fsc ρ J J kf.1 alts alts d d v
                      (by simp only [Code.size] at hle; omega) hR hρ hJ
                      (fun _ hmem => ⟨fsc, hR, hρ, codeOk_of_altsOk_mem hAOk hmem⟩) hDOk ⟨rfl, rfl, rfl⟩ hEv
            | ret a => rw [Fir.eval.eq_def] at hEv ⊢; exact hEv
            | tcall g as =>
              cases hOk with
              | tcall hArgsOk _ =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                cases hArgs : evalArgs ρ as with
                | none => simp [hArgs] at hEv
                | some vsArgs =>
                  simp only [hArgs] at hEv ⊢
                  exact hCall g vsArgs v (Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs) hEv
            | trap => rw [Fir.eval.eq_def] at hEv; cases hEv
          | true =>
            obtain ⟨hJS, hSt, hEqC, hJR⟩ := hRel
            have hnrFold : ∀ y r, (∀ g as, r ≠ .call g as) → ∀ g as, foldWord64Rhs fsh y r ≠ .call g as := by
              intro y r hnr g as heq
              cases r with
              | call g' as' => exact hnr g' as' rfl
              | arg _ | ctor _ _ | proj _ _ _ => simp [foldWord64Rhs] at heq
              | prim op ab =>
                cases op with
                | word w wop =>
                  cases w with
                  | w8 | w16 | w32 => simp [foldWord64Rhs] at heq
                  | w64 =>
                    cases wop with
                    | toNat =>
                      rcases ab with _ | ⟨a, _ | _⟩
                      · simp [foldWord64Rhs] at heq
                      · unfold foldWord64Rhs at heq; dsimp only at heq; split at heq <;> cases heq
                      · simp [foldWord64Rhs] at heq
                    | _ => simp [foldWord64Rhs] at heq
                | natMod =>
                  rcases ab with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                  · simp [foldWord64Rhs] at heq
                  · simp [foldWord64Rhs] at heq
                  · cases b with
                    | lit lb =>
                      cases lb with
                      | nat m =>
                        unfold foldWord64Rhs at heq; dsimp only at heq
                        split at heq
                        · cases heq
                        · split at heq <;> cases heq
                      | str _ => simp [foldWord64Rhs] at heq
                    | var _ | erased => simp [foldWord64Rhs] at heq
                  · simp [foldWord64Rhs] at heq
                | natLand | natLor | natXor =>
                  rcases ab with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                  · simp [foldWord64Rhs] at heq
                  · simp [foldWord64Rhs] at heq
                  · unfold foldWord64Rhs at heq; dsimp only at heq; split at heq <;> cases heq
                  · simp [foldWord64Rhs] at heq
                | natPow | natShl =>
                  rcases ab with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                  · simp [foldWord64Rhs] at heq
                  · simp [foldWord64Rhs] at heq
                  · cases a with
                    | lit la =>
                      cases la with
                      | nat _ =>
                        cases b with
                        | lit lb =>
                          cases lb with
                          | nat _ =>
                            unfold foldWord64Rhs at heq; dsimp only at heq
                            split at heq <;> cases heq
                          | str _ => simp [foldWord64Rhs] at heq
                        | var _ | erased => simp [foldWord64Rhs] at heq
                      | str _ => simp [foldWord64Rhs] at heq
                    | var _ | erased => simp [foldWord64Rhs] at heq
                  · simp [foldWord64Rhs] at heq
                | _ => simp [foldWord64Rhs] at heq
            have hV : FoldWord64CodeView fsh c c' := hEqC ▸ foldWord64Code_view fsh c
            clear hEqC
            cases hV with
            | varSubMod w m1 b u c1 c2 y u' m2 k' a hstep =>
              simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
              exact hVarSubBack w m1 u y u' m2 b c1 c2 a k' (.prim .natMod [.var u', .lit (.nat m2)])
                rfl (Or.inl rfl) rfl hstep rfl hJS hSt.2.2.2 hJR
            | varSubOfNat w m1 b u c1 c2 y u' k' a hstep =>
              simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
              exact hVarSubBack w m1 u y u' (2 ^ 64) b c1 c2 a k' (.prim (.word .w64 .ofNat) [.var u'])
                rfl (Or.inr ⟨rfl, rfl⟩) rfl hstep rfl hJS hSt.2.2.2 hJR
            | constSub u c1 c2 y u' m k' a kLit hstep =>
              simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
              cases hOk with
              | bind hUOk hK1 =>
                cases hK1 with
                | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
                | bind hYOk hK'Ok =>
                  unfold foldWord64SubStep? at hstep
                  split at hstep
                  · next hc =>
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
                    obtain ⟨⟨⟨⟨rfl, huEq⟩, huy⟩, hNoU⟩, _⟩ := hc
                    subst u'
                    obtain ⟨cConst, hcLt, hkLitLt, hck, hPair⟩ := foldWord64SubArgs?_arith hstep
                    rw [Fir.eval_bind_prim] at hEv
                    cases hSubEv : evalRhs P_w ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) with
                    | ok rvy =>
                      rw [hSubEv, IxCC.Sem.Result.bind_ok] at hEv
                      obtain ⟨na, nb, hna, _, haEval, hbEval, rfl⟩ := w64_sub_ok_inv hSubEv
                      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hbEval
                      subst hbEval
                      rw [hck] at hEv
                      have hAddEv : evalRhs P ρ (.prim .natAdd [c1, c2]) =
                          .ok (.lit (.nat (cConst + na))) := by
                        have hlitC : (Arg.lit (.nat cConst)).eval ρ = some (.lit (.nat cConst)) := rfl
                        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · have hsem : Prim.sem .natAdd [cConst, na] =
                              some (IxCC.Src.PrimResult.nat (cConst + na)) := rfl
                          simp only [evalRhs, evalArgs, hlitC, haEval, primResult, Fir.natArgs,
                            Option.map_some, hsem]
                        · have hsem : Prim.sem .natAdd [na, cConst] =
                              some (IxCC.Src.PrimResult.nat (cConst + na)) := by
                            show some (IxCC.Src.PrimResult.nat (na + cConst)) =
                              some (IxCC.Src.PrimResult.nat (cConst + na))
                            rw [Nat.add_comm]
                          simp only [evalRhs, evalArgs, hlitC, haEval, primResult, Fir.natArgs,
                            Option.map_some, hsem]
                      set ρ₁ : Env := ρ.insert u (.lit (.nat (cConst + na)))
                      have hρ₁ := Fir.Proof.Shape.envOk_insert hρ (Fir.Proof.Shape.rhsSound hchecked.wf hρ hUOk hAddEv)
                      have huEval₁ : (Arg.var u).eval ρ₁ = some (.lit (.nat (cConst + na))) := by
                        simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
                      have hModEv : evalRhs P ρ₁ (.prim .natMod [.var u, .lit (.nat (2 ^ 64))]) =
                          .ok (.lit (.nat ((cConst + na) % 2 ^ 64))) := by
                        have hlit64 : (Arg.lit (.nat (2 ^ 64))).eval ρ₁ = some (.lit (.nat (2 ^ 64))) := rfl
                        have hsem : Prim.sem .natMod [cConst + na, 2 ^ 64] =
                            some (IxCC.Src.PrimResult.nat ((cConst + na) % 2 ^ 64)) := rfl
                        simp only [evalRhs, evalArgs, huEval₁, hlit64, primResult, Fir.natArgs,
                          Option.map_some, hsem]
                      set ρ₂ : Env := ρ₁.insert y (.lit (.nat ((cConst + na) % 2 ^ 64)))
                      have hρ₂ := Fir.Proof.Shape.envOk_insert hρ₁ (Fir.Proof.Shape.rhsSound hchecked.wf hρ₁ hYOk hModEv)
                      have hEvCongr : Fir.eval P_w k ρ₂ J' (foldWord64Code fsh k') = .ok v := by
                        rw [← hEv]
                        apply GuessLowerProof.eval_congr_unused (x := u)
                        · intro z hzu
                          by_cases hzy : z = y
                          · subst hzy; simp [ρ₂, IxCC.Src.NatMap.get?_insert_self]
                          · simp only [ρ₂, ρ₁, IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzu]
                        · exact codeReadsVar_foldWord64Code fsh u k' hNoU
                      have hOrigK' := ih.1 true fsh fsc ρ₂ J J' k' (foldWord64Code fsh k') v
                        (by simp only [Code.size] at hle; omega) hR hρ₂ hJ hK'Ok ⟨hJS, hSt.2.2, rfl, hJR⟩ hEvCongr
                      rw [Fir.eval_bind_prim, hAddEv, IxCC.Sem.Result.bind_ok]
                      rw [Fir.eval_bind_prim, hModEv, IxCC.Sem.Result.bind_ok]
                      exact hOrigK'
                    | timeout | resource _ | trap | stuck =>
                      rw [hSubEv] at hEv; simp [IxCC.Sem.Result.bind] at hEv
                  · cases hstep
            | constSubNone u c1 c2 y u' m k' =>
              simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
              cases hOk with
              | bind hUOk hK1 =>
                cases hK1 with
                | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
                | bind hYOk hK'Ok =>
                  rw [Fir.eval_bind_prim, evalRhs_same_meta hK hC] at hEv
                  rw [Fir.eval_bind_prim]
                  cases hAddEv : evalRhs P ρ (.prim .natAdd [c1, c2]) with
                  | ok rvu =>
                    rw [hAddEv] at hEv
                    simp only [IxCC.Sem.Result.bind_ok] at hEv ⊢
                    set ρ₁ : Env := ρ.insert u rvu
                    have hρ₁ := Fir.Proof.Shape.envOk_insert hρ (Fir.Proof.Shape.rhsSound hchecked.wf hρ hUOk hAddEv)
                    rw [eval_bind_nonCall (hnrFold y _ (by intro _ _ h; cases h))] at hEv
                    rw [Fir.eval_bind_prim]
                    cases hEvY' : evalRhs P_w ρ₁ (foldWord64Rhs fsh y (.prim .natMod [.var u', .lit (.nat m)])) with
                    | ok rvy =>
                      rw [hEvY', IxCC.Sem.Result.bind_ok] at hEv
                      have hEvY := evalRhs_foldWord64Rhs_backward (hR.envOk hρ₁) hSt.2.1
                        (by rwa [evalRhs_same_meta hK hC] at hEvY')
                      rw [hEvY, IxCC.Sem.Result.bind_ok]
                      have hRvyOk := Fir.Proof.Shape.rhsSound hchecked.wf hρ₁ hYOk hEvY
                      exact ih.1 true fsh fsc (ρ₁.insert y rvy) J J' k' (foldWord64Code fsh k') v
                        (by simp only [Code.size] at hle; omega)
                        hR (Fir.Proof.Shape.envOk_insert hρ₁ hRvyOk) hJ hK'Ok ⟨hJS, hSt.2.2, rfl, hJR⟩ hEv
                    | timeout | resource _ | trap | stuck =>
                      rw [hEvY'] at hEv; simp [IxCC.Sem.Result.bind] at hEv
                  | timeout | resource _ | trap | stuck =>
                    rw [hAddEv] at hEv; simp [IxCC.Sem.Result.bind] at hEv
            | bind y r kBody =>
              simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
              cases r with
              | call g as => exact hCallBind y g as kBody (foldWord64Code fsh kBody) rfl rfl ⟨hJS, hSt.2, rfl, hJR⟩
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                exact hPlainBind y _ (foldWord64Rhs fsh y _) kBody (foldWord64Code fsh kBody)
                  (by intro _ _ h; cases h) (hnrFold y _ (by intro _ _ h; cases h)) rfl rfl
                  (fun _ he => evalRhs_foldWord64Rhs_backward (hR.envOk hρ) hSt.1 (by rwa [evalRhs_same_meta hK hC] at he))
                  ⟨hJS, hSt.2, rfl, hJR⟩
            | jp j ps isRec b kBody =>
              cases hOk with
              | jp hPOk hBOk hKOk =>
                simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                refine ih.1 true fsh fsc ρ _ _ kBody (foldWord64Code fsh kBody) v ?_ hR hρ
                  (.cons hR hρ hPOk hBOk hJ) hKOk ⟨.cons hSt.1 hJS, hSt.2, rfl, .cons hJR⟩ hEv
                simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte, Code.size] at hle ⊢; omega
            | case x alts d =>
              cases hOk with
              | case hAOk hDOk =>
                simp only [word64StrictCodeOk, Bool.and_eq_true] at hSt
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                cases hx : ρ.get? x with
                | none => simp [hx] at hEv
                | some vx =>
                  simp only [hx, hK] at hEv ⊢
                  cases hct : vx.asCtor P.known with
                  | none => simp [hct] at hEv
                  | some kf =>
                    simp only [hct] at hEv ⊢
                    exact ih.2 true fsh fsc ρ J J' kf.1 alts (foldWord64Alts fsh alts)
                      d (foldWord64Opt fsh d) v
                      (by simp only [Code.size] at hle; omega) hR hρ hJ
                      (fun _ hmem => ⟨fsc, hR, hρ, codeOk_of_altsOk_mem hAOk hmem⟩) hDOk
                      ⟨hJS, hSt.1, hSt.2, rfl, rfl, hJR⟩ hEv
            | jmp j as =>
              cases hOk with
              | jmp hArgsOk =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                split at hEv
                · next e' rest' vsArgs hL' hArgs =>
                  obtain ⟨e, rest, hL, rfl, hJRrest⟩ := jStackRel_lookupJ hJR hL'
                  split
                  · next e0 rest0 vs0 hL0 hArgs0 =>
                    rw [hL] at hL0; cases hL0
                    rw [hArgs] at hArgs0; cases hArgs0
                    split at hEv
                    · next hlen =>
                      simp only [hlen, ↓reduceIte]
                      obtain ⟨fsE, hRE, heId, heEnv, heP, heB, hRestOk⟩ := JStackRefines.lookupJ hJ hL
                      obtain ⟨heSt, hJSrest⟩ := jStackWord64Strict_lookupJ hJS hL
                      have hValsArgs : ValsOk cert arrEnc (fsE.join j) vsArgs := by
                        rw [hRE.join j, ← hR.join j]; exact Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                      have hEnvBody := Fir.Proof.Shape.envOk_bindAll _ _ _ _ heEnv heP hValsArgs
                      have hAfterOk := jStackRefines_after hRE heEnv (heId.symm ▸ heP) heB hRestOk
                      have hAfterSt := jStackWord64Strict_after heSt hJSrest
                      have hAfterRel := jStackRel_after (e := e) hJRrest
                      split at hEv
                      · next hch =>
                        dsimp only at hch
                        simp only [hch]
                        cases k with
                        | zero => simp at hEv
                        | succ k' =>
                          exact (ihK k' (Nat.lt_succ_self k')).2.1
                            ((foldWord64Code fsh e.body).size + jweight ({ e with body := foldWord64Code fsh e.body }.after rest'))
                            true fsh fsE _ _ _ e.body (foldWord64Code fsh e.body) v
                            (Nat.le_refl _) hRE hEnvBody hAfterOk heB ⟨hAfterSt, heSt, rfl, hAfterRel⟩ hEv
                      · next hch =>
                        dsimp only at hch
                        simp only [hch]
                        have hm := Fir.jump_measure hL' (by simpa using hch)
                        exact ih.1 true fsh fsE _ _ _ e.body (foldWord64Code fsh e.body) v
                          (by simp only [Code.size] at hle hm; omega) hRE hEnvBody hAfterOk heB
                          ⟨hAfterSt, heSt, rfl, hAfterRel⟩ hEv
                    · simp at hEv
                  · next hContra => exact absurd hArgs (hContra e rest vsArgs hL)
                · cases hEv
            | ret a => rw [Fir.eval.eq_def] at hEv ⊢; exact hEv
            | tcall g as =>
              cases hOk with
              | tcall hArgsOk _ =>
                rw [Fir.eval.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                cases hArgs : evalArgs ρ as with
                | none => simp [hArgs] at hEv
                | some vsArgs =>
                  simp only [hArgs] at hEv ⊢
                  exact hCall g vsArgs v (Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs) hEv
            | trap => rw [Fir.eval.eq_def] at hEv; cases hEv
        · intro folded fsh fsc ρ J J' key alts alts' d d' v hle hR hρ hJ hAOk hDOk hRel hEv
          cases alts with
          | nil =>
            have hNil : alts' = [] := by
              cases folded
              · exact hRel.1
              · rw [hRel.2.2.2.1, foldWord64Alts.eq_def]
            subst hNil
            rw [evalAlts.eq_def] at hEv ⊢; dsimp only at hEv ⊢
            cases d with
            | none =>
              have hNone : d' = none := by
                cases folded
                · exact hRel.2.1
                · rw [hRel.2.2.2.2.1, foldWord64Opt.eq_def]
              subst hNone; cases hEv
            | some body =>
              cases hDOk with
              | present hBOk =>
                cases folded with
                | false =>
                  obtain ⟨_, hEqD, hEqJ⟩ := hRel
                  subst d'; subst J'
                  exact ih.1 false fsh fsc ρ J J body body v
                    (by simp only [Code.altsSize, Code.optSize] at hle; omega) hR hρ hJ hBOk
                    ⟨rfl, rfl⟩ hEv
                | true =>
                  obtain ⟨hJS, _, hStD, _, hEqD, hJR⟩ := hRel
                  subst hEqD
                  rw [foldWord64Opt.eq_def] at hle hEv
                  exact ih.1 true fsh fsc ρ J J' body (foldWord64Code fsh body) v
                    (by simp only [Code.altsSize, Code.optSize] at hle; omega)
                    hR hρ hJ hBOk ⟨hJS, hStD, rfl, hJR⟩ hEv
          | cons alt rest =>
            cases alt with
            | mk key' body =>
              have hRestMem : ∀ b, Alt.mk key b ∈ rest → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
                  EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b :=
                fun b hb => hAOk b (List.mem_cons_of_mem _ hb)
              have hHead : key' = key → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
                  EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa body := fun hEqK =>
                hAOk body (by rw [← hEqK]; exact List.mem_cons.mpr (.inl rfl))
              cases folded with
              | false =>
                obtain ⟨hEqA, hEqD, hEqJ⟩ := hRel
                subst alts'; subst d'; subst J'
                rw [evalAlts.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                split at hEv
                · next hkEq =>
                  simp only [hkEq, ↓reduceIte]
                  obtain ⟨fsa, hRa, hρa, hBOk⟩ := hHead (by simpa using hkEq)
                  exact ih.1 false fsh fsa ρ J J body body v
                    (by simp only [Code.altsSize] at hle; omega) hRa hρa hJ hBOk ⟨rfl, rfl⟩ hEv
                · next hkNe =>
                  simp only [hkNe, ↓reduceIte]
                  exact ih.2 false fsh fsc ρ J J key rest rest d d v
                    (by have := Code.size_pos body; simp only [Code.altsSize] at hle; omega)
                    hR hρ hJ hRestMem hDOk ⟨rfl, rfl, rfl⟩ hEv
              | true =>
                obtain ⟨hJS, hStA, hStD, hEqA, hEqD, hJR⟩ := hRel
                subst hEqA hEqD
                simp only [word64StrictAltsOk, Bool.and_eq_true] at hStA
                rw [foldWord64Alts.eq_def] at hle hEv
                rw [evalAlts.eq_def] at hEv ⊢; dsimp only at hEv ⊢
                split at hEv
                · next hkEq =>
                  simp only [hkEq, ↓reduceIte]
                  obtain ⟨fsa, hRa, hρa, hBOk⟩ := hHead (by simpa using hkEq)
                  exact ih.1 true fsh fsa ρ J J' body (foldWord64Code fsh body) v
                    (by simp only [Code.altsSize] at hle; omega) hRa hρa hJ hBOk
                    ⟨hJS, hStA.1, rfl, hJR⟩ hEv
                · next hkNe =>
                  simp only [hkNe, ↓reduceIte]
                  exact ih.2 true fsh fsc ρ J J' key rest (foldWord64Alts fsh rest)
                    d (foldWord64Opt fsh d) v
                    (by have := Code.size_pos (foldWord64Code fsh body); simp only [Code.altsSize] at hle; omega)
                    hR hρ hJ hRestMem hDOk ⟨hJS, hStA.2, hStD, rfl, rfl, hJR⟩ hEv
    exact ⟨fun n => (hInner n).1, fun n => (hInner n).2⟩

/-- **Whole-program backward soundness of `GuessLower.foldWord64`**:
under `Fir.Shape.check P cert = true` and `word64StrictProgramOk P cert = true`, every accepted
call of `foldWord64 P cert` at clock `k` lifts to `P` at the exact same clock `k`. -/
theorem evalCall_foldWord64_backward
    {P : Program} {cert : ShapeCert}
    (hchk : Fir.Shape.check P cert = true)
    (hstrict : word64StrictProgramOk P cert = true)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs)
    (hcall : evalCall (foldWord64 P cert) k f vs = .ok v) :
    evalCall P k f vs = .ok v :=
  (foldWord64_backward_aux (Fir.Proof.Shape.check_checked hchk) hstrict k).1 f vs v hvs hcall

/-! ## Section 2: Composed `constFold` Pass & `ConstFoldStep` -/

/-- Exact composed FIR constant-folding pass executed by `Driver.lowerTyped` when `constFold = true`. -/
def constFoldProg (P : Program) (cert : ShapeCert) : Program :=
  foldWord64 (foldOversizedNatCmp P cert) cert

/-- Decidable soundness certificate for `constFoldProg P cert`. -/
def checkConstFold (P : Program) (cert : ShapeCert) : Bool :=
  Fir.Shape.check P cert &&
  scopedProgram P &&
  Fir.Shape.check (foldOversizedNatCmp P cert) cert &&
  word64StrictProgramOk (foldOversizedNatCmp P cert) cert

theorem constFoldProg_meta (P : Program) (cert : ShapeCert) :
    (constFoldProg P cert).ctors = P.ctors ∧
    (constFoldProg P cert).known = P.known ∧
    (constFoldProg P cert).size = P.size ∧
    (constFoldProg P cert).exports = P.exports :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Whole-program backward soundness of `constFoldProg = foldWord64 ∘ foldOversizedNatCmp`. -/
theorem run_constFold_backward
    {P : Program} {cert : ShapeCert}
    (hchk : checkConstFold P cert = true)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs)
    (hrun : Fir.run (constFoldProg P cert) k f vs = .ok v) :
    Fir.run P (k + closedCallFuel) f vs = .ok v := by
  simp only [checkConstFold, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hChkP, hScP⟩, hChkOv⟩, hStOv⟩ := hchk
  have hOv := evalCall_foldWord64_backward hChkOv hStOv hvs hrun
  exact evalCall_foldOversizedNatCmp_backward hChkP hScP hvs hOv

/-- Clock slack added by the optional FIR constant-folding pass: `0` when disabled,
`GuessLower.closedCallFuel` when enabled. -/
def constFoldFuelSlack : Bool → Nat
  | false => 0
  | true => closedCallFuel

/-- Proof-carrying step connecting the output `PBase` of `SplitFastpath` to the lowered
`PWork` fed into `BigNatLower`, covering both `constFold = false` and `constFold = true`
(including `Driver`'s fallback to `PBase` if shape-recheck rejects the folded program). -/
inductive ConstFoldStep (PBase PWork : Program) (cert : ShapeCert) : Bool → Prop where
  | refl (hEq : PWork = PBase) : ConstFoldStep PBase PWork cert false
  | fold (hEq : PWork = constFoldProg PBase cert) (hChk : checkConstFold PBase cert = true) :
      ConstFoldStep PBase PWork cert true
  | foldUnchanged (hEq : PWork = PBase) : ConstFoldStep PBase PWork cert true

theorem ConstFoldStep.preserves_meta {PBase PWork : Program} {cert : ShapeCert} {cf : Bool}
    (step : ConstFoldStep PBase PWork cert cf) :
    PWork.ctors = PBase.ctors ∧ PWork.known = PBase.known ∧
    PWork.size = PBase.size ∧ PWork.exports = PBase.exports := by
  cases step with
  | refl hEq | foldUnchanged hEq => subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
  | fold hEq _ => subst hEq; exact constFoldProg_meta PBase cert

theorem ConstFoldStep.run_backward {PBase PWork : Program} {cert : ShapeCert} {cf : Bool}
    (step : ConstFoldStep PBase PWork cert cf)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs)
    (hrun : Fir.run (StructuredEntry.functionsOnly PWork) k f vs = .ok v) :
    Fir.run (StructuredEntry.functionsOnly PBase) (k + constFoldFuelSlack cf) f vs = .ok v := by
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrun ⊢
  cases step with
  | refl hEq =>
    subst hEq; simpa [constFoldFuelSlack] using hrun
  | foldUnchanged hEq =>
    subst hEq
    exact evalCall_mono_ok (Nat.le_add_right k closedCallFuel) hrun
  | fold hEq hChk =>
    subst hEq
    exact run_constFold_backward hChk hvs hrun

/-! ## Section 3: Concrete Positive & Negative Controls and Axiom Locks -/

private def sampleStrictFsh : FunShapes :=
  { params := [.natLt (2 ^ 64)]
    ret := .natLt (2 ^ 64)
    vars := (IxCC.Src.NatMap.leaf.insert 0 (Shape.natLt (2 ^ 64))).insert 1 (Shape.natLt (2 ^ 64)) }

private def sampleUnboundedFsh : FunShapes :=
  { params := [.nat]
    ret := .nat
    vars := (IxCC.Src.NatMap.leaf.insert 0 Shape.nat).insert 1 Shape.nat }

private def sampleModDropRhs : Rhs :=
  .prim .natMod [.var 0, .lit (.nat (2 ^ 64))]

-- Positive control: dropping `natMod · 2^64` on a strictly `< 2^64` variable passes `word64StrictRhsOk`.
#guard word64StrictRhsOk sampleStrictFsh 1 sampleModDropRhs == true
-- Negative control: an unbounded `.nat` variable fails `isStrictWord64Arg` (and `isWord64Arg`,
-- so `foldWord64Rhs` never drops `natMod · 2^64` on it, leaving `word64StrictRhsOk = true`).
#guard isStrictWord64Arg sampleUnboundedFsh (.var 0) == false
#guard foldWord64Rhs sampleUnboundedFsh 1 sampleModDropRhs != .arg (.var 0)
#guard word64StrictRhsOk sampleUnboundedFsh 1 sampleModDropRhs == true
-- Positive/negative scoping controls:
#guard scopedCode [0] (.bind 1 sampleModDropRhs (.ret (.var 1))) == true
#guard scopedCode [] (.bind 1 sampleModDropRhs (.ret (.var 1))) == false
-- Positive controls: small constant `natPow` / `natShl` (`2^32`, `1 <<< 32`) fold to `4294967296`.
#guard foldWord64Rhs sampleStrictFsh 1 (.prim .natPow [.lit (.nat 2), .lit (.nat 32)]) ==
  .arg (.lit (.nat 4294967296))
#guard foldWord64Rhs sampleStrictFsh 1 (.prim .natShl [.lit (.nat 1), .lit (.nat 32)]) ==
  .arg (.lit (.nat 4294967296))
-- Negative controls: oversized constant `natPow` / `natShl` (`≥ 2^56`) stay unfolded.
#guard foldWord64Rhs sampleUnboundedFsh 1 (.prim .natPow [.lit (.nat 2), .lit (.nat 64)]) ==
  .prim .natPow [.lit (.nat 2), .lit (.nat 64)]
#guard foldWord64Rhs sampleUnboundedFsh 1 (.prim .natShl [.lit (.nat 1), .lit (.nat 64)]) ==
  .prim .natShl [.lit (.nat 1), .lit (.nat 64)]

/-- info: 'IxCC.AiurBackend.ConstFoldProof.evalCall_foldWord64_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldWord64_backward

/-- info: 'IxCC.AiurBackend.ConstFoldProof.run_constFold_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_constFold_backward

/-- info: 'IxCC.AiurBackend.ConstFoldProof.ConstFoldStep.run_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConstFoldStep.run_backward

end IxCC.AiurBackend.ConstFoldProof
