import IxCCAiur.CertifiedBindings23Concrete

/-! # FIR byte operations in the linked stream program

The byte conversion checks the word domain. The equality test short circuits
on the first unequal pair and returns the eighth comparison directly.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBytes

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CodecBytesBoundSound
open private IxCC.AiurBackend.BigNatWholeProof.evalRhs_w8_toNat from IxCCAiur.BigNatWholeProof

def crumbsCode (out : CtorInfo) : Code :=
  .bind 1 (.prim (.word .w8 .toNat) [.var 0]) <|
  .bind 2 (.prim .natMod [.var 1, .lit (.nat 4)]) <|
  .bind 3 (.prim .natDiv [.var 1, .lit (.nat 4)]) <|
  .bind 4 (.prim .natMod [.var 3, .lit (.nat 4)]) <|
  .bind 5 (.prim .natDiv [.var 1, .lit (.nat 16)]) <|
  .bind 6 (.prim .natMod [.var 5, .lit (.nat 4)]) <|
  .bind 7 (.prim .natDiv [.var 1, .lit (.nat 64)]) <|
  .bind 8 (.prim .natMod [.var 7, .lit (.nat 4)]) <|
  .bind 9 (.ctor out [.var 2, .var 4, .var 6, .var 8]) (.ret (.var 9))

theorem crumbs {P : Program} {g : FunId} {fd : Fun} {cOut : CtorInfo}
    {r0 : IxCC.Fir.Rep}
    (hAr : cOut.arity = 4)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = crumbsCode cOut)
    (n : Nat) (hn : n < 256) :
    IxCC.Fir.run P 1 g [.lit (.nat n)] =
      .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, crumbsCode]
  rw [firEval_bind_prim (IxCC.AiurBackend.BigNatWholeProof.evalRhs_w8_toNat (n := n) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) hn)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 4) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 16)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 16) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 64)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 64) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (n % 4)), .lit (.nat ((n / 4) % 4)),
                .lit (.nat ((n / 16) % 4)), .lit (.nat ((n / 64) % 4))])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hAr])]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert]; rfl)


def compareCode (key : IxCC.Key.CtorKey) (cf ct : CtorInfo) : Nat → Code
  | 0 => .ret (.var 32)
  | n + 1 =>
    let i := 7 - n
    let a := 2 + 4 * i
    let b := 3 + 4 * i
    let test := 4 + 4 * i
    let out := 5 + 4 * i
    .bind a (.proj 0 key i) <|
    .bind b (.proj 1 key i) <|
    .bind test (.prim .natBeq [.var a, .var b]) <|
    if n = 0 then .ret (.var test) else
      .case test [.mk cf.key (.bind out (.ctor cf []) (.ret (.var out))),
                  .mk ct.key (compareCode key cf ct n)] none

private theorem branch {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cFalse cTrue : CtorInfo} {b : Bool} {kTrue kFalse : Code}
    (hp : FirBoolPins P cFalse cTrue)
    (hx : ρ.get? x = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cFalse.key kFalse, .mk cTrue.key kTrue] none) =
      IxCC.Fir.eval P k ρ J (if b then kTrue else kFalse) := by
  rw [IxCC.Fir.eval, hx]
  cases b <;> simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hp.keyNe]

private theorem compareAux {P : Program} {k : Nat} {J : List IxCC.Fir.JEntry}
    {ck : IxCC.Key.CtorKey} {cFalse cTrue cA cB : CtorInfo} {nsA nsB : List Nat}
    (hp : FirBoolPins P cFalse cTrue)
    (hA : cA.key = ck) (hB : cB.key = ck)
    (hlA : nsA.length = 8) (hlB : nsB.length = 8) :
    ∀ (n : Nat), 0 < n → n ≤ 8 → ∀ (ρ : Env),
      ρ.get? 0 = some (firDigestWordsNat cA nsA) →
      ρ.get? 1 = some (firDigestWordsNat cB nsB) →
      IxCC.Fir.eval P k ρ J (compareCode ck cFalse cTrue n) =
        .ok (firBoolVal cFalse cTrue (decide (nsA.drop (8 - n) = nsB.drop (8 - n))))
  | 0, h, _, _, _, _ => by omega
  | n + 1, _, hn, ρ, h0, h1 => by
    have hidx : 7 - n < 8 := by omega
    have hidxA : 7 - n < nsA.length := by omega
    have hidxB : 7 - n < nsB.length := by omega
    unfold compareCode
    dsimp only
    have hProjA : (nsA.map fun x => Val.lit (.nat x))[7 - n]? = some (.lit (.nat (nsA[7 - n]'hidxA))) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    have hProjB : (nsB.map fun x => Val.lit (.nat x))[7 - n]? = some (.lit (.nat (nsB[7 - n]'hidxB))) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    rw [firEval_bind_proj h0 hA hProjA]
    have h1' : (ρ.insert (2 + 4 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).get? 1 =
        some (firDigestWordsNat cB nsB) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]; exact h1
    rw [firEval_bind_proj h1' hB hProjB]
    have hva : (Arg.var (2 + 4 * (7 - n))).eval
        ((ρ.insert (2 + 4 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (3 + 4 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))) =
        some (.lit (.nat (nsA[7 - n]'hidxA))) := by
      simp only [Arg.eval]
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega), IxCC.Src.NatMap.get?_insert_self]
    have hvb : (Arg.var (3 + 4 * (7 - n))).eval
        ((ρ.insert (2 + 4 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (3 + 4 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))) =
        some (.lit (.nat (nsB[7 - n]'hidxB))) := by
      simp only [Arg.eval, IxCC.Src.NatMap.get?_insert_self]
    rw [firEval_bind_prim (evalRhs_natBeq hp hva hvb)]
    have hDropA : nsA.drop (8 - (n + 1)) = (nsA[7 - n]'hidxA) :: nsA.drop (8 - n) := by
      have hsub1 : 8 - (n + 1) = 7 - n := by omega
      have hsub2 : 8 - n = (7 - n) + 1 := by omega
      rw [hsub1, hsub2, List.drop_eq_getElem_cons hidxA]
    have hDropB : nsB.drop (8 - (n + 1)) = (nsB[7 - n]'hidxB) :: nsB.drop (8 - n) := by
      have hsub1 : 8 - (n + 1) = 7 - n := by omega
      have hsub2 : 8 - n = (7 - n) + 1 := by omega
      rw [hsub1, hsub2, List.drop_eq_getElem_cons hidxB]
    split
    · rename_i h
      subst n
      rw [hDropA, hDropB, List.drop_eq_nil_of_le (show nsA.length ≤ 8 by omega),
        List.drop_eq_nil_of_le (show nsB.length ≤ 8 by omega)]
      simp only [List.cons.injEq, and_true]
      apply firEval_ret_var
      rw [IxCC.Src.NatMap.get?_insert_self]
      congr 2
      exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
    rw [branch (b := Nat.beq (nsA[7 - n]'hidxA) (nsB[7 - n]'hidxB)) hp
          (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases heq : Nat.beq (nsA[7 - n]'hidxA) (nsB[7 - n]'hidxB) with
    | true =>
      have hValEq : nsA[7 - n]'hidxA = nsB[7 - n]'hidxB := Nat.eq_of_beq_eq_true heq
      simp only [↓reduceIte]
      have hRec := compareAux (k := k) (J := J) hp hA hB hlA hlB n (by omega) (by omega)
        (((ρ.insert (2 + 4 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (3 + 4 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))).insert
          (4 + 4 * (7 - n)) (firBoolVal cFalse cTrue true))
        (by
          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
          exact h0)
        (by
          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
          exact h1)
      rw [hRec, hDropA, hDropB, hValEq]
      simp only [List.cons.injEq, true_and]
    | false =>
      have hValNe : nsA[7 - n]'hidxA ≠ nsB[7 - n]'hidxB := by
        intro hEq; rw [hEq, Nat.beq_refl] at heq; cases heq
      simp only [Bool.false_eq_true, ↓reduceIte, hDropA, hDropB, List.cons.injEq, hValNe, false_and,
        decide_false]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firBoolVal])


theorem compareWords {P : Program} {g : FunId} {fd : Fun}
    {ck : IxCC.Key.CtorKey} {cFalse cTrue cA cB : CtorInfo}
    {r0 r1 : IxCC.Fir.Rep} {nsA nsB : List Nat}
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = compareCode ck cFalse cTrue 8)
    (hA : cA.key = ck) (hB : cB.key = ck)
    (hlA : nsA.length = 8) (hlB : nsB.length = 8) :
    IxCC.Fir.run P 1 g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
      .ok (firBoolVal cFalse cTrue (decide (nsA = nsB))) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  exact compareAux hp hA hB hlA hlB 8 (by decide) (by decide) _
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])

/-- info: 'IxCC.AiurBackend.StreamBytes.crumbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crumbs

/-- info: 'IxCC.AiurBackend.StreamBytes.compareWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compareWords

end IxCC.AiurBackend.StreamBytes
