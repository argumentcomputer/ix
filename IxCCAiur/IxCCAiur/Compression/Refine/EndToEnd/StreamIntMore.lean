import IxCCAiur.Compression.Refine.EndToEnd.StreamIntCalls

/-! The generated multiplier and exponentiation bodies normalize the input
signs through non-recursive joins. They allocate fresh output signs. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamIntCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CodecBytesBoundSound
open Ix.Kernel (SignedNat primIntMul primIntPow boolEqFO)
variable {P : Program} {cm cf ct : CtorInfo} {ρ : Env} {J : List IxCC.Fir.JEntry} {k : Nat}

def jumpBool (c : CtorInfo) (j x : Nat) : Code :=
  .bind x (.ctor c []) (.jmp j [.var x])

theorem evalJumpBool {c : CtorInfo} {j x y : Nat} {cont : Code} {ρ₀ : Env}
    (ha : c.arity = 0) :
    IxCC.Fir.eval P k ρ
      ({ id := j, charged := false, env := ρ₀, params := [y], body := cont, isRec := false } :: J)
      (jumpBool c j x) = IxCC.Fir.eval P k (ρ₀.insert y (.ctor c [])) J cont := by
  unfold jumpBool
  rw [firEval_bind_ctor (vs := []) rfl (by simp [ha])]
  rw [firEval_jmp_head_nonrec (vs := [.ctor c []])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
  rfl

private def xorCode (cf ct : CtorInfo) (cont : Code) : Code :=
  .jp 4 [12] false
    (.jp 5 [13] false cont (casesB cf ct 12 (jumpBool ct 5 21) (jumpBool cf 5 22)))
    (casesB cf ct 6
      (casesB cf ct 11 (jumpBool ct 4 23) (jumpBool cf 4 24))
      (.jmp 4 [.var 11]))

private theorem evalXor {i j : Bool} {si sj : CtorInfo} {cont : Code}
    (hp : FirBoolPins P cf ct)
    (hi : ρ.get? 6 = some (.ctor si [])) (hki : si.key = if i then ct.key else cf.key)
    (hj : ρ.get? 11 = some (.ctor sj [])) (hkj : sj.key = if j then ct.key else cf.key) :
    ∃ ρ' : Env, (∀ u < 12, ρ'.get? u = ρ.get? u) ∧
      ρ'.get? 13 = some (firBoolVal cf ct (!boolEqFO i j)) ∧
      IxCC.Fir.eval P k ρ J (xorCode cf ct cont) = IxCC.Fir.eval P k ρ' J cont := by
  unfold xorCode
  rw [firEval_jp_nonrec, branch hp hi hki]
  cases i
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [branch hp hj hkj]
    cases j
    case' false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalJumpBool hp.trueArity, firEval_jp_nonrec,
        branchB (b := true) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    case' true =>
      simp only [↓reduceIte]
      rw [evalJumpBool hp.falseArity, firEval_jp_nonrec,
        branchB (b := false) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_jmp_head_nonrec (vs := [.ctor sj []]) (by simp [IxCC.Fir.evalArgs, Arg.eval, hj]) rfl]
    dsimp only [IxCC.Fir.bindAll]
    rw [firEval_jp_nonrec, branch hp (by simp [IxCC.Src.NatMap.get?_insert_self]) hkj]
    cases j
  all_goals
    first
    | simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalJumpBool hp.trueArity]
    | simp only [↓reduceIte]; rw [evalJumpBool hp.falseArity]
    refine ⟨_, ?_, by simp [IxCC.Src.NatMap.get?_insert_self]; rfl, rfl⟩
    intro u hu
    simp [IxCC.Src.NatMap.get?_insert, show u ≠ 12 by omega, show u ≠ 13 by omega]

private def mulTail (cm cf ct : CtorInfo) : Code :=
  .bind 14 (.proj 0 cm.key 1) <|
  .bind 15 (.proj 1 cm.key 1) <|
  .bind 16 (.prim .natMul [.var 14, .var 15]) <|
    finish cm cf ct 13 16 17

def mulCode (cm cf ct : CtorInfo) : Code :=
  signCode cm cf ct 0 2 0 28 <| signCode cm cf ct 1 7 2 25 <| xorCode cf ct (mulTail cm cf ct)

theorem canonicalFinish {s m z n : Nat} {b : Bool}
    (hp : FirBoolPins P cf ct) (ha : cm.arity = 2)
    (hs : ρ.get? s = some (firBoolVal cf ct b)) (hm : ρ.get? m = some (.lit (.nat n)))
    (hsz : s ≠ z) (hmz : m ≠ z) :
    IxCC.Fir.eval P k ρ J (finish cm cf ct s m z) =
      .ok (firSignedNat cm cf ct (SignedNat.norm b n)) := by
  cases b
  · rw [evalFinish (ci := cf) hp ha hs hm hsz hmz]
    unfold normVal SignedNat.norm
    cases Nat.beq n 0 <;> rfl
  · rw [evalFinish (ci := ct) hp ha hs hm hsz hmz]
    unfold normVal SignedNat.norm
    cases Nat.beq n 0 <;> rfl

theorem firRun_intMul {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = mulCode cm cf ct)
    {v w : Val} {a b : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a)
    (hw : FirSignedNatVal cm.key cf.key ct.key w b) :
    IxCC.Fir.run P 1 g [v,w] = .ok (firSignedNat cm cf ct (primIntMul a b)) := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  obtain ⟨cb, sj, hcb, hsj, rfl⟩ := hw
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, mulCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.ctor cb [.ctor sj [], .lit (.nat b.mag)])
  have h0 : ρ.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  have h1 : ρ.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  obtain ⟨ρ1, k1, hi, ev1⟩ := evalSign (k := 0) (J := []) (x := 2) (j := 0) (t := 28)
    (cont := signCode cm cf ct 1 7 2 25 (xorCode cf ct (mulTail cm cf ct))) hp (by decide) h0 hca
  obtain ⟨ρ2, k2, hj, ev2⟩ := evalSign (k := 0) (J := []) (x := 7) (j := 2) (t := 25)
    (cont := xorCode cf ct (mulTail cm cf ct)) hp (by decide) ((k1 1 (by decide)).trans h1) hcb
  rw [ev1, ev2]
  obtain ⟨ρ3, k3, hs, ev3⟩ := evalXor (k := 0) (J := []) (cont := mulTail cm cf ct)
    hp ((k2 6 (by decide)).trans hi) (normKey (a := a) hsi) hj (normKey (a := b) hsj)
  rw [ev3]
  unfold mulTail
  rw [firEval_bind_proj2_1 ((k3 0 (by decide)).trans
    ((k2 0 (by decide)).trans ((k1 0 (by decide)).trans h0))) hca]
  rw [firEval_bind_proj2_1 (v0 := .ctor sj []) (v1 := .lit (.nat b.mag))
    (by simp [IxCC.Src.NatMap.get?_insert, k3 1 (by decide), k2 1 (by decide), k1 1 (by decide), h1]) hcb]
  rw [firEval_bind_prim (evalRhs_natMul (m := a.mag) (n := b.mag)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  exact canonicalFinish hp har (by simp [IxCC.Src.NatMap.get?_insert, hs])
    (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide) (by decide)

private def powTail (cm cf ct : CtorInfo) : Code :=
  .bind 7 (.prim .natMod [.var 1, .lit (.nat 2)]) <|
  .bind 8 (.prim .natBeq [.var 7, .lit (.nat 1)]) <|
  .jp 2 [9] false
    (.bind 10 (.proj 0 cm.key 1) <|
     .bind 11 (.prim .natPow [.var 10, .var 1]) <|
       finish cm cf ct 9 11 12)
    (casesB cf ct 6 (jumpBool cf 2 16) (.jmp 2 [.var 8]))

def powCode (cm cf ct : CtorInfo) : Code :=
  signCode cm cf ct 0 2 0 17 (powTail cm cf ct)

private theorem evalPow {n e : Nat} {c ci : CtorInfo} {v : Val} {i : Bool}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor c [v, .lit (.nat n)])) (hka : c.key = cm.key)
    (he : ρ.get? 1 = some (.lit (.nat e)))
    (hs : ρ.get? 6 = some (.ctor ci [])) (hki : ci.key = if i then ct.key else cf.key) :
    IxCC.Fir.eval P k ρ J (powTail cm cf ct) =
      .ok (firSignedNat cm cf ct (SignedNat.norm (i && Nat.beq (e % 2) 1) (n ^ e))) := by
  unfold powTail
  rw [firEval_bind_prim (evalRhs_natMod (m := e) (n := 2) (by simp [Arg.eval, he]) rfl),
      firEval_bind_prim (evalRhs_natBeq hp (m := e % 2) (n := 1)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl),
      firEval_jp_nonrec, branch hp (by simp [IxCC.Src.NatMap.get?_insert, hs]) hki]
  cases i
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalJumpBool hp.falseArity]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_jmp_head_nonrec (vs := [firBoolVal cf ct (Nat.beq (e % 2) 1)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    dsimp only [IxCC.Fir.bindAll]
  all_goals
    rw [firEval_bind_proj2_1 (v0 := v) (v1 := .lit (.nat n))
      (by simp [IxCC.Src.NatMap.get?_insert, ha]) hka]
    rw [firEval_bind_prim (evalRhs_natPow (m := n) (n := e)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, he]))]
    exact canonicalFinish hp har (by simp [IxCC.Src.NatMap.get?_insert, firBoolVal])
      (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide) (by decide)

theorem firRun_intPow {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = powCode cm cf ct)
    (e : Nat) {v : Val} {a : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a) :
    IxCC.Fir.run P 1 g [v, .lit (.nat e)] = .ok (firSignedNat cm cf ct (primIntPow a e)) := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, powCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.lit (.nat e))
  have h0 : ρ.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  have h1 : ρ.get? 1 = some (.lit (.nat e)) := by simp [ρ, IxCC.Src.NatMap.get?_insert]
  obtain ⟨ρ1, k1, hi, ev1⟩ := evalSign (k := 0) (J := []) (x := 2) (j := 0) (t := 17)
    (cont := powTail cm cf ct) hp (by decide) h0 hca
  rw [ev1]
  exact evalPow hp har ((k1 0 (by decide)).trans h0) hca
    ((k1 1 (by decide)).trans h1) hi (normKey (a := a) hsi)

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir.Shape (ShapeCert)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (BTVR bigFast paramBigReps retBigRep)
open BigNatChainBridge (BigBoundSoundRelative)
open Lower (funName qualified isPlainExpr isPlainList)
open Gadgets (FieldCompatible WorldHasFn)
open Backward (evalFnN_plain_inv)
open KernelPrimSpec (RepSignedNat RepSignedNatRaw KernelPrimIxCKContractsRaw)

variable {F : Type} [Field F] [DecidableEq F]
  {cert : ShapeCert} {plan : BigNatPlan} {world : World F} {rInt : BigRep}

theorem intMul {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm bNm : String} {slope slack : Nat}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = mulCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine kernelPrim_int_mul_adapted_bigBoundSoundRelative fc hkw iA hab hFreshB hDisjAB hFreshA
    hwf hParam hRet ?_
  intro v w a b hv hw
  refine ⟨1, hSlack, ?_⟩
  rw [hiA.canonical (primIntMul a b) (normTwice _ _)]
  exact firRun_intMul hp har hfun hparams hbody (hiA.input _ _ hv) (hiA.input _ _ hw)

theorem intPow {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm eNm : String} {slope slack : Nat} {rLimb : BigRep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = powCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine kernelPrim_int_pow_adapted_bigBoundSoundRelative fc hkw iA lIn hae hFreshE
    hwf hParam hRet ?_
  intro v a e hv
  refine ⟨1, hSlack, ?_⟩
  rw [hiA.canonical (primIntPow a e) (normTwice _ _)]
  exact firRun_intPow hp har hfun hparams hbody e (hiA.input _ _ hv)

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intMul

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intPow

end IxCC.AiurBackend.StreamIntCalls
