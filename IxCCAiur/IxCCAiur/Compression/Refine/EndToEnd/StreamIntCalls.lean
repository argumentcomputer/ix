import IxCCAiur.CertifiedBindings23Concrete

/-! FIR bodies for signed negation, addition and subtraction as emitted by
the IxVM driver. A nonzero sum can reuse a sign constructor from the caller,
so the output relation records its key and preserves the actual value. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamIntCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CodecBytesBoundSound
open Ix.Kernel (SignedNat primIntNeg primIntAdd primIntSub)

def casesB (cf ct : CtorInfo) (x : Nat) (f t : Code) : Code :=
  .case x [.mk cf.key f, .mk ct.key t] none

variable {P : Program} {cm cf ct : CtorInfo} {ρ : Env} {J : List IxCC.Fir.JEntry} {k : Nat}

theorem branch {x : Nat} {f t : Code} {ci : CtorInfo} {b : Bool}
    (hp : FirBoolPins P cf ct) (hx : ρ.get? x = some (.ctor ci []))
    (hk : ci.key = if b then ct.key else cf.key) :
    IxCC.Fir.eval P k ρ J (casesB cf ct x f t) =
      IxCC.Fir.eval P k ρ J (if b then t else f) := by
  unfold casesB
  rw [IxCC.Fir.eval, hx]
  cases b <;> simp [IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hk, hp.keyNe]

theorem branchB {x : Nat} {f t : Code} {b : Bool}
    (hp : FirBoolPins P cf ct) (hx : ρ.get? x = some (firBoolVal cf ct b)) :
    IxCC.Fir.eval P k ρ J (casesB cf ct x f t) =
      IxCC.Fir.eval P k ρ J (if b then t else f) := by
  cases b <;> exact branch hp hx rfl

def finish (cm cf ct : CtorInfo) (s m z : Nat) : Code :=
  .bind z (.prim .natBeq [.var m, .lit (.nat 0)]) <|
    casesB cf ct z
      (.bind (z+1) (.ctor cm [.var s, .var m]) (.ret (.var (z+1))))
      (.bind (z+2) (.ctor cf [])
        (.bind (z+3) (.ctor cm [.var (z+2), .lit (.nat 0)]) (.ret (.var (z+3)))))

def normVal (cm cf ci : CtorInfo) (n : Nat) : Val :=
  if Nat.beq n 0 then .ctor cm [.ctor cf [], .lit (.nat 0)]
  else .ctor cm [.ctor ci [], .lit (.nat n)]

theorem evalFinish {s m z n : Nat} {ci : CtorInfo}
    (hp : FirBoolPins P cf ct) (ha : cm.arity = 2)
    (hs : ρ.get? s = some (.ctor ci [])) (hm : ρ.get? m = some (.lit (.nat n)))
    (hsz : s ≠ z) (hmz : m ≠ z) :
    IxCC.Fir.eval P k ρ J (finish cm cf ct s m z) = .ok (normVal cm cf ci n) := by
  unfold finish normVal
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := n) (n := 0) (by simp [Arg.eval, hm]) rfl)]
  rw [branchB (b := Nat.beq n 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases Nat.beq n 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_ctor (vs := [.ctor ci [], .lit (.nat n)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hsz, hmz, hs, hm])
      (by simp [ha])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  | true =>
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 0)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
      (by simp [ha])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

def negCode (cm cf ct : CtorInfo) : Code :=
  .bind 1 (.proj 0 cm.key 0) <|
    casesB cf ct 1
      (.bind 2 (.ctor ct []) <| .bind 3 (.proj 0 cm.key 1) <| finish cm cf ct 2 3 4)
      (.bind 8 (.ctor cf []) <| .bind 9 (.proj 0 cm.key 1) <| finish cm cf ct 8 9 10)

theorem firRun_intNeg {g : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (ha : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = negCode cm cf ct)
    {v : Val} {a : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a) :
    IxCC.Fir.run P 1 g [v] = .ok (firSignedNat cm cf ct (primIntNeg a)) := by
  obtain ⟨c, ci, hc, hi, rfl⟩ := hv
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, negCode]
  rw [firEval_bind_proj2_0 (v0 := .ctor ci []) (v1 := .lit (.nat a.mag))
    (by simp [IxCC.Src.NatMap.get?_insert_self]) hc]
  rw [branch hp (by simp [IxCC.Src.NatMap.get?_insert_self]) hi]
  unfold primIntNeg SignedNat.norm
  cases a.neg
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
  all_goals
    rw [firEval_bind_proj2_1 (v0 := .ctor ci []) (v1 := .lit (.nat a.mag))
      (by simp [IxCC.Src.NatMap.get?_insert]) hc]
    rw [evalFinish (n := a.mag) hp ha (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
      (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide) (by decide)]
    unfold normVal
    cases Nat.beq a.mag 0 <;> rfl

def signCode (cm cf ct : CtorInfo) (a x j t : Nat) (cont : Code) : Code :=
  .bind x (.proj a cm.key 1) <|
  .bind (x+1) (.prim .natBeq [.var x, .lit (.nat 0)]) <|
  .bind (x+2) (.ctor ct []) <|
  .jp j [x+3] false
    (.jp (j+1) [x+4] false cont
      (casesB cf ct (x+3)
        (.bind t (.proj a cm.key 0) (.jmp (j+1) [.var t]))
        (.bind (t+1) (.ctor cf []) (.jmp (j+1) [.var (t+1)]))))
    (casesB cf ct (x+1)
      (.bind (t+2) (.ctor cf []) (.jmp j [.var (t+2)]))
      (.jmp j [.var (x+2)]))

theorem evalSign {a x j t n : Nat} {c ci : CtorInfo} {cont : Code}
    (hp : FirBoolPins P cf ct) (hax : a < x)
    (h : ρ.get? a = some (.ctor c [.ctor ci [], .lit (.nat n)])) (hc : c.key = cm.key) :
    ∃ ρ' : Env, (∀ i < x, ρ'.get? i = ρ.get? i) ∧
      ρ'.get? (x+4) = some (.ctor (if Nat.beq n 0 then cf else ci) []) ∧
      IxCC.Fir.eval P k ρ J (signCode cm cf ct a x j t cont) =
        IxCC.Fir.eval P k ρ' J cont := by
  unfold signCode
  rw [firEval_bind_proj2_1 h hc]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := n) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
  rw [firEval_jp_nonrec, branchB (b := Nat.beq n 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  cases Nat.beq n 0
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cf []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    dsimp only [IxCC.Fir.bindAll]
    rw [firEval_jp_nonrec, branchB (b := false) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_proj2_0 (v0 := .ctor ci []) (v1 := .lit (.nat n))
      (by simp [IxCC.Src.NatMap.get?_insert, h, show a ≠ x by omega,
        show a ≠ x+1 by omega, show a ≠ x+2 by omega, show a ≠ x+3 by omega]) hc]
    rw [firEval_jmp_head_nonrec (vs := [.ctor ci []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_jmp_head_nonrec (vs := [.ctor ct []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    dsimp only [IxCC.Fir.bindAll]
    rw [firEval_jp_nonrec, branchB (b := true) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cf []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
  all_goals
    dsimp only [IxCC.Fir.bindAll]
    refine ⟨_, ?_, by simp [IxCC.Src.NatMap.get?_insert_self], rfl⟩
    intro i hi
    simp [IxCC.Src.NatMap.get?_insert, show i ≠ x by omega, show i ≠ x+1 by omega,
      show i ≠ x+2 by omega, show i ≠ x+3 by omega, show i ≠ x+4 by omega]

private def magCode (cm cf ct : CtorInfo) (a b s x : Nat) (sum : Bool) : Code :=
  .bind x (.proj a cm.key 1) <|
  .bind (x+1) (.proj b cm.key 1) <|
  .bind (x+2) (.prim (if sum then .natAdd else .natSub) [.var x, .var (x+1)]) <|
    finish cm cf ct s (x+2) (x+3)

private def diffCode (cm cf ct : CtorInfo) (x : Nat) : Code :=
  .bind x (.proj 0 cm.key 1) <|
  .bind (x+1) (.proj 1 cm.key 1) <|
  .bind (x+2) (.prim .natBle [.var x, .var (x+1)]) <|
    casesB cf ct (x+2)
      (magCode cm cf ct 0 1 6 (x+3) false)
      (magCode cm cf ct 1 0 11 (x+10) false)

private def combine (cm cf ct : CtorInfo) : Code :=
  casesB cf ct 6
    (casesB cf ct 11 (magCode cm cf ct 0 1 6 12 true) (diffCode cm cf ct 19))
    (casesB cf ct 11 (diffCode cm cf ct 36) (magCode cm cf ct 0 1 6 53 true))

def addCode (cm cf ct : CtorInfo) : Code :=
  signCode cm cf ct 0 2 0 63 <| signCode cm cf ct 1 7 2 60 <| combine cm cf ct

/-- The sign's constructor information may originate in the input.
A zero result always has the false sign. -/
def Output (cm cf ct : CtorInfo) (a : SignedNat) (v : Val) : Prop :=
  ∃ ci : CtorInfo, ci.key = (if a.neg then ct.key else cf.key) ∧
    v = .ctor cm [.ctor ci [], .lit (.nat a.mag)]

private theorem evalMag {a b s x m n : Nat} {ca cb ci : CtorInfo} {sa sb : Val}
    {sum sign : Bool} (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? a = some (.ctor ca [sa, .lit (.nat m)])) (hka : ca.key = cm.key)
    (hb : ρ.get? b = some (.ctor cb [sb, .lit (.nat n)])) (hkb : cb.key = cm.key)
    (hs : ρ.get? s = some (.ctor ci [])) (hki : ci.key = if sign then ct.key else cf.key)
    (hbx : b < x) (hsx : s < x) :
    ∃ v, IxCC.Fir.eval P k ρ J (magCode cm cf ct a b s x sum) = .ok v ∧
      Output cm cf ct (SignedNat.norm sign (if sum then m + n else m - n)) v := by
  unfold magCode
  rw [firEval_bind_proj2_1 ha hka, firEval_bind_proj2_1 (v0 := sb) (v1 := .lit (.nat n))
    (by simp [IxCC.Src.NatMap.get?_insert, hb, show b ≠ x by omega]) hkb]
  cases sum
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := n)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natAdd (m := m) (n := n)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  all_goals
    rw [evalFinish (ci := ci) hp har
      (by simp [IxCC.Src.NatMap.get?_insert, hs, show s ≠ x by omega,
        show s ≠ x+1 by omega, show s ≠ x+2 by omega])
      (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) (by omega) (by omega)]
    refine ⟨_, rfl, ?_⟩
    unfold normVal SignedNat.norm
    split
    · exact ⟨cf, rfl, rfl⟩
    · exact ⟨ci, hki, rfl⟩

private theorem evalDiff {x m n : Nat} {ca cb si sj : CtorInfo} {sa sb : Val}
    {i j : Bool} (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat m)])) (hka : ca.key = cm.key)
    (hb : ρ.get? 1 = some (.ctor cb [sb, .lit (.nat n)])) (hkb : cb.key = cm.key)
    (hi : ρ.get? 6 = some (.ctor si [])) (hki : si.key = if i then ct.key else cf.key)
    (hj : ρ.get? 11 = some (.ctor sj [])) (hkj : sj.key = if j then ct.key else cf.key)
    (hx : 11 < x) :
    ∃ v, IxCC.Fir.eval P k ρ J (diffCode cm cf ct x) = .ok v ∧
      Output cm cf ct (if Nat.ble m n then SignedNat.norm j (n - m) else SignedNat.norm i (m - n)) v := by
  unfold diffCode
  rw [firEval_bind_proj2_1 ha hka, firEval_bind_proj2_1 (v0 := sb) (v1 := .lit (.nat n))
    (by simp [IxCC.Src.NatMap.get?_insert, hb, show 1 ≠ x by omega]) hkb]
  rw [firEval_bind_prim (evalRhs_natBle hp (m := m) (n := n)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])),
    branchB (b := Nat.ble m n) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  have keep (u : Nat) (hu : u ≤ 11) :
      (((ρ.insert x (.lit (.nat m))).insert (x+1) (.lit (.nat n))).insert (x+2)
        (firBoolVal cf ct (Nat.ble m n))).get? u = ρ.get? u := by
    simp [IxCC.Src.NatMap.get?_insert, show u ≠ x by omega,
      show u ≠ x+1 by omega, show u ≠ x+2 by omega]
  split
  · exact evalMag (sum := false) hp har ((keep 1 (by decide)).trans hb) hkb
      ((keep 0 (by decide)).trans ha) hka ((keep 11 (by decide)).trans hj) hkj (by omega) (by omega)
  · exact evalMag (sum := false) hp har ((keep 0 (by decide)).trans ha) hka
      ((keep 1 (by decide)).trans hb) hkb ((keep 6 (by decide)).trans hi) hki (by omega) (by omega)

private theorem evalCombine {m n : Nat} {ca cb si sj : CtorInfo} {sa sb : Val}
    {i j : Bool} (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat m)])) (hka : ca.key = cm.key)
    (hb : ρ.get? 1 = some (.ctor cb [sb, .lit (.nat n)])) (hkb : cb.key = cm.key)
    (hi : ρ.get? 6 = some (.ctor si [])) (hki : si.key = if i then ct.key else cf.key)
    (hj : ρ.get? 11 = some (.ctor sj [])) (hkj : sj.key = if j then ct.key else cf.key) :
    ∃ v, IxCC.Fir.eval P k ρ J (combine cm cf ct) = .ok v ∧
      Output cm cf ct (if Ix.Kernel.boolEqFO i j then SignedNat.norm i (m + n)
        else if Nat.ble m n then SignedNat.norm j (n - m) else SignedNat.norm i (m - n)) v := by
  unfold combine
  rw [branch hp hi hki]
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [branch hp hj hkj] <;> cases j
  · exact evalMag (sum := true) hp har ha hka hb hkb hi hki (by decide) (by decide)
  · exact evalDiff hp har ha hka hb hkb hi hki hj hkj (by decide)
  · exact evalDiff hp har ha hka hb hkb hi hki hj hkj (by decide)
  · exact evalMag (sum := true) hp har ha hka hb hkb hi hki (by decide) (by decide)

theorem normKey {ci : CtorInfo} {a : SignedNat}
    (hk : ci.key = if a.neg then ct.key else cf.key) :
    (if Nat.beq a.mag 0 then cf else ci).key =
      if (if Nat.beq a.mag 0 then false else a.neg) then ct.key else cf.key := by
  cases Nat.beq a.mag 0
  · exact hk
  · rfl

theorem firRun_intAdd {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = addCode cm cf ct)
    {v w : Val} {a b : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a)
    (hw : FirSignedNatVal cm.key cf.key ct.key w b) :
    ∃ u, IxCC.Fir.run P 1 g [v,w] = .ok u ∧ Output cm cf ct (primIntAdd a b) u := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  obtain ⟨cb, sj, hcb, hsj, rfl⟩ := hw
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, addCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.ctor cb [.ctor sj [], .lit (.nat b.mag)])
  have h0 : ρ.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  have h1 : ρ.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  obtain ⟨ρ1, k1, hi, ev1⟩ := evalSign (k := 0) (J := []) (x := 2) (j := 0) (t := 63)
    (cont := signCode cm cf ct 1 7 2 60 (combine cm cf ct)) hp (by decide) h0 hca
  obtain ⟨ρ2, k2, hj, ev2⟩ := evalSign (k := 0) (J := []) (x := 7) (j := 2) (t := 60)
    (cont := combine cm cf ct) hp (by decide) ((k1 1 (by decide)).trans h1) hcb
  rw [ev1, ev2]
  exact evalCombine hp har
    ((k2 0 (by decide)).trans ((k1 0 (by decide)).trans h0)) hca
    ((k2 1 (by decide)).trans ((k1 1 (by decide)).trans h1)) hcb
    ((k2 6 (by decide)).trans hi) (normKey (a := a) hsi) hj (normKey (a := b) hsj)

/-- The emitted subtraction calls the unary negation and tail-calls addition. -/
def SubBody (P : Program) (cm cf ct : CtorInfo) (body : Code) : Prop :=
  ∃ ng ag nf af r0 s0 s1,
    body = .bind 2 (.call ng [.var 1]) (.tcall ag [.var 0, .var 2]) ∧
    P.fun? ng = some nf ∧ nf.params = [(0, r0)] ∧ nf.body = negCode cm cf ct ∧
    P.fun? ag = some af ∧ af.params = [(0, s0), (1, s1)] ∧ af.body = addCode cm cf ct

theorem firRun_intSub {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : SubBody P cm cf ct fd.body)
    {v w : Val} {a b : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a)
    (hw : FirSignedNatVal cm.key cf.key ct.key w b) :
    ∃ u, IxCC.Fir.run P 2 g [v,w] = .ok u ∧ Output cm cf ct (primIntSub a b) u := by
  obtain ⟨ng, ag, nf, af, _, _, _, body, hn, pn, bn, ha, pa, ba⟩ := hbody
  have neg := firRun_intNeg hp har hn pn bn hw
  have hvn : FirSignedNatVal cm.key cf.key ct.key
      (firSignedNat cm cf ct (primIntNeg b)) (primIntNeg b) := by
    unfold firSignedNat
    cases hsg : (primIntNeg b).neg
    · exact ⟨cm, cf, rfl, by rw [hsg]; rfl, rfl⟩
    · exact ⟨cm, ct, rfl, by rw [hsg]; rfl, rfl⟩
  rw [firRun_unfold hfun (by simp [hparams]), hparams, body]
  dsimp only [List.map, IxCC.Fir.bindAll]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) neg]
  rw [firEval_tcall (vs := [v, firSignedNat cm cf ct (primIntNeg b)])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
  exact firRun_intAdd hp har ha pa ba hv hvn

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

/-- The runtime data adapter only has to preserve the sign key on output.
Its canonical output is compared on normalized integers only. -/
structure Matches (iA : SignedNatBigAdapter P cert plan world rInt) (cm cf ct : CtorInfo) : Prop where
  input : ∀ v a, iA.firSignedNat v a → FirSignedNatVal cm.key cf.key ct.key v a
  canonical : ∀ a : SignedNat, SignedNat.norm a.neg a.mag = a → iA.firOut a = firSignedNat cm cf ct a
  output : ∀ {a v} {h : Heap F} {w : SourceValue F}, Output cm cf ct a v →
    BTVR P cert plan (bigFast P cert) h rInt (firSignedNat cm cf ct a) w →
    BTVR P cert plan (bigFast P cert) h rInt v w

omit [DecidableEq F] in
private theorem changeSign {d idx i j ind n : Nat} {e ef et : IxCC.Lam.CtorInfo}
    (L : SignedNatDataLayout P cert plan d cm idx e ind cf ct i j ef et)
    {ci cj : CtorInfo} {h : Heap F} {w : SourceValue F} (hk : ci.key = cj.key)
    (hv : BTVR P cert plan (bigFast P cert) h (.base (.data d))
      (.ctor cm [.ctor cj [], .lit (.nat n)]) w) :
    BTVR P cert plan (bigFast P cert) h (.base (.data d))
      (.ctor cm [.ctor ci [], .lit (.nat n)]) w := by
  cases hv with
  | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
  | @dataVal _ ix D _ fl _ _ _ _ hp hd hc ht he ha hf fields =>
    rw [L.hdata] at hd
    injection hd with eq
    subst eq
    obtain ⟨rfl, _, hfl⟩ := L.hOneCtor ix cm.key fl hc
    subst hfl
    refine .dataVal hp L.hdata hc ht he ha hf ?_
    cases fields with
    | consPtr ptr _ _ _ => rw [L.hNegRep, L.hNegNoPtr] at ptr; cases ptr
    | consInline ptr head tail =>
      refine .consInline ptr ?_ tail
      rw [L.hNegRep] at head ⊢
      cases head with
      | enumVal en mem atI key ar =>
        rw [← hk]
        exact .enumVal en (by rw [hk]; exact mem) atI (key.trans hk.symm) ar

theorem matchesData {d idx i j ind : Nat} {e ef et : IxCC.Lam.CtorInfo}
    (L : SignedNatDataLayout P cert plan d cm idx e ind cf ct i j ef et) :
    Matches (SignedNatBigAdapter.ofDataDecl (world := world) L) cm cf ct := by
  refine ⟨fun _ _ h => h, ?_, ?_⟩
  · intro a ha
    change firSignedNat cm cf ct (SignedNat.norm a.neg a.mag) = _
    rw [ha]
  · rintro a v h w ⟨ci, hk, rfl⟩ hv
    unfold firSignedNat at hv
    cases hs : a.neg <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hk hv <;>
      exact changeSign L hk hv

theorem normTwice (s : Bool) (n : Nat) :
    let a := SignedNat.norm s n
    SignedNat.norm a.neg a.mag = a := by
  dsimp only
  unfold SignedNat.norm
  cases hz : Nat.beq n 0
  · simp only [Bool.false_eq_true, ↓reduceIte, hz]
  · rfl

theorem normAdd (a b : SignedNat) :
    SignedNat.norm (primIntAdd a b).neg (primIntAdd a b).mag = primIntAdd a b := by
  unfold primIntAdd
  dsimp only
  generalize (if Nat.beq a.mag 0 then false else a.neg) = sa
  generalize (if Nat.beq b.mag 0 then false else b.neg) = sb
  split
  · exact normTwice _ _
  · split <;> exact normTwice _ _

omit [Field F] [DecidableEq F] in
private theorem findSuffix {env1 env2 : Environment F Nat} {x : String}
    (h : ∀ p ∈ env1, p.1 ≠ x) :
    (env1 ++ env2).find? (·.1 == x) = env2.find? (·.1 == x) := by
  rw [List.find?_append, List.find?_eq_none.mpr
    (fun p hp => by simp [beq_false_of_ne (h p hp)])]
  rfl

theorem binarySound {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm bNm : String} {slope slack : Nat} {rInt : BigRep}
    {opFn : Ix.Kernel.SignedNat → Ix.Kernel.SignedNat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (matchA : Matches iA cm cf ct)
    (norm : ∀ a b, SignedNat.norm (opFn a b).neg (opFn a b).mag = opFn a b)
    (hab : aNm ≠ bNm)
    (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hOpContract : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
      EvalFn world chipOp [va, vb] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a b) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (run : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ u, (∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok u) ∧ Output cm cf ct (opFn a b) u) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g vs = .ok v)
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨k, hk, hr⟩ => ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · cases hbtvrs
  · cases hbtvrs with | cons _ t1 => cases t1
  · cases hbtvrs with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    have hplain : isPlainExpr (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr])))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evB, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (bNm, w1)] _ (by simp) h1 evBody
    have hLkB1 : (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == bNm) = some (bNm, w1) := by
      rw [findSuffix (x := bNm) (fun p hp hEq => hFreshB (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne hab]
    obtain ⟨pfxB, b, hfb, hPfxB, evWrap, hEvalB⟩ := iA.eval_unwrapN d' bNm (pfxA ++ [(aNm, w0), (bNm, w1)]) _ hLkB1 h2 evB
    let envAB := pfxB ++ (pfxA ++ [(aNm, w0), (bNm, w1)])
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envAB _ evWrap
    obtain ⟨_, vArgA, vArgB, _, _, _, evArgA, evArgB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envAB.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envAB]
      rw [findSuffix (x := aNm) (fun p hp hEq => hFreshA (hEq ▸ hPfxB p hp)),
          findSuffix (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkB2 : envAB.find? (·.1 == bNm) = some (bNm, w1) := by
      dsimp only [envAB]
      rw [findSuffix (x := bNm) (fun p hp hEq => iA.not_mem_boundNames bNm (hEq ▸ hPfxB p hp))]
      exact hLkB1
    have hAEnv : ∀ x ∈ iA.boundNames aNm, envAB.find? (·.1 == x) = (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == x) :=
      fun x hx => findSuffix (x := x) (fun p hp hEq => hDisjAB x hx (hEq ▸ hPfxB p hp))
    obtain ⟨rfl, hrA⟩ := hEvalA envAB hAEnv hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨rfl, hrB⟩ := hEvalB envAB (fun _ _ => rfl) hLkB2 evArgB (Heap.Extends.refl _)
    obtain ⟨_, hrOut⟩ := hOpContract a b vArgA vArgB _ vRaw h1' hrA hrB calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    obtain ⟨u, hu, out⟩ := run _ _ a b hfa hfb
    rw [matchA.canonical _ (norm a b)] at hbtvrOut
    exact ⟨u, hu, matchA.output out hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

theorem intNeg {g : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep}
    {aNm : String} {slope slack : Nat}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = negCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine kernelPrim_int_neg_adapted_bigBoundSoundRelative fc hkw iA hwf hParam hRet ?_
  intro v a ha
  refine ⟨1, hSlack, ?_⟩
  rw [hiA.canonical (primIntNeg a) (normTwice (!a.neg) a.mag)]
  exact firRun_intNeg hp har hfun hparams hbody (hiA.input v a ha)

theorem intAdd {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm bNm : String} {slope slack : Nat}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = addCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine binarySound (opFn := primIntAdd) iA hiA normAdd hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntAdd_raw hwf hParam hRet ?_
  intro v w a b hv hw
  obtain ⟨u, hu, out⟩ := firRun_intAdd hp har hfun hparams hbody (hiA.input _ _ hv) (hiA.input _ _ hw)
  exact ⟨u, ⟨1, hSlack, hu⟩, out⟩

theorem intSub {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm bNm : String} {slope slack : Nat}
    (hSlack : 2 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : SubBody P cm cf ct fd.body)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine binarySound (opFn := primIntSub) iA hiA (fun a b => normAdd a (primIntNeg b)) hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntSub_raw hwf hParam hRet ?_
  intro v w a b hv hw
  obtain ⟨u, hu, out⟩ := firRun_intSub hp har hfun hparams hbody (hiA.input _ _ hv) (hiA.input _ _ hw)
  exact ⟨u, ⟨2, hSlack, hu⟩, out⟩

/-- info: 'IxCC.AiurBackend.StreamIntCalls.matchesData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesData

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intNeg

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intAdd

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intSub

end IxCC.AiurBackend.StreamIntCalls
