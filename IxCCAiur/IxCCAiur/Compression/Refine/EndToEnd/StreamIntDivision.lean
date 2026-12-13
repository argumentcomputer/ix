import IxCCAiur.Compression.Refine.EndToEnd.StreamIntMore

/-! The emitted Euclidean and balanced division/remainder helpers.
The correction bit and balanced remainder are shared by the two balanced
operators. Balanced division can make a final tail call to signed addition. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamIntCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete CodecBytesBoundSound
open Ix.Kernel (SignedNat primIntAdd primIntEdiv primIntEmod primIntBmod primIntBdiv boolEqFO)
variable {P : Program} {cm cf ct : CtorInfo} {ρ : Env} {J : List IxCC.Fir.JEntry} {k : Nat}

private def adjustCode (cf ct : CtorInfo) (s r x t j : Nat) (cont : Code) : Code :=
  .jp j [x] false
    (.bind (x+1) (.ctor ct []) <| .jp (j+1) [x+2] false cont
      (casesB cf ct x (jumpBool cf (j+1) t) (.jmp (j+1) [.var (x+1)])))
    (casesB cf ct s (jumpBool cf j (t+1))
      (.bind (t+2) (.prim .natBeq [.var r, .lit (.nat 0)]) <|
       casesB cf ct (t+2) (jumpBool ct j (t+3)) (jumpBool cf j (t+4))))

private theorem evalAdjust {s r x t j n : Nat} {cont : Code} {ci : CtorInfo} {i : Bool}
    (hp : FirBoolPins P cf ct)
    (hs : ρ.get? s = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key)
    (hr : ρ.get? r = some (.lit (.nat n))) :
    ∃ ρ' : Env, (∀ u < x, ρ'.get? u = ρ.get? u) ∧
      ρ'.get? (x+2) = some (firBoolVal cf ct (i && !Nat.beq n 0)) ∧
      IxCC.Fir.eval P k ρ J (adjustCode cf ct s r x t j cont) =
        IxCC.Fir.eval P k ρ' J cont := by
  unfold adjustCode
  rw [firEval_jp_nonrec, branch hp hs hi]
  cases i
  case' false => simp only [Bool.false_eq_true, ↓reduceIte]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := n) (n := 0) (by simp [Arg.eval, hr]) rfl)]
    rw [branchB (b := Nat.beq n 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases Nat.beq n 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [evalJumpBool hp.falseArity] | rw [evalJumpBool hp.trueArity]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity]), firEval_jp_nonrec]
    first
    | rw [branchB (b := false) hp (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalJumpBool hp.falseArity]
    | rw [branchB (b := true) hp (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      simp only [↓reduceIte]
      rw [firEval_jmp_head_nonrec (vs := [.ctor ct []])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      dsimp only [IxCC.Fir.bindAll]
    refine ⟨_, ?_, by simp [IxCC.Src.NatMap.get?_insert_self]; rfl, rfl⟩
    intro u hu
    simp [IxCC.Src.NatMap.get?_insert, show u ≠ x by omega,
      show u ≠ x+1 by omega, show u ≠ x+2 by omega]

private def retPos (cm cf : CtorInfo) (m x : Nat) : Code :=
  .bind x (.ctor cf []) <|
    .bind (x+1) (.ctor cm [.var x, .var m]) (.ret (.var (x+1)))

private def retZero (cm cf : CtorInfo) (x : Nat) : Code :=
  .bind x (.ctor cf []) <|
    .bind (x+1) (.ctor cm [.var x, .lit (.nat 0)]) (.ret (.var (x+1)))

private def copyNorm (cm cf ct : CtorInfo) (x : Nat) : Code :=
  .bind x (.proj 0 cm.key 0) <| .bind (x+1) (.proj 0 cm.key 1) <|
    finish cm cf ct x (x+1) (x+2)

private def emodTail (cm cf ct : CtorInfo) : Code :=
  .bind 9 (.proj 0 cm.key 1) <| .bind 10 (.proj 1 cm.key 1) <|
  .bind 11 (.prim .natMod [.var 9, .var 10]) <|
  casesB cf ct 8 (retPos cm cf 11 12)
    (.bind 14 (.prim .natBeq [.var 11, .lit (.nat 0)]) <|
      casesB cf ct 14
        (.bind 15 (.ctor cf []) <| .bind 16 (.proj 1 cm.key 1) <|
         .bind 17 (.prim .natSub [.var 16, .var 11]) <|
         .bind 18 (.ctor cm [.var 15, .var 17]) (.ret (.var 18)))
        (retPos cm cf 11 19))

def emodCode (cm cf ct : CtorInfo) : Code :=
  .bind 2 (.proj 1 cm.key 1) <| .bind 3 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
    casesB cf ct 3 (signCode cm cf ct 0 4 0 21 (emodTail cm cf ct)) (copyNorm cm cf ct 24)

private def signedQ (cm cf ct c : CtorInfo) (x : Nat) : Code :=
  .bind x (.ctor c []) (finish cm cf ct x 16 (x+1))

private def edivQuot (cm cf ct : CtorInfo) : Code :=
  .jp 4 [16] false
    (casesB cf ct 8
      (casesB cf ct 9 (signedQ cm cf ct cf 17) (signedQ cm cf ct ct 22))
      (casesB cf ct 9 (signedQ cm cf ct ct 27) (signedQ cm cf ct cf 32)))
    (casesB cf ct 15
      (.bind 37 (.proj 0 cm.key 1) <| .bind 38 (.proj 1 cm.key 1) <|
       .bind 39 (.prim .natDiv [.var 37, .var 38]) (.jmp 4 [.var 39]))
      (.bind 40 (.proj 0 cm.key 1) <| .bind 41 (.proj 1 cm.key 1) <|
       .bind 42 (.prim .natDiv [.var 40, .var 41]) <|
       .bind 43 (.prim .natAdd [.var 42, .lit (.nat 1)]) (.jmp 4 [.var 43])))

private def edivTail (cm cf ct : CtorInfo) : Code :=
  .bind 9 (.proj 1 cm.key 0) <| .bind 10 (.proj 0 cm.key 1) <| .bind 11 (.proj 1 cm.key 1) <|
  .bind 12 (.prim .natMod [.var 10, .var 11]) <|
    adjustCode cf ct 8 12 13 44 2 (edivQuot cm cf ct)

def edivCode (cm cf ct : CtorInfo) : Code :=
  .bind 2 (.proj 1 cm.key 1) <| .bind 3 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
    casesB cf ct 3 (signCode cm cf ct 0 4 0 49 (edivTail cm cf ct)) (retZero cm cf 52)

private def remCode (cf ct : CtorInfo) (t : Nat) (cont : Code) : Code :=
  .jp 4 [13] false cont (casesB cf ct 12 (.jmp 4 [.var 9])
    (.bind t (.prim .natSub [.var 1, .var 9]) (.jmp 4 [.var t])))

private def balanced (cm cf ct : CtorInfo) (t : Nat) (cont : Code) : Code :=
  .bind 8 (.proj 0 cm.key 1) <| .bind 9 (.prim .natMod [.var 8, .var 1]) <|
    adjustCode cf ct 7 9 10 (t+1) 2 (remCode cf ct t cont)

private def halfCode (cf ct : CtorInfo) (x : Nat) (f t : Code) : Code :=
  .bind x (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
  .bind (x+1) (.prim .natDiv [.var x, .lit (.nat 2)]) <|
  .bind (x+2) (.prim .natBle [.var (x+1), .var 13]) <|
    casesB cf ct (x+2) f t

private def bmodTail (cm cf ct : CtorInfo) : Code :=
  halfCode cf ct 14 (retPos cm cf 13 17)
    (.bind 19 (.ctor ct []) <| .bind 20 (.prim .natSub [.var 1, .var 13]) <|
      finish cm cf ct 19 20 21)

def bmodCode (cm cf ct : CtorInfo) : Code :=
  .bind 2 (.prim .natBeq [.var 1, .lit (.nat 0)]) <|
    casesB cf ct 2 (signCode cm cf ct 0 3 0 31 (balanced cm cf ct 25 (bmodTail cm cf ct)))
      (copyNorm cm cf ct 34)

private def bdivTail (cm cf ct : CtorInfo) (ag : FunId) : Code :=
  halfCode cf ct 22 (.ret (.var 21))
    (.bind 25 (.ctor cf []) <| .bind 26 (.ctor cm [.var 25, .lit (.nat 1)]) <|
      .tcall ag [.var 21, .var 26])

private def bdivNorm (cm cf ct : CtorInfo) (cont : Code) : Code :=
  .bind 18 (.prim .natBeq [.var 17, .lit (.nat 0)]) <| .bind 19 (.ctor ct []) <|
  .jp 8 [20] false
    (.jp 9 [21] false cont
      (casesB cf ct 20
        (.bind 27 (.ctor cm [.var 7, .var 17]) (.jmp 9 [.var 27]))
        (.bind 28 (.ctor cf []) <|
          .bind 29 (.ctor cm [.var 28, .lit (.nat 0)]) (.jmp 9 [.var 29]))))
    (casesB cf ct 18 (jumpBool cf 8 30) (.jmp 8 [.var 19]))

private def bdivQuot (cm cf ct : CtorInfo) (ag : FunId) : Code :=
  .jp 7 [17] false (bdivNorm cm cf ct (bdivTail cm cf ct ag))
    (casesB cf ct 16
      (.bind 31 (.proj 0 cm.key 1) <|
       .bind 32 (.prim .natDiv [.var 31, .var 1]) (.jmp 7 [.var 32]))
      (.bind 33 (.proj 0 cm.key 1) <| .bind 34 (.prim .natDiv [.var 33, .var 1]) <|
       .bind 35 (.prim .natAdd [.var 34, .lit (.nat 1)]) (.jmp 7 [.var 35])))

def bdivCode (cm cf ct : CtorInfo) (ag : FunId) : Code :=
  .bind 2 (.prim .natBeq [.var 1, .lit (.nat 0)]) <|
    casesB cf ct 2 (signCode cm cf ct 0 3 0 47 (balanced cm cf ct 41
      (adjustCode cf ct 7 9 14 36 5 (bdivQuot cm cf ct ag)))) (retZero cm cf 50)

def BdivBody (P : Program) (cm cf ct : CtorInfo) (body : Code) : Prop :=
  ∃ ag af s0 s1, body = bdivCode cm cf ct ag ∧
    P.fun? ag = some af ∧ af.params = [(0, s0), (1, s1)] ∧ af.body = addCode cm cf ct

private theorem evalRetPos {m x n : Nat} (hp : FirBoolPins P cf ct)
    (har : cm.arity = 2) (hm : ρ.get? m = some (.lit (.nat n))) (hx : m < x) :
    ∃ u, IxCC.Fir.eval P k ρ J (retPos cm cf m x) = .ok u ∧ Output cm cf ct ⟨false,n⟩ u := by
  unfold retPos
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat n)])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hm, show m ≠ x by omega])
    (by simp [har])]
  exact ⟨_, firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]), cf, rfl, rfl⟩

private theorem evalRetZero {x : Nat} (hp : FirBoolPins P cf ct) (har : cm.arity = 2) :
    ∃ u, IxCC.Fir.eval P k ρ J (retZero cm cf x) = .ok u ∧ Output cm cf ct ⟨false,0⟩ u := by
  unfold retZero
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 0)])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) (by simp [har])]
  exact ⟨_, firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]), cf, rfl, rfl⟩

private theorem evalCopyNorm {x : Nat} {a : SignedNat} {ca ci : CtorInfo}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2) (hx : 0 < x)
    (ha : ρ.get? 0 = some (.ctor ca [.ctor ci [], .lit (.nat a.mag)])) (hc : ca.key = cm.key)
    (hi : ci.key = if a.neg then ct.key else cf.key) :
    ∃ u, IxCC.Fir.eval P k ρ J (copyNorm cm cf ct x) = .ok u ∧
      Output cm cf ct (SignedNat.norm a.neg a.mag) u := by
  unfold copyNorm
  rw [firEval_bind_proj2_0 ha hc, firEval_bind_proj2_1 (v0 := .ctor ci []) (v1 := .lit (.nat a.mag))
    (by simp [IxCC.Src.NatMap.get?_insert, ha, show 0 ≠ x by omega]) hc]
  rw [evalFinish (ci := ci) (n := a.mag) hp har (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert_self]) (by omega) (by omega)]
  refine ⟨_, rfl, ?_⟩
  unfold normVal SignedNat.norm
  split
  · exact ⟨cf, rfl, rfl⟩
  · exact ⟨ci, hi, rfl⟩

private theorem evalEmodTail {m n : Nat} {ca cb ci : CtorInfo} {sa sb : Val} {i : Bool}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat m)])) (hca : ca.key = cm.key)
    (hb : ρ.get? 1 = some (.ctor cb [sb, .lit (.nat n)])) (hcb : cb.key = cm.key)
    (hs : ρ.get? 8 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key) :
    ∃ u, IxCC.Fir.eval P k ρ J (emodTail cm cf ct) = .ok u ∧
      Output cm cf ct (if i && !Nat.beq (m%n) 0 then ⟨false,n-m%n⟩ else ⟨false,m%n⟩) u := by
  unfold emodTail
  rw [firEval_bind_proj2_1 ha hca, firEval_bind_proj2_1 (v0 := sb) (v1 := .lit (.nat n))
    (by simp [IxCC.Src.NatMap.get?_insert, hb]) hcb]
  rw [firEval_bind_prim (evalRhs_natMod (m := m) (n := n)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [branch hp (by simp [IxCC.Src.NatMap.get?_insert, hs]) hi]
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalRetPos hp har (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide)
  simp only [↓reduceIte]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := m%n) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [branchB (b := Nat.beq (m%n) 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases Nat.beq (m%n) 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_proj2_1 (v0 := sb) (v1 := .lit (.nat n))
      (by simp [IxCC.Src.NatMap.get?_insert, hb]) hcb]
    rw [firEval_bind_prim (evalRhs_natSub (m := n) (n := m%n)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat (n-m%n))])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [har])]
    exact ⟨_, firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]), cf, rfl, rfl⟩
  · simp only [↓reduceIte]
    exact evalRetPos hp har (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)

private theorem evalSignedQ {x n : Nat} {b : Bool} (hp : FirBoolPins P cf ct)
    (har : cm.arity = 2) (hm : ρ.get? 16 = some (.lit (.nat n))) (hx : 16 < x) :
    ∃ u, IxCC.Fir.eval P k ρ J (signedQ cm cf ct (if b then ct else cf) x) = .ok u ∧
      Output cm cf ct (SignedNat.norm b n) u := by
  unfold signedQ
  rw [firEval_bind_ctor (vs := []) rfl (by cases b <;> simp [hp.falseArity, hp.trueArity])]
  rw [evalFinish (ci := if b then ct else cf) (n := n) hp har
    (by simp [IxCC.Src.NatMap.get?_insert_self])
    (by simp [IxCC.Src.NatMap.get?_insert, hm, show 16 ≠ x by omega]) (by omega) (by omega)]
  refine ⟨_, rfl, ?_⟩
  unfold normVal SignedNat.norm
  split
  · exact ⟨cf, rfl, rfl⟩
  · exact ⟨_, by cases b <;> rfl, rfl⟩

private theorem evalEdivQuot {m n : Nat} {ca cb ci cj : CtorInfo} {sa sb : Val} {i j d : Bool}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat m)])) (hca : ca.key = cm.key)
    (hb : ρ.get? 1 = some (.ctor cb [sb, .lit (.nat n)])) (hcb : cb.key = cm.key)
    (hs : ρ.get? 8 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key)
    (ht : ρ.get? 9 = some (.ctor cj [])) (hj : cj.key = if j then ct.key else cf.key)
    (hd : ρ.get? 15 = some (firBoolVal cf ct d)) :
    ∃ u, IxCC.Fir.eval P k ρ J (edivQuot cm cf ct) = .ok u ∧
      Output cm cf ct (SignedNat.norm (!boolEqFO i j) (if d then m/n+1 else m/n)) u := by
  unfold edivQuot
  rw [firEval_jp_nonrec, branchB hp hd]
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [firEval_bind_proj2_1 ha hca, firEval_bind_proj2_1 (v0 := sb) (v1 := .lit (.nat n))
      (by simp [IxCC.Src.NatMap.get?_insert, hb]) hcb]
    rw [firEval_bind_prim (evalRhs_natDiv (m := m) (n := n)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  case' true =>
    rw [firEval_bind_prim (evalRhs_natAdd (m := m/n) (n := 1)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  all_goals
    rw [firEval_jmp_head_nonrec (vs := [_])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl]
    dsimp only [IxCC.Fir.bindAll]
    rw [branch hp (by simp [IxCC.Src.NatMap.get?_insert, hs]) hi]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [branch hp (by simp [IxCC.Src.NatMap.get?_insert, ht]) hj] <;> cases j
  all_goals
    first
    | exact evalSignedQ (b := true) hp har (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide)
    | exact evalSignedQ (b := false) hp har (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide)

private theorem evalEdivTail {m n : Nat} {ca cb ci cj : CtorInfo} {sa : Val} {i j : Bool}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat m)])) (hca : ca.key = cm.key)
    (hb : ρ.get? 1 = some (.ctor cb [.ctor cj [], .lit (.nat n)])) (hcb : cb.key = cm.key)
    (hs : ρ.get? 8 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key)
    (hj : cj.key = if j then ct.key else cf.key) :
    ∃ u, IxCC.Fir.eval P k ρ J (edivTail cm cf ct) = .ok u ∧
      Output cm cf ct (SignedNat.norm (!boolEqFO i j)
        (if i && !Nat.beq (m%n) 0 then m/n+1 else m/n)) u := by
  unfold edivTail
  rw [firEval_bind_proj2_0 hb hcb, firEval_bind_proj2_1 (v0 := sa) (v1 := .lit (.nat m))
    (by simp [IxCC.Src.NatMap.get?_insert, ha]) hca]
  rw [firEval_bind_proj2_1 (v0 := .ctor cj []) (v1 := .lit (.nat n))
    (by simp [IxCC.Src.NatMap.get?_insert, hb]) hcb]
  rw [firEval_bind_prim (evalRhs_natMod (m := m) (n := n)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  let ρ1 := ((((ρ.insert 9 (.ctor cj [])).insert 10 (.lit (.nat m))).insert
    11 (.lit (.nat n))).insert 12 (.lit (.nat (m%n))))
  obtain ⟨ρ2, k2, hd, ev2⟩ := evalAdjust (k := k) (J := J) (ρ := ρ1) (s := 8) (r := 12)
    (x := 13) (t := 44) (j := 2) (n := m%n) (cont := edivQuot cm cf ct)
    hp (by simp [ρ1, IxCC.Src.NatMap.get?_insert, hs]) hi
    (by simp [ρ1, IxCC.Src.NatMap.get?_insert_self])
  rw [ev2]
  exact evalEdivQuot hp har
    ((k2 0 (by decide)).trans (by simpa [ρ1, IxCC.Src.NatMap.get?_insert] using ha)) hca
    ((k2 1 (by decide)).trans (by simpa [ρ1, IxCC.Src.NatMap.get?_insert] using hb)) hcb
    ((k2 8 (by decide)).trans (by simpa [ρ1, IxCC.Src.NatMap.get?_insert] using hs)) hi
    ((k2 9 (by decide)).trans (by simp [ρ1, IxCC.Src.NatMap.get?_insert])) hj hd

theorem firRun_intEmod {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = emodCode cm cf ct)
    {v w : Val} {a b : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a)
    (hw : FirSignedNatVal cm.key cf.key ct.key w b) :
    ∃ u, IxCC.Fir.run P 1 g [v,w] = .ok u ∧ Output cm cf ct (primIntEmod a b) u := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  obtain ⟨cb, sj, hcb, hsj, rfl⟩ := hw
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, emodCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.ctor cb [.ctor sj [], .lit (.nat b.mag)])
  have h0 : ρ.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  have h1 : ρ.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  rw [firEval_bind_proj2_1 h1 hcb, firEval_bind_prim (evalRhs_natBeq hp (m := b.mag) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [branchB (b := Nat.beq b.mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold primIntEmod
  cases Nat.beq b.mag 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let ρ1 := (ρ.insert 2 (.lit (.nat b.mag))).insert 3 (firBoolVal cf ct false)
    have h0' : ρ1.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
      simp [ρ1, IxCC.Src.NatMap.get?_insert, h0]
    have h1' : ρ1.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
      simp [ρ1, IxCC.Src.NatMap.get?_insert, h1]
    obtain ⟨ρ2, k2, hs, ev2⟩ := evalSign (k := 0) (J := []) (x := 4) (j := 0) (t := 21)
      (cont := emodTail cm cf ct) hp (by decide) h0' hca
    rw [ev2]
    exact evalEmodTail hp har ((k2 0 (by decide)).trans h0') hca
      ((k2 1 (by decide)).trans h1') hcb hs (normKey (a := a) hsi)
  · simp only [↓reduceIte]
    exact evalCopyNorm (a := a) hp har (by decide)
      (by simp [IxCC.Src.NatMap.get?_insert, h0]) hca hsi

theorem firRun_intEdiv {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = edivCode cm cf ct)
    {v w : Val} {a b : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a)
    (hw : FirSignedNatVal cm.key cf.key ct.key w b) :
    ∃ u, IxCC.Fir.run P 1 g [v,w] = .ok u ∧ Output cm cf ct (primIntEdiv a b) u := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  obtain ⟨cb, sj, hcb, hsj, rfl⟩ := hw
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, edivCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.ctor cb [.ctor sj [], .lit (.nat b.mag)])
  have h0 : ρ.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  have h1 : ρ.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
    simp [ρ, IxCC.Src.NatMap.get?_insert]
  rw [firEval_bind_proj2_1 h1 hcb, firEval_bind_prim (evalRhs_natBeq hp (m := b.mag) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [branchB (b := Nat.beq b.mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold primIntEdiv
  cases Nat.beq b.mag 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let ρ1 := (ρ.insert 2 (.lit (.nat b.mag))).insert 3 (firBoolVal cf ct false)
    have h0' : ρ1.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
      simp [ρ1, IxCC.Src.NatMap.get?_insert, h0]
    have h1' : ρ1.get? 1 = some (.ctor cb [.ctor sj [], .lit (.nat b.mag)]) := by
      simp [ρ1, IxCC.Src.NatMap.get?_insert, h1]
    obtain ⟨ρ2, k2, hs, ev2⟩ := evalSign (k := 0) (J := []) (x := 4) (j := 0) (t := 49)
      (cont := edivTail cm cf ct) hp (by decide) h0' hca
    rw [ev2]
    exact evalEdivTail hp har ((k2 0 (by decide)).trans h0') hca
      ((k2 1 (by decide)).trans h1') hcb hs (normKey (a := a) hsi) hsj
  · simp only [↓reduceIte]
    exact evalRetZero hp har

private theorem evalRem {m r t : Nat} {d : Bool} {cont : Code} (hp : FirBoolPins P cf ct)
    (hm : ρ.get? 1 = some (.lit (.nat m))) (hr : ρ.get? 9 = some (.lit (.nat r)))
    (hd : ρ.get? 12 = some (firBoolVal cf ct d)) :
    IxCC.Fir.eval P k ρ J (remCode cf ct t cont) =
      IxCC.Fir.eval P k (ρ.insert 13 (.lit (.nat (if d then m-r else r)))) J cont := by
  unfold remCode
  rw [firEval_jp_nonrec, branchB hp hd]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_jmp_head_nonrec (vs := [.lit (.nat r)]) (by simp [IxCC.Fir.evalArgs, Arg.eval, hr]) rfl]
    rfl
  · simp only [↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := r)
      (by simp [Arg.eval, hm]) (by simp [Arg.eval, hr]))]
    rw [firEval_jmp_head_nonrec (vs := [.lit (.nat (m-r))])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    rfl

private theorem evalBalanced {m n t : Nat} {i : Bool} {ca ci : CtorInfo} {sa : Val} {cont : Code}
    (hp : FirBoolPins P cf ct)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat n)])) (hca : ca.key = cm.key)
    (hm : ρ.get? 1 = some (.lit (.nat m)))
    (hs : ρ.get? 7 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key) :
    ∃ ρ' : Env, (∀ u < 8, ρ'.get? u = ρ.get? u) ∧
      ρ'.get? 9 = some (.lit (.nat (n%m))) ∧
      ρ'.get? 13 = some (.lit (.nat (if i && !Nat.beq (n%m) 0 then m-n%m else n%m))) ∧
      IxCC.Fir.eval P k ρ J (balanced cm cf ct t cont) = IxCC.Fir.eval P k ρ' J cont := by
  unfold balanced
  rw [firEval_bind_proj2_1 ha hca, firEval_bind_prim (evalRhs_natMod (m := n) (n := m)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hm]))]
  let ρ1 := (ρ.insert 8 (.lit (.nat n))).insert 9 (.lit (.nat (n%m)))
  have keep (u : Nat) (hu : u < 8) : ρ1.get? u = ρ.get? u := by
    simp [ρ1, IxCC.Src.NatMap.get?_insert, show u ≠ 8 by omega, show u ≠ 9 by omega]
  have hr : ρ1.get? 9 = some (.lit (.nat (n%m))) := by
    simp [ρ1, IxCC.Src.NatMap.get?_insert_self]
  obtain ⟨ρ2, k2, hd, ev2⟩ := evalAdjust (k := k) (J := J) (x := 10) (t := t+1) (j := 2)
    (cont := remCode cf ct t cont) hp ((keep 7 (by decide)).trans hs) hi hr
  have h9 := (k2 9 (by decide)).trans hr
  rw [ev2, evalRem hp ((k2 1 (by decide)).trans ((keep 1 (by decide)).trans hm)) h9 hd]
  refine ⟨_, ?_, by simp [IxCC.Src.NatMap.get?_insert, h9],
    by simp [IxCC.Src.NatMap.get?_insert_self], rfl⟩
  intro u hu
  simp [IxCC.Src.NatMap.get?_insert, show u ≠ 13 by omega, k2 u (by omega), keep u hu]

private theorem evalHalf {m r x : Nat} {f t : Code} (hp : FirBoolPins P cf ct)
    (hm : ρ.get? 1 = some (.lit (.nat m))) (hr : ρ.get? 13 = some (.lit (.nat r))) (hx : 13 < x) :
    ∃ ρ' : Env, (∀ u < x, ρ'.get? u = ρ.get? u) ∧
      IxCC.Fir.eval P k ρ J (halfCode cf ct x f t) =
        IxCC.Fir.eval P k ρ' J (if Nat.ble ((m+1)/2) r then t else f) := by
  unfold halfCode
  rw [firEval_bind_prim (evalRhs_natAdd (m := m) (n := 1) (by simp [Arg.eval, hm]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := m+1) (n := 2)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_prim (evalRhs_natBle hp (m := (m+1)/2) (n := r)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hr, show 13 ≠ x by omega,
      show 13 ≠ x+1 by omega]))]
  rw [branchB (b := Nat.ble ((m+1)/2) r) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  refine ⟨_, ?_, rfl⟩
  intro u hu
  simp [IxCC.Src.NatMap.get?_insert, show u ≠ x by omega, show u ≠ x+1 by omega,
    show u ≠ x+2 by omega]

private theorem evalBmodTail {m r : Nat} (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hm : ρ.get? 1 = some (.lit (.nat m))) (hr : ρ.get? 13 = some (.lit (.nat r))) :
    ∃ u, IxCC.Fir.eval P k ρ J (bmodTail cm cf ct) = .ok u ∧
      Output cm cf ct (if Nat.ble ((m+1)/2) r then SignedNat.norm true (m-r) else ⟨false,r⟩) u := by
  obtain ⟨ρ1, keep, ev1⟩ := evalHalf (k := k) (J := J) (x := 14) (f := retPos cm cf 13 17)
    (t := .bind 19 (.ctor ct []) <| .bind 20 (.prim .natSub [.var 1, .var 13]) <|
      finish cm cf ct 19 20 21) hp hm hr (by decide)
  unfold bmodTail
  rw [ev1]
  cases Nat.ble ((m+1)/2) r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalRetPos hp har ((keep 13 (by decide)).trans hr) (by decide)
  simp only [↓reduceIte]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
  rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := r)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, keep 1 (by decide), hm])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, keep 13 (by decide), hr]))]
  rw [evalFinish (ci := ct) (n := m-r) hp har (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert_self]) (by decide) (by decide)]
  refine ⟨_, rfl, ?_⟩
  unfold normVal SignedNat.norm
  split
  · exact ⟨cf, rfl, rfl⟩
  · exact ⟨ct, rfl, rfl⟩

private theorem evalBdivTail {ag : FunId} {af : Fun} {s0 s1 : IxCC.Fir.Rep} {m r : Nat}
    {q : SignedNat} {v : Val} (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? ag = some af) (hparams : af.params = [(0,s0), (1,s1)])
    (hbody : af.body = addCode cm cf ct)
    (hm : ρ.get? 1 = some (.lit (.nat m))) (hr : ρ.get? 13 = some (.lit (.nat r)))
    (hq : ρ.get? 21 = some v) (hv : Output cm cf ct q v) :
    ∃ u, IxCC.Fir.eval P 1 ρ J (bdivTail cm cf ct ag) = .ok u ∧
      Output cm cf ct (if Nat.ble ((m+1)/2) r then primIntAdd q ⟨false,1⟩ else q) u := by
  obtain ⟨ρ1, keep, ev1⟩ := evalHalf (k := 1) (J := J) (x := 22) (f := .ret (.var 21))
    (t := .bind 25 (.ctor cf []) <| .bind 26 (.ctor cm [.var 25, .lit (.nat 1)]) <|
      .tcall ag [.var 21, .var 26]) hp hm hr (by decide)
  unfold bdivTail
  rw [ev1]
  cases Nat.ble ((m+1)/2) r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨v, firEval_ret_var ((keep 21 (by decide)).trans hq), hv⟩
  simp only [↓reduceIte]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 1)])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) (by simp [har])]
  rw [firEval_tcall (vs := [v, .ctor cm [.ctor cf [], .lit (.nat 1)]])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, keep 21 (by decide), hq])]
  obtain ⟨ci, hi, eq⟩ := hv
  exact firRun_intAdd hp har hfun hparams hbody ⟨cm, ci, rfl, hi, eq⟩ ⟨cm, cf, rfl, rfl, rfl⟩

private theorem evalBdivNorm {ci : CtorInfo} {i : Bool} {q : Nat} {cont : Code}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hs : ρ.get? 7 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key)
    (hq : ρ.get? 17 = some (.lit (.nat q))) :
    ∃ (ρ' : Env) (v : Val), (∀ u < 18, ρ'.get? u = ρ.get? u) ∧
      ρ'.get? 21 = some v ∧ Output cm cf ct (SignedNat.norm i q) v ∧
      IxCC.Fir.eval P k ρ J (bdivNorm cm cf ct cont) = IxCC.Fir.eval P k ρ' J cont := by
  unfold bdivNorm SignedNat.norm
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := q) (n := 0) (by simp [Arg.eval, hq]) rfl)]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity]), firEval_jp_nonrec,
    branchB (b := Nat.beq q 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  cases Nat.beq q 0
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalJumpBool hp.falseArity, firEval_jp_nonrec,
      branchB (b := false) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_ctor (vs := [.ctor ci [], .lit (.nat q)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hs, hq]) (by simp [har])]
  case' true =>
    simp only [↓reduceIte]
    rw [firEval_jmp_head_nonrec (vs := [.ctor ct []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    dsimp only [IxCC.Fir.bindAll]
    rw [firEval_jp_nonrec, branchB (b := true) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 0)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) (by simp [har])]
  all_goals
    rw [firEval_jmp_head_nonrec (vs := [_])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl]
    dsimp only [IxCC.Fir.bindAll]
    refine ⟨_, _, ?_, by simp [IxCC.Src.NatMap.get?_insert_self]; rfl, ?_, rfl⟩
    · intro u hu
      simp [IxCC.Src.NatMap.get?_insert, show u ≠ 18 by omega, show u ≠ 19 by omega,
        show u ≠ 20 by omega, show u ≠ 21 by omega]
    · first | exact ⟨ci, hi, rfl⟩ | exact ⟨cf, rfl, rfl⟩

private theorem evalBdivQuot {ag : FunId} {af : Fun} {s0 s1 : IxCC.Fir.Rep} {m n r : Nat}
    {ca ci : CtorInfo} {sa : Val} {i d : Bool}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? ag = some af) (hparams : af.params = [(0,s0), (1,s1)])
    (hbody : af.body = addCode cm cf ct)
    (ha : ρ.get? 0 = some (.ctor ca [sa, .lit (.nat n)])) (hca : ca.key = cm.key)
    (hm : ρ.get? 1 = some (.lit (.nat m)))
    (hs : ρ.get? 7 = some (.ctor ci [])) (hi : ci.key = if i then ct.key else cf.key)
    (hr : ρ.get? 13 = some (.lit (.nat r))) (hd : ρ.get? 16 = some (firBoolVal cf ct d)) :
    let q := SignedNat.norm i (if d then n/m+1 else n/m)
    ∃ u, IxCC.Fir.eval P 1 ρ J (bdivQuot cm cf ct ag) = .ok u ∧
      Output cm cf ct (if Nat.ble ((m+1)/2) r then primIntAdd q ⟨false,1⟩ else q) u := by
  let q := if d then n/m+1 else n/m
  let ρ1 := ρ.insert 17 (.lit (.nat q))
  have ev1 : IxCC.Fir.eval P 1 ρ J (bdivQuot cm cf ct ag) =
      IxCC.Fir.eval P 1 ρ1 J (bdivNorm cm cf ct (bdivTail cm cf ct ag)) := by
    unfold bdivQuot ρ1 q
    rw [firEval_jp_nonrec, branchB hp hd]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      rw [firEval_bind_proj2_1 ha hca]
      rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := m)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hm]))]
    case' true =>
      rw [firEval_bind_prim (evalRhs_natAdd (m := n/m) (n := 1)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    all_goals
      rw [firEval_jmp_head_nonrec (vs := [_])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl]
      rfl
  obtain ⟨ρ2, v, keep, hq, hv, ev2⟩ := evalBdivNorm (ρ := ρ1) (k := 1) (J := J) (q := q)
    (cont := bdivTail cm cf ct ag) hp har (by simp [ρ1, IxCC.Src.NatMap.get?_insert, hs]) hi
    (by simp [ρ1, IxCC.Src.NatMap.get?_insert_self])
  dsimp only
  rw [ev1, ev2]
  exact evalBdivTail hp har hfun hparams hbody
    ((keep 1 (by decide)).trans (by simp [ρ1, IxCC.Src.NatMap.get?_insert, hm]))
    ((keep 13 (by decide)).trans (by simp [ρ1, IxCC.Src.NatMap.get?_insert, hr])) hq hv

theorem firRun_intBmod {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = bmodCode cm cf ct)
    (m : Nat) {v : Val} {a : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a) :
    ∃ u, IxCC.Fir.run P 1 g [v,.lit (.nat m)] = .ok u ∧ Output cm cf ct (primIntBmod a m) u := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, bmodCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.lit (.nat m))
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := m) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [branchB (b := Nat.beq m 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold primIntBmod
  cases Nat.beq m 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let ρ1 := ρ.insert 2 (firBoolVal cf ct false)
    have h0 : ρ1.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
      simp [ρ1, ρ, IxCC.Src.NatMap.get?_insert]
    have h1 : ρ1.get? 1 = some (.lit (.nat m)) := by
      simp [ρ1, ρ, IxCC.Src.NatMap.get?_insert]
    let tail := bmodTail cm cf ct
    obtain ⟨ρ2, k2, hs, ev2⟩ := evalSign (k := 0) (J := []) (x := 3) (j := 0) (t := 31)
      (cont := balanced cm cf ct 25 tail) hp (by decide) h0 hca
    have ha := (k2 0 (by decide)).trans h0
    have hm := (k2 1 (by decide)).trans h1
    have hi := normKey (a := a) hsi
    obtain ⟨ρ3, k3, h9, hr, ev3⟩ := evalBalanced (k := 0) (J := []) (t := 25) (cont := tail)
      hp ha hca hm hs hi
    rw [ev2, ev3]
    exact evalBmodTail hp har ((k3 1 (by decide)).trans hm) hr
  · simp only [↓reduceIte]
    exact evalCopyNorm (a := a) hp har (by decide)
      (by simp [IxCC.Src.NatMap.get?_insert]) hca hsi

theorem firRun_intBdiv {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : BdivBody P cm cf ct fd.body)
    (m : Nat) {v : Val} {a : SignedNat} (hv : FirSignedNatVal cm.key cf.key ct.key v a) :
    ∃ u, IxCC.Fir.run P 2 g [v,.lit (.nat m)] = .ok u ∧ Output cm cf ct (primIntBdiv a m) u := by
  obtain ⟨ca, si, hca, hsi, rfl⟩ := hv
  obtain ⟨ag, af, _, _, hbody, hg, hpa, hba⟩ := hbody
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, bdivCode]
  let ρ : Env := (IxCC.Src.NatMap.leaf.insert 0 (.ctor ca [.ctor si [], .lit (.nat a.mag)])).insert
    1 (.lit (.nat m))
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := m) (n := 0)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [branchB (b := Nat.beq m 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold primIntBdiv
  cases Nat.beq m 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let ρ1 := ρ.insert 2 (firBoolVal cf ct false)
    have h0 : ρ1.get? 0 = some (.ctor ca [.ctor si [], .lit (.nat a.mag)]) := by
      simp [ρ1, ρ, IxCC.Src.NatMap.get?_insert]
    have h1 : ρ1.get? 1 = some (.lit (.nat m)) := by
      simp [ρ1, ρ, IxCC.Src.NatMap.get?_insert]
    let tail := adjustCode cf ct 7 9 14 36 5 (bdivQuot cm cf ct ag)
    obtain ⟨ρ2, k2, hs, ev2⟩ := evalSign (k := 1) (J := []) (x := 3) (j := 0) (t := 47)
      (cont := balanced cm cf ct 41 tail) hp (by decide) h0 hca
    have ha := (k2 0 (by decide)).trans h0
    have hm := (k2 1 (by decide)).trans h1
    have hi := normKey (a := a) hsi
    obtain ⟨ρ3, k3, h9, hr, ev3⟩ := evalBalanced (k := 1) (J := []) (t := 41) (cont := tail)
      hp ha hca hm hs hi
    rw [ev2, ev3]
    obtain ⟨ρ4, k4, hd, ev4⟩ := evalAdjust (k := 1) (J := []) (x := 14) (t := 36) (j := 5)
      (cont := bdivQuot cm cf ct ag) hp ((k3 7 (by decide)).trans hs) hi h9
    unfold tail
    rw [ev4]
    exact evalBdivQuot hp har hg hpa hba
      ((k4 0 (by decide)).trans ((k3 0 (by decide)).trans ha)) hca
      ((k4 1 (by decide)).trans ((k3 1 (by decide)).trans hm))
      ((k4 7 (by decide)).trans ((k3 7 (by decide)).trans hs)) hi
      ((k4 13 (by decide)).trans hr) hd
  · simp only [↓reduceIte]
    exact evalRetZero hp har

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

open KernelPrimSpec (RepLimbs)

omit [Field F] [DecidableEq F] in
private theorem findSuffixDiv {env1 env2 : Environment F Nat} {x : String}
    (h : ∀ p ∈ env1, p.1 ≠ x) :
    (env1 ++ env2).find? (·.1 == x) = env2.find? (·.1 == x) := by
  rw [List.find?_append, List.find?_eq_none.mpr
    (fun p hp => by simp [beq_false_of_ne (h p hp)])]
  rfl

private theorem limbSound {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm mNm : String} {slope slack : Nat} {rInt rLimb : BigRep}
    {opFn : Ix.Kernel.SignedNat → Nat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (matchA : Matches iA cm cf ct)
    (norm : ∀ a m, SignedNat.norm (opFn a m).neg (opFn a m).mag = opFn a m)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hOpContract : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
      EvalFn world chipOp [va, pm] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a m) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (run : ∀ vA a m, iA.firSignedNat vA a →
      ∃ u, (∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok u) ∧
        Output cm cf ct (opFn a m) u) :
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
    have hplain : isPlainExpr (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr, lIn.isPlain_unwrap]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (mNm, w1)] _ (by simp) h1 evBody
    let envA := pfxA ++ [(aNm, w0), (mNm, w1)]
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envA _ evWrap
    obtain ⟨_, vArgA, vArgM, hA, hM, _, evArgA, evArgM, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envA.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envA]
      rw [findSuffixDiv (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkM : envA.find? (·.1 == mNm) = some (mNm, w1) := by
      dsimp only [envA]
      rw [findSuffixDiv (x := mNm) (fun p hp hEq => hFreshM (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne ham]
    obtain ⟨rfl, hrA⟩ := hEvalA envA (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨extM, m, rfl, hmRep⟩ := lIn.eval_unwrap mNm envA hLkM h2 evArgM.toEvalExpr
    obtain ⟨_, hrOut⟩ := hOpContract a m vArgA vArgM hM vRaw h1'
      (KernelPrimSpec.repIntRaw_mono extM hrA) hmRep calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    obtain ⟨u, hu, out⟩ := run _ a m hfa
    rw [matchA.canonical _ (norm a m)] at hbtvrOut
    exact ⟨u, hu, matchA.output out hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

private theorem normFalse (n : Nat) : SignedNat.norm false n = ⟨false,n⟩ := by
  cases n <;> rfl

private theorem normIte {p : Prop} [Decidable p] {a b : SignedNat}
    (ha : SignedNat.norm a.neg a.mag = a) (hb : SignedNat.norm b.neg b.mag = b) :
    SignedNat.norm (if p then a else b).neg (if p then a else b).mag = (if p then a else b) := by
  split <;> assumption

private theorem normEmod (a : SignedNat) (b : SignedNat) :
    SignedNat.norm (primIntEmod a b).neg (primIntEmod a b).mag = primIntEmod a b := by
  unfold primIntEmod
  split
  · exact normTwice _ _
  · dsimp only
    apply normIte
    · exact normFalse _
    · exact normFalse _

theorem intEmod {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm bNm : String} {slope slack : Nat}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = emodCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine binarySound (opFn := primIntEmod) iA hiA normEmod hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEmod_raw hwf hParam hRet ?_
  intro v w a b hv hw
  obtain ⟨u, hu, out⟩ := firRun_intEmod hp har hfun hparams hbody (hiA.input _ _ hv) (hiA.input _ _ hw)
  exact ⟨u, ⟨1, hSlack, hu⟩, out⟩

private theorem normEdiv (a : SignedNat) (b : SignedNat) :
    SignedNat.norm (primIntEdiv a b).neg (primIntEdiv a b).mag = primIntEdiv a b := by
  unfold primIntEdiv
  split
  · exact normFalse 0
  · exact normTwice _ _

theorem intEdiv {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm bNm : String} {slope slack : Nat}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = edivCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine binarySound (opFn := primIntEdiv) iA hiA normEdiv hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEdiv_raw hwf hParam hRet ?_
  intro v w a b hv hw
  obtain ⟨u, hu, out⟩ := firRun_intEdiv hp har hfun hparams hbody (hiA.input _ _ hv) (hiA.input _ _ hw)
  exact ⟨u, ⟨1, hSlack, hu⟩, out⟩

private theorem normBmod (a : SignedNat) (m : Nat) :
    SignedNat.norm (primIntBmod a m).neg (primIntBmod a m).mag = primIntBmod a m := by
  unfold primIntBmod
  split
  · exact normTwice _ _
  · dsimp only
    apply normIte
    · exact normTwice _ _
    · exact normFalse _

theorem intBmod {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm mNm : String} {slope slack : Nat} {rLimb : BigRep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = bmodCode cm cf ct)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine limbSound (opFn := primIntBmod) iA lIn hiA normBmod ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBmod_raw hwf hParam hRet ?_
  intro v a m hv
  obtain ⟨u, hu, out⟩ := firRun_intBmod hp har hfun hparams hbody m (hiA.input _ _ hv)
  exact ⟨u, ⟨1, hSlack, hu⟩, out⟩

private theorem normBdiv (a : SignedNat) (m : Nat) :
    SignedNat.norm (primIntBdiv a m).neg (primIntBdiv a m).mag = primIntBdiv a m := by
  unfold primIntBdiv
  split
  · exact normFalse 0
  · dsimp only
    apply normIte
    · exact normAdd _ _
    · exact normTwice _ _

theorem intBdiv {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {aNm mNm : String} {slope slack : Nat} {rLimb : BigRep}
    (hSlack : 2 ≤ slack) (hp : FirBoolPins P cf ct) (har : cm.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : BdivBody P cm cf ct fd.body)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hiA : Matches iA cm cf ct)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    : BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine limbSound (opFn := primIntBdiv) iA lIn hiA normBdiv ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBdiv_raw hwf hParam hRet ?_
  intro v a m hv
  obtain ⟨u, hu, out⟩ := firRun_intBdiv hp har hfun hparams hbody m (hiA.input _ _ hv)
  exact ⟨u, ⟨2, hSlack, hu⟩, out⟩

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intEdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intEdiv

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intEmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intEmod

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intBmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intBmod

/-- info: 'IxCC.AiurBackend.StreamIntCalls.intBdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intBdiv

end IxCC.AiurBackend.StreamIntCalls
