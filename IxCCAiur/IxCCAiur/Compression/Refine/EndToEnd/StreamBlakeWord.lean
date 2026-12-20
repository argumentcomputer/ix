import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeStack

/-! The linked BLAKE3 reader reduces each input literal modulo 256.
Each one-word read returns a count and the unconsumed byte list.
Four sequential calls fill one quarter of the compression input. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program CtorInfo Val Code Arg Env)
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear
open CertifiedBindings23Concrete CodecBytesBoundSound StreamElimStageB

variable {P : Program} {l : Layout} {ρ : Env} {cn cc : CtorInfo}

inductive Bytes (l : Layout) : ByteList → Val → Prop where
  | nil {ci : CtorInfo} (hk : ci.key = l.cn.key) : Bytes l .nil (.ctor ci [])
  | cons {ci : CtorInfo} (hk : ci.key = l.cc.key) {b : Nat} {bs : ByteList} {v : Val}
      (hv : Bytes l bs v) : Bytes l (.cons b bs) (.ctor ci [.lit (.nat b), v])

private def pop (cn cc : CtorInfo) (s x : Nat) (no yes : Code) : Code :=
  .case s [.mk cn.key no, .mk cc.key <|
    .bind x (.proj s cc.key 0) <| .bind (x+1) (.proj s cc.key 1) yes] none

private def pack (l h x : Nat) (cont : Code) : Code :=
  .bind x (.prim .natMul [.lit (.nat 256), .var h]) <|
  .bind (x+1) (.prim .natAdd [.var l, .var x]) cont

private theorem popNil {k : Nat} {J : List IxCC.Fir.JEntry} {c : CtorInfo} {s x : Nat} {no yes : Code}
    (hk : c.key = cn.key) (hs : ρ.get? s = some (.ctor c [])) :
    IxCC.Fir.eval P k ρ J (pop cn cc s x no yes) = IxCC.Fir.eval P k ρ J no := by
  unfold pop
  rw [← hk]
  exact firEval_case_byteList_nil hs

private theorem popCons {k : Nat} {J : List IxCC.Fir.JEntry} {c : CtorInfo} {s x b : Nat} {no yes : Code} {v : Val}
    (hne : cn.key ≠ cc.key) (hsx : s ≠ x) (hk : c.key = cc.key)
    (hs : ρ.get? s = some (.ctor c [.lit (.nat b), v])) :
    IxCC.Fir.eval P k ρ J (pop cn cc s x no yes) =
      IxCC.Fir.eval P k ((ρ.insert x (.lit (.nat b))).insert (x+1) v) J yes := by
  unfold pop
  rw [← hk] at hne ⊢
  rw [firEval_case_byteList_cons hne hs, firEval_bind_proj2_0 hs rfl]
  rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := v)
    (by simp [IxCC.Src.NatMap.get?_insert, hsx, hs]) rfl]

private theorem evalPack {k : Nat} {J : List IxCC.Fir.JEntry} {l h x a b : Nat} {cont : Code} (hlx : l ≠ x)
    (hl : ρ.get? l = some (.lit (.nat a))) (hh : ρ.get? h = some (.lit (.nat b))) :
    IxCC.Fir.eval P k ρ J (pack l h x cont) =
      IxCC.Fir.eval P k ((ρ.insert x (.lit (.nat (256*b)))).insert
        (x+1) (.lit (.nat (a+256*b)))) J cont := by
  unfold pack
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b) rfl (by simp [Arg.eval, hh]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a) (n := 256*b)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hlx, hl])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]

private def byteMod (x y : Nat) (cont : Code) : Code :=
  .bind y (.prim .natMod [.var x, .lit (.nat 256)]) cont

private theorem evalByteMod {k : Nat} {J : List IxCC.Fir.JEntry} {x y b : Nat} {cont : Code}
    (h : ρ.get? x = some (.lit (.nat b))) :
    IxCC.Fir.eval P k ρ J (byteMod x y cont) =
      IxCC.Fir.eval P k (ρ.insert y (.lit (.nat (b%256)))) J cont := by
  unfold byteMod
  rw [firEval_bind_prim (evalRhs_natMod (m := b) (n := 256) (by simp [Arg.eval,h]) rfl)]

private def endWord (l : Layout) (x n : Nat) (a : Arg) : Code :=
  .bind x (.ctor l.cn []) <|
    .bind (x+1) (.ctor l.cw [a, .lit (.nat n), .var x]) (.ret (.var (x+1)))

private theorem evalEndWord {x n w : Nat} {a : Arg} (hp : Pins P l)
    (h : a.eval (ρ.insert x (.ctor l.cn [])) = some (.lit (.nat w))) :
    IxCC.Fir.eval P 0 ρ [] (endWord l x n a) =
      .ok (.ctor l.cw [.lit (.nat w), .lit (.nat n), .ctor l.cn []]) := by
  unfold endWord
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.cn])]
  rw [firEval_bind_ctor (vs := [.lit (.nat w), .lit (.nat n), .ctor l.cn []])
    (by rw [IxCC.Fir.evalArgs, h]; simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    (by simp [hp.cw])]
  exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)

def wordCode (l : Layout) : Code :=
  pop l.cn l.cc 0 3 (endWord l 1 0 (.lit (.nat 0))) <|
  pop l.cn l.cc 4 8 (byteMod 3 5 (endWord l 6 1 (.var 5))) <|
  pop l.cn l.cc 9 16 (byteMod 3 10 <| byteMod 8 11 <|
    pack 10 11 12 (endWord l 14 2 (.var 13))) <|
  pop l.cn l.cc 17 27 (byteMod 3 18 <| byteMod 8 19 <| byteMod 16 20 <|
    pack 19 20 21 <| pack 18 22 23 (endWord l 25 3 (.var 24))) <|
  byteMod 3 29 <| byteMod 8 30 <| byteMod 16 31 <| byteMod 27 32 <|
  pack 31 32 33 <| pack 30 34 35 <| pack 29 36 37 <|
    .bind 39 (.ctor l.cw [.var 38, .lit (.nat 4), .var 28]) (.ret (.var 39))

set_option maxHeartbeats 1000000 in
theorem takeWord {v : Val} {bs : ByteList} (hp : Pins P l)
    (hb : Body P l.take [0] (wordCode l)) (hv : Bytes l bs v) :
    ∃ v', Bytes l (takeWord4 bs).rest v' ∧ IxCC.Fir.run P 1 l.take [v] =
      .ok (.ctor l.cw [.lit (.nat (takeWord4 bs).word), .lit (.nat (takeWord4 bs).count), v']) := by
  rw [hb.expand rfl]
  dsimp only [IxCC.Fir.bindAll, wordCode]
  cases hv with
  | nil hk =>
    rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
    refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
    exact evalEndWord (w := 0) hp rfl
  | @cons _ hk b0 _ _ hv =>
    rw [popCons hp.ne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
    cases hv with
    | nil hk =>
      rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
      refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
      exact evalEndWord (w := b0%256) hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    | @cons _ hk b1 _ _ hv =>
      rw [popCons hp.ne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      cases hv with
      | nil hk =>
        rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
        rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
        rw [evalPack (a := b0%256) (b := b1%256) (by decide)
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
        refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
        exact evalEndWord (w := b0%256 + 256 * (b1%256)) hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      | @cons _ hk b2 _ _ hv =>
        rw [popCons hp.ne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        cases hv with
        | nil hk =>
          rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b2) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b1%256) (b := b2%256) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b0%256) (b := b1%256 + 256 * (b2%256)) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
          exact evalEndWord (w := b0%256 + 256 * (b1%256 + 256 * (b2%256))) hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        | @cons _ hk b3 _ _ hv =>
          rw [popCons hp.ne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b2) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b3) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b2%256) (b := b3%256) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b1%256) (b := b2%256 + 256 * (b3%256)) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b0%256) (b := b1%256 + 256 * (b2%256 + 256 * (b3%256))) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          refine ⟨_, hv, ?_⟩
          rw [firEval_bind_ctor (vs := [_, _, _])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl,rfl⟩)
            (by simp [hp.cw])]
          exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)

def quadCode (l : Layout) (t x : Nat) (cont : Code) : Code :=
  .bind t (.call l.take [.var x]) <|
  .bind (t+1) (.proj t l.cw.key 2) <|
  .bind (t+2) (.call l.take [.var (t+1)]) <|
  .bind (t+3) (.proj (t+2) l.cw.key 2) <|
  .bind (t+4) (.call l.take [.var (t+3)]) <|
  .bind (t+5) (.proj (t+4) l.cw.key 2) <|
  .bind (t+6) (.call l.take [.var (t+5)]) <|
  .bind (t+7) (.proj t l.cw.key 0) <|
  .bind (t+8) (.proj (t+2) l.cw.key 0) <|
  .bind (t+9) (.proj (t+4) l.cw.key 0) <|
  .bind (t+10) (.proj (t+6) l.cw.key 0) <|
  .bind (t+11) (.proj t l.cw.key 1) <|
  .bind (t+12) (.proj (t+2) l.cw.key 1) <|
  .bind (t+13) (.prim .natAdd [.var (t+11), .var (t+12)]) <|
  .bind (t+14) (.proj (t+4) l.cw.key 1) <|
  .bind (t+15) (.prim .natAdd [.var (t+13), .var (t+14)]) <|
  .bind (t+16) (.proj (t+6) l.cw.key 1) <|
  .bind (t+17) (.prim .natAdd [.var (t+15), .var (t+16)]) <|
    .bind (t+18) (.proj (t+6) l.cw.key 2) cont

private theorem wordField {k x y i : Nat} {w : Word4Res} {v a : Val} {cont : Code}
    (h : ρ.get? x = some (.ctor l.cw [.lit (.nat w.word), .lit (.nat w.count), v]))
    (hi : ([.lit (.nat w.word), .lit (.nat w.count), v] : List Val)[i]? = some a) :
    IxCC.Fir.eval P k ρ [] (.bind y (.proj x l.cw.key i) cont) =
      IxCC.Fir.eval P k (ρ.insert y a) [] cont :=
  firEval_bind_proj h rfl hi

set_option maxHeartbeats 3000000 in
theorem takeQuad {k t x : Nat} {v : Val} {bs : ByteList} {cont : Code}
    (hp : Pins P l) (hb : Body P l.take [0] (wordCode l)) (hk : 1 ≤ k) (_hx : x < t)
    (hs : ρ.get? x = some v) (hv : Bytes l bs v) :
    ∃ (ρ' : Env) (v' : Val), Bytes l (takeQuad16 bs).rest v' ∧
      (∀ z, z < t → ρ'.get? z = ρ.get? z) ∧
      ρ'.get? (t+7) = some (.lit (.nat (takeQuad16 bs).w0)) ∧
      ρ'.get? (t+8) = some (.lit (.nat (takeQuad16 bs).w1)) ∧
      ρ'.get? (t+9) = some (.lit (.nat (takeQuad16 bs).w2)) ∧
      ρ'.get? (t+10) = some (.lit (.nat (takeQuad16 bs).w3)) ∧
      ρ'.get? (t+17) = some (.lit (.nat (takeQuad16 bs).len)) ∧
      ρ'.get? (t+18) = some v' ∧
      IxCC.Fir.eval P k ρ [] (quadCode l t x cont) = IxCC.Fir.eval P k ρ' [] cont := by
  unfold quadCode
  let a := takeWord4 bs
  let b := takeWord4 a.rest
  let c := takeWord4 b.rest
  let d := takeWord4 c.rest
  obtain ⟨v0, hv0, run0⟩ := takeWord hp hb hv
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, hs])
    ((IxCC.Fir.run_mono P _ _).ok hk run0)]
  rw [wordField (w := a) (v := v0) (a := v0)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v1, hv1, run1⟩ := takeWord hp hb hv0
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    ((IxCC.Fir.run_mono P _ _).ok hk run1)]
  rw [wordField (w := b) (v := v1) (a := v1)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v2, hv2, run2⟩ := takeWord hp hb hv1
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    ((IxCC.Fir.run_mono P _ _).ok hk run2)]
  rw [wordField (w := c) (v := v2) (a := v2)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v3, hv3, run3⟩ := takeWord hp hb hv2
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    ((IxCC.Fir.run_mono P _ _).ok hk run3)]
  rw [wordField (w := a) (v := v0) (a := .lit (.nat a.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := b) (v := v1) (a := .lit (.nat b.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := c) (v := v2) (a := .lit (.nat c.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := d) (v := v3) (a := .lit (.nat d.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := a) (v := v0) (a := .lit (.nat a.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := b) (v := v1) (a := .lit (.nat b.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count) (n := b.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := c) (v := v2) (a := .lit (.nat c.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count + b.count) (n := c.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := d) (v := v3) (a := .lit (.nat d.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count + b.count + c.count) (n := d.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := d) (v := v3) (a := v3)
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  refine ⟨_, v3, hv3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro z hz
    repeat rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
  all_goals simp [IxCC.Src.NatMap.get?_insert, takeQuad16, a, b, c, d]

/-- info: 'IxCC.AiurBackend.StreamBlake.takeQuad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeQuad

private def endWordJump (l : Layout) (j w n : Nat) (a : Arg) : Code :=
  .bind w (.ctor l.cn []) <|
    .bind (w+1) (.ctor l.cw [a, .lit (.nat n), .var w]) (.jmp j [.var (w+1)])

private theorem evalEndWordJump {k j y w n word : Nat} {a : Arg} {ρ0 : Env}
    {J : List IxCC.Fir.JEntry} {cont : Code} (hp : Pins P l)
    (h : a.eval (ρ.insert w (.ctor l.cn [])) = some (.lit (.nat word))) :
    IxCC.Fir.eval P k ρ
      ({ id := j, charged := false, env := ρ0, params := [y], body := cont, isRec := false } :: J)
      (endWordJump l j w n a) =
      IxCC.Fir.eval P k (ρ0.insert y (.ctor l.cw [.lit (.nat word), .lit (.nat n), .ctor l.cn []])) J cont := by
  unfold endWordJump
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.cn])]
  rw [firEval_bind_ctor (vs := [.lit (.nat word), .lit (.nat n), .ctor l.cn []])
    (by rw [IxCC.Fir.evalArgs, h]; simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
    (by simp [hp.cw])]
  rw [firEval_jmp_head_nonrec (vs := [.ctor l.cw [.lit (.nat word), .lit (.nat n), .ctor l.cn []]])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
  rfl

def wordJumpCode (l : Layout) (j x w : Nat) : Code :=
  pop l.cn l.cc x (w+2) (endWordJump l j w 0 (.lit (.nat 0))) <|
  pop l.cn l.cc (w+3) (w+7) (byteMod (w+2) (w+4) (endWordJump l j (w+5) 1 (.var (w+4)))) <|
  pop l.cn l.cc (w+8) (w+15) (byteMod (w+2) (w+9) <| byteMod (w+7) (w+10) <|
    pack (w+9) (w+10) (w+11) (endWordJump l j (w+13) 2 (.var (w+12)))) <|
  pop l.cn l.cc (w+16) (w+26) (byteMod (w+2) (w+17) <| byteMod (w+7) (w+18) <| byteMod (w+15) (w+19) <|
    pack (w+18) (w+19) (w+20) <| pack (w+17) (w+21) (w+22) (endWordJump l j (w+24) 3 (.var (w+23)))) <|
  byteMod (w+2) (w+28) <| byteMod (w+7) (w+29) <| byteMod (w+15) (w+30) <| byteMod (w+26) (w+31) <|
  pack (w+30) (w+31) (w+32) <| pack (w+29) (w+33) (w+34) <| pack (w+28) (w+35) (w+36) <|
    .bind (w+38) (.ctor l.cw [.var (w+37), .lit (.nat 4), .var (w+27)]) (.jmp j [.var (w+38)])

set_option maxHeartbeats 1500000 in
theorem evalWordJump {k j x y w : Nat} {J : List IxCC.Fir.JEntry} {v : Val} {bs : ByteList}
    {cont : Code} (hp : Pins P l) (hx : x < w) (hs : ρ.get? x = some v) (hv : Bytes l bs v) :
    ∃ v', Bytes l (takeWord4 bs).rest v' ∧
      IxCC.Fir.eval P k ρ J (.jp j [y] false cont (wordJumpCode l j x w)) =
        IxCC.Fir.eval P k
          (ρ.insert y (.ctor l.cw [.lit (.nat (takeWord4 bs).word), .lit (.nat (takeWord4 bs).count), v']))
          J cont := by
  rw [firEval_jp_nonrec]
  unfold wordJumpCode
  cases hv with
  | nil hk =>
    rw [popNil hk hs]
    refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
    exact evalEndWordJump (word := 0) hp rfl
  | @cons _ hk b0 _ _ hv =>
    rw [popCons hp.ne (by omega) hk hs]
    cases hv with
    | nil hk =>
      rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
      refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
      exact evalEndWordJump (word := b0%256) hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    | @cons _ hk b1 _ _ hv =>
      rw [popCons hp.ne (by omega) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      cases hv with
      | nil hk =>
        rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
        rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
        rw [evalPack (a := b0%256) (b := b1%256) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
        refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
        exact evalEndWordJump (word := b0%256 + 256 * (b1%256)) hp
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
      | @cons _ hk b2 _ _ hv =>
        rw [popCons hp.ne (by omega) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        cases hv with
        | nil hk =>
          rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b2) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b1%256) (b := b2%256) (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b0%256) (b := b1%256 + 256 * (b2%256)) (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          refine ⟨.ctor l.cn [], .nil rfl, ?_⟩
          exact evalEndWordJump (word := b0%256 + 256 * (b1%256 + 256 * (b2%256))) hp
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        | @cons _ hk b3 _ v3 hv =>
          rw [popCons hp.ne (by omega) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalByteMod (b := b0) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b1) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b2) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalByteMod (b := b3) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b2%256) (b := b3%256) (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b1%256) (b := b2%256 + 256 * (b3%256)) (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b0%256) (b := b1%256 + 256 * (b2%256 + 256 * (b3%256))) (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          refine ⟨v3, hv, ?_⟩
          rw [firEval_bind_ctor (vs := [_, _, _])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl,rfl⟩)
            (by simp [hp.cw])]
          rw [firEval_jmp_head_nonrec
            (vs := [.ctor l.cw [.lit (.nat (b0%256 + 256 * (b1%256 + 256 * (b2%256 + 256 * (b3%256))))),
              .lit (.nat 4), v3]])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
          rfl

def quadCodeInline (l : Layout) (j t x w : Nat) (cont : Code) : Code :=
  .jp j [t] false
    (.bind (t+1) (.proj t l.cw.key 2) <|
     .jp (j+1) [t+2] false
       (.bind (t+3) (.proj (t+2) l.cw.key 2) <|
        .jp (j+2) [t+4] false
          (.bind (t+5) (.proj (t+4) l.cw.key 2) <|
           .jp (j+3) [t+6] false
             (.bind (t+7) (.proj t l.cw.key 0) <|
              .bind (t+8) (.proj (t+2) l.cw.key 0) <|
              .bind (t+9) (.proj (t+4) l.cw.key 0) <|
              .bind (t+10) (.proj (t+6) l.cw.key 0) <|
              .bind (t+11) (.proj t l.cw.key 1) <|
              .bind (t+12) (.proj (t+2) l.cw.key 1) <|
              .bind (t+13) (.prim .natAdd [.var (t+11), .var (t+12)]) <|
              .bind (t+14) (.proj (t+4) l.cw.key 1) <|
              .bind (t+15) (.prim .natAdd [.var (t+13), .var (t+14)]) <|
              .bind (t+16) (.proj (t+6) l.cw.key 1) <|
              .bind (t+17) (.prim .natAdd [.var (t+15), .var (t+16)]) <|
              .bind (t+18) (.proj (t+6) l.cw.key 2) cont)
             (wordJumpCode l (j+3) (t+5) (w - 3 * 39)))
          (wordJumpCode l (j+2) (t+3) (w - 2 * 39)))
       (wordJumpCode l (j+1) (t+1) (w - 39)))
    (wordJumpCode l j x w)

set_option maxHeartbeats 3000000 in
theorem takeQuadInline {k j t x w : Nat} {v : Val} {bs : ByteList} {cont : Code}
    (hp : Pins P l) (hx : x < t) (hw : t + 18 < w - 3 * 39)
    (hs : ρ.get? x = some v) (hv : Bytes l bs v) :
    ∃ (ρ' : Env) (v' : Val), Bytes l (takeQuad16 bs).rest v' ∧
      (∀ z, z < t → ρ'.get? z = ρ.get? z) ∧
      ρ'.get? (t+7) = some (.lit (.nat (takeQuad16 bs).w0)) ∧
      ρ'.get? (t+8) = some (.lit (.nat (takeQuad16 bs).w1)) ∧
      ρ'.get? (t+9) = some (.lit (.nat (takeQuad16 bs).w2)) ∧
      ρ'.get? (t+10) = some (.lit (.nat (takeQuad16 bs).w3)) ∧
      ρ'.get? (t+17) = some (.lit (.nat (takeQuad16 bs).len)) ∧
      ρ'.get? (t+18) = some v' ∧
      IxCC.Fir.eval P k ρ [] (quadCodeInline l j t x w cont) = IxCC.Fir.eval P k ρ' [] cont := by
  unfold quadCodeInline
  let a := takeWord4 bs
  let b := takeWord4 a.rest
  let c := takeWord4 b.rest
  let d := takeWord4 c.rest
  obtain ⟨v0, hv0, e0⟩ := evalWordJump (J := []) (j := j) (x := x) (y := t) (w := w) hp (by omega) hs hv
  rw [e0]
  rw [wordField (w := a) (v := v0) (a := v0)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v1, hv1, e1⟩ := evalWordJump (J := []) (j := j+1) (x := t+1) (y := t+2) (w := w - 39) hp (by omega)
    (IxCC.Src.NatMap.get?_insert_self _ _ _) hv0
  rw [e1]
  rw [wordField (w := b) (v := v1) (a := v1)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v2, hv2, e2⟩ := evalWordJump (J := []) (j := j+2) (x := t+3) (y := t+4) (w := w - 2 * 39) hp (by omega)
    (IxCC.Src.NatMap.get?_insert_self _ _ _) hv1
  rw [e2]
  rw [wordField (w := c) (v := v2) (a := v2)
    (by simp [IxCC.Src.NatMap.get?_insert_self]; exact ⟨rfl,rfl⟩) rfl]
  obtain ⟨v3, hv3, e3⟩ := evalWordJump (J := []) (j := j+3) (x := t+5) (y := t+6) (w := w - 3 * 39) hp (by omega)
    (IxCC.Src.NatMap.get?_insert_self _ _ _) hv2
  rw [e3]
  rw [wordField (w := a) (v := v0) (a := .lit (.nat a.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := b) (v := v1) (a := .lit (.nat b.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := c) (v := v2) (a := .lit (.nat c.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := d) (v := v3) (a := .lit (.nat d.word))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := a) (v := v0) (a := .lit (.nat a.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [wordField (w := b) (v := v1) (a := .lit (.nat b.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count) (n := b.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := c) (v := v2) (a := .lit (.nat c.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count + b.count) (n := c.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := d) (v := v3) (a := .lit (.nat d.count))
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a.count + b.count + c.count) (n := d.count)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [wordField (w := d) (v := v3) (a := v3)
    (by simp [IxCC.Src.NatMap.get?_insert]; exact ⟨rfl,rfl⟩) rfl]
  refine ⟨_, v3, hv3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro z hz
    repeat rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
  all_goals simp [IxCC.Src.NatMap.get?_insert, takeQuad16, a, b, c, d]

/-- info: 'IxCC.AiurBackend.StreamBlake.takeQuadInline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeQuadInline

end IxCC.AiurBackend.StreamBlake
