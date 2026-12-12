import IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

/-! # Eight joined word readers in the generated address decoder

Each nonrecursive join receives a success bit, a natural number, and a
suffix. On failure the inner routine rebuilds the short suffix, so we
track only its constructor keys. The final failure arm returns the
original input verbatim. No byte range assumption is required.
-/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamAddrCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete CertifiedBindingsCodecBytes
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

private def readByte (cn cc : CtorInfo) (x a : Nat) (fail cont : Code) : Code :=
  .case x [.mk cn.key fail, .mk cc.key <|
    .bind a (.proj x cc.key 0) <| .bind (a+1) (.proj x cc.key 1) cont] none

private def fail (cf cw : CtorInfo) (j t x : Nat) : Code :=
  .bind t (.ctor cf []) <|
  .bind (t+1) (.ctor cw [.var t, .lit (.nat 0), .var x]) <|
  .jmp j [.var (t+1)]

/-- Read four list elements and jump to the supplied word continuation. -/
def readWord (cn cc cf ct cw : CtorInfo) (j x t : Nat) : Code :=
  readByte cn cc x (t+2) (fail cf cw j t x) <|
  readByte cn cc (t+3) (t+7)
    (.bind (t+4) (.ctor cc [.var (t+2), .var (t+3)]) (fail cf cw j (t+5) (t+4))) <|
  readByte cn cc (t+8) (t+13)
    (.bind (t+9) (.ctor cc [.var (t+7), .var (t+8)]) <|
     .bind (t+10) (.ctor cc [.var (t+2), .var (t+9)]) (fail cf cw j (t+11) (t+10))) <|
  readByte cn cc (t+14) (t+20)
    (.bind (t+15) (.ctor cc [.var (t+13), .var (t+14)]) <|
     .bind (t+16) (.ctor cc [.var (t+7), .var (t+15)]) <|
     .bind (t+17) (.ctor cc [.var (t+2), .var (t+16)]) (fail cf cw j (t+18) (t+17))) <|
  .bind (t+22) (.ctor ct []) <|
  .bind (t+23) (.prim .natMul [.lit (.nat 256), .var (t+20)]) <|
  .bind (t+24) (.prim .natAdd [.var (t+13), .var (t+23)]) <|
  .bind (t+25) (.prim .natMul [.lit (.nat 256), .var (t+24)]) <|
  .bind (t+26) (.prim .natAdd [.var (t+7), .var (t+25)]) <|
  .bind (t+27) (.prim .natMul [.lit (.nat 256), .var (t+26)]) <|
  .bind (t+28) (.prim .natAdd [.var (t+2), .var (t+27)]) <|
  .bind (t+29) (.ctor cw [.var (t+22), .var (t+28), .var (t+21)]) <|
  .jmp j [.var (t+29)]

private def finish (cf ct cw cs co : CtorInfo) : Code :=
  .bind 16 (.proj 15 cw.key 0) <|
  .case 16
    [.mk cf.key <|
       .bind 17 (.ctor cf []) <|
       .bind 18 (.ctor cs (List.replicate 8 (.lit (.nat 0)))) <|
       .bind 19 (.ctor co [.var 17, .var 18, .var 0]) (.ret (.var 19)),
     .mk ct.key <|
       .bind 20 (.ctor ct []) <|
       .bind 21 (.proj 1 cw.key 1) <|
       .bind 22 (.proj 3 cw.key 1) <|
       .bind 23 (.proj 5 cw.key 1) <|
       .bind 24 (.proj 7 cw.key 1) <|
       .bind 25 (.proj 9 cw.key 1) <|
       .bind 26 (.proj 11 cw.key 1) <|
       .bind 27 (.proj 13 cw.key 1) <|
       .bind 28 (.proj 15 cw.key 1) <|
       .bind 29 (.ctor cs [.var 21, .var 22, .var 23, .var 24, .var 25, .var 26, .var 27, .var 28]) <|
       .bind 30 (.proj 15 cw.key 2) <|
       .bind 31 (.ctor co [.var 20, .var 29, .var 30]) (.ret (.var 31))] none

private def readThen (cn cc cf ct cw : CtorInfo) (j x t : Nat) (cont : Code) : Code :=
  .jp j [x+1] false (.bind (x+2) (.proj (x+1) cw.key 2) cont) (readWord cn cc cf ct cw j x t)

def code (cn cc cf ct cw cs co : CtorInfo) : Code :=
  readThen cn cc cf ct cw 0 0 242 <|
  readThen cn cc cf ct cw 1 2 212 <|
  readThen cn cc cf ct cw 2 4 182 <|
  readThen cn cc cf ct cw 3 6 152 <|
  readThen cn cc cf ct cw 4 8 122 <|
  readThen cn cc cf ct cw 5 10 92 <|
  readThen cn cc cf ct cw 6 12 62 <|
  .jp 7 [15] false (finish cf ct cw cs co) (readWord cn cc cf ct cw 7 14 32)

/-- A complete step consumes four elements. A short step preserves its input. -/
inductive Step : List Nat → Bool → Nat → List Nat → Prop where
  | short {ns : List Nat} (h : ns.length < 4) : Step ns false 0 ns
  | full (a b c d : Nat) (ns : List Nat) :
      Step (a :: b :: c :: d :: ns) true (a + 256*b + 65536*c + 16777216*d) ns

def word (cw cf ct : CtorInfo) (b : Bool) (n : Nat) (v : Val) : Val :=
  .ctor cw [firBoolVal cf ct b, .lit (.nat n), v]

variable {P : Program} {cn cc cf ct cw cs co : CtorInfo}
  {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry} {j x y t : Nat} {cont : Code}

private theorem consByte {ci : CtorInfo} {b : Nat} {v : Val} {no : Code}
    (hne : cn.key ≠ cc.key) (hx : x < t) (hk : ci.key = cc.key)
    (hs : ρ.get? x = some (.ctor ci [.lit (.nat b), v])) :
    IxCC.Fir.eval P k ρ J (readByte cn cc x t no cont) =
      IxCC.Fir.eval P k ((ρ.insert t (.lit (.nat b))).insert (t+1) v) J cont := by
  unfold readByte
  rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk hs, firEval_bind_proj2_0 hs hk]
  rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := v)
    (by simp [IxCC.Src.NatMap.get?_insert, Nat.ne_of_lt hx, hs]) hk]

private theorem nilByte {ci : CtorInfo} {no : Code}
    (hk : ci.key = cn.key) (hs : ρ.get? x = some (.ctor ci [])) :
    IxCC.Fir.eval P k ρ J (readByte cn cc x t no cont) =
      IxCC.Fir.eval P k ρ J no := by
  unfold readByte
  rw [IxCC.AiurBackend.StreamSlice.caseNil hk hs]

private theorem failEval {ρ0 : Env} {v : Val}
    (hf : cf.arity = 0) (hw : cw.arity = 3)
    (hx : x < t) (hs : ρ.get? x = some v) :
    IxCC.Fir.eval P k ρ
      ({ id := j, charged := false, env := ρ0, params := [y], body := cont, isRec := false } :: J)
      (fail cf cw j t x) =
    IxCC.Fir.eval P k (ρ0.insert y (word cw cf ct false 0 v)) J cont := by
  unfold fail
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hf])]
  rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, Nat.ne_of_lt hx, hs])
    (by simp [hw])]
  rw [firEval_jmp_head_nonrec (vs := [word cw cf ct false 0 v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self, word, firBoolVal]) rfl]
  rfl

set_option maxHeartbeats 1800000 in
theorem evalStep {v : Val} {ns : List Nat}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3)
    (hx : x < t) (hs : ρ.get? x = some v) (hv : FirNatListVal cn.key cc.key ns v) :
    ∃ b n ns' v', Step ns b n ns' ∧ FirNatListVal cn.key cc.key ns' v' ∧
    IxCC.Fir.eval P k ρ J (.jp j [y] false cont (readWord cn cc cf ct cw j x t)) =
      IxCC.Fir.eval P k (ρ.insert y (word cw cf ct b n v')) J cont := by
  rw [firEval_jp_nonrec]
  unfold readWord
  cases hv with
  | @nil ci0 hk0 =>
    rw [nilByte hk0 hs]
    refine ⟨false, 0, _, Val.ctor ci0 [], .short (by simp), .nil hk0, ?_⟩
    exact failEval hp.falseArity hw (by omega) hs
  | @cons ci0 hk0 b0 rest0 v0 hv =>
    rw [consByte hne (by omega) hk0 hs]
    cases hv with
    | @nil ci1 hk1 =>
      rw [nilByte hk1 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [firEval_bind_ctor (vs := [.lit (.nat b0), Val.ctor ci1 []])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
      refine ⟨false, 0, _, .ctor cc [.lit (.nat b0), Val.ctor ci1 []], .short (by simp), .cons rfl (.nil hk1), ?_⟩
      exact failEval hp.falseArity hw (by omega) (IxCC.Src.NatMap.get?_insert_self _ _ _)
    | @cons ci1 hk1 b1 rest1 v1 hv =>
      rw [consByte hne (by omega) hk1 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      cases hv with
      | @nil ci2 hk2 =>
        rw [nilByte hk2 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [firEval_bind_ctor (vs := [.lit (.nat b1), Val.ctor ci2 []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
        rw [firEval_bind_ctor (vs := [.lit (.nat b0), .ctor cc [.lit (.nat b1), Val.ctor ci2 []]])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
        refine ⟨false, 0, _,
          .ctor cc [.lit (.nat b0), .ctor cc [.lit (.nat b1), Val.ctor ci2 []]],
          .short (by simp), .cons rfl (.cons rfl (.nil hk2)), ?_⟩
        exact failEval hp.falseArity hw (by omega) (IxCC.Src.NatMap.get?_insert_self _ _ _)
      | @cons ci2 hk2 b2 rest2 v2 hv =>
        rw [consByte hne (by omega) hk2 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        cases hv with
        | @nil ci3 hk3 =>
          rw [nilByte hk3 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [firEval_bind_ctor (vs := [.lit (.nat b2), Val.ctor ci3 []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
          rw [firEval_bind_ctor (vs := [.lit (.nat b1), .ctor cc [.lit (.nat b2), Val.ctor ci3 []]])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
          rw [firEval_bind_ctor (vs := [.lit (.nat b0),
              .ctor cc [.lit (.nat b1),
              .ctor cc [.lit (.nat b2), Val.ctor ci3 []]]])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hc])]
          refine ⟨false, 0, _,
            .ctor cc [.lit (.nat b0), .ctor cc [.lit (.nat b1), .ctor cc [.lit (.nat b2), Val.ctor ci3 []]]],
            .short (by simp), .cons rfl (.cons rfl (.cons rfl (.nil hk3))), ?_⟩
          exact failEval hp.falseArity hw (by omega) (IxCC.Src.NatMap.get?_insert_self _ _ _)
        | @cons ci3 hk3 b3 rest3 v3 hv =>
          rw [consByte hne (by omega) hk3 (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
          rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b3) rfl
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
          rw [firEval_bind_prim (evalRhs_natAdd (m := b2) (n := 256 * (b3))
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
          rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b2 + 256 * (b3)) rfl
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
          rw [firEval_bind_prim (evalRhs_natAdd (m := b1) (n := 256 * (b2 + 256 * (b3)))
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
          rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b1 + 256 * (b2 + 256 * (b3))) rfl
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
          rw [firEval_bind_prim (evalRhs_natAdd (m := b0) (n := 256 * (b1 + 256 * (b2 + 256 * (b3))))
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
          let n := b0 + 256*b1 + 65536*b2 + 16777216*b3
          rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * (b3))) = n by unfold n; omega]
          rw [firEval_bind_ctor (vs := [.ctor ct [], .lit (.nat n), v3])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hw])]
          refine ⟨true, n, rest3, v3, .full _ _ _ _ _, hv, ?_⟩
          rw [firEval_jmp_head_nonrec (vs := [word cw cf ct true n v3])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self, word, firBoolVal]) rfl]
          rfl

private theorem evalReadThen {v : Val} {ns : List Nat}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3)
    (hx : x < t) (hs : ρ.get? x = some v) (hv : FirNatListVal cn.key cc.key ns v) :
    ∃ b n ns' v', Step ns b n ns' ∧ FirNatListVal cn.key cc.key ns' v' ∧
    IxCC.Fir.eval P k ρ J (readThen cn cc cf ct cw j x t cont) =
      IxCC.Fir.eval P k ((ρ.insert (x+1) (word cw cf ct b n v')).insert (x+2) v') J cont := by
  obtain ⟨b, n, ns', v', h, hv', he⟩ := evalStep (k := k) (J := J) (j := j) (y := x+1)
    (cont := .bind (x+2) (.proj (x+1) cw.key 2) cont) hp hne hc hw hx hs hv
  refine ⟨b, n, ns', v', h, hv', he.trans ?_⟩
  exact firEval_bind_proj (IxCC.Src.NatMap.get?_insert_self _ _ _) rfl rfl

theorem Step.advance {ns rest : List Nat} {b : Bool} {n : Nat}
    (h : Step ns b n rest) (m : Nat) (hm : 4 ≤ m) :
    m ≤ rest.length ↔ m + 4 ≤ ns.length := by
  cases h with
  | short h => omega
  | full => simp only [List.length_cons]; omega

theorem Step.flag {ns rest : List Nat} {b : Bool} {n : Nat}
    (h : Step ns b n rest) : b = true ↔ 4 ≤ ns.length := by
  cases h with
  | short h => simp [Nat.not_le_of_lt h]
  | full => simp

theorem Step.unpack {ns rest : List Nat} {b : Bool} {n : Nat}
    (h : Step ns b n rest) (hm : 4 ≤ ns.length) :
    ∃ a b c d, ns = a :: b :: c :: d :: rest ∧ n = a + 256*b + 65536*c + 16777216*d := by
  cases h with
  | short h => omega
  | full => exact ⟨_, _, _, _, rfl, rfl⟩

/-- The last flag determines whether all eight reads succeeded. -/
private theorem decode {s0 s1 s2 s3 s4 s5 s6 s7 s8 : List Nat}
    {b0 b1 b2 b3 b4 b5 b6 b7 : Bool} {n0 n1 n2 n3 n4 n5 n6 n7 : Nat}
    (h0 : Step s0 b0 n0 s1)
    (h1 : Step s1 b1 n1 s2)
    (h2 : Step s2 b2 n2 s3)
    (h3 : Step s3 b3 n3 s4)
    (h4 : Step s4 b4 n4 s5)
    (h5 : Step s5 b5 n5 s6)
    (h6 : Step s6 b6 n6 s7)
    (h7 : Step s7 b7 n7 s8) :
    decodeAddr32Nat s0 = if b7 then some ([n0,n1,n2,n3,n4,n5,n6,n7], s8) else none := by
  have hf := h7.flag
  have l6 := h6.advance 4 (by decide)
  have l5 := h5.advance 8 (by decide)
  have l4 := h4.advance 12 (by decide)
  have l3 := h3.advance 16 (by decide)
  have l2 := h2.advance 20 (by decide)
  have l1 := h1.advance 24 (by decide)
  have l0 := h0.advance 28 (by decide)
  cases b7 with
  | false =>
    have hs : s0.length < 32 := by simp at hf; omega
    unfold decodeAddr32Nat
    split
    · simp only [List.length_cons] at hs
      omega
    · rfl
  | true =>
    have hlen := hf.mp rfl
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h0.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h1.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h2.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h3.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h4.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h5.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h6.unpack (by omega)
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h7.unpack (by omega)
    rfl

theorem getWord {v : Val} {n : Nat} {b : Bool}
    (hs : ρ.get? x = some (word cw cf ct b n v)) :
    IxCC.Fir.eval P k ρ J (.bind y (.proj x cw.key 1) cont) =
      IxCC.Fir.eval P k (ρ.insert y (.lit (.nat n))) J cont :=
  firEval_bind_proj hs rfl rfl

theorem getTail {v : Val} {n : Nat} {b : Bool}
    (hs : ρ.get? x = some (word cw cf ct b n v)) :
    IxCC.Fir.eval P k ρ J (.bind y (.proj x cw.key 2) cont) =
      IxCC.Fir.eval P k (ρ.insert y v) J cont :=
  firEval_bind_proj hs rfl rfl

theorem getFlag {v : Val} {n : Nat} {b : Bool}
    (hs : ρ.get? x = some (word cw cf ct b n v)) :
    IxCC.Fir.eval P k ρ J (.bind y (.proj x cw.key 0) cont) =
      IxCC.Fir.eval P k (ρ.insert y (firBoolVal cf ct b)) J cont :=
  firEval_bind_proj hs rfl rfl

private def out (co cs cf ct : CtorInfo) (b : Bool) (vIn tail : Val) (ws : List Nat) : Val :=
  .ctor co [firBoolVal cf ct b, firDigestWordsNat cs (if b then ws else List.replicate 8 0),
    if b then tail else vIn]

set_option maxHeartbeats 950000 in
private theorem evalFinish {b0 b1 b2 b3 b4 b5 b6 b7 : Bool} {n0 n1 n2 n3 n4 n5 n6 n7 : Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : Val}
    (hp : FirBoolPins P cf ct) (hw : cs.arity = 8) (ho : co.arity = 3)
    (hv : ρ.get? 0 = some v0)
    (h0 : ρ.get? 1 = some (word cw cf ct b0 n0 v1))
    (h1 : ρ.get? 3 = some (word cw cf ct b1 n1 v2))
    (h2 : ρ.get? 5 = some (word cw cf ct b2 n2 v3))
    (h3 : ρ.get? 7 = some (word cw cf ct b3 n3 v4))
    (h4 : ρ.get? 9 = some (word cw cf ct b4 n4 v5))
    (h5 : ρ.get? 11 = some (word cw cf ct b5 n5 v6))
    (h6 : ρ.get? 13 = some (word cw cf ct b6 n6 v7))
    (h7 : ρ.get? 15 = some (word cw cf ct b7 n7 v8)) :
    IxCC.Fir.eval P k ρ J (finish cf ct cw cs co) =
      .ok (out co cs cf ct b7 v0 v8 [n0,n1,n2,n3,n4,n5,n6,n7]) := by
  unfold finish
  rw [getFlag h7]
  cases b7 with
  | false =>
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := cf) rfl
      (by simp [IxCC.Src.NatMap.get?_insert_self, firBoolVal])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := List.replicate 8 (.lit (.nat 0))) rfl (by simp [hw])]
    rw [firEval_bind_ctor (vs := [.ctor cf [], .ctor cs (List.replicate 8 (.lit (.nat 0))), v0])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hv]) (by simp [ho])]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | true =>
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.keyNe (c := ct) (vs := []) rfl
      (by simp [IxCC.Src.NatMap.get?_insert_self, firBoolVal])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v1) (b := b0) (n := n0)
      (by simp [IxCC.Src.NatMap.get?_insert, h0])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v2) (b := b1) (n := n1)
      (by simp [IxCC.Src.NatMap.get?_insert, h1])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v3) (b := b2) (n := n2)
      (by simp [IxCC.Src.NatMap.get?_insert, h2])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v4) (b := b3) (n := n3)
      (by simp [IxCC.Src.NatMap.get?_insert, h3])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v5) (b := b4) (n := n4)
      (by simp [IxCC.Src.NatMap.get?_insert, h4])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v6) (b := b5) (n := n5)
      (by simp [IxCC.Src.NatMap.get?_insert, h5])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v7) (b := b6) (n := n6)
      (by simp [IxCC.Src.NatMap.get?_insert, h6])]
    rw [getWord (cw := cw) (cf := cf) (ct := ct) (v := v8) (b := true) (n := n7)
      (by simp [IxCC.Src.NatMap.get?_insert, h7])]
    let ws := [n0,n1,n2,n3,n4,n5,n6,n7]
    rw [firEval_bind_ctor (vs := ws.map fun n => .lit (.nat n))
      (by simp [ws, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [ws, hw])]
    rw [getTail (cw := cw) (cf := cf) (ct := ct) (v := v8) (b := true) (n := n7)
      (by simp [IxCC.Src.NatMap.get?_insert, h7])]
    rw [firEval_bind_ctor (vs := [.ctor ct [], firDigestWordsNat cs ws, v8])
      (by simp [firDigestWordsNat, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
      (by simp [ho])]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
private theorem evalAll {ns : List Nat} {v0 : Val}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3) (hcs : cs.arity = 8) (ho : co.arity = 3)
    (hv0 : FirNatListVal cn.key cc.key ns v0) :
    ∃ b ws rest v, FirNatListVal cn.key cc.key rest v ∧
      decodeAddr32Nat ns = (if b then some (ws, rest) else none) ∧
      IxCC.Fir.eval P 0 (IxCC.Src.NatMap.leaf.insert 0 v0) [] (code cn cc cf ct cw cs co) =
        .ok (out co cs cf ct b v0 v ws) := by
  let f7 := Code.jp 7 [15] false (finish cf ct cw cs co) (readWord cn cc cf ct cw 7 14 32)
  let f6 := readThen cn cc cf ct cw 6 12 62 f7
  let f5 := readThen cn cc cf ct cw 5 10 92 f6
  let f4 := readThen cn cc cf ct cw 4 8 122 f5
  let f3 := readThen cn cc cf ct cw 3 6 152 f4
  let f2 := readThen cn cc cf ct cw 2 4 182 f3
  let f1 := readThen cn cc cf ct cw 1 2 212 f2
  let f0 := readThen cn cc cf ct cw 0 0 242 f1
  let ρ0 := IxCC.Src.NatMap.leaf.insert 0 v0
  obtain ⟨b0, n0, s1, v1, h0, hv1, he0⟩ :=
    evalReadThen (cont := f1) (k := 0) (J := []) (ρ := ρ0)
      (j := 0) (x := 0) (t := 242) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv0
  let ρ1 := (ρ0.insert 1 (word cw cf ct b0 n0 v1)).insert 2 v1
  obtain ⟨b1, n1, s2, v2, h1, hv2, he1⟩ :=
    evalReadThen (cont := f2) (k := 0) (J := []) (ρ := ρ1)
      (j := 1) (x := 2) (t := 212) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv1
  let ρ2 := (ρ1.insert 3 (word cw cf ct b1 n1 v2)).insert 4 v2
  obtain ⟨b2, n2, s3, v3, h2, hv3, he2⟩ :=
    evalReadThen (cont := f3) (k := 0) (J := []) (ρ := ρ2)
      (j := 2) (x := 4) (t := 182) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv2
  let ρ3 := (ρ2.insert 5 (word cw cf ct b2 n2 v3)).insert 6 v3
  obtain ⟨b3, n3, s4, v4, h3, hv4, he3⟩ :=
    evalReadThen (cont := f4) (k := 0) (J := []) (ρ := ρ3)
      (j := 3) (x := 6) (t := 152) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv3
  let ρ4 := (ρ3.insert 7 (word cw cf ct b3 n3 v4)).insert 8 v4
  obtain ⟨b4, n4, s5, v5, h4, hv5, he4⟩ :=
    evalReadThen (cont := f5) (k := 0) (J := []) (ρ := ρ4)
      (j := 4) (x := 8) (t := 122) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv4
  let ρ5 := (ρ4.insert 9 (word cw cf ct b4 n4 v5)).insert 10 v5
  obtain ⟨b5, n5, s6, v6, h5, hv6, he5⟩ :=
    evalReadThen (cont := f6) (k := 0) (J := []) (ρ := ρ5)
      (j := 5) (x := 10) (t := 92) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv5
  let ρ6 := (ρ5.insert 11 (word cw cf ct b5 n5 v6)).insert 12 v6
  obtain ⟨b6, n6, s7, v7, h6, hv7, he6⟩ :=
    evalReadThen (cont := f7) (k := 0) (J := []) (ρ := ρ6)
      (j := 6) (x := 12) (t := 62) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv6
  let ρ7 := (ρ6.insert 13 (word cw cf ct b6 n6 v7)).insert 14 v7
  obtain ⟨b7, n7, s8, v8, h7, hv8, he7⟩ :=
    evalStep (y := 15) (cont := finish cf ct cw cs co) (k := 0) (J := []) (ρ := ρ7)
      (j := 7) (x := 14) (t := 32) hp hne hc hw (by decide)
      (IxCC.Src.NatMap.get?_insert_self _ _ _) hv7
  refine ⟨b7, [n0,n1,n2,n3,n4,n5,n6,n7], s8, v8, hv8, decode h0 h1 h2 h3 h4 h5 h6 h7, ?_⟩
  change IxCC.Fir.eval P 0 ρ0 [] f0 = _
  refine he0.trans ?_
  refine he1.trans ?_
  refine he2.trans ?_
  refine he3.trans ?_
  refine he4.trans ?_
  refine he5.trans ?_
  refine he6.trans ?_
  refine he7.trans ?_
  apply evalFinish (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
    (b5 := b5) (b6 := b6) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4)
    (v5 := v5) (v6 := v6) (v7 := v7) hp hcs ho
  all_goals simp [ρ0, ρ1, ρ2, ρ3, ρ4, ρ5, ρ6, ρ7, IxCC.Src.NatMap.get?_insert]

/-- The generated reader consumes one FIR call tick for the whole address. -/
theorem run {P : Program} {g : FunId} {fd : Fun}
    {cert : IxCC.Fir.Shape.ShapeCert} {rOk : TypedRep.Rep} {okL : BoolOutLayout P cert rOk}
    {cNil cCons cFalse cTrue cWords cOut : CtorInfo} {cWord : CtorInfo} {r0 : IxCC.Fir.Rep}
    {slack : Nat} (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hBool : FirBoolLayoutMatches okL cFalse cTrue false)
    (hConsAr : cCons.arity = 2) (hWordAr : cWord.arity = 3)
    (hWordsAr : cWords.arity = 8) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = code cNil cCons cFalse cTrue cWord cWords cOut)
    (vIn : Val) (ns : List Nat) (hv : FirNatListVal cNil.key cCons.key ns vIn) :
    match decodeAddr32Nat ns with
    | some (aws, restNs) =>
      ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
          .ok (.ctor cOut [okL.firBool true, firDigestWordsNat cWords aws, vRest])
    | none =>
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
        .ok (.ctor cOut [okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), vIn]) := by
  obtain ⟨b, ws, rest, v, hv', hd, he⟩ := evalAll hp hne hConsAr hWordAr hWordsAr hOutAr hv
  have hr : IxCC.Fir.run P 1 g [vIn] = .ok (out cOut cWords cFalse cTrue b vIn v ws) := by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    exact he
  rw [hd]
  cases b with
  | false => exact ⟨1, hSlack, by rw [hBool]; exact hr⟩
  | true => exact ⟨v, hv', 1, hSlack, by rw [hBool]; exact hr⟩

/-- info: 'IxCC.AiurBackend.StreamAddrCalls.evalStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalStep

/-- info: 'IxCC.AiurBackend.StreamAddrCalls.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run

end IxCC.AiurBackend.StreamAddrCalls
