import IxCCAiur.Compression.Refine.EndToEnd.StreamTagBase
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamTagCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete CertifiedBindingsCodecBytes
open CodecPrimSpec (tagR1 tagR2 tagR3 tagR4)
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

variable {P : Program} {d : Layout}

private def fail (d : Layout) (i : Nat) : Code :=
  .bind i (.ctor d.cf []) <|
  .bind (i+1) (.ctor d.co [.var i, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 0]) <|
  .ret (.var (i+1))

private def wide (d : Layout) (g : FunId) (h t x : Nat) (flag : Arg) : Code :=
  .bind t (.prim .natSub [.var x, .lit (.nat (3*h))]) <|
  .bind (t+1) (.call g [flag, .var t, .lit (.nat (tagR2 h)), .lit (.nat (tagR3 h)),
    .lit (.nat (tagR4 h)), .lit (.nat (tagR4 h)), .var 5]) <|
  .bind (t+2) (.proj (t+1) d.co.key 0) <|
  branch d (t+2) (fail d (t+3)) (.ret (.var (t+1)))

private def short (d : Layout) (h t x : Nat) (flag : Arg) : Code :=
  .case 5 [.mk d.cn.key (fail d t), .mk d.cc.key <|
    .bind (t+2) (.proj 5 d.cc.key 0) <|
    .bind (t+3) (.proj 5 d.cc.key 1) <|
    .bind (t+4) (.ctor d.ct []) <|
    .bind (t+5) (.prim .natSub [.var x, .lit (.nat (2*h))]) <|
    .bind (t+6) (.prim .natMul [.var (t+5), .lit (.nat 256)]) <|
    .bind (t+7) (.prim .natAdd [.lit (.nat (2*h)), .var (t+6)]) <|
    .bind (t+8) (.prim .natAdd [.var (t+7), .var (t+2)]) <|
    .bind (t+9) (.ctor d.co [.var (t+4), flag, .var (t+8), .lit (.nat 0), .var (t+3)]) <|
    .ret (.var (t+9))] none

private def payload (d : Layout) (g : FunId) (h t x : Nat) (flag : Arg) : Code :=
  .bind t (.prim .natBlt [.var x, .lit (.nat (2*h))]) <|
  branch d t
    (.bind (t+1) (.prim .natBlt [.var x, .lit (.nat (3*h))]) <|
      branch d (t+1) (wide d g h (t+2) x flag) (short d h (t+7) x flag))
    (.bind (t+17) (.ctor d.ct []) <|
      .bind (t+18) (.ctor d.co [.var (t+17), flag, .var x, .lit (.nat 0), .var 5]) <|
      .ret (.var (t+18)))

private def head (d : Layout) (body : Code) : Code :=
  .case 0 [.mk d.cn.key <|
    .bind 1 (.ctor d.cf []) <|
    .bind 2 (.ctor d.cn []) <|
    .bind 3 (.ctor d.co [.var 1, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 2]) <|
    .ret (.var 3), .mk d.cc.key <|
    .bind 4 (.proj 0 d.cc.key 0) <| .bind 5 (.proj 0 d.cc.key 1) body] none

def code0 (d : Layout) (g : FunId) : Code := head d (payload d g 64 6 4 (.lit (.nat 0)))
def code2 (d : Layout) (g : FunId) : Code :=
  head d <| .bind 6 (.prim .natDiv [.var 4, .lit (.nat 64)]) <|
    .bind 7 (.prim .natMod [.var 4, .lit (.nat 64)]) <| payload d g 16 8 7 (.var 6)
def code4 (d : Layout) (g div : FunId) (cp : CtorInfo) : Code :=
  head d <| .bind 6 (.call div [.var 4]) <| .bind 7 (.proj 6 cp.key 0) <|
    .bind 8 (.proj 6 cp.key 1) <| payload d g 4 9 8 (.var 7)
def divCode (cp : CtorInfo) : Code :=
  .bind 1 (.prim .natDiv [.var 0, .lit (.nat 16)]) <|
  .bind 2 (.prim .natMod [.var 0, .lit (.nat 16)]) <|
  .bind 3 (.ctor cp [.var 1, .var 2]) <| .ret (.var 3)

private theorem failEval {i k : Nat} {ρ : Env} {v : Val}
    (hp : Pins P d) (hi : 0 < i) (hv : ρ.get? 0 = some v) :
    IxCC.Fir.eval P k ρ [] (fail d i) = .ok (failVal d v) := by
  unfold fail
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor d.cf [], .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hi.ne, hv])
    (by simp [hp.out])]
  exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)

private def Before (a : Arg) (t : Nat) := ∀ x, a = .var x → x < t

private theorem preserve {a : Arg} {t : Nat} {ρ : Env} {f : Nat} {v : Val}
    (hb : Before a t) (ha : a.eval ρ = some (.lit (.nat f))) :
    a.eval (ρ.insert t v) = some (.lit (.nat f)) := by
  cases a with
  | var x =>
    simp only [Arg.eval] at *
    rw [IxCC.Src.NatMap.get?_insert_ne _ _ (hb x rfl).ne]
    exact ha
  | lit _ => exact ha
  | erased => exact ha

private theorem before_le {a : Arg} {t i : Nat} (hb : Before a t) (hi : t ≤ i) :
    Before a i := fun x hx => (hb x hx).trans_le hi

private theorem wideEval {ρ : Env} {g : FunId} {t x h p f : Nat} {a : Arg} {v orig : Val}
    {res : Option (Nat × List Nat)}
    (hp : Pins P d) (ht : 5 < t) (ha : Before a t)
    (h0 : ρ.get? 0 = some orig) (h5 : ρ.get? 5 = some v)
    (hf : a.eval ρ = some (.lit (.nat f))) (hpay : ρ.get? x = some (.lit (.nat p)))
    (hw : WideResult d f res (IxCC.Fir.run P 2 g (wideArgs f (p-3*h) h v))) :
    Result d f orig res (IxCC.Fir.eval P 2 ρ [] (wide d g h t x a)) := by
  unfold wide
  rw [firEval_bind_prim (evalRhs_natSub (ρ := ρ) (a := .var x) (m := p) (n := 3*h) hpay rfl)]
  have hargs : IxCC.Fir.evalArgs (ρ.insert t (.lit (.nat (p-3*h))))
      [a, .var t, .lit (.nat (tagR2 h)), .lit (.nat (tagR3 h)),
        .lit (.nat (tagR4 h)), .lit (.nat (tagR4 h)), .var 5] =
      some (wideArgs f (p-3*h) h v) := by
    rw [IxCC.Fir.evalArgs, preserve ha hf]
    simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, ht.ne, h5, wideArgs]
  cases res with
  | none =>
    obtain ⟨xs, run⟩ := hw
    rw [firEval_bind_call hargs run]
    rw [firEval_bind_proj (ci := d.co) (fs := .ctor d.cf [] :: xs)
      (v := .ctor d.cf []) (by rw [IxCC.Src.NatMap.get?_insert_self]) rfl rfl]
    rw [br (b := false) hp (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    apply failEval hp (by omega)
    rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega), IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
      IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
    exact h0
  | some val =>
    obtain ⟨n, ns⟩ := val
    obtain ⟨r, hr, run⟩ := hw
    refine ⟨r, hr, ?_⟩
    unfold okVal at run
    rw [firEval_bind_call hargs run]
    rw [firEval_bind_proj (v := .ctor d.ct []) (by rw [IxCC.Src.NatMap.get?_insert_self]) rfl rfl]
    rw [br (b := true) hp (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
      IxCC.Src.NatMap.get?_insert_self]; rfl)

private theorem shortEval {ρ : Env} {t x h p f : Nat} {a : Arg} {v orig : Val} {ns : List Nat}
    (hp : Pins P d) (ht : 5 < t) (hx : x < t) (ha : Before a t)
    (h0 : ρ.get? 0 = some orig) (h5 : ρ.get? 5 = some v)
    (hf : a.eval ρ = some (.lit (.nat f))) (hpay : ρ.get? x = some (.lit (.nat p)))
    (hv : FirNatListVal d.cn.key d.cc.key ns v)
    (hh : h ≤ 64) (hlt : p < 3*h) (hb : ∀ b tl, ns = b :: tl → b < 256) :
    Result d f orig (decodeTagNTailNat (p-2*h) h ns)
      (IxCC.Fir.eval P 2 ρ [] (short d h t x a)) := by
  unfold short decodeTagNTailNat
  rw [ite_eq_left (by omega)]
  cases hv with
  | nil hk =>
    rw [IxCC.AiurBackend.StreamSlice.caseNil (cCons := d.cc) hk h5]
    exact failEval hp (by omega) h0
  | @cons c hk b tail r hr =>
    have hb' := hb b tail rfl
    have hn : 2*h + (p-2*h)*256 + b < 4294967296 := by omega
    refine ⟨r, hr, ?_⟩
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.ne hk h5]
    rw [firEval_bind_proj h5 hk (v := .lit (.nat b)) rfl]
    rw [firEval_bind_proj (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]; exact h5)
      hk (v := r) rfl]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
    rw [firEval_bind_prim (evalRhs_natSub (m := p) (n := 2*h)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show x ≠ t+4 by omega,
        show x ≠ t+3 by omega, show x ≠ t+2 by omega, hpay]) rfl)]
    rw [firEval_bind_prim (evalRhs_natMul (m := p-2*h) (n := 256)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    rw [firEval_bind_prim (evalRhs_natAdd (m := 2*h) (n := (p-2*h)*256) rfl
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
    rw [firEval_bind_prim (evalRhs_natAdd (m := 2*h + (p-2*h)*256) (n := b)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self])
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat (2*h+(p-2*h)*256+b)),
        .lit (.nat 0), r]) (by
      cases a with
      | var z =>
        have hz (n : Nat) : z ≠ t+n := ((ha z rfl).trans_le (Nat.le_add_right _ n)).ne
        simp only [Arg.eval] at hf
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hf, hz 8,
          hz 7, hz 6, hz 5,
          hz 4, hz 3, hz 2]
      | lit l =>
        simp only [Arg.eval, Option.some.injEq, Val.lit.injEq] at hf
        subst l
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]
      | erased => cases hf) (by simp [hp.out])]
    apply firEval_ret_var
    rw [IxCC.Src.NatMap.get?_insert_self]
    unfold okVal tagR1
    rw [Nat.mul_comm 256 (p-2*h), Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]

def Wide (P : Program) (d : Layout) (g : FunId) : Prop :=
  ∀ (f c h : Nat) (ns : List Nat) (v : Val), h ≤ 64 →
    FirNatListVal d.cn.key d.cc.key ns v → TagWideBounds c ns →
      WideResult d f (decodeTagNWideNat c h ns) (IxCC.Fir.run P 2 g (wideArgs f c h v))

private theorem blt {a b : Nat} : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (Nat.le_of_ble_eq_true h),
    fun h => Nat.ble_eq_true_of_le (of_decide_eq_true h)⟩

private def decoded (p h : Nat) (ns : List Nat) :=
  if p < 2*h then some (p, ns) else decodeTagNTailNat (p-2*h) h ns

set_option maxHeartbeats 900000 in
private theorem payloadEval {ρ : Env} {t x h p f : Nat} {a : Arg} {v orig : Val} {ns : List Nat}
    {g : FunId} (hp : Pins P d) (ht : 5 < t) (hx : x < t) (ha : Before a t)
    (h0 : ρ.get? 0 = some orig) (h5 : ρ.get? 5 = some v)
    (hf : a.eval ρ = some (.lit (.nat f))) (hpay : ρ.get? x = some (.lit (.nat p)))
    (hv : FirNatListVal d.cn.key d.cc.key ns v)
    (hh : h ≤ 64) (hb : ¬ p < 2*h → TagTailBounds (p-2*h) h ns)
    (hw : Wide P d g) :
    Result d f orig (decoded p h ns) (IxCC.Fir.eval P 2 ρ [] (payload d g h t x a)) := by
  unfold payload decoded
  rw [firEval_bind_prim (evalRhs_natBlt hp.hp (ρ := ρ) (a := .var x) (m := p) (n := 2*h) hpay rfl)]
  rw [br (b := Nat.blt p (2*h)) hp (by rw [IxCC.Src.NatMap.get?_insert_self]), blt]
  by_cases hlt : p < 2*h
  · simp only [hlt, decide_true, ↓reduceIte]
    refine ⟨v, hv, ?_⟩
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
    rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat p), .lit (.nat 0), v])
      (by
        have hf' := preserve (v := .ctor d.ct []) (before_le ha (Nat.le_add_right _ 17))
          (preserve (v := firBoolVal d.cf d.ct true) ha hf)
        rw [IxCC.Fir.evalArgs, IxCC.Fir.evalArgs, hf']
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hpay, h5, hx.ne, ht.ne,
          show x ≠ t+17 by omega])
      (by simp [hp.out])]
    apply firEval_ret_var
    rw [IxCC.Src.NatMap.get?_insert_self]
    unfold okVal
    rw [Nat.mod_eq_of_lt (show p < 4294967296 by omega), Nat.div_eq_of_lt (by omega)]
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [firEval_bind_prim (evalRhs_natBlt hp.hp (m := p) (n := 3*h)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hx.ne, hpay]) rfl)]
  rw [br (b := Nat.blt p (3*h)) hp (by rw [IxCC.Src.NatMap.get?_insert_self]), blt]
  have hb' := hb hlt
  unfold TagTailBounds at hb'
  by_cases hlt3 : p < 3*h
  · simp only [hlt3, decide_true, ↓reduceIte]
    rw [ite_eq_left (by omega)] at hb'
    exact shortEval hp (by omega) (by omega) (before_le ha (by omega))
      (by simp [IxCC.Src.NatMap.get?_insert, h0, show 0 ≠ t by omega])
      (by simp [IxCC.Src.NatMap.get?_insert, ht.ne, h5, show 5 ≠ t+1 by omega])
      (preserve (before_le ha (by omega)) (preserve ha hf))
      (by simp [IxCC.Src.NatMap.get?_insert, hx.ne, hpay, show x ≠ t+1 by omega]) hv hh hlt3 hb'
  have he : p - 2*h - h = p - 3*h := by omega
  rw [ite_eq_right (by omega), he] at hb'
  simp only [hlt3, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold decodeTagNTailNat
  rw [ite_eq_right (by omega), he]
  exact wideEval hp (by omega) (before_le ha (by omega))
    (by simp [IxCC.Src.NatMap.get?_insert, h0, show 0 ≠ t by omega])
    (by simp [IxCC.Src.NatMap.get?_insert, ht.ne, h5, show 5 ≠ t+1 by omega])
    (preserve (before_le ha (by omega)) (preserve ha hf))
    (by simp [IxCC.Src.NatMap.get?_insert, hx.ne, hpay, show x ≠ t+1 by omega])
    (hw f _ _ ns v hh hv hb')

private theorem runDiv {g : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep} {cp : CtorInfo}
    (har : cp.arity = 2) (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)]) (hbody : fd.body = divCode cp) (b : Nat) :
    IxCC.Fir.run P 2 g [.lit (.nat b)] =
      .ok (.ctor cp [.lit (.nat (b/16)), .lit (.nat (b%16))]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, divCode]
  rw [firEval_bind_prim (evalRhs_natDiv (m := b) (n := 16)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := b) (n := 16)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_ctor (vs := [.lit (.nat (b/16)), .lit (.nat (b%16))])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [har])]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

def Read (d : Layout) (ns : List Nat) (res : Option (Nat × Nat × List Nat))
    (out : IxCC.Sem.Result Val) : Prop :=
  match res with
  | some (f, n, rest) => ∃ r, FirNatListVal d.cn.key d.cc.key rest r ∧ out = .ok (okVal d f n r)
  | none => ∃ r, FirNatListVal d.cn.key d.cc.key ns r ∧ out = .ok (failVal d r)

private theorem Result.read {f : Nat} {ns : List Nat} {v : Val} {res : Option (Nat × List Nat)}
    {out : IxCC.Sem.Result Val} (h : Result d f v res out)
    (hv : FirNatListVal d.cn.key d.cc.key ns v) :
    Read d ns (res.map (f, ·)) out := by
  cases res with
  | none => exact ⟨_, hv, h⟩
  | some p => cases p; exact h

private theorem runHead {g : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep} {body : Code}
    {dec : List Nat → Option (Nat × Nat × List Nat)} {bounds : List Nat → Prop}
    (hp : Pins P d) (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)]) (hbody : fd.body = head d body) (he : dec [] = none)
    (vIn : Val) (ns : List Nat) (hv : FirNatListVal d.cn.key d.cc.key ns vIn) (hb : bounds ns)
    (step : ∀ (b : Nat) (tl : List Nat) (v : Val) (ρ : Env), bounds (b :: tl) →
      FirNatListVal d.cn.key d.cc.key (b :: tl) vIn →
      FirNatListVal d.cn.key d.cc.key tl v →
      ρ.get? 0 = some vIn → ρ.get? 4 = some (.lit (.nat b)) → ρ.get? 5 = some v →
      Read d (b :: tl) (dec (b :: tl)) (IxCC.Fir.eval P 2 ρ [] body)) :
    Read d ns (dec ns) (IxCC.Fir.run P 3 g [vIn]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, head]
  cases hv with
  | @nil c hk =>
    rw [he, IxCC.AiurBackend.StreamSlice.caseNil (cCons := d.cc) hk
      (by rw [IxCC.Src.NatMap.get?_insert_self])]
    refine ⟨_, .nil (c := d.cn) rfl, ?_⟩
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.falseArity])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.nil])]
    rw [firEval_bind_ctor (vs := [.ctor d.cf [], .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .ctor d.cn []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hp.out])]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | @cons c hk b tl v htl =>
    have h0 : (IxCC.Src.NatMap.leaf.insert 0 (Val.ctor c [.lit (.nat b), v])).get? 0 =
        some (.ctor c [.lit (.nat b), v]) := by simp [IxCC.Src.NatMap.get?_insert_self]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.ne hk h0]
    rw [firEval_bind_proj h0 hk (v := .lit (.nat b)) rfl]
    rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk (v := v) rfl]
    exact step b tl v _ hb (.cons hk htl) htl (by simp [IxCC.Src.NatMap.get?_insert])
      (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])

set_option maxRecDepth 6000 in
theorem read0 {g wideId : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep}
    (hp : Pins P d) (hw : Wide P d wideId) (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)]) (hbody : fd.body = code0 d wideId)
    (vIn : Val) (ns : List Nat) (hv : FirNatListVal d.cn.key d.cc.key ns vIn) (hb : TagN0Bounds ns) :
    Read d ns ((decodeTagN0Nat ns).map (0, ·)) (IxCC.Fir.run P 3 g [vIn]) := by
  refine runHead (dec := fun xs => (decodeTagN0Nat xs).map (0, ·)) (bounds := TagN0Bounds)
    hp hfun hparams hbody rfl _ _ hv hb ?_
  intro b tl v ρ bnd hin hv' h0 h4 h5
  simp only [TagN0Bounds] at bnd
  have res := payloadEval (g := wideId) (t := 6) (x := 4) (p := b) (f := 0) (h := 64)
    (a := .lit (.nat 0)) hp (by decide) (by decide) (by intro _ eq; cases eq)
    h0 h5 rfl h4 hv' (by decide) (by simpa only [show 2*(64 : Nat) = 128 by decide] using bnd.2) hw
  exact res.read hin

private theorem mapDecoded (h p f : Nat) (tl : List Nat) :
    (decoded p h tl).map (f, ·) =
      if p < 2*h then some (f,p,tl) else (decodeTagNTailNat (p-2*h) h tl).map (f, ·) := by
  unfold decoded
  split <;> rfl

theorem read2 {g wideId : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep}
    (hp : Pins P d) (hw : Wide P d wideId) (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)]) (hbody : fd.body = code2 d wideId)
    (vIn : Val) (ns : List Nat) (hv : FirNatListVal d.cn.key d.cc.key ns vIn) (hb : TagN2Bounds ns) :
    Read d ns (decodeTagN2Nat ns) (IxCC.Fir.run P 3 g [vIn]) := by
  refine runHead (dec := decodeTagN2Nat) (bounds := TagN2Bounds)
    hp hfun hparams hbody rfl _ _ hv hb ?_
  intro b tl v ρ bnd hin hv' h0 h4 h5
  simp only [TagN2Bounds] at bnd
  rw [firEval_bind_prim (evalRhs_natDiv (m := b) (n := 64) (by exact h4) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := b) (n := 64)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h4]) rfl)]
  have hd : decodeTagN2Nat (b :: tl) = (decoded (b%64) 16 tl).map (b/64, ·) := by
    rw [mapDecoded]; rfl
  rw [hd]
  apply Result.read _ hin
  apply payloadEval hp (by decide) (by decide) (by intro x eq; cases eq; decide)
    _ _ _ _ hv' (by decide) bnd.2 hw
  all_goals simp [Arg.eval, IxCC.Src.NatMap.get?_insert, *]

def DivBody (P : Program) (div : FunId) (cp : CtorInfo) : Prop :=
  ∃ fd r0, cp.arity = 2 ∧ P.fun? div = some fd ∧ fd.params = [(0, r0)] ∧ fd.body = divCode cp

theorem read4 {g wideId div : FunId} {fd : Fun} {r0 : IxCC.Fir.Rep} {cp : CtorInfo}
    (hp : Pins P d) (hw : Wide P d wideId) (divisor : DivBody P div cp)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = code4 d wideId div cp)
    (vIn : Val) (ns : List Nat) (hv : FirNatListVal d.cn.key d.cc.key ns vIn) (hb : TagN4Bounds ns) :
    Read d ns (decodeTagN4Nat ns) (IxCC.Fir.run P 3 g [vIn]) := by
  obtain ⟨_, _, har, hd, hdp, hdb⟩ := divisor
  refine runHead (dec := decodeTagN4Nat) (bounds := TagN4Bounds)
    hp hfun hparams hbody rfl _ _ hv hb ?_
  intro b tl v ρ bnd hin hv' h0 h4 h5
  simp only [TagN4Bounds] at bnd
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, h4]) (runDiv har hd hdp hdb b)]
  rw [firEval_bind_proj (v := .lit (.nat (b/16))) (by rw [IxCC.Src.NatMap.get?_insert_self]) rfl rfl]
  rw [firEval_bind_proj (v := .lit (.nat (b%16)))
    (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by decide), IxCC.Src.NatMap.get?_insert_self]) rfl rfl]
  have hd' : decodeTagN4Nat (b :: tl) = (decoded (b%16) 4 tl).map (b/16, ·) := by
    rw [mapDecoded]; rfl
  rw [hd']
  apply Result.read _ hin
  apply payloadEval hp (by decide) (by decide) (by intro x eq; cases eq; decide)
    _ _ _ _ hv' (by decide) bnd.2 hw
  all_goals simp [Arg.eval, IxCC.Src.NatMap.get?_insert, *]

end IxCC.AiurBackend.StreamTagCalls
