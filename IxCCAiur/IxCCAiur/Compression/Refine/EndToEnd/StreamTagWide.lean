import IxCCAiur.Compression.Refine.EndToEnd.StreamTagBase
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagWord
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagEight

/-! The linked wide tag reader calls the word decoder for widths two
through four. With the bound on complete words, the carry from adding
the bias is at most one. The eight-byte case uses two inlined reads. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamTagCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete StreamAddrCalls
open CodecPrimSpec (tagR2 tagR3 tagR4)

variable {P : Program} {d : Layout} {cw : CtorInfo} {ρ : Env}

private def wideFail (d : Layout) (x : Nat) : Code :=
  .bind x (.ctor d.cf []) <|
  .bind (x+1) (.ctor d.co [.var x, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 6]) <|
    .ret (.var (x+1))

private def finishWord (d : Layout) (cw : CtorInfo) (k x : Nat) : Code :=
  .bind (x+4) (.proj x cw.key 1) <|
  .bind (x+5) (.prim .natAdd [.var k, .var (x+4)]) <|
  .bind (x+6) (.prim .natBlt [.var (x+5), .lit (.nat 4294967296)]) <|
  branch d (x+6)
    (.bind (x+7) (.ctor d.ct []) <|
     .bind (x+8) (.prim .natSub [.var (x+5), .lit (.nat 4294967296)]) <|
     .bind (x+9) (.proj x cw.key 2) <|
     .bind (x+10) (.ctor d.co [.var (x+7), .var 0, .var (x+8), .lit (.nat 1), .var (x+9)]) <|
       .ret (.var (x+10)))
    (.bind (x+11) (.ctor d.ct []) <|
     .bind (x+12) (.proj x cw.key 2) <|
     .bind (x+13) (.ctor d.co [.var (x+11), .var 0, .var (x+5), .lit (.nat 0), .var (x+12)]) <|
       .ret (.var (x+13)))

private def oneWord (d : Layout) (cw : CtorInfo) (g : FunId) (k x : Nat) : Code :=
  .bind x (.call g [.lit (.nat k), .var 6]) <|
  .bind (x+1) (.proj x cw.key 0) <|
    branch d (x+1) (wideFail d (x+2)) (finishWord d cw k x)

private def choose (d : Layout) (c : Nat) (no yes : Code) : Code :=
  .bind (c+7) (.prim .natBeq [.var 1, .lit (.nat c)]) <| branch d (c+7) no yes

def wideCode (d : Layout) (cw : CtorInfo) (word : FunId) : Code :=
  choose d 0
    (choose d 1
      (choose d 2 (choose d 3 (wideFail d 11) (eight d cw)) (oneWord d cw word 4 104))
      (oneWord d cw word 3 118))
    (oneWord d cw word 2 132)

def WideBody (P : Program) (g : FunId) (d : Layout) (cw : CtorInfo) : Prop :=
  ∃ fd word fw r0 r1 r2 r3 r4 r5 r6 s0 s1,
    P.fun? g = some fd ∧ fd.params = [(0,r0), (1,r1), (2,r2), (3,r3), (4,r4), (5,r5), (6,r6)] ∧
    fd.body = wideCode d cw word ∧ P.fun? word = some fw ∧ fw.params = [(0,s0), (1,s1)] ∧
    fw.body = StreamTagWord.code d.cn d.cc d.cf d.ct cw

private theorem evalWideFail {x f : Nat} {v : Val} (hp : Pins P d)
    (hx : 6 < x) (h6 : ρ.get? 6 = some v) :
    WideResult d f none (IxCC.Fir.eval P 1 ρ [] (wideFail d x)) := by
  unfold wideFail
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor d.cf [], .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hx.ne, h6]) (by simp [hp.out])]
  exact ⟨_, firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)⟩

set_option maxHeartbeats 1000000 in
private theorem evalFinishWord {k x f a b : Nat} {v : Val} {rest : List Nat}
    (hp : Pins P d) (hk : k < x) (ha : a < 4294967296) (hb : b < 4294967296)
    (h0 : ρ.get? 0 = some (.lit (.nat f))) (hK : ρ.get? k = some (.lit (.nat a)))
    (hx : ρ.get? x = some (word cw d.cf d.ct true b v))
    (hv : FirNatListVal d.cn.key d.cc.key rest v) :
    WideResult d f (some (a+b, rest)) (IxCC.Fir.eval P 1 ρ [] (finishWord d cw k x)) := by
  unfold finishWord
  rw [getWord hx]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a) (n := b)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show k ≠ x+4 by omega, hK])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natBlt hp.hp (m := a+b) (n := 4294967296)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [br (b := Nat.blt (a+b) 4294967296) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  refine ⟨v, hv, ?_⟩
  unfold okVal
  by_cases lt : a+b < 4294967296
  · simp only [Nat.blt_eq, lt, ↓reduceIte, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
    rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := b) (v := v)
      (by simp [IxCC.Src.NatMap.get?_insert, hx])]
    rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat (a+b)), .lit (.nat 0), v])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h0]) (by simp [hp.out])]
    exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)
  · have hlow : (a+b) % 4294967296 = a+b-4294967296 := by omega
    have hhigh : (a+b) / 4294967296 = 1 := by omega
    simp only [Nat.blt_eq, lt, ↓reduceIte, hlow, hhigh]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
    rw [firEval_bind_prim (evalRhs_natSub (m := a+b) (n := 4294967296)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := b) (v := v)
      (by simp [IxCC.Src.NatMap.get?_insert, hx])]
    rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat (a+b-4294967296)),
      .lit (.nat 1), v]) (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h0])
      (by simp [hp.out])]
    exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)

private theorem evalOneWord {g : FunId} {fw : Fun} {s0 s1 : IxCC.Fir.Rep}
    {k x f a : Nat} {v : Val} {ns : List Nat}
    (hp : Pins P d) (hc : d.cc.arity = 2) (hw : cw.arity = 3)
    (hfun : P.fun? g = some fw) (hparams : fw.params = [(0,s0), (1,s1)])
    (hbody : fw.body = StreamTagWord.code d.cn d.cc d.cf d.ct cw)
    (hk : k = 2 ∨ k = 3 ∨ k = 4) (hx : 6 < x) (ha : a < 4294967296)
    (h0 : ρ.get? 0 = some (.lit (.nat f))) (hK : ρ.get? k = some (.lit (.nat a)))
    (h6 : ρ.get? 6 = some v) (hv : FirNatListVal d.cn.key d.cc.key ns v)
    (bound : TagWordBounds k ns) :
    WideResult d f ((decodeU64LENat k ns).map fun (b,r) => (a+b,r))
      (IxCC.Fir.eval P 1 ρ [] (oneWord d cw g k x)) := by
  have run := StreamTagWord.run hp.hp hp.ne hc hw hfun hparams hbody hk hv
  unfold oneWord
  cases hdec : decodeU64LENat k ns with
  | none =>
    rw [hdec] at run
    obtain ⟨r, hr⟩ := run
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, h6]) hr]
    rw [getFlag (cf := d.cf) (ct := d.ct) (b := false) (n := 0) (v := r)
      (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rw [br (b := false) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    exact evalWideFail (v := v) hp (by omega)
      (by simp [IxCC.Src.NatMap.get?_insert, hx.ne, show 6 ≠ x+1 by omega, h6])
  | some pair =>
    obtain ⟨b, rest⟩ := pair
    rw [hdec] at run
    obtain ⟨r, hv', hr⟩ := run
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, h6]) hr]
    rw [getFlag (cf := d.cf) (ct := d.ct) (b := true) (n := b) (v := r)
      (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rw [br (b := true) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    exact evalFinishWord hp (by omega) ha (bound b rest hdec)
      (by simp [IxCC.Src.NatMap.get?_insert, show 0 ≠ x by omega, h0])
      (by simp [IxCC.Src.NatMap.get?_insert, show k ≠ x by omega, show k ≠ x+1 by omega, hK])
      (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hv'

private theorem evalChoose {c i : Nat} {no yes : Code} (hp : Pins P d)
    (h1 : ρ.get? 1 = some (.lit (.nat c))) :
    IxCC.Fir.eval P 1 ρ [] (choose d i no yes) =
      IxCC.Fir.eval P 1 (ρ.insert (i+7) (firBoolVal d.cf d.ct (Nat.beq c i))) []
        (if Nat.beq c i then yes else no) := by
  unfold choose
  rw [firEval_bind_prim (evalRhs_natBeq hp.hp (m := c) (n := i) (by simp [Arg.eval, h1]) rfl)]
  exact br hp (IxCC.Src.NatMap.get?_insert_self _ _ _)

set_option maxHeartbeats 1000000 in
theorem runWide {P : Program} {g : FunId} {d : Layout} {cw : CtorInfo}
    {f h c : Nat} {ns : List Nat} {v : Val}
    (hp : Pins P d) (hc : d.cc.arity = 2) (hw : cw.arity = 3)
    (body : WideBody P g d cw) (hh : h ≤ 64)
    (hv : FirNatListVal d.cn.key d.cc.key ns v) (bound : TagWideBounds c ns) :
    WideResult d f (decodeTagNWideNat c h ns) (IxCC.Fir.run P 2 g (wideArgs f c h v)) := by
  obtain ⟨fd, word, fw, _, _, _, _, _, _, _, _, _, hfun, hparams, hbody, hg, hps, hb⟩ := body
  rw [firRun_unfold hfun (by simp [wideArgs, hparams]), hparams, hbody]
  dsimp only [wideArgs, List.map, IxCC.Fir.bindAll, wideCode]
  rw [evalChoose (c := c) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  cases c with
  | zero =>
    exact evalOneWord (k := 2) (x := 132) (a := tagR2 h) hp hc hw hg hps hb
      (by decide) (by decide) (by unfold tagR2; omega)
      (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
      (by simp [IxCC.Src.NatMap.get?_insert]) hv bound
  | succ c =>
    simp only [show Nat.beq c.succ 0 = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [evalChoose (c := c.succ) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    cases c with
    | zero =>
      exact evalOneWord (k := 3) (x := 118) (a := tagR3 h) hp hc hw hg hps hb
        (by decide) (by decide) (by unfold tagR3 tagR2; omega)
        (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) hv bound
    | succ c =>
      simp only [show Nat.beq c.succ.succ 1 = false by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [evalChoose (c := c.succ.succ) hp (by simp [IxCC.Src.NatMap.get?_insert])]
      cases c with
      | zero =>
        exact evalOneWord (k := 4) (x := 104) (a := tagR4 h) hp hc hw hg hps hb
          (by decide) (by decide) (by unfold tagR4 tagR3 tagR2; omega)
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
          (by simp [IxCC.Src.NatMap.get?_insert]) hv bound
      | succ c =>
        simp only [show Nat.beq c.succ.succ.succ 2 = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [evalChoose (c := c.succ.succ.succ) hp (by simp [IxCC.Src.NatMap.get?_insert])]
        cases c with
        | zero =>
          exact evalEight hp hc hw (by simp [IxCC.Src.NatMap.get?_insert])
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert]) hh hv bound
        | succ _ =>
          exact evalWideFail (x := 11) (v := v) hp (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert])

/-- info: 'IxCC.AiurBackend.StreamTagCalls.runWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runWide

end IxCC.AiurBackend.StreamTagCalls
