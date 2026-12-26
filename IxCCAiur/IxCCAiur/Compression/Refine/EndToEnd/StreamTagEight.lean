import IxCCAiur.Compression.Refine.EndToEnd.StreamAddrCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagBase

/-! # The eight-byte path of the generated wide tag reader

The two reads share their exact code and execution lemma with the address
decoder. The first word may carry into the second. The tag is rejected
when adding the bias and that carry overflows the high word.
-/
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamTagCalls

open IxCC.Fir (Program CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete StreamAddrCalls
open CodecPrimSpec (tagR2 tagR3 tagR4 tagR5 u64Limit)
open private IxCC.AiurBackend.StreamElimStageB.decodeTagNWideNat_3_short
  from IxCCAiur.StreamElimStageBBwd

variable {P : Program} {d : Layout} {cw : CtorInfo}

private def tooShort (d : Layout) (t : Nat) : Code :=
  .bind t (.ctor d.cf []) <|
  .bind (t+1) (.ctor d.co [.var t, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 6]) <|
  .ret (.var (t+1))

private def overflow (d : Layout) (cw : CtorInfo) (t : Nat) : Code :=
  .bind t (.ctor d.cf []) <|
  .bind (t+1) (.proj 18 cw.key 2) <|
  .bind (t+2) (.ctor d.co [.var t, .var 0, .lit (.nat 0), .lit (.nat 0), .var (t+1)]) <|
  .ret (.var (t+2))

private def finishEight (d : Layout) (cw : CtorInfo) : Code :=
  .bind 22 (.proj 18 cw.key 1) <|
  .bind 23 (.proj 13 cw.key 1) <|
  .bind 24 (.prim .natAdd [.var 5, .var 23]) <|
  .bind 25 (.prim .natBlt [.var 24, .lit (.nat 4294967296)]) <|
  branch d 25
    (.bind 26 (.prim .natAdd [.lit (.nat 1), .var 22]) <|
     .bind 27 (.prim .natAdd [.var 26, .lit (.nat 1)]) <|
     .bind 28 (.prim .natBlt [.var 27, .lit (.nat 4294967296)]) <|
     branch d 28 (overflow d cw 29) <|
       .bind 32 (.ctor d.ct []) <|
       .bind 33 (.prim .natSub [.var 24, .lit (.nat 4294967296)]) <|
       .bind 34 (.proj 18 cw.key 2) <|
       .bind 35 (.ctor d.co [.var 32, .var 0, .var 33, .var 27, .var 34]) (.ret (.var 35)))
    (.bind 36 (.prim .natAdd [.lit (.nat 1), .var 22]) <|
     .bind 37 (.prim .natBlt [.var 36, .lit (.nat 4294967296)]) <|
     branch d 37 (overflow d cw 38) <|
       .bind 41 (.ctor d.ct []) <|
       .bind 42 (.proj 18 cw.key 2) <|
       .bind 43 (.ctor d.co [.var 41, .var 0, .var 24, .var 36, .var 42]) (.ret (.var 43)))

private def second (d : Layout) (cw : CtorInfo) : Code :=
  .bind 19 (.proj 18 cw.key 0) <|
  branch d 19 (tooShort d 20) (finishEight d cw)

private def first (d : Layout) (cw : CtorInfo) : Code :=
  .bind 14 (.proj 13 cw.key 0) <|
  branch d 14 (tooShort d 15) <|
    .bind 17 (.proj 13 cw.key 2) <|
    .jp 1 [18] false (second d cw) (readWord d.cn d.cc d.cf d.ct cw 1 17 44)

def eight (d : Layout) (cw : CtorInfo) : Code :=
  .jp 0 [13] false (first d cw) (readWord d.cn d.cc d.cf d.ct cw 0 6 74)

private theorem shortResult {ρ : Env} {k t f : Nat} {v : Val} (hp : Pins P d)
    (ht : 6 < t) (h6 : ρ.get? 6 = some v) :
    WideResult d f none (IxCC.Fir.eval P k ρ [] (tooShort d t)) := by
  unfold tooShort
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.falseArity])]
  rw [firEval_bind_ctor (vs := [.ctor d.cf [], .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, ht.ne, h6]) (by simp [hp.out])]
  exact ⟨_, firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)⟩

private theorem overflowResult {ρ : Env} {k t f hi : Nat} {v : Val} (hp : Pins P d)
    (ht : 18 < t) (h0 : ρ.get? 0 = some (.lit (.nat f)))
    (h18 : ρ.get? 18 = some (word cw d.cf d.ct true hi v)) :
    WideResult d f none (IxCC.Fir.eval P k ρ [] (overflow d cw t)) := by
  unfold overflow
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.falseArity])]
  rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := hi) (v := v)
    (by simp [IxCC.Src.NatMap.get?_insert, ht.ne, h18])]
  rw [firEval_bind_ctor (vs := [.ctor d.cf [], .lit (.nat f), .lit (.nat 0), .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, show 0 ≠ t by omega, h0])
    (by simp [hp.out])]
  exact ⟨_, firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)⟩

set_option maxHeartbeats 1000000 in
private theorem finishResult {ρ : Env} {k h f lo hi : Nat} {v1 v2 : Val} {rest : List Nat}
    (hp : Pins P d)
    (h0 : ρ.get? 0 = some (.lit (.nat f))) (h5 : ρ.get? 5 = some (.lit (.nat (tagR4 h))))
    (h13 : ρ.get? 13 = some (word cw d.cf d.ct true lo v1))
    (h18 : ρ.get? 18 = some (word cw d.cf d.ct true hi v2))
    (hh : h ≤ 64) (hl : lo < 4294967296) (hv : FirNatListVal d.cn.key d.cc.key rest v2) :
    let n := tagR5 h + (lo + 4294967296 * hi)
    WideResult d f (if n < u64Limit then some (n, rest) else none)
      (IxCC.Fir.eval P k ρ [] (finishEight d cw)) := by
  intro n
  have hn : n = tagR4 h + lo + 4294967296 * (1 + hi) := by unfold n tagR5; omega
  have ht : tagR4 h < 4294967296 := by unfold tagR4 tagR3 tagR2; omega
  unfold finishEight
  rw [getWord h18]
  rw [getWord (cf := d.cf) (ct := d.ct) (b := true) (n := lo) (v := v1)
    (by simp [IxCC.Src.NatMap.get?_insert, h13])]
  rw [firEval_bind_prim (evalRhs_natAdd (m := tagR4 h) (n := lo)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h5])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natBlt hp.hp (m := tagR4 h + lo) (n := 4294967296)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [br hp (b := Nat.blt (tagR4 h + lo) 4294967296) (by simp [IxCC.Src.NatMap.get?_insert_self])]
  by_cases carry : tagR4 h + lo < 4294967296
  · simp only [Nat.blt_eq, carry, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natAdd (m := 1) (n := hi) rfl
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natBlt hp.hp (m := 1 + hi) (n := 4294967296)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    rw [br hp (b := Nat.blt (1 + hi) 4294967296) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    by_cases ok : 1 + hi < 4294967296
    · have hn' : n < u64Limit := by unfold u64Limit; omega
      simp only [Nat.blt_eq, ok, hn', ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
      rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := hi) (v := v2)
        (by simp [IxCC.Src.NatMap.get?_insert, h18])]
      rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat (tagR4 h + lo)),
          .lit (.nat (1 + hi)), v2])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h0]) (by simp [hp.out])]
      refine ⟨v2, hv, firEval_ret_var ?_⟩
      rw [IxCC.Src.NatMap.get?_insert_self]
      unfold okVal
      rw [show n % 4294967296 = tagR4 h + lo by omega, show n / 4294967296 = 1 + hi by omega]
    · have hn' : ¬ n < u64Limit := by unfold u64Limit; omega
      simp only [Nat.blt_eq, ok, hn', ↓reduceIte]
      exact overflowResult (hi := hi) (v := v2) hp (by decide)
        (by simp [IxCC.Src.NatMap.get?_insert, h0]) (by simp [IxCC.Src.NatMap.get?_insert, h18])
  · simp only [Nat.blt_eq, carry, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natAdd (m := 1) (n := hi) rfl
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natAdd (m := 1 + hi) (n := 1)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    rw [firEval_bind_prim (evalRhs_natBlt hp.hp (m := 1 + hi + 1) (n := 4294967296)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    rw [br hp (b := Nat.blt (1 + hi + 1) 4294967296) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    by_cases ok : 1 + hi + 1 < 4294967296
    · have hn' : n < u64Limit := by unfold u64Limit; omega
      simp only [Nat.blt_eq, ok, hn', ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.hp.trueArity])]
      rw [firEval_bind_prim (evalRhs_natSub (m := tagR4 h + lo) (n := 4294967296)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := hi) (v := v2)
        (by simp [IxCC.Src.NatMap.get?_insert, h18])]
      rw [firEval_bind_ctor (vs := [.ctor d.ct [], .lit (.nat f), .lit (.nat (tagR4 h + lo - 4294967296)),
          .lit (.nat (1 + hi + 1)), v2])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h0]) (by simp [hp.out])]
      refine ⟨v2, hv, firEval_ret_var ?_⟩
      rw [IxCC.Src.NatMap.get?_insert_self]
      unfold okVal
      rw [show n % 4294967296 = tagR4 h + lo - 4294967296 by omega, show n / 4294967296 = 1 + hi + 1 by omega]
    · have hn' : ¬ n < u64Limit := by unfold u64Limit; omega
      simp only [Nat.blt_eq, ok, hn', ↓reduceIte]
      exact overflowResult (hi := hi) (v := v2) hp (by decide)
        (by simp [IxCC.Src.NatMap.get?_insert, h0]) (by simp [IxCC.Src.NatMap.get?_insert, h18])

private theorem twoWords {ns mid rest : List Nat} {lo hi : Nat}
    (a : Step ns true lo mid) (b : Step mid true hi rest) :
    decodeU64LENat 4 ns = some (lo, mid) ∧
    decodeU64LENat 8 ns = some (lo + 4294967296 * hi, rest) := by
  cases a with
  | full =>
    cases b with
    | full =>
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, Option.some.injEq, Prod.mk.injEq, and_true]
      unfold Lower.natLimit
      omega

theorem evalEight {ρ : Env} {k h f : Nat} {v : Val} {ns : List Nat}
    (hp : Pins P d) (hc : d.cc.arity = 2) (hw : cw.arity = 3)
    (h0 : ρ.get? 0 = some (.lit (.nat f))) (h5 : ρ.get? 5 = some (.lit (.nat (tagR4 h))))
    (h6 : ρ.get? 6 = some v) (hh : h ≤ 64) (hv : FirNatListVal d.cn.key d.cc.key ns v)
    (bound : ∀ x r, decodeU64LENat 8 ns = some (x,r) →
      x < 18446744073709551616 ∧ ∀ y s, decodeU64LENat 4 ns = some (y,s) → y < 4294967296) :
    WideResult d f (decodeTagNWideNat 3 h ns) (IxCC.Fir.eval P k ρ [] (eight d cw)) := by
  obtain ⟨b, lo, mid, v1, a, hv1, he⟩ :=
    evalStep (j := 0) (y := 13) (cont := first d cw) (k := k) (J := []) (t := 74)
      hp.hp hp.ne hc hw (by decide) h6 hv
  unfold eight
  rw [he]
  unfold first
  rw [getFlag (cw := cw) (cf := d.cf) (ct := d.ct) (b := b) (n := lo) (v := v1)
    (IxCC.Src.NatMap.get?_insert_self _ _ _)]
  rw [br hp (b := b) (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases b with
  | false =>
    have lt : ns.length < 8 := by have := a.flag; simp at this; omega
    rw [IxCC.AiurBackend.StreamElimStageB.decodeTagNWideNat_3_short lt]
    exact shortResult (v := v) hp (by decide) (by simp [IxCC.Src.NatMap.get?_insert, h6])
  | true =>
    simp only [↓reduceIte]
    rw [getTail (cf := d.cf) (ct := d.ct) (b := true) (n := lo) (v := v1)
      (by simp [IxCC.Src.NatMap.get?_insert])]
    let ρ1 := ((ρ.insert 13 (word cw d.cf d.ct true lo v1)).insert 14
      (firBoolVal d.cf d.ct true)).insert 17 v1
    obtain ⟨c, hi, rest, v2, b, hv2, he'⟩ :=
      evalStep (j := 1) (y := 18) (cont := second d cw) (k := k) (J := []) (t := 44)
        (ρ := ρ1) (x := 17) hp.hp hp.ne hc hw (by decide)
        (IxCC.Src.NatMap.get?_insert_self _ _ _) hv1
    rw [he']
    unfold second
    rw [getFlag (cw := cw) (cf := d.cf) (ct := d.ct) (b := c) (n := hi) (v := v2)
      (IxCC.Src.NatMap.get?_insert_self _ _ _)]
    rw [br hp (b := c) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases c with
    | false =>
      have lt : ns.length < 8 := by
        have ha := a.advance 4 (by decide)
        have hb := b.flag
        simp at hb
        omega
      rw [IxCC.AiurBackend.StreamElimStageB.decodeTagNWideNat_3_short lt]
      exact shortResult (v := v) hp (by decide) (by simp [ρ1, IxCC.Src.NatMap.get?_insert, h6])
    | true =>
      obtain ⟨hfour, height⟩ := twoWords a b
      have hl := (bound _ _ height).2 _ _ hfour
      simp only [decodeTagNWideNat, height, ↓reduceIte]
      exact finishResult (lo := lo) (hi := hi) (v1 := v1) (v2 := v2) hp
        (by simp [ρ1, IxCC.Src.NatMap.get?_insert, h0])
        (by simp [ρ1, IxCC.Src.NatMap.get?_insert, h5])
        (by simp [ρ1, IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) hh hl hv2

/-- info: 'IxCC.AiurBackend.StreamTagCalls.evalEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalEight

end IxCC.AiurBackend.StreamTagCalls
