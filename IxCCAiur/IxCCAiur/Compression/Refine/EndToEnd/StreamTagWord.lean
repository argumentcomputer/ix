import IxCCAiur.StreamElimStageB
import IxCCAiur.CertifiedBindings23Concrete
import IxCCAiur.CertifiedBindingsCodecBytes

/-! The linked word reader for two-, three- and four-byte tag payloads.
A short input reconstructs the prefix with fresh cons constructors. The
successful case preserves the actual unconsumed suffix. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamTagWord

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open StreamElimStageB CodecBytesBoundSound CertifiedBindings23Concrete CertifiedBindingsCodecBytes

variable {P : Program} {cn cc cf ct cw : CtorInfo} {ρ : Env}

private def pop (cn cc : CtorInfo) (s x : Nat) (no yes : Code) : Code :=
  .case s [.mk cn.key no, .mk cc.key <|
    .bind x (.proj s cc.key 0) <| .bind (x+1) (.proj s cc.key 1) yes] none

private def restore (cc : CtorInfo) (b s x : Nat) (cont : Code) : Code :=
  .bind x (.ctor cc [.var b, .var s]) cont

private def fail (cf cw : CtorInfo) (s x : Nat) : Code :=
  .bind x (.ctor cf []) <|
  .bind (x+1) (.ctor cw [.var x, .lit (.nat 0), .var s]) (.ret (.var (x+1)))

private def pack (l h x : Nat) (cont : Code) : Code :=
  .bind x (.prim .natMul [.lit (.nat 256), .var h]) <|
  .bind (x+1) (.prim .natAdd [.var l, .var x]) cont

private def done (cw : CtorInfo) (t n s x : Nat) : Code :=
  .bind x (.ctor cw [.var t, .var n, .var s]) (.ret (.var x))

private def read2 (cn cc cf ct cw : CtorInfo) : Code :=
  pop cn cc 1 60 (fail cf cw 1 58) <|
  pop cn cc 61 65 (restore cc 60 61 62 (fail cf cw 62 63)) <|
    .bind 67 (.ctor ct []) <| pack 60 65 68 (done cw 67 69 66 70)

private def read3 (cn cc cf ct cw : CtorInfo) : Code :=
  pop cn cc 1 39 (fail cf cw 1 37) <|
  pop cn cc 40 44 (restore cc 39 40 41 (fail cf cw 41 42)) <|
  pop cn cc 45 50 (restore cc 44 45 46 <| restore cc 39 46 47 (fail cf cw 47 48)) <|
    .bind 52 (.ctor ct []) <| pack 44 50 53 <| pack 39 54 55 (done cw 52 56 51 57)

private def read4 (cn cc cf ct cw : CtorInfo) : Code :=
  pop cn cc 1 9 (fail cf cw 1 7) <|
  pop cn cc 10 14 (restore cc 9 10 11 (fail cf cw 11 12)) <|
  pop cn cc 15 20 (restore cc 14 15 16 <| restore cc 9 16 17 (fail cf cw 17 18)) <|
  pop cn cc 21 27 (restore cc 20 21 22 <| restore cc 14 22 23 <|
    restore cc 9 23 24 (fail cf cw 24 25)) <|
    .bind 29 (.ctor ct []) <| pack 20 27 30 <| pack 14 31 32 <| pack 9 33 34 (done cw 29 35 28 36)

private def width (cf ct : CtorInfo) (x : Nat) (no yes : Code) : Code :=
  .bind x (.prim .natBeq [.var 0, .lit (.nat x)]) <|
    .case x [.mk cf.key no, .mk ct.key yes] none

def code (cn cc cf ct cw : CtorInfo) : Code :=
  width cf ct 2
    (width cf ct 3 (width cf ct 4 (fail cf cw 1 5) (read4 cn cc cf ct cw)) (read3 cn cc cf ct cw))
    (read2 cn cc cf ct cw)

private theorem popNil {c : CtorInfo} {s x : Nat} {no yes : Code}
    (hk : c.key = cn.key) (hs : ρ.get? s = some (.ctor c [])) :
    IxCC.Fir.eval P 0 ρ [] (pop cn cc s x no yes) = IxCC.Fir.eval P 0 ρ [] no := by
  unfold pop
  rw [← hk]
  exact firEval_case_byteList_nil hs

private theorem popCons {c : CtorInfo} {s x b : Nat} {no yes : Code} {v : Val}
    (hne : cn.key ≠ cc.key) (hsx : s ≠ x) (hk : c.key = cc.key)
    (hs : ρ.get? s = some (.ctor c [.lit (.nat b), v])) :
    IxCC.Fir.eval P 0 ρ [] (pop cn cc s x no yes) =
      IxCC.Fir.eval P 0 ((ρ.insert x (.lit (.nat b))).insert (x+1) v) [] yes := by
  unfold pop
  rw [← hk] at hne ⊢
  rw [firEval_case_byteList_cons hne hs, firEval_bind_proj2_0 hs rfl]
  rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := v)
    (by simp [IxCC.Src.NatMap.get?_insert, hsx, hs]) rfl]

private theorem evalRestore {b s x : Nat} {v w : Val} {cont : Code}
    (hc : cc.arity = 2) (hb : ρ.get? b = some v) (hs : ρ.get? s = some w) :
    IxCC.Fir.eval P 0 ρ [] (restore cc b s x cont) =
      IxCC.Fir.eval P 0 (ρ.insert x (.ctor cc [v, w])) [] cont := by
  unfold restore
  rw [firEval_bind_ctor (vs := [v,w]) (by simp [IxCC.Fir.evalArgs, Arg.eval, hb, hs]) (by simp [hc])]

private theorem evalFail {s x : Nat} {v : Val}
    (hf : cf.arity = 0) (hw : cw.arity = 3) (hsx : s ≠ x) (hs : ρ.get? s = some v) :
    ∃ r, IxCC.Fir.eval P 0 ρ [] (fail cf cw s x) =
      .ok (.ctor cw [.ctor cf [], .lit (.nat 0), r]) := by
  unfold fail
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hf])]
  rw [firEval_bind_ctor (vs := [.ctor cf [], .lit (.nat 0), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hsx, hs]) (by simp [hw])]
  exact ⟨v, firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])⟩

private theorem evalPack {l h x a b : Nat} {cont : Code} (hlx : l ≠ x)
    (hl : ρ.get? l = some (.lit (.nat a))) (hh : ρ.get? h = some (.lit (.nat b))) :
    IxCC.Fir.eval P 0 ρ [] (pack l h x cont) =
      IxCC.Fir.eval P 0 ((ρ.insert x (.lit (.nat (256*b)))).insert
        (x+1) (.lit (.nat (a+256*b)))) [] cont := by
  unfold pack
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b) rfl (by simp [Arg.eval, hh]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := a) (n := 256*b)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hlx, hl])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]

private theorem evalDone {t n s x a : Nat} {v : Val}
    (hw : cw.arity = 3) (ht : ρ.get? t = some (.ctor ct []))
    (hn : ρ.get? n = some (.lit (.nat a))) (hs : ρ.get? s = some v) :
    IxCC.Fir.eval P 0 ρ [] (done cw t n s x) = .ok (.ctor cw [.ctor ct [], .lit (.nat a), v]) := by
  unfold done
  rw [firEval_bind_ctor (vs := [.ctor ct [], .lit (.nat a), v])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, ht, hn, hs]) (by simp [hw])]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

private theorem evalWidth {k x : Nat} {no yes : Code} (hp : FirBoolPins P cf ct)
    (h : ρ.get? 0 = some (.lit (.nat k))) :
    IxCC.Fir.eval P 0 ρ [] (width cf ct x no yes) =
      IxCC.Fir.eval P 0 (ρ.insert x (firBoolVal cf ct (Nat.beq k x))) []
        (if Nat.beq k x then yes else no) := by
  unfold width
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := k) (n := x) (by simp [Arg.eval, h]) rfl)]
  cases Nat.beq k x
  · exact firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)
  · exact firEval_case_byteList_cons hp.keyNe (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

private theorem evalRead2 {ns : List Nat} {v : Val}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3) (hs : ρ.get? 1 = some v)
    (hv : FirNatListVal cn.key cc.key ns v) :
    match decodeU64LENat 2 ns with
    | some (n, rest) => ∃ r, FirNatListVal cn.key cc.key rest r ∧
        IxCC.Fir.eval P 0 ρ [] (read2 cn cc cf ct cw) = .ok (.ctor cw [.ctor ct [], .lit (.nat n), r])
    | none => ∃ r, IxCC.Fir.eval P 0 ρ [] (read2 cn cc cf ct cw) =
        .ok (.ctor cw [.ctor cf [], .lit (.nat 0), r]) := by
  unfold read2
  cases hv with
  | nil hk =>
    rw [popNil hk hs]
    exact evalFail hp.falseArity hw (by decide) hs
  | @cons _ hk b0 _ _ hv =>
    rw [popCons hne (by decide) hk hs]
    cases hv with
    | nil hk =>
      rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
        (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
    | @cons _ hk b1 _ _ hv =>
      rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      rw [evalPack (a := b0) (b := b1) (by decide)
        (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
      refine ⟨_, hv, ?_⟩
      rw [evalDone (ct := ct) (a := b0 + 256 * (b1)) hw
        (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert_self])
        (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]

private theorem evalRead3 {ns : List Nat} {v : Val}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3) (hs : ρ.get? 1 = some v)
    (hv : FirNatListVal cn.key cc.key ns v) :
    match decodeU64LENat 3 ns with
    | some (n, rest) => ∃ r, FirNatListVal cn.key cc.key rest r ∧
        IxCC.Fir.eval P 0 ρ [] (read3 cn cc cf ct cw) = .ok (.ctor cw [.ctor ct [], .lit (.nat n), r])
    | none => ∃ r, IxCC.Fir.eval P 0 ρ [] (read3 cn cc cf ct cw) =
        .ok (.ctor cw [.ctor cf [], .lit (.nat 0), r]) := by
  unfold read3
  cases hv with
  | nil hk =>
    rw [popNil hk hs]
    exact evalFail hp.falseArity hw (by decide) hs
  | @cons _ hk b0 _ _ hv =>
    rw [popCons hne (by decide) hk hs]
    cases hv with
    | nil hk =>
      rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
        (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
    | @cons _ hk b1 _ _ hv =>
      rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      cases hv with
      | nil hk =>
        rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
          (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
          (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
      | @cons _ hk b2 _ _ hv =>
        rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
        rw [evalPack (a := b1) (b := b2) (by decide)
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
        rw [evalPack (a := b0) (b := b1 + 256 * (b2)) (by decide)
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
        refine ⟨_, hv, ?_⟩
        rw [evalDone (ct := ct) (a := b0 + 256 * (b1 + 256 * (b2))) hw
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert_self])
          (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
        rw [show b0 + 256 * (b1 + 256 * (b2)) = b0 + 256 * b1 + 65536 * b2 by omega]

private theorem evalRead4 {ns : List Nat} {v : Val}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hc : cc.arity = 2) (hw : cw.arity = 3) (hs : ρ.get? 1 = some v)
    (hv : FirNatListVal cn.key cc.key ns v) :
    match decodeU64LENat 4 ns with
    | some (n, rest) => ∃ r, FirNatListVal cn.key cc.key rest r ∧
        IxCC.Fir.eval P 0 ρ [] (read4 cn cc cf ct cw) = .ok (.ctor cw [.ctor ct [], .lit (.nat n), r])
    | none => ∃ r, IxCC.Fir.eval P 0 ρ [] (read4 cn cc cf ct cw) =
        .ok (.ctor cw [.ctor cf [], .lit (.nat 0), r]) := by
  unfold read4
  cases hv with
  | nil hk =>
    rw [popNil hk hs]
    exact evalFail hp.falseArity hw (by decide) hs
  | @cons _ hk b0 _ _ hv =>
    rw [popCons hne (by decide) hk hs]
    cases hv with
    | nil hk =>
      rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
        (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
    | @cons _ hk b1 _ _ hv =>
      rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
      cases hv with
      | nil hk =>
        rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
          (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
          (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
      | @cons _ hk b2 _ _ hv =>
        rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
        cases hv with
        | nil hk =>
          rw [popNil hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [evalRestore hc (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          exact evalFail hp.falseArity hw (by decide) (IxCC.Src.NatMap.get?_insert_self _ _ _)
        | @cons _ hk b3 _ _ hv =>
          rw [popCons hne (by decide) hk (IxCC.Src.NatMap.get?_insert_self _ _ _)]
          rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
          rw [evalPack (a := b2) (b := b3) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b1) (b := b2 + 256 * (b3)) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          rw [evalPack (a := b0) (b := b1 + 256 * (b2 + 256 * (b3))) (by decide)
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
          refine ⟨_, hv, ?_⟩
          rw [evalDone (ct := ct) (a := b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) hw
            (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert_self])
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
          rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * (b3))) = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 by omega]

theorem run {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep} {k : Nat} {ns : List Nat} {v : Val}
    (hp : FirBoolPins P cf ct) (hne : cn.key ≠ cc.key)
    (hConsAr : cc.arity = 2) (hWordAr : cw.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0,r0), (1,r1)])
    (hbody : fd.body = code cn cc cf ct cw)
    (hk : k = 2 ∨ k = 3 ∨ k = 4) (hv : FirNatListVal cn.key cc.key ns v) :
    match decodeU64LENat k ns with
    | some (n, rest) => ∃ r, FirNatListVal cn.key cc.key rest r ∧
        IxCC.Fir.run P 1 g [.lit (.nat k), v] = .ok (.ctor cw [.ctor ct [], .lit (.nat n), r])
    | none => ∃ r, IxCC.Fir.run P 1 g [.lit (.nat k), v] =
        .ok (.ctor cw [.ctor cf [], .lit (.nat 0), r]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, code]
  rcases hk with rfl | rfl | rfl
  · rw [evalWidth (k := 2) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 2 2 = true by rfl, ↓reduceIte]
    exact evalRead2 hp hne hConsAr hWordAr (by simp [IxCC.Src.NatMap.get?_insert]) hv
  · rw [evalWidth (k := 3) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 3 2 = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [evalWidth (k := 3) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 3 3 = true by rfl, ↓reduceIte]
    exact evalRead3 hp hne hConsAr hWordAr (by simp [IxCC.Src.NatMap.get?_insert]) hv
  · rw [evalWidth (k := 4) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 4 2 = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [evalWidth (k := 4) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 4 3 = false by rfl, Bool.false_eq_true, ↓reduceIte]
    rw [evalWidth (k := 4) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    simp only [show Nat.beq 4 4 = true by rfl, ↓reduceIte]
    exact evalRead4 hp hne hConsAr hWordAr (by simp [IxCC.Src.NatMap.get?_insert]) hv

/-- info: 'IxCC.AiurBackend.StreamTagWord.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run

end IxCC.AiurBackend.StreamTagWord
