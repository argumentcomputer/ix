import IxCCAiur.Compression.Refine.EndToEnd.StreamBlake

/-! # The generated BLAKE3 stack routines -/
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear
open CertifiedBindings23Concrete CodecBytesBoundSound StreamElimStageB
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice


structure Layout where
  cn : CtorInfo
  cc : CtorInfo
  cf : CtorInfo
  ct : CtorInfo
  sn : CtorInfo
  sc : CtorInfo
  cd : CtorInfo
  cb : CtorInfo
  cw : CtorInfo
  z : IxCC.Key.CtorKey
  u : IxCC.Key.CtorKey
  hash : FunId
  loop : FunId
  take : FunId
  comp : FunId
  merge : FunId
  finish : FunId
  fallback : FunId

/-- Input and output representations in the actual function table. -/
structure Pins (P : Program) (l : Layout) : Prop where
  bool : FirBoolPins P l.cf l.ct
  ne : l.cn.key ≠ l.cc.key
  sne : l.sn.key ≠ l.sc.key
  cn : l.cn.arity = 0
  sn : l.sn.arity = 0
  sc : l.sc.arity = 2
  cd : l.cd.arity = 8
  cb : l.cb.arity = 16
  cw : l.cw.arity = 3
  succ : P.known.natSucc = some l.u
  zu : l.z ≠ l.u

def Body (P : Program) (g : FunId) (ps : List Nat) (code : Code) : Prop :=
  ∃ fd, P.fun? g = some fd ∧ fd.params.map Prod.fst = ps ∧ fd.body = code

variable {P : Program} {l : Layout}

theorem Body.expand {g : FunId} {ps : List Nat} {code : Code}
    (h : Body P g ps code) {args : List Val} {k : Nat} (hlen : args.length = ps.length) :
    IxCC.Fir.run P (k + 1) g args = IxCC.Fir.eval P k (IxCC.Fir.bindAll .leaf ps args) [] code := by
  obtain ⟨fd, hfun, hps, hb⟩ := h
  rw [firRun_unfold hfun (by rw [hlen, ← hps, List.length_map]), hps, hb]

def stack (l : Layout) : List DigestWords → Val
  | [] => .ctor l.sn []
  | x :: xs => .ctor l.sc [digest l.cd x, stack l xs]

def ivArgs : List Arg :=
  [.lit (.nat 1779033703), .lit (.nat 3144134277), .lit (.nat 1013904242), .lit (.nat 2773480762),
   .lit (.nat 1359893119), .lit (.nat 2600822924), .lit (.nat 528734635), .lit (.nat 1541459225)]

def branch (l : Layout) (x : Nat) (no yes : Code) : Code :=
  .case x [.mk l.cf.key no, .mk l.ct.key yes] none

theorem evalBranch {x : Nat} {b : Bool} {ρ : Env} {k : Nat} {no yes : Code}
    (hp : Pins P l) (hx : ρ.get? x = some (firBoolVal l.cf l.ct b)) :
    IxCC.Fir.eval P k ρ [] (branch l x no yes) =
      IxCC.Fir.eval P k ρ [] (if b then yes else no) := by
  unfold branch
  rw [IxCC.Fir.eval, hx]
  cases b <;> simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hp.bool.keyNe]

theorem compressAt {k : Nat} (hc : Compress P l.comp l.cd l.cb) (hk : 3 ≤ k)
    (cv : DigestWords) (m : Block16) (ctr len flags : Nat) :
    IxCC.Fir.run P k l.comp [digest l.cd cv, block l.cb m, .lit (.nat ctr),
      .lit (.nat len), .lit (.nat flags)] = .ok (digest l.cd (compressNat cv m ctr len flags)) :=
  (IxCC.Fir.run_mono P _ _).ok hk (hc cv m ctr len flags)

private def node (l : Layout) (t x y : Nat) (cont : Code) : Code :=
  .bind t (.ctor l.cd ivArgs) <|
  .bind (t+1) (.proj x l.cd.key 0) <|
  .bind (t+2) (.proj x l.cd.key 1) <|
  .bind (t+3) (.proj x l.cd.key 2) <|
  .bind (t+4) (.proj x l.cd.key 3) <|
  .bind (t+5) (.proj x l.cd.key 4) <|
  .bind (t+6) (.proj x l.cd.key 5) <|
  .bind (t+7) (.proj x l.cd.key 6) <|
  .bind (t+8) (.proj x l.cd.key 7) <|
  .bind (t+9) (.proj y l.cd.key 0) <|
  .bind (t+10) (.proj y l.cd.key 1) <|
  .bind (t+11) (.proj y l.cd.key 2) <|
  .bind (t+12) (.proj y l.cd.key 3) <|
  .bind (t+13) (.proj y l.cd.key 4) <|
  .bind (t+14) (.proj y l.cd.key 5) <|
  .bind (t+15) (.proj y l.cd.key 6) <|
  .bind (t+16) (.proj y l.cd.key 7) <|
  .bind (t+17) (.ctor l.cb
    [.var (t+1), .var (t+2), .var (t+3), .var (t+4),
     .var (t+5), .var (t+6), .var (t+7), .var (t+8),
     .var (t+9), .var (t+10), .var (t+11), .var (t+12),
     .var (t+13), .var (t+14), .var (t+15), .var (t+16)]) cont

def mergeCode (l : Layout) : Code :=
  .case 2
    [.mk l.sn.key <|
       .bind 3 (.ctor l.sn []) <|
       .bind 4 (.ctor l.sc [.var 1, .var 3]) (.ret (.var 4)),
     .mk l.sc.key <|
       .bind 5 (.proj 2 l.sc.key 0) <|
       .bind 6 (.proj 2 l.sc.key 1) <|
       .bind 7 (.prim .natMod [.var 0, .lit (.nat 2)]) <|
       .bind 8 (.prim .natBeq [.var 7, .lit (.nat 0)]) <|
       branch l 8
         (.bind 9 (.ctor l.sc [.var 5, .var 6]) <|
          .bind 10 (.ctor l.sc [.var 1, .var 9]) (.ret (.var 10)))
         (.bind 11 (.prim .natDiv [.var 0, .lit (.nat 2)]) <|
          node l 12 5 1 <|
          .bind 30 (.call l.comp [.var 12, .var 29, .lit (.nat 0), .lit (.nat 64), .lit (.nat 4)]) <|
          .tcall l.merge [.var 11, .var 30, .var 6])] none

def finalizeCode (l : Layout) : Code :=
  .case 2
    [.mk l.sn.key <| node l 3 1 0 <|
       .tcall l.comp [.var 3, .var 20, .lit (.nat 0), .lit (.nat 64), .lit (.nat 12)],
     .mk l.sc.key <|
       .bind 21 (.proj 2 l.sc.key 0) <|
       .bind 22 (.proj 2 l.sc.key 1) <|
       node l 23 1 0 <|
       .bind 41 (.call l.comp [.var 23, .var 40, .lit (.nat 0), .lit (.nat 64), .lit (.nat 4)]) <|
       .tcall l.finish [.var 41, .var 21, .var 22]] none

private def fields (x : DigestWords) : List Val :=
  [.lit (.nat x.w0), .lit (.nat x.w1), .lit (.nat x.w2), .lit (.nat x.w3),
   .lit (.nat x.w4), .lit (.nat x.w5), .lit (.nat x.w6), .lit (.nat x.w7)]

set_option maxHeartbeats 1200000 in
private theorem evalNode {t x y k : Nat} {left right : DigestWords} {ρ : Env} {cont : Code}
    (hp : Pins P l) (hx : x < t) (hy : y < t)
    (hl : ρ.get? x = some (digest l.cd left)) (hr : ρ.get? y = some (digest l.cd right)) :
    ∃ ρ' : Env,
      (∀ z, z < t → ρ'.get? z = ρ.get? z) ∧
      ρ'.get? t = some (digest l.cd ivWords) ∧
      ρ'.get? (t+17) = some (block l.cb (parentBlock left right)) ∧
      IxCC.Fir.eval P k ρ [] (node l t x y cont) = IxCC.Fir.eval P k ρ' [] cont := by
  unfold node
  rw [firEval_bind_ctor (vs := fields ivWords) rfl (by simp [fields, hp.cd])]
  have hxt : ∀ n, x ≠ t + n := by intro n; omega
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w0))
    (by simp [IxCC.Src.NatMap.get?_insert, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w1))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w2))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w3))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w4))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w5))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w6))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields left) (ci := l.cd) (v := .lit (.nat left.w7))
    (by simp [IxCC.Src.NatMap.get?_insert, hxt, hx.ne, hl]; rfl) rfl rfl]
  have hyt : ∀ n, y ≠ t + n := by intro n; omega
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w0))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w1))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w2))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w3))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w4))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w5))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w6))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]
  rw [firEval_bind_proj (fs := fields right) (ci := l.cd) (v := .lit (.nat right.w7))
    (by simp [IxCC.Src.NatMap.get?_insert, hyt, hy.ne, hr]; rfl) rfl rfl]

  rw [firEval_bind_ctor (vs := fields left ++ fields right)
    (by simp [fields, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [fields, hp.cb])]
  refine ⟨_, ?_, ?_, ?_, rfl⟩
  · intro z hz
    have ht : ∀ n, z ≠ t+n := by intro n; omega
    simp [IxCC.Src.NatMap.get?_insert, ht, hz.ne]
  · simp [IxCC.Src.NatMap.get?_insert]; rfl
  · rw [IxCC.Src.NatMap.get?_insert_self]; rfl

private theorem popStep (n : Nat) : popcount n = n % 2 + popcount (n / 2) := by
  by_cases h : n = 0
  · subst n; simp
  · rw [popcount, dite_eq_right h]

/-- A completed chunk changes the number of stacked chaining values by
one push and one pop for each carry. -/
theorem mergeLength (n : Nat) (cv : DigestWords) (xs : List DigestWords)
    (h : xs.length = popcount n) :
    (mergeLoop (n+1) cv xs).length = popcount (n+1) := by
  induction xs generalizing n cv with
  | nil =>
    have hn : n = 0 := by
      by_contra! hne
      have positive : ∀ m : Nat, 0 < m → 0 < popcount m := by
        intro m
        induction m using Nat.strongRecOn with
        | _ m ih =>
          intro hm
          rw [popStep]
          by_cases hx : 0 < m / 2
          · have := ih (m/2) (by omega) hx
            omega
          · omega
      simp at h
      have := positive n (by omega)
      omega
    subst n
    rw [mergeLoop]
    change 1 = popcount 1
    rw [popStep]; simp [show popcount 0 = 0 by rw [popcount]; simp]
  | cons left rest ih =>
    rw [mergeLoop]
    simp only [List.length_cons] at h
    have hp := popStep n
    have hp' := popStep (n+1)
    split
    next he =>
      have := Nat.eq_of_beq_eq_true he
      change (n+1) % 2 = 0 at this
      have heq : Nat.div (n+1) 2 = n / 2 + 1 := by change (n+1) / 2 = _; omega
      rw [heq, ih (n/2) _ (by omega)]
      rw [← heq]
      change popcount ((n+1) / 2) = _
      omega
    next he =>
      have hne : (n+1) % 2 ≠ 0 := fun h' => he (h' ▸ Nat.beq_refl 0)
      have hq : (n+1) / 2 = n / 2 := by omega
      rw [hq] at hp'
      simp only [List.length_cons]
      omega

set_option maxHeartbeats 1000000 in
theorem runMerge (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hb : Body P l.merge [0,1,2] (mergeCode l))
    (t : Nat) (cv : DigestWords) (xs : List DigestWords) :
    IxCC.Fir.run P (mergeLoopFirDepth t xs.length) l.merge
      [.lit (.nat t), digest l.cd cv, stack l xs] = .ok (stack l (mergeLoop t cv xs)) := by
  induction xs generalizing t cv with
  | nil =>
    rw [show mergeLoopFirDepth t ([] : List DigestWords).length = 0+1 from rfl, hb.expand rfl]
    dsimp only [IxCC.Fir.bindAll, mergeCode]
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := l.sn) rfl
      (by simp [IxCC.Src.NatMap.get?_insert_self, stack])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.sn])]
    rw [firEval_bind_ctor (vs := [digest l.cd cv, .ctor l.sn []])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hp.sc])]
    exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | cons left xs ih =>
    rw [List.length_cons, mergeLoopFirDepth, mergeLoop]
    let k := if Nat.beq (Nat.mod t 2) 0 then max 4 (mergeLoopFirDepth (Nat.div t 2) xs.length) else 0
    rw [show (if Nat.beq (Nat.mod t 2) 0 then 1 + max 4 (mergeLoopFirDepth (Nat.div t 2) xs.length)
        else 1) = k + 1 by unfold k; split <;> omega, hb.expand rfl]
    dsimp only [IxCC.Fir.bindAll, mergeCode]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.sne (c := l.sc)
      (vs := [digest l.cd left, stack l xs]) rfl (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rw [firEval_bind_proj2_0 (ci := l.sc) (v0 := digest l.cd left) (v1 := stack l xs)
      (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl) rfl]
    rw [firEval_bind_proj2_1 (ci := l.sc) (v0 := digest l.cd left) (v1 := stack l xs)
      (by simp [IxCC.Src.NatMap.get?_insert, stack]) rfl]
    rw [firEval_bind_prim (evalRhs_natMod (m := t) (n := 2)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_bind_prim (evalRhs_natBeq hp.bool (m := Nat.mod t 2) (n := 0)
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl)]
    rw [evalBranch hp (b := Nat.beq (Nat.mod t 2) 0) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases ht : Nat.beq (Nat.mod t 2) 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_ctor (vs := [digest l.cd left, stack l xs])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hp.sc])]
      rw [firEval_bind_ctor (vs := [digest l.cd cv, stack l (left :: xs)])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, stack]) (by simp [hp.sc])]
      exact firEval_ret_var (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)
    | true =>
      simp only [↓reduceIte]
      have hk : k = max 4 (mergeLoopFirDepth (Nat.div t 2) xs.length) := by simp [k, ht]
      rw [firEval_bind_prim (evalRhs_natDiv (m := t) (n := 2)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      suffices h : ∀ ρ : Env, ρ.get? 5 = some (digest l.cd left) → ρ.get? 1 = some (digest l.cd cv) →
          ρ.get? 11 = some (.lit (.nat (Nat.div t 2))) → ρ.get? 6 = some (stack l xs) →
          IxCC.Fir.eval P k ρ [] (node l 12 5 1 <|
            .bind 30 (.call l.comp [.var 12, .var 29, .lit (.nat 0), .lit (.nat 64), .lit (.nat 4)]) <|
            .tcall l.merge [.var 11, .var 30, .var 6]) =
          .ok (stack l (mergeLoop (Nat.div t 2) (parentCV left cv) xs)) by
        apply h <;> simp [IxCC.Src.NatMap.get?_insert]
        rfl
      intro ρ hl hr h11 h6
      obtain ⟨ρ', preserve, hiv, hm, he⟩ := evalNode (k := k)
        (cont := .bind 30 (.call l.comp [.var 12, .var 29, .lit (.nat 0), .lit (.nat 64), .lit (.nat 4)]) <|
          .tcall l.merge [.var 11, .var 30, .var 6]) (t := 12) hp (by decide) (by decide) hl hr
      rw [he]
      rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, hiv, show ρ'.get? 29 = _ from hm])
        (compressAt (l := l) hc (by omega) ivWords (parentBlock left cv) 0 64 4)]
      rw [firEval_tcall (vs := [.lit (.nat (Nat.div t 2)), digest l.cd (parentCV left cv), stack l xs])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
          preserve 11 (by decide), preserve 6 (by decide), h11, h6, parentCV])]
      exact (IxCC.Fir.run_mono P _ _).ok (by omega) (ih (Nat.div t 2) (parentCV left cv))

/-- info: 'IxCC.AiurBackend.StreamBlake.runMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runMerge

theorem runFinalize (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hb : Body P l.finish [0,1,2] (finalizeCode l))
    (right left : DigestWords) (xs : List DigestWords) :
    IxCC.Fir.run P (xs.length + 4) l.finish [digest l.cd right, digest l.cd left, stack l xs] =
      .ok (digest l.cd (finalizeStack right left xs)) := by
  induction xs generalizing left right with
  | nil =>
    rw [hb.expand rfl]
    dsimp only [IxCC.Fir.bindAll, finalizeCode]
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := l.sn) rfl
      (by simp [IxCC.Src.NatMap.get?_insert_self, stack])]
    let ρ := ((IxCC.Src.NatMap.leaf.insert 0 (digest l.cd right)).insert 1
      (digest l.cd left)).insert 2 (stack l [])
    obtain ⟨ρ', _, hiv, hm, he⟩ := evalNode (k := 3) (ρ := ρ) (x := 1) (y := 0)
      (left := left) (right := right) (t := 3)
      (cont := .tcall l.comp [.var 3, .var 20, .lit (.nat 0), .lit (.nat 64), .lit (.nat 12)])
      hp (by decide) (by decide) (by simp [ρ, IxCC.Src.NatMap.get?_insert])
      (by simp [ρ, IxCC.Src.NatMap.get?_insert])
    refine he.trans ?_
    rw [firEval_tcall (vs := [digest l.cd ivWords, block l.cb (parentBlock left right),
        .lit (.nat 0), .lit (.nat 64), .lit (.nat 12)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, hiv, show ρ'.get? 20 = _ from hm])]
    exact hc ivWords (parentBlock left right) 0 64 12
  | cons next rest ih =>
    rw [hb.expand rfl]
    dsimp only [IxCC.Fir.bindAll, finalizeCode]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.sne (c := l.sc)
      (vs := [digest l.cd next, stack l rest]) rfl (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rw [firEval_bind_proj2_0 (ci := l.sc) (v0 := digest l.cd next) (v1 := stack l rest)
      (by rw [IxCC.Src.NatMap.get?_insert_self]; rfl) rfl]
    rw [firEval_bind_proj2_1 (ci := l.sc) (v0 := digest l.cd next) (v1 := stack l rest)
      (by simp [IxCC.Src.NatMap.get?_insert, stack]) rfl]
    let ρ := ((((IxCC.Src.NatMap.leaf.insert 0 (digest l.cd right)).insert 1
      (digest l.cd left)).insert 2 (stack l (next :: rest))).insert 21
      (digest l.cd next)).insert 22 (stack l rest)
    obtain ⟨ρ', preserve, hiv, hm, he⟩ := evalNode (k := rest.length + 4)
      (ρ := ρ) (x := 1) (y := 0) (left := left) (right := right) (t := 23)
      (cont := .bind 41 (.call l.comp [.var 23, .var 40, .lit (.nat 0), .lit (.nat 64), .lit (.nat 4)]) <|
        .tcall l.finish [.var 41, .var 21, .var 22])
      hp (by decide) (by decide) (by simp [ρ, IxCC.Src.NatMap.get?_insert])
      (by simp [ρ, IxCC.Src.NatMap.get?_insert])
    refine he.trans ?_
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, hiv, show ρ'.get? 40 = _ from hm])
      (compressAt (l := l) hc (by omega) ivWords (parentBlock left right) 0 64 4)]
    rw [firEval_tcall (vs := [digest l.cd (parentCV left right), digest l.cd next, stack l rest])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        preserve 21 (by decide), preserve 22 (by decide), ρ, parentCV])]
    exact ih (parentCV left right) next

/-- info: 'IxCC.AiurBackend.StreamBlake.runFinalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runFinalize

end IxCC.AiurBackend.StreamBlake
