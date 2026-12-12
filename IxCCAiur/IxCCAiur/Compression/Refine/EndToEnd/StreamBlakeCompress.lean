import IxCCAiur.Compression.Refine.EndToEnd.StreamBlake

/-! The linked compression body precomputes the sixteen message projections,
uses the same round function seven times, and returns eight XORs. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open CertifiedBindings23Concrete
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear

variable {P : Program} {cd cb : CtorInfo} {round : FunId} {ρ : Env}

private def initCode (cd cb : CtorInfo) (round : FunId) (cont : Code) : Code :=
  .bind 5 (.proj 0 cd.key 0) <|
  .bind 6 (.proj 0 cd.key 1) <|
  .bind 7 (.proj 0 cd.key 2) <|
  .bind 8 (.proj 0 cd.key 3) <|
  .bind 9 (.proj 0 cd.key 4) <|
  .bind 10 (.proj 0 cd.key 5) <|
  .bind 11 (.proj 0 cd.key 6) <|
  .bind 12 (.proj 0 cd.key 7) <|
  .bind 13 (.prim .natMod [.var 2, .lit (.nat 4294967296)]) <|
  .bind 14 (.prim .natDiv [.var 2, .lit (.nat 4294967296)]) <|
  .bind 15 (.prim .natMod [.var 14, .lit (.nat 4294967296)]) <|
  .bind 16 (.prim .natMod [.var 3, .lit (.nat 4294967296)]) <|
  .bind 17 (.prim .natMod [.var 4, .lit (.nat 4294967296)]) <|
  .bind 18 (.ctor cb [.var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12,
    .lit (.nat 1779033703), .lit (.nat 3144134277),
    .lit (.nat 1013904242), .lit (.nat 2773480762),
    .var 13, .var 15, .var 16, .var 17]) <|
  .bind 19 (.call round [.var 18, .var 1]) <|
    cont

private def scheduleCode (cb : CtorInfo) (cont : Code) : Code :=
  .bind 20 (.proj 1 cb.key 2) <|
  .bind 21 (.proj 1 cb.key 6) <|
  .bind 22 (.proj 1 cb.key 3) <|
  .bind 23 (.proj 1 cb.key 10) <|
  .bind 24 (.proj 1 cb.key 7) <|
  .bind 25 (.proj 1 cb.key 0) <|
  .bind 26 (.proj 1 cb.key 4) <|
  .bind 27 (.proj 1 cb.key 13) <|
  .bind 28 (.proj 1 cb.key 1) <|
  .bind 29 (.proj 1 cb.key 11) <|
  .bind 30 (.proj 1 cb.key 12) <|
  .bind 31 (.proj 1 cb.key 5) <|
  .bind 32 (.proj 1 cb.key 9) <|
  .bind 33 (.proj 1 cb.key 14) <|
  .bind 34 (.proj 1 cb.key 15) <|
  .bind 35 (.proj 1 cb.key 8) <|
    cont

private def roundsCode (cb : CtorInfo) (round : FunId) (cont : Code) : Code :=
  .bind 36 (.ctor cb [.var 20, .var 21, .var 22, .var 23, .var 24, .var 25, .var 26, .var 27,
    .var 28, .var 29, .var 30, .var 31, .var 32, .var 33, .var 34, .var 35]) <|
  .bind 37 (.call round [.var 19, .var 36]) <|
  .bind 38 (.ctor cb [.var 22, .var 26, .var 23, .var 30, .var 27, .var 20, .var 24, .var 33,
    .var 21, .var 31, .var 32, .var 25, .var 29, .var 34, .var 35, .var 28]) <|
  .bind 39 (.call round [.var 37, .var 38]) <|
  .bind 40 (.ctor cb [.var 23, .var 24, .var 30, .var 32, .var 33, .var 22, .var 27, .var 34,
    .var 26, .var 25, .var 29, .var 20, .var 31, .var 35, .var 28, .var 21]) <|
  .bind 41 (.call round [.var 39, .var 40]) <|
  .bind 42 (.ctor cb [.var 30, .var 27, .var 32, .var 29, .var 34, .var 23, .var 33, .var 35,
    .var 24, .var 20, .var 31, .var 22, .var 25, .var 28, .var 21, .var 26]) <|
  .bind 43 (.call round [.var 41, .var 42]) <|
  .bind 44 (.ctor cb [.var 32, .var 33, .var 29, .var 31, .var 35, .var 30, .var 34, .var 28,
    .var 27, .var 22, .var 25, .var 23, .var 20, .var 21, .var 26, .var 24]) <|
  .bind 45 (.call round [.var 43, .var 44]) <|
  .bind 46 (.ctor cb [.var 29, .var 34, .var 31, .var 25, .var 28, .var 32, .var 35, .var 21,
    .var 33, .var 23, .var 20, .var 30, .var 22, .var 26, .var 24, .var 27]) <|
  .bind 47 (.call round [.var 45, .var 46]) <|
    cont

private def finalCode (cd cb : CtorInfo) : Code :=
  .bind 48 (.proj 47 cb.key 0) <|
  .bind 49 (.proj 47 cb.key 8) <|
  .bind 50 (.prim .natXor [.var 48, .var 49]) <|
  .bind 51 (.proj 47 cb.key 1) <|
  .bind 52 (.proj 47 cb.key 9) <|
  .bind 53 (.prim .natXor [.var 51, .var 52]) <|
  .bind 54 (.proj 47 cb.key 2) <|
  .bind 55 (.proj 47 cb.key 10) <|
  .bind 56 (.prim .natXor [.var 54, .var 55]) <|
  .bind 57 (.proj 47 cb.key 3) <|
  .bind 58 (.proj 47 cb.key 11) <|
  .bind 59 (.prim .natXor [.var 57, .var 58]) <|
  .bind 60 (.proj 47 cb.key 4) <|
  .bind 61 (.proj 47 cb.key 12) <|
  .bind 62 (.prim .natXor [.var 60, .var 61]) <|
  .bind 63 (.proj 47 cb.key 5) <|
  .bind 64 (.proj 47 cb.key 13) <|
  .bind 65 (.prim .natXor [.var 63, .var 64]) <|
  .bind 66 (.proj 47 cb.key 6) <|
  .bind 67 (.proj 47 cb.key 14) <|
  .bind 68 (.prim .natXor [.var 66, .var 67]) <|
  .bind 69 (.proj 47 cb.key 7) <|
  .bind 70 (.proj 47 cb.key 15) <|
  .bind 71 (.prim .natXor [.var 69, .var 70]) <|
  .bind 72 (.ctor cd [.var 50, .var 53, .var 56, .var 59, .var 62, .var 65, .var 68, .var 71]) <|
    .ret (.var 72)


def compressCode (cd cb : CtorInfo) (round : FunId) : Code :=
  initCode cd cb round <| scheduleCode cb <| roundsCode cb round (finalCode cd cb)

private theorem evalXorRhs {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natXor [a, b]) = .ok (.lit (.nat (Nat.xor m n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]

private theorem evalMkBlock {x : Nat} {args : List Arg} {b : Block16} {cont : Code}
    (hb : cb.arity = 16)
    (h : IxCC.Fir.evalArgs ρ args = some
      [.lit (.nat b.m0), .lit (.nat b.m1), .lit (.nat b.m2), .lit (.nat b.m3),
       .lit (.nat b.m4), .lit (.nat b.m5), .lit (.nat b.m6), .lit (.nat b.m7),
       .lit (.nat b.m8), .lit (.nat b.m9), .lit (.nat b.m10), .lit (.nat b.m11),
       .lit (.nat b.m12), .lit (.nat b.m13), .lit (.nat b.m14), .lit (.nat b.m15)]) :
    IxCC.Fir.eval P 2 ρ [] (.bind x (.ctor cb args) cont) =
      IxCC.Fir.eval P 2 (ρ.insert x (block cb b)) [] cont :=
  firEval_bind_ctor h (by simp [hb])

private theorem evalRound {x a b : Nat} {s m : Block16} {cont : Code}
    (hr : Round P round cb) (hs : ρ.get? a = some (block cb s)) (hm : ρ.get? b = some (block cb m)) :
    IxCC.Fir.eval P 2 ρ [] (.bind x (.call round [.var a, .var b]) cont) =
      IxCC.Fir.eval P 2 (ρ.insert x (block cb (roundNat s m))) [] cont :=
  firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, hs, hm])
    ((IxCC.Fir.run_mono P _ _).ok (by decide : 1 ≤ 2) (hr s m))

private theorem getBlock {x y i w : Nat} {cont : Code} {b : Block16}
    (h : ρ.get? y = some (block cb b))
    (hi : ([.lit (.nat b.m0), .lit (.nat b.m1), .lit (.nat b.m2), .lit (.nat b.m3),
      .lit (.nat b.m4), .lit (.nat b.m5), .lit (.nat b.m6), .lit (.nat b.m7),
      .lit (.nat b.m8), .lit (.nat b.m9), .lit (.nat b.m10), .lit (.nat b.m11),
      .lit (.nat b.m12), .lit (.nat b.m13), .lit (.nat b.m14), .lit (.nat b.m15)] : List Val)[i]? = some (.lit (.nat w))) :
    IxCC.Fir.eval P 2 ρ [] (.bind x (.proj y cb.key i) cont) =
      IxCC.Fir.eval P 2 (ρ.insert x (.lit (.nat w))) [] cont :=
  firEval_bind_proj h rfl hi

private theorem getDigest {x y i w : Nat} {cont : Code} {b : DigestWords}
    (h : ρ.get? y = some (digest cd b))
    (hi : ([.lit (.nat b.w0), .lit (.nat b.w1), .lit (.nat b.w2), .lit (.nat b.w3),
      .lit (.nat b.w4), .lit (.nat b.w5), .lit (.nat b.w6), .lit (.nat b.w7)] : List Val)[i]? = some (.lit (.nat w))) :
    IxCC.Fir.eval P 2 ρ [] (.bind x (.proj y cd.key i) cont) =
      IxCC.Fir.eval P 2 (ρ.insert x (.lit (.nat w))) [] cont :=
  firEval_bind_proj h rfl hi

set_option maxHeartbeats 2000000 in
private theorem evalInit {cv : DigestWords} {m : Block16} {ctr len flags : Nat} {cont : Code}
    (hb : cb.arity = 16) (hr : Round P round cb)
    (h0 : ρ.get? 0 = some (digest cd cv)) (h1 : ρ.get? 1 = some (block cb m))
    (h2 : ρ.get? 2 = some (.lit (.nat ctr))) (h3 : ρ.get? 3 = some (.lit (.nat len)))
    (h4 : ρ.get? 4 = some (.lit (.nat flags))) :
    ∃ ρ' : Env, ρ'.get? 1 = some (block cb m) ∧
      ρ'.get? 19 = some (block cb (roundNat (initState cv ctr len flags) m)) ∧
      IxCC.Fir.eval P 2 ρ [] (initCode cd cb round cont) = IxCC.Fir.eval P 2 ρ' [] cont := by
  unfold initCode
  rw [getDigest (w := cv.w0) h0 rfl]
  rw [getDigest (b := cv) (w := cv.w1)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w2)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w3)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w4)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w5)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w6)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [getDigest (b := cv) (w := cv.w7)
    (by simp [IxCC.Src.NatMap.get?_insert, h0]) rfl]
  rw [firEval_bind_prim (evalRhs_natMod (m := ctr) (n := mod32)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h2]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := ctr) (n := mod32)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h2]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := ctr/mod32) (n := mod32)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := len) (n := mod32)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h3]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := flags) (n := mod32)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h4]) rfl)]
  rw [evalMkBlock (b := initState cv ctr len flags) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, initState, mod32]
        exact ⟨rfl, rfl, rfl, rfl⟩)]
  rw [evalRound (s := initState cv ctr len flags) (m := m) hr
    (by simp [IxCC.Src.NatMap.get?_insert_self]) (by simp [IxCC.Src.NatMap.get?_insert, h1])]
  exact ⟨_, by simp [IxCC.Src.NatMap.get?_insert, h1],
    by simp [IxCC.Src.NatMap.get?_insert_self], rfl⟩

private def Schedule (ρ : Env) (m : Block16) : Prop :=
  ρ.get? 20 = some (.lit (.nat m.m2)) ∧
  ρ.get? 21 = some (.lit (.nat m.m6)) ∧
  ρ.get? 22 = some (.lit (.nat m.m3)) ∧
  ρ.get? 23 = some (.lit (.nat m.m10)) ∧
  ρ.get? 24 = some (.lit (.nat m.m7)) ∧
  ρ.get? 25 = some (.lit (.nat m.m0)) ∧
  ρ.get? 26 = some (.lit (.nat m.m4)) ∧
  ρ.get? 27 = some (.lit (.nat m.m13)) ∧
  ρ.get? 28 = some (.lit (.nat m.m1)) ∧
  ρ.get? 29 = some (.lit (.nat m.m11)) ∧
  ρ.get? 30 = some (.lit (.nat m.m12)) ∧
  ρ.get? 31 = some (.lit (.nat m.m5)) ∧
  ρ.get? 32 = some (.lit (.nat m.m9)) ∧
  ρ.get? 33 = some (.lit (.nat m.m14)) ∧
  ρ.get? 34 = some (.lit (.nat m.m15)) ∧
  ρ.get? 35 = some (.lit (.nat m.m8))

set_option maxHeartbeats 2000000 in
private theorem evalSchedule {s m : Block16} {cont : Code}
    (h1 : ρ.get? 1 = some (block cb m)) (h19 : ρ.get? 19 = some (block cb s)) :
    ∃ ρ' : Env, Schedule ρ' m ∧ ρ'.get? 19 = some (block cb s) ∧
      IxCC.Fir.eval P 2 ρ [] (scheduleCode cb cont) = IxCC.Fir.eval P 2 ρ' [] cont := by
  unfold scheduleCode
  rw [getBlock (w := m.m2) h1 rfl]
  rw [getBlock (b := m) (w := m.m6)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m3)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m10)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m7)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m0)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m4)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m13)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m1)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m11)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m12)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m5)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m9)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m14)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m15)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  rw [getBlock (b := m) (w := m.m8)
    (by simp [IxCC.Src.NatMap.get?_insert, h1]) rfl]
  exact ⟨_, by simp [Schedule, IxCC.Src.NatMap.get?_insert],
    by simp [IxCC.Src.NatMap.get?_insert, h19], rfl⟩

private def lastSix (s m : Block16) : Block16 :=
  let m := permuteBlock m
  let s := roundNat s m
  let m := permuteBlock m
  let s := roundNat s m
  let m := permuteBlock m
  let s := roundNat s m
  let m := permuteBlock m
  let s := roundNat s m
  let m := permuteBlock m
  let s := roundNat s m
  let m := permuteBlock m
  let s := roundNat s m
  s

set_option maxHeartbeats 4000000 in
private theorem evalRounds {s m : Block16} {cont : Code}
    (hb : cb.arity = 16) (hr : Round P round cb)
    (sched : Schedule ρ m) (hs : ρ.get? 19 = some (block cb s)) :
    ∃ ρ' : Env, ρ'.get? 47 = some (block cb (lastSix s m)) ∧
      IxCC.Fir.eval P 2 ρ [] (roundsCode cb round cont) = IxCC.Fir.eval P 2 ρ' [] cont := by
  unfold roundsCode
  obtain ⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ := sched
  let m1 := permuteBlock m
  let s1 := roundNat s m1
  rw [evalMkBlock (b := m1) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s) (m := m1) hr
    (by simp [IxCC.Src.NatMap.get?_insert, hs])
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  let m2 := permuteBlock m1
  let s2 := roundNat s1 m2
  rw [evalMkBlock (b := m2) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s1) (m := m2) hr
    (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  let m3 := permuteBlock m2
  let s3 := roundNat s2 m3
  rw [evalMkBlock (b := m3) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s2) (m := m3) hr
    (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  let m4 := permuteBlock m3
  let s4 := roundNat s3 m4
  rw [evalMkBlock (b := m4) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s3) (m := m4) hr
    (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  let m5 := permuteBlock m4
  let s5 := roundNat s4 m5
  rw [evalMkBlock (b := m5) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s4) (m := m5) hr
    (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  let m6 := permuteBlock m5
  let s6 := roundNat s5 m6
  rw [evalMkBlock (b := m6) hb
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]
        repeat' constructor)]
  rw [evalRound (s := s5) (m := m6) hr
    (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
    (by simp [IxCC.Src.NatMap.get?_insert_self])]
  exact ⟨_, by simp [IxCC.Src.NatMap.get?_insert_self]; rfl, rfl⟩

private def finalDigest (s : Block16) : DigestWords :=
  ⟨Nat.xor s.m0 s.m8, Nat.xor s.m1 s.m9, Nat.xor s.m2 s.m10, Nat.xor s.m3 s.m11,
   Nat.xor s.m4 s.m12, Nat.xor s.m5 s.m13, Nat.xor s.m6 s.m14, Nat.xor s.m7 s.m15⟩

set_option maxHeartbeats 2000000 in
private theorem evalFinal {s : Block16} (hd : cd.arity = 8)
    (h47 : ρ.get? 47 = some (block cb s)) :
    IxCC.Fir.eval P 2 ρ [] (finalCode cd cb) = .ok (digest cd (finalDigest s)) := by
  unfold finalCode
  rw [getBlock (w := s.m0) h47 rfl]
  rw [getBlock (b := s) (w := s.m8)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m0) (n := s.m8)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m1)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m9)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m1) (n := s.m9)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m2)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m10)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m2) (n := s.m10)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m3)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m11)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m3) (n := s.m11)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m4)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m12)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m4) (n := s.m12)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m5)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m13)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m5) (n := s.m13)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m6)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m14)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m6) (n := s.m14)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [getBlock (b := s) (w := s.m7)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [getBlock (b := s) (w := s.m15)
    (by simp [IxCC.Src.NatMap.get?_insert, h47]) rfl]
  rw [firEval_bind_prim (evalXorRhs (m := s.m7) (n := s.m15)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_ctor (vs := [
    .lit (.nat (Nat.xor s.m0 s.m8)), .lit (.nat (Nat.xor s.m1 s.m9)),
    .lit (.nat (Nat.xor s.m2 s.m10)), .lit (.nat (Nat.xor s.m3 s.m11)),
    .lit (.nat (Nat.xor s.m4 s.m12)), .lit (.nat (Nat.xor s.m5 s.m13)),
    .lit (.nat (Nat.xor s.m6 s.m14)), .lit (.nat (Nat.xor s.m7 s.m15))])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hd])]
  exact firEval_ret_var (IxCC.Src.NatMap.get?_insert_self _ _ _)

theorem compress {g : FunId} {fd : Fun} {r0 r1 r2 r3 r4 : IxCC.Fir.Rep}
    (hd : cd.arity = 8) (hb : cb.arity = 16) (hr : Round P round cb)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0,r0), (1,r1), (2,r2), (3,r3), (4,r4)])
    (hbody : fd.body = compressCode cd cb round) : Compress P g cd cb := by
  intro cv m ctr len flags
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, compressCode]
  let ρ : Env := ((((IxCC.Src.NatMap.leaf.insert 0 (digest cd cv)).insert
    1 (block cb m)).insert 2 (.lit (.nat ctr))).insert 3 (.lit (.nat len))).insert 4 (.lit (.nat flags))
  obtain ⟨ρ1, h1, h19, e1⟩ := evalInit (cd := cd) (ρ := ρ) (cv := cv) (m := m) (ctr := ctr)
    (len := len) (flags := flags) (cont := scheduleCode cb (roundsCode cb round (finalCode cd cb)))
    hb hr (by simp [ρ, IxCC.Src.NatMap.get?_insert]) (by simp [ρ, IxCC.Src.NatMap.get?_insert])
    (by simp [ρ, IxCC.Src.NatMap.get?_insert]) (by simp [ρ, IxCC.Src.NatMap.get?_insert])
    (by simp [ρ, IxCC.Src.NatMap.get?_insert])
  obtain ⟨ρ2, sched, hs, e2⟩ := evalSchedule (P := P)
    (cont := roundsCode cb round (finalCode cd cb)) h1 h19
  obtain ⟨ρ3, h47, e3⟩ := evalRounds (cont := finalCode cd cb) hb hr sched hs
  rw [e1, e2, e3]
  exact evalFinal hd h47

/-- info: 'IxCC.AiurBackend.StreamBlake.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compress

end IxCC.AiurBackend.StreamBlake
