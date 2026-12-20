import IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeBlock

/-! # BLAKE3 entry and the generated 64-byte loop -/
set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear
open CertifiedBindings23Concrete CodecBytesBoundSound StreamElimStageB
open private IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice


open private IxCCAiur.IxVM.Blake3Linear.takeBlock64_rest_len from IxCCAiur.IxVM.Blake3Linear
open private CertifiedBindings23.byteListLen_ofUInt8List from IxCCAiur.CertifiedBindings23

variable {P : Program} {l : Layout}

private def finishCode (l : Layout) (t flags : Nat) : Code :=
  .case 5
    [.mk l.sn.key <|
       .tcall l.comp [.var 4, .var 85, .lit (.nat 0), .var 88, .lit (.nat (flags + 8))],
     .mk l.sc.key <|
       .bind t (.proj 5 l.sc.key 0) <|
       .bind (t+1) (.proj 5 l.sc.key 1) <|
       .bind (t+2) (.call l.comp [.var 4, .var 85, .var 3, .var 88, .lit (.nat flags)]) <|
       .tcall l.finish [.var (t+2), .var t, .var (t+1)]] none

private def moreCode (l : Layout) (t flags : Nat) : Code :=
  .bind t (.call l.comp [.var 4, .var 85, .var 3, .lit (.nat 64), .lit (.nat flags)]) <|
  .bind (t+1) (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
  .tcall l.loop [.var 8, .var 84, .var (t+1), .var 3, .var t, .var 5]

private def chunkCode (l : Layout) : Code :=
  .bind 104 (.call l.comp [.var 4, .var 85, .var 3, .lit (.nat 64), .lit (.nat 2)]) <|
  .bind 105 (.prim .natAdd [.var 3, .lit (.nat 1)]) <|
  .bind 106 (.call l.merge [.var 105, .var 104, .var 5]) <|
  .bind 107 (.ctor l.cd ivArgs) <|
  .tcall l.loop [.var 8, .var 84, .lit (.nat 0), .var 105, .var 107, .var 106]

private def tailCode (l : Layout) : Code :=
  .case 84
    [.mk l.cn.key <|
       .bind 89 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
       branch l 89 (finishCode l 90 2) (finishCode l 93 3),
     .mk l.cc.key <|
       .bind 98 (.prim .natBeq [.var 2, .lit (.nat 15)]) <|
       branch l 98
         (.bind 99 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
          branch l 99 (moreCode l 100 0) (moreCode l 102 1))
         (chunkCode l)] none

/-- The cutover bound keeps the fuel-zero fallback unreachable. Its call
is included in the checked syntax, with no simulation premise. -/
def loopCode (l : Layout) : Code :=
  .case 0
    [.mk l.z <|
       .bind 6 (.ctor l.cb (List.replicate 16 (.lit (.nat 0)))) <|
       .bind 7 (.call l.fallback [.var 1, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0),
         .var 2, .var 3, .var 4, .var 6, .var 5]) (.ret (.var 7)),
     .mk l.u <| .bind 8 (.proj 0 l.u 0) (blockCode l (tailCode l))] none

def loopCodeInline (l : Layout) : Code :=
  .case 0
    [.mk l.z <|
       .bind 6 (.ctor l.cb (List.replicate 16 (.lit (.nat 0)))) <|
       .bind 7 (.call l.fallback [.var 1, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0),
         .var 2, .var 3, .var 4, .var 6, .var 5]) (.ret (.var 7)),
     .mk l.u <| .bind 8 (.proj 0 l.u 0) (blockCodeInline l (tailCode l))] none

def hashCode (l : Layout) : Code :=
  .bind 1 (.ctor l.cd ivArgs) <|
  .bind 2 (.ctor l.sn []) <|
  .tcall l.loop [.lit (.nat linearBlockFuel), .var 0, .lit (.nat 0), .lit (.nat 0), .var 1, .var 2]

private def loopArgs (l : Layout) (fuel : Nat) (v : Val) (bn ctr : Nat)
    (cv : DigestWords) (xs : List DigestWords) : List Val :=
  [.lit (.nat fuel), v, .lit (.nat bn), .lit (.nat ctr), digest l.cd cv, stack l xs]

private theorem evalFinish {ρ : Env} {k t flags ctr len bn : Nat} {cv : DigestWords}
    {m : Block16} {xs : List DigestWords}
    (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hf : Body P l.finish [0,1,2] (finalizeCode l)) (ht : 88 < t)
    (hk : finishFinalBlockFirDepth xs.length ≤ k)
    (hflags : Nat.add (if Nat.beq bn 0 then 1 else 0) 2 = flags)
    (h3 : ρ.get? 3 = some (.lit (.nat ctr))) (h4 : ρ.get? 4 = some (digest l.cd cv))
    (h5 : ρ.get? 5 = some (stack l xs)) (h85 : ρ.get? 85 = some (block l.cb m))
    (h88 : ρ.get? 88 = some (.lit (.nat len))) :
    IxCC.Fir.eval P k ρ [] (finishCode l t flags) =
      .ok (digest l.cd (finishFinalBlock m len bn ctr cv xs)) := by
  simp only [finishFinalBlock, hflags]
  unfold finishCode
  cases xs with
  | nil =>
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := l.sn) rfl h5]
    rw [firEval_tcall (vs := [digest l.cd cv, block l.cb m,
      .lit (.nat 0), .lit (.nat len), .lit (.nat (flags + 8))])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, h4, h85, h88])]
    exact compressAt (l := l) hc (by simp [finishFinalBlockFirDepth] at hk; omega) _ _ _ _ _
  | cons left rest =>
    simp only [List.length_cons, finishFinalBlockFirDepth] at hk
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.sne (c := l.sc)
      (vs := [digest l.cd left, stack l rest]) rfl h5]
    rw [firEval_bind_proj2_0 (ci := l.sc) (v0 := digest l.cd left) (v1 := stack l rest) h5 rfl]
    rw [firEval_bind_proj2_1 (ci := l.sc) (v0 := digest l.cd left) (v1 := stack l rest)
      (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]; exact h5) rfl]
    have hget : ∀ z ≤ 88, ∀ v w, ((ρ.insert t v).insert (t+1) w).get? z = ρ.get? z := by
      intro z hz v w
      repeat rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, hget 3 (by decide),
      hget 4 (by decide), hget 85 (by decide), hget 88 (by decide), h3, h4, h85, h88])
      (compressAt (l := l) hc (by omega) cv m ctr len flags)]
    rw [firEval_tcall (vs := [digest l.cd (compressNat cv m ctr len flags), digest l.cd left, stack l rest])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
    exact (IxCC.Fir.run_mono P _ _).ok (by omega) (runFinalize hp hc hf _ _ _)

private theorem evalMore {ρ : Env} {k t flags fuel bn ctr : Nat} {cv : DigestWords}
    {m : Block16} {xs : List DigestWords} {v : Val}
    (hc : Compress P l.comp l.cd l.cb) (ht : 85 < t) (hk : 3 ≤ k)
    (h2 : ρ.get? 2 = some (.lit (.nat bn))) (h3 : ρ.get? 3 = some (.lit (.nat ctr)))
    (h4 : ρ.get? 4 = some (digest l.cd cv)) (h5 : ρ.get? 5 = some (stack l xs))
    (h8 : ρ.get? 8 = some (.lit (.nat fuel))) (h84 : ρ.get? 84 = some v)
    (h85 : ρ.get? 85 = some (block l.cb m)) :
    IxCC.Fir.eval P k ρ [] (moreCode l t flags) =
      IxCC.Fir.run P k l.loop (loopArgs l fuel v (bn+1) ctr (compressNat cv m ctr 64 flags) xs) := by
  unfold moreCode
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, h3, h4, h85])
    (compressAt (l := l) hc hk cv m ctr 64 flags)]
  rw [firEval_bind_prim (evalRhs_natAdd (m := bn) (n := 1)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show 2 ≠ t by omega, h2]) rfl)]
  exact firEval_tcall (by
    simp [loopArgs, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      show 3 ≠ t by omega, show 5 ≠ t by omega, show 8 ≠ t by omega, show 84 ≠ t by omega,
      show 3 ≠ t+1 by omega, show 5 ≠ t+1 by omega, show 8 ≠ t+1 by omega, show 84 ≠ t+1 by omega,
      h3, h5, h8, h84])

private theorem evalChunk {ρ : Env} {k fuel ctr : Nat} {cv : DigestWords}
    {m : Block16} {xs : List DigestWords} {v : Val}
    (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hm : Body P l.merge [0,1,2] (mergeCode l)) (hk : 3 ≤ k)
    (hb : mergeLoopFirDepth (ctr+1) xs.length ≤ k)
    (h3 : ρ.get? 3 = some (.lit (.nat ctr)))
    (h4 : ρ.get? 4 = some (digest l.cd cv)) (h5 : ρ.get? 5 = some (stack l xs))
    (h8 : ρ.get? 8 = some (.lit (.nat fuel))) (h84 : ρ.get? 84 = some v)
    (h85 : ρ.get? 85 = some (block l.cb m)) :
    IxCC.Fir.eval P k ρ [] (chunkCode l) =
      IxCC.Fir.run P k l.loop (loopArgs l fuel v 0 (ctr+1) ivWords
        (mergeLoop (ctr+1) (compressNat cv m ctr 64 2) xs)) := by
  unfold chunkCode
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, h3, h4, h85])
    (compressAt (l := l) hc hk cv m ctr 64 2)]
  rw [firEval_bind_prim (evalRhs_natAdd (m := ctr) (n := 1)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h3]) rfl)]
  rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, h5])
    ((IxCC.Fir.run_mono P _ _).ok hb (runMerge hp hc hm (ctr+1) (compressNat cv m ctr 64 2) xs))]
  rw [firEval_bind_ctor (vs := [.lit (.nat ivWords.w0), .lit (.nat ivWords.w1),
      .lit (.nat ivWords.w2), .lit (.nat ivWords.w3), .lit (.nat ivWords.w4),
      .lit (.nat ivWords.w5), .lit (.nat ivWords.w6), .lit (.nat ivWords.w7)]) rfl (by simp [hp.cd])]
  exact firEval_tcall (by
    simp [loopArgs, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      h8, h84, digest])

private def cost (fuel bn ctr sl : Nat) (rest : ByteList) : Nat :=
  match rest with
  | .nil => max 3 (finishFinalBlockFirDepth sl)
  | .cons _ _ =>
    if Nat.beq bn 15 then
      max 3 (max (mergeLoopFirDepth (ctr+1) sl)
        (hashBlockFastFirDepth fuel rest 0 (ctr+1) (popcount (ctr+1))))
    else max 3 (hashBlockFastFirDepth fuel rest (bn+1) ctr sl)

private def step (fuel bn ctr : Nat) (cv : DigestWords) (xs : List DigestWords)
    (m : Block16) (len : Nat) (rest : ByteList) : DigestWords :=
  match rest with
  | .nil => finishFinalBlock m len bn ctr cv xs
  | .cons _ _ =>
    if Nat.beq bn 15 then
      hashBlockFast fuel rest 0 (ctr+1) ivWords (mergeLoop (ctr+1) (compressNat cv m ctr 64 2) xs)
    else
      hashBlockFast fuel rest (bn+1) ctr (compressNat cv m ctr 64 (if Nat.beq bn 0 then 1 else 0)) xs

private def depth (fuel bn ctr sl : Nat) (rest : ByteList) : Nat :=
  match rest with
  | .nil => 1 + max 3 (finishFinalBlockFirDepth sl)
  | .cons _ _ =>
    if Nat.beq bn 15 then
      1 + max 3 (max (mergeLoopFirDepth (ctr+1) sl)
        (hashBlockFastFirDepth fuel rest 0 (ctr+1) (popcount (ctr+1))))
    else 1 + max 3 (hashBlockFastFirDepth fuel rest (bn+1) ctr sl)

private theorem depthEq (fuel bn ctr sl : Nat) (rest : ByteList) :
    depth fuel bn ctr sl rest = cost fuel bn ctr sl rest + 1 := by
  cases rest <;> simp [depth, cost, Nat.add_comm 1]
  split <;> rfl

private theorem clockEq (bs : ByteList) (fuel bn ctr sl : Nat) :
    hashBlockFastFirDepth (fuel+1) bs bn ctr sl = cost fuel bn ctr sl (takeBlock64 bs).rest + 1 :=
  depthEq fuel bn ctr sl (takeBlock64 bs).rest

private theorem stepEq (bs : ByteList) (fuel bn ctr : Nat) (cv : DigestWords) (xs : List DigestWords) :
    hashBlockFast (fuel+1) bs bn ctr cv xs =
      step fuel bn ctr cv xs (takeBlock64 bs).block (takeBlock64 bs).len (takeBlock64 bs).rest := rfl

set_option maxHeartbeats 900000 in
private theorem evalTail {ρ : Env} {fuel bn ctr len k : Nat} {rest : ByteList} {v : Val}
    {cv : DigestWords} {xs : List DigestWords} {m : Block16}
    (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hm : Body P l.merge [0,1,2] (mergeCode l)) (hf : Body P l.finish [0,1,2] (finalizeCode l))
    (hk : cost fuel bn ctr xs.length rest ≤ k) (hs : xs.length = popcount ctr)
    (hv : Bytes l rest v) (h2 : ρ.get? 2 = some (.lit (.nat bn)))
    (h3 : ρ.get? 3 = some (.lit (.nat ctr))) (h4 : ρ.get? 4 = some (digest l.cd cv))
    (h5 : ρ.get? 5 = some (stack l xs)) (h8 : ρ.get? 8 = some (.lit (.nat fuel)))
    (h84 : ρ.get? 84 = some v) (h85 : ρ.get? 85 = some (block l.cb m))
    (h88 : ρ.get? 88 = some (.lit (.nat len)))
    (ih : ∀ bn' ctr' cv' (xs' : List DigestWords), xs'.length = popcount ctr' → rest ≠ .nil →
      hashBlockFastFirDepth fuel rest bn' ctr' xs'.length ≤ k →
      IxCC.Fir.run P k l.loop (loopArgs l fuel v bn' ctr' cv' xs') =
        .ok (digest l.cd (hashBlockFast fuel rest bn' ctr' cv' xs'))) :
    IxCC.Fir.eval P k ρ [] (tailCode l) = .ok (digest l.cd (step fuel bn ctr cv xs m len rest)) := by
  unfold tailCode
  cases hv with
  | nil hk' =>
    rw [IxCC.AiurBackend.StreamSlice.caseNil hk' h84]
    rw [firEval_bind_prim (evalRhs_natBeq hp.bool (m := bn) (n := 0) (by simp [Arg.eval,h2]) rfl)]
    rw [evalBranch hp (b := Nat.beq bn 0) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    simp only [cost] at hk
    simp only [step]
    cases h0 : Nat.beq bn 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply evalFinish (t := 90) (flags := 2) (m := m) (len := len) (xs := xs)
        (ctr := ctr) (cv := cv) (bn := bn) (k := k) hp hc hf (by decide) (by omega) (by rw [h0]; rfl)
      all_goals simp [IxCC.Src.NatMap.get?_insert, h3, h4, h5, h85, h88]
    | true =>
      simp only [↓reduceIte]
      apply evalFinish (t := 93) (flags := 3) (m := m) (len := len) (xs := xs)
        (ctr := ctr) (cv := cv) (bn := bn) (k := k) hp hc hf (by decide) (by omega) (by rw [h0]; rfl)
      all_goals simp [IxCC.Src.NatMap.get?_insert, h3, h4, h5, h85, h88]
  | cons hk' ht =>
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.ne hk' h84]
    rw [firEval_bind_prim (evalRhs_natBeq hp.bool (m := bn) (n := 15) (by simp [Arg.eval,h2]) rfl)]
    rw [evalBranch hp (b := Nat.beq bn 15) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases h15 : Nat.beq bn 15 with
    | false =>
      simp only [cost, step, h15, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [firEval_bind_prim (evalRhs_natBeq hp.bool (m := bn) (n := 0)
        (by simp [Arg.eval,IxCC.Src.NatMap.get?_insert,h2]) rfl)]
      rw [evalBranch hp (b := Nat.beq bn 0) (by simp [IxCC.Src.NatMap.get?_insert_self])]
      cases h0 : Nat.beq bn 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalMore (t := 100) (flags := 0) (m := m) (xs := xs)
          (ctr := ctr) (cv := cv) (fuel := fuel) (bn := bn) hc (by decide) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert, h2])
          (by simp [IxCC.Src.NatMap.get?_insert, h3])
          (by simp [IxCC.Src.NatMap.get?_insert, h4])
          (by simp [IxCC.Src.NatMap.get?_insert, h5])
          (by simp [IxCC.Src.NatMap.get?_insert, h8])
          (by simp [IxCC.Src.NatMap.get?_insert]; exact h84)
          (by simp [IxCC.Src.NatMap.get?_insert, h85])]
        exact ih _ _ _ _ hs (by simp) (by omega)
      | true =>
        simp only [↓reduceIte]
        rw [evalMore (t := 102) (flags := 1) (m := m) (xs := xs)
          (ctr := ctr) (cv := cv) (fuel := fuel) (bn := bn) hc (by decide) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert, h2])
          (by simp [IxCC.Src.NatMap.get?_insert, h3])
          (by simp [IxCC.Src.NatMap.get?_insert, h4])
          (by simp [IxCC.Src.NatMap.get?_insert, h5])
          (by simp [IxCC.Src.NatMap.get?_insert, h8])
          (by simp [IxCC.Src.NatMap.get?_insert]; exact h84)
          (by simp [IxCC.Src.NatMap.get?_insert, h85])]
        exact ih _ _ _ _ hs (by simp) (by omega)

    | true =>
      simp only [cost, step, h15, ↓reduceIte] at hk ⊢
      rw [evalChunk (m := m) (xs := xs) (ctr := ctr) (cv := cv) (fuel := fuel)
        hp hc hm (by omega) (by omega)
        (by simp [IxCC.Src.NatMap.get?_insert, h3])
        (by simp [IxCC.Src.NatMap.get?_insert, h4])
        (by simp [IxCC.Src.NatMap.get?_insert, h5])
        (by simp [IxCC.Src.NatMap.get?_insert, h8])
        (by simp [IxCC.Src.NatMap.get?_insert]; exact h84)
        (by simp [IxCC.Src.NatMap.get?_insert, h85])]
      exact ih _ _ _ _ (mergeLength ctr _ xs hs) (by simp) (by rw [mergeLength ctr _ xs hs]; omega)

open private IxCC.AiurBackend.StreamSliceCalls.succCase
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCalls

private theorem minCost (fuel bn ctr sl : Nat) (rest : ByteList) :
    1 ≤ cost fuel bn ctr sl rest := by
  cases rest <;> simp only [cost]
  · omega
  · split <;> omega

private theorem shorter {bs : ByteList} {fuel : Nat} (hlen : byteListLen bs ≤ 64 * (fuel + 1))
    (hne : (takeBlock64 bs).rest ≠ .nil) :
    0 < fuel ∧ byteListLen (takeBlock64 bs).rest ≤ 64 * fuel := by
  have hr := IxCCAiur.IxVM.Blake3Linear.takeBlock64_rest_len bs
  generalize (takeBlock64 bs).rest = rest at *
  cases rest with
  | nil => contradiction
  | cons => simp only [byteListLen] at hr ⊢; omega

set_option maxHeartbeats 1200000 in
private theorem runLoop {fuel bn ctr : Nat} {bs : ByteList} {v : Val}
    {cv : DigestWords} {xs : List DigestWords}
    (hp : Pins P l) (hc : Compress P l.comp l.cd l.cb)
    (hm : Body P l.merge [0,1,2] (mergeCode l)) (hf : Body P l.finish [0,1,2] (finalizeCode l))
    (hl : (Body P l.take [0] (wordCode l) ∧ Body P l.loop [0,1,2,3,4,5] (loopCode l)) ∨
      Body P l.loop [0,1,2,3,4,5] (loopCodeInline l))
    (hv : Bytes l bs v) (hs : xs.length = popcount ctr)
    (hpos : 0 < fuel) (hlen : byteListLen bs ≤ 64 * fuel) :
    IxCC.Fir.run P (hashBlockFastFirDepth fuel bs bn ctr xs.length) l.loop
      (loopArgs l fuel v bn ctr cv xs) = .ok (digest l.cd (hashBlockFast fuel bs bn ctr cv xs)) := by
  induction fuel generalizing bs v bn ctr cv xs with
  | zero => omega
  | succ fuel ih =>
    let ρ := ((((((IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat (fuel+1)) : Val)).insert 1 v).insert 2
      (.lit (.nat bn))).insert 3 (.lit (.nat ctr))).insert 4 (digest l.cd cv)).insert 5
      (stack l xs)).insert 8 (.lit (.nat fuel))
    have hstep : ∃ (ρ' : Env) (v' : Val), Bytes l (takeBlock64 bs).rest v' ∧
        (∀ z, z < 9 → ρ'.get? z = ρ.get? z) ∧ ρ'.get? 84 = some v' ∧
        ρ'.get? 85 = some (block l.cb (takeBlock64 bs).block) ∧
        ρ'.get? 88 = some (.lit (.nat (takeBlock64 bs).len)) ∧
        IxCC.Fir.run P (hashBlockFastFirDepth (fuel+1) bs bn ctr xs.length) l.loop
          (loopArgs l (fuel+1) v bn ctr cv xs) =
          IxCC.Fir.eval P (cost fuel bn ctr xs.length (takeBlock64 bs).rest) ρ' [] (tailCode l) := by
      rcases hl with ⟨hw, hlo⟩ | hli
      · rewrite [clockEq, hlo.expand rfl]
        dsimp only [loopArgs, IxCC.Fir.bindAll, loopCode]
        rewrite [IxCC.AiurBackend.StreamSliceCalls.succCase hp.succ hp.zu (n := fuel)
          (by simp [IxCC.Src.NatMap.get?_insert])]
        exact takeBlock (ρ := ρ) (cont := tailCode l) hp hw
          (minCost fuel bn ctr xs.length (takeBlock64 bs).rest)
          (by simp [ρ, IxCC.Src.NatMap.get?_insert]) hv
      · rewrite [clockEq, hli.expand rfl]
        dsimp only [loopArgs, IxCC.Fir.bindAll, loopCodeInline]
        rewrite [IxCC.AiurBackend.StreamSliceCalls.succCase hp.succ hp.zu (n := fuel)
          (by simp [IxCC.Src.NatMap.get?_insert])]
        exact takeBlockInline (ρ := ρ) (cont := tailCode l) hp
          (by simp [ρ, IxCC.Src.NatMap.get?_insert]) hv
    obtain ⟨ρ', v', hv', keep, h84, h85, h88, he⟩ := hstep
    rewrite [stepEq]
    refine he.trans (evalTail hp hc hm hf (Nat.le_refl _) hs hv' ?_ ?_ ?_ ?_ ?_ h84 h85 h88 ?_)
    · rw [keep 2 (by decide)]; simp [ρ,IxCC.Src.NatMap.get?_insert]
    · rw [keep 3 (by decide)]; simp [ρ,IxCC.Src.NatMap.get?_insert]
    · rw [keep 4 (by decide)]; simp [ρ,IxCC.Src.NatMap.get?_insert]
    · rw [keep 5 (by decide)]; simp [ρ,IxCC.Src.NatMap.get?_insert]
    · rw [keep 8 (by decide)]; simp [ρ,IxCC.Src.NatMap.get?_insert]
    · intro bn' ctr' cv' xs' hs' hne hk
      obtain ⟨hfuel, hl'⟩ := shorter hlen hne
      exact (IxCC.Fir.run_mono P _ _).ok hk (ih hv' hs' hfuel hl')

/-- All syntactic and layout requirements of the hash entry, up to the
compressor whose simulation is shared across the call sites. -/
def Entry (P : Program) (g : FunId) (cNil cCons cOut : CtorInfo)
    (compressor : FunId) (cb : CtorInfo) : Prop :=
  ∃ l : Layout, l.hash = g ∧ l.cn = cNil ∧ l.cc = cCons ∧ l.cd = cOut ∧
    l.comp = compressor ∧ l.cb = cb ∧ Pins P l ∧
    ((Body P l.take [0] (wordCode l) ∧ Body P l.loop [0,1,2,3,4,5] (loopCode l)) ∨
      Body P l.loop [0,1,2,3,4,5] (loopCodeInline l)) ∧
    Body P l.merge [0,1,2] (mergeCode l) ∧
    Body P l.finish [0,1,2] (finalizeCode l) ∧
    Body P l.hash [0] (hashCode l)

private theorem digestCV (cd : CtorInfo) (cv : Blake3.Pure.CV) :
    digest cd (digestWordsOfCV cv) = BoundLink.firDigestWords cd cv := by
  unfold digest digestWordsOfCV BoundLink.firDigestWords
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp at hi
  interval_cases i <;> simp

private theorem ofBytes {bytes : List UInt8} {v : Val}
    (h : FirByteListVal l.cn.key l.cc.key bytes v) : Bytes l (byteListOfUInt8List bytes) v := by
  induction h with
  | nil hk => exact .nil hk
  | cons hk _ ih => exact .cons hk ih

set_option maxHeartbeats 900000 in
theorem Entry.run {g compressor : FunId} {cNil cCons cOut cb : CtorInfo}
    (entry : Entry P g cNil cCons cOut compressor cb) (hc : Compress P compressor cOut cb)
    (v : Val) (bytes : List UInt8) (hfb : FirByteListVal cNil.key cCons.key bytes v)
    (hnat : Blake3.Pure.NativeInput bytes) (hlen : bytes.length < 64 * linearBlockFuel) :
    IxCC.Fir.run P (blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes)) g [v] =
      .ok (BoundLink.firDigestWords cOut (cvOfDigestWords
        (blake3LinearByteListWords (byteListOfUInt8List bytes)))) := by
  obtain ⟨l, rfl, rfl, rfl, rfl, rfl, rfl, hp, hl, hm, hf, hh⟩ := entry
  rewrite [blake3LinearByteListWordsFirDepth, Nat.add_comm 1, hh.expand rfl]
  dsimp only [IxCC.Fir.bindAll, hashCode]
  rw [firEval_bind_ctor (vs := [.lit (.nat ivWords.w0), .lit (.nat ivWords.w1),
      .lit (.nat ivWords.w2), .lit (.nat ivWords.w3), .lit (.nat ivWords.w4),
      .lit (.nat ivWords.w5), .lit (.nat ivWords.w6), .lit (.nat ivWords.w7)]) rfl (by simp [hp.cd])]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.sn])]
  rw [firEval_tcall (vs := loopArgs l linearBlockFuel v 0 0 ivWords [])
    (by simp [loopArgs, IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, stack, digest])]
  have hloop := runLoop (fuel := linearBlockFuel) (bn := 0) (ctr := 0) (cv := ivWords)
    (xs := []) hp hc hm hf hl (ofBytes hfb) (by rw [popcount]; simp)
    (by decide) (by rw [CertifiedBindings23.byteListLen_ofUInt8List]; exact hlen.le)
  refine hloop.trans ?_
  change IxCC.Sem.Result.ok (digest l.cd (blake3LinearByteListWords (byteListOfUInt8List bytes))) = _
  rw [CertifiedBindings23.blake3LinearByteListWords_eq_hashModel bytes hnat,
      show CertifiedBindings23.digestWordsOfCV = digestWordsOfCV from rfl,
      cvOfDigestWords_digestWordsOfCV, digestCV]

/-- info: 'IxCC.AiurBackend.StreamBlake.Entry.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entry.run

end IxCC.AiurBackend.StreamBlake
