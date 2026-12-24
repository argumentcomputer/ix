import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeWord

/-! Four sequential reads of up to sixteen bytes yield the block, byte
count and suffix used by the linked BLAKE3 loop. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.StreamBlake

open IxCC.Fir (Program Val Code Arg Env)
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.Blake3Linear
open CertifiedBindings23Concrete

variable {P : Program} {l : Layout}

private def joinQuads (l : Layout) (cont : Code) : Code :=
  .bind 85 (.ctor l.cb [.var 16, .var 17, .var 18, .var 19, .var 35, .var 36, .var 37, .var 38,
    .var 54, .var 55, .var 56, .var 57, .var 73, .var 74, .var 75, .var 76]) <|
  .bind 86 (.prim .natAdd [.var 26, .var 45]) <|
  .bind 87 (.prim .natAdd [.var 86, .var 64]) <|
    .bind 88 (.prim .natAdd [.var 87, .var 83]) cont

def blockCode (l : Layout) (cont : Code) : Code :=
  quadCode l 9 1 <| quadCode l 28 27 <| quadCode l 47 46 <| quadCode l 66 65 (joinQuads l cont)

set_option maxHeartbeats 1000000 in
theorem takeBlock {k : Nat} {ρ : Env} {v : Val} {bs : ByteList} {cont : Code}
    (hp : Pins P l) (hb : Body P l.take [0] (wordCode l)) (hk : 1 ≤ k)
    (hs : ρ.get? 1 = some v) (hv : Bytes l bs v) :
    ∃ (ρ' : Env) (v' : Val), Bytes l (takeBlock64 bs).rest v' ∧
      (∀ z, z < 9 → ρ'.get? z = ρ.get? z) ∧ ρ'.get? 84 = some v' ∧
      ρ'.get? 85 = some (block l.cb (takeBlock64 bs).block) ∧
      ρ'.get? 88 = some (.lit (.nat (takeBlock64 bs).len)) ∧
      IxCC.Fir.eval P k ρ [] (blockCode l cont) = IxCC.Fir.eval P k ρ' [] cont := by
  let c3 := joinQuads l cont
  let c2 := quadCode l 66 65 c3
  let c1 := quadCode l 47 46 c2
  let c0 := quadCode l 28 27 c1
  obtain ⟨ρ0, v0, hv0, keep0, h16, h17, h18, h19, h26, h27, e0⟩ :=
    takeQuad (t := 9) (cont := c0) hp hb hk (by decide) hs hv
  obtain ⟨ρ1, v1, hv1, keep1, h35, h36, h37, h38, h45, h46, e1⟩ :=
    takeQuad (t := 28) (cont := c1) hp hb hk (by decide) h27 hv0
  obtain ⟨ρ2, v2, hv2, keep2, h54, h55, h56, h57, h64, h65, e2⟩ :=
    takeQuad (t := 47) (cont := c2) hp hb hk (by decide) h46 hv1
  obtain ⟨ρ3, v3, hv3, keep3, h73, h74, h75, h76, h83, h84, e3⟩ :=
    takeQuad (t := 66) (cont := c3) hp hb hk (by decide) h65 hv2
  unfold blockCode
  rw [e0]
  unfold c0
  rw [e1]
  unfold c1
  rw [e2]
  unfold c2
  rw [e3]
  unfold c3 joinQuads
  have a16 := (keep3 16 (by decide)).trans ((keep2 16 (by decide)).trans ((keep1 16 (by decide)).trans (h16)))
  have a17 := (keep3 17 (by decide)).trans ((keep2 17 (by decide)).trans ((keep1 17 (by decide)).trans (h17)))
  have a18 := (keep3 18 (by decide)).trans ((keep2 18 (by decide)).trans ((keep1 18 (by decide)).trans (h18)))
  have a19 := (keep3 19 (by decide)).trans ((keep2 19 (by decide)).trans ((keep1 19 (by decide)).trans (h19)))
  have a26 := (keep3 26 (by decide)).trans ((keep2 26 (by decide)).trans ((keep1 26 (by decide)).trans (h26)))
  have a35 := (keep3 35 (by decide)).trans ((keep2 35 (by decide)).trans (h35))
  have a36 := (keep3 36 (by decide)).trans ((keep2 36 (by decide)).trans (h36))
  have a37 := (keep3 37 (by decide)).trans ((keep2 37 (by decide)).trans (h37))
  have a38 := (keep3 38 (by decide)).trans ((keep2 38 (by decide)).trans (h38))
  have a45 := (keep3 45 (by decide)).trans ((keep2 45 (by decide)).trans (h45))
  have a54 := (keep3 54 (by decide)).trans (h54)
  have a55 := (keep3 55 (by decide)).trans (h55)
  have a56 := (keep3 56 (by decide)).trans (h56)
  have a57 := (keep3 57 (by decide)).trans (h57)
  have a64 := (keep3 64 (by decide)).trans (h64)
  have a73 := h73
  have a74 := h74
  have a75 := h75
  have a76 := h76
  have a83 := h83
  rw [firEval_bind_ctor (vs := [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, a16,a17,a18,a19,a35,a36,a37,a38,
        a54,a55,a56,a57,a73,a74,a75,a76]
        repeat' constructor)
    (by simp [hp.cb])]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a26]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a45]; rfl))]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a64]; rfl))]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a83]; rfl))]
  refine ⟨_, v3, hv3, ?_, ?_, ?_, ?_, rfl⟩
  · intro z hz
    repeat rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
    rw [keep3 _ (by omega), keep2 _ (by omega), keep1 _ (by omega), keep0 _ hz]
  · simpa [IxCC.Src.NatMap.get?_insert] using h84
  · simp [IxCC.Src.NatMap.get?_insert]; rfl
  · simp [IxCC.Src.NatMap.get?_insert_self]; rfl

/-- info: 'IxCC.AiurBackend.StreamBlake.takeBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeBlock

def blockCodeInline (l : Layout) (cont : Code) : Code :=
  quadCodeInline l 0 9 1 693 <| quadCodeInline l 4 28 27 537 <|
    quadCodeInline l 8 47 46 381 <| quadCodeInline l 12 66 65 225 (joinQuads l cont)

set_option maxHeartbeats 1000000 in
theorem takeBlockInline {k : Nat} {ρ : Env} {v : Val} {bs : ByteList} {cont : Code}
    (hp : Pins P l) (hs : ρ.get? 1 = some v) (hv : Bytes l bs v) :
    ∃ (ρ' : Env) (v' : Val), Bytes l (takeBlock64 bs).rest v' ∧
      (∀ z, z < 9 → ρ'.get? z = ρ.get? z) ∧ ρ'.get? 84 = some v' ∧
      ρ'.get? 85 = some (block l.cb (takeBlock64 bs).block) ∧
      ρ'.get? 88 = some (.lit (.nat (takeBlock64 bs).len)) ∧
      IxCC.Fir.eval P k ρ [] (blockCodeInline l cont) = IxCC.Fir.eval P k ρ' [] cont := by
  let c3 := joinQuads l cont
  let c2 := quadCodeInline l 12 66 65 225 c3
  let c1 := quadCodeInline l 8 47 46 381 c2
  let c0 := quadCodeInline l 4 28 27 537 c1
  obtain ⟨ρ0, v0, hv0, keep0, h16, h17, h18, h19, h26, h27, e0⟩ :=
    takeQuadInline (j := 0) (t := 9) (w := 693) (cont := c0) hp (by decide) (by decide) hs hv
  obtain ⟨ρ1, v1, hv1, keep1, h35, h36, h37, h38, h45, h46, e1⟩ :=
    takeQuadInline (j := 4) (t := 28) (w := 537) (cont := c1) hp (by decide) (by decide) h27 hv0
  obtain ⟨ρ2, v2, hv2, keep2, h54, h55, h56, h57, h64, h65, e2⟩ :=
    takeQuadInline (j := 8) (t := 47) (w := 381) (cont := c2) hp (by decide) (by decide) h46 hv1
  obtain ⟨ρ3, v3, hv3, keep3, h73, h74, h75, h76, h83, h84, e3⟩ :=
    takeQuadInline (j := 12) (t := 66) (w := 225) (cont := c3) hp (by decide) (by decide) h65 hv2
  unfold blockCodeInline
  rw [e0]
  unfold c0
  rw [e1]
  unfold c1
  rw [e2]
  unfold c2
  rw [e3]
  unfold c3 joinQuads
  have a16 := (keep3 16 (by decide)).trans ((keep2 16 (by decide)).trans ((keep1 16 (by decide)).trans (h16)))
  have a17 := (keep3 17 (by decide)).trans ((keep2 17 (by decide)).trans ((keep1 17 (by decide)).trans (h17)))
  have a18 := (keep3 18 (by decide)).trans ((keep2 18 (by decide)).trans ((keep1 18 (by decide)).trans (h18)))
  have a19 := (keep3 19 (by decide)).trans ((keep2 19 (by decide)).trans ((keep1 19 (by decide)).trans (h19)))
  have a26 := (keep3 26 (by decide)).trans ((keep2 26 (by decide)).trans ((keep1 26 (by decide)).trans (h26)))
  have a35 := (keep3 35 (by decide)).trans ((keep2 35 (by decide)).trans (h35))
  have a36 := (keep3 36 (by decide)).trans ((keep2 36 (by decide)).trans (h36))
  have a37 := (keep3 37 (by decide)).trans ((keep2 37 (by decide)).trans (h37))
  have a38 := (keep3 38 (by decide)).trans ((keep2 38 (by decide)).trans (h38))
  have a45 := (keep3 45 (by decide)).trans ((keep2 45 (by decide)).trans (h45))
  have a54 := (keep3 54 (by decide)).trans (h54)
  have a55 := (keep3 55 (by decide)).trans (h55)
  have a56 := (keep3 56 (by decide)).trans (h56)
  have a57 := (keep3 57 (by decide)).trans (h57)
  have a64 := (keep3 64 (by decide)).trans (h64)
  have a73 := h73
  have a74 := h74
  have a75 := h75
  have a76 := h76
  have a83 := h83
  rw [firEval_bind_ctor (vs := [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_])
    (by simp [IxCC.Fir.evalArgs, Arg.eval, a16,a17,a18,a19,a35,a36,a37,a38,
        a54,a55,a56,a57,a73,a74,a75,a76]
        repeat' constructor)
    (by simp [hp.cb])]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a26]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a45]; rfl))]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a64]; rfl))]
  rw [firEval_bind_prim (evalRhs_natAdd
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl)
    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, a83]; rfl))]
  refine ⟨_, v3, hv3, ?_, ?_, ?_, ?_, rfl⟩
  · intro z hz
    repeat rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
    rw [keep3 _ (by omega), keep2 _ (by omega), keep1 _ (by omega), keep0 _ hz]
  · simpa [IxCC.Src.NatMap.get?_insert] using h84
  · simp [IxCC.Src.NatMap.get?_insert]; rfl
  · simp [IxCC.Src.NatMap.get?_insert_self]; rfl

/-- info: 'IxCC.AiurBackend.StreamBlake.takeBlockInline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeBlockInline

end IxCC.AiurBackend.StreamBlake
