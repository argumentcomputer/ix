import IxOS.Monitor
import IxOS.RtM
import IxOS.Proof

/-!
# Bridge Between Primitive Runtime Monad (`IxOS.RtM`) and Verified Monitor (`IxOS.Monitor`)

Connects programmer-written `RtM` `do`-notation SIPs directly to the executed
`MonitorState.step` state machine:

- `stepRtM st selfSip core p`: reduces `p : RtM α` via `RtM.head` and executes the emitted
  `RtOp` directly through `MonitorState.step` (enforcing capability holder identity
  `cap.holder == selfSip` so forged capability tokens fail closed);
- `stepRtM_preserves_wellFormed_and_slabs`: proves as a direct corollary of
  `step_preserves_wellFormed_and_slabs` that every `RtM` runtime interaction preserves
  `MonitorState.WellFormed` and conserves physical slab count.
-/

set_option autoImplicit false

namespace IxOS.RtM

open IxOS

/-- Outcome of executing one primitive `RtM` interaction of SIP `selfSip` on `core`. -/
inductive RtStepResult (α : Type) : Type 1 where
  /-- Program finished cleanly with return value `val`. -/
  | finished (st' : MonitorState) (val : α) : RtStepResult α
  /-- Program invoked `RtM.exit code`, terminating and reclaiming all SIP resources. -/
  | exited   (st' : MonitorState) (code : UInt8) : RtStepResult α
  /-- Program executed one `RtOp` against `MonitorState.step` and yielded continuation `next`. -/
  | stepped  (st' : MonitorState) (next : RtM α) : RtStepResult α

/-- Extract the post-step `MonitorState` from any `RtStepResult`. -/
def RtStepResult.state {α : Type} : RtStepResult α → MonitorState
  | .finished st' _ => st'
  | .exited st' _   => st'
  | .stepped st' _  => st'

/-- Execute one `RtM.head` step of SIP `selfSip` on worker `core` against the verified
`MonitorState.step` transition function. -/
def stepRtM {α : Type} (st : MonitorState) (selfSip : SipId) (core : CoreId)
    (p : RtM α) : RtStepResult α :=
  match p.head with
  | .done a => .finished st a
  | .request op k =>
    match op with
    | .self => .stepped st (k selfSip)
    | .yield =>
      let (st', _) := st.step (.yieldFuel core selfSip)
      .stepped st' (k ())
    | .exit code =>
      let (st', _) := st.step (.exitSip selfSip code)
      .exited st' code
    | .freeze slab ta =>
      match st.step (.freezeSlab selfSip slab ta) with
      | (st', .arenaFrozen aid) => .stepped st' (k (.ok aid))
      | (st', .rejected msg)    => .stepped st' (k (.error msg))
      | (st', _)                => .stepped st' (k (.error "unexpected monitor response"))
    | .dropFrozen aid =>
      match st.step (.dropArena selfSip aid) with
      | (st', .ok)           => .stepped st' (k (.ok ()))
      | (st', .rejected msg) => .stepped st' (k (.error msg))
      | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .openChan receiver ta cap =>
      match st.step (.openChannel selfSip receiver ta cap) with
      | (st', .chanOpened cid) => .stepped st' (k (.ok cid))
      | (st', .rejected msg)   => .stepped st' (k (.error msg))
      | (st', _)               => .stepped st' (k (.error "unexpected monitor response"))
    | .sendWord cid val ta =>
      match st.step (.sendWord selfSip cid val ta) with
      | (st', .ok)           => .stepped st' (k (.ok ()))
      | (st', .rejected msg) => .stepped st' (k (.error msg))
      | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .sendFrozen cid aid off ta =>
      match st.step (.sendFrozen selfSip cid aid off ta) with
      | (st', .ok)           => .stepped st' (k (.ok ()))
      | (st', .rejected msg) => .stepped st' (k (.error msg))
      | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .sendOwned cid sid off ta =>
      match st.step (.sendOwned selfSip cid sid off ta) with
      | (st', .ok)           => .stepped st' (k (.ok ()))
      | (st', .rejected msg) => .stepped st' (k (.error msg))
      | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .recv cid recvCls =>
      match st.step (.recvMsg selfSip cid recvCls) with
      | (st', .msgReceived payload) => .stepped st' (k (.ok payload))
      | (st', .blocked _)           => .stepped st' (k (.error "blocked"))
      | (st', .chanClosedEmpty)     => .stepped st' (k (.error "channel closed"))
      | (st', .rejected msg)        => .stepped st' (k (.error msg))
      | (st', _)                    => .stepped st' (k (.error "unexpected monitor response"))
    | .closeChan cid =>
      match st.step (.closeChannel cid) with
      | (st', .ok)           => .stepped st' (k (.ok ()))
      | (st', .rejected msg) => .stepped st' (k (.error msg))
      | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .lookupEntry cap targetAddr =>
      if cap.holder != selfSip then .stepped st (k none)
      else
        match st.step (.lookupEntry targetAddr) with
        | (st', .entryFound cid entry) => .stepped st' (k (some (cid, entry)))
        | (st', _)                     => .stepped st' (k none)
    | .loadCode cap mod =>
      if cap.holder != selfSip then .stepped st (k (.error "invalid LoadCap holder"))
      else
        match st.step (.admitCode mod) with
        | (st', .codeAdmitted cid _) => .stepped st' (k (.ok cid))
        | (st', .rejected msg)       => .stepped st' (k (.error msg))
        | (st', _)                   => .stepped st' (k (.error "unexpected monitor response"))
    | .spawn cap targetAddr args fuelBudget stackBase stackSize =>
      if cap.holder != selfSip then .stepped st (k (.error "invalid SpawnCap holder"))
      else
        match st.step (.spawnEntry (some selfSip) cap.account targetAddr args
            fuelBudget stackBase stackSize) with
        | (st', .sipSpawned sid) => .stepped st' (k (.ok sid))
        | (st', .rejected msg)   => .stepped st' (k (.error msg))
        | (st', _)               => .stepped st' (k (.error "unexpected monitor response"))
    | .kill cap target reason =>
      if cap.holder != selfSip then .stepped st (k (.error "invalid KillCap holder"))
      else
        match st.step (.killSip target reason) with
        | (st', .ok)           => .stepped st' (k (.ok ()))
        | (st', .rejected msg) => .stepped st' (k (.error msg))
        | (st', _)             => .stepped st' (k (.error "unexpected monitor response"))
    | .io cap _ _ =>
      if cap.holder != selfSip then .stepped st (k (.error "invalid IoCap holder"))
      else .stepped st (k (.error "external io bridge handled by platform tender"))

/-- **End-to-End `RtM` Safety & Slab Conservation (`stepRtM_preserves_wellFormed_and_slabs`)**:
every primitive interaction emitted by any `RtM` SIP program preserves `MonitorState.WellFormed`
and conserves total physical slabs (`st'.mem.slabs.length = st.mem.slabs.length`). -/
theorem stepRtM_preserves_wellFormed_and_slabs {α : Type} {st : MonitorState}
    {selfSip : SipId} {core : CoreId} {p : RtM α}
    (hwf : st.WellFormed) :
    let res := stepRtM st selfSip core p
    res.state.WellFormed ∧ res.state.mem.slabs.length = st.mem.slabs.length := by
  unfold stepRtM
  cases p.head with
  | done a => exact ⟨hwf, rfl⟩
  | request op k =>
    cases op with
    | self => exact ⟨hwf, rfl⟩
    | yield =>
      dsimp only
      cases h : st.step (.yieldFuel core selfSip) with
      | mk st' resp => exact step_preserves_wellFormed_and_slabs hwf h
    | exit code =>
      dsimp only
      cases h : st.step (.exitSip selfSip code) with
      | mk st' resp => exact step_preserves_wellFormed_and_slabs hwf h
    | freeze slab ta =>
      dsimp only
      cases h : st.step (.freezeSlab selfSip slab ta) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | dropFrozen aid =>
      dsimp only
      cases h : st.step (.dropArena selfSip aid) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | openChan receiver ta cap =>
      dsimp only
      cases h : st.step (.openChannel selfSip receiver ta cap) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | sendWord cid val ta =>
      dsimp only
      cases h : st.step (.sendWord selfSip cid val ta) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | sendFrozen cid aid off ta =>
      dsimp only
      cases h : st.step (.sendFrozen selfSip cid aid off ta) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | sendOwned cid sid off ta =>
      dsimp only
      cases h : st.step (.sendOwned selfSip cid sid off ta) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | recv cid recvCls =>
      dsimp only
      cases h : st.step (.recvMsg selfSip cid recvCls) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | closeChan cid =>
      dsimp only
      cases h : st.step (.closeChannel cid) with
      | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | lookupEntry cap targetAddr =>
      dsimp only
      split
      · exact ⟨hwf, rfl⟩
      · cases h : st.step (.lookupEntry targetAddr) with
        | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | loadCode cap mod =>
      dsimp only
      split
      · exact ⟨hwf, rfl⟩
      · cases h : st.step (.admitCode mod) with
        | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | spawn cap targetAddr args fuelBudget stackBase stackSize =>
      dsimp only
      split
      · exact ⟨hwf, rfl⟩
      · cases h : st.step (.spawnEntry (some selfSip) cap.account targetAddr args
            fuelBudget stackBase stackSize) with
        | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | kill cap target reason =>
      dsimp only
      split
      · exact ⟨hwf, rfl⟩
      · cases h : st.step (.killSip target reason) with
        | mk st' resp => cases resp <;> exact step_preserves_wellFormed_and_slabs hwf h
    | io cap tag bytes =>
      dsimp only
      split <;> exact ⟨hwf, rfl⟩

end IxOS.RtM
