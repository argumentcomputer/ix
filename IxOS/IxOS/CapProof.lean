import IxOS.Monitor

/-!
# Zero-Ambient-Authority Control-Plane Capability & Confinement Proofs (`IxOS.CapProof`)

Machine-checked capability enforcement, non-amplification, permanent self-attenuation,
and confinement theorems proved **directly about the executed `MonitorState.step` function**,
using exclusively Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero
`sorry`, zero `native_decide`, zero custom axioms):

1. **`no_cap_lookup_refused`**: Calling `lookupEntryBy` without `SipCap.lookup` fails closed
   with zero state change.
2. **`no_cap_load_refused`**: Calling `admitCodeBy` without `SipCap.load` fails closed with
   zero state change.
3. **`no_cap_spawn_refused`**: Calling `spawnEntryWithCaps (some parent)` without
   `SipCap.spawn acc` fails closed with zero state change (plus `no_cap_spawnEntry_refused`).
4. **`spawn_amplification_refused`**: Requesting `childCaps` not contained in `parent`'s own
   capabilities fails closed with `"capability amplification refused"`.
5. **`spawn_non_amplification`**: Whenever `spawnEntryWithCaps (some parent)` succeeds,
   every capability granted to the child was already held by `parent`, and the child holds
   exclusively `childCaps` (plus `spawnEntry_child_zero_caps`: default child spawns receive `[]`).
6. **`no_cap_kill_refused`**: Calling `killSipBy` without `SipCap.kill target.account` fails
   closed with zero state change.
7. **`no_cap_killAccount_refused`**: Calling `killAccountBy` without `SipCap.kill acc` fails
   closed with zero state change.
8. **`no_cap_monitorView_refused`**: Calling `queryMonitorStats` without `SipCap.monitorView`
   fails closed with zero state change.
9. **`dropCaps_revokes_and_monotonic`**: `dropCaps` permanently strips every listed capability,
   never adds capabilities, updates `sip`'s capability list to `rem`, and leaves every other
   SIP's capabilities untouched.
10. **`confined_sip_zero_control_plane`**: Master confinement theorem — any SIP with
    `st.sipCaps sip = []` is unconditionally refused on all 7 Monitor control-plane requests
    with zero state change.
11. **`non_holder_no_net_dma_ops`**: Any SIP with `st.netHolder ≠ some sip` is
    unconditionally refused both `pinSlabForNet` and `unpinSlabFromNet` with zero state
    change.
12. **`non_holder_no_gpu_dma_ops`**: Any SIP with `st.gpuHolder ≠ some sip` is
    unconditionally refused both `pinSlabForGpu` and `unpinSlabFromGpu` with zero state
    change.
-/

set_option autoImplicit false

namespace IxOS

/-! ## 1. Helper Lemmas on `SipCap`, `updateSip`, and `sipHasCap` -/

/-- `SipCap.subset sub sup = true` iff every capability in `sub` is a member of `sup`. -/
theorem sipCap_subset_iff (sub sup : List SipCap) :
    SipCap.subset sub sup = true ↔ ∀ c ∈ sub, c ∈ sup := by
  unfold SipCap.subset
  simp only [List.all_eq_true, List.contains_iff_mem]

/-- Any SIP whose `sipCaps` is empty holds no active capability (`sipHasCap = false`). -/
theorem sipHasCap_false_of_empty_caps {st : MonitorState} {sip : SipId}
    (hconf : st.sipCaps sip = []) (cap : SipCap) :
    st.sipHasCap sip cap = false := by
  unfold MonitorState.sipCaps at hconf
  unfold MonitorState.sipHasCap
  cases hf : st.sched.findSip? sip with
  | none => rfl
  | some r =>
    rw [hf] at hconf
    simp [hconf]

private theorem findSip?_updateSip (sips : List SipRecord) (sid x : SipId)
    (f : SipRecord → SipRecord) (hid : ∀ r, (f r).id = r.id) :
    (SchedState.updateSip sips sid f).find? (fun s => s.id == x) =
      (sips.find? (fun s => s.id == x)).map (fun r => if r.id == sid then f r else r) := by
  induction sips with
  | nil => rfl
  | cons r rs ih =>
    unfold SchedState.updateSip at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    have hgid : (if r.id == sid then f r else r).id = r.id := by
      split
      · exact hid r
      · rfl
    rw [hgid]
    cases (r.id == x) with
    | true => rfl
    | false => exact ih

/-- 5-bit `capMask` roundtrip: decoding a valid 5-bit mask (`mask < 32`) and re-encoding it
for the same `account` recovers the exact mask. -/
theorem sipCap_toMask_ofMask (account : AccountId) (mask : Nat) (hmask : mask < 32) :
    SipCap.toMask account (SipCap.ofMask account mask) = mask := by
  unfold SipCap.toMask SipCap.ofMask
  have hb0 : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
  have hb1 : (mask / 2) % 2 = 0 ∨ (mask / 2) % 2 = 1 := by omega
  have hb2 : (mask / 4) % 2 = 0 ∨ (mask / 4) % 2 = 1 := by omega
  have hb3 : (mask / 8) % 2 = 0 ∨ (mask / 8) % 2 = 1 := by omega
  have hb4 : (mask / 16) % 2 = 0 ∨ (mask / 16) % 2 = 1 := by omega
  rcases hb0 with h0 | h0 <;>
  rcases hb1 with h1 | h1 <;>
  rcases hb2 with h2 | h2 <;>
  rcases hb3 with h3 | h3 <;>
  rcases hb4 with h4 | h4 <;>
  (simp [h0, h1, h2, h3, h4]; omega)

/-! ## 2. Capability Enforcement & Non-Amplification Theorems (`MonitorState.step`) -/

/-- **1. Fail-Closed Function Registry Lookup (`no_cap_lookup_refused`)**:
calling `lookupEntryBy` without an active `SipCap.lookup` capability fails closed with zero
state change. -/
theorem no_cap_lookup_refused (st : MonitorState) (caller : SipId) (ta : Digest)
    (hno : st.sipHasCap caller .lookup = false) :
    st.step (.lookupEntryBy caller ta) = (st, .rejected "missing lookup capability") := by
  simp [MonitorState.step, hno]

/-- **2. Fail-Closed Code Admission (`no_cap_load_refused`)**:
calling `admitCodeBy` without an active `SipCap.load` capability fails closed with zero
state change. -/
theorem no_cap_load_refused (st : MonitorState) (caller : SipId) (mod : CodeModule)
    (hno : st.sipHasCap caller .load = false) :
    st.step (.admitCodeBy caller mod) = (st, .rejected "missing load capability") := by
  simp [MonitorState.step, hno]

/-- **3. Fail-Closed Spawn (`no_cap_spawn_refused`)**:
calling `spawnEntryWithCaps (some parent)` without an active `SipCap.spawn acc` capability
fails closed with zero state change. -/
theorem no_cap_spawn_refused (st : MonitorState) (parent : SipId) (acc : AccountId)
    (ta : Digest) (args : List SpawnArg) (childCaps : List SipCap)
    (fuel : Nat) (sb : UInt64) (ss : Nat)
    (hno : st.sipHasCap parent (.spawn acc) = false) :
    st.step (.spawnEntryWithCaps (some parent) acc ta args childCaps fuel sb ss) =
      (st, .rejected "missing spawn capability") := by
  simp [MonitorState.step, MonitorState.spawnEntryWithCapsCore, hno]

/-- Corollary: `spawnEntry (some parent)` without `SipCap.spawn acc` also fails closed with
zero state change. -/
theorem no_cap_spawnEntry_refused (st : MonitorState) (parent : SipId) (acc : AccountId)
    (ta : Digest) (args : List SpawnArg) (fuel : Nat) (sb : UInt64) (ss : Nat)
    (hno : st.sipHasCap parent (.spawn acc) = false) :
    st.step (.spawnEntry (some parent) acc ta args fuel sb ss) =
      (st, .rejected "missing spawn capability") := by
  simp [MonitorState.step, MonitorState.spawnEntryWithCapsCore, hno]

/-- **4. Capability Amplification Refused (`spawn_amplification_refused`)**:
even when `parent` holds `SipCap.spawn acc`, requesting any `childCaps` that `parent` cannot
delegate (`sipCanDelegate = false`) is unconditionally rejected with zero state change. -/
theorem spawn_amplification_refused (st : MonitorState) (parent : SipId) (acc : AccountId)
    (ta : Digest) (args : List SpawnArg) (childCaps : List SipCap)
    (fuel : Nat) (sb : UInt64) (ss : Nat)
    (hspawn : st.sipHasCap parent (.spawn acc) = true)
    (hamp : st.sipCanDelegate parent childCaps = false) :
    st.step (.spawnEntryWithCaps (some parent) acc ta args childCaps fuel sb ss) =
      (st, .rejected "capability amplification refused") := by
  simp [MonitorState.step, MonitorState.spawnEntryWithCapsCore, hspawn, hamp]

/-- **5. Capability Non-Amplification (`spawn_non_amplification`)**:
whenever a parent SIP spawns a child via `spawnEntryWithCaps (some parent)`, every capability
in `childCaps` was already held by `parent` (`c ∈ st.sipCaps parent`), and the newly spawned
child holds exclusively `childCaps` (`st'.sipCaps childSid = childCaps`). -/
theorem spawn_non_amplification {st st' : MonitorState} {parent childSid : SipId}
    {acc : AccountId} {ta : Digest} {args : List SpawnArg} {childCaps : List SipCap}
    {fuel : Nat} {sb : UInt64} {ss : Nat}
    (hstep : st.step (.spawnEntryWithCaps (some parent) acc ta args childCaps fuel sb ss) =
      (st', .sipSpawned childSid)) :
    (∀ c ∈ childCaps, c ∈ st.sipCaps parent) ∧
    st'.sipCaps childSid = childCaps := by
  simp only [MonitorState.step, MonitorState.spawnEntryWithCapsCore] at hstep
  cases hsp : st.sipHasCap parent (.spawn acc) with
  | false => simp [hsp] at hstep
  | true =>
    cases hdel : st.sipCanDelegate parent childCaps with
    | false => simp [hsp, hdel] at hstep
    | true =>
      simp only [hsp, hdel, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hl : st.lookupEntry? ta with
      | none => rw [hl] at hstep; cases hstep
      | some pair =>
        rcases pair with ⟨mod, entry⟩
        rw [hl] at hstep; dsimp only at hstep
        cases hs : st.sched.spawnInAccountWithCaps mod.id acc ta childCaps fuel sb ss with
        | none => rw [hs] at hstep; cases hstep
        | some spair =>
          rcases spair with ⟨csid, sched'⟩
          rw [hs] at hstep; dsimp only at hstep
          cases ha : MonitorState.applySpawnArgs st.mem st.ipc (some parent) csid
              entry.params args with
          | none => rw [ha] at hstep; cases hstep
          | some apair =>
            rcases apair with ⟨mem', ipc'⟩
            rw [ha] at hstep; dsimp only at hstep
            cases hstep
            constructor
            · unfold MonitorState.sipCanDelegate at hdel
              unfold MonitorState.sipCaps
              cases hfp : st.sched.findSip? parent with
              | none => rw [hfp] at hdel; cases hdel
              | some parentRec =>
                rw [hfp] at hdel
                simp only [Bool.and_eq_true] at hdel
                exact (sipCap_subset_iff childCaps parentRec.caps).mp hdel.2
            · unfold SchedState.spawnInAccountWithCaps at hs
              split at hs; · cases hs
              cases hs
              simp [MonitorState.sipCaps, SchedState.findSip?]

/-- Corollary: a child spawned by a parent via `spawnEntry (some parent)` starts with
zero capabilities (`[]`), enforcing zero ambient authority by default. -/
theorem spawnEntry_child_zero_caps {st st' : MonitorState} {parent childSid : SipId}
    {acc : AccountId} {ta : Digest} {args : List SpawnArg}
    {fuel : Nat} {sb : UInt64} {ss : Nat}
    (hstep : st.step (.spawnEntry (some parent) acc ta args fuel sb ss) =
      (st', .sipSpawned childSid)) :
    st'.sipCaps childSid = [] :=
  (spawn_non_amplification hstep).2

/-- **6. Fail-Closed Kill (`no_cap_kill_refused`)**:
if `target` belongs to `rec.account` and `caller` lacks `SipCap.kill rec.account`, then
`killSipBy` fails closed with zero state change. -/
theorem no_cap_kill_refused (st : MonitorState) (caller target : SipId)
    (rec : SipRecord) (reason : KillReason)
    (hfind : st.sched.findSip? target = some rec)
    (hno : st.sipHasCap caller (.kill rec.account) = false) :
    st.step (.killSipBy caller target reason) = (st, .rejected "missing kill capability") := by
  simp [MonitorState.step, hfind, hno]

/-- **7. Fail-Closed Account Teardown (`no_cap_killAccount_refused`)**:
calling `killAccountBy` without an active `SipCap.kill acc` capability fails closed with
zero state change. -/
theorem no_cap_killAccount_refused (st : MonitorState) (caller : SipId)
    (acc : AccountId) (reason : KillReason)
    (hno : st.sipHasCap caller (.kill acc) = false) :
    st.step (.killAccountBy caller acc reason) = (st, .rejected "missing kill capability") := by
  simp [MonitorState.step, hno]

/-- **8. Fail-Closed Monitor Introspection (`no_cap_monitorView_refused`)**:
calling `queryMonitorStats` without an active `SipCap.monitorView` capability fails closed
with zero state change. -/
theorem no_cap_monitorView_refused (st : MonitorState) (caller : SipId)
    (hno : st.sipHasCap caller .monitorView = false) :
    st.step (.queryMonitorStats caller) = (st, .rejected "missing monitorView capability") := by
  simp [MonitorState.step, hno]

/-- **9. Permanent Self-Attenuation (`dropCaps_revokes_and_monotonic`)**:
when `dropCaps sip dropList` succeeds and returns `.capsUpdated rem`:
1. Every capability in `dropList` is absent from `rem` (revoked);
2. Every capability in `rem` was already in `st.sipCaps sip` (monotonically non-increasing);
3. `st'.sipCaps sip = rem`;
4. Every other SIP `other ≠ sip` retains its exact prior capabilities. -/
theorem dropCaps_revokes_and_monotonic {st st' : MonitorState} {sip : SipId}
    {dropList rem : List SipCap}
    (hstep : st.step (.dropCaps sip dropList) = (st', .capsUpdated rem)) :
    (∀ c ∈ dropList, c ∉ rem) ∧
    (∀ c ∈ rem, c ∈ st.sipCaps sip) ∧
    st'.sipCaps sip = rem ∧
    (∀ other, other ≠ sip → st'.sipCaps other = st.sipCaps other) := by
  simp only [MonitorState.step] at hstep
  cases hd : st.sched.dropSipCaps sip dropList with
  | none => rw [hd] at hstep; cases hstep
  | some pair =>
    rcases pair with ⟨rem', sched'⟩
    rw [hd] at hstep; dsimp only at hstep; cases hstep
    unfold SchedState.dropSipCaps at hd
    cases hf : st.sched.findSip? sip with
    | none => rw [hf] at hd; cases hd
    | some rec =>
      rw [hf] at hd; dsimp only at hd
      split at hd; · cases hd
      cases hd
      have hrecId : rec.id = sip := by
        have hsome := List.find?_some hf
        simp only [beq_iff_eq] at hsome
        exact hsome
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc hmem
        have hfilt := (List.mem_filter.mp hmem).2
        simp only [Bool.not_eq_true'] at hfilt
        rw [List.contains_iff_mem.mpr hc] at hfilt
        cases hfilt
      · intro c hc
        have hmem := (List.mem_filter.mp hc).1
        simp [MonitorState.sipCaps, hf, hmem]
      · unfold MonitorState.sipCaps SchedState.findSip?
        dsimp only
        rw [findSip?_updateSip st.sched.sips sip sip
          (fun r => { r with caps := rec.caps.filter fun c => !dropList.contains c })
          (fun _ => rfl)]
        unfold SchedState.findSip? at hf
        rw [hf]
        simp [hrecId]
      · intro other hne
        unfold MonitorState.sipCaps SchedState.findSip?
        dsimp only
        rw [findSip?_updateSip st.sched.sips sip other
          (fun r => { r with caps := rec.caps.filter fun c => !dropList.contains c })
          (fun _ => rfl)]
        cases hfo : st.sched.sips.find? (fun s => s.id == other) with
        | none => rfl
        | some rec' =>
          have hrec'Id : rec'.id = other := by
            have hsome := List.find?_some hfo
            simp only [beq_iff_eq] at hsome
            exact hsome
          have hneId : rec'.id ≠ sip := hrec'Id ▸ hne
          simp [hneId]

/-- **10. Master Zero-Ambient-Authority Confinement (`confined_sip_zero_control_plane`)**:
if a SIP holds no Monitor control-plane capabilities (`st.sipCaps sip = []`), then ALL 7
control-plane requests (`lookupEntryBy`, `admitCodeBy`, `spawnEntry (some sip)`,
`spawnEntryWithCaps (some sip)`, `killSipBy`, `killAccountBy`, `queryMonitorStats`)
unconditionally fail closed with zero state change. -/
theorem confined_sip_zero_control_plane {st : MonitorState} {sip : SipId}
    (hconf : st.sipCaps sip = []) :
    (∀ ta, ∃ msg, st.step (.lookupEntryBy sip ta) = (st, .rejected msg)) ∧
    (∀ mod, ∃ msg, st.step (.admitCodeBy sip mod) = (st, .rejected msg)) ∧
    (∀ acc ta args fuel sb ss, ∃ msg,
      st.step (.spawnEntry (some sip) acc ta args fuel sb ss) = (st, .rejected msg)) ∧
    (∀ acc ta args childCaps fuel sb ss, ∃ msg,
      st.step (.spawnEntryWithCaps (some sip) acc ta args childCaps fuel sb ss) =
        (st, .rejected msg)) ∧
    (∀ target reason, ∃ msg,
      st.step (.killSipBy sip target reason) = (st, .rejected msg)) ∧
    (∀ acc reason, ∃ msg,
      st.step (.killAccountBy sip acc reason) = (st, .rejected msg)) ∧
    (∃ msg, st.step (.queryMonitorStats sip) = (st, .rejected msg)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ta
    exact ⟨_, no_cap_lookup_refused st sip ta (sipHasCap_false_of_empty_caps hconf .lookup)⟩
  · intro mod
    exact ⟨_, no_cap_load_refused st sip mod (sipHasCap_false_of_empty_caps hconf .load)⟩
  · intro acc ta args fuel sb ss
    exact ⟨_, no_cap_spawnEntry_refused st sip acc ta args fuel sb ss
      (sipHasCap_false_of_empty_caps hconf (.spawn acc))⟩
  · intro acc ta args childCaps fuel sb ss
    exact ⟨_, no_cap_spawn_refused st sip acc ta args childCaps fuel sb ss
      (sipHasCap_false_of_empty_caps hconf (.spawn acc))⟩
  · intro target reason
    cases hf : st.sched.findSip? target with
    | none =>
      exact ⟨"invalid sip or terminal state", by simp [MonitorState.step, hf]⟩
    | some rec =>
      exact ⟨_, no_cap_kill_refused st sip target rec reason hf
        (sipHasCap_false_of_empty_caps hconf (.kill rec.account))⟩
  · intro acc reason
    exact ⟨_, no_cap_killAccount_refused st sip acc reason
      (sipHasCap_false_of_empty_caps hconf (.kill acc))⟩
  · exact ⟨_, no_cap_monitorView_refused st sip
      (sipHasCap_false_of_empty_caps hconf .monitorView)⟩

/-- **11. Fail-Closed Network Driver DMA Confinement (`non_holder_no_net_dma_ops`)**:
any SIP that does not hold the unique `netHolder` network driver `IoCap`
(`st.netHolder ≠ some sip`) is unconditionally refused BOTH `pinSlabForNet` and
`unpinSlabFromNet` with zero state change. -/
theorem non_holder_no_net_dma_ops {st : MonitorState} {sip : SipId}
    (hnot : st.netHolder ≠ some sip) :
    (∀ sid ring,
      st.step (.pinSlabForNet sip sid ring) =
        (st, .rejected "missing net driver capability")) ∧
    (∀ sid ring,
      st.step (.unpinSlabFromNet sip sid ring) =
        (st, .rejected "missing net driver capability")) := by
  have hbne : (st.netHolder != some sip) = true := by
    simp [bne, beq_false_of_ne hnot]
  exact ⟨fun sid ring => by simp [MonitorState.step, hbne],
         fun sid ring => by simp [MonitorState.step, hbne]⟩

/-- **12. Fail-Closed GPU Driver DMA Confinement (`non_holder_no_gpu_dma_ops`)**:
any SIP that does not hold the unique `gpuHolder` GPU hardware device capability
(`st.gpuHolder ≠ some sip`) is unconditionally refused BOTH `pinSlabForGpu` and
`unpinSlabFromGpu` with zero state change. -/
theorem non_holder_no_gpu_dma_ops {st : MonitorState} {sip : SipId}
    (hnot : st.gpuHolder ≠ some sip) :
    (∀ sid job,
      st.step (.pinSlabForGpu sip sid job) =
        (st, .rejected "caller does not hold gpu device capability")) ∧
    (∀ sid job,
      st.step (.unpinSlabFromGpu sip sid job) =
        (st, .rejected "caller does not hold gpu device capability")) := by
  have hbne : (st.gpuHolder != some sip) = true := by
    simp [bne, beq_false_of_ne hnot]
  exact ⟨fun sid job => by simp [MonitorState.step, hbne],
         fun sid job => by simp [MonitorState.step, hbne]⟩

/-! ## 3. Automatic Capability Revocation on Termination (`exitSip` / `killSip`) -/

private theorem find?_map_presId (sips : List SipRecord) (x : SipId)
    (g : SipRecord → SipRecord) (hid : ∀ r, (g r).id = r.id) :
    (sips.map g).find? (fun s => s.id == x) = (sips.find? (fun s => s.id == x)).map g := by
  induction sips with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons, hid r]
    cases (r.id == x) with
    | true => rfl
    | false => exact ih

private theorem foldl_wakeChannelClosed_terminal (cids : List ChanId) (sid : SipId)
    (rec : SipRecord) (hterm : rec.state.isTerminal = true) :
    ∀ sc : SchedState, sc.findSip? sid = some rec →
      (cids.foldl SchedState.wakeChannelClosed sc).findSip? sid = some rec := by
  induction cids with
  | nil => intro sc h; exact h
  | cons cid rest ih =>
    intro sc h
    apply ih
    unfold SchedState.wakeChannelClosed SchedState.findSip?
    dsimp only
    rw [find?_map_presId sc.sips sid _ (fun r => by split <;> rfl)]
    change (sc.findSip? sid).map _ = some rec
    rw [h]
    have hnotBlk : rec.state.isBlockedOnChan cid = false := by
      cases hs : rec.state <;> rw [hs] at hterm <;>
        simp [SipState.isTerminal, SipState.isBlockedOnChan] at hterm ⊢
    simp [hnotBlk]

private theorem terminateSip_clears_caps {sc sc' : SchedState} {sid : SipId}
    {finalState : SipState}
    (h : sc.terminateSip sid finalState = some sc') :
    ∃ rec, sc'.findSip? sid = some rec ∧ rec.state.isTerminal = true ∧ rec.caps = [] := by
  unfold SchedState.terminateSip at h
  split at h; · cases h
  rename_i hterm
  have htermT : finalState.isTerminal = true := by
    cases hx : finalState.isTerminal <;> simp_all
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h; cases h
    have hrecId : rec.id = sid := by
      have hsome := List.find?_some hf
      simp only [beq_iff_eq] at hsome
      exact hsome
    refine ⟨{ rec with state := finalState, fuelRemaining := 0, caps := [] }, ?_, htermT, rfl⟩
    unfold SchedState.findSip?
    dsimp only
    rw [findSip?_updateSip sc.sips sid sid
      (fun r => { r with state := finalState, fuelRemaining := 0, caps := [] })
      (fun _ => rfl)]
    change (sc.findSip? sid).map _ = _
    rw [hf]
    simp [hrecId]

/-- Clean SIP exit immediately revokes all control-plane capabilities of the exiting SIP. -/
theorem exitSip_revokes_caps {st st' : MonitorState} {sip : SipId} {code : UInt8}
    (hstep : st.step (.exitSip sip code) = (st', .ok)) :
    st'.sipCaps sip = [] ∧ ∀ cap, st'.sipHasCap sip cap = false := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hstep
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hstep; cases hstep
  | some sched1 =>
    rw [ht] at hstep; dsimp only at hstep; cases hstep
    obtain ⟨rec, hfind1, hterm, hcaps⟩ := terminateSip_clears_caps ht
    have hfind2 := foldl_wakeChannelClosed_terminal
      (st.ipc.halfCloseSipChannels sip).1 sip rec hterm sched1 hfind1
    have hgoal : ∀ (stFinal : MonitorState),
        stFinal.sched = (st.ipc.halfCloseSipChannels sip).1.foldl SchedState.wakeChannelClosed sched1 →
        stFinal.sipCaps sip = [] ∧ ∀ cap, stFinal.sipHasCap sip cap = false := by
      intro stFinal hsc
      have hstCaps : stFinal.sipCaps sip = [] := by
        simp [MonitorState.sipCaps, hsc, hfind2, hcaps]
      exact ⟨hstCaps, sipHasCap_false_of_empty_caps hstCaps⟩
    exact hgoal _ rfl

/-- Forcible SIP kill immediately revokes all control-plane capabilities of the killed SIP. -/
theorem killSip_revokes_caps {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hstep : st.step (.killSip sip reason) = (st', .ok)) :
    st'.sipCaps sip = [] ∧ ∀ cap, st'.sipHasCap sip cap = false := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hstep
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hstep; cases hstep
  | some sched1 =>
    rw [ht] at hstep; dsimp only at hstep; cases hstep
    obtain ⟨rec, hfind1, hterm, hcaps⟩ := terminateSip_clears_caps ht
    have hfind2 := foldl_wakeChannelClosed_terminal
      (st.ipc.closeSipChannels sip).1 sip rec hterm sched1 hfind1
    have hgoal : ∀ (stFinal : MonitorState),
        stFinal.sched = (st.ipc.closeSipChannels sip).1.foldl SchedState.wakeChannelClosed sched1 →
        stFinal.sipCaps sip = [] ∧ ∀ cap, stFinal.sipHasCap sip cap = false := by
      intro stFinal hsc
      have hstCaps : stFinal.sipCaps sip = [] := by
        simp [MonitorState.sipCaps, hsc, hfind2, hcaps]
      exact ⟨hstCaps, sipHasCap_false_of_empty_caps hstCaps⟩
    exact hgoal _ rfl

end IxOS
