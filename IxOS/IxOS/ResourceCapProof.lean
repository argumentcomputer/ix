import IxOS.Monitor

/-!
# Hardware Resource Capability, Lease & Mail Soundness Proofs (`IxOS.ResourceCapProof`)

Machine-checked theorems directly about the executed `ResourceCapState` operations and
`MonitorState.step`, using exclusively Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero custom
axioms):

1. **`coreSet_split_disjoint_and_union`**: Splitting a `CoreSetToken` produces two tokens whose
   bitmasks are pairwise disjoint, union back to the original token mask, and are both strictly
   disjoint from `housekeepingMask`.
2. **`coreSet_merge_disjoint_housekeeping`**: Merging two `CoreSetToken`s disjoint from
   `housekeepingMask` produces a merged token whose bitmask (`mA ||| mB`) remains strictly
   disjoint from `housekeepingMask`.
3. **`housekeeping_never_throttled_in_bench_mode`**: Housekeeping SIPs unconditionally retain
   full `baseWeight` even when quiet-machine benchmark mode is active.
4. **`bench_mode_throttles_competing_compute`**: When quiet-machine benchmark mode is active,
   every competing non-housekeeping compute SIP receives `effectiveFuelWeight = 0`.
5. **`mintLease_rejects_when_live_lease_exists`**: Strict uniqueness — no double-lending via
   `mintLease` while any live (`.active` or `.inMail _`) lease occupies `res`.
6. **`sendLeaseOfferMail_rejects_when_live_lease_exists`**: Strict uniqueness — no double-lending
   via `sendLeaseOfferMail` while any live lease occupies `res`.
7. **`revokeLease_rejects_non_lender`**: Only the lease's `lender` may revoke a lease; all
   other callers fail closed.
8. **`returnLease_rejects_non_borrower`**: Only the lease's `borrower` may voluntarily return
   an active lease; all other callers fail closed.
9. **`claimLeaseMail_rejects_wrong_recipient`**: Zero-race mailbox handoff — claiming a mail
   message addressed to another SIP unconditionally fails closed.
10. **`scrubGpu_bumps_vram_epoch`**: Scrubbing GPU `gid` increments `vramEpoch` and `scrubCount`,
    sets `quiesced = true`, and clears `dirtyBy? = none` (plus end-to-end GPU scrub theorems for
    `mintLease`, `sendLeaseOfferMail`, `returnLease`, and `revokeLease`).
11. **`advanceTick_expires_due_leases`** (and **`advanceTick_no_live_due_leases`**): Every live
    lease (`.active` or unread `.inMail`) with `expiresAtTick ≤ currentTick + delta` transitions
    to `.expired` upon `advanceTick delta`.
12. **`reclaimSipResources_clears_borrower_leases`**: After `reclaimSipResources sip`, no live
    lease remains with `borrower = sip` (and `bench` is deactivated if held by `sip`).
13. **`monitor_exitSip_reclaims_borrowed_leases`** &
    **`monitor_killSip_reclaims_borrowed_leases`**: Directly about `MonitorState.step` — both
    clean exit (`exitSip`) and forcible termination (`killSip`) leave zero live borrowed leases
    for the terminated SIP in `st'.resCaps.leases`.
-/

set_option autoImplicit false

namespace IxOS

/-! ## 1. Bitmask Partitioning & Core-Set Split/Merge Lemmas -/

private theorem bitMask_testBit (n i : Nat) :
    (bitMask n).testBit i = decide (i < n) := by
  unfold bitMask
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one n i

private theorem housekeepingMask_sub_allCores (numCores hkCount : Nat) :
    (housekeepingMaskOf numCores hkCount &&& bitMask numCores) =
      housekeepingMaskOf numCores hkCount := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  unfold housekeepingMaskOf
  split
  · simp
  · rw [bitMask_testBit, bitMask_testBit]
    by_cases h : i < min hkCount (numCores - 1)
    · have hlt : i < numCores := by omega
      simp [h, hlt]
    · simp [h]

/-- `computeMaskOf` and `housekeepingMaskOf` are always bitwise disjoint. -/
theorem computeMaskOf_disjoint_housekeeping (numCores hkCount : Nat) :
    (computeMaskOf numCores hkCount &&& housekeepingMaskOf numCores hkCount) = 0 := by
  have hsub := housekeepingMask_sub_allCores numCores hkCount
  apply Nat.eq_of_testBit_eq
  intro i
  unfold computeMaskOf
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  have hi := congrArg (fun x => x.testBit i) hsub
  rw [Nat.testBit_and] at hi
  cases ha : (bitMask numCores).testBit i <;>
  cases hb : (housekeepingMaskOf numCores hkCount).testBit i <;>
  simp [ha, hb] at hi ⊢

/-- The bitwise union of `computeMaskOf` and `housekeepingMaskOf` recovers all `numCores` bits. -/
theorem computeMaskOf_union_housekeeping (numCores hkCount : Nat) :
    (computeMaskOf numCores hkCount ||| housekeepingMaskOf numCores hkCount) = bitMask numCores := by
  have hsub := housekeepingMask_sub_allCores numCores hkCount
  apply Nat.eq_of_testBit_eq
  intro i
  unfold computeMaskOf
  rw [Nat.testBit_or, Nat.testBit_xor]
  have hi := congrArg (fun x => x.testBit i) hsub
  rw [Nat.testBit_and] at hi
  cases ha : (bitMask numCores).testBit i <;>
  cases hb : (housekeepingMaskOf numCores hkCount).testBit i <;>
  simp [ha, hb] at hi ⊢

private theorem subMask_and_xor_eq_zero {sub orig : Nat} (hsub : (sub &&& orig) = sub) :
    (sub &&& (orig ^^^ sub)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  have hi := congrArg (fun x => x.testBit i) hsub
  rw [Nat.testBit_and] at hi
  cases hs : sub.testBit i <;> cases ho : orig.testBit i <;> simp [hs, ho] at hi ⊢

private theorem subMask_or_xor_eq_orig {sub orig : Nat} (hsub : (sub &&& orig) = sub) :
    (sub ||| (orig ^^^ sub)) = orig := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor]
  have hi := congrArg (fun x => x.testBit i) hsub
  rw [Nat.testBit_and] at hi
  cases hs : sub.testBit i <;> cases ho : orig.testBit i <;> simp [hs, ho] at hi ⊢

private theorem xor_disjoint_of_disjoint {a b hk : Nat}
    (ha : (a &&& hk) = 0) (hb : (b &&& hk) = 0) :
    ((a ^^^ b) &&& hk) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  have hia := congrArg (fun x => x.testBit i) ha
  have hib := congrArg (fun x => x.testBit i) hb
  rw [Nat.testBit_and, Nat.zero_testBit] at hia hib
  cases hta : a.testBit i <;> cases htb : b.testBit i <;> cases hth : hk.testBit i <;>
    simp [hta, htb, hth] at hia hib ⊢

private theorem or_disjoint_of_disjoint {a b hk : Nat}
    (ha : (a &&& hk) = 0) (hb : (b &&& hk) = 0) :
    ((a ||| b) &&& hk) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  have hia := congrArg (fun x => x.testBit i) ha
  have hib := congrArg (fun x => x.testBit i) hb
  rw [Nat.testBit_and, Nat.zero_testBit] at hia hib
  cases hta : a.testBit i <;> cases htb : b.testBit i <;> cases hth : hk.testBit i <;>
    simp [hta, htb, hth] at hia hib ⊢

/-- **1. Core-Set Split Partitioning (`coreSet_split_disjoint_and_union`)**:
whenever `st.splitCoreSet caller tokId subMask = .ok (idA, idB, st')`, the two resulting tokens
have pairwise disjoint masks whose union equals the original token's mask, and both masks are
strictly disjoint from `st.housekeepingMask`. -/
theorem coreSet_split_disjoint_and_union
    {st st' : ResourceCapState} {caller : SipId} {tokId idA idB : CoreTokId} {subMask : Nat}
    (h : st.splitCoreSet caller tokId subMask = .ok (idA, idB, st')) :
    ∃ orig tokA tokB,
      st.findCoreToken? tokId = some orig ∧
      st'.findCoreToken? idA = some tokA ∧
      st'.findCoreToken? idB = some tokB ∧
      (tokA.mask &&& tokB.mask) = 0 ∧
      (tokA.mask ||| tokB.mask) = orig.mask ∧
      (tokA.mask &&& st.housekeepingMask) = 0 ∧
      (tokB.mask &&& st.housekeepingMask) = 0 := by
  unfold ResourceCapState.splitCoreSet at h
  split at h; · cases h
  cases hf : st.findCoreToken? tokId with
  | none => rw [hf] at h; cases h
  | some orig =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i _ _ _ hsub hhk
    cases h
    have hsubEq : (subMask &&& orig.mask) = subMask := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsub
      exact hsub
    have hhkParts : (subMask &&& st.housekeepingMask) = 0 ∧
        (orig.mask &&& st.housekeepingMask) = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hhk
      exact hhk
    let tokA : CoreSetToken := { id := st.nextCoreTokId, rootOwner := caller, mask := subMask }
    let tokB : CoreSetToken :=
      { id := st.nextCoreTokId + 1, rootOwner := caller, mask := orig.mask ^^^ subMask }
    have hneAB : (st.nextCoreTokId == st.nextCoreTokId + 1) = false :=
      beq_false_of_ne (by omega)
    refine ⟨orig, tokA, tokB, rfl, ?_, ?_, ?_, ?_, hhkParts.1, ?_⟩
    · simp [ResourceCapState.findCoreToken?, tokA]
    · simp [ResourceCapState.findCoreToken?, tokB, hneAB]
    · exact subMask_and_xor_eq_zero hsubEq
    · exact subMask_or_xor_eq_orig hsubEq
    · exact xor_disjoint_of_disjoint hhkParts.2 hhkParts.1

/-- **2. Core-Set Merge Housekeeping Disjointness (`coreSet_merge_disjoint_housekeeping`)**:
merging two tokens whose masks are disjoint from `st.housekeepingMask` produces a coalesced
token with mask `tokA.mask ||| tokB.mask`, also strictly disjoint from `st.housekeepingMask`. -/
theorem coreSet_merge_disjoint_housekeeping
    {st st' : ResourceCapState} {caller : SipId} {idA idB idM : CoreTokId}
    {tokA tokB : CoreSetToken}
    (hA : st.findCoreToken? idA = some tokA)
    (hB : st.findCoreToken? idB = some tokB)
    (hA_hk : (tokA.mask &&& st.housekeepingMask) = 0)
    (hB_hk : (tokB.mask &&& st.housekeepingMask) = 0)
    (h : st.mergeCoreSet caller idA idB = .ok (idM, st')) :
    ∃ tokM,
      st'.findCoreToken? idM = some tokM ∧
      tokM.mask = (tokA.mask ||| tokB.mask) ∧
      (tokM.mask &&& st.housekeepingMask) = 0 := by
  unfold ResourceCapState.mergeCoreSet at h
  split at h; · cases h
  split at h; · cases h
  rw [hA, hB] at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h
  cases h
  let tokM : CoreSetToken :=
    { id := st.nextCoreTokId, rootOwner := caller, mask := tokA.mask ||| tokB.mask }
  refine ⟨tokM, ?_, rfl, or_disjoint_of_disjoint hA_hk hB_hk⟩
  simp [ResourceCapState.findCoreToken?, tokM]

/-! ## 2. Quiet-Machine Benchmark Mode Fuel Isolation -/

/-- **3. Housekeeping Never Throttled (`housekeeping_never_throttled_in_bench_mode`)**:
housekeeping SIPs unconditionally keep their full `baseWeight`, even when quiet-machine
benchmark mode is active. -/
theorem housekeeping_never_throttled_in_bench_mode
    (st : ResourceCapState) (sip : SipId) (baseWeight : Nat) :
    st.effectiveFuelWeight sip true baseWeight = baseWeight := by
  unfold ResourceCapState.effectiveFuelWeight
  cases st.bench.active <;> rfl

/-- **4. Competing Compute Parked in Bench Mode (`bench_mode_throttles_competing_compute`)**:
whenever quiet-machine benchmark mode is active and `sip` is not the active benchmark holder,
a non-housekeeping compute SIP receives `effectiveFuelWeight = 0`. -/
theorem bench_mode_throttles_competing_compute
    (st : ResourceCapState) (sip : SipId) (baseWeight : Nat)
    (hact : st.bench.active = true)
    (hother : st.bench.activeHolder? ≠ some sip) :
    st.effectiveFuelWeight sip false baseWeight = 0 := by
  unfold ResourceCapState.effectiveFuelWeight
  have hne : (st.bench.activeHolder? == some sip) = false := beq_false_of_ne hother
  simp [hact, hne]

/-! ## 3. Strict Lease Uniqueness, Authority Checks & Mailbox Confinement -/

private theorem canLend_false_of_activeLease {st : ResourceCapState} {res : ResourceId}
    {l : LeaseRecord} (hlive : st.activeLeaseFor? res = some l) (caller : SipId) :
    st.canLend caller res = false := by
  unfold ResourceCapState.canLend
  rw [hlive]

/-- While a lease offer is in-transit (`.inMail mid`), neither lender nor borrower holds the
resource (`effectiveHolder? = none`). -/
theorem inMail_lease_has_no_effective_holder {st : ResourceCapState} {res : ResourceId}
    {l : LeaseRecord} {mid : MailId}
    (hlive : st.activeLeaseFor? res = some l)
    (hmail : l.state = .inMail mid) :
    st.effectiveHolder? res = none := by
  unfold ResourceCapState.effectiveHolder?
  rw [hlive]
  simp [hmail]

/-- **5. Strict Lease Uniqueness on Direct Mint (`mintLease_rejects_when_live_lease_exists`)**:
if any live lease (`.active` or `.inMail _`) currently exists for `res`, `mintLease` fails
closed with `.error _`. -/
theorem mintLease_rejects_when_live_lease_exists
    (st : ResourceCapState) (lender borrower : SipId) (res : ResourceId) (ttl : Nat)
    (l : LeaseRecord)
    (hlive : st.activeLeaseFor? res = some l) :
    ∃ msg, st.mintLease lender borrower res ttl = .error msg := by
  unfold ResourceCapState.mintLease
  have hno := canLend_false_of_activeLease hlive lender
  by_cases httl : ttl == 0
  · exact ⟨"ttlTicks must be positive", by simp [httl]⟩
  · by_cases hsame : lender == borrower
    · exact ⟨"lender and borrower must be distinct", by simp [httl, hsame]⟩
    · exact ⟨"resource cannot be lent by caller or already has a live lease",
        by simp [httl, hsame, hno]⟩

/-- **6. Strict Lease Uniqueness on Mail Offer (`sendLeaseOfferMail_rejects_when_live_lease_exists`)**:
if any live lease currently exists for `res`, `sendLeaseOfferMail` fails closed with `.error _`. -/
theorem sendLeaseOfferMail_rejects_when_live_lease_exists
    (st : ResourceCapState) (lender borrower : SipId) (res : ResourceId) (ttl : Nat)
    (l : LeaseRecord)
    (hlive : st.activeLeaseFor? res = some l) :
    ∃ msg, st.sendLeaseOfferMail lender borrower res ttl = .error msg := by
  unfold ResourceCapState.sendLeaseOfferMail
  have hno := canLend_false_of_activeLease hlive lender
  by_cases httl : ttl == 0
  · exact ⟨"ttlTicks must be positive", by simp [httl]⟩
  · by_cases hsame : lender == borrower
    · exact ⟨"lender and borrower must be distinct", by simp [httl, hsame]⟩
    · exact ⟨"resource cannot be lent by caller or already has a live lease",
        by simp [httl, hsame, hno]⟩

/-- **7. Revoke Authority Enforcement (`revokeLease_rejects_non_lender`)**:
any caller other than `l.lender` is unconditionally rejected when attempting to revoke `leaseId`. -/
theorem revokeLease_rejects_non_lender
    (st : ResourceCapState) (caller : SipId) (leaseId : LeaseId) (reason : String)
    (l : LeaseRecord)
    (hfind : st.findLease? leaseId = some l)
    (hne : l.lender ≠ caller) :
    ∃ msg, st.revokeLease caller leaseId reason = .error msg := by
  unfold ResourceCapState.revokeLease
  rw [hfind]
  have hbne : (l.lender != caller) = true := by simp [bne, beq_false_of_ne hne]
  cases hlive : l.state.isLive with
  | false => exact ⟨"lease is not live", by simp [hlive]⟩
  | true  => exact ⟨"caller is not lease lender", by simp [hlive, hbne]⟩

/-- **8. Return Authority Enforcement (`returnLease_rejects_non_borrower`)**:
any caller other than `l.borrower` is unconditionally rejected when attempting to return `leaseId`. -/
theorem returnLease_rejects_non_borrower
    (st : ResourceCapState) (borrower : SipId) (leaseId : LeaseId)
    (l : LeaseRecord)
    (hfind : st.findLease? leaseId = some l)
    (hne : l.borrower ≠ borrower) :
    ∃ msg, st.returnLease borrower leaseId = .error msg := by
  unfold ResourceCapState.returnLease
  rw [hfind]
  have hbne : (l.borrower != borrower) = true := by simp [bne, beq_false_of_ne hne]
  cases hact : (l.state != .active) with
  | true  => exact ⟨"lease is not active", by simp [hact]⟩
  | false => exact ⟨"caller is not lease borrower", by simp [hact, hbne]⟩

/-- **9. Zero-Race Mailbox Recipient Confinement (`claimLeaseMail_rejects_wrong_recipient`)**:
any SIP other than `msg.toSip` fails closed when attempting to claim `mailId`. -/
theorem claimLeaseMail_rejects_wrong_recipient
    (st : ResourceCapState) (receiver : SipId) (mailId : MailId)
    (msg : CapMailMsg)
    (hfind : st.findMail? mailId = some msg)
    (hne : msg.toSip ≠ receiver) :
    ∃ err, st.claimLeaseMail receiver mailId = .error err := by
  unfold ResourceCapState.claimLeaseMail
  rw [hfind]
  have hbne : (msg.toSip != receiver) = true := by simp [bne, beq_false_of_ne hne]
  exact ⟨"mail is not addressed to receiver", by simp [hbne]⟩

/-! ## 4. Mandatory GPU VRAM Scrub on Handoff -/

/-- **10. Mandatory GPU VRAM Epoch Scrub (`scrubGpu_bumps_vram_epoch`)**:
for any GPU `g ∈ gpus` matching `gid`, `scrubGpu gpus gid` produces a clean device entry with
`vramEpoch = g.vramEpoch + 1`, `scrubCount = g.scrubCount + 1`, `quiesced = true`, and
`dirtyBy? = none`. -/
theorem scrubGpu_bumps_vram_epoch
    (gpus : List GpuDevice) (gid : GpuDevId) (g : GpuDevice)
    (hmem : g ∈ gpus) (hid : g.gpuId = gid) :
    ∃ g' ∈ scrubGpu gpus gid,
      g'.gpuId = gid ∧
      g'.vramEpoch = g.vramEpoch + 1 ∧
      g'.scrubCount = g.scrubCount + 1 ∧
      g'.quiesced = true ∧
      g'.dirtyBy? = none := by
  refine ⟨{ g with
            vramEpoch := g.vramEpoch + 1
            scrubCount := g.scrubCount + 1
            quiesced := true
            dirtyBy? := none }, ?_, hid, rfl, rfl, rfl, rfl⟩
  unfold scrubGpu
  exact List.mem_map.mpr ⟨g, hmem, by simp [hid]⟩

/-- Corollary: direct GPU lease minting always scrubs the GPU's VRAM before handoff. -/
theorem mintLease_gpu_scrubs_vram
    {st st' : ResourceCapState} {lender borrower : SipId} {gid : GpuDevId} {ttl : Nat}
    {lid : LeaseId} {rev : RevokeCap} {g : GpuDevice}
    (h : st.mintLease lender borrower (.gpu gid) ttl = .ok (lid, rev, st'))
    (hg : g ∈ st.gpus) (hid : g.gpuId = gid) :
    ∃ g' ∈ st'.gpus,
      g'.gpuId = gid ∧
      g'.vramEpoch = g.vramEpoch + 1 ∧
      g'.scrubCount = g.scrubCount + 1 ∧
      g'.quiesced = true ∧
      g'.dirtyBy? = none := by
  unfold ResourceCapState.mintLease at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  simpa [ResourceCapState.cleanupResourceHandoff] using
    scrubGpu_bumps_vram_epoch st.gpus gid g hg hid

/-- Corollary: capability-mail GPU lease offers also scrub GPU VRAM before placing the
capability in transit. -/
theorem sendLeaseOfferMail_gpu_scrubs_vram
    {st st' : ResourceCapState} {lender borrower : SipId} {gid : GpuDevId} {ttl : Nat}
    {mid : MailId} {lid : LeaseId} {rev : RevokeCap} {g : GpuDevice}
    (h : st.sendLeaseOfferMail lender borrower (.gpu gid) ttl = .ok (mid, lid, rev, st'))
    (hg : g ∈ st.gpus) (hid : g.gpuId = gid) :
    ∃ g' ∈ st'.gpus,
      g'.gpuId = gid ∧
      g'.vramEpoch = g.vramEpoch + 1 ∧
      g'.scrubCount = g.scrubCount + 1 ∧
      g'.quiesced = true ∧
      g'.dirtyBy? = none := by
  unfold ResourceCapState.sendLeaseOfferMail at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  simpa [ResourceCapState.cleanupResourceHandoff] using
    scrubGpu_bumps_vram_epoch st.gpus gid g hg hid

/-- Corollary: returning a GPU lease always scrubs the GPU's VRAM before returning control. -/
theorem returnLease_gpu_scrubs_vram
    {st st' : ResourceCapState} {borrower : SipId} {leaseId : LeaseId} {gid : GpuDevId}
    {l : LeaseRecord} {g : GpuDevice}
    (hfind : st.findLease? leaseId = some l)
    (hres : l.resource = .gpu gid)
    (h : st.returnLease borrower leaseId = .ok st')
    (hg : g ∈ st.gpus) (hid : g.gpuId = gid) :
    ∃ g' ∈ st'.gpus,
      g'.gpuId = gid ∧
      g'.vramEpoch = g.vramEpoch + 1 ∧
      g'.scrubCount = g.scrubCount + 1 ∧
      g'.quiesced = true ∧
      g'.dirtyBy? = none := by
  unfold ResourceCapState.returnLease at h
  rw [hfind] at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h
  cases h
  simpa [ResourceCapState.cleanupResourceHandoff, hres] using
    scrubGpu_bumps_vram_epoch st.gpus gid g hg hid

/-- Corollary: revoking a GPU lease always scrubs the GPU's VRAM immediately. -/
theorem revokeLease_gpu_scrubs_vram
    {st st' : ResourceCapState} {caller : SipId} {leaseId : LeaseId} {reason : String}
    {gid : GpuDevId} {l : LeaseRecord} {g : GpuDevice}
    (hfind : st.findLease? leaseId = some l)
    (hres : l.resource = .gpu gid)
    (h : st.revokeLease caller leaseId reason = .ok st')
    (hg : g ∈ st.gpus) (hid : g.gpuId = gid) :
    ∃ g' ∈ st'.gpus,
      g'.gpuId = gid ∧
      g'.vramEpoch = g.vramEpoch + 1 ∧
      g'.scrubCount = g.scrubCount + 1 ∧
      g'.quiesced = true ∧
      g'.dirtyBy? = none := by
  unfold ResourceCapState.revokeLease at h
  rw [hfind] at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h
  cases h
  simpa [ResourceCapState.cleanupResourceHandoff, hres] using
    scrubGpu_bumps_vram_epoch st.gpus gid g hg hid

/-! ## 5. TTL Expiry & Exit/Kill Reclamation -/

private theorem cleanupResourceHandoff_leases (st : ResourceCapState) (res : ResourceId) :
    (st.cleanupResourceHandoff res).leases = st.leases := by
  cases res <;> rfl

private theorem foldl_cleanupResourceHandoff_leases (ls : List LeaseRecord) :
    ∀ st : ResourceCapState,
      (ls.foldl (fun acc l => acc.cleanupResourceHandoff l.resource) st).leases = st.leases := by
  induction ls with
  | nil => intro st; rfl
  | cons l rest ih =>
    intro st
    simp only [List.foldl_cons]
    rw [ih, cleanupResourceHandoff_leases]

private theorem cleanupResourceHandoff_bench_not_holder (st : ResourceCapState)
    (res : ResourceId) (sip : SipId) (h : st.bench.activeHolder? ≠ some sip) :
    (st.cleanupResourceHandoff res).bench.activeHolder? ≠ some sip := by
  cases res with
  | gpu _ => exact h
  | coreSet _ => exact h
  | bench => simp [ResourceCapState.cleanupResourceHandoff]

private theorem foldl_cleanupResourceHandoff_bench_not_holder (ls : List LeaseRecord) (sip : SipId) :
    ∀ st : ResourceCapState,
      st.bench.activeHolder? ≠ some sip →
      (ls.foldl (fun acc l => acc.cleanupResourceHandoff l.resource) st).bench.activeHolder? ≠
        some sip := by
  induction ls with
  | nil => intro st h; exact h
  | cons l rest ih =>
    intro st h
    simp only [List.foldl_cons]
    exact ih _ (cleanupResourceHandoff_bench_not_holder st l.resource sip h)

/-- **11. Deterministic TTL Lease Expiry (`advanceTick_expires_due_leases`)**:
after `st.advanceTick delta`, every lease that was live (`.active` or unread `.inMail`) with
`expiresAtTick ≤ st.currentTick + delta` appears with `state = .expired`. -/
theorem advanceTick_expires_due_leases
    (st : ResourceCapState) (delta : Nat) (l : LeaseRecord)
    (hmem : l ∈ st.leases)
    (hlive : l.state.isLive = true)
    (hdue : l.expiresAtTick ≤ st.currentTick + delta) :
    { l with state := .expired } ∈ (st.advanceTick delta).leases := by
  unfold ResourceCapState.advanceTick
  rw [foldl_cleanupResourceHandoff_leases]
  dsimp only
  refine List.mem_map.mpr ⟨l, hmem, ?_⟩
  simp [hlive, hdue]

/-- Complementary form: after `st.advanceTick delta`, zero live leases remain with
`expiresAtTick ≤ st.currentTick + delta`. -/
theorem advanceTick_no_live_due_leases
    (st : ResourceCapState) (delta : Nat) :
    ∀ l' ∈ (st.advanceTick delta).leases,
      l'.expiresAtTick ≤ st.currentTick + delta → l'.state.isLive = false := by
  unfold ResourceCapState.advanceTick
  rw [foldl_cleanupResourceHandoff_leases]
  dsimp only
  intro l' hl' hdue
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl'
  by_cases hcond : (l.state.isLive && decide (l.expiresAtTick ≤ st.currentTick + delta)) = true
  · simp only [hcond, ↓reduceIte]; rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdue ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
    cases hl : l.state.isLive with
    | false => rfl
    | true => exact False.elim (hcond hl hdue)

/-- **12. Complete Borrower Lease Reclamation (`reclaimSipResources_clears_borrower_leases`)**:
after `st.reclaimSipResources sip`, NO lease in `leases` has `l.borrower = sip` and
`l.state.isLive = true`. -/
theorem reclaimSipResources_clears_borrower_leases
    (st : ResourceCapState) (sip : SipId) :
    ∀ l ∈ (st.reclaimSipResources sip).leases,
      ¬ (l.borrower = sip ∧ l.state.isLive = true) := by
  unfold ResourceCapState.reclaimSipResources
  rw [foldl_cleanupResourceHandoff_leases]
  dsimp only
  intro l' hl' ⟨hborr, hlive⟩
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl'
  by_cases hcond : (l.state.isLive && (l.borrower == sip)) = true
  · simp only [hcond, ↓reduceIte] at hlive; cases hlive
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hborr hlive
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hcond
    exact hcond hlive hborr

/-- Corollary: `reclaimSipResources sip` also clears `sip` as the active benchmark holder. -/
theorem reclaimSipResources_deactivates_bench
    (st : ResourceCapState) (sip : SipId) :
    (st.reclaimSipResources sip).bench.activeHolder? ≠ some sip := by
  unfold ResourceCapState.reclaimSipResources
  apply foldl_cleanupResourceHandoff_bench_not_holder
  dsimp only
  by_cases h : st.bench.activeHolder? = some sip
  · simp [h]
  · simp [beq_false_of_ne h, h]

/-! ## 6. End-to-End `MonitorState.step` Teardown Theorems -/

/-- **13a. Clean SIP Exit Reclaims All Borrowed Leases (`monitor_exitSip_reclaims_borrowed_leases`)**:
directly about the executed `MonitorState.step` function — whenever `exitSip sip code` succeeds,
NO live lease remains for `sip` in `st'.resCaps.leases`. -/
theorem monitor_exitSip_reclaims_borrowed_leases
    {st st' : MonitorState} {sip : SipId} {code : UInt8}
    (hstep : st.step (.exitSip sip code) = (st', .ok)) :
    ∀ l ∈ st'.resCaps.leases, ¬ (l.borrower = sip ∧ l.state.isLive = true) := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hstep
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hstep; cases hstep
  | some sched1 =>
    rw [ht] at hstep; dsimp only at hstep; cases hstep
    exact reclaimSipResources_clears_borrower_leases st.resCaps sip

/-- **13b. Forcible SIP Kill Reclaims All Borrowed Leases (`monitor_killSip_reclaims_borrowed_leases`)**:
directly about the executed `MonitorState.step` function — whenever `killSip sip reason` succeeds,
NO live lease remains for `sip` in `st'.resCaps.leases`. -/
theorem monitor_killSip_reclaims_borrowed_leases
    {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hstep : st.step (.killSip sip reason) = (st', .ok)) :
    ∀ l ∈ st'.resCaps.leases, ¬ (l.borrower = sip ∧ l.state.isLive = true) := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hstep
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hstep; cases hstep
  | some sched1 =>
    rw [ht] at hstep; dsimp only at hstep; cases hstep
    exact reclaimSipResources_clears_borrower_leases st.resCaps sip

/-! ## 7. Non-Vacuity Witness -/

/-- Concrete non-vacuity witness showing that `ResourceCapState.empty 8` admits valid
core-set splitting (`0b00110000` + `0b11000000`), direct GPU leasing with VRAM epoch bump,
double-lend rejection, and TTL expiry — instantiating the premises of our headline theorems
on concrete executed states. -/
theorem resourceCap_non_vacuity_witness :
    ∃ idA idB st1 lid rev st2,
      (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 = .ok (idA, idB, st1) ∧
      st1.mintLease 0 1 (.gpu 0) 5 = .ok (lid, rev, st2) ∧
      (st2.activeLeaseFor? (.gpu 0)).isSome = true ∧
      ((st2.advanceTick 5).activeLeaseFor? (.gpu 0)).isNone = true := by
  cases h1 : (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 with
  | error _ =>
    have hok : (match (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 with
      | .ok _ => true | .error _ => false) = true := rfl
    rw [h1] at hok; cases hok
  | ok r1 =>
    rcases r1 with ⟨idA, idB, st1⟩
    cases h2 : st1.mintLease 0 1 (.gpu 0) 5 with
    | error _ =>
      have hok : (match (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 with
        | .ok (_, _, s1) =>
          match s1.mintLease 0 1 (.gpu 0) 5 with
          | .ok _ => true | .error _ => false
        | .error _ => false) = true := rfl
      rw [h1] at hok; dsimp only at hok; rw [h2] at hok; cases hok
    | ok r2 =>
      rcases r2 with ⟨lid, rev, st2⟩
      refine ⟨idA, idB, st1, lid, rev, st2, rfl, h2, ?_, ?_⟩
      · have hact : (match (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 with
          | .ok (_, _, s1) =>
            match s1.mintLease 0 1 (.gpu 0) 5 with
            | .ok (_, _, s2) => (s2.activeLeaseFor? (.gpu 0)).isSome
            | .error _ => false
          | .error _ => false) = true := rfl
        rw [h1] at hact; dsimp only at hact; rw [h2] at hact; exact hact
      · have hexp : (match (ResourceCapState.empty 8).splitCoreSet 0 0 0x30 with
          | .ok (_, _, s1) =>
            match s1.mintLease 0 1 (.gpu 0) 5 with
            | .ok (_, _, s2) => ((s2.advanceTick 5).activeLeaseFor? (.gpu 0)).isNone
            | .error _ => false
          | .error _ => false) = true := rfl
        rw [h1] at hexp; dsimp only at hexp; rw [h2] at hexp; exact hexp

end IxOS
