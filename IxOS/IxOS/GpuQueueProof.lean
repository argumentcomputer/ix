import IxOS.GpuQueue

/-!
# Machine-Checked GPU Command Queue, Isolation & Fence Safety Proofs (`IxOS.GpuQueueProof`)

Proves all safety, isolation, quota-conservation, pin-accounting, attenuation, and monotonic
timeline-fence invariants **directly about the executed `GpuQueueState.step` function**, using
exclusively Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`, zero `partial`, zero `unsafe`):

1. **`init_wellFormed`**: Concrete non-vacuity witness — `(GpuQueueState.init q).WellFormed`
   holds for every `q : Nat`.
2. **`step_preserves_wellFormed`**: Every request (`allocBuf`, `freeBuf`, `createProg`,
   `submitBatch`, `retireFence`, `mintSubCtx`, `revokeCtx`) preserves `GpuQueueState.WellFormed`.
3. **`cross_ctx_buf_isolation`**: If a buffer is owned by another context (`buf.owner ≠ ctx`),
   both `freeBuf ctx bufId` and single-command `submitBatch ctx [.fillBuf bufId ...]` fail
   closed with `.rejected` and zero state change.
4. **`inflight_buf_free_rejected`**: If a buffer is pinned by any in-flight command batch
   (`0 < buf.pinnedCount`), `freeBuf ctx bufId` fails closed with `.rejected` and zero state
   change (zero GPU VRAM use-after-free).
5. **`subctx_monotonic_attenuation`**: Whenever `mintSubCtx parent q f` succeeds with
   `.okCtx cid`, `child.quotaBytes ≤ parent.quotaBytes` and
   `flagsSubset child.flags parent.flags = true`.
6. **`timeline_fence_monotonic`**: For every state `st` and every request `req`,
   `st.timelineSeq ≤ (st.step req).1.timelineSeq`.
7. **`revokeCtx_reclaims_unpinned`**: Whenever `revokeCtx ctx` succeeds, no unpinned buffer
   owned by `ctx` remains in `st'.bufs`, and if `ctx` had no in-flight pinned buffers then
   `ctx` is marked inactive with `usedBytes = 0`.
-/

set_option autoImplicit false

namespace IxOS.GpuQueue

/-! ## 1. Bitwise Flag Attenuation Lemmas -/

/-- `flagsSubset sub sup = true` iff every bit set in `sub` is also set in `sup`. -/
theorem flagsSubset_iff_testBit (sub sup : Nat) :
    flagsSubset sub sup = true ↔ ∀ i, sub.testBit i = true → sup.testBit i = true := by
  unfold flagsSubset
  simp only [beq_iff_eq]
  constructor
  · intro h i hsub
    have hbit : (sub &&& sup).testBit i = sub.testBit i := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, hsub, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hs : sub.testBit i with
    | false => rfl
    | true => simp [h i hs]

theorem flagsSubset_refl (f : Nat) : flagsSubset f f = true :=
  (flagsSubset_iff_testBit f f).mpr (fun _ h => h)

theorem flagsSubset_trans {a b c : Nat}
    (hab : flagsSubset a b = true) (hbc : flagsSubset b c = true) :
    flagsSubset a c = true := by
  rw [flagsSubset_iff_testBit] at hab hbc ⊢
  intro i ha
  exact hbc i (hab i ha)

/-! ## 2. Lookup, `Nodup`, Quota-Conservation & Pin-Accounting Helpers -/

private theorem find?_id_mem_eq {α : Type} (f : α → Nat) {xs : List α} {k : Nat} {x : α}
    (h : xs.find? (fun y => f y == k) = some x) : x ∈ xs ∧ f x = k := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    simp only [List.find?_cons] at h
    cases ha : (f a == k) with
    | true =>
      rw [ha] at h
      cases h
      exact ⟨List.mem_cons_self, eq_of_beq ha⟩
    | false =>
      rw [ha] at h
      have hrec := ih h
      exact ⟨List.mem_cons_of_mem a hrec.1, hrec.2⟩

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) (xs : List α)
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      simp only [List.mem_map, List.mem_filter] at hmem
      obtain ⟨y, ⟨hy, _⟩, hfy⟩ := hmem
      exact h.1 (List.mem_map.mpr ⟨y, hy, hfy⟩)

private theorem nodup_map_eq_of_mem {α β : Type} (f : α → β) {xs : List α} {x y : α}
    (hnd : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (heq : f x = f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hx with
    | head =>
      cases hy with
      | head => rfl
      | tail _ hy' =>
        exfalso
        exact hnd.1 (List.mem_map.mpr ⟨y, hy', heq.symm⟩)
    | tail _ hx' =>
      cases hy with
      | head =>
        exfalso
        exact hnd.1 (List.mem_map.mpr ⟨x, hx', heq⟩)
      | tail _ hy' =>
        exact ih hnd.2 hx' hy'

private theorem find?_eq_some_of_mem_nodup {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hnd : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    cases hx with
    | head => simp
    | tail _ hx' =>
      have hne : (f a == f x) = false := by
        cases heq : (f a == f x) with
        | false => rfl
        | true =>
          exfalso
          have hfx : f a = f x := eq_of_beq heq
          exact hnd.1 (List.mem_map.mpr ⟨x, hx', hfx.symm⟩)
      rw [hne]
      exact ih hnd.2 hx'

private theorem updateCtx_map_id {ctxs : List GpuCtx} {cid : GpuCtxId} {f : GpuCtx → GpuCtx}
    (hid : ∀ c, (f c).id = c.id) :
    (updateCtx ctxs cid f).map (·.id) = ctxs.map (·.id) := by
  induction ctxs with
  | nil => rfl
  | cons c cs ih =>
    unfold updateCtx at ih ⊢
    simp only [List.map_cons, ih]
    congr 1
    split
    · exact hid c
    · rfl

private theorem updateCtx_find? {ctxs : List GpuCtx} {cid x : GpuCtxId} {f : GpuCtx → GpuCtx}
    (hid : ∀ c, (f c).id = c.id) :
    (updateCtx ctxs cid f).find? (fun c => c.id == x) =
      (ctxs.find? (fun c => c.id == x)).map (fun c => if c.id == cid then f c else c) := by
  induction ctxs with
  | nil => rfl
  | cons c cs ih =>
    unfold updateCtx at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    have hgid : (if c.id == cid then f c else c).id = c.id := by
      split
      · exact hid c
      · rfl
    rw [hgid]
    cases (c.id == x) with
    | true => rfl
    | false => exact ih

private theorem updateFenceState_map_id (fs : List TimelineFence) (fid : GpuFenceId)
    (ns : FenceState) :
    (updateFenceState fs fid ns).map (·.id) = fs.map (·.id) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    unfold updateFenceState at ih ⊢
    simp only [List.map_cons, ih]
    congr 1
    split <;> rfl

private theorem pinBufs_map_id (bufs : List GpuBuf) (ids : List GpuBufId) :
    (pinBufs bufs ids).map (·.id) = bufs.map (·.id) := by
  induction bufs with
  | nil => rfl
  | cons b rest ih =>
    unfold pinBufs at ih ⊢
    simp [ih]

private theorem unpinBufs_map_id (bufs : List GpuBuf) (ids : List GpuBufId) :
    (unpinBufs bufs ids).map (·.id) = bufs.map (·.id) := by
  induction bufs with
  | nil => rfl
  | cons b rest ih =>
    unfold unpinBufs at ih ⊢
    simp [ih]

private theorem foldl_sizeBytes_shift (bs : List GpuBuf) (init : Nat) :
    bs.foldl (fun acc b => acc + b.sizeBytes) init =
      init + bs.foldl (fun acc b => acc + b.sizeBytes) 0 := by
  induction bs generalizing init with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + b.sizeBytes), ih (0 + b.sizeBytes)]
    omega

private theorem ctxUsedBytes_cons (b : GpuBuf) (bs : List GpuBuf) (cid : GpuCtxId) :
    ctxUsedBytes (b :: bs) cid =
      (if b.owner == cid then b.sizeBytes else 0) + ctxUsedBytes bs cid := by
  unfold ctxUsedBytes
  simp only [List.filter_cons]
  cases h : (b.owner == cid) with
  | false => simp
  | true =>
    simp only [↓reduceIte, List.foldl_cons]
    rw [foldl_sizeBytes_shift]
    omega

private theorem ctxUsedBytes_filter_le (bs : List GpuBuf) (p : GpuBuf → Bool) (cid : GpuCtxId) :
    ctxUsedBytes (bs.filter p) cid ≤ ctxUsedBytes bs cid := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    simp only [List.filter_cons]
    cases p b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ctxUsedBytes_cons]
      omega
    | true =>
      simp only [↓reduceIte]
      rw [ctxUsedBytes_cons, ctxUsedBytes_cons]
      omega

private theorem ctxUsedBytes_map_eq {bs : List GpuBuf} {f : GpuBuf → GpuBuf} {cid : GpuCtxId}
    (ho : ∀ b, (f b).owner = b.owner) (hs : ∀ b, (f b).sizeBytes = b.sizeBytes) :
    ctxUsedBytes (bs.map f) cid = ctxUsedBytes bs cid := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons]
    rw [ctxUsedBytes_cons, ctxUsedBytes_cons, ho b, hs b, ih]

private theorem ctxUsedBytes_zero_of_forall_ne (bs : List GpuBuf) (cid : GpuCtxId)
    (hne : ∀ b ∈ bs, b.owner ≠ cid) :
    ctxUsedBytes bs cid = 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [ctxUsedBytes_cons]
    have hb : b.owner ≠ cid := hne b List.mem_cons_self
    have hbeq : (b.owner == cid) = false := beq_false_of_ne hb
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun x hx => hne x (List.mem_cons_of_mem b hx))

private theorem filter_id_ne_eq_self (bs : List GpuBuf) (bid : GpuBufId)
    (hnot : bid ∉ bs.map (·.id)) :
    bs.filter (fun x => x.id != bid) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.filter_cons]
    have hne : (x.id != bid) = true := by
      simp [bne, beq_false_of_ne (Ne.symm hnot.1)]
    simp only [hne, ↓reduceIte, ih hnot.2]

private theorem ctxUsedBytes_filter_ne_id (bs : List GpuBuf) (bid : GpuBufId) (b : GpuBuf)
    (cid : GpuCtxId) (hnd : (bs.map (·.id)).Nodup) (hmem : b ∈ bs) (hid : b.id = bid) :
    ctxUsedBytes (bs.filter (fun x => x.id != bid)) cid +
      (if b.owner == cid then b.sizeBytes else 0) = ctxUsedBytes bs cid := by
  induction bs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hmem with
    | head =>
      have hfalse : (b.id != bid) = false := by simp [bne, hid]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [filter_id_ne_eq_self xs bid (hid ▸ hnd.1), ctxUsedBytes_cons]
      omega
    | tail _ hmem' =>
      have hxne : x.id ≠ bid := by
        intro hEq
        exact hnd.1 (List.mem_map.mpr ⟨b, hmem', hid.trans hEq.symm⟩)
      have htrue : (x.id != bid) = true := by simp [bne, beq_false_of_ne hxne]
      simp only [htrue, ↓reduceIte]
      rw [ctxUsedBytes_cons, ctxUsedBytes_cons]
      have hrec := ih hnd.2 hmem'
      omega

private theorem ctxUsedBytes_filter_revoke_other (bs : List GpuBuf) (ctx cid : GpuCtxId)
    (hne : ctx ≠ cid) :
    ctxUsedBytes (bs.filter (fun b => !(b.owner == ctx && b.pinnedCount == 0))) cid =
      ctxUsedBytes bs cid := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.filter_cons]
    cases hpred : (b.owner == ctx && b.pinnedCount == 0) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, ctxUsedBytes_cons, ih]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ctxUsedBytes_cons, ih]
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hbo : (b.owner == cid) = false := beq_false_of_ne (hpred.1 ▸ hne)
      simp [hbo]

private theorem countBufId_zero_of_not_mem (bid : GpuBufId) (ids : List GpuBufId)
    (hnot : bid ∉ ids) :
    countBufId bid ids = 0 := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hnot
    unfold countBufId
    have hne : (x == bid) = false := beq_false_of_ne (Ne.symm hnot.1)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih hnot.2

private theorem pendingPinCount_zero_of_lt (fs : List TimelineFence) (bid : GpuBufId)
    (hlt : ∀ f ∈ fs, ∀ x ∈ f.pinnedBufs, x < bid) :
    pendingPinCount fs bid = 0 := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    unfold pendingPinCount
    have hnot : bid ∉ f.pinnedBufs := by
      intro hmem
      exact Nat.lt_irrefl bid (hlt f List.mem_cons_self bid hmem)
    have hc : countBufId bid f.pinnedBufs = 0 := countBufId_zero_of_not_mem bid f.pinnedBufs hnot
    have hrest : pendingPinCount rest bid = 0 :=
      ih (fun g hg => hlt g (List.mem_cons_of_mem f hg))
    simp [hc, hrest]

private theorem updateFenceState_eq_self (fs : List TimelineFence) (fid : GpuFenceId)
    (ns : FenceState) (hnot : fid ∉ fs.map (·.id)) :
    updateFenceState fs fid ns = fs := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    unfold updateFenceState at ih ⊢
    simp only [List.map_cons]
    have hne : (x.id == fid) = false := beq_false_of_ne (Ne.symm hnot.1)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ih hnot.2]

private theorem pendingPinCount_retireFence (fs : List TimelineFence) (fid : GpuFenceId)
    (f : TimelineFence) (ns : FenceState) (bid : GpuBufId)
    (hnd : (fs.map (·.id)).Nodup)
    (hfind : fs.find? (fun x => x.id == fid) = some f)
    (hpend : f.state = .pending)
    (hns : ns ≠ .pending) :
    pendingPinCount fs bid =
      countBufId bid f.pinnedBufs + pendingPinCount (updateFenceState fs fid ns) bid := by
  induction fs with
  | nil => cases hfind
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons] at hfind
    cases hxeq : (x.id == fid) with
    | true =>
      rw [hxeq] at hfind
      cases hfind
      have hfid : f.id = fid := eq_of_beq hxeq
      unfold updateFenceState
      simp only [List.map_cons, hxeq, ↓reduceIte]
      have htail : updateFenceState xs fid ns = xs :=
        updateFenceState_eq_self xs fid ns (hfid ▸ hnd.1)
      change pendingPinCount (f :: xs) bid =
        countBufId bid f.pinnedBufs +
          pendingPinCount ({ f with state := ns } :: updateFenceState xs fid ns) bid
      rw [htail]
      unfold pendingPinCount
      have hnsb : (ns == .pending) = false := beq_false_of_ne hns
      simp [hpend, hnsb]
    | false =>
      rw [hxeq] at hfind
      unfold updateFenceState
      simp only [List.map_cons, hxeq, Bool.false_eq_true, ↓reduceIte]
      change pendingPinCount (x :: xs) bid =
        countBufId bid f.pinnedBufs +
          pendingPinCount (x :: updateFenceState xs fid ns) bid
      unfold pendingPinCount
      have hrec := ih hnd.2 hfind
      omega

private theorem validateBindingsAux_mem (st : GpuQueueState) (ctx : GpuCtxId) (rwMask : UInt32)
    (idx : Nat) (bindings : List GpuBufId)
    (hval : validateBindingsAux st ctx rwMask idx bindings = true) :
    ∀ bid ∈ bindings, ∃ b ∈ st.bufs, b.id = bid := by
  induction bindings generalizing idx with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    simp only [validateBindingsAux] at hval
    cases hf : st.findBuf? x with
    | none => rw [hf] at hval; cases hval
    | some b =>
      rw [hf] at hval
      simp only [Bool.and_eq_true] at hval
      intro bid hmem
      cases hmem with
      | head =>
        unfold GpuQueueState.findBuf? at hf
        have hfe := find?_id_mem_eq (fun u : GpuBuf => u.id) hf
        exact ⟨b, hfe.1, hfe.2⟩
      | tail _ hmem' =>
        exact ih (idx + 1) hval.2 bid hmem'

private theorem validateCmd_pinned_mem (st : GpuQueueState) (ctx : GpuCtxId) (cmd : GpuCmd)
    (hval : validateCmd st ctx cmd = true) :
    ∀ bid ∈ cmdPinnedBufs cmd, ∃ b ∈ st.bufs, b.id = bid := by
  cases cmd with
  | copyBuf src dst srcOff dstOff len =>
    simp only [validateCmd] at hval
    cases hsrc : st.findBuf? src with
    | none => rw [hsrc] at hval; cases hval
    | some s =>
      cases hdst : st.findBuf? dst with
      | none => rw [hsrc, hdst] at hval; cases hval
      | some d =>
        unfold GpuQueueState.findBuf? at hsrc hdst
        have hs := find?_id_mem_eq (fun u : GpuBuf => u.id) hsrc
        have hd := find?_id_mem_eq (fun u : GpuBuf => u.id) hdst
        intro bid hmem
        simp only [cmdPinnedBufs, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨s, hs.1, hs.2⟩
        · exact ⟨d, hd.1, hd.2⟩
  | fillBuf dst off len word32 =>
    simp only [validateCmd] at hval
    cases hdst : st.findBuf? dst with
    | none => rw [hdst] at hval; cases hval
    | some d =>
      unfold GpuQueueState.findBuf? at hdst
      have hd := find?_id_mem_eq (fun u : GpuBuf => u.id) hdst
      intro bid hmem
      simp only [cmdPinnedBufs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      exact ⟨d, hd.1, hd.2⟩
  | dispatch progId gridX bindings =>
    simp only [validateCmd] at hval
    cases hprog : st.findProg? progId with
    | none => rw [hprog] at hval; cases hval
    | some p =>
      rw [hprog] at hval
      simp only [Bool.and_eq_true] at hval
      exact validateBindingsAux_mem st ctx p.kernel.bindingRwMask 0 bindings hval.2
  | barrier =>
    intro _ hmem
    cases hmem

private theorem validateCmds_pinned_mem (st : GpuQueueState) (ctx : GpuCtxId) (cmds : List GpuCmd)
    (hval : cmds.all (validateCmd st ctx) = true) :
    ∀ bid ∈ batchPinnedBufs cmds, ∃ b ∈ st.bufs, b.id = bid := by
  intro bid hmem
  unfold batchPinnedBufs at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨cmd, hcmdMem, hbidMem⟩ := hmem
  rw [List.all_eq_true] at hval
  exact validateCmd_pinned_mem st ctx cmd (hval cmd hcmdMem) bid hbidMem

/-! ## 3. Required Theorems (Directly About `GpuQueueState.init` & `GpuQueueState.step`) -/

/-- **1. Non-Vacuity Witness (`init_wellFormed`)**:
`GpuQueueState.init q` satisfies `GpuQueueState.WellFormed` for every root quota `q : Nat`. -/
theorem init_wellFormed (q : Nat) : (GpuQueueState.init q).WellFormed :=
  { ctxsNodup      := by simp [GpuQueueState.init]
    ctxsIdLt       := by intro c hc; simp [GpuQueueState.init] at hc; subst hc; exact Nat.zero_lt_one
    bufsNodup      := by simp [GpuQueueState.init]
    bufsIdLt       := by intro b hb; simp [GpuQueueState.init] at hb
    bufOwnersLt    := by intro b hb; simp [GpuQueueState.init] at hb
    progsNodup     := by simp [GpuQueueState.init]
    progsIdLt      := by intro p hp; simp [GpuQueueState.init] at hp
    fencesNodup    := by simp [GpuQueueState.init]
    fencesIdLt     := by intro f hf; simp [GpuQueueState.init] at hf
    fencesPinnedLt := by intro f hf; simp [GpuQueueState.init] at hf
    ctxQuotaBound  := by intro c hc; simp [GpuQueueState.init] at hc; subst hc; exact Nat.zero_le q
    ctxQuotaExact  := by intro c hc; simp [GpuQueueState.init] at hc; subst hc; rfl
    progsValid     := by intro p hp; simp [GpuQueueState.init] at hp
    fencesSeqLe    := by intro f hf; simp [GpuQueueState.init] at hf
    bufPinsExact   := by intro b hb; simp [GpuQueueState.init] at hb }

/-- **2. Inductive Well-Formedness Preservation (`step_preserves_wellFormed`)**:
every `GpuQueueState.step` transition preserves all 15 structural invariants of
`GpuQueueState.WellFormed` (unique bounded IDs, exact per-context VRAM quota conservation,
statically validated kernels, timeline sequence upper bounds, and exact in-flight buffer pin
accounting). -/
theorem step_preserves_wellFormed (st : GpuQueueState) (req : GpuQueueReq)
    (hwf : st.WellFormed) : (st.step req).1.WellFormed := by
  cases req with
  | allocBuf ctx sizeBytes readOnly =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact hwf
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfl : hasAllocFlag c.flags with
        | false => simp [hwf]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hsz : (sizeBytes == 0) with
          | true => simp [hwf]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hq : ¬(c.usedBytes + sizeBytes ≤ c.quotaBytes)
            · simp [hq, hwf]
            · simp only [hq, ↓reduceIte]
              have hqle : c.usedBytes + sizeBytes ≤ c.quotaBytes := Classical.not_not.mp hq
              unfold GpuQueueState.findCtx? at hctx
              have hce := find?_id_mem_eq (fun u : GpuCtx => u.id) hctx
              have hcmem : c ∈ st.ctxs := hce.1
              have hcid : c.id = ctx := hce.2
              have hctxLt : ctx < st.nextCtxId := hcid ▸ hwf.ctxsIdLt c hcmem
              refine
                { ctxsNodup := by
                    dsimp only
                    rw [updateCtx_map_id]
                    · exact hwf.ctxsNodup
                    · intro _; rfl
                  ctxsIdLt := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    split
                    · exact hwf.ctxsIdLt y hy
                    · exact hwf.ctxsIdLt y hy
                  bufsNodup := by
                    dsimp only
                    simp only [List.map_cons, List.nodup_cons]
                    refine ⟨?_, hwf.bufsNodup⟩
                    intro hmem
                    rw [List.mem_map] at hmem
                    obtain ⟨b, hb, hbid⟩ := hmem
                    exact Nat.ne_of_lt (hwf.bufsIdLt b hb) hbid
                  bufsIdLt := by
                    intro b hb
                    cases hb with
                    | head => exact Nat.lt_succ_self _
                    | tail _ hb' => exact Nat.lt_succ_of_lt (hwf.bufsIdLt b hb')
                  bufOwnersLt := by
                    intro b hb
                    cases hb with
                    | head => exact hctxLt
                    | tail _ hb' => exact hwf.bufOwnersLt b hb'
                  progsNodup := hwf.progsNodup
                  progsIdLt := hwf.progsIdLt
                  fencesNodup := hwf.fencesNodup
                  fencesIdLt := hwf.fencesIdLt
                  fencesPinnedLt := by
                    intro f hf bid hbid
                    exact Nat.lt_succ_of_lt (hwf.fencesPinnedLt f hf bid hbid)
                  ctxQuotaBound := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    split
                    · rename_i hyeq
                      have hyid : y.id = ctx := eq_of_beq hyeq
                      have hyc : y = c :=
                        nodup_map_eq_of_mem (·.id) hwf.ctxsNodup hy hcmem (hyid.trans hcid.symm)
                      subst hyc
                      exact hqle
                    · exact hwf.ctxQuotaBound y hy
                  ctxQuotaExact := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    split
                    · rename_i hyeq
                      have hyid : y.id = ctx := eq_of_beq hyeq
                      rw [ctxUsedBytes_cons]
                      have hown : (ctx == y.id) = true := beq_iff_eq.mpr hyid.symm
                      simp only [hown, ↓reduceIte]
                      have hex := hwf.ctxQuotaExact y hy
                      omega
                    · rename_i hyne
                      rw [ctxUsedBytes_cons]
                      have hyne' : ctx ≠ y.id := by
                        intro hEq
                        exact hyne (beq_iff_eq.mpr hEq.symm)
                      have hown : (ctx == y.id) = false := beq_false_of_ne hyne'
                      simp only [hown, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact hwf.ctxQuotaExact y hy
                  progsValid := hwf.progsValid
                  fencesSeqLe := hwf.fencesSeqLe
                  bufPinsExact := by
                    intro b hb
                    cases hb with
                    | head =>
                      symm
                      exact pendingPinCount_zero_of_lt st.fences st.nextBufId hwf.fencesPinnedLt
                    | tail _ hb' =>
                      exact hwf.bufPinsExact b hb' }

  | freeBuf ctx bufId =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact hwf
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hbuf : st.findBuf? bufId with
        | none => exact hwf
        | some b =>
          dsimp only
          cases hown : (b.owner != ctx) with
          | true => simp [hwf]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hpin : (b.pinnedCount != 0) with
            | true => simp [hwf]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold GpuQueueState.findBuf? at hbuf
              have hbe := find?_id_mem_eq (fun u : GpuBuf => u.id) hbuf
              have hbmem : b ∈ st.bufs := hbe.1
              have hbid : b.id = bufId := hbe.2
              have hbown : b.owner = ctx := by
                cases heq : (b.owner == ctx) with
                | true => exact eq_of_beq heq
                | false => simp [bne, heq] at hown
              refine
                { ctxsNodup := by
                    dsimp only
                    rw [updateCtx_map_id]
                    · exact hwf.ctxsNodup
                    · intro _; rfl
                  ctxsIdLt := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    split
                    · exact hwf.ctxsIdLt y hy
                    · exact hwf.ctxsIdLt y hy
                  bufsNodup := nodup_map_filter (·.id) _ st.bufs hwf.bufsNodup
                  bufsIdLt := by
                    intro x hx
                    rw [List.mem_filter] at hx
                    exact hwf.bufsIdLt x hx.1
                  bufOwnersLt := by
                    intro x hx
                    rw [List.mem_filter] at hx
                    exact hwf.bufOwnersLt x hx.1
                  progsNodup := hwf.progsNodup
                  progsIdLt := hwf.progsIdLt
                  fencesNodup := hwf.fencesNodup
                  fencesIdLt := hwf.fencesIdLt
                  fencesPinnedLt := hwf.fencesPinnedLt
                  ctxQuotaBound := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    split
                    · have hle := hwf.ctxQuotaBound y hy
                      dsimp only
                      omega
                    · exact hwf.ctxQuotaBound y hy
                  ctxQuotaExact := by
                    intro x hx
                    unfold updateCtx at hx
                    rw [List.mem_map] at hx
                    obtain ⟨y, hy, rfl⟩ := hx
                    have hsum := ctxUsedBytes_filter_ne_id st.bufs bufId b y.id
                      hwf.bufsNodup hbmem hbid
                    have hex := hwf.ctxQuotaExact y hy
                    split
                    · rename_i hyeq
                      have hyid : y.id = ctx := eq_of_beq hyeq
                      have hbo : (b.owner == y.id) = true := beq_iff_eq.mpr (hbown.trans hyid.symm)
                      simp only [hbo, ↓reduceIte] at hsum
                      dsimp only
                      omega
                    · rename_i hyne
                      have hbo : (b.owner == y.id) = false := by
                        apply beq_false_of_ne
                        intro hEq
                        exact hyne (beq_iff_eq.mpr (hEq.symm.trans hbown))
                      simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hsum
                      dsimp only
                      omega
                  progsValid := hwf.progsValid
                  fencesSeqLe := hwf.fencesSeqLe
                  bufPinsExact := by
                    intro x hx
                    rw [List.mem_filter] at hx
                    exact hwf.bufPinsExact x hx.1 }

  | createProg ctx kernel =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact hwf
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hvk : IxOS.GpuIR.validateKernel kernel with
        | false => simp [hwf]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine
            { ctxsNodup := hwf.ctxsNodup
              ctxsIdLt := hwf.ctxsIdLt
              bufsNodup := hwf.bufsNodup
              bufsIdLt := hwf.bufsIdLt
              bufOwnersLt := hwf.bufOwnersLt
              progsNodup := by
                dsimp only
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hwf.progsNodup⟩
                intro hmem
                rw [List.mem_map] at hmem
                obtain ⟨p, hp, hpid⟩ := hmem
                exact Nat.ne_of_lt (hwf.progsIdLt p hp) hpid
              progsIdLt := by
                intro p hp
                cases hp with
                | head => exact Nat.lt_succ_self _
                | tail _ hp' => exact Nat.lt_succ_of_lt (hwf.progsIdLt p hp')
              fencesNodup := hwf.fencesNodup
              fencesIdLt := hwf.fencesIdLt
              fencesPinnedLt := hwf.fencesPinnedLt
              ctxQuotaBound := hwf.ctxQuotaBound
              ctxQuotaExact := hwf.ctxQuotaExact
              progsValid := by
                intro p hp
                cases hp with
                | head => exact hvk
                | tail _ hp' => exact hwf.progsValid p hp'
              fencesSeqLe := hwf.fencesSeqLe
              bufPinsExact := hwf.bufPinsExact }

  | submitBatch ctx cmds =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact hwf
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcmp : hasComputeFlag c.flags with
        | false => simp [hwf]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hemp : cmds.isEmpty with
          | true => simp [hwf]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hcmdsOk : cmds.all (validateCmd st ctx) with
            | false => simp [hwf]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine
                { ctxsNodup := hwf.ctxsNodup
                  ctxsIdLt := hwf.ctxsIdLt
                  bufsNodup := by
                    rw [pinBufs_map_id]
                    exact hwf.bufsNodup
                  bufsIdLt := by
                    intro b hb
                    unfold pinBufs at hb
                    rw [List.mem_map] at hb
                    obtain ⟨x, hx, rfl⟩ := hb
                    exact hwf.bufsIdLt x hx
                  bufOwnersLt := by
                    intro b hb
                    unfold pinBufs at hb
                    rw [List.mem_map] at hb
                    obtain ⟨x, hx, rfl⟩ := hb
                    exact hwf.bufOwnersLt x hx
                  progsNodup := hwf.progsNodup
                  progsIdLt := hwf.progsIdLt
                  fencesNodup := by
                    dsimp only
                    simp only [List.map_cons, List.nodup_cons]
                    refine ⟨?_, hwf.fencesNodup⟩
                    intro hmem
                    rw [List.mem_map] at hmem
                    obtain ⟨f, hf, hfid⟩ := hmem
                    exact Nat.ne_of_lt (hwf.fencesIdLt f hf) hfid
                  fencesIdLt := by
                    intro f hf
                    cases hf with
                    | head => exact Nat.lt_succ_self _
                    | tail _ hf' => exact Nat.lt_succ_of_lt (hwf.fencesIdLt f hf')
                  fencesPinnedLt := by
                    intro f hf bid hbid
                    cases hf with
                    | head =>
                      obtain ⟨b, hbmem, hbeq⟩ :=
                        validateCmds_pinned_mem st ctx cmds hcmdsOk bid hbid
                      exact hbeq ▸ hwf.bufsIdLt b hbmem
                    | tail _ hf' =>
                      exact hwf.fencesPinnedLt f hf' bid hbid
                  ctxQuotaBound := hwf.ctxQuotaBound
                  ctxQuotaExact := by
                    dsimp only
                    intro x hx
                    unfold pinBufs
                    rw [ctxUsedBytes_map_eq]
                    · exact hwf.ctxQuotaExact x hx
                    · intro _; rfl
                    · intro _; rfl
                  progsValid := hwf.progsValid
                  fencesSeqLe := by
                    intro f hf
                    cases hf with
                    | head => exact Nat.le_refl _
                    | tail _ hf' => exact Nat.le_succ_of_le (hwf.fencesSeqLe f hf')
                  bufPinsExact := by
                    intro b hb
                    unfold pinBufs at hb
                    rw [List.mem_map] at hb
                    obtain ⟨x, hx, rfl⟩ := hb
                    dsimp only
                    unfold pendingPinCount
                    simp only [beq_self_eq_true, ↓reduceIte]
                    have hpin := hwf.bufPinsExact x hx
                    omega }

  | retireFence fenceId ok =>
    simp only [GpuQueueState.step]
    cases hf : st.findFence? fenceId with
    | none => exact hwf
    | some f =>
      dsimp only
      cases hpend : (f.state != .pending) with
      | true => simp [hwf]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfpend : f.state = .pending := by
          cases hs : f.state with
          | pending => rfl
          | signaled => simp [hs] at hpend
          | faulted => simp [hs] at hpend
        let ns : FenceState := if ok then .signaled else .faulted
        have hns : ns ≠ .pending := by
          cases ok <;> decide
        unfold GpuQueueState.findFence? at hf
        let bufs' : List GpuBuf :=
          (unpinBufs st.bufs f.pinnedBufs).filter
            (fun b => ctxActive st.ctxs b.owner || b.pinnedCount != 0)
        refine
          { ctxsNodup := by
              have hmap : (st.ctxs.map (fun c => { c with usedBytes := ctxUsedBytes bufs' c.id })).map (·.id) =
                  st.ctxs.map (·.id) := by
                rw [List.map_map]; rfl
              change ((st.ctxs.map (fun c => { c with usedBytes := ctxUsedBytes bufs' c.id })).map (·.id)).Nodup
              rw [hmap]
              exact hwf.ctxsNodup
            ctxsIdLt := by
              intro x hx
              rw [List.mem_map] at hx
              obtain ⟨c, hc, rfl⟩ := hx
              exact hwf.ctxsIdLt c hc
            bufsNodup := by
              apply nodup_map_filter
              rw [unpinBufs_map_id]
              exact hwf.bufsNodup
            bufsIdLt := by
              intro b hb
              rw [List.mem_filter] at hb
              unfold unpinBufs at hb
              rw [List.mem_map] at hb
              obtain ⟨x, hx, rfl⟩ := hb.1
              exact hwf.bufsIdLt x hx
            bufOwnersLt := by
              intro b hb
              rw [List.mem_filter] at hb
              unfold unpinBufs at hb
              rw [List.mem_map] at hb
              obtain ⟨x, hx, rfl⟩ := hb.1
              exact hwf.bufOwnersLt x hx
            progsNodup := hwf.progsNodup
            progsIdLt := hwf.progsIdLt
            fencesNodup := by
              rw [updateFenceState_map_id]
              exact hwf.fencesNodup
            fencesIdLt := by
              intro x hx
              unfold updateFenceState at hx
              rw [List.mem_map] at hx
              obtain ⟨g, hg, rfl⟩ := hx
              split
              · exact hwf.fencesIdLt g hg
              · exact hwf.fencesIdLt g hg
            fencesPinnedLt := by
              intro x hx bid hbid
              unfold updateFenceState at hx
              rw [List.mem_map] at hx
              obtain ⟨g, hg, rfl⟩ := hx
              split at hbid
              · exact hwf.fencesPinnedLt g hg bid hbid
              · exact hwf.fencesPinnedLt g hg bid hbid
            ctxQuotaBound := by
              intro x hx
              rw [List.mem_map] at hx
              obtain ⟨c, hc, rfl⟩ := hx
              dsimp only
              have hfilt := ctxUsedBytes_filter_le (unpinBufs st.bufs f.pinnedBufs)
                (fun b => ctxActive st.ctxs b.owner || b.pinnedCount != 0) c.id
              have hmap : ctxUsedBytes (unpinBufs st.bufs f.pinnedBufs) c.id =
                  ctxUsedBytes st.bufs c.id :=
                ctxUsedBytes_map_eq (fun _ => rfl) (fun _ => rfl)
              have hex := hwf.ctxQuotaExact c hc
              have hqb := hwf.ctxQuotaBound c hc
              omega
            ctxQuotaExact := by
              intro x hx
              rw [List.mem_map] at hx
              obtain ⟨c, hc, rfl⟩ := hx
              rfl
            progsValid := hwf.progsValid
            fencesSeqLe := by
              intro x hx
              unfold updateFenceState at hx
              rw [List.mem_map] at hx
              obtain ⟨g, hg, rfl⟩ := hx
              split
              · exact hwf.fencesSeqLe g hg
              · exact hwf.fencesSeqLe g hg
            bufPinsExact := by
              intro b hb
              rw [List.mem_filter] at hb
              unfold unpinBufs at hb
              rw [List.mem_map] at hb
              obtain ⟨x, hx, rfl⟩ := hb.1
              dsimp only
              have hold := hwf.bufPinsExact x hx
              have hdiff := pendingPinCount_retireFence st.fences fenceId f ns x.id
                hwf.fencesNodup hf hfpend hns
              change x.pinnedCount - countBufId x.id f.pinnedBufs =
                pendingPinCount (updateFenceState st.fences fenceId ns) x.id
              omega }

  | mintSubCtx parent quotaBytes flags =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? parent with
    | none => exact hwf
    | some p =>
      dsimp only
      cases hact : p.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hmint : hasMintFlag p.flags with
        | false => simp [hwf]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hqz : (quotaBytes == 0) with
          | true => simp [hwf]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hqle : ¬(quotaBytes ≤ p.quotaBytes - p.usedBytes)
            · simp [hqle, hwf]
            · simp only [hqle, ↓reduceIte]
              cases hfl : flagsSubset flags p.flags with
              | false => simp [hwf]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine
                  { ctxsNodup := by
                      dsimp only
                      simp only [List.map_cons, List.nodup_cons]
                      refine ⟨?_, hwf.ctxsNodup⟩
                      intro hmem
                      rw [List.mem_map] at hmem
                      obtain ⟨c, hc, hcid⟩ := hmem
                      exact Nat.ne_of_lt (hwf.ctxsIdLt c hc) hcid
                    ctxsIdLt := by
                      intro c hc
                      cases hc with
                      | head => exact Nat.lt_succ_self _
                      | tail _ hc' => exact Nat.lt_succ_of_lt (hwf.ctxsIdLt c hc')
                    bufsNodup := hwf.bufsNodup
                    bufsIdLt := hwf.bufsIdLt
                    bufOwnersLt := by
                      intro b hb
                      exact Nat.lt_succ_of_lt (hwf.bufOwnersLt b hb)
                    progsNodup := hwf.progsNodup
                    progsIdLt := hwf.progsIdLt
                    fencesNodup := hwf.fencesNodup
                    fencesIdLt := hwf.fencesIdLt
                    fencesPinnedLt := hwf.fencesPinnedLt
                    ctxQuotaBound := by
                      intro c hc
                      cases hc with
                      | head => exact Nat.zero_le quotaBytes
                      | tail _ hc' => exact hwf.ctxQuotaBound c hc'
                    ctxQuotaExact := by
                      intro c hc
                      cases hc with
                      | head =>
                        symm
                        apply ctxUsedBytes_zero_of_forall_ne
                        intro b hb
                        exact Nat.ne_of_lt (hwf.bufOwnersLt b hb)
                      | tail _ hc' => exact hwf.ctxQuotaExact c hc'
                    progsValid := hwf.progsValid
                    fencesSeqLe := hwf.fencesSeqLe
                    bufPinsExact := hwf.bufPinsExact }

  | revokeCtx ctx =>
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact hwf
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => simp [hwf]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine
          { ctxsNodup := by
              dsimp only
              rw [updateCtx_map_id]
              · exact hwf.ctxsNodup
              · intro _; rfl
            ctxsIdLt := by
              intro x hx
              unfold updateCtx at hx
              rw [List.mem_map] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              split
              · exact hwf.ctxsIdLt y hy
              · exact hwf.ctxsIdLt y hy
            bufsNodup := nodup_map_filter (·.id) _ st.bufs hwf.bufsNodup
            bufsIdLt := by
              intro b hb
              rw [List.mem_filter] at hb
              exact hwf.bufsIdLt b hb.1
            bufOwnersLt := by
              intro b hb
              rw [List.mem_filter] at hb
              exact hwf.bufOwnersLt b hb.1
            progsNodup := hwf.progsNodup
            progsIdLt := hwf.progsIdLt
            fencesNodup := hwf.fencesNodup
            fencesIdLt := hwf.fencesIdLt
            fencesPinnedLt := hwf.fencesPinnedLt
            ctxQuotaBound := by
              intro x hx
              unfold updateCtx at hx
              rw [List.mem_map] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              split
              · rename_i hyeq
                have hyid : y.id = ctx := eq_of_beq hyeq
                dsimp only
                have hfilt := ctxUsedBytes_filter_le st.bufs
                  (fun b => !(b.owner == ctx && b.pinnedCount == 0)) ctx
                have hex := hwf.ctxQuotaExact y hy
                have hqb := hwf.ctxQuotaBound y hy
                rw [hyid] at hex
                omega
              · exact hwf.ctxQuotaBound y hy
            ctxQuotaExact := by
              intro x hx
              unfold updateCtx at hx
              rw [List.mem_map] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              split
              · rename_i hyeq
                have hyid : y.id = ctx := eq_of_beq hyeq
                dsimp only
                rw [hyid]
              · rename_i hyne
                have hne : ctx ≠ y.id := by
                  intro hEq
                  exact hyne (beq_iff_eq.mpr hEq.symm)
                rw [ctxUsedBytes_filter_revoke_other st.bufs ctx y.id hne]
                exact hwf.ctxQuotaExact y hy
            progsValid := hwf.progsValid
            fencesSeqLe := hwf.fencesSeqLe
            bufPinsExact := by
              intro b hb
              rw [List.mem_filter] at hb
              exact hwf.bufPinsExact b hb.1 }

/-- **3. Cross-Context Buffer Isolation (`cross_ctx_buf_isolation`)**:
if buffer `bufId` is owned by a context other than `ctx` (`buf.owner ≠ ctx`), then both
`freeBuf ctx bufId` and single-command `submitBatch ctx [.fillBuf bufId off len word32]`
fail closed with `.rejected` and zero state change. -/
theorem cross_ctx_buf_isolation (st : GpuQueueState) (ctx : GpuCtxId) (bufId : GpuBufId)
    (buf : GpuBuf)
    (hbuf : st.findBuf? bufId = some buf) (hne : buf.owner ≠ ctx) :
    (∃ r₁, st.step (.freeBuf ctx bufId) = (st, .rejected r₁)) ∧
    (∀ (off len : Nat) (word32 : UInt32),
      ∃ r₂, st.step (.submitBatch ctx [.fillBuf bufId off len word32]) = (st, .rejected r₂)) := by
  constructor
  · simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact ⟨"unknown context", rfl⟩
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => exact ⟨"context inactive", by simp⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbuf]
        have hbn : (buf.owner != ctx) = true := by simp [bne, beq_false_of_ne hne]
        exact ⟨"buffer not owned by context", by simp [hbn]⟩
  · intro off len word32
    simp only [GpuQueueState.step]
    cases hctx : st.findCtx? ctx with
    | none => exact ⟨"unknown context", rfl⟩
    | some c =>
      dsimp only
      cases hact : c.active with
      | false => exact ⟨"context inactive", by simp⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcmp : hasComputeFlag c.flags with
        | false => exact ⟨"missing compute flag", by simp⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
          have hval : validateCmd st ctx (.fillBuf bufId off len word32) = false := by
            simp only [validateCmd, hbuf, beq_false_of_ne hne, Bool.false_and]
          exact ⟨"invalid command in batch", by simp [hval]⟩

/-- **4. In-Flight Buffer Free Rejection / Zero GPU VRAM UAF (`inflight_buf_free_rejected`)**:
if buffer `bufId` is currently pinned by any in-flight command batch (`0 < buf.pinnedCount`),
then `freeBuf ctx bufId` fails closed with `.rejected` and zero state change. -/
theorem inflight_buf_free_rejected (st : GpuQueueState) (ctx : GpuCtxId) (bufId : GpuBufId)
    (buf : GpuBuf)
    (hbuf : st.findBuf? bufId = some buf) (hpin : 0 < buf.pinnedCount) :
    ∃ reason, st.step (.freeBuf ctx bufId) = (st, .rejected reason) := by
  simp only [GpuQueueState.step]
  cases hctx : st.findCtx? ctx with
  | none => exact ⟨"unknown context", rfl⟩
  | some c =>
    dsimp only
    cases hact : c.active with
    | false => exact ⟨"context inactive", by simp⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbuf]
      cases hown : (buf.owner != ctx) with
      | true => exact ⟨"buffer not owned by context", by simp⟩
      | false =>
        have hpn : (buf.pinnedCount != 0) = true := by
          have hne0 : buf.pinnedCount ≠ 0 := by omega
          simp [bne, beq_false_of_ne hne0]
        exact ⟨"buffer pinned by in-flight batch", by simp [hpn]⟩

/-- **5. Monotonic Sub-Context Attenuation (`subctx_monotonic_attenuation`)**:
whenever `mintSubCtx parentId q f` succeeds with `.okCtx cid`, the parent context exists in
`st`, the newly minted child context exists in `st'`, its quota never exceeds the parent's
quota (`child.quotaBytes ≤ parent.quotaBytes`), and its permission flags are a monotonic
subset of the parent's flags (`flagsSubset child.flags parent.flags = true`). -/
theorem subctx_monotonic_attenuation {st st' : GpuQueueState}
    {parentId cid : GpuCtxId} {q f : Nat}
    (hstep : st.step (.mintSubCtx parentId q f) = (st', .okCtx cid)) :
    ∃ parent child,
      st.findCtx? parentId = some parent ∧
      st'.findCtx? cid = some child ∧
      child.quotaBytes ≤ parent.quotaBytes ∧
      flagsSubset child.flags parent.flags = true := by
  simp only [GpuQueueState.step] at hstep
  cases hctx : st.findCtx? parentId with
  | none => rw [hctx] at hstep; cases hstep
  | some p =>
    rw [hctx] at hstep; dsimp only at hstep
    cases hact : p.active with
    | false => simp [hact] at hstep
    | true =>
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hmint : hasMintFlag p.flags with
      | false => simp [hmint] at hstep
      | true =>
        simp only [hmint, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hqz : (q == 0) with
        | true => simp [hqz] at hstep
        | false =>
          simp only [hqz, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hqle : ¬(q ≤ p.quotaBytes - p.usedBytes)
          · simp [hqle] at hstep
          · simp only [hqle, ↓reduceIte] at hstep
            cases hfl : flagsSubset f p.flags with
            | false => simp [hfl] at hstep
            | true =>
              simp only [hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              cases hstep
              have hqbound : q ≤ p.quotaBytes - p.usedBytes := Classical.not_not.mp hqle
              let child : GpuCtx :=
                { id := st.nextCtxId
                  quotaBytes := q
                  usedBytes := 0
                  flags := f
                  active := true }
              refine ⟨p, child, rfl, ?_, by dsimp only [child]; omega, hfl⟩
              simp [GpuQueueState.findCtx?, child]

/-- **6. Monotonic Timeline Fence Sequence (`timeline_fence_monotonic`)**:
for every state `st` and every request `req`, `timelineSeq` never decreases. -/
theorem timeline_fence_monotonic (st : GpuQueueState) (req : GpuQueueReq) :
    st.timelineSeq ≤ (st.step req).1.timelineSeq := by
  cases req with
  | allocBuf ctx sizeBytes readOnly =>
    simp only [GpuQueueState.step]
    cases st.findCtx? ctx with
    | none => exact Nat.le_refl _
    | some c =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | split)
  | freeBuf ctx bufId =>
    simp only [GpuQueueState.step]
    cases st.findCtx? ctx with
    | none => exact Nat.le_refl _
    | some c =>
      dsimp only
      split
      · exact Nat.le_refl _
      · cases st.findBuf? bufId with
        | none => exact Nat.le_refl _
        | some b =>
          dsimp only
          repeat (first | exact Nat.le_refl _ | split)
  | createProg ctx kernel =>
    simp only [GpuQueueState.step]
    cases st.findCtx? ctx with
    | none => exact Nat.le_refl _
    | some c =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | split)
  | submitBatch ctx cmds =>
    simp only [GpuQueueState.step]
    cases st.findCtx? ctx with
    | none => exact Nat.le_refl _
    | some c =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | exact Nat.le_succ _ | split)
  | retireFence fenceId ok =>
    simp only [GpuQueueState.step]
    cases st.findFence? fenceId with
    | none => exact Nat.le_refl _
    | some f =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | split)
  | mintSubCtx parent quotaBytes flags =>
    simp only [GpuQueueState.step]
    cases st.findCtx? parent with
    | none => exact Nat.le_refl _
    | some p =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | split)
  | revokeCtx ctx =>
    simp only [GpuQueueState.step]
    cases st.findCtx? ctx with
    | none => exact Nat.le_refl _
    | some c =>
      dsimp only
      repeat (first | exact Nat.le_refl _ | split)

/-- **7. Context Revocation Reclaims Unpinned Buffers (`revokeCtx_reclaims_unpinned`)**:
whenever `revokeCtx ctx` succeeds:
1. No buffer owned by `ctx` with `pinnedCount = 0` remains in `st'.bufs` (every surviving
   buffer of `ctx` has `0 < b.pinnedCount`, preventing GPU VRAM UAF while batches are live);
2. If `ctx` had no in-flight pinned buffers (`∀ b ∈ st.bufs, b.owner = ctx → b.pinnedCount = 0`),
   then `ctx` is marked inactive with `usedBytes = 0`. -/
theorem revokeCtx_reclaims_unpinned {st st' : GpuQueueState} {ctx : GpuCtxId}
    (hstep : st.step (.revokeCtx ctx) = (st', .ok)) :
    (∀ b ∈ st'.bufs, b.owner = ctx → 0 < b.pinnedCount) ∧
    ((∀ b ∈ st.bufs, b.owner = ctx → b.pinnedCount = 0) →
      ∃ c, st'.findCtx? ctx = some c ∧ c.active = false ∧ c.usedBytes = 0) := by
  simp only [GpuQueueState.step] at hstep
  cases hctx : st.findCtx? ctx with
  | none => rw [hctx] at hstep; cases hstep
  | some c0 =>
    rw [hctx] at hstep; dsimp only at hstep
    cases hact : c0.active with
    | false => simp [hact] at hstep
    | true =>
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      constructor
      · intro b hb hown
        rw [List.mem_filter] at hb
        have hpred := hb.2
        have hbo : (b.owner == ctx) = true := beq_iff_eq.mpr hown
        rw [hbo, Bool.true_and] at hpred
        cases hpin : b.pinnedCount with
        | zero => simp [hpin] at hpred
        | succ n => exact Nat.succ_pos n
      · intro hnoPin
        have hzero : ctxUsedBytes
            (st.bufs.filter (fun b => !(b.owner == ctx && b.pinnedCount == 0))) ctx = 0 := by
          apply ctxUsedBytes_zero_of_forall_ne
          intro b hb hown
          rw [List.mem_filter] at hb
          have hp0 : b.pinnedCount = 0 := hnoPin b hb.1 hown
          have hpred := hb.2
          simp [hown, hp0] at hpred
        unfold GpuQueueState.findCtx? at hctx
        have hc0id : c0.id = ctx := (find?_id_mem_eq (fun u : GpuCtx => u.id) hctx).2
        refine ⟨{ c0 with active := false, usedBytes := 0 }, ?_, rfl, rfl⟩
        unfold GpuQueueState.findCtx?
        dsimp only
        rw [updateCtx_find?]
        · rw [hctx]
          simp only [Option.map_some, hc0id, beq_self_eq_true, ↓reduceIte, hzero]
        · intro _; rfl

/-! ## 4. Additional Corollaries (Multi-Step Trace & Deferred Revocation Reclamation) -/

/-- Well-formedness holds across any finite sequence of GPU queue requests starting from
`GpuQueueState.init rootQuota`. -/
theorem runTrace_wellFormed (rootQuota : Nat) (reqs : List GpuQueueReq) :
    (reqs.foldl (fun st req => (st.step req).1) (GpuQueueState.init rootQuota)).WellFormed := by
  suffices ∀ (st : GpuQueueState), st.WellFormed →
      (reqs.foldl (fun s r => (s.step r).1) st).WellFormed from
    this (GpuQueueState.init rootQuota) (init_wellFormed rootQuota)
  induction reqs with
  | nil => intro st hwf; exact hwf
  | cons r rs ih =>
    intro st hwf
    simp only [List.foldl_cons]
    exact ih (st.step r).1 (step_preserves_wellFormed st r hwf)

/-- Under `st.WellFormed`, membership of a buffer `buf ∈ st.bufs` with `0 < buf.pinnedCount`
suffices to reject `freeBuf ctx buf.id` with zero state change. -/
theorem inflight_buf_free_rejected_of_mem (st : GpuQueueState) (ctx : GpuCtxId) (buf : GpuBuf)
    (hwf : st.WellFormed) (hmem : buf ∈ st.bufs) (hpin : 0 < buf.pinnedCount) :
    ∃ reason, st.step (.freeBuf ctx buf.id) = (st, .rejected reason) := by
  have hfind : st.findBuf? buf.id = some buf := by
    unfold GpuQueueState.findBuf?
    exact find?_eq_some_of_mem_nodup (fun b : GpuBuf => b.id) hwf.bufsNodup hmem
  exact inflight_buf_free_rejected st ctx buf.id buf hfind hpin

/-- After `retireFence` succeeds, every surviving buffer whose owner context is inactive still
has `0 < b.pinnedCount` (every unpinned buffer of a revoked context was automatically
reclaimed and its context's `usedBytes` updated). -/
theorem retireFence_reclaims_revoked_unpinned {st st' : GpuQueueState} {fid : GpuFenceId} {ok : Bool}
    (hstep : st.step (.retireFence fid ok) = (st', .ok)) :
    ∀ b ∈ st'.bufs, ctxActive st'.ctxs b.owner = false → 0 < b.pinnedCount := by
  simp only [GpuQueueState.step] at hstep
  cases hf : st.findFence? fid with
  | none => rw [hf] at hstep; cases hstep
  | some f =>
    rw [hf] at hstep; dsimp only at hstep
    cases hpend : (f.state != .pending) with
    | true => simp [hpend] at hstep
    | false =>
      simp only [hpend, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      intro b hb hinact
      rw [List.mem_filter] at hb
      let bufs' : List GpuBuf :=
        (unpinBufs st.bufs f.pinnedBufs).filter
          (fun x => ctxActive st.ctxs x.owner || x.pinnedCount != 0)
      have hactEq :
          ctxActive (st.ctxs.map (fun c => { c with usedBytes := ctxUsedBytes bufs' c.id })) b.owner =
            ctxActive st.ctxs b.owner := by
        unfold ctxActive
        have hfindMap : ∀ (cs : List GpuCtx) (cid : GpuCtxId) (g : GpuCtx → GpuCtx),
            (∀ c, (g c).id = c.id) → (∀ c, (g c).active = c.active) →
            (match (cs.map g).find? (fun c => c.id == cid) with
             | none => false | some c => c.active) =
            (match cs.find? (fun c => c.id == cid) with
             | none => false | some c => c.active) := by
          intro cs cid g hgi hga
          induction cs with
          | nil => rfl
          | cons c rest ih =>
            simp only [List.map_cons, List.find?_cons, hgi c]
            cases (c.id == cid) with
            | true => exact hga c
            | false => exact ih
        exact hfindMap st.ctxs b.owner _ (fun _ => rfl) (fun _ => rfl)
      change ctxActive (st.ctxs.map (fun c => { c with usedBytes := ctxUsedBytes bufs' c.id })) b.owner = false at hinact
      rw [hactEq] at hinact
      have hpred := hb.2
      rw [hinact, Bool.false_or] at hpred
      cases hpin : b.pinnedCount with
      | zero => simp [hpin] at hpred
      | succ n => exact Nat.succ_pos n

/-- Concrete end-to-end positive and adversarial lifecycle witness exercising `init`,
`allocBuf`, `createProg` (valid `vecAddKernel` + rejected `badRoWriteKernel`), `submitBatch`
(rejected RO write + valid `dispatch` with multi-reference pinning), rejected in-flight
`freeBuf`, attenuated `mintSubCtx`, rejected privilege escalation, rejected cross-context
`freeBuf`, `revokeCtx` preserving in-flight buffers, and `retireFence` automatically
reclaiming the revoked context's buffers back to `usedBytes = 0`. -/
theorem concrete_lifecycle_witness :
    let s0 := GpuQueueState.init 1024
    let (s1, r1) := s0.step (.allocBuf 0 256 false)
    let (s2, r2) := s1.step (.allocBuf 0 256 true)
    let (s3, r3) := s2.step (.createProg 0 IxOS.GpuIR.badRoWriteKernel)
    let (s4, r4) := s3.step (.createProg 0 IxOS.GpuIR.vecAddKernel)
    let (s5, r5) := s4.step (.submitBatch 0 [.fillBuf 1 0 64 1])
    let (s6, r6) := s5.step (.submitBatch 0 [.dispatch 0 64 [1, 1, 0]])
    let (s7, r7) := s6.step (.freeBuf 0 0)
    let (s8, r8) := s7.step (.mintSubCtx 0 512 3)
    let (s9, r9) := s8.step (.mintSubCtx 1 256 7)
    let (s10, r10) := s9.step (.freeBuf 1 0)
    let (s11, r11) := s10.step (.revokeCtx 0)
    let (s12, r12) := s11.step (.retireFence 0 true)
    r1 = .okBuf 0 ∧
    r2 = .okBuf 1 ∧
    r3 = .rejected "invalid GPU kernel" ∧
    r4 = .okProg 0 ∧
    r5 = .rejected "invalid command in batch" ∧
    r6 = .okFence 0 1 ∧
    r7 = .rejected "buffer pinned by in-flight batch" ∧
    r8 = .okCtx 1 ∧
    r9 = .rejected "missing mint flag" ∧
    r10 = .rejected "buffer not owned by context" ∧
    r11 = .ok ∧
    s11.bufs.length = 2 ∧
    r12 = .ok ∧
    s12.bufs = [] ∧
    (s12.findCtx? 0).map (·.usedBytes) = some 0 := by
  decide

end IxOS.GpuQueue
