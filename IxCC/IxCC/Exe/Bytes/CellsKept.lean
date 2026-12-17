import IxCC.Exe.Bytes.CellsExe
import IxCC.Exe.Bytes.Kept
import IxCC.Exe.Cells.SafeRender

/-! # Counted-Cells Standard-Input `Kept` (Tier 2) and Shipped-File Trailer Transfer

Proves memory safety (`Kept`), `Unspecified` exclusion, and shipped-file `.ix.cert` trailer
transfer for counted-cells standard-input (`--stdin`) executables (`X86.Exe.CellsBytes.shell`):

1. `cbCtx`: instantiates `IxCC.Exe.Bytes.BytesShellCtx` for any `X86.Exe.CellsBytes.Certified`,
   reusing all 48 shared blocks (`b < 49, b ≠ 12`) from `IxCC.Exe.Bytes.Kept`.
2. `cb_ctx_result`: handles block 12 (`B.result`), delegating odd words to `b_safe_tag`, even
   `.enum` words to `b_safe_report .notValue`, and even `.nat` words to the parameterized
   big-`Nat` decimal renderer safety theorem `IxCC.Exe.Cells.render_safe_read_nat_generic`.
3. `cb_shell_kept_safe`, `cb_shell_kept`, `cb_shell_trailer_unspecified`,
   `cb_shell_trailer_sound`: shell-level `Kept`, `¬ Unspecified`, and `CellsBytesShows` transfer
   under `ExecAgree ce.bytes img` and `HeaderEquiv s_core s_img`.
4. `runCellsBytes_exeBytesInput_trailer_kept`, `runOptCellsBytes_exeBytesInput_trailer_kept`:
   end-to-end replay + trailer transfer for both unoptimized and `--opt` counted-cells `--stdin`
   pipelines. -/

set_option autoImplicit false

namespace IxCC.Exe.CellsBytes

open IxCC.Sem (Obs Result Behaviour ClockMono behaviour)
open IxCC.Recheck (Config Root srcByteArray?)
open IxCC.Recheck.RcReplay (CellsArtifact CellsCert CellsOptCert runCellsBytes runOptCellsBytes
  treeViewOf
  runCellsBytes_parts runOptCellsBytes_parts cellsArtifact_exeBytesInput_parts
  CellsReplayBytesEntriesCover soundCells_bytes_at soundOptCells_bytes_at
  callCellsBytes_mono)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.X86.Exe.Plain (PlainRootMatches)
open IxCC.X86.Exe.Bytes (ReadsTo startedB inputCap inputBase heap heapEnd layList callBytes
  rootCallWords objByteCall)
open IxCC.X86.Exe.CellsBytes (Certified CellsBytesShows callCellsBytes objCellsBytesCall
  cellsBytes_shell_sound cbAt cbAt_size cbAt_prog cbRenderAt cbSpec cbRet cbFileFacts
  cbLayout_numbers cbBuffer_numbers cbInitDriver cbRootSite cbInitDriver_ok cbRootDriver_ok
  cb_sp_add8 cbInitDriver_ctx_sub48 cbDriver_unmapped cb_file_text cb_block_bytes
  cb_block_result_nat cb_block_result_enum renderTargets)
open IxCC.Exe.Bytes (BytesShellCtx CtxResultHook bytes_ctx_kept_safe b_safe_exit b_safe_write_loop
  b_safe_report b_safe_tag b_shellTop_sub8_inStack)
open IxCC.Exe.Cells (RenderRegion RenderBounds RenderHooks render_safe_read_nat_generic
  c_inRegion_of_bounds safe_movR safe_alu safe_cmpI slink)

/-! ## `BytesShellCtx` and `RenderRegion` instances -/

/-- The `BytesShellCtx` view of a checked counted-cells standard-input executable. -/
def cbCtx {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input) : BytesShellCtx input where
  P := cbAt ce
  plan := ce.checked.plan
  originEq := rfl
  exEq := rfl
  offsets64 := checked_offsets_ge64 ce.checked
  size := (cbFileFacts ce).size
  below := (cbFileFacts ce).below
  dataEnd := (cbFileFacts ce).dataEnd
  dataSlice := (cbFileFacts ce).data
  calls := ce.calls
  progSize := by rw [cbAt_size]; decide
  blockEq {b} hb h12 := by
    rw [cbAt_prog]
    exact cb_block_bytes (cbSpec ce) hb h12
  layoutNums := cbLayout_numbers ce
  bufNums := by
    have hL := cbLayout_numbers ce
    have hB := cbBuffer_numbers ce
    have hd : dataBase = 268435456 := rfl
    have hfb : fileBase = 4194304 := rfl
    exact ⟨by omega, by omega, by omega, hB.2.1, hB.2.2.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2.2⟩
  fileText := cb_file_text ce
  initDriver := cbInitDriver ce
  rootSite := fun s₀ fl xmms =>
    ⟨UInt64.ofNat (cbRet ce 10 11), fl,
      ((s₀.core.registers.set .rax 0).set .r10 0).set .r11 0, xmms⟩
  initDriver_eq _ := rfl
  rootSite_eq _ _ _ := rfl
  initDriver_ok := cbInitDriver_ok ce
  rootDriver_ok s₀ fl xmms :=
    (cbInitDriver_ok ce s₀).withSite (cbRootDriver_ok ce s₀ { s₀.core with xmms } fl).retOut
  sp_add8 := cb_sp_add8 ce
  ctx_sub48 := cbInitDriver_ctx_sub48 ce
  driver_unmapped s₀ {a} h := cbDriver_unmapped ce s₀ (h.elim .inl (fun h2 => .inr (.inl h2)))

private theorem cb_render_region {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input) :
    RenderRegion input.layout.segments input.layout.regionStart (heapEnd input.layout) := by
  have hL := cbLayout_numbers ce
  have hB := cbBuffer_numbers ce
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  exact ⟨by omega, by omega, by omega, fun {a} hlo hhi => c_inRegion_of_bounds hlo (by omega)⟩

/-! ## Block 12 (`B.result`) safe dispatch -/

private theorem cb_ctx_result {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) :
    CtxResultHook (cbCtx ce) img := by
  intro k core fl s_img t_img σ hrbp hrsp heq hr
  let ctx := cbCtx ce
  have h64 : 64 ≤ ctx.P.origin := ctx.origin_ge64
  have hb12 : 12 < ctx.P.prog.blocks.size := ctx.blk_lt (by decide)
  have hhooks : RenderHooks (cbAt ce) img input.layout.segments renderTargets
      input.layout.shellTop t_img := {
    write := fun kw {cw flw sw σw ret} h1 h2 h3 h4 h5 h6 =>
      b_safe_write_loop ctx hag kw (core := cw) (fl := flw) (s_img := sw) (σ := σw)
        (retAddr := ret) h1 h2 h3 h4 h5 h6
    exit := fun h1 h2 => b_safe_exit ctx hag h1 h2
    notValue := fun h1 h2 => b_safe_report ctx .notValue hag h1 h2
    heap := fun h1 h2 => b_safe_report ctx .heap hag h1 h2
  }
  have hbounds : RenderBounds X86.Exe.CellsBytes.B.render0 renderTargets :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have run12 : ∀ {tEven : Nat}, tEven < 2 ^ 32 →
      blockAt ctx.P.prog 12 =
        { instructions := #[
            .instr (X86.Instr.mov .w64 .rax (.reg .rdx)),
            .instr (X86.Instr.mov .w64 .rcx (.reg .rdx)),
            .instr (X86.Instr.alu .and .w32 .rcx (.imm 1))]
          terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 0 } .eq
            (UInt32.ofNat tEven) (UInt32.ofNat X86.Exe.Bytes.B.tag) } →
      (∀ {ke : Nat} {ce' : Core} {fle : ByteEval.Flags} {se : ByteEval.State} {σe : List Sys},
        ce'.readReg .rsp = UInt64.ofNat input.layout.shellTop →
        HeaderEquiv ⟨ce', ctx.P.addr tEven 0, fle⟩ se →
        Cert.RunN img ke se σe t_img →
        SafeRunResult ctx.bytes img input.layout.segments ⟨ce', ctx.P.addr tEven 0, fle⟩ se t_img σe) →
      SafeRunResult ctx.bytes img input.layout.segments ⟨core, ctx.P.addr 12 0, fl⟩ s_img t_img σ := by
    intro tEven htEven hk12 hEven
    have e0 := safe_movR h64 (segs := input.layout.segments) hb12 (j := 0) (d := .rax)
      (s := .rdx) (by rw [hk12]; rfl) core fl
    let c0 := core.setReg .rax (core.readReg .rdx)
    have e1 := safe_movR h64 (segs := input.layout.segments) hb12 (j := 1) (d := .rcx)
      (s := .rdx) (by rw [hk12]; rfl) c0 fl
    let c1 := c0.setReg .rcx (c0.readReg .rdx)
    obtain ⟨f2, e2⟩ := safe_alu h64 (segs := input.layout.segments) hb12 (j := 2)
      (by rw [hk12]; rfl) c1 fl
    let c2 := c1.writeReg .w32 .rcx (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
    have hres : SafeRunResult ctx.bytes img input.layout.segments
        ⟨core, ctx.P.addr 12 0, fl⟩ s_img t_img σ ∨ False := by
      cases hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) with
      | true =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := input.layout.segments) hb12 (j := 3)
          (by rw [hk12]; rfl) (by rw [hk12]; rfl) c2 f2 hcond htEven (by decide)
        exact safeRun_through_bytes hag (slink e0 (slink e1 (slink e2 e3))) heq hr
          fun s1 heq1 _ _ hr1 => .inl (hEven hrsp heq1 hr1)
      | false =>
        obtain ⟨f3, e3⟩ := safe_cmpI h64 (segs := input.layout.segments) hb12 (j := 3)
          (by rw [hk12]; rfl) (by rw [hk12]; rfl) c2 f2 hcond htEven (by decide)
        exact safeRun_through_bytes hag (slink e0 (slink e1 (slink e2 e3))) heq hr
          fun s1 heq1 _ _ hr1 => .inl (b_safe_tag ctx hag hrbp hrsp heq1 hr1)
    exact hres.elim id False.elim
  cases hkind : input.result with
  | nat =>
    exact run12 (tEven := X86.Exe.CellsBytes.B.render0) (by decide)
      (by change blockAt (X86.Exe.CellsBytes.shell (cbSpec ce)) 12 = _
          exact cb_block_result_nat (cbSpec ce) hkind)
      (fun hsp1 heq1 hr1 =>
        render_safe_read_nat_generic h64 hbounds (cb_render_region ce)
          (fun ho => b_shellTop_sub8_inStack ctx ho) (cbRenderAt ce) hag hhooks hsp1 heq1 hr1)
  | enum n =>
    exact run12 (tEven := X86.Exe.Bytes.B.message .notValue) (by decide)
      (by change blockAt (X86.Exe.CellsBytes.shell (cbSpec ce)) 12 = _
          exact cb_block_result_enum (cbSpec ce) n hkind)
      (fun _ heq1 hr1 => b_safe_report ctx .notValue hag heq1 hr1)

/-! ## Shell-level `Kept`, `¬ Unspecified`, and trailer trace transfer -/

/-- `callBytes` returning `.stuck` implies `callCellsBytes` returns `.stuck` (both share the
exact same `cx_init`, `layList`, and `rootCallWords` calls; only readback differs). -/
theorem objByteCall_stuck_to_cellsBytes {linked : Driver → Driver.Site → LinkedAt}
    {textSize : Nat} {result : ResultKind} {bs : List UInt8}
    (h : objByteCall linked textSize result bs .stuck) :
    objCellsBytesCall linked textSize result bs .stuck := by
  obtain ⟨D, site, r, k, hr0, hD, hS, hcm⟩ := h
  refine ⟨D, site, r, k, hr0, hD, hS, ?_⟩
  have hst : callBytes (linked D site) r bs k = .stuck := by
    cases result <;> exact hcm
  have hstC : callCellsBytes (linked D site) r bs k = .stuck := by
    unfold callBytes at hst
    unfold callCellsBytes
    revert hst
    cases (linked D site).linked.initCall k with
    | stuck => intro _; rfl
    | timeout | trap | resource _ => intro h; cases h
    | ok v =>
      dsimp only [Result.bind]
      cases layList (linked D site).linked.driver v.2.bytes bs with
      | none => intro h; cases h
      | some p =>
        dsimp only
        cases rootCallWords (linked D site) r [p.2] p.1 k with
        | stuck => intro _; rfl
        | ok _ | timeout | trap | resource _ => intro h; cases h
  cases result <;> exact hstC

/-- Master counted-cells standard-input shell safe-run theorem. -/
theorem cb_shell_kept_safe {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    SafeRunResult ce.bytes img input.layout.segments s_core s_img t_img σ ∨
    (args = [] ∧
     ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
       objCellsBytesCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck ∧
       startedB (fileBase + ce.plan.placement.dataOffset) ++ ρr <+: σ) :=
  (bytes_ctx_kept_safe (cbCtx ce) hroot0 hrm hag (cb_ctx_result ce hag) hload.1 habNH heq hr).elim
    .inl fun ⟨hargs, bs, ρr, hrd, hst, hpre⟩ =>
      .inr ⟨hargs, bs, ρr, hrd, objByteCall_stuck_to_cellsBytes hst, hpre⟩

/-- Counted-cells standard-input shell trailer trace transfer theorem. -/
theorem cb_shell_trailer_sound {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (ht : Trace img s_img σ) :
    CellsBytesShows (linkedOf input.object roots) ce.plan.placement.textSize input.result
      (fileBase + ce.plan.placement.dataOffset) (inputCap input.layout) args σ := by
  have htr := SafeRunResult.toTrace
    (hup := fun {σ₀ σ'} hst hpre =>
      ⟨hst.1, let ⟨bs, ρr, hrd, ho, hp⟩ := hst.2; ⟨bs, ρr, hrd, ho, hp.trans hpre⟩⟩)
    (fun hr => cb_shell_kept_safe ce hroot0 hrm hag hload habNH heq hr) ht
  rcases htr with hcore | ⟨hargs, bs, ρr, hrd, hst, ⟨ρ', hρ'⟩⟩
  · exact cellsBytes_shell_sound ce hroot0 hrm (Loaded.withPerms hload _ _) hcore
  · exact .inr (.inr ⟨ρr ++ ρ', by rw [← hρ', List.append_assoc],
      .inr ⟨hargs, .inr ⟨.eof bs, ρr, ρ', hrd, rfl, .inr (.inr (.inr (.inr hst)))⟩⟩⟩)

/-! ## End-to-end replay + trailer transfer -/

private theorem cb_src_backward {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {ids : Exe.ByteArrayIds} {constId : Src.CId} {pArr pList : Src.Slot}
    {bs : List UInt8} {vBa : Src.Value} {c : Nat → Result (Option Obs)}
    (hvBa : srcByteArray? src ids pArr pList bs = some vBa)
    (href : Behaviour.Refines Eq
      (behaviour fun k => (Src.run src k constId [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (Recheck.RcReplay.srcObsCells src checked v))
      (behaviour c))
    (hmono : ClockMono c) :
    (∀ k o, c k = .ok o →
      SrcCellsBytesEval src checked ctors ty ids constId pArr pList bs o ∨
      SrcCellsBytesGoesWrong src checked ctors ty ids constId pArr pList bs) ∧
    (¬ SrcCellsBytesGoesWrong src checked ctors ty ids constId pArr pList bs →
      ∀ k, ¬ (c k).GoesWrong) := by
  let sRun := fun k => (Src.run src k constId [vBa]).bind fun v =>
    Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (Recheck.RcReplay.srcObsCells src checked v)
  have hmonoS : ClockMono sRun :=
    ClockMono.bind (Src.run_mono src constId [vBa]) fun _ => ClockMono.const _
  refine ⟨fun k o hc => ?_, fun hsafe k hgw => ?_⟩
  · have hbt : behaviour c = .terminates o := (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : behaviour sRun = bs0 at href
    cases href with
    | terminates hEq =>
      subst hEq
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoS).mp hsrc
      cases hr : Src.run src k' constId [vBa] with
      | ok v =>
        simp only [sRun, hr, Result.bind_ok] at hk'
        exact .inl ⟨vBa, k', v, hvBa, hr, hk'⟩
      | trap | timeout | resource _ | stuck => simp only [sRun, hr, Result.bind] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
      exact .inr ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : behaviour sRun = bs0 at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
    | stuck =>
      have hbt : behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : behaviour sRun = bs0 at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩

private theorem cb_trailer_kept_of_ref {a : CellsArtifact} {r : Root} {ids : Exe.ByteArrayIds}
    {input : X86.Exe.Input} (ce : X86.Exe.CellsBytes.Certified input)
    (hrm : PlainRootMatches input { symbol := r.symbol, params := 1, ty := r.ty })
    (pArr pList : Src.Slot)
    (hRef : ∀ (Drv : Driver) (site : Driver.Site) (bs : List UInt8),
      Drv.Ok ce.checked.plan.placement.textSize →
      (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
      ∃ vBa, srcByteArray? a.src ids pArr pList bs = some vBa ∧
        Behaviour.Refines Eq
          (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
            Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r.ty)) 0
              (Recheck.RcReplay.srcObsCells a.src a.checked v))
          (behaviour (callCellsBytes
            (linkedOf input.object [{ symbol := r.symbol, params := 1, ty := r.ty }] Drv site)
            { symbol := r.symbol, params := 1, ty := r.ty } bs)))
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun addr => OutsideSegments input.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr))
    (heq : HeaderEquiv s_core s_img) :
    let r0 : Linked.Root := { symbol := r.symbol, params := 1, ty := r.ty }
    (∀ {σ : List Sys}, Trace img s_img σ →
      CellsBytesShows (linkedOf input.object [r0]) ce.checked.plan.placement.textSize input.result
        (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
      CellsBytesExeOutcome
        (SrcCellsBytesEval a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
        args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      ((∀ addr, OutsideSegments input.layout.segments addr →
          t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
        ¬ Unspecified img t_img) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
        SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) := by
  let r0 : Linked.Root := { symbol := r.symbol, params := 1, ty := r.ty }
  refine ⟨fun {σ} hσ => ?_, fun {σ t_img} hr => ?_⟩
  · have hshows := cb_shell_trailer_sound ce (roots := [r0]) (r := r0) rfl hrm hag hload habNH heq hσ
    refine ⟨hshows, refines_exe rfl ?_ ?_ hshows⟩
    · intro bs Drv site k o hD hR hok
      obtain ⟨vBa, hvBa, href⟩ := hRef Drv site bs hD hR
      exact (cb_src_backward hvBa href (callCellsBytes_mono _ _ _)).1 k o hok
    · intro bs Drv site k hD hR hng
      obtain ⟨vBa, hvBa, href⟩ := hRef Drv site bs hD hR
      exact (cb_src_backward hvBa href (callCellsBytes_mono _ _ _)).2 hng k
  · rcases cb_shell_kept_safe ce (roots := [r0]) (r := r0) rfl hrm hag hload habNH heq hr
      with hres | ⟨hargs, bs, ρr, hrd, hst, hpre⟩
    · exact .inl ⟨hres.2.2, hres.2.1⟩
    · refine .inr ⟨hargs, bs, ρr, hrd, Classical.byContradiction fun hng => ?_, hpre⟩
      obtain ⟨Drv, site, r', k, hr0', hD, hR, hcm⟩ := hst
      have hrEq : r' = r0 := Option.some.inj hr0'.symm
      subst hrEq
      obtain ⟨vBa, hvBa, href⟩ := hRef Drv site bs hD hR
      exact (cb_src_backward hvBa href (callCellsBytes_mono _ _ _)).2 hng k
        (by cases input.result <;> rw [hcm] <;> trivial)

/-- **Unoptimized counted-cells `--stdin` trailer transfer & `Kept` theorem**. -/
theorem runCellsBytes_exeBytesInput_trailer_kept {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeBytesInput layout = .ok input)
    (ce : X86.Exe.CellsBytes.Certified input)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img) :
    ∃ (r : Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      ∀ {args : List (List Nat)} {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun addr => OutsideSegments input.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
        HeaderEquiv s_core s_img →
        let r0 : Linked.Root := { symbol := r.symbol, params := 1, ty := r.ty }
        (∀ {σ : List Sys}, Trace img s_img σ →
          CellsBytesShows (linkedOf input.object [r0]) ce.checked.plan.placement.textSize input.result
            (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
          CellsBytesExeOutcome
            (SrcCellsBytesEval a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
            (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
            input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
            args σ) ∧
        (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ((∀ addr, OutsideSegments input.layout.segments addr →
              t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
            ¬ Unspecified img t_img) ∨
          (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
            SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList bs ∧
            startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) := by
  obtain ⟨_, _, hp⟩ := runCellsBytes_parts h
  obtain ⟨r, ids, hhead, hids, hlay, hobj, -, -, -, -, hrm⟩ :=
    cellsArtifact_exeBytesInput_parts hinput
  have hts := cellsBytes_textSize_of_emit hp.emit hobj ce
  refine ⟨r, ids, hhead, hids, fun hload habNH heq =>
    cb_trailer_kept_of_ref ce hrm pArr pList (fun Drv site bs hD hR => ?_) hag hload habNH heq⟩
  rw [hts] at hD hR
  obtain ⟨vBa, -, hvBa, href⟩ := soundCells_bytes_at h hhead hids hlay hnotLib0 entries
    (L := linkedOf input.object [{ symbol := r.symbol, params := 1, ty := r.ty }] Drv site)
    (r0 := { symbol := r.symbol, params := 1, ty := r.ty }) hobj rfl rfl hD hR pArr pList bs
  exact ⟨vBa, hvBa, href⟩

/-- **Optimized + GC-compacted counted-cells `--stdin` trailer transfer & `Kept` theorem**. -/
theorem runOptCellsBytes_exeBytesInput_trailer_kept {cfg : Config} {P : Src.Program}
    {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeBytesInput layout = .ok input)
    (ce : X86.Exe.CellsBytes.Certified input)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.checked.bytes img) :
    ∃ (r : Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      ∀ {args : List (List Nat)} {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun addr => OutsideSegments input.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
        HeaderEquiv s_core s_img →
        let r0 : Linked.Root := { symbol := r.symbol, params := 1, ty := r.ty }
        (∀ {σ : List Sys}, Trace img s_img σ →
          CellsBytesShows (linkedOf input.object [r0]) ce.checked.plan.placement.textSize input.result
            (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
          CellsBytesExeOutcome
            (SrcCellsBytesEval a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
            (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
            input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
            args σ) ∧
        (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ((∀ addr, OutsideSegments input.layout.segments addr →
              t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
            ¬ Unspecified img t_img) ∨
          (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
            SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList bs ∧
            startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) := by
  obtain ⟨_, _, hp⟩ := runOptCellsBytes_parts h
  obtain ⟨r, ids, hhead, hids, hlay, hobj, -, -, -, -, hrm⟩ :=
    cellsArtifact_exeBytesInput_parts hinput
  have hts := cellsBytes_textSize_of_emit hp.emit hobj ce
  refine ⟨r, ids, hhead, hids, fun hload habNH heq =>
    cb_trailer_kept_of_ref ce hrm pArr pList (fun Drv site bs hD hR => ?_) hag hload habNH heq⟩
  rw [hts] at hD hR
  obtain ⟨vBa, -, hvBa, href⟩ := soundOptCells_bytes_at h hhead hids hlay hnotLib0 entries
    (L := linkedOf input.object [{ symbol := r.symbol, params := 1, ty := r.ty }] Drv site)
    (r0 := { symbol := r.symbol, params := 1, ty := r.ty }) hobj rfl rfl hD hR pArr pList bs
  exact ⟨vBa, hvBa, href⟩

end IxCC.Exe.CellsBytes
