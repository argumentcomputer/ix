import IxCC.X86.Exe.Bytes.Proof.Calls

/-! # The standard-input shell theorem (`byte_shell_sound`)

Every finite trace of a standard-input executable (`X86.Exe.Bytes.writeChecked`) from
`Process.Loaded` satisfies `ByteShows`, under the three platform specifications
(`Process.Loaded`, `Process.Syscall` with its `read` rule, `Process.Step`):

- `byte_from_callInit`: from `callInit` (block 8) at the end of the input `bs`, `cx_init`'s
  call lifted from the per-call model (`AtCall.lifts`), the builder (`byte_build`), the root's
  call lifted the same way at its own site (`byteRootSite`), and the shell's handling of each
  outcome, give `AfterInput` over the model `callBytes`. The input buffer and the file lie
  outside both calls' mappings (`byteDriver_unmapped`), so `Returned.frame` keeps them; the
  builder's stores lie in the region past its context block (`layList_low`), so the file is
  kept up to the result's rendering.
- `byte_shell_sound`: the confinement (`byte_confine_run`), the argument count
  (`byte_args_run`), the read loop (`byte_read_loop`) and `byte_from_callInit`.

As `Spec.lean` says, `callBytes` is the object's x86 execution; nothing here relates it to the
source (lane L6's step 5). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs)
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil PrintsResult renderPlain PlainOutcome PlainCallMatches
  PlainRootMatches readback_nat_iff readback_enum_iff)
open BBk

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

private theorem toNat_add_ofNat {x : Word} {j : Nat} (h : x.toNat + j < 2 ^ 64) :
    (x + UInt64.ofNat j).toNat = x.toNat + j := by
  rw [UInt64.toNat_add, toNat_small (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## The model's calls after `cx_init` -/

/-- What `callBytes` does once `cx_init` returned the bytes `m` under the driver `D`: the input
laid out (`layList`), then the root on the list's word. -/
def afterInit (L : LinkedAt) (D : Driver) (r : Linked.Root) (bs : List UInt8) (k : Nat)
    (m : Word → UInt8) : Result (Option Obs) :=
  match layList D m bs with
  | none => .resource .heap
  | some (bytes', w) => (rootCallWords L r [w] bytes' k).map fun v' => L.linked.observe r v'.1 v'.2

theorem callBytes_eq (L : LinkedAt) (r : Linked.Root) (bs : List UInt8) (k : Nat) :
    callBytes L r bs k = (L.linked.initCall k).bind fun v => afterInit L L.linked.driver r bs k v.2.bytes :=
  rfl

theorem afterInit_none {L : LinkedAt} {D : Driver} {r : Linked.Root} {bs : List UInt8} {k : Nat}
    {m : Word → UInt8} (h : layList D m bs = none) : afterInit L D r bs k m = .resource .heap := by
  simp only [afterInit, h]

theorem afterInit_some {L : LinkedAt} {D : Driver} {r : Linked.Root} {bs : List UInt8} {k : Nat}
    {m bytes' : Word → UInt8} {w : Word} (h : layList D m bs = some (bytes', w)) :
    afterInit L D r bs k m = (rootCallWords L r [w] bytes' k).map fun v' => L.linked.observe r v'.1 v'.2 := by
  simp only [afterInit, h]

/-- **`layList` keeps every byte below the context block's bump-pointer word**: its cells lie
past `region + 640` and its one other store is the bump pointer at `region + 24`. -/
theorem layList_low {D : Driver} {m bytes' : Word → UInt8} {bs : List UInt8} {w : Word}
    (hD : D.region.toNat + D.size.toNat < 2 ^ 64) (h : layList D m bs = some (bytes', w))
    {a : Word} (ha : a.toNat < D.region.toNat + 24) : bytes' a = m a := by
  simp only [layList] at h
  split at h
  · rename_i hc
    obtain ⟨_, h2, h3, h4, h5⟩ := hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [write_bytes_apart]
    · refine writeCells_outside _ _ _ _ _ fun j hj heq => ?_
      rw [List.length_reverse] at hj
      have h1 := congrArg UInt64.toNat heq
      rw [toNat_add_ofNat (by omega)] at h1
      omega
    · intro j hj heq
      simp [Width.bytes] at hj
      have h1 := congrArg UInt64.toNat heq
      rw [show (24 : Word) = UInt64.ofNat 24 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add,
        toNat_add_ofNat (by omega)] at h1
      omega
  · cases h

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-! ## The drivers' numbers -/

theorem byte_file_text :
    ∃ text, ELFRead.text? input.object = some text ∧
      (∀ i < text.size, ce.bytes[ce.plan.placement.textOffset + i]? = text[i]?) ∧
      ce.plan.placement.textOffset + text.size ≤ 2 ^ 64 := by
  have ff := byteFileFacts ce
  obtain ⟨parsed, hp, hsize, htext⟩ := ff.text
  have hd : dataBase = 268435456 := rfl
  have hfs : ce.plan.placement.fileSize = ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  have := ff.below; have := ff.textEnd; have := ff.dataEnd
  refine ⟨parsed.text, by simp [ELFRead.text?, hp], fun i hi => htext i (hsize ▸ hi), by omega⟩

theorem byte_sp_add8 (s₀ : ByteEval.State) :
    (byteInitDriver ce s₀).sp + 8 = UInt64.ofNat input.layout.stackTop := by
  obtain ⟨h1, _, h3, -⟩ := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  show UInt64.ofNat (input.layout.stackTop - 8) + UInt64.ofNat 8 = UInt64.ofNat input.layout.stackTop
  rw [← UInt64.ofNat_add, Nat.sub_add_cancel (by omega)]

theorem byteInitDriver_ctx_sub48 (s₀ : ByteEval.State) :
    (byteInitDriver ce s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16 := by
  obtain ⟨_, _, _, _, h5, h6, h7, -⟩ := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  show ((UInt64.ofNat input.layout.regionStart + 64) - 48).toNat = (UInt64.ofNat input.layout.regionStart + 16).toNat
  have h64 : (UInt64.ofNat input.layout.regionStart + 64).toNat = input.layout.regionStart + 64 := by
    rw [show (64 : Word) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h64, show (48 : Word).toNat = 48 from rfl]; omega),
    h64, show (48 : Word).toNat = 48 from rfl,
    show (16 : Word) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  omega

/-- **Outside both calls' mappings**: everything below the data base (the file among it) and
everything from the input buffer on. -/
theorem byteDriver_unmapped (s₀ : ByteEval.State) {a : Word}
    (ha : a.toNat < dataBase ∨ inputBase input.layout ≤ a.toNat) :
    (byteInitDriver ce s₀).mapped a = false := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := byteLayout_numbers ce
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := byteBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hreg : (UInt64.ofNat input.layout.regionStart).toNat = input.layout.regionStart := toNat_small (by omega)
  have hsize : (UInt64.ofNat (heap input.layout)).toNat = heap input.layout := toNat_small (by omega)
  have hbud : (UInt64.ofNat input.layout.budget).toNat = input.layout.budget := toNat_small (by omega)
  have hsp : (UInt64.ofNat (input.layout.stackTop - 8)).toNat = input.layout.stackTop - 8 :=
    toNat_small (by omega)
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, byteInitDriver, bytesDriverAt, Layout.driverAt,
    hreg, hsize, hbud, hsp, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have hsa := hL2
  rcases ha with ha | ha <;> refine ⟨?_, ?_⟩ <;> first | (left; omega) | (right; omega)

private theorem withSite_mapped (D : Driver) (s : Driver.Site) (a : Word) :
    (D.withSite s).mapped a = D.mapped a := rfl

private theorem withSite_sp (D : Driver) (s : Driver.Site) :
    (D.withSite s).sp = D.sp := rfl

private theorem withSite_other (D : Driver) (s : Driver.Site) :
    (D.withSite s).other = s.other := rfl

private theorem byteRootSite_other_saved (s₀ : ByteEval.State) (fl : ByteEval.Flags) (xmms : XMMRegisters)
    (zmms : ZMMRegisters) {g : GPR} (hg : g ∈ SysV.calleeSaved) :
    (byteRootSite ce s₀ fl xmms zmms).other g = s₀.core.registers g := by
  simp [SysV.calleeSaved] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [byteRootSite, Registers.set]

/-- The file, kept by a call under either driver. -/
theorem byte_fileAt_frame (s₀ : ByteEval.State) {bytes : Word → UInt8}
    (hb : ∀ i < ce.bytes.size, bytes (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {m : Memory} (hfr : ∀ a, (byteInitDriver ce s₀).mapped a = false → m.bytes a = bytes a) :
    FileAt ce m := by
  intro i hi
  obtain ⟨-, -, -, -, -, -, hB7⟩ := byteBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  rw [hfr (UInt64.ofNat (fileBase + i)) (byteDriver_unmapped ce s₀ (.inl (by rw [toNat_small (by omega)]; omega)))]
  exact hb i hi

/-! ## The root's call (blocks 10–12) -/

/-- **From `callRoot` (block 10)** with the cells built (`bytes'`, the list's word `w` in `rdx`):
the root's arguments, its call lifted from the per-call model at its own site, and the shell's
handling of each outcome. -/
theorem byte_root_call {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8} {k : Nat}
    {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    {w : Word} {bytes' : Word → UInt8}
    (hcb : ∀ fl xmms zmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r bs k =
      (rootCallWords (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r [w] bytes' k).map
        fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)).linked.observe r v'.1 v'.2)
    (hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]!)
    {c : Core} {fl : ByteEval.Flags}
    (hmem : c.memory.bytes = bytes') (hrdx : c.readReg .rdx = w)
    (hsaved : ∀ g ∈ SysV.calleeSaved, c.readReg g = s₀.core.registers g)
    {n : Nat} (hn : n ≤ k) {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, baddr ce 10 0, fl⟩ σ) :
    AfterInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hD1 := byteInitDriver_ok ce s₀
  have hD2 := byteRootDriver_ok ce s₀ fl c.xmms c.zmms
  have hnil := byte_nil ce hroot0 hrm bs (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms) hD1 hD2
  have hmk : ∀ out, CallMatches input.result
      (callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)) r bs k) out →
      objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs out :=
    fun out hm => ⟨byteInitDriver ce s₀, byteRootSite ce s₀ fl c.xmms c.zmms, r, k, hroot0, hD1, hD2, hm⟩
  obtain ⟨text, htext, htw, hfit⟩ := byte_file_text ce
  have hc14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (hsaved .r14 (by simp [SysV.calleeSaved])).trans hr14
  have hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved .r13 (by simp [SysV.calleeSaved])).trans hr13
  -- block 10: the root's arguments
  have e0 := bstep_movR ce (b := 10) (j := 0) (by decide) (d := .rdi) (s := .r14)
    (by rw [BBk.block_callRoot]; rfl) c fl
  let k0 := c.setReg .rdi (c.readReg .r14)
  have e1 := bstep_movR ce (b := 10) (j := 1) (by decide) (d := .rsi) (s := .rdx)
    (by rw [BBk.block_callRoot]; rfl) k0 fl
  let k1 := k0.setReg .rsi (k0.readReg .rdx)
  have e2 := bstep_movI ce (b := 10) (j := 2) (by decide) (r := .rdx) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k1 fl
  let k2 := k1.setReg .rdx (UInt64.ofNat 0)
  have e3 := bstep_movI ce (b := 10) (j := 3) (by decide) (r := .rcx) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k2 fl
  let k3 := k2.setReg .rcx (UInt64.ofNat 0)
  have e4 := bstep_movI ce (b := 10) (j := 4) (by decide) (r := .r8) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k3 fl
  let k4 := k3.setReg .r8 (UInt64.ofNat 0)
  have e5 := bstep_movI ce (b := 10) (j := 5) (by decide) (r := .r9) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k4 fl
  let k5 := k4.setReg .r9 (UInt64.ofNat 0)
  have e6 := bstep_movI ce (b := 10) (j := 6) (by decide) (r := .r10) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k5 fl
  let k6 := k5.setReg .r10 (UInt64.ofNat 0)
  have e7 := bstep_movI ce (b := 10) (j := 7) (by decide) (r := .r11) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k6 fl
  let k7 := k6.setReg .r11 (UInt64.ofNat 0)
  have e8 := bstep_movI ce (b := 10) (j := 8) (by decide) (r := .rax) (v := 0)
    (by rw [BBk.block_callRoot]; rfl) k7 fl
  let k8 := k7.setReg .rax (UInt64.ofNat 0)
  have e9 := bstep_movR ce (b := 10) (j := 9) (by decide) (d := .rsp) (s := .r13)
    (by rw [BBk.block_callRoot]; rfl) k8 fl
  let k9 := k8.setReg .rsp (k8.readReg .r13)
  have hrun : ByteEval.run ce.bytes fetchBase 10 ⟨c, baddr ce 10 0, fl⟩ = .ok ⟨k9, baddr ce 10 10, fl⟩ :=
    run_comp (run_one e0) (run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7)
      (run_comp (run_one e8) (run_one e9)))))))))
  -- the root's call, at its own site
  obtain ⟨off, hoff, hcalls⟩ := bcallsTo ce (b := 10) (j := 10) (by decide)
    (by rw [BBk.block_callRoot]; rfl) (s := ⟨k9, baddr ce 10 10, fl⟩) rfl
  have hAt : AtCall ce.bytes input.object r.symbol ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms))
      [w] bytes' ⟨k9, baddr ce 10 10, fl⟩ := by
    refine ⟨⟨off, by rw [hrm.1]; exact hoff, hcalls⟩, ?_, ?_, ?_, hmem, rfl, rfl, rfl⟩
    · show UInt64.ofNat (byteAddr ce 10 11) = baddr ce 10 10 + 5
      exact (next_addr (p := byteShellOf ce) (origin := ce.plan.placement.shellOffset) (b := 10)
        (j := 10) (i := .callExport input.root) (by rw [BBk.block_callRoot]; rfl)).symm
    · intro g hg
      cases g with
      | rsp => exact absurd rfl hg
      | rdi => exact (show k9.readReg .rdi = c.readReg .r14 from rfl).trans hc14
      | rsi => exact (show k9.readReg .rsi = c.readReg .rdx from rfl).trans hrdx
      | rdx => rfl
      | rcx => rfl
      | r8 => rfl
      | r9 => rfl
      | r10 => rfl
      | r11 => rfl
      | rax => rfl
      | rbx => exact (show k9.readReg .rbx = c.readReg .rbx from rfl).trans (hsaved .rbx (by simp [SysV.calleeSaved]))
      | rbp => exact (show k9.readReg .rbp = c.readReg .rbp from rfl).trans (hsaved .rbp (by simp [SysV.calleeSaved]))
      | r12 => exact (show k9.readReg .r12 = c.readReg .r12 from rfl).trans (hsaved .r12 (by simp [SysV.calleeSaved]))
      | r13 => exact (show k9.readReg .r13 = c.readReg .r13 from rfl).trans (hsaved .r13 (by simp [SysV.calleeSaved]))
      | r14 => exact (show k9.readReg .r14 = c.readReg .r14 from rfl).trans (hsaved .r14 (by simp [SysV.calleeSaved]))
      | r15 => exact (show k9.readReg .r15 = c.readReg .r15 from rfl).trans (hsaved .r15 (by simp [SysV.calleeSaved]))
    · exact ((show k9.readReg .rsp = c.readReg .r13 from rfl).trans hc13).trans (byte_sp_add8 ce s₀).symm
  have hli := hAt.lifts htext htw hfit hD2 rfl k
  have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)) r bs k =
      (ObjectEval.call input.object r.symbol ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).base
        (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).core [w] bytes')
        ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).flags k).map
        fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)).linked.observe r v'.1 v'.2 :=
    hcb fl c.xmms c.zmms
  have hfileR : ∀ {m : Memory},
      (∀ a, ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).mapped a = false → m.bytes a = bytes' a) →
      FileAt ce m :=
    fun hfr => byte_fileAt_frame ce s₀ hfileB (fun a ha => hfr a (by rw [withSite_mapped]; exact ha))
  have hspR : ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).sp + 8 =
      UInt64.ofNat input.layout.stackTop := by
    rw [withSite_sp]; exact byte_sp_add8 ce s₀
  have hsavedR : ∀ {s' : ByteEval.State} {g : GPR}, g ∈ SysV.calleeSaved →
      s'.core.readReg g = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).other g →
      s'.core.readReg g = s₀.core.readReg g := fun hg h =>
    h.trans ((congrFun (withSite_other _ _) _).trans (byteRootSite_other_saved ce s₀ fl c.xmms c.zmms hg))
  rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
  · exact hnil
  cases hres : ObjectEval.call input.object r.symbol ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).base
      (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).core [w] bytes')
      ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms c.zmms)).flags k with
  | timeout =>
    rw [hres] at hli hcall
    rcases hli with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨hle, -⟩
      · exact .inr (.inr (.inr (.inl ⟨hmk .timeout hcall, rfl⟩)))
      · omega
    · rw [TraceN.nil_of_faults hf ht1]
      exact .inr (.inr (.inr (.inl ⟨hmk .timeout hcall, rfl⟩)))
  | stuck =>
    rw [hres] at hcall
    exact .inr (.inr (.inr (.inr (hmk .stuck hcall))))
  | trap =>
    rw [hres] at hli hcall
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, writeSeq_nil 2 _ _⟩))
      have hrep := byte_back_fail ce (b := 10) (j := 11) (next := 11) (.inr ⟨rfl, rfl, rfl⟩) (status := 4)
        (by decide) (by decide) hret.rip (hret.rsp.trans hspR)
        ((hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13)
        hret.rax (hfileR hret.frame) ht2
      have hm4 : failMessage (UInt64.ofNat 4) = Message.trap := by decide
      rw [hm4] at hrep
      exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]
      exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, writeSeq_nil 2 _ _⟩))
  | resource f =>
    rw [hres] at hli hcall
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · cases f with
        | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
        | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, writeSeq_nil 2 _ _⟩))
        | natOverflow =>
          exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, writeSeq_nil 2 _ _⟩))
      have hsp' := hret.rsp.trans hspR
      have hr13' := (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13
      have hfile' := hfileR hret.frame
      cases f with
      | heap =>
        have hrep := byte_back_fail ce (b := 10) (j := 11) (next := 11) (.inr ⟨rfl, rfl, rfl⟩) (status := 1)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 1) = Message.heap := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, hrep⟩))
      | stack =>
        have hrep := byte_back_fail ce (b := 10) (j := 11) (next := 11) (.inr ⟨rfl, rfl, rfl⟩) (status := 2)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 2) = Message.stack := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, hrep⟩))
      | natOverflow =>
        have hrep := byte_back_fail ce (b := 10) (j := 11) (next := 11) (.inr ⟨rfl, rfl, rfl⟩) (status := 3)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 3) = Message.natOverflow := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]
      cases f with
      | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
      | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, writeSeq_nil 2 _ _⟩))
      | natOverflow =>
        exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, writeSeq_nil 2 _ _⟩))
  | ok v =>
    obtain ⟨w', mem'⟩ := v
    rw [hres] at hli hcall
    rcases hli with ⟨m', s', -, hr', hret, hrdx', hbytes', -, -⟩ | hf
    · have hobsEq : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)) r bs k =
          .ok ((linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)).linked.observe r w' mem') :=
        hcall
      have hfile' := hfileR hret.frame
      have hrbp' : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
        (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .rbp (by simp [SysV.calleeSaved]))).trans hrbp
      have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
        (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13
      have hsp' : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop :=
        hret.rsp.trans hspR
      have hc10 : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
        rw [hsp', hr13']; simp [Condition.holds]
      obtain ⟨f10, e10⟩ := brun_cmpR ce (b := 10) (j := 11) (by decide) (by rw [BBk.block_callRoot]; rfl)
        (by rw [BBk.block_callRoot]) s'.core s'.flags hc10
      have hrip' : s'.rip = baddr ce 10 11 := hret.rip
      have e10' : ByteEval.run ce.bytes fetchBase 3 s' = .ok ⟨s'.core, baddr ce 11 0, f10⟩ := by
        rw [show s' = ⟨s'.core, baddr ce 10 11, s'.flags⟩ from by rw [← hrip']]; exact e10
      have e11 := bstep_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
        (by rw [BBk.block_rootBack]; rfl) s'.core f10
      let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
      have hax0 : (c11.readReg .rax != 0) = false := by
        change (s'.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
      obtain ⟨f12, e12⟩ := brun_ifNz ce (b := 11) (j := 1) (by decide) (by rw [BBk.block_rootBack]; rfl)
        (by rw [BBk.block_rootBack]) c11 f10 hax0
      have hto12 := run_comp hr' (run_comp e10' (run_comp (run_one e11) e12))
      let obsOpt := (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms c.zmms)).linked.observe r w' mem'
      have hvalidObs : (w'.toNat % 2 = 1 ∧ (match input.result with | .nat => True | .enum k => w'.toNat / 2 < k)) →
          PlainCallMatches input.result (.ok obsOpt) (.value (w'.toNat / 2)) := by
        intro hv
        have hwlt : w'.toNat < 2 ^ 64 := w'.toBitVec.isLt
        obtain ⟨_, _, htyM⟩ := hrm
        cases hkind : input.result with
        | nat =>
          rw [hkind] at htyM
          obtain ⟨sig, hty⟩ := htyM
          have hobs : obsOpt = some (.nat (w'.toNat / 2)) := by
            show Linked.observe _ r w' mem' = _
            unfold Linked.observe; rw [hty]
            exact (readback_nat_iff sig _ _ w').1 hv.1
          exact ⟨by rw [hobs], by omega⟩
        | enum cnt =>
          rw [hkind] at htyM hv
          obtain ⟨sig, idx, ctors, hty, hinds, hlen, hemp⟩ := htyM
          have hobs : obsOpt = some (.ctor (w'.toNat / 2) []) := by
            show Linked.observe _ r w' mem' = _
            unfold Linked.observe; rw [hty]
            exact (readback_enum_iff hinds hlen hemp _ _ w').1 hv
          exact ⟨by rw [hobs], hv.2⟩
      have hbadObs : ¬ (w'.toNat % 2 = 1 ∧ (match input.result with | .nat => True | .enum k => w'.toNat / 2 < k)) →
          PlainCallMatches input.result (.ok obsOpt) .notValue := by
        intro hnot
        obtain ⟨_, _, htyM⟩ := hrm
        cases hkind : input.result with
        | nat =>
          rw [hkind] at htyM hnot
          obtain ⟨sig, hty⟩ := htyM
          have hobs : obsOpt = none := by
            show Linked.observe _ r w' mem' = _
            unfold Linked.observe; rw [hty]
            exact (readback_nat_iff sig _ _ w').2 (fun h => hnot ⟨h, trivial⟩)
          exact .inl (by rw [hobs])
        | enum cnt =>
          rw [hkind] at htyM hnot
          obtain ⟨sig, idx, ctors, hty, hinds, hlen, hemp⟩ := htyM
          have hobs : obsOpt = none := by
            show Linked.observe _ r w' mem' = _
            unfold Linked.observe; rw [hty]
            exact (readback_enum_iff hinds hlen hemp _ _ w').2 hnot
          exact .inl (by rw [hobs])
      by_cases hv : w'.toNat % 2 = 1 ∧ (match input.result with | .nat => True | .enum k => w'.toNat / 2 < k)
      · have hvB : plainResultOk input.result w' = true := by
          unfold plainResultOk
          cases hrk : input.result with
          | nat => simp [hrk] at hv; simp [hv]
          | enum k => simp [hrk] at hv; simp [hv.1, hv.2]
        rcases TraceN.through hto12 ht1 with rfl | ⟨-, ht12⟩
        · exact .inl ⟨w'.toNat / 2, hmk (.value (w'.toNat / 2)) (by rw [hobsEq]; exact hvalidObs hv),
            writeSeq_nil 1 0 _⟩
        have hres12 := byte_result_path ce (core := c11) (fl := f12) hrbp' rfl hfile' ht12
        have hdxW : c11.readReg .rdx = w' := hrdx'
        simp only [hdxW, hvB, ↓reduceIte] at hres12
        exact .inl ⟨w'.toNat / 2, hmk (.value (w'.toNat / 2)) (by rw [hobsEq]; exact hvalidObs hv), hres12⟩
      · have hvB : plainResultOk input.result w' = false := by
          unfold plainResultOk
          cases hrk : input.result with
          | nat => simp [hrk] at hv; simp [hv]
          | enum k =>
            simp only [hrk] at hv
            by_cases h1 : w'.toNat % 2 = 1
            · have h2 : ¬ (w'.toNat / 2 < k) := fun hlt => hv ⟨h1, hlt⟩
              simp [h1, h2]
            · simp [h1]
        rcases TraceN.through hto12 ht1 with rfl | ⟨-, ht12⟩
        · exact .inr (.inl ⟨hmk .notValue (by rw [hobsEq]; exact hbadObs hv), writeSeq_nil 2 _ _⟩)
        have hres12 := byte_result_path ce (core := c11) (fl := f12) hrbp' rfl hfile' ht12
        have hdxW : c11.readReg .rdx = w' := hrdx'
        simp only [hdxW, hvB, Bool.false_eq_true, ↓reduceIte] at hres12
        exact .inr (.inl ⟨hmk .notValue (by rw [hobsEq]; exact hbadObs hv), hres12⟩)
    · rw [TraceN.nil_of_faults hf ht1]
      exact hnil

/-! ## From `cx_init`'s return to the root's call (blocks 8–9, 23–32) -/

/-- **After `cx_init` returned status 0** with the bytes `mem0`: back to the shell (block 8's
compare, block 9), the builder (`byte_build`), and the root's call (`byte_root_call`), or the
`heap` report when `layList` refuses. -/
theorem byte_after_init {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    (hlen : bs.length < inputCap input.layout) {k : Nat} {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr12 : s₀.core.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : s₀.core.readReg .r15 = UInt64.ofNat bs.length)
    (hinitBytesEq : (byteInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    (hbuf0 : BufferHolds input s₀.core.memory bs) (hfile0 : FileAt ce s₀.core.memory)
    {mem0 : Word → UInt8}
    (hcb : ∀ fl xmms zmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r bs k =
      afterInit (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) (byteInitDriver ce s₀)
        r bs k mem0)
    {s₁ : ByteEval.State}
    (hret : Returned (byteInitDriver ce s₀) (byteInitDriver ce s₀).initBytes 0 s₁)
    (hbytes : s₁.core.memory.bytes = mem0)
    {n : Nat} (hn : n ≤ k) {σ : List Sys} (ht : TraceN ce.bytes n s₁ σ) :
    AfterInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := byteLayout_numbers ce
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := byteBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hD1 := byteInitDriver_ok ce s₀
  have hnil := byte_nil ce hroot0 hrm bs (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags) hD1
    (byteRootDriver_ok ce s₀ s₀.flags)
  have hmk : ∀ out, CallMatches input.result
      (callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags)) r bs k) out →
      objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs out :=
    fun out hm => ⟨byteInitDriver ce s₀, byteRootSite ce s₀ s₀.flags, r, k, hroot0, hD1,
      byteRootDriver_ok ce s₀ s₀.flags, hm⟩
  have hsaved1 : ∀ g ∈ SysV.calleeSaved, s₁.core.readReg g = s₀.core.registers g := hret.saved
  have hsp1 : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hret.rsp.trans (byte_sp_add8 ce s₀)
  have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved1 .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hfile1 : FileAt ce s₁.core.memory :=
    byte_fileAt_frame ce s₀ (by rw [hinitBytesEq]; exact hfile0) hret.frame
  -- block 8's compare (equal), block 9 (`rsp`, status 0) to the builder
  have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
    rw [hsp1, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := brun_cmpR ce (b := 8) (j := 10) (by decide) (by rw [BBk.block_callInit]; rfl)
    (by rw [BBk.block_callInit]) s₁.core s₁.flags hc8
  have hrip1 : s₁.rip = baddr ce 8 10 := hret.rip
  have e1' : ByteEval.run ce.bytes fetchBase 3 s₁ = .ok ⟨s₁.core, baddr ce 9 0, f1⟩ := by
    rw [show s₁ = ⟨s₁.core, baddr ce 8 10, s₁.flags⟩ from by rw [← hrip1]]; exact e1
  have e2 := bstep_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [BBk.block_initBack]; rfl) s₁.core f1
  let c9 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c9.readReg .rax != 0) = false := by
    change (s₁.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
  obtain ⟨f2, e3⟩ := brun_ifNz ce (b := 9) (j := 1) (by decide) (by rw [BBk.block_initBack]; rfl)
    (by rw [BBk.block_initBack]) c9 f1 hax0
  have hpre := run_comp e1' (run_comp (run_one e2) e3)
  rcases TraceN.through hpre ht with rfl | ⟨hle9, ht9⟩
  · exact hnil
  -- the builder
  have hr12' : c9.readReg .r12 = UInt64.ofNat (inputBase input.layout) :=
    (show c9.readReg .r12 = s₁.core.readReg .r12 from rfl).trans
      ((hsaved1 .r12 (by simp [SysV.calleeSaved])).trans hr12)
  have hr14' : c9.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (show c9.readReg .r14 = s₁.core.readReg .r14 from rfl).trans
      ((hsaved1 .r14 (by simp [SysV.calleeSaved])).trans hr14)
  have hr15' : c9.readReg .r15 = UInt64.ofNat bs.length :=
    (show c9.readReg .r15 = s₁.core.readReg .r15 from rfl).trans
      ((hsaved1 .r15 (by simp [SysV.calleeSaved])).trans hr15)
  have hbuf9 : ∀ j < bs.length, c9.memory.bytes (UInt64.ofNat (inputBase input.layout + j)) = bs[j]! := by
    intro j hj
    show s₁.core.memory.bytes _ = _
    rw [hret.frame (UInt64.ofNat (inputBase input.layout + j)) (byteDriver_unmapped ce s₀ (.inr (by rw [toNat_small (by omega)]; omega))),
      hinitBytesEq]
    exact hbuf0 j hj
  have hbuild := byte_build ce (D := byteInitDriver ce s₀) rfl rfl hlen (c := c9) (fl := f2)
    hr12' hr14' hr15' hbuf9
  have hc9mem : c9.memory.bytes = mem0 := hbytes
  rw [hc9mem] at hbuild
  cases hlay : layList (byteInitDriver ce s₀) mem0 bs with
  | none =>
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags))
        r bs k = .resource .heap := by
      rw [hcb]; exact afterInit_none hlay
    rcases hbuild.1 hlay with ⟨m, c', fl', hr, hm⟩ | ⟨m, hf⟩
    · rcases TraceN.through hr ht9 with rfl | ⟨-, ht'⟩
      · exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
      have hfile' : FileAt ce c'.memory := by rw [hm]; exact hfile1
      exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall,
        byte_report_path ce .heap (core := c') (fl := fl') hfile' ht'⟩))
    · rw [TraceN.nil_of_faults hf ht9]
      exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
  | some p =>
    obtain ⟨bytes', w⟩ := p
    have hcb' : ∀ fl xmms zmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r bs k =
        (rootCallWords (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r [w] bytes' k).map
          fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)).linked.observe r v'.1 v'.2 :=
      fun fl xmms zmms => by rw [hcb]; exact afterInit_some hlay
    have hfileB : ∀ i < ce.bytes.size, bytes' (UInt64.ofNat (fileBase + i)) = ce.bytes[i]! := by
      intro i hi
      have hreg : (byteInitDriver ce s₀).region.toNat = input.layout.regionStart := toNat_small (by omega)
      have hsz : (byteInitDriver ce s₀).size.toNat = heap input.layout := toNat_small (by omega)
      rw [layList_low (a := UInt64.ofNat (fileBase + i)) (by rw [hreg, hsz]; omega) hlay (by rw [hreg, toNat_small (by omega)]; omega),
        ← hbytes]
      exact hfile1 i hi
    rcases hbuild.2 bytes' w hlay with ⟨m, c', fl', hr, hmem', hrdx', hkept⟩ | ⟨m, hf⟩
    · rcases TraceN.through hr ht9 with rfl | ⟨hle, ht10⟩
      · exact hnil
      have hsaved' : ∀ g ∈ SysV.calleeSaved, c'.readReg g = s₀.core.registers g := by
        intro g hg
        have hgs := hsaved1 g hg
        simp [SysV.calleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hkept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      exact byte_root_call ce hroot0 hrm hrbp hr13 hr14 hcb' hfileB hmem' hrdx' hsaved' (by omega) ht10
    · rw [TraceN.nil_of_faults hf ht9]
      exact hnil

/-- **`cx_init`'s call** (from block 8's `call`, the state `s₀`): lifted from the per-call
model, each outcome as `callBytes` makes it; status 0 continues with `byte_after_init`. -/
theorem byte_from_initCall_at {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    (hlen : bs.length < inputCap input.layout) {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr12 : s₀.core.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : s₀.core.readReg .r15 = UInt64.ofNat bs.length)
    (hinitBytesEq : (byteInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    (hbuf0 : BufferHolds input s₀.core.memory bs) (hfile0 : FileAt ce s₀.core.memory)
    (hAtInit : AtCall ce.bytes input.object Rt.Procs.initSymbol (byteInitDriver ce s₀)
      [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget] (byteInitDriver ce s₀).initBytes s₀)
    {k : Nat} {σ : List Sys} (ht1 : TraceN ce.bytes k s₀ σ) :
    AfterInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  have hD1 := byteInitDriver_ok ce s₀
  obtain ⟨text, htext, htw, hfit⟩ := byte_file_text ce
  have hli := hAtInit.lifts htext htw hfit hD1 rfl k
  have hnil := byte_nil ce hroot0 hrm bs (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags) hD1
    (byteRootDriver_ok ce s₀ s₀.flags)
  have hmk : ∀ out, CallMatches input.result
      (callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags)) r bs k) out →
      objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs out :=
    fun out hm => ⟨byteInitDriver ce s₀, byteRootSite ce s₀ s₀.flags, r, k, hroot0, hD1,
      byteRootDriver_ok ce s₀ s₀.flags, hm⟩
  have hcb : ∀ fl xmms zmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms)) r bs k =
      (ObjectEval.call input.object Rt.Procs.initSymbol (byteInitDriver ce s₀).base
        ((byteInitDriver ce s₀).core [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget]
          (byteInitDriver ce s₀).initBytes) (byteInitDriver ce s₀).flags k).bind
        fun v => afterInit (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms zmms))
          (byteInitDriver ce s₀) r bs k v.2.bytes :=
    fun _ _ _ => rfl
  have hfileI : ∀ {m : Memory}, (∀ a, (byteInitDriver ce s₀).mapped a = false →
      m.bytes a = (byteInitDriver ce s₀).initBytes a) → FileAt ce m :=
    fun hfr => byte_fileAt_frame ce s₀ (by rw [hinitBytesEq]; exact hfile0) hfr
  cases hi : ObjectEval.call input.object Rt.Procs.initSymbol (byteInitDriver ce s₀).base
      ((byteInitDriver ce s₀).core [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget]
        (byteInitDriver ce s₀).initBytes) (byteInitDriver ce s₀).flags k with
  | timeout =>
    rw [hi] at hli
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags))
        r bs k = .timeout := by rw [hcb, hi] <;> rfl
    rcases hli with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨hle, -⟩
      · exact .inr (.inr (.inr (.inl ⟨hmk .timeout hcall, rfl⟩)))
      · omega
    · rw [TraceN.nil_of_faults hf ht1]
      exact .inr (.inr (.inr (.inl ⟨hmk .timeout hcall, rfl⟩)))
  | stuck =>
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags))
        r bs k = .stuck := by rw [hcb, hi] <;> rfl
    exact .inr (.inr (.inr (.inr (hmk .stuck hcall))))
  | trap =>
    rw [hi] at hli
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags))
        r bs k = .trap := by rw [hcb, hi] <;> rfl
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, writeSeq_nil 2 _ _⟩))
      have hrep := byte_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 4)
        (by decide) (by decide) hret.rip (hret.rsp.trans (byte_sp_add8 ce s₀))
        ((hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13) hret.rax (hfileI hret.frame) ht2
      have hm4 : failMessage (UInt64.ofNat 4) = Message.trap := by decide
      rw [hm4] at hrep
      exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]
      exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hcall, writeSeq_nil 2 _ _⟩))
  | resource f =>
    rw [hi] at hli
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags))
        r bs k = .resource f := by rw [hcb, hi] <;> rfl
    rcases hli with ⟨m', s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht1 with rfl | ⟨-, ht2⟩
      · cases f with
        | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
        | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, writeSeq_nil 2 _ _⟩))
        | natOverflow =>
          exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, writeSeq_nil 2 _ _⟩))
      have hsp' := hret.rsp.trans (byte_sp_add8 ce s₀)
      have hr13' := (hret.saved .r13 (by simp [SysV.calleeSaved])).trans hr13
      have hfile' := hfileI hret.frame
      cases f with
      | heap =>
        have hrep := byte_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 1)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 1) = Message.heap := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, hrep⟩))
      | stack =>
        have hrep := byte_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 2)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 2) = Message.stack := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, hrep⟩))
      | natOverflow =>
        have hrep := byte_back_fail ce (b := 8) (j := 10) (next := 9) (.inl ⟨rfl, rfl, rfl⟩) (status := 3)
          (by decide) (by decide) hret.rip hsp' hr13' hret.rax hfile' ht2
        have hm : failMessage (UInt64.ofNat 3) = Message.natOverflow := by decide
        rw [hm] at hrep
        exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, hrep⟩))
    · rw [TraceN.nil_of_faults hf ht1]
      cases f with
      | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hcall, writeSeq_nil 2 _ _⟩))
      | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hcall, writeSeq_nil 2 _ _⟩))
      | natOverflow =>
        exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hcall, writeSeq_nil 2 _ _⟩))
  | ok v =>
    obtain ⟨w0, mem0⟩ := v
    rw [hi] at hli
    rcases hli with ⟨m₁, s₁, hm₁, hr₁, hret₁, -, hb₁, -, -⟩ | hf
    · rcases TraceN.through hr₁ ht1 with rfl | ⟨hle, ht'⟩
      · exact hnil
      exact byte_after_init ce hroot0 hrm hlen hrbp hr12 hr13 hr14 hr15 hinitBytesEq hbuf0 hfile0
        (mem0 := mem0.bytes) (fun fl xmms zmms => by rw [hcb fl xmms zmms, hi] <;> rfl) hret₁ hb₁ (Nat.sub_le _ _) ht'
    · rw [TraceN.nil_of_faults hf ht1]
      exact hnil

/-! ## From `callInit` (block 8) -/

/-- **From `callInit` (block 8) at the end of the input `bs`**: the budget's store and the
registers of `cx_init`'s call, then `byte_from_initCall_at`. -/
theorem byte_from_callInit {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r) {bs : List UInt8}
    {core : Core} {fl : ByteEval.Flags}
    (hregs : ReadRegs input core bs.length) (hbuf : BufferHolds input core.memory bs)
    (hfile : FileAt ce core.memory) (hlen : bs.length < inputCap input.layout)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, baddr ce 8 0, fl⟩ σ) :
    AfterInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs σ := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := byteLayout_numbers ce
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := byteBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  -- block 8 instructions 0..8: the budget's store, then `cx_init`'s registers
  have e0 := bstep_movI ce (b := 8) (j := 0) (by decide) (r := .rax) (v := input.layout.budget)
    (by rw [BBk.block_callInit]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat input.layout.budget)
  let sDummy : ByteEval.State := ⟨core, baddr ce 8 9, fl⟩
  have hnil := byte_nil ce hroot0 hrm bs (byteInitDriver ce sDummy) (byteRootSite ce sDummy fl)
    (byteInitDriver_ok ce sDummy) (byteRootDriver_ok ce sDummy fl)
  rcases TraceN.through (run_one e0) ht with rfl | ⟨-, ht0⟩
  · exact hnil
  rcases bstep_store64 ce (b := 8) (j := 1) (by decide) (by rw [BBk.block_callInit]; rfl) c0 fl with
    ⟨mem1, hw1, e1⟩ | ⟨_, efault⟩
  · let c1 : Core := { c0 with memory := mem1 }
    have e2 := bstep_movR ce (b := 8) (j := 2) (by decide) (d := .rdi) (s := .r14)
      (by rw [BBk.block_callInit]; rfl) c1 fl
    rw [show c1.readReg .r14 = UInt64.ofNat input.layout.regionStart from hregs.r14] at e2
    let c2 := c1.setReg .rdi (UInt64.ofNat input.layout.regionStart)
    have e3 := bstep_movI ce (b := 8) (j := 3) (by decide) (r := .rsi) (v := heap input.layout)
      (by rw [BBk.block_callInit]; rfl) c2 fl
    let c3 := c2.setReg .rsi (UInt64.ofNat (heap input.layout))
    have e4 := bstep_movI ce (b := 8) (j := 4) (by decide) (r := .rdx) (v := input.layout.budget)
      (by rw [BBk.block_callInit]; rfl) c3 fl
    let c4 := c3.setReg .rdx (UInt64.ofNat input.layout.budget)
    have e5 := bstep_movI ce (b := 8) (j := 5) (by decide) (r := .rcx) (v := 0)
      (by rw [BBk.block_callInit]; rfl) c4 fl
    let c5 := c4.setReg .rcx (UInt64.ofNat 0)
    have e6 := bstep_movI ce (b := 8) (j := 6) (by decide) (r := .r8) (v := 0)
      (by rw [BBk.block_callInit]; rfl) c5 fl
    let c6 := c5.setReg .r8 (UInt64.ofNat 0)
    have e7 := bstep_movI ce (b := 8) (j := 7) (by decide) (r := .r9) (v := 0)
      (by rw [BBk.block_callInit]; rfl) c6 fl
    let c7 := c6.setReg .r9 (UInt64.ofNat 0)
    have e8 := bstep_movR ce (b := 8) (j := 8) (by decide) (d := .rsp) (s := .r13)
      (by rw [BBk.block_callInit]; rfl) c7 fl
    rw [show c7.readReg .r13 = UInt64.ofNat input.layout.stackTop from hregs.r13] at e8
    let c8 := c7.setReg .rsp (UInt64.ofNat input.layout.stackTop)
    have hrun8 := run_comp (run_one e1) (run_comp (run_one e2) (run_comp (run_one e3)
      (run_comp (run_one e4) (run_comp (run_one e5) (run_comp (run_one e6) (run_comp (run_one e7)
        (run_one e8)))))))
    rcases TraceN.through hrun8 ht0 with rfl | ⟨-, ht1⟩
    · exact hnil
    let s₀ : ByteEval.State := ⟨c8, baddr ce 8 9, fl⟩
    have hmem1Eq : mem1 = core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16)
        (UInt64.ofNat input.layout.budget) := by
      have heval : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + 16 := by
        rw [eval_at c0 .r14 (by decide)]; exact congrArg (· + 16) hregs.r14
      rw [heval] at hw1; exact write?_ok hw1
    have hinitBytesEq : (byteInitDriver ce s₀).initBytes = s₀.core.memory.bytes := by
      unfold Driver.initBytes
      rw [byteInitDriver_ctx_sub48 ce s₀]
      funext a
      have hbud : (byteInitDriver ce s₀).budget = UInt64.ofNat input.layout.budget := rfl
      have hinit : (byteInitDriver ce s₀).init = mem1.bytes := rfl
      change _ = mem1.bytes a
      rw [hbud, hinit, hmem1Eq]
      exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
        (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
    have hapart : ∀ x, x < 2 ^ 47 → (x < input.layout.regionStart ∨ input.layout.regionStart + 24 ≤ x) →
        mem1.bytes (UInt64.ofNat x) = core.memory.bytes (UInt64.ofNat x) := by
      intro x hx hxr
      rw [hmem1Eq, write_bytes_apart]
      intro j hj heq
      simp [Width.bytes] at hj
      have h1 := congrArg UInt64.toNat heq
      rw [show (16 : Word) = UInt64.ofNat 16 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, toNat_small (by omega), toNat_small (by omega)] at h1
      omega
    have hbuf0 : BufferHolds input s₀.core.memory bs := by
      intro j hj
      change mem1.bytes _ = _
      rw [hapart (inputBase input.layout + j) (by omega) (.inr (by omega))]
      exact hbuf j hj
    have hfile0 : FileAt ce s₀.core.memory := by
      intro i hi
      change mem1.bytes _ = _
      rw [hapart (fileBase + i) (by omega) (.inl (by omega))]
      exact hfile i hi
    obtain ⟨offInit, hoffInit, hcallsInit⟩ := bcallsTo ce (b := 8) (j := 9) (by decide)
      (by rw [BBk.block_callInit]; rfl) (s := s₀) rfl
    have hAtInit : AtCall ce.bytes input.object Rt.Procs.initSymbol (byteInitDriver ce s₀)
        [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget] (byteInitDriver ce s₀).initBytes s₀ := by
      refine ⟨⟨offInit, hoffInit, hcallsInit⟩, ?_, ?_, ?_, hinitBytesEq.symm, rfl, rfl, rfl⟩
      · show UInt64.ofNat (byteAddr ce 8 10) = baddr ce 8 9 + 5
        exact (next_addr (p := byteShellOf ce) (origin := ce.plan.placement.shellOffset) (b := 8)
          (j := 9) (i := .callExport initSymbol) (by rw [BBk.block_callInit]; rfl)).symm
      · intro reg hreg
        cases reg <;> simp [Driver.core, Driver.regs, byteInitDriver, bytesDriverAt, Layout.driverAt, s₀,
          c8, c7, c6, c5, c4, c3, c2, c1, c0, Core.readReg, Core.setReg, Registers.set] at hreg ⊢
      · show c8.readReg .rsp = (byteInitDriver ce s₀).sp + 8
        rw [show c8.readReg .rsp = UInt64.ofNat input.layout.stackTop from rfl]
        exact (byte_sp_add8 ce s₀).symm
    exact byte_from_initCall_at ce hroot0 hrm hlen hregs.rbp hregs.r12 hregs.r13 hregs.r14 hregs.r15
      hinitBytesEq hbuf0 hfile0 hAtInit ht1
  · rw [TraceN.nil_of_step_fault efault ht0]
    exact hnil

/-! ## The theorem -/

/-- **The standard-input shell theorem**: for every executable `X86.Exe.Bytes.writeChecked`
made, run from `Process.Loaded` under `Process.Syscall` and `Process.Step`, every finite trace
of the process satisfies `ByteShows` over the model `callBytes`. -/
theorem byte_shell_sound {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {args : List (List Nat)} {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.bytes s₀ σ) :
    ByteShows (linkedOf input.object roots) ce.plan.placement.textSize input.result
      (fileBase + ce.plan.placement.dataOffset) (inputCap input.layout) args σ := by
  obtain ⟨n, ht0⟩ := Trace.toN hσ
  obtain ⟨hrip0, hfile0, hab0⟩ := hload
  have hrip0' : s₀.rip = baddr ce 0 0 := hrip0.trans (byte_entry_addr ce)
  have ht0' : TraceN ce.bytes n ⟨s₀.core, baddr ce 0 0, s₀.flags⟩ σ := by
    have : s₀ = ⟨s₀.core, baddr ce 0 0, s₀.flags⟩ := by cases s₀; cases hrip0'; rfl
    rwa [← this]
  rcases byte_confine_run ce s₀.core s₀.flags hfile0 ht0' with
    href | hpre | ⟨core2, fl2, n2, σ2, rfl, ht2, hmem2, hrsp2⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  have hab2 : ArgBlock core2.memory (core2.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a) := by
    rw [hmem2, hrsp2]; exact hab0
  have hfile2 : FileAt ce core2.memory := by rw [hmem2]; exact hfile0
  rcases byte_args_run ce hab2 hfile2 ht2 with hcount | ⟨hargs, core3, fl3, n3, ht3, hmem3, hregs3⟩
  · exact .inr (.inr ⟨σ2, rfl, .inl hcount⟩)
  have hfile3 : FileAt ce core3.memory := by rw [hmem3]; exact hfile2
  rcases byte_read_loop ce (inputCap input.layout + 1) [] (by simp) hregs3 (fun j hj => absurd hj (by simp))
      hfile3 (Nat.zero_le _) ht3 with hpre | ⟨out, ρr, ρ', hrd, heq, hrest⟩
  · exact .inr (.inr ⟨σ2, rfl, .inr ⟨hargs, .inl hpre⟩⟩)
  refine .inr (.inr ⟨σ2, rfl, .inr ⟨hargs, .inr ⟨out, ρr, ρ', hrd, heq, ?_⟩⟩⟩)
  cases out with
  | full => exact hrest
  | error => exact hrest
  | eof bs =>
    obtain ⟨core, fl, m, ht, hregs, hbuf, hfile, hlen⟩ := hrest
    exact byte_from_callInit ce hroot0 hrm hregs hbuf hfile hlen ht

end

end IxCC.X86.Exe.Bytes
