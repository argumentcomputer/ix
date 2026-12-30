import IxCC.X86.Exe.Thread.Proof

/-!
# `ThreadShell` `ldmxcsr` Stub ↔ `ByteEval.FpState` Proof Bridge (`IxCC.X86.Exe.Thread.FpBridge`)

Connects `ThreadShell.ldmxcsrStubBytes` (`0F AE 14 24`, loading `0x00001F80`), `TB.start`,
`TB.workerRun`, and all 92 `ThreadShell` blocks directly to `ByteEval.FpState`,
`ByteEval.fpStep`, `ByteEval.fpStep_ldmxcsr`, and `ByteEval.fpRun_lift_run`:

1. **Exact prefix-independent byte decoding of `ldmxcsrStubBytes`** (all 5 instructions, 20 B):
   - `+0`  (`48 83 EC 08`): `sub rsp, 8`
   - `+4`  (`C7 04 24 80 1F 00 00`): `mov dword ptr [rsp], 0x00001F80`
   - `+11` (`0F AE 14 24`): `Decode.decodeAt = none`, `Fp.decodeLdmxcsrAt = some ([rsp], 4)`
   - `+15` (`48 83 C4 08`): `add rsp, 8`
   - `+19` (`C3`): `ret`
2. **Dirty-`MXCSR` Reset Theorem (`ldmxcsrStub_fpRun_sets_defaultMxcsr`)**:
   - Executing the 5 instructions of `ldmxcsrStubBytes` inside ANY ELF image `image` at
     `stubOff` from ANY initial dirty `mxcsr : UInt32` (e.g., `0xFFC0` RZ+FTZ+DAZ) sets
     `FpState.mxcsr = ByteEval.defaultMxcsr` (`0x1F80`), pops `retAddr` into `rip`, advances
     `rsp` by `+8`, preserves EVERY other GPR verbatim, preserves memory permissions, and
     writes zero bytes outside `[rsp - 8 .. rsp - 4)`.
3. **End-to-End 6-Step `call __ixcc_ldmxcsr` + Stub Theorem at `TB.start` & `TB.workerRun`**:
   - On ANY `Shell.Valid (threadShell s)` / `ThreadShell.Certified` image, executing
     instruction `0` (`call __ixcc_ldmxcsr`) followed by the 5-step stub from ANY initial
     dirty `mxcsr : UInt32` returns to instruction `1` with `mxcsr = 0x1F80` and **EVERY**
     GPR (including `rsp`) identical to entry!
   - Chains directly with `start_prologue_byteEval` (`certified_start_to_prctl_fpRun`: 12 steps
     from arbitrary dirty `mxcsr` to `prctl` syscall with `mxcsr = 0x1F80`) and
     `workerRun_trampoline_byteEval` (`certified_workerRun_to_madvise_fpRun`: 24 steps from
     arbitrary dirty `mxcsr` to `TB.workerMadviseHeapCheck` with `mxcsr = 0x1F80`).
4. **Full 92/92 Block Lift onto `ByteEval.FpState` (`all_92_blocks_fpByteEval_verified`)**:
   - Lifts `Thread.Proof.all_92_blocks_byteEval_verified` onto `ByteEval.FpState` via
     `ByteEval.fpRun_lift_run`, proving `mxcsr = 0x1F80` is preserved invariant across every
     block `0..91` of `threadShell s`.

Zero `sorry`, zero `native_decide`, zero custom axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.FpBridge

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof

/-! ## 1. Constant Agreement & `ByteArray` Slice Helpers -/

/-- `ThreadShell.defaultMxcsr` (`0x1F80`) agrees identically with `ByteEval.defaultMxcsr`. -/
theorem defaultMxcsr_eq_byteEval :
    UInt32.ofNat ThreadShell.defaultMxcsr = ByteEval.defaultMxcsr := rfl

private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      unfold ByteArray.toList.loop
      rw [ite_eq_right (show ¬ i < bs.size by omega)]
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
        List.append_nil]
  | k + 1, i, r, h => by
      have hi : i < bs.size := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left hi, byteArray_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

theorem byteArray_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs _ 0 [] rfl]
  simp

private theorem extract_data_toList_eq_take_drop (bs : ByteArray) {off len : Nat}
    (hle : off + len ≤ bs.size) :
    (bs.extract off (off + len)).data.toList = (bs.data.toList.drop off).take len := by
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hlen1 : (bs.extract off (off + len)).data.size = len := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty, Array.size_extract]
    have hsz : bs.data.size = bs.size := rfl
    omega
  have hlen2 : ((bs.data.toList.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    change min len (bs.size - off) = len
    omega
  apply List.ext_getElem (by rw [Array.length_toList, hlen1, hlen2])
  intro i h1 h2
  have hilt : i < len := by omega
  have h1' : i < (bs.extract off (off + len)).data.size := by omega
  simp only [Array.getElem_toList, List.getElem_take, List.getElem_drop]
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
    Array.extract_empty, Array.empty_append, Array.append_empty, Array.getElem_extract]

/-- If `ELFRead.slice image off sub.size = some sub`, then `image.data.toList.drop off`
begins with `sub.data.toList`. -/
theorem slice_eq_some_drop {image sub : ByteArray} {off : Nat}
    (h : ELFRead.slice image off sub.size = some sub) :
    off + sub.size ≤ image.size ∧
    image.data.toList.drop off = sub.data.toList ++ image.data.toList.drop (off + sub.size) := by
  unfold ELFRead.slice at h
  split at h
  · rename_i hle
    have hex : image.extract off (off + sub.size) = sub := Option.some.inj h
    refine ⟨hle, ?_⟩
    have htake : (image.data.toList.drop off).take sub.size = sub.data.toList := by
      rw [← extract_data_toList_eq_take_drop image hle, hex]
    have hsplit := (List.take_append_drop sub.size (image.data.toList.drop off)).symm
    rw [htake, List.drop_drop] at hsplit
    exact hsplit
  · cases h

/-! ## 2. Prefix-Independent Decoding of `ldmxcsrStubBytes` -/

private def rspAddr0 : MemAddr :=
  { base := some .rsp, index := none, scale := .one, displacement := 0 }

private def stubOp0 : Decode.Operation :=
  .op { mn := .sub, w := .w64, form := .MI8, src := .w64 } [.reg .rsp, .imm 8]

private def stubOp4 : Decode.Operation :=
  .op { mn := .mov, w := .w32, form := .MI, src := .w32 } [.mem rspAddr0, .imm 0x1F80]

private def stubOp15 : Decode.Operation :=
  .op { mn := .add, w := .w64, form := .MI8, src := .w64 } [.reg .rsp, .imm 8]

private theorem decode_one_stub0 (rest : List UInt8) :
    Decode.one (0x48 :: 0x83 :: 0xEC :: 0x08 :: rest) = some (stubOp0, rest) := rfl

private theorem decode_one_stub4 (rest : List UInt8) :
    Decode.one (0xC7 :: 0x04 :: 0x24 :: 0x80 :: 0x1F :: 0x00 :: 0x00 :: rest) =
      some (stubOp4, rest) := rfl

private theorem decode_one_stub11_none (rest : List UInt8) :
    Decode.one (0x0F :: 0xAE :: 0x14 :: 0x24 :: rest) = none := rfl

private theorem fp_decode_stub11 (rest : List UInt8) :
    Fp.decode (0x0F :: 0xAE :: 0x14 :: 0x24 :: rest) = some (.ldmxcsr rspAddr0, rest) := rfl

private theorem decode_one_stub15 (rest : List UInt8) :
    Decode.one (0x48 :: 0x83 :: 0xC4 :: 0x08 :: rest) = some (stubOp15, rest) := rfl

private theorem decode_one_stub19 (rest : List UInt8) :
    Decode.one (0xC3 :: rest) = some (Decode.Operation.ret, rest) := rfl

private theorem decodeAt_of_drop_prefix {image : ByteArray} {off : Nat}
    {pre tail : List UInt8} {op : Decode.Operation}
    (hlt : off < image.size)
    (hdrop : image.data.toList.drop off = pre ++ tail)
    (hone : Decode.one (pre ++ tail) = some (op, tail))
    (hpos : 0 < pre.length) (hle : pre.length ≤ 15) :
    Decode.decodeAt image off = some ⟨op, pre.length⟩ := by
  unfold Decode.decodeAt
  have hnotge : ¬ (off ≥ image.size) := by omega
  simp only [hnotge, ↓reduceIte, hdrop, hone, bind, Option.bind_some, List.length_append,
    Nat.add_sub_cancel, hpos, hle, decide_true, Bool.and_self]

/-- Decode every instruction of `ldmxcsrStubBytes` when embedded at offset `stubOff`
inside ANY ELF image `image`. -/
theorem ldmxcsrStub_embedded_decodes {image : ByteArray} {stubOff : Nat}
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes) :
    Decode.decodeAt image (stubOff + 0) = some ⟨stubOp0, 4⟩ ∧
    Decode.decodeAt image (stubOff + 4) = some ⟨stubOp4, 7⟩ ∧
    Decode.decodeAt image (stubOff + 11) = none ∧
    Fp.decodeLdmxcsrAt image (stubOff + 11) = some (rspAddr0, 4) ∧
    Decode.decodeAt image (stubOff + 15) = some ⟨stubOp15, 4⟩ ∧
    Decode.decodeAt image (stubOff + 19) = some ⟨Decode.Operation.ret, 1⟩ := by
  obtain ⟨hle, hdrop⟩ := slice_eq_some_drop hslice
  have hsz : ldmxcsrStubBytes.size = 20 := ldmxcsrStubBytes_size
  rw [hsz] at hle hdrop
  let tail := image.data.toList.drop (stubOff + 20)
  have hd0 : image.data.toList.drop (stubOff + 0) =
      [0x48, 0x83, 0xEC, 0x08] ++
      (0xC7 :: 0x04 :: 0x24 :: 0x80 :: 0x1F :: 0x00 :: 0x00 ::
       0x0F :: 0xAE :: 0x14 :: 0x24 :: 0x48 :: 0x83 :: 0xC4 :: 0x08 :: 0xC3 :: tail) := by
    simpa [ldmxcsrStubBytes, tail] using hdrop
  have hd4 : image.data.toList.drop (stubOff + 4) =
      [0xC7, 0x04, 0x24, 0x80, 0x1F, 0x00, 0x00] ++
      (0x0F :: 0xAE :: 0x14 :: 0x24 :: 0x48 :: 0x83 :: 0xC4 :: 0x08 :: 0xC3 :: tail) := by
    rw [← List.drop_drop, hdrop]; rfl
  have hd11 : image.data.toList.drop (stubOff + 11) =
      [0x0F, 0xAE, 0x14, 0x24] ++ (0x48 :: 0x83 :: 0xC4 :: 0x08 :: 0xC3 :: tail) := by
    rw [← List.drop_drop, hdrop]; rfl
  have hd15 : image.data.toList.drop (stubOff + 15) =
      [0x48, 0x83, 0xC4, 0x08] ++ (0xC3 :: tail) := by
    rw [← List.drop_drop, hdrop]; rfl
  have hd19 : image.data.toList.drop (stubOff + 19) = [0xC3] ++ tail := by
    rw [← List.drop_drop, hdrop]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodeAt_of_drop_prefix (by omega) hd0 (decode_one_stub0 _) (by decide) (by decide)
  · exact decodeAt_of_drop_prefix (by omega) hd4 (decode_one_stub4 _) (by decide) (by decide)
  · unfold Decode.decodeAt
    have hnotge : ¬ (stubOff + 11 ≥ image.size) := by omega
    simp only [hnotge, ↓reduceIte, hd11, List.cons_append, List.nil_append,
      decode_one_stub11_none, bind, Option.bind_none]
  · unfold Fp.decodeLdmxcsrAt Fp.decodeAt
    rw [byteArray_toList_eq_data, hd11]
    simp only [List.cons_append, List.nil_append, fp_decode_stub11, List.length_cons]
    have hlen : (tail.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) -
        (tail.length + 1 + 1 + 1 + 1 + 1) = 4 := by omega
    simp [hlen]
  · exact decodeAt_of_drop_prefix (by omega) hd15 (decode_one_stub15 _) (by decide) (by decide)
  · exact decodeAt_of_drop_prefix (by omega) hd19 (decode_one_stub19 _) (by decide) (by decide)

/-! ## 3. 32-Bit Stack Slot Memory Laws (Unconditional in `UInt64`) -/

private theorem pack32_0x1F80 :
    (((0x1F80 : Word).toUInt8.toUInt64 |||
      ((0x1F80 : Word) >>> 8).toUInt8.toUInt64 <<< 8) |||
      ((0x1F80 : Word) >>> 16).toUInt8.toUInt64 <<< 16) |||
      ((0x1F80 : Word) >>> 24).toUInt8.toUInt64 <<< 24 = (0x1F80 : Word) := by
  decide

private theorem read32_write32_0x1F80 (m : Memory) (a : Word) :
    (m.writeLittle a 0x1F80 4).readLittle a 4 = 0x1F80 := by
  simp (discharger := omega) only [Memory.readLittle, Memory.writeLittle_bytes]
  simpa using pack32_0x1F80

private theorem write32_perms (m : Memory) (a v : Word) :
    (m.writeLittle a v 4).readable = m.readable ∧ (m.writeLittle a v 4).writable = m.writable :=
  ⟨rfl, rfl⟩

private theorem u64_add_left_cancel {a b c : Word} (h : a + b = a + c) : b = c := by
  have h' := congrArg (fun x => x - a) h
  simpa [UInt64.add_comm, UInt64.add_sub_cancel] using h'

private theorem u64_sub_8_sub_8 (x : Word) : x - 8 - 8 = x - 16 := by
  have h : (x - 8 - 8) + 16 = (x - 16) + 16 := by
    have h16 : (16 : Word) = 8 + 8 := rfl
    rw [UInt64.sub_add_cancel, h16, ← UInt64.add_assoc, UInt64.sub_add_cancel, UInt64.sub_add_cancel]
  have h' := congrArg (fun y => y - 16) h
  simpa [UInt64.add_sub_cancel] using h'

/-- Unconditional modular disjointness in `UInt64`: `[rsp - 8 .. rsp - 4)` never overlaps
`[rsp .. rsp + 8)` for ANY `rsp : Word` (zero wraparound side conditions!). -/
private theorem below8_disjoint_at_rsp (rsp : Word) {i j : Nat} (hi : i < 8) (hj : j < 4) :
    rsp + UInt64.ofNat i ≠ (rsp - 8) + UInt64.ofNat j := by
  intro heq
  have h1 : rsp + UInt64.ofNat i + 8 = (rsp - 8) + UInt64.ofNat j + 8 := congrArg (· + 8) heq
  have h2 : (rsp - 8) + UInt64.ofNat j + 8 = rsp + UInt64.ofNat j := by
    rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat j) 8, ← UInt64.add_assoc,
      UInt64.sub_add_cancel]
  rw [h2, UInt64.add_assoc] at h1
  have h3 : UInt64.ofNat i + 8 = UInt64.ofNat j := u64_add_left_cancel h1
  have h4 := congrArg UInt64.toNat h3
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at h4
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8] at h4
  omega

/-- Writing a 32-bit word at `rsp - 8` preserves `read64? rsp` verbatim. -/
theorem read64_after_write32_below8 {m m1 : Memory} {rsp v retAddr : Word}
    (hw : m.write? .w32 (rsp - 8) v = .ok m1)
    (hr : m.read64? rsp = .ok retAddr) :
    m1.read64? rsp = .ok retAddr := by
  unfold Memory.write? at hw
  split at hw
  · cases hw
    unfold Memory.read64? Memory.read? at hr ⊢
    split at hr
    · rename_i hperm
      cases hr
      have hperm1 : Memory.rangeAllowed (m.write .w32 (rsp - 8) v).readable rsp 8 = true := hperm
      simp only [Width.bytes, hperm1, ↓reduceIte, Except.ok.injEq]
      apply Memory.readLittle_congr
      intro i hi
      exact Memory.writeLittle_bytes_outside m (rsp - 8) v (rsp + UInt64.ofNat i) 4
        (fun j hj => below8_disjoint_at_rsp rsp hi hj)
    · cases hr
  · cases hw

/-- Unconditional modular disjointness in `UInt64`: `[rsp - 16 .. rsp - 12)` never overlaps
`[rsp - 8 .. rsp)` for ANY `rsp : Word`. -/
theorem below16_disjoint_below8 (rsp : Word) {i j : Nat} (hi : i < 8) (hj : j < 4) :
    (rsp - 8) + UInt64.ofNat i ≠ (rsp - 16) + UInt64.ofNat j := by
  rw [← u64_sub_8_sub_8 rsp]
  exact below8_disjoint_at_rsp (rsp - 8) hi hj

/-! ## 4. `ByteEval.fpRun` Execution Theorems for `ldmxcsrStubBytes` -/

private theorem fpRun_add {text : ByteArray} {base : Word} {m n : Nat}
    {st0 st1 st2 : ByteEval.FpState}
    (h1 : ByteEval.fpRun text base m st0 = .ok st1)
    (h2 : ByteEval.fpRun text base n st1 = .ok st2) :
    ByteEval.fpRun text base (m + n) st0 = .ok st2 := by
  induction m generalizing st0 with
  | zero =>
      simp only [ByteEval.fpRun, Except.ok.injEq] at h1
      subst h1
      simpa using h2
  | succ k ih =>
      simp only [Nat.succ_add, ByteEval.fpRun, bind, Except.bind] at h1 ⊢
      cases hs : ByteEval.fpStep text base st0 with
      | error e => rw [hs] at h1; cases h1
      | ok stm =>
          rw [hs] at h1
          exact ih h1

private theorem fpRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.FpState}
    (h1 : ByteEval.fpStep text base st0 = .ok st1)
    (h2 : ByteEval.fpRun text base n st1 = .ok st2) :
    ByteEval.fpRun text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.fpRun, h1, bind, Except.bind]
  exact h2

private theorem sub_add_off_toNat (textBase : Word) (off k : Nat)
    (hfit : off + k < 2 ^ 64) :
    (textBase + UInt64.ofNat (off + k) - textBase).toNat = off + k := by
  rw [UInt64.add_comm textBase, UInt64.add_sub_cancel]
  exact UInt64.toNat_ofNat_of_lt' (by show off + k < 18446744073709551616; omega)

private theorem word_add_ofNat_add (base : Word) (a b : Nat) :
    base + UInt64.ofNat a + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

private theorem mov32_mem_imm_exec (core : Core) (flags : ByteEval.Flags) (m1 : Memory)
    (hw : core.memory.write? .w32 (core.readReg .rsp) 0x1F80 = .ok m1) :
    ({ mn := .mov, w := .w32, form := .MI, src := .w32 } : Op).exec
      [.mem rspAddr0, .imm 0x1F80] core flags =
      .ok ({ core with memory := m1 }, flags) := by
  have hea : rspAddr0.eval core = core.readReg .rsp := by
    simp [rspAddr0, MemAddr.eval, signExtend32]
  simp only [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movDesc, Table.rmSlot,
    Table.immSlot, Table.moveSem, readSlots, writeSlots, Arg.load, Arg.store,
    readImplicits, writeImplicits, hea, hw, bind, Except.bind, Except.mapError,
    pure, Except.pure, List.headD, List.filterMap, List.append_nil, ByteEval.Flags.merge,
    FlagEffect.pick]

/-- **Core Dirty-`MXCSR` Reset Theorem (`ldmxcsrStub_fpRun_sets_defaultMxcsr`)**:
for ANY ELF image `image` containing `ThreadShell.ldmxcsrStubBytes` at `stubOff`, ANY
`textBase : Word`, and ANY initial `ByteEval.FpState` with **arbitrary dirty `st.mxcsr`**
(e.g., `0xFFC0` RZ+FTZ+DAZ or any other `UInt32`), executing the 5 instructions of
`ldmxcsrStubBytes` via `ByteEval.fpRun`:
- sets `st'.mxcsr = ByteEval.defaultMxcsr` (`0x1F80`),
- returns to `retAddr` (`st'.base.rip = retAddr`),
- pops the return address (`st'.base.core.readReg .rsp = st.base.core.readReg .rsp + 8`),
- preserves **every other GPR** verbatim,
- preserves memory permissions (`readable`, `writable`), and
- preserves every byte of memory outside the 4-byte scratch slot `[rsp - 8 .. rsp - 4)`. -/
theorem ldmxcsrStub_fpRun_sets_defaultMxcsr
    {image : ByteArray} {stubOff : Nat} {textBase : Word}
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (hfit : stubOff + 20 < 2 ^ 64)
    (st : ByteEval.FpState) {retAddr : Word}
    (hrip : st.base.rip = textBase + UInt64.ofNat stubOff)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 4 = true)
    (hret : st.base.core.memory.read64? (st.base.core.readReg .rsp) = .ok retAddr) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image textBase 5 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = retAddr ∧
      st'.base.core.readReg .rsp = st.base.core.readReg .rsp + 8 ∧
      (∀ r : GPR, r ≠ .rsp → st'.base.core.readReg r = st.base.core.readReg r) ∧
      st'.base.core.memory.readable = st.base.core.memory.readable ∧
      st'.base.core.memory.writable = st.base.core.memory.writable ∧
      (∀ a : Word, (∀ j < 4, a ≠ (st.base.core.readReg .rsp - 8) + UInt64.ofNat j) →
        st'.base.core.memory.bytes a = st.base.core.memory.bytes a) := by
  obtain ⟨hd0, hd4, hd11none, hd11ld, hd15, hd19⟩ := ldmxcsrStub_embedded_decodes hslice
  cases st with | mk base dirtyMxcsr =>
  cases base with | mk c rip fl =>
  dsimp only at hrip hslotW hslotR hret
  let rsp0 := c.readReg .rsp
  -- Step 1 (`+0`, len 4): `sub rsp, 8`
  let c1 := c.setReg .rsp (rsp0 - 8)
  have hop0 : ∃ fl1, ({ mn := .sub, w := .w64, form := .MI8, src := .w64 } : Op).exec
      [.reg .rsp, .imm 8] c fl = .ok (c1, fl1) := ⟨_, rfl⟩
  obtain ⟨fl1, hop0⟩ := hop0
  have hs0 : ByteEval.step image textBase ⟨c, rip, fl⟩ =
      .ok ⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩ := by
    have hrip0 : rip = textBase + UInt64.ofNat (stubOff + 0) := by simpa using hrip
    unfold ByteEval.step
    dsimp only
    rw [hrip0, sub_add_off_toNat textBase stubOff 0 (by omega), hd0]
    simp only [ByteEval.execute, stubOp0, hop0, Except.mapError, bind, Except.bind,
      pure, Except.pure, word_add_ofNat_add, Nat.add_zero]
  have hfp0 : ByteEval.fpStep image textBase ⟨⟨c, rip, fl⟩, dirtyMxcsr⟩ =
      .ok ⟨⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩, dirtyMxcsr⟩ :=
    ByteEval.fpStep_lift_step hs0
  -- Step 2 (`+4`, len 7): `mov dword ptr [rsp], 0x00001F80`
  have hc1_rsp : c1.readReg .rsp = rsp0 - 8 := by simp [c1, Core.setReg, Core.readReg]
  let m1 := c.memory.write .w32 (rsp0 - 8) 0x1F80
  have hw1 : c1.memory.write? .w32 (c1.readReg .rsp) 0x1F80 = .ok m1 := by
    rw [hc1_rsp]
    unfold Memory.write?
    change (if Memory.rangeAllowed c.memory.writable (rsp0 - 8) 4 = true then Except.ok m1 else _) = Except.ok m1
    rw [hslotW]; rfl
  have hop4 := mov32_mem_imm_exec c1 fl1 m1 hw1
  let c2 : Core := { c1 with memory := m1 }
  have hs1 : ByteEval.step image textBase ⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩ =
      .ok ⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩ := by
    unfold ByteEval.step
    dsimp only
    rw [sub_add_off_toNat textBase stubOff 4 (by omega), hd4]
    simp only [ByteEval.execute, stubOp4, hop4, Except.mapError, bind, Except.bind,
      pure, Except.pure, word_add_ofNat_add, Nat.add_assoc]
    rfl
  have hfp1 : ByteEval.fpStep image textBase ⟨⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩, dirtyMxcsr⟩ =
      .ok ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩, dirtyMxcsr⟩ :=
    ByteEval.fpStep_lift_step hs1
  -- Step 3 (`+11`, len 4): `ldmxcsr dword ptr [rsp]` via `ByteEval.fpStep_ldmxcsr`!
  have hc2_rsp : c2.readReg .rsp = rsp0 - 8 := hc1_rsp
  have hea2 : rspAddr0.eval c2 = rsp0 - 8 := by
    simp [rspAddr0, MemAddr.eval, signExtend32, hc2_rsp]
  have hread2 : c2.memory.read? .w32 (rspAddr0.eval c2) = .ok 0x1F80 := by
    rw [hea2]
    change (c.memory.writeLittle (rsp0 - 8) 0x1F80 4).read? .w32 (rsp0 - 8) = .ok 0x1F80
    unfold Memory.read?
    have hpermR : Memory.rangeAllowed (c.memory.writeLittle (rsp0 - 8) 0x1F80 4).readable (rsp0 - 8) 4 = true :=
      hslotR
    simp only [Width.bytes, hpermR, ↓reduceIte, Memory.read, read32_write32_0x1F80]
  have hfp2 : ByteEval.fpStep image textBase ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩, dirtyMxcsr⟩ =
      .ok ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 15), fl1⟩, ByteEval.defaultMxcsr⟩ := by
    have hstep := ByteEval.fpStep_ldmxcsr
      (text := image) (textBase := textBase)
      (state := ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩, dirtyMxcsr⟩)
      (addr := rspAddr0) (len := 4) (word := 0x1F80)
      (by rw [sub_add_off_toNat textBase stubOff 11 (by omega)]; exact hd11none)
      (by rw [sub_add_off_toNat textBase stubOff 11 (by omega)]; exact hd11ld)
      hread2
      (by decide)
    simpa only [word_add_ofNat_add, show ((0x1F80 : Word).toUInt32) = ByteEval.defaultMxcsr from rfl] using hstep
  -- Step 4 (`+15`, len 4): `add rsp, 8`
  let c3 := c2.setReg .rsp rsp0
  have hrsp_back : c2.readReg .rsp + 8 = rsp0 := by
    rw [hc2_rsp]; exact UInt64.sub_add_cancel rsp0 8
  have hop15 : ∃ fl2, ({ mn := .add, w := .w64, form := .MI8, src := .w64 } : Op).exec
      [.reg .rsp, .imm 8] c2 fl1 = .ok (c3, fl2) := by
    have h : ∃ fl2, ({ mn := .add, w := .w64, form := .MI8, src := .w64 } : Op).exec
        [.reg .rsp, .imm 8] c2 fl1 = .ok (c2.setReg .rsp (c2.readReg .rsp + 8), fl2) := ⟨_, rfl⟩
    simpa [c3, hrsp_back] using h
  obtain ⟨fl2, hop15⟩ := hop15
  have hs3 : ByteEval.step image textBase ⟨c2, textBase + UInt64.ofNat (stubOff + 15), fl1⟩ =
      .ok ⟨c3, textBase + UInt64.ofNat (stubOff + 19), fl2⟩ := by
    unfold ByteEval.step
    dsimp only
    rw [sub_add_off_toNat textBase stubOff 15 (by omega), hd15]
    simp only [ByteEval.execute, stubOp15, hop15, Except.mapError, bind, Except.bind,
      pure, Except.pure, word_add_ofNat_add]
  have hfp3 : ByteEval.fpStep image textBase ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 15), fl1⟩, ByteEval.defaultMxcsr⟩ =
      .ok ⟨⟨c3, textBase + UInt64.ofNat (stubOff + 19), fl2⟩, ByteEval.defaultMxcsr⟩ :=
    ByteEval.fpStep_lift_step hs3
  -- Step 5 (`+19`, len 1): `ret`
  have hc3_rsp : c3.readReg .rsp = rsp0 := by simp [c3, Core.setReg, Core.readReg]
  have hret3 : c3.memory.read64? rsp0 = .ok retAddr :=
    read64_after_write32_below8 (m := c.memory) (m1 := m1) (v := 0x1F80)
      (by unfold Memory.write?
          change (if Memory.rangeAllowed c.memory.writable (rsp0 - 8) 4 = true then Except.ok m1 else _) = Except.ok m1
          rw [hslotW]; rfl) hret
  let c4 := c3.setReg .rsp (rsp0 + 8)
  have hs4 : ByteEval.step image textBase ⟨c3, textBase + UInt64.ofNat (stubOff + 19), fl2⟩ =
      .ok ⟨c4, retAddr, fl2⟩ := by
    unfold ByteEval.step
    dsimp only
    rw [sub_add_off_toNat textBase stubOff 19 (by omega), hd19]
    simp only [ByteEval.execute, Decode.Operation.ret, Op.retZO, hc3_rsp, hret3,
      Except.mapError, bind, Except.bind, pure, Except.pure, c4]
  have hfp4 : ByteEval.fpStep image textBase ⟨⟨c3, textBase + UInt64.ofNat (stubOff + 19), fl2⟩, ByteEval.defaultMxcsr⟩ =
      .ok ⟨⟨c4, retAddr, fl2⟩, ByteEval.defaultMxcsr⟩ :=
    ByteEval.fpStep_lift_step hs4
  refine ⟨⟨⟨c4, retAddr, fl2⟩, ByteEval.defaultMxcsr⟩,
    fpRun_succ hfp0 (fpRun_succ hfp1 (fpRun_succ hfp2 (fpRun_succ hfp3 (fpRun_succ hfp4 rfl)))),
    rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [c4, Core.setReg, Core.readReg, rsp0]
  · intro r hr
    simp [c4, c3, c2, c1, Core.setReg, Core.readReg, hr]
  · intro a ha
    exact Memory.writeLittle_bytes_outside c.memory (rsp0 - 8) 0x1F80 a 4 ha

/-- Standalone corollary on `ldmxcsrStubBytes` itself (`stubOff = 0`). -/
theorem ldmxcsrStubBytes_standalone_fpRun (textBase : Word) (st : ByteEval.FpState) {retAddr : Word}
    (hrip : st.base.rip = textBase)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 4 = true)
    (hret : st.base.core.memory.read64? (st.base.core.readReg .rsp) = .ok retAddr) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun ldmxcsrStubBytes textBase 5 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = retAddr ∧
      st'.base.core.readReg .rsp = st.base.core.readReg .rsp + 8 ∧
      (∀ r : GPR, r ≠ .rsp → st'.base.core.readReg r = st.base.core.readReg r) := by
  have hslice : ELFRead.slice ldmxcsrStubBytes 0 ldmxcsrStubBytes.size = some ldmxcsrStubBytes := by
    decide +kernel
  obtain ⟨st', hrun, hmx, hrip', hrsp, hregs, _⟩ :=
    ldmxcsrStub_fpRun_sets_defaultMxcsr hslice (by decide) st
      (by simpa using hrip) hslotW hslotR hret
  exact ⟨st', hrun, hmx, hrip', hrsp, hregs⟩

/-- Fail-closed fault lemma for `ldmxcsrStubBytes`: if the 4-byte stack slot `[rsp - 8 .. rsp - 4)`
is writable (so `mov dword [rsp], 0x1F80` succeeds) but NOT readable, `ByteEval.fpRun` fails
closed at step 3 (`ldmxcsr [rsp]`) via `ByteEval.fpStep_ldmxcsr_fault`. -/
theorem ldmxcsrStub_fpRun_fault_unreadable
    {image : ByteArray} {stubOff : Nat} {textBase : Word}
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (hfit : stubOff + 20 < 2 ^ 64)
    (st : ByteEval.FpState)
    (hrip : st.base.rip = textBase + UInt64.ofNat stubOff)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 4 = true)
    (hslotNR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 4 = false) :
    ByteEval.fpRun image textBase 3 st =
      .error (.memory { access := .read, address := st.base.core.readReg .rsp - 8, bytes := 4 }) := by
  obtain ⟨hd0, hd4, hd11none, hd11ld, _, _⟩ := ldmxcsrStub_embedded_decodes hslice
  cases st with | mk base dirtyMxcsr =>
  cases base with | mk c rip fl =>
  dsimp only at hrip hslotW hslotNR
  let rsp0 := c.readReg .rsp
  let c1 := c.setReg .rsp (rsp0 - 8)
  have hop0 : ∃ fl1, ({ mn := .sub, w := .w64, form := .MI8, src := .w64 } : Op).exec
      [.reg .rsp, .imm 8] c fl = .ok (c1, fl1) := ⟨_, rfl⟩
  obtain ⟨fl1, hop0⟩ := hop0
  have hfp0 : ByteEval.fpStep image textBase ⟨⟨c, rip, fl⟩, dirtyMxcsr⟩ =
      .ok ⟨⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩, dirtyMxcsr⟩ := by
    apply ByteEval.fpStep_lift_step
    have hrip0 : rip = textBase + UInt64.ofNat (stubOff + 0) := by simpa using hrip
    unfold ByteEval.step
    dsimp only
    rw [hrip0, sub_add_off_toNat textBase stubOff 0 (by omega), hd0]
    simp only [ByteEval.execute, stubOp0, hop0, Except.mapError, bind, Except.bind,
      pure, Except.pure, word_add_ofNat_add, Nat.add_zero]
  have hc1_rsp : c1.readReg .rsp = rsp0 - 8 := by simp [c1, Core.setReg, Core.readReg]
  let m1 := c.memory.write .w32 (rsp0 - 8) 0x1F80
  have hw1 : c1.memory.write? .w32 (c1.readReg .rsp) 0x1F80 = .ok m1 := by
    rw [hc1_rsp]
    unfold Memory.write?
    change (if Memory.rangeAllowed c.memory.writable (rsp0 - 8) 4 = true then Except.ok m1 else _) = Except.ok m1
    rw [hslotW]; rfl
  have hop4 := mov32_mem_imm_exec c1 fl1 m1 hw1
  let c2 : Core := { c1 with memory := m1 }
  have hfp1 : ByteEval.fpStep image textBase ⟨⟨c1, textBase + UInt64.ofNat (stubOff + 4), fl1⟩, dirtyMxcsr⟩ =
      .ok ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩, dirtyMxcsr⟩ := by
    apply ByteEval.fpStep_lift_step
    unfold ByteEval.step
    dsimp only
    rw [sub_add_off_toNat textBase stubOff 4 (by omega), hd4]
    simp only [ByteEval.execute, stubOp4, hop4, Except.mapError, bind, Except.bind,
      pure, Except.pure, word_add_ofNat_add, Nat.add_assoc]
    rfl
  have hea2 : rspAddr0.eval c2 = rsp0 - 8 := by
    simp [rspAddr0, MemAddr.eval, signExtend32, c2, hc1_rsp]
  have hread2 : c2.memory.read? .w32 (rspAddr0.eval c2) =
      .error { access := .read, address := rsp0 - 8, bytes := 4 } := by
    rw [hea2]
    change (c.memory.writeLittle (rsp0 - 8) 0x1F80 4).read? .w32 (rsp0 - 8) = _
    unfold Memory.read?
    have hnr : Memory.rangeAllowed (c.memory.writeLittle (rsp0 - 8) 0x1F80 4).readable (rsp0 - 8) 4 = false :=
      hslotNR
    simp only [Width.bytes, hnr, Bool.false_eq_true, ↓reduceIte]
  have hfp2 : ByteEval.fpStep image textBase ⟨⟨c2, textBase + UInt64.ofNat (stubOff + 11), fl1⟩, dirtyMxcsr⟩ =
      .error (.memory { access := .read, address := rsp0 - 8, bytes := 4 }) :=
    ByteEval.fpStep_ldmxcsr_fault
      (by rw [sub_add_off_toNat textBase stubOff 11 (by omega)]; exact hd11none)
      (by rw [sub_add_off_toNat textBase stubOff 11 (by omega)]; exact hd11ld)
      hread2
  simp only [ByteEval.fpRun, hfp0, hfp1, hfp2, bind, Except.bind]
  rfl

/-! ## 5. End-to-End 6-Step `call __ixcc_ldmxcsr` + Stub Proof at `TB.start` & `TB.workerRun` -/

private theorem call_step_of_callsTo {image : ByteArray} {st : ByteEval.State} {target : Word}
    (hct : Process.CallsTo image st target)
    {m1 : Memory}
    (hw : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.rip + 5) = .ok m1) :
    ByteEval.step image Process.fetchBase st =
      .ok ⟨{ st.core.setReg .rsp (st.core.readReg .rsp - 8) with memory := m1 }, target, st.flags⟩ := by
  obtain ⟨disp, hdec, hrel⟩ := hct
  unfold ByteEval.step
  dsimp only
  rw [hdec]
  simp only [ByteEval.execute, Decode.Operation.call, Op.callRel32,
    show UInt64.ofNat 5 = (5 : Word) from rfl, hw, Except.mapError, bind, Except.bind,
    pure, Except.pure]
  exact congrArg Except.ok (by congr 1)

private theorem call_and_stub_6steps {image : ByteArray} {stubOff : Nat}
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (hfit : fileBase + image.size < 2 ^ 64)
    (st : ByteEval.FpState)
    (hct : Process.CallsTo image st.base (UInt64.ofNat (fileBase + stubOff)))
    (hretW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
    (hretR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image Process.fetchBase 6 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = st.base.rip + 5 ∧
      (∀ r : GPR, st'.base.core.readReg r = st.base.core.readReg r) ∧
      st'.base.core.memory.readable = st.base.core.memory.readable ∧
      st'.base.core.memory.writable = st.base.core.memory.writable ∧
      (∀ a : Word,
        (∀ j < 8, a ≠ (st.base.core.readReg .rsp - 8) + UInt64.ofNat j) →
        (∀ j < 4, a ≠ (st.base.core.readReg .rsp - 16) + UInt64.ofNat j) →
        st'.base.core.memory.bytes a = st.base.core.memory.bytes a) := by
  have hle : stubOff + 20 ≤ image.size := by
    have := (slice_eq_some_drop hslice).1
    rwa [ldmxcsrStubBytes_size] at this
  let rspInit := st.base.core.readReg .rsp
  let mCall := st.base.core.memory.write64 (rspInit - 8) (st.base.rip + 5)
  have hwCall : st.base.core.memory.write64? (rspInit - 8) (st.base.rip + 5) = .ok mCall := by
    unfold Memory.write64? Memory.write?
    change (if Memory.rangeAllowed st.base.core.memory.writable (rspInit - 8) 8 = true then Except.ok mCall else _) = Except.ok mCall
    rw [hretW]; rfl
  have hsCall : ByteEval.step image Process.fetchBase st.base =
      .ok ⟨{ st.base.core.setReg .rsp (rspInit - 8) with memory := mCall },
           UInt64.ofNat (fileBase + stubOff), st.base.flags⟩ :=
    call_step_of_callsTo hct hwCall
  have hfpCall : ByteEval.fpStep image Process.fetchBase st =
      .ok ⟨⟨{ st.base.core.setReg .rsp (rspInit - 8) with memory := mCall },
            UInt64.ofNat (fileBase + stubOff), st.base.flags⟩, st.mxcsr⟩ :=
    ByteEval.fpStep_lift_step hsCall
  let stMid : ByteEval.FpState :=
    ⟨⟨{ st.base.core.setReg .rsp (rspInit - 8) with memory := mCall },
      UInt64.ofNat (fileBase + stubOff), st.base.flags⟩, st.mxcsr⟩
  have hmid_rsp : stMid.base.core.readReg .rsp = rspInit - 8 := by
    simp [stMid, Core.setReg, Core.readReg]
  have hmid_rsp8 : stMid.base.core.readReg .rsp - 8 = rspInit - 16 := by
    rw [hmid_rsp, u64_sub_8_sub_8]
  have hmid_ret : stMid.base.core.memory.read64? (stMid.base.core.readReg .rsp) = .ok (st.base.rip + 5) := by
    rw [hmid_rsp]
    change mCall.read64? (rspInit - 8) = .ok (st.base.rip + 5)
    unfold Memory.read64? Memory.read?
    have hr : Memory.rangeAllowed mCall.readable (rspInit - 8) 8 = true := hretR
    simp only [Width.bytes, hr, ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 st.base.core.memory (rspInit - 8) (st.base.rip + 5)
  obtain ⟨st', hstub, hmx, hrip', hrsp', hregs', hpr, hpw, hout⟩ :=
    ldmxcsrStub_fpRun_sets_defaultMxcsr (textBase := Process.fetchBase) hslice (by omega) stMid
      (by simp [stMid, Process.fetchBase, UInt64.ofNat_add])
      (by rw [hmid_rsp8]; exact hslotW)
      (by rw [hmid_rsp8]; exact hslotR)
      hmid_ret
  refine ⟨st', fpRun_succ hfpCall hstub, hmx, hrip', ?_, hpr, hpw, ?_⟩
  · intro r
    by_cases hr : r = .rsp
    · subst hr
      rw [hrsp', hmid_rsp, UInt64.sub_add_cancel]
    · rw [hregs' r hr]
      simp [stMid, Core.setReg, Core.readReg, hr]
  · intro a hne8 hne16
    rw [hout a (by rw [hmid_rsp8]; exact hne16)]
    exact Memory.write64_bytes_outside st.base.core.memory (rspInit - 8) (st.base.rip + 5) a hne8

private theorem blockAddr_add_5_eq_instrAddr1 (p : Shell.Program) (origin b : Nat) (blk : Shell.Block)
    (h0 : blk.instructions[0]? = some (.callExport mxcsrInitSymbol)) :
    blockAddr p origin b + 5 = instrAddr p origin b blk 1 := by
  have h := Process.next_addr (p := p) (origin := origin) (b := b) (blk := blk) (j := 0) h0
  have h1 : (0 : Nat) + 1 = 1 := rfl
  have h5 : UInt64.ofNat (Shell.Instr.size (.callExport mxcsrInitSymbol)) = (5 : Word) := rfl
  rw [Process.instrOffset_zero, Nat.add_zero, h5, h1] at h
  exact h

/-- **6-Step `TB.start` Entry `ldmxcsr 0x1F80` Call-and-Return (`start_ldmxcsr_call_and_return_fpRun`)**:
from ANY initial dirty `st.mxcsr : UInt32`, executing `TB.start[0]` (`call __ixcc_ldmxcsr`) +
`ldmxcsrStubBytes` (6 total `ByteEval.fpStep`s) sets `mxcsr = 0x1F80`, resumes at `TB.start[1]`,
and preserves EVERY GPR (including `rsp`) verbatim. -/
theorem start_ldmxcsr_call_and_return_fpRun (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {stubOff : Nat} (hexStub : ex mxcsrInitSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (st : ByteEval.FpState)
    (hrip : st.base.rip = blockAddr (threadShell s) origin TB.start)
    (hretW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
    (hretR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image Process.fetchBase 6 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = instrAddr (threadShell s) origin TB.start
        ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 1 ∧
      (∀ r : GPR, st'.base.core.readReg r = st.base.core.readReg r) ∧
      st'.base.core.memory.readable = st.base.core.memory.readable ∧
      st'.base.core.memory.writable = st.base.core.memory.writable := by
  obtain ⟨stubOff', hex', hct⟩ := start_mxcsr_call_byteEval s hv hfit st.base hrip
  rw [hexStub] at hex'
  cases Option.some.inj hex'
  obtain ⟨st', hrun, hmx, hrip', hregs, hpr, hpw, _⟩ :=
    call_and_stub_6steps hslice hfit st hct hretW hretR hslotW hslotR
  have hnext : st.base.rip + 5 = instrAddr (threadShell s) origin TB.start
      ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)) 1 :=
    (congrArg (· + 5) hrip).trans
      (blockAddr_add_5_eq_instrAddr1 (threadShell s) origin TB.start _ (threadShell_mxcsr_init_at_entries s).1)
  exact ⟨st', hrun, hmx, hrip'.trans hnext, hregs, hpr, hpw⟩

/-- **6-Step `TB.workerRun` Entry `ldmxcsr 0x1F80` Call-and-Return (`workerRun_ldmxcsr_call_and_return_fpRun`)**:
from ANY initial dirty `st.mxcsr : UInt32`, executing `TB.workerRun[0]` (`call __ixcc_ldmxcsr`) +
`ldmxcsrStubBytes` (6 total `ByteEval.fpStep`s) sets `mxcsr = 0x1F80`, resumes at `TB.workerRun[1]`,
and preserves EVERY GPR (including `rsp`) verbatim. -/
theorem workerRun_ldmxcsr_call_and_return_fpRun (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {stubOff : Nat} (hexStub : ex mxcsrInitSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (st : ByteEval.FpState)
    (hrip : st.base.rip = blockAddr (threadShell s) origin TB.workerRun)
    (hretW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
    (hretR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image Process.fetchBase 6 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = instrAddr (threadShell s) origin TB.workerRun
        ((threadShell s).blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)) 1 ∧
      (∀ r : GPR, st'.base.core.readReg r = st.base.core.readReg r) ∧
      st'.base.core.memory.readable = st.base.core.memory.readable ∧
      st'.base.core.memory.writable = st.base.core.memory.writable := by
  obtain ⟨stubOff', hex', hct⟩ := workerRun_mxcsr_call_byteEval s hv hfit st.base hrip
  rw [hexStub] at hex'
  cases Option.some.inj hex'
  obtain ⟨st', hrun, hmx, hrip', hregs, hpr, hpw, _⟩ :=
    call_and_stub_6steps hslice hfit st hct hretW hretR hslotW hslotR
  have hnext : st.base.rip + 5 = instrAddr (threadShell s) origin TB.workerRun
      ((threadShell s).blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)) 1 :=
    (congrArg (· + 5) hrip).trans
      (blockAddr_add_5_eq_instrAddr1 (threadShell s) origin TB.workerRun _ (threadShell_mxcsr_init_at_entries s).2)
  exact ⟨st', hrun, hmx, hrip'.trans hnext, hregs, hpr, hpw⟩

/-- **12-Step End-to-End `TB.start` → `prctl` Syscall on `ByteEval.FpState`**:
starting from ANY dirty `mxcsr : UInt32`, executes `call __ixcc_ldmxcsr` + 5-step stub +
6 `prctl` register-setup instructions, arriving at the `prctl(PR_SET_NO_NEW_PRIVS, 1)` syscall
with `mxcsr = 0x1F80`, `ThreadDocumented`, and `syscallAt`. -/
theorem start_to_prctl_fpRun (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {stubOff : Nat} (hexStub : ex mxcsrInitSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (st : ByteEval.FpState)
    (hrip : st.base.rip = blockAddr (threadShell s) origin TB.start)
    (hretW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
    (hretR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image Process.fetchBase 12 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.core.readReg .rax = UInt64.ofNat IxCC.Sys.Thread.Syscall.nrPrctl ∧
      st'.base.core.readReg .rdi = Process.prSetNoNewPrivs ∧
      st'.base.core.readReg .rsi = 1 ∧
      IxCC.Sys.Thread.Syscall.ThreadDocumented st'.base ∧
      Process.syscallAt image st'.base.rip := by
  obtain ⟨st1, hrun1, hmx1, hrip1, _⟩ :=
    start_ldmxcsr_call_and_return_fpRun s hv hfit hexStub hslice st hrip hretW hretR hslotW hslotR
  obtain ⟨base2, hrun2, _, hrax, hrdi, hrsi, _, _, _, hdoc, _, hsys⟩ :=
    start_prologue_byteEval s hv hfit st1.base hrip1
  have hfp2 : ByteEval.fpRun image Process.fetchBase 6 st1 = .ok { st1 with base := base2 } :=
    ByteEval.fpRun_lift_run 6 hrun2
  exact ⟨{ st1 with base := base2 }, fpRun_add hrun1 hfp2, hmx1, hrax, hrdi, hrsi, hdoc, hsys⟩

/-- **24-Step End-to-End `TB.workerRun` → `TB.workerMadviseHeapCheck` on `ByteEval.FpState`**:
starting from ANY dirty `mxcsr : UInt32`, executes `call __ixcc_ldmxcsr` + 5-step stub +
18 `workerRun` trampoline instructions, arriving at `TB.workerMadviseHeapCheck` with
`mxcsr = 0x1F80` and the worker budget stored at `regionStart + 16`. -/
theorem workerRun_to_madvise_fpRun (s : ThreadSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (threadShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {stubOff : Nat} (hexStub : ex mxcsrInitSymbol = some stubOff)
    (hslice : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
    (st : ByteEval.FpState)
    (hrip : st.base.rip = blockAddr (threadShell s) origin TB.workerRun)
    (hretW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
    (hretR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
    (hslotW : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
    (hslotR : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true)
    (hbudW :
      let tid := st.base.core.readReg .r12
      let regionW := tid * UInt64.ofNat s.layout.sliceStride + UInt64.ofNat s.layout.slicesBase +
        UInt64.ofNat (s.layout.stackArea + guardGap)
      Memory.rangeAllowed st.base.core.memory.writable (regionW + 16) 8 = true) :
    ∃ st' : ByteEval.FpState,
      ByteEval.fpRun image Process.fetchBase 24 st = .ok st' ∧
      st'.mxcsr = ByteEval.defaultMxcsr ∧
      st'.base.rip = blockAddr (threadShell s) origin TB.workerMadviseHeapCheck := by
  obtain ⟨st1, hrun1, hmx1, hrip1, hregs1, _, hpw1⟩ :=
    workerRun_ldmxcsr_call_and_return_fpRun s hv hfit hexStub hslice st hrip hretW hretR hslotW hslotR
  have hr12 : st1.base.core.readReg .r12 = st.base.core.readReg .r12 := hregs1 .r12
  let regionW := st1.base.core.readReg .r12 * UInt64.ofNat s.layout.sliceStride +
    UInt64.ofNat s.layout.slicesBase + UInt64.ofNat (s.layout.stackArea + guardGap)
  have hbw1 : Memory.rangeAllowed st1.base.core.memory.writable (regionW + 16) 8 = true := by
    rw [hpw1]
    simpa [regionW, hr12] using hbudW
  let mBud := st1.base.core.memory.write64 (regionW + 16) (UInt64.ofNat s.layout.budget)
  have hwBud : st1.base.core.memory.write64? (regionW + 16) (UInt64.ofNat s.layout.budget) = .ok mBud := by
    simp only [Memory.write64?, Memory.write?, Width.bytes, hbw1, ↓reduceIte, mBud, Memory.write64, Memory.write]
  obtain ⟨base2, hrun2, hrip2, _⟩ :=
    workerRun_trampoline_byteEval s hv hfit st1.base hrip1 hwBud
  have hfp2 : ByteEval.fpRun image Process.fetchBase 18 st1 = .ok { st1 with base := base2 } :=
    ByteEval.fpRun_lift_run 18 hrun2
  exact ⟨{ st1 with base := base2 }, fpRun_add hrun1 hfp2, hmx1, hrip2⟩

/-! ## 6. Lifting `all_92_blocks_byteEval_verified` & `ThreadShell.Certified` onto `ByteEval.FpState` -/

/-- Any `ByteEval.run` step sequence lifted onto `ByteEval.FpState` preserves the canonical
`mxcsr = 0x1F80` invariant identically. -/
theorem fpRun_preserves_defaultMxcsr {text : ByteArray} {textBase : Word} {fuel : Nat}
    {st : ByteEval.FpState} {next : ByteEval.State}
    (hmx : st.mxcsr = ByteEval.defaultMxcsr)
    (hrun : ByteEval.run text textBase fuel st.base = .ok next) :
    ByteEval.fpRun text textBase fuel st = .ok { base := next, mxcsr := ByteEval.defaultMxcsr } := by
  have h := ByteEval.fpRun_lift_run fuel (state := st) hrun
  cases st with | mk base mx =>
  dsimp only at hmx h
  subst hmx
  exact h

/-- `ByteEval.FpState` invariant wrapper for every block `b : Fin 92` of `threadShell s`:
combines `BlockByteEvalCovered s b` with exact `ByteEval.fpRun` lifting (`mxcsr` preserved)
and, for entry blocks `TB.start` (`0`) and `TB.workerRun` (`16`), dirty-`mxcsr → 0x1F80`
call-and-return soundness! -/
def BlockFpByteEvalCovered (s : ThreadSpec) (b : Nat) : Prop :=
  BlockByteEvalCovered s b ∧
  (∀ {image : ByteArray} {fuel : Nat} {st : ByteEval.FpState} {next : ByteEval.State},
    st.mxcsr = ByteEval.defaultMxcsr →
    ByteEval.run image Process.fetchBase fuel st.base = .ok next →
    ByteEval.fpRun image Process.fetchBase fuel st =
      .ok { base := next, mxcsr := ByteEval.defaultMxcsr }) ∧
  ((b = TB.start ∨ b = TB.workerRun) →
    ∀ {image : ByteArray} {origin stubOff : Nat} {ex : String → Option Nat}
      (_ : Shell.Valid (threadShell s) image origin ex)
      (_ : fileBase + image.size < 2 ^ 64)
      (_ : ex mxcsrInitSymbol = some stubOff)
      (_ : ELFRead.slice image stubOff ldmxcsrStubBytes.size = some ldmxcsrStubBytes)
      (st : ByteEval.FpState)
      (_ : st.base.rip = blockAddr (threadShell s) origin b)
      (_ : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true)
      (_ : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true)
      (_ : Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true)
      (_ : Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true),
      ∃ st' : ByteEval.FpState,
        ByteEval.fpRun image Process.fetchBase 6 st = .ok st' ∧
        st'.mxcsr = ByteEval.defaultMxcsr ∧
        (∀ r : GPR, st'.base.core.readReg r = st.base.core.readReg r))

/-- **Master 92/92 Block `ByteEval.FpState` Verification Theorem (`all_92_blocks_fpByteEval_verified`)**:
lifts `Thread.Proof.all_92_blocks_byteEval_verified` onto `ByteEval.FpState`, establishing:
1. `(threadShell s).blocks.size = 92`;
2. Every block `b : Fin 92` satisfies `BlockFpByteEvalCovered s b.val` (exact real x86-64
   `ByteEval` behavior lifted to `FpState` maintaining `mxcsr = 0x1F80`, AND dirty-`mxcsr → 0x1F80`
   reset at both entry points `TB.start` and `TB.workerRun`);
3. No block in `threadShell s` emits any inline MXCSR-mutating opcode (`threadShell_no_inline_mxcsr_mutation`). -/
theorem all_92_blocks_fpByteEval_verified (s : ThreadSpec) :
    (threadShell s).blocks.size = verifiedByteEvalBlockCount ∧
    (∀ b : Fin 92, BlockFpByteEvalCovered s b.val) ∧
    (threadShell s).blocks.all (fun blk => blk.instructions.all isSafeNonMxcsrInstr) = true := by
  obtain ⟨hsz, hall⟩ := all_92_blocks_byteEval_verified s
  refine ⟨hsz, fun b => ?_, threadShell_no_inline_mxcsr_mutation s⟩
  refine ⟨hall b, fun hmx hrun => fpRun_preserves_defaultMxcsr hmx hrun, ?_⟩
  intro hEntry image origin stubOff ex hv hfit hexStub hslice st hrip hretW hretR hslotW hslotR
  rcases hEntry with h0 | h16
  · rw [h0] at hrip
    obtain ⟨st', hrun, hmx, _, hregs, _⟩ :=
      start_ldmxcsr_call_and_return_fpRun s hv hfit hexStub hslice st hrip hretW hretR hslotW hslotR
    exact ⟨st', hrun, hmx, hregs⟩
  · rw [h16] at hrip
    obtain ⟨st', hrun, hmx, _, hregs, _⟩ :=
      workerRun_ldmxcsr_call_and_return_fpRun s hv hfit hexStub hslice st hrip hretW hretR hslotW hslotR
    exact ⟨st', hrun, hmx, hregs⟩

/-- **Certified `ThreadShell` `FpState` Invariant Capstone (`certified_threadShell_fpState_invariant`)**:
specializes `all_92_blocks_fpByteEval_verified`, `start_to_prctl_fpRun`, and
`workerRun_to_madvise_fpRun` directly to ANY `ThreadShell.Certified input` ELF64 executable:
extracts the verified embedded `ldmxcsrStubBytes` at `mxcsrStubOffset`, proves dirty-`mxcsr → 0x1F80`
at both main entry (`TB.start`) and worker entry (`TB.workerRun`), and proves `mxcsr = 0x1F80`
invariance across all 92 blocks! -/
theorem certified_threadShell_fpState_invariant {input : ThreadInput}
    (cert : ThreadShell.Certified input)
    (hfit : fileBase + cert.checked.bytes.size < 2 ^ 64) :
    let pl := cert.checked.plan.placement
    let spec : ThreadSpec := {
      arity := input.arity, root := input.root, reduce := input.reduce,
      reduceMode := input.reduceMode, layout := input.layout,
      data := fileBase + pl.dataOffset, sharedInputSize := input.sharedInputSize
    }
    ELFRead.slice cert.checked.bytes (mxcsrStubOffset pl) ldmxcsrStubBytes.size = some ldmxcsrStubBytes ∧
    (∀ st : ByteEval.FpState,
      st.base.rip = blockAddr (threadShell spec) pl.shellOffset TB.start →
      Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true →
      Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true →
      Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true →
      Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true →
      ∃ st' : ByteEval.FpState,
        ByteEval.fpRun cert.checked.bytes Process.fetchBase 12 st = .ok st' ∧
        st'.mxcsr = ByteEval.defaultMxcsr ∧
        st'.base.core.readReg .rax = UInt64.ofNat IxCC.Sys.Thread.Syscall.nrPrctl ∧
        Process.syscallAt cert.checked.bytes st'.base.rip) ∧
    (∀ st : ByteEval.FpState,
      st.base.rip = blockAddr (threadShell spec) pl.shellOffset TB.workerRun →
      Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 8) 8 = true →
      Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 8) 8 = true →
      Memory.rangeAllowed st.base.core.memory.writable (st.base.core.readReg .rsp - 16) 4 = true →
      Memory.rangeAllowed st.base.core.memory.readable (st.base.core.readReg .rsp - 16) 4 = true →
      ∃ st' : ByteEval.FpState,
        ByteEval.fpRun cert.checked.bytes Process.fetchBase 6 st = .ok st' ∧
        st'.mxcsr = ByteEval.defaultMxcsr ∧
        (∀ r : GPR, st'.base.core.readReg r = st.base.core.readReg r)) ∧
    (∀ b : Fin 92, BlockFpByteEvalCovered spec b.val) := by
  obtain ⟨_, _, _, hfv⟩ := cert.checked.valid
  have hstub := hfv.mxcsrStub
  have hexStub : threadExportAt input.object cert.checked.plan.placement mxcsrInitSymbol =
      some (mxcsrStubOffset cert.checked.plan.placement) := by
    simp [threadExportAt]
  have hsh : Shell.Valid (threadShell {
      arity := input.arity, root := input.root, reduce := input.reduce,
      reduceMode := input.reduceMode, layout := input.layout,
      data := fileBase + cert.checked.plan.placement.dataOffset,
      sharedInputSize := input.sharedInputSize
    }) cert.checked.bytes cert.checked.plan.placement.shellOffset
    (threadExportAt input.object cert.checked.plan.placement) := cert.shell
  refine ⟨hstub, ?_, ?_, (all_92_blocks_fpByteEval_verified _).2.1⟩
  · intro st hrip hretW hretR hslotW hslotR
    obtain ⟨st', hrun, hmx, hrax, _, _, _, hsys⟩ :=
      start_to_prctl_fpRun _ hsh hfit hexStub hstub st hrip hretW hretR hslotW hslotR
    exact ⟨st', hrun, hmx, hrax, hsys⟩
  · intro st hrip hretW hretR hslotW hslotR
    obtain ⟨st', hrun, hmx, _, hregs, _⟩ :=
      workerRun_ldmxcsr_call_and_return_fpRun _ hsh hfit hexStub hstub st hrip hretW hretR hslotW hslotR
    exact ⟨st', hrun, hmx, hregs⟩

end IxCC.X86.Exe.Thread.FpBridge
