import IxCC.X86.Exe.Cells.Proof.RunCalls

/-! # The cells shell's result (blocks 12–16 and the output of the render blocks)

From block 12 with the root's word `w` in `rdx`: an odd word is `--exe`'s tagged result, checked
and rendered by blocks 13–16 as `--exe` does (`PrintsResult`, or the `notValue` report); at an
enumeration an even word is reported as not a value; at `Nat` an even word goes to the render
blocks (block 77). `cells_output_big` is the render blocks' last block (102): the line rendered in
the region is written to standard output and the process exits with status 0. Blocks 13–16 are
proved for any shell holding `--exe`'s blocks (`ExeAt`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (ReportsMsg PrintsResult renderPlain natDecimal natDecimal_eq_step natDecimal_length_le
  natDecimal_lt_ten writeSeq_nil plainResultOk)
open SB CB

/-- Rewrites block `b` of an `ExeAt` shell to `--exe`'s block and then to `l`'s literal. -/
local macro "eb " h:term:max b:term:max l:term : tactic =>
  `(tactic| (rw [ExeAt.block $h $b (by decide) (by decide) (by decide) (by decide) (by decide), $l:term]; try rfl))

private theorem write8_slice_cons {mem : Memory} {pos : Word} {rest : List UInt8} {b : Word}
    (hpos : pos.toNat ≥ 1) (hhi : pos.toNat + rest.length < 2 ^ 64)
    (hslice : slice mem pos rest.length = rest) :
    slice (mem.write .w8 (pos - 1) b) (pos - 1) (rest.length + 1) =
      UInt8.ofNat b.toNat :: rest := by
  have hsub : (pos - 1).toNat = pos.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hpos)]
    rfl
  apply List.ext_getElem
  · simp [slice_length]
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      show (mem.writeLittle (pos - 1) b 1).bytes (pos - 1 + UInt64.ofNat 0) = UInt8.ofNat b.toNat
      rw [Memory.writeLittle_bytes _ _ _ (by decide) (by decide), byte_of]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hne : pos - 1 + UInt64.ofNat (i' + 1) ≠ pos - 1 := by
        intro heq
        have h1' := congrArg UInt64.toNat heq
        rw [toNat_add_small _ (i' + 1) (by rw [slice_length] at h1; omega), hsub] at h1'
        omega
      have hne' : ∀ j < Width.w8.bytes, pos - 1 + UInt64.ofNat (i' + 1) ≠ (pos - 1) + UInt64.ofNat j := by
        intro j hj
        have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
        subst hj0
        simpa using hne
      rw [write_bytes_apart hne']
      have haddr : pos - 1 + UInt64.ofNat (i' + 1) = pos + UInt64.ofNat i' := by
        apply UInt64.toNat_inj.mp
        rw [toNat_add_small _ (i' + 1) (by rw [slice_length] at h1; omega),
            toNat_add_small _ i' (by rw [slice_length] at h1; omega), hsub]
        omega
      rw [haddr]
      have hget := congrArg (fun l => l[i']?) hslice
      have hi' : i' < rest.length := by rw [slice_length] at h1; omega
      simp only [slice, List.getElem?_map, List.getElem?_range, hi',
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at hget
      exact hget

private theorem slice_write64_apart {P : ShellAt} {s : Spec} (hE : ExeAt P s) {mem : Memory} {pos : Nat} {val : Word}
    (hlo : 40 ≤ pos) (hhi : pos ≤ 103) :
    slice (mem.write .w64 (UInt64.ofNat s.layout.shellTop - 8) val)
      (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) =
    slice mem (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  apply List.ext_getElem
  · simp [slice_length]
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    rw [write_bytes_apart]
    intro j hj heq
    have h1' : (UInt64.ofNat (s.layout.stackTop + pos) + UInt64.ofNat i).toNat =
        s.layout.stackTop + pos + i := by
      rw [← UInt64.ofNat_add, toNat_small (by rw [slice_length] at h1; omega)]
    have h2' : (UInt64.ofNat s.layout.shellTop - 8 + UInt64.ofNat j).toNat =
        s.layout.shellTop - 8 + j := by
      have hsub : (UInt64.ofNat s.layout.shellTop - 8).toNat = s.layout.shellTop - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]; omega),
          toNat_small (by omega)]; rfl
      rw [toNat_add_small _ j (by simp [Width.bytes] at hj; omega), hsub]
    have h3 := congrArg UInt64.toNat heq
    rw [h1', h2'] at h3
    rw [slice_length] at h1
    omega


section
variable {P : ShellAt} {s : Spec} (hE : ExeAt P s)
include hE

/-- The call of `write` and `exit 0` closing block 16 (`B.output`), for `.nat` and `.enum k`.
Taking `k : Core` as a parameter keeps the `Core.setReg` chain abstract in the kernel. -/
private theorem exe_output_call_write {kind : ResultKind} {v : Nat} {j : Nat}
    {k : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hcall : (blockAt (P.prog) 16).instructions[j]? = some (.instr (.call (UInt32.ofNat 18))))
    (hmov0 : (blockAt (P.prog) 16).instructions[j + 1]? = some (SB.mI .rdi 0))
    (hsz : (blockAt (P.prog) 16).instructions.size = j + 2)
    (hjmp : (blockAt (P.prog) 16).terminator = SB.jmp 17)
    (hdi : k.readReg .rdi = 1)
    (hrsp : k.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hsi : k.readReg .rsi = UInt64.ofNat (s.layout.stackTop + pos))
    (hdx : (k.readReg .rdx).toNat = (renderPlain kind v).length)
    (hlo : 40 ≤ pos) (hhi : pos ≤ 103)
    (hlen : (renderPlain kind v).length = 104 - pos)
    (hslice : slice k.memory (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) = renderPlain kind v)
    {n : Nat} {σ : List Sys} (ht1 : TraceN P.image n ⟨k, P.addr 16 j, fl⟩ σ) :
    PrintsResult kind v σ := by
  have ecall := ShellAt.step_call (P := P) (b := 16) (j := j) hE.lt (t := UInt32.ofNat 18)
    hcall (s := ⟨k, P.addr 16 j, fl⟩) rfl
  cases hw : k.memory.write64? (k.readReg .rsp - 8) (P.addr 16 (j + 1)) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 1 0 (renderPlain kind v)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨-, ht2⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    have hmemEq : mem' = k.memory.write .w64 (UInt64.ofNat s.layout.shellTop - 8) (P.addr 16 (j + 1)) := by
      rw [hrsp] at hw; exact write?_ok hw
    have hslice' : slice mem' (k.readReg .rsi) (renderPlain kind v).length = renderPlain kind v := by
      rw [hsi, hmemEq, hlen, slice_write64_apart hE hlo hhi, hslice]
    have hretW : mem'.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr 16 (j + 1) := by
      rw [hmemEq]; exact write_read64_same _ _ _
    rw [hrsp] at ht2
    exact exe_write_loop hE _ (fd := 1) (status := 0) (retAddr := P.addr 16 (j + 1))
      (rest := renderPlain kind v)
      (st := ⟨{ k.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem' }, P.addr 18 0, fl⟩)
      rfl hdi hdx hslice' rfl hretW
      (fun c' fl' n' σ' _ _ _ _ ht' => by
        have ea := ShellAt.step_movI (P := P) (b := 16) (j := j + 1) hE.lt (r := .rdi) (v := 0) hmov0 c' fl'
        have eb := ShellAt.step_jump (P := P) (b := 16) hE.lt (t := UInt32.ofNat 17) hjmp
          (s := ⟨c'.setReg .rdi 0, P.addr 16 (j + 2), fl'⟩) (by rw [hsz])
        rcases TraceN.through (run_comp (run_one ea) (run_one eb)) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · exact exe_exit_path hE (st := ⟨c'.setReg .rdi 0, P.addr 17 0, fl'⟩) rfl ht'')
      ht2

private theorem exe_output_nat (hkind : s.result = .nat) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (s.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 16 0, fl⟩ σ) :
    PrintsResult .nat v σ := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have hlenEq : (natDecimal v ++ [10]).length = 104 - pos := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e1 := ShellAt.step_lea (P := P) (b := 16) (j := 0) hE.lt
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind)) core fl
  let k1 := core.setReg .rdx ((SB.at_ .rbp 104).eval core)
  obtain ⟨f2, e2⟩ := ShellAt.step_alu (P := P) (b := 16) (j := 1) hE.lt
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind)) k1 fl
  let k2 := k1.writeReg .w64 .rdx (AluOp.sub.eval (k1.readReg .rdx) (k1.readReg .rsi))
  have e3 := ShellAt.step_movI (P := P) (b := 16) (j := 2) hE.lt (r := .rdi) (v := 1)
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind)) k2 f2
  let k3 := k2.setReg .rdi 1
  rcases TraceN.through (run_comp (run_one e1) (run_comp (run_one e2) (run_one e3))) ht with
    rfl | ⟨-, ht1⟩
  · exact writeSeq_nil 1 0 (renderPlain .nat v)
  have hdxVal : (k3.readReg .rdx).toNat = (renderPlain .nat v).length := by
    have h104 : (SB.at_ .rbp 104).eval core = UInt64.ofNat (s.layout.stackTop + 104) := by
      rw [eval_at core .rbp (by decide), hrbp, ← UInt64.ofNat_add]
    have hk2dx : k3.readReg .rdx = UInt64.ofNat (s.layout.stackTop + 104) -
        UInt64.ofNat (s.layout.stackTop + pos) := by
      change (SB.at_ .rbp 104).eval core - core.readReg .rsi = _
      rw [h104, hsi]
    rw [hk2dx, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
      toNat_small (by omega), toNat_small (by omega)]
    simp only [renderPlain]
    omega
  exact exe_output_call_write hE (kind := .nat) (v := v) (j := 3) (k := k3) (fl := f2) (pos := pos)
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind))
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind))
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind))
    (by eb hE 16 (Plain.PB.block_output_nat _ hkind))
    rfl hrsp hsi hdxVal (by omega) hhi hlenEq hslice ht1

private theorem exe_output_enum {k : Nat} (hkind : s.result = .enum k) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (s.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 16 0, fl⟩ σ) :
    PrintsResult (.enum k) v σ := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have hlenEq : (natDecimal v ++ [10]).length = 104 - pos := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e0 := ShellAt.step_movI (P := P) (b := 16) (j := 0) hE.lt (r := .rdx) (v := 35)
    (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) core fl
  let c0 := core.setReg .rdx (UInt64.ofNat 35)
  obtain ⟨f1, e1⟩ := ShellAt.step_alu (P := P) (b := 16) (j := 1) hE.lt
    (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) c0 fl
  let c1 := c0.writeReg .w64 .rsi (AluOp.sub.eval (c0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
  rcases TraceN.through (run_comp (run_one e0) (run_one e1)) ht with rfl | ⟨-, ht0⟩
  · exact writeSeq_nil 1 0 (renderPlain (.enum k) v)
  rcases ShellAt.step_store8 (P := P) (b := 16) (j := 2) hE.lt
    (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) c1 f1 with
    ⟨mem0, hw0, e2⟩ | ⟨_, efault⟩
  · let c2 : Core := { c1 with memory := mem0 }
    have e3 := ShellAt.step_lea (P := P) (b := 16) (j := 3) hE.lt
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) c2 f1
    let c3 := c2.setReg .rdx ((SB.at_ .rbp 104).eval c2)
    obtain ⟨f4, e4⟩ := ShellAt.step_alu (P := P) (b := 16) (j := 4) hE.lt
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) c3 f1
    let c4 := c3.writeReg .w64 .rdx (AluOp.sub.eval (c3.readReg .rdx) (c3.readReg .rsi))
    have e5 := ShellAt.step_movI (P := P) (b := 16) (j := 5) hE.lt (r := .rdi) (v := 1)
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind)) c4 f4
    let c5 := c4.setReg .rdi 1
    rcases TraceN.through (run_comp (run_one e2) (run_comp (run_one e3) (run_comp (run_one e4) (run_one e5)))) ht0 with
      rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain (.enum k) v)
    have heqPos : UInt64.ofNat (s.layout.stackTop + (pos - 1)) =
        UInt64.ofNat (s.layout.stackTop + pos) - 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
        toNat_small (by omega), toNat_small (by omega)]
      show s.layout.stackTop + (pos - 1) = s.layout.stackTop + pos - 1; omega
    have hsi1 : c1.readReg .rsi = UInt64.ofNat (s.layout.stackTop + (pos - 1)) := by
      change core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, show signExtend32 (UInt32.ofNat 1) = 1 by decide, heqPos]
    have hmem0Eq : mem0 = core.memory.write .w8 (UInt64.ofNat (s.layout.stackTop + pos) - 1) (UInt64.ofNat 35) := by
      have heval : (SB.at_ .rsi).eval c1 = UInt64.ofNat (s.layout.stackTop + pos) - 1 := by
        rw [eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi1, heqPos]
      rw [heval] at hw0
      exact write?_ok hw0
    have hslice0 : slice mem0 (UInt64.ofNat (s.layout.stackTop + (pos - 1))) (104 - (pos - 1)) =
        renderPlain (.enum k) v := by
      rw [hmem0Eq, heqPos, show 104 - (pos - 1) = (104 - pos) + 1 by omega]
      have hws := write8_slice_cons (mem := core.memory) (pos := UInt64.ofNat (s.layout.stackTop + pos))
        (rest := natDecimal v ++ [10]) (b := UInt64.ofNat 35)
        (by rw [toNat_small (by omega)]; omega)
        (by rw [toNat_small (by omega), hlenEq]; omega)
        (by rw [hlenEq]; exact hslice)
      rw [hlenEq] at hws
      exact hws
    have hdxVal : (c5.readReg .rdx).toNat = (renderPlain (.enum k) v).length := by
      have h104 : (SB.at_ .rbp 104).eval c2 = UInt64.ofNat (s.layout.stackTop + 104) := by
        have hbp2 : c2.readReg .rbp = UInt64.ofNat s.layout.stackTop := hrbp
        rw [eval_at c2 .rbp (by decide), hbp2, ← UInt64.ofNat_add]
      have hc5dx : c5.readReg .rdx = UInt64.ofNat (s.layout.stackTop + 104) -
          UInt64.ofNat (s.layout.stackTop + (pos - 1)) := by
        change (SB.at_ .rbp 104).eval c2 - c1.readReg .rsi = _
        rw [h104, hsi1]
      rw [hc5dx, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega),
        toNat_small (by omega), toNat_small (by omega)]
      simp only [renderPlain, List.cons_append, List.length_cons]
      have : (natDecimal v).length + 1 = 104 - pos := by simpa using hlenEq
      omega
    have hrlen : (renderPlain (.enum k) v).length = 104 - (pos - 1) := by
      simp only [renderPlain, List.cons_append, List.length_cons]
      have : (natDecimal v).length + 1 = 104 - pos := by simpa using hlenEq
      omega
    exact exe_output_call_write hE (kind := .enum k) (v := v) (j := 6) (k := c5) (fl := f4) (pos := pos - 1)
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind))
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind))
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind))
      (by eb hE 16 (Plain.PB.block_output_enum _ k hkind))
      rfl hrsp hsi1 hdxVal (by omega) (by omega) hrlen hslice0 ht1
  · have := TraceN.nil_of_step_fault efault ht0
    subst this
    exact writeSeq_nil 1 0 (renderPlain (.enum k) v)

/-- `B.output` (block 16): optionally prepends `'#'` for `.enum _`, calls `B.write`
with `fd = 1`, and exits `0`. -/
private theorem exe_output_path {kind : ResultKind} (hkind : s.result = kind) {v : Nat}
    {core : Core} {fl : ByteEval.Flags} {pos : Nat}
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat (s.layout.stackTop + pos))
    (hlo : 41 ≤ pos) (hhi : pos ≤ 103)
    (hslice : slice core.memory (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 16 0, fl⟩ σ) :
    PrintsResult kind v σ := by
  cases kind with
  | nat => exact exe_output_nat hE hkind hrbp hrsp hsi hlo hhi hslice ht
  | enum k => exact exe_output_enum hE hkind hrbp hrsp hsi hlo hhi hslice ht

/-- `B.digit` loop (block 15): renders `m` right-to-left into `[rbp+41 .. rbp+pos)`
before existing suffix `suf` at `[rbp+pos .. rbp+104)`, then jumps to `B.output`. -/
private theorem exe_digit_loop {kind : ResultKind} (hkind : s.result = kind) {v : Nat} :
    ∀ (m : Nat) {pos : Nat} {suf : List UInt8} {core : Core} {fl : ByteEval.Flags} {n : Nat} {σ : List Sys},
      core.readReg .rax = UInt64.ofNat m →
      m < 2 ^ 63 →
      natDecimal m ++ suf = natDecimal v ++ [10] →
      core.readReg .rbp = UInt64.ofNat s.layout.stackTop →
      core.readReg .rsp = UInt64.ofNat s.layout.shellTop →
      core.readReg .rsi = UInt64.ofNat (s.layout.stackTop + pos) →
      41 + (natDecimal m).length ≤ pos →
      pos ≤ 103 →
      slice core.memory (UInt64.ofNat (s.layout.stackTop + pos)) (104 - pos) = suf →
      TraceN P.image n ⟨core, P.addr 15 0, fl⟩ σ →
      PrintsResult kind v σ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro pos suf core fl n σ hax hm hdec hrbp hrsp hsi hlo hhi hslice ht
    have hL := hE.numbers
    have hd : dataBase = 268435456 := rfl
    -- block 15: mov rdx, 0; mov rcx, 10; div rcx; add rdx, 48; sub rsi, 1; st8 [rsi], rdx; test rax, rax
    have e0 := ShellAt.step_movI (P := P) (b := 15) (j := 0) hE.lt (r := .rdx) (v := 0)
      (by eb hE 15 Plain.PB.block_digit) core fl
    let c0 := core.setReg .rdx 0
    have e1 := ShellAt.step_movI (P := P) (b := 15) (j := 1) hE.lt (r := .rcx) (v := 10)
      (by eb hE 15 Plain.PB.block_digit) c0 fl
    let c1 := c0.setReg .rcx 10
    have hdivArg : 0 < (c1.readReg .rcx).toNat := by change 0 < (10 : Word).toNat; decide
    obtain ⟨f2, e2⟩ := ShellAt.step_div64 (P := P) (b := 15) (j := 2) hE.lt (by eb hE 15 Plain.PB.block_digit) c1 fl rfl hdivArg
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / (c1.readReg .rcx).toNat))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % (c1.readReg .rcx).toNat))
    obtain ⟨f3, e3⟩ := ShellAt.step_alu (P := P) (b := 15) (j := 3) hE.lt (by eb hE 15 Plain.PB.block_digit) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := ShellAt.step_alu (P := P) (b := 15) (j := 4) hE.lt (by eb hE 15 Plain.PB.block_digit) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
        (run_comp (run_one e2) (run_comp (run_one e3) (run_one e4))))) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    rcases ShellAt.step_store8 (P := P) (b := 15) (j := 5) hE.lt (by eb hE 15 Plain.PB.block_digit) c4 f4 with
      ⟨mem', hw, e5⟩ | ⟨_, efault⟩
    · let c5 : Core := { c4 with memory := mem' }
      rcases TraceN.through (run_one e5) ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 1 0 (renderPlain kind v)
      have hc2ax : c5.readReg .rax = UInt64.ofNat (m / 10) := by
        change UInt64.ofNat ((core.readReg .rax).toNat / (10 : Word).toNat) = _
        rw [hax, toNat_small (by omega), show (10 : Word).toNat = 10 from rfl]
      have hc4dx : c4.readReg .rdx = UInt64.ofNat (m % 10 + 48) := by
        change UInt64.ofNat ((core.readReg .rax).toNat % (10 : Word).toNat) + signExtend32 (UInt32.ofNat 48) = _
        rw [hax, toNat_small (by omega), show (10 : Word).toNat = 10 from rfl,
          show signExtend32 (UInt32.ofNat 48) = UInt64.ofNat 48 by decide, ← UInt64.ofNat_add]
      have hc4si : c4.readReg .rsi = UInt64.ofNat (s.layout.stackTop + (pos - 1)) := by
        have hsub1 : UInt64.ofNat (s.layout.stackTop + pos) - signExtend32 (UInt32.ofNat 1) =
            UInt64.ofNat (s.layout.stackTop + (pos - 1)) := by
          rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
            toNat_small (by omega), toNat_small (by omega)]
          show s.layout.stackTop + pos - 1 = s.layout.stackTop + (pos - 1); omega
        change core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
        rw [hsi]; exact hsub1
      have hsufLen : suf.length = 104 - pos := by
        have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
      have hslice' : slice mem' (UInt64.ofNat (s.layout.stackTop + (pos - 1))) (104 - (pos - 1)) =
          UInt8.ofNat (m % 10 + 48) :: suf := by
        have heqPos : UInt64.ofNat (s.layout.stackTop + (pos - 1)) =
            UInt64.ofNat (s.layout.stackTop + pos) - 1 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (1 : Word).toNat = 1 from rfl]; omega),
            toNat_small (by omega), toNat_small (by omega)]
          show s.layout.stackTop + (pos - 1) = s.layout.stackTop + pos - 1; omega
        have heval : (SB.at_ .rsi).eval c4 = UInt64.ofNat (s.layout.stackTop + pos) - 1 := by
          rw [eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hc4si, heqPos]
        have hmemEq : mem' = core.memory.write .w8 (UInt64.ofNat (s.layout.stackTop + pos) - 1)
            (UInt64.ofNat (m % 10 + 48)) := by
          rw [heval, hc4dx] at hw; exact write?_ok hw
        rw [hmemEq, heqPos, show 104 - (pos - 1) = (104 - pos) + 1 by omega]
        have hws := write8_slice_cons (mem := core.memory) (pos := UInt64.ofNat (s.layout.stackTop + pos))
          (rest := suf) (b := UInt64.ofNat (m % 10 + 48))
          (by rw [toNat_small (by omega)]; omega)
          (by rw [toNat_small (by omega), hsufLen]; omega)
          (by rw [hsufLen]; exact hslice)
        rw [hsufLen] at hws
        rw [hws, toNat_small (by omega)]
      by_cases hq : m / 10 = 0
      · have hlt10 : m < 10 := by omega
        have hax0 : (c5.readReg .rax != 0) = false := by rw [hc2ax, hq]; rfl
        obtain ⟨f6, e6⟩ := ShellAt.run_ifNz (P := P) (b := 15) (j := 6) hE.lt (by eb hE 15 Plain.PB.block_digit)
          (by eb hE 15 Plain.PB.block_digit) c5 f4 hax0
        rcases TraceN.through e6 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 1 0 (renderPlain kind v)
        have hdec' : UInt8.ofNat (m % 10 + 48) :: suf = natDecimal v ++ [10] := by
          rw [← hdec, natDecimal_lt_ten hlt10, Nat.mod_eq_of_lt hlt10]; rfl
        have hposLo : 41 ≤ pos - 1 := by
          have : (natDecimal m).length = 1 := by rw [natDecimal_lt_ten hlt10]; rfl
          omega
        exact exe_output_path hE hkind (core := c5) (pos := pos - 1)
          (by exact hrbp) (by exact hrsp) hc4si hposLo (by omega)
          (by change slice mem' _ _ = _; rw [hslice', hdec']) ht3
      · have haxNz : (c5.readReg .rax != 0) = true := by
          rw [hc2ax]
          have hne : UInt64.ofNat (m / 10) ≠ 0 := by
            intro h0
            have := congrArg UInt64.toNat h0
            rw [toNat_small (by omega)] at this
            exact hq this
          simpa using hne
        obtain ⟨f6, e6⟩ := ShellAt.run_ifNz (P := P) (b := 15) (j := 6) hE.lt (by eb hE 15 Plain.PB.block_digit)
          (by eb hE 15 Plain.PB.block_digit) c5 f4 haxNz
        rcases TraceN.through e6 ht2 with rfl | ⟨-, ht3⟩
        · exact writeSeq_nil 1 0 (renderPlain kind v)
        have hdec' : natDecimal (m / 10) ++ (UInt8.ofNat (m % 10 + 48) :: suf) = natDecimal v ++ [10] := by
          rw [← hdec, natDecimal_eq_step m hq, List.append_assoc]; rfl
        have hlenStep : (natDecimal m).length = (natDecimal (m / 10)).length + 1 := by
          rw [natDecimal_eq_step m hq, List.length_append, List.length_singleton]
        exact ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) (pos := pos - 1)
          (suf := UInt8.ofNat (m % 10 + 48) :: suf) (core := c5)
          hc2ax (by omega) hdec' hrbp hrsp hc4si (by omega) (by omega) hslice' ht3
    · have := TraceN.nil_of_step_fault efault ht1
      subst this
      exact writeSeq_nil 1 0 (renderPlain kind v)

/-- `B.render` (block 14) → `B.digit` → `B.output`. -/
private theorem exe_render_path {kind : ResultKind} (hkind : s.result = kind) {v : Nat}
    (hv : v < 2 ^ 63) {core : Core} {fl : ByteEval.Flags}
    (hax : core.readReg .rax = UInt64.ofNat v)
    (hrbp : core.readReg .rbp = UInt64.ofNat s.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨core, P.addr 14 0, fl⟩ σ) :
    PrintsResult kind v σ := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have e0 := ShellAt.step_lea (P := P) (b := 14) (j := 0) hE.lt (by eb hE 14 Plain.PB.block_render) core fl
  let c0 := core.setReg .rsi ((SB.at_ .rbp 103).eval core)
  have e1 := ShellAt.step_movI (P := P) (b := 14) (j := 1) hE.lt (r := .r8) (v := 10)
    (by eb hE 14 Plain.PB.block_render) c0 fl
  let c1 := c0.setReg .r8 10
  rcases TraceN.through (run_comp (run_one e0) (run_one e1)) ht with rfl | ⟨-, ht0⟩
  · exact writeSeq_nil 1 0 (renderPlain kind v)
  rcases ShellAt.step_store8 (P := P) (b := 14) (j := 2) hE.lt (by eb hE 14 Plain.PB.block_render) c1 fl with
    ⟨mem', hw, e2⟩ | ⟨_, efault⟩
  · let c2 : Core := { c1 with memory := mem' }
    have e3 := ShellAt.step_jump (P := P) (b := 14) hE.lt (t := UInt32.ofNat 15)
      (by eb hE 14 Plain.PB.block_render) (s := ⟨c2, P.addr 14 3, fl⟩) (by eb hE 14 Plain.PB.block_render)
    rcases TraceN.through (run_comp (run_one e2) (run_one e3)) ht0 with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 1 0 (renderPlain kind v)
    have hsi : c2.readReg .rsi = UInt64.ofNat (s.layout.stackTop + 103) := by
      change (SB.at_ .rbp 103).eval core = _
      rw [eval_at core .rbp (by decide), hrbp, ← UInt64.ofNat_add]
    have hmemEq : mem' = core.memory.write .w8 (UInt64.ofNat (s.layout.stackTop + 103)) 10 := by
      have heval : (SB.at_ .rsi).eval c1 = UInt64.ofNat (s.layout.stackTop + 103) := by
        rw [eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hsi
      rw [heval] at hw; exact write?_ok hw
    have hslice : slice mem' (UInt64.ofNat (s.layout.stackTop + 103)) (104 - 103) = [10] := by
      rw [hmemEq]
      simp only [slice, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil]
      show [(core.memory.writeLittle (UInt64.ofNat (s.layout.stackTop + 103)) 10 1).bytes
        (UInt64.ofNat (s.layout.stackTop + 103) + UInt64.ofNat 0)] = [10]
      rw [Memory.writeLittle_bytes _ _ _ (by decide) (by decide), byte_of]
      rfl
    have ⟨_, hlen19⟩ := natDecimal_length_le v hv
    exact exe_digit_loop hE hkind (v := v) v (pos := 103) (suf := [10]) (core := c2)
      hax hv rfl hrbp hrsp hsi (by omega) (Nat.le_refl _) hslice ht1
  · have := TraceN.nil_of_step_fault efault ht0
    subst this
    exact writeSeq_nil 1 0 (renderPlain kind v)


end

/-! ## The cells shell's block 12 -/

/-- Where block 12 sends an even word: the render blocks at `Nat`, the `notValue` report at an
enumeration. -/
def evenTarget : ResultKind → Nat
  | .nat => B.render0
  | .enum _ => X86.Exe.B.message .notValue

private theorem cells_block12 {input : X86.Exe.Input} (ce : Certified input) :
    (blockAt (cellsAt ce).prog 12).instructions =
      #[mR .rax .rdx, mR .rcx .rdx, .instr (Instr.alu .and .w32 .rcx (.imm 1))] ∧
    (blockAt (cellsAt ce).prog 12).terminator = cmpI .rcx 0 .eq (evenTarget input.result) 13 := by
  rw [cellsAt_prog]
  cases hk : input.result with
  | nat => rw [CBk.block_result_nat _ hk]; exact ⟨rfl, rfl⟩
  | enum k => rw [CBk.block_result_enum _ k hk]; exact ⟨rfl, rfl⟩

/-- **From block 12** with the root's word `w` in `rdx`: an odd word is checked and rendered as
`--exe` does it (`plainResultOk`); an even word is reported as not a value at an enumeration and
reaches the render blocks (block 77) at `Nat` with the memory and every register but `rax` and
`rcx` as at block 12. -/
theorem cells_result_path {input : X86.Exe.Input} (ce : Certified input) {core : Core} {fl : ByteEval.Flags}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hfile : FileIn (cellsAt ce) core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨core, (cellsAt ce).addr 12 0, fl⟩ σ) :
    ((core.readReg .rdx).toNat % 2 = 1 ∧
      if plainResultOk input.result (core.readReg .rdx) then
        PrintsResult input.result ((core.readReg .rdx).toNat / 2) σ
      else ReportsMsg input.arity .notValue σ) ∨
    ((core.readReg .rdx).toNat % 2 = 0 ∧ input.result ≠ .nat ∧ ReportsMsg input.arity .notValue σ) ∨
    ((core.readReg .rdx).toNat % 2 = 0 ∧ input.result = .nat ∧
      (σ = [] ∨ ∃ c fl' n', TraceN ce.bytes n' ⟨c, (cellsAt ce).addr B.render0 0, fl'⟩ σ ∧
        c.memory = core.memory ∧ ∀ r, r ≠ .rax → r ≠ .rcx → c.readReg r = core.readReg r)) := by
  have hE := cellsExeAt ce
  have h12 := cells_block12 ce
  have hb12 : 12 < (cellsAt ce).prog.blocks.size := hE.lt
  have hb13 : 13 < (cellsAt ce).prog.blocks.size := hE.lt
  let w := core.readReg .rdx
  have hwlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have e0 := ShellAt.step_movR (P := cellsAt ce) (b := 12) (j := 0) hb12 (d := .rax) (s := .rdx)
    (by rw [h12.1]; rfl) core fl
  let c0 := core.setReg .rax w
  have e1 := ShellAt.step_movR (P := cellsAt ce) (b := 12) (j := 1) hb12 (d := .rcx) (s := .rdx)
    (by rw [h12.1]; rfl) c0 fl
  let c1 := c0.setReg .rcx w
  obtain ⟨f2, e2⟩ := ShellAt.step_alu (P := cellsAt ce) (b := 12) (j := 2) hb12 (by rw [h12.1]; rfl) c1 fl
  let c2 := c1.writeReg .w32 .rcx (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
  have hcx : (c2.readReg .rcx).toNat = w.toNat % 2 := by
    change (Width.w32.truncate (w &&& signExtend32 (UInt32.ofNat 1))).toNat = _
    exact odd_test w
  have htgt : evenTarget input.result < 2 ^ 32 := by unfold evenTarget; split <;> decide
  by_cases hodd : w.toNat % 2 = 1
  · refine .inl ⟨hodd, ?_⟩
    have hcxNe : c2.readReg .rcx ≠ 0 := ne_of_toNat (by rw [hcx]; change w.toNat % 2 ≠ 0; omega)
    have hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, holds_eq]
      simpa using hcxNe
    obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cellsAt ce) (b := 12) (j := 3) hb12 (by rw [h12.1]; rfl)
      h12.2 c2 f2 hcond htgt
    have hax3 : ∀ c3 : Core, c3 = c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩ →
        c3.readReg .rax = UInt64.ofNat (w.toNat / 2) := by
      intro c3 hc3
      subst hc3
      apply UInt64.toNat_inj.mp
      change ({ toBitVec := (ShiftOp.shr.apply .w64 w (shiftCount .w64 (UInt64.ofNat 1))).setWidth 64 } : Word).toNat = _
      rw [shr_toNat w 1 (by decide), toNat_small (by omega)]
    cases hkind : input.result with
    | nat =>
      have hok : plainResultOk .nat w = true := by simp [plainResultOk, hodd]
      rw [hok]; simp only [↓reduceIte]
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact writeSeq_nil 1 0 (renderPlain .nat (w.toNat / 2))
      obtain ⟨f4, e4⟩ := ShellAt.step_shr (P := cellsAt ce) (b := 13) (j := 0) hb13
        (by eb hE 13 (Plain.PB.block_tag_nat _ hkind)) c2 f3
      let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      have e5 := ShellAt.step_jump (P := cellsAt ce) (b := 13) hb13 (t := UInt32.ofNat 14)
        (by eb hE 13 (Plain.PB.block_tag_nat _ hkind)) (s := ⟨c3, (cellsAt ce).addr 13 1, f4⟩)
        (by eb hE 13 (Plain.PB.block_tag_nat _ hkind))
      rcases TraceN.through (run_comp (run_one e4) (run_one e5)) ht1 with rfl | ⟨-, ht2⟩
      · exact writeSeq_nil 1 0 (renderPlain .nat (w.toNat / 2))
      exact exe_render_path hE hkind (v := w.toNat / 2) (by omega) (hax3 c3 rfl) hrbp hrsp ht2
    | enum k =>
      have hklt : k < 2 ^ 31 := by
        have hr := hE.resultOk
        change resultKindOk input.result = true at hr
        rw [hkind] at hr
        simp only [resultKindOk, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.2
      have hseK : signExtend32 (UInt32.ofNat k) = UInt64.ofNat k := by
        have hk32 : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by show k < 4294967296; omega)
        have hlt32 : UInt32.ofNat k < 2147483648 := by
          rw [UInt32.lt_iff_toNat_lt, hk32]; show k < 2147483648; omega
        simp only [signExtend32, hlt32, ↓reduceIte]
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64, hk32, toNat_small (by omega)]
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · by_cases hlt : w.toNat / 2 < k
        · have hok : plainResultOk (.enum k) w = true := by simp [plainResultOk, hodd, hlt]
          rw [hok]; simp only [↓reduceIte]
          exact writeSeq_nil 1 0 (renderPlain (.enum k) (w.toNat / 2))
        · have hnok : plainResultOk (.enum k) w = false := by simp [plainResultOk, hlt]
          rw [hnok]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact writeSeq_nil 2 _ _
      obtain ⟨f4, e4⟩ := ShellAt.step_shr (P := cellsAt ce) (b := 13) (j := 0) hb13
        (by eb hE 13 (Plain.PB.block_tag_enum _ k hkind)) c2 f3
      let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      have hax3' := hax3 c3 rfl
      by_cases hlt : w.toNat / 2 < k
      · have hok : plainResultOk (.enum k) w = true := by simp [plainResultOk, hodd, hlt]
        rw [hok]; simp only [↓reduceIte]
        have hgeF : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat k)) = false := by
          rw [hax3', hseK, holds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_false (by omega)
        obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cellsAt ce) (b := 13) (j := 1) hb13
          (by eb hE 13 (Plain.PB.block_tag_enum _ k hkind))
          (by eb hE 13 (Plain.PB.block_tag_enum _ k hkind)) c3 f4 hgeF
        rcases TraceN.through (run_comp (run_one e4) e5) ht1 with rfl | ⟨-, ht2⟩
        · exact writeSeq_nil 1 0 (renderPlain (.enum k) (w.toNat / 2))
        exact exe_render_path hE hkind (v := w.toNat / 2) (by omega) hax3' hrbp hrsp ht2
      · have hnok : plainResultOk (.enum k) w = false := by simp [plainResultOk, hlt]
        rw [hnok]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hgeT : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat k)) = true := by
          rw [hax3', hseK, holds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
          exact decide_eq_true (by omega)
        obtain ⟨f5, e5⟩ := ShellAt.run_cmpI (P := cellsAt ce) (b := 13) (j := 1) hb13
          (by eb hE 13 (Plain.PB.block_tag_enum _ k hkind))
          (by eb hE 13 (Plain.PB.block_tag_enum _ k hkind)) c3 f4 hgeT
        rcases TraceN.through (run_comp (run_one e4) e5) ht1 with rfl | ⟨-, ht2⟩
        · exact writeSeq_nil 2 _ _
        exact exe_report_path hE .notValue (core := c3) hfile ht2
  · have heven : w.toNat % 2 = 0 := by omega
    have hcx0 : c2.readReg .rcx = 0 := UInt64.toNat_inj.mp (by rw [hcx]; exact heven)
    have hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hcx0]; decide
    obtain ⟨f3, e3⟩ := ShellAt.run_cmpI (P := cellsAt ce) (b := 12) (j := 3) hb12 (by rw [h12.1]; rfl)
      h12.2 c2 f2 hcond htgt
    have hregs : ∀ r, r ≠ .rax → r ≠ .rcx → c2.readReg r = core.readReg r := by
      intro r h1 h2
      cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    cases hkind : input.result with
    | nat =>
      rw [hkind] at e3
      refine .inr (.inr ⟨heven, rfl, ?_⟩)
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact .inl rfl
      exact .inr ⟨c2, f3, _, ht1, rfl, hregs⟩
    | enum k =>
      rw [hkind] at e3
      refine .inr (.inl ⟨heven, fun h => ResultKind.noConfusion h, ?_⟩)
      rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1)
          (run_comp (run_one e2) e3))) ht with rfl | ⟨-, ht1⟩
      · exact writeSeq_nil 2 _ _
      exact exe_report_path hE .notValue (core := c2) hfile ht1

/-! ## The render blocks' output (block 102) -/

/-- The call of `write` and `exit 0` closing a line's output block `b`, from instruction 3 with
the line in the region at `rsi`. Taking `k : Core` as a parameter keeps the `Core.setReg` chain
abstract in the kernel. -/
private theorem exe_line_call {P : ShellAt} {s : Spec} (hE : ExeAt P s) {b : Nat} (hb : b < P.prog.blocks.size)
    (hblk : blockAt P.prog b =
      ⟨#[mR .rdx .rbx, subR .rdx .rsi, mI .rdi 1, callB X86.Exe.B.write, mI .rdi 0], jmp X86.Exe.B.exit⟩)
    {k : Core} {fl : ByteEval.Flags} {v : Nat}
    (hdi : k.readReg .rdi = 1)
    (hrsp : k.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hlo : s.layout.regionStart ≤ (k.readReg .rsi).toNat)
    (hhi : (k.readReg .rsi).toNat + (natDecimal v ++ [10]).length < 2 ^ 64)
    (hdx : (k.readReg .rdx).toNat = (renderPlain .nat v).length)
    (hslice : slice k.memory (k.readReg .rsi) (natDecimal v ++ [10]).length = natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht1 : TraceN P.image n ⟨k, P.addr b 3, fl⟩ σ) :
    PrintsResult .nat v σ := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have ecall := ShellAt.step_call (P := P) (b := b) (j := 3) hb
    (t := UInt32.ofNat 18) (by rw [hblk]; try rfl) (s := ⟨k, P.addr b 3, fl⟩) rfl
  cases hw : k.memory.write64? (k.readReg .rsp - 8) (P.addr b (3 + 1)) with
  | error f =>
    rw [hw] at ecall
    have := TraceN.nil_of_step_fault ecall ht1
    subst this
    exact writeSeq_nil 1 0 (renderPlain .nat v)
  | ok mem' =>
    rw [hw] at ecall
    rcases TraceN.through (run_one ecall) ht1 with rfl | ⟨-, ht2⟩
    · exact writeSeq_nil 1 0 (renderPlain .nat v)
    have hmemEq : mem' = k.memory.write .w64 (UInt64.ofNat s.layout.shellTop - 8) (P.addr b (3 + 1)) := by
      rw [hrsp] at hw; exact write?_ok hw
    have hsub8 : (UInt64.ofNat s.layout.shellTop - 8).toNat = s.layout.shellTop - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega),
        show (8 : Word).toNat = 8 from rfl]; omega), toNat_small (by omega)]; rfl
    have hslice' : slice mem' (k.readReg .rsi) (renderPlain .nat v).length = renderPlain .nat v := by
      show slice mem' (k.readReg .rsi) (natDecimal v ++ [10]).length = natDecimal v ++ [10]
      rw [← hslice, hmemEq]
      apply List.ext_getElem
      · simp only [slice_length]
      · intro i h1 _
        simp only [slice, List.getElem_map, List.getElem_range]
        rw [write_bytes_apart]
        intro j hj heq
        have hi : i < (natDecimal v ++ [10]).length := by simpa [slice_length] using h1
        have h3 := congrArg UInt64.toNat heq
        rw [toNat_add_small _ i (by omega), toNat_add_small _ j (by simp [Width.bytes] at hj; omega), hsub8] at h3
        simp [Width.bytes] at hj
        omega
    have hretW : mem'.read64 (UInt64.ofNat s.layout.shellTop - 8) = P.addr b (3 + 1) := by
      rw [hmemEq]; exact write_read64_same _ _ _
    rw [hrsp] at ht2
    exact exe_write_loop hE _ (fd := 1) (status := 0) (retAddr := P.addr b (3 + 1))
      (rest := renderPlain .nat v)
      (st := ⟨{ k.setReg .rsp (UInt64.ofNat s.layout.shellTop - 8) with memory := mem' }, P.addr 18 0, fl⟩)
      rfl hdi hdx hslice' rfl hretW
      (fun c' fl' n' σ' _ _ _ _ ht' => by
        have ea := ShellAt.step_movI (P := P) (b := b) (j := 3 + 1) hb (r := .rdi) (v := 0)
          (by rw [hblk]; try rfl) c' fl'
        have eb := ShellAt.step_jump (P := P) (b := b) hb
          (t := UInt32.ofNat 17) (by rw [hblk]; try rfl)
          (s := ⟨c'.setReg .rdi 0, P.addr b (3 + 1 + 1), fl'⟩) (by rw [hblk]; try rfl)
        rcases TraceN.through (run_comp (run_one ea) (run_one eb)) ht' with rfl | ⟨-, ht''⟩
        · exact List.nil_prefix
        · exact exe_exit_path hE (st := ⟨c'.setReg .rdi 0, P.addr 17 0, fl'⟩) rfl ht'')
      ht2

/-- **A line's output**: at a block `b` that writes `[rsi, rbx)` to standard output and exits
with status 0, with the line `natDecimal v ++ [10]` there, from the region on, and `rsp` at
`shellTop`. -/
theorem exe_output_line {P : ShellAt} {s : Spec} (hE : ExeAt P s) {b : Nat} (hb : b < P.prog.blocks.size)
    (hblk : blockAt P.prog b =
      ⟨#[mR .rdx .rbx, subR .rdx .rsi, mI .rdi 1, callB X86.Exe.B.write, mI .rdi 0], jmp X86.Exe.B.exit⟩)
    {c : Core} {fl : ByteEval.Flags} {v : Nat}
    (hrsp : c.readReg .rsp = UInt64.ofNat s.layout.shellTop)
    (hlo : s.layout.regionStart ≤ (c.readReg .rsi).toNat)
    (hle : (c.readReg .rsi).toNat ≤ (c.readReg .rbx).toNat)
    (hslice : slice c.memory (c.readReg .rsi) ((c.readReg .rbx).toNat - (c.readReg .rsi).toNat) =
      natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN P.image n ⟨c, P.addr b 0, fl⟩ σ) :
    PrintsResult .nat v σ := by
  have hlen : (natDecimal v ++ [10]).length = (c.readReg .rbx).toNat - (c.readReg .rsi).toNat := by
    have := congrArg List.length hslice; rw [slice_length] at this; exact this.symm
  have e0 := ShellAt.step_movR (P := P) (b := b) (j := 0) hb (d := .rdx) (s := .rbx)
    (by rw [hblk]; try rfl) c fl
  let k0 := c.setReg .rdx (c.readReg .rbx)
  obtain ⟨f1, e1⟩ := ShellAt.step_alu (P := P) (b := b) (j := 1) hb
    (by rw [hblk]; try rfl) k0 fl
  let k1 := k0.writeReg .w64 .rdx (AluOp.sub.eval (k0.readReg .rdx) (k0.readReg .rsi))
  have e2 := ShellAt.step_movI (P := P) (b := b) (j := 2) hb (r := .rdi) (v := 1)
    (by rw [hblk]; try rfl) k1 f1
  let k2 := k1.setReg .rdi 1
  rcases TraceN.through (run_comp (run_one e0) (run_comp (run_one e1) (run_one e2))) ht with rfl | ⟨-, ht1⟩
  · exact writeSeq_nil 1 0 (renderPlain .nat v)
  have hk2dx : (k2.readReg .rdx).toNat = (renderPlain .nat v).length := by
    change (c.readReg .rbx - c.readReg .rsi).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)]
    exact hlen.symm
  have hrb := (c.readReg .rbx).toNat_lt
  exact exe_line_call hE hb hblk (k := k2) rfl hrsp hlo
    (by show (c.readReg .rsi).toNat + _ < _; rw [hlen]; omega) hk2dx
    (by rw [hlen]; exact hslice) ht1

private theorem cells_block_output {input : X86.Exe.Input} (ce : Certified input) :
    blockAt (cellsAt ce).prog (B.render0 + RB.output) =
      ⟨#[mR .rdx .rbx, subR .rdx .rsi, mI .rdi 1, callB X86.Exe.B.write, mI .rdi 0], jmp X86.Exe.B.exit⟩ := by
  rw [cellsAt_prog, cells_block_render, render_output]

/-- **The output of the render blocks** (block 102): with the line `natDecimal v ++ [10]` in the
region at `[rsi, rbx)` and `rsp` at `shellTop`, the line is written to standard output and the
process exits with status 0. -/
theorem cells_output_big {input : X86.Exe.Input} (ce : Certified input) {c : Core} {fl : ByteEval.Flags}
    {v : Nat}
    (hrsp : c.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hlo : input.layout.regionStart ≤ (c.readReg .rsi).toNat)
    (hle : (c.readReg .rsi).toNat ≤ (c.readReg .rbx).toNat)
    (hslice : slice c.memory (c.readReg .rsi) ((c.readReg .rbx).toNat - (c.readReg .rsi).toNat) =
      natDecimal v ++ [10])
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cellsAt ce).addr (B.render0 + RB.output) 0, fl⟩ σ) :
    PrintsResult .nat v σ :=
  exe_output_line (cellsExeAt ce) (by rw [cellsAt_size]; decide) (cells_block_output ce) hrsp hlo hle hslice ht

end IxCC.X86.Exe.Cells
