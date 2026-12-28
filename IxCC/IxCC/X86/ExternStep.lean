import IxCC.X86.StreamEffects

/-!
# Position-Independent, Flag-Monotone Byte-Step Simulation (`IxCC.X86.ExternStep`)

Shared single-step simulation infrastructure for `Terminator.externBlob k` blocks,
used by `StreamCalls` / `StreamTrace`, `CompactProof`, `Layout.Proof.Linearize`, and
`Proof.BackendSharing`:

1. **`Flags.le`**: partial order on defined EFLAGS (`none ⊑ some b`), showing every
   row in `Op.exec` and `jcc` is monotone in defined flags (`op_exec_flags_mono`).
2. **Memory footprint of `ByteEval.step`** (`byteStepReads`, `byteStepWrites`,
   `byteStepHoles`, `ByteStepSafe`), covering both scalar `Op` rows and 512-bit AVX-512
   core/extended loads and stores.
3. **Decode-window transfer** (`decodeAt_window`, `decodeAt_ret_of_externBlob`).
4. **Unified core-relation step simulation** (`byteStep_sim_core`): lifts one
   `ByteEval.step k.bytes 0` to `ByteEval.step text base` at shifted RIP
   `base + off + relRip`, preserving `ByteCoreRel`, `Flags.le`, and exact frame
   preservation outside `byteStepWrites`.
-/

set_option autoImplicit false

namespace IxCC.X86.Stream

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext

/-! ## 1. Flag Monotonicity (`Flags.le`) -/

/-- `a ⊑ b` when every defined flag in `a` holds the same boolean in `b`. -/
def Flags.le (a b : ByteEval.Flags) : Prop :=
  (∀ v, a.carry = some v → b.carry = some v) ∧
  (∀ v, a.zero = some v → b.zero = some v) ∧
  (∀ v, a.sign = some v → b.sign = some v) ∧
  (∀ v, a.overflow = some v → b.overflow = some v)

theorem Flags.le_empty (b : ByteEval.Flags) : Flags.le {} b :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem Flags.le_refl (a : ByteEval.Flags) : Flags.le a a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Flags.le_trans {a b c : ByteEval.Flags} (h1 : Flags.le a b) (h2 : Flags.le b c) :
    Flags.le a c :=
  ⟨fun v h => h2.1 v (h1.1 v h), fun v h => h2.2.1 v (h1.2.1 v h),
   fun v h => h2.2.2.1 v (h1.2.2.1 v h), fun v h => h2.2.2.2 v (h1.2.2.2 v h)⟩

theorem Flags.le_restrict {a b : ByteEval.Flags} (reads : List Flag) (h : Flags.le a b) :
    Flags.le (a.restrict reads) (b.restrict reads) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v hv <;> simp only [ByteEval.Flags.restrict] at hv ⊢ <;>
    split at hv <;> rename_i hc
  · simp only [hc, ↓reduceIte]; exact h.1 v hv
  · cases hv
  · simp only [hc, ↓reduceIte]; exact h.2.1 v hv
  · cases hv
  · simp only [hc, ↓reduceIte]; exact h.2.2.1 v hv
  · cases hv
  · simp only [hc, ↓reduceIte]; exact h.2.2.2 v hv
  · cases hv

theorem Flags.le_merge {a b out : ByteEval.Flags} (effect : Flag → FlagEffect) (h : Flags.le a b) :
    Flags.le (a.merge effect out) (b.merge effect out) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v hv <;> simp only [ByteEval.Flags.merge] at hv ⊢
  · cases he : effect .cf with
    | set => rw [he] at hv; exact hv
    | unchanged => rw [he] at hv; exact h.1 v hv
    | undefined => rw [he] at hv; cases hv
  · cases he : effect .zf with
    | set => rw [he] at hv; exact hv
    | unchanged => rw [he] at hv; exact h.2.1 v hv
    | undefined => rw [he] at hv; cases hv
  · cases he : effect .sf with
    | set => rw [he] at hv; exact hv
    | unchanged => rw [he] at hv; exact h.2.2.1 v hv
    | undefined => rw [he] at hv; cases hv
  · cases he : effect .of with
    | set => rw [he] at hv; exact hv
    | unchanged => rw [he] at hv; exact h.2.2.2 v hv
    | undefined => rw [he] at hv; cases hv

theorem Flags.le_test {a b : ByteEval.Flags} {c : Condition} {v : Bool}
    (h : Flags.le a b) (ht : a.test c = some v) : b.test c = some v := by
  obtain ⟨ac, az, as, ao⟩ := a
  obtain ⟨bc, bz, bs, bo⟩ := b
  obtain ⟨hc, hz, hs, ho⟩ := h
  dsimp only at hc hz hs ho
  cases c <;> simp only [ByteEval.Flags.test, bind, Option.bind, Option.map, pure] at ht ⊢
  · exact hz v ht
  · cases az with
    | none => cases ht
    | some z => rw [hz z rfl]; exact ht
  · exact hc v ht
  · cases ac with
    | none => cases ht
    | some fc =>
      cases az with
      | none => cases ht
      | some fz => rw [hc fc rfl, hz fz rfl]; exact ht
  · cases ac with
    | none => cases ht
    | some fc =>
      cases az with
      | none => cases ht
      | some fz => rw [hc fc rfl, hz fz rfl]; exact ht
  · cases ac with
    | none => cases ht
    | some fc => rw [hc fc rfl]; exact ht
  · cases as with
    | none => cases ht
    | some fs =>
      cases ao with
      | none => cases ht
      | some fo => rw [hs fs rfl, ho fo rfl]; exact ht
  · cases as with
    | none => cases ht
    | some fs =>
      cases ao with
      | none => cases ht
      | some fo =>
        cases az with
        | none => cases ht
        | some fz => rw [hs fs rfl, ho fo rfl, hz fz rfl]; exact ht
  · cases as with
    | none => cases ht
    | some fs =>
      cases ao with
      | none => cases ht
      | some fo =>
        cases az with
        | none => cases ht
        | some fz => rw [hs fs rfl, ho fo rfl, hz fz rfl]; exact ht
  · cases as with
    | none => cases ht
    | some fs =>
      cases ao with
      | none => cases ht
      | some fo => rw [hs fs rfl, ho fo rfl]; exact ht

theorem sem_flags_mono (o : Op) {inputs : List Word} {f1 f2 : ByteEval.Flags} {out : SemOut}
    (hle : Flags.le f1 f2) (hok : (desc o).sem ⟨inputs, f1⟩ = .ok out) :
    (desc o).sem ⟨inputs, f2⟩ = .ok out := by
  rcases o with ⟨mn, w, form, src⟩
  cases mn with
  | adc =>
      rcases inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        cases form <;>
        simp only [desc, Table.adcDesc, Table.carryArithDesc, Table.adcSem] at hok ⊢ <;>
        try exact hok
      all_goals
        cases hc : f1.carry with
        | none => simp [hc] at hok
        | some cf => rw [hc] at hok; rw [hle.1 cf hc]; exact hok
  | sbb =>
      rcases inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        cases form <;>
        simp only [desc, Table.sbbDesc, Table.carryArithDesc, Table.sbbSem] at hok ⊢ <;>
        try exact hok
      all_goals
        cases hc : f1.carry with
        | none => simp [hc] at hok
        | some cf => rw [hc] at hok; rw [hle.1 cf hc]; exact hok
  | adcx =>
      rcases inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp only [desc, Table.adcxDesc, Table.adcxSem] at hok ⊢ <;>
        try exact hok
      cases hc : f1.carry with
      | none => simp [hc] at hok
      | some cf => rw [hc] at hok; rw [hle.1 cf hc]; exact hok
  | adox =>
      rcases inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp only [desc, Table.adoxDesc, Table.adoxSem] at hok ⊢ <;>
        try exact hok
      cases ho : f1.overflow with
      | none => simp [ho] at hok
      | some ov => rw [ho] at hok; rw [hle.2.2.2 ov ho]; exact hok
  | setcc c =>
      simp only [desc, Table.setccDesc, Table.setccSem] at hok ⊢
      cases ht : f1.test c with
      | none => simp [ht] at hok
      | some b => rw [ht] at hok; rw [Flags.le_test hle ht]; exact hok
  | cmovcc c =>
      rcases inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp only [desc, Table.cmovDesc, Table.cmovSem] at hok ⊢ <;>
        try exact hok
      cases ht : f1.test c with
      | none => simp [ht] at hok
      | some taken => rw [ht] at hok; rw [Flags.le_test hle ht]; exact hok
  | jcc c =>
      simp only [desc, Table.jccDesc, Table.jccSem] at hok ⊢
      cases ht : f1.test c with
      | none => simp [ht] at hok
      | some taken => rw [ht] at hok; rw [Flags.le_test hle ht]; exact hok
  | add | or | and | sub | xor | cmp
  | mov | imul | test | shl | shr | sar | rol | ror
  | movdqu | movd | movq =>
      cases form <;>
        simp only [desc, Table.arithDesc, Table.Arith.sem,
          Table.addArith, Table.orArith, Table.andArith, Table.subArith, Table.xorArith, Table.cmpArith,
          Table.movDesc, Table.imulDesc, Table.testDesc, Table.shiftDesc, Table.rotateDesc,
          Table.movdquDesc, Table.movdDesc, Table.movqDesc] at hok ⊢ <;>
        (rcases inputs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> exact hok)
  | not | neg | dec | movzx | movsx | movsxd | lea | mul
  | bswap | bsr | lzcnt | tzcnt | div | idiv | cdq | cqo
  | push | pop | call | jmp | ret
  | movdqa | pxor | por | pand | paddb | paddd | paddq | psubb | psubd
  | pslld | psrld | punpckldq | punpckhdq | pshufd | pcmpeqb | pcmpeqd
  | pmovmskb | pshufb | popcnt
  | aesenc | aesenclast | aesdec | aesdeclast | aesimc | aeskeygenassist | pclmulqdq
  | rorx | shlx | shrx | sarx | mulx =>
      simp only [desc, Table.notDesc, Table.negDesc, Table.decDesc, Table.movzxDesc,
        Table.movsxDesc, Table.movsxdDesc, Table.leaDesc, Table.umulDesc, Table.bswapDesc,
        Table.bsrDesc, Table.lzcntDesc, Table.tzcntDesc, Table.divDesc, Table.idivDesc,
        Table.cdqDesc, Table.cqoDesc, Table.pushDesc, Table.popDesc, Table.callDesc,
        Table.jmpDesc, Table.retDesc, Table.movdqaDesc, Table.vecBinDesc, Table.vecShift32Desc,
        Table.pshufdDesc, Table.pmovmskbDesc, Table.pshufbDesc, Table.popcntDesc,
        Table.aesBinDesc, Table.aesImcDesc, Table.aesKeygenAssistDesc, Table.pclmulqdqDesc,
        Table.rorxDesc, Table.vexShiftDesc, Table.mulxDesc] at hok ⊢
      rcases inputs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> exact hok

theorem op_run_flags_mono {o : Op} {args : List Arg} {core core' : Core}
    {f1 f2 : ByteEval.Flags} {out : SemOut} (hle : Flags.le f1 f2)
    (hrun : o.run args core f1 = .ok (core', out)) :
    o.run args core f2 = .ok (core', out) := by
  unfold Op.run at hrun ⊢
  cases hv : (desc o).vecSem with
  | some vsem => simp only [hv] at hrun ⊢; exact hrun
  | none =>
      simp only [hv, bind, Except.bind, Except.mapError] at hrun ⊢
      cases hi : o.inputs args core with
      | error e => simp [hi] at hrun
      | ok ins =>
          simp only [hi] at hrun ⊢
          cases hs : (desc o).sem ⟨ins, f1⟩ with
          | error e => simp [hs] at hrun
          | ok o1 =>
              rw [hs] at hrun
              rw [sem_flags_mono o hle hs]
              exact hrun

theorem op_exec_flags_mono {o : Op} {args : List Arg} {core core' : Core}
    {f1 f2 f1' : ByteEval.Flags} (hle : Flags.le f1 f2)
    (hex : o.exec args core f1 = .ok (core', f1')) :
    ∃ f2', o.exec args core f2 = .ok (core', f2') ∧ Flags.le f1' f2' := by
  unfold Op.exec at hex ⊢
  cases hr : o.run args core (f1.restrict (desc o).flagsIn) with
  | error e => simp [hr, bind, Except.bind] at hex
  | ok res =>
      obtain ⟨c1, out⟩ := res
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      have hr2 := op_run_flags_mono (Flags.le_restrict (desc o).flagsIn hle) hr
      rw [hr2]
      exact ⟨f2.merge (desc o).flagsOut out.flags, rfl, Flags.le_merge (desc o).flagsOut hle⟩

/-! ## 2. Decode Window Transfer -/

theorem decodeAt_window {sub text : ByteArray} {off j : Nat} {d : Decode.Decoded}
    (hdrop : text.data.toList.drop off = sub.data.toList ++ text.data.toList.drop (off + sub.size))
    (hd : Decode.decodeAt sub j = some d) :
    Decode.decodeAt text (off + j) = some d := by
  unfold Decode.decodeAt at hd ⊢
  by_cases hj : j ≥ sub.size
  · simp [hj] at hd
  · simp only [hj, ↓reduceIte, bind, Option.bind] at hd
    cases hp : Decode.one (sub.data.toList.drop j) with
    | none => rw [hp] at hd; cases hd
    | some res =>
        obtain ⟨op, rest⟩ := res
        rw [hp] at hd
        dsimp only at hd
        split at hd
        · rename_i hbounds
          cases hd
          have hlenSub : sub.data.toList.length = sub.size := Array.length_toList
          have hlenText : text.data.toList.length = text.size := Array.length_toList
          have hjlt : j < sub.size := Nat.lt_of_not_le hj
          have hoffLe : off + sub.size ≤ text.size := by
            have hl := congrArg List.length hdrop
            simp only [List.length_drop, List.length_append, hlenSub, hlenText] at hl
            omega
          have hnotge : ¬ (off + j ≥ text.size) := by omega
          simp only [hnotge, ↓reduceIte, bind, Option.bind]
          obtain ⟨consumed, hEq, hExt⟩ := Decode.one_stable.holds hp
          have htdrop : text.data.toList.drop (off + j) =
              consumed ++ (rest ++ text.data.toList.drop (off + sub.size)) := by
            rw [← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega), hEq, List.append_assoc]
          have hp2 : Decode.one (text.data.toList.drop (off + j)) =
              some (op, rest ++ text.data.toList.drop (off + sub.size)) := by
            rw [htdrop]; exact hExt _
          rw [hp2]
          have hlenEq : (text.data.toList.drop (off + j)).length -
              (rest ++ text.data.toList.drop (off + sub.size)).length =
              (sub.data.toList.drop j).length - rest.length := by
            rw [htdrop, hEq]
            simp only [List.length_append]
            omega
          simp only [hlenEq, hbounds, ↓reduceIte]
        · cases hd

theorem decodeAt_ret_of_externBlob {text : ByteArray} {off : Nat} {k : ExternBlob}
    (hwf : k.wellFormed = true)
    (hm : bytesMatchList text off k.bytesList = true) :
    Decode.decodeAt text (off + k.retOffset) = some ⟨.ret, 1⟩ := by
  have hretLt := k.retOffset_lt_of_wf hwf
  have hget := (bytesMatchList_iff text off k.bytesList).mp hm k.retOffset hretLt
  have hbyte := k.retByte_of_wf hwf
  rw [List.getElem?_eq_getElem hretLt, Option.some.injEq] at hbyte
  rw [hbyte] at hget
  have hlt : off + k.retOffset < text.size := by
    exact (Array.getElem?_eq_some_iff.mp hget).1
  have hlen : text.data.toList.length = text.size := Array.length_toList
  have hval : text.data.toList[off + k.retOffset]'(by omega) = 0xC3 := by
    have := (Array.getElem?_eq_some_iff.mp hget).2
    exact this
  have hcons := List.drop_eq_getElem_cons (l := text.data.toList) (i := off + k.retOffset) (by omega)
  rw [hval] at hcons
  have hnotge : ¬ (off + k.retOffset ≥ text.size) := by omega
  unfold Decode.decodeAt
  simp only [hnotge, ↓reduceIte, hcons]
  have hret := Encode.ret_decode (text.data.toList.drop (off + k.retOffset + 1))
  change Decode.one (0xC3 :: text.data.toList.drop (off + k.retOffset + 1)) =
    some (.ret, text.data.toList.drop (off + k.retOffset + 1)) at hret
  rw [hret]
  simp [bind, Option.bind]

/-! ## 3. Memory Footprints of `ByteEval.step` -/

def avx512Reads (d : ByteEval.DecodedAvx512) (core : Core) : List Access :=
  match d with
  | .core (.vmovdqu64Load _ addr) _ | .core (.vmovdqa64Load _ addr) _ => [⟨addr.eval core, 64⟩]
  | .core (.vpbroadcastqMem _ addr) _ => [⟨addr.eval core, 8⟩]
  | .core (.vpbroadcastdMem _ addr) _ => [⟨addr.eval core, 4⟩]
  | .core (.vpbroadcastbMem _ addr) _ => [⟨addr.eval core, 1⟩]
  | .ext (.vinserti64x2Mem _ _ addr _) _ => [⟨addr.eval core, 16⟩]
  | _ => []

def avx512Writes (d : ByteEval.DecodedAvx512) (core : Core) : List Access :=
  match d with
  | .core (.vmovdqu64Store addr _) _ | .core (.vmovdqa64Store addr _) _ => [⟨addr.eval core, 64⟩]
  | _ => []

def byteStepReads (bytes : ByteArray) (relRip : Word) (core : Core) : List Access :=
  match Decode.decodeAt bytes relRip.toNat with
  | some ⟨.op o args, _⟩ => o.reads args core
  | none =>
      match ByteEval.decodeAvx512At bytes relRip.toNat with
      | some d512 => avx512Reads d512 core
      | none => []

def byteStepWrites (bytes : ByteArray) (relRip : Word) (core : Core) : List Access :=
  match Decode.decodeAt bytes relRip.toNat with
  | some ⟨.op o args, _⟩ => o.writes args core
  | none =>
      match ByteEval.decodeAvx512At bytes relRip.toNat with
      | some d512 => avx512Writes d512 core
      | none => []

def byteStepHoles (holes : Holes) (bytes : ByteArray) (relRip : Word) (core : Core) : Holes :=
  clearAccesses holes (byteStepWrites bytes relRip core)

/-- Safety condition for one non-ret byte step inside an `ExternBlob` block:
offset within `bytes`, instruction is neither `call` nor `ret`, all read bytes are
non-hole data, and all written bytes are disjoint from active return slots. -/
def ByteStepSafe (holes : Holes) (frames : List ReturnFrame) (bytes : ByteArray)
    (relRip : Word) (core : Core) : Prop :=
  relRip.toNat < bytes.size ∧
  (∀ d, Decode.decodeAt bytes relRip.toNat = some d →
    match d.operation with | .op o _ => o.mn ≠ .call ∧ o.mn ≠ .ret) ∧
  (∀ a ∈ byteStepReads bytes relRip core, ReadableData holes a.address a.bytes) ∧
  (∀ a ∈ byteStepWrites bytes relRip core, FramesDisjoint frames a.address a.bytes)

theorem avx512Reads_registers {c1 c2 : Core} (h : c1.registers = c2.registers) (d : ByteEval.DecodedAvx512) :
    avx512Reads d c1 = avx512Reads d c2 := by
  cases d with
  | core i _ => cases i <;> simp [avx512Reads, MemAddr.eval, Core.readReg, h]
  | ext i _ => cases i <;> simp [avx512Reads, MemAddr.eval, Core.readReg, h]

theorem avx512Writes_registers {c1 c2 : Core} (h : c1.registers = c2.registers) (d : ByteEval.DecodedAvx512) :
    avx512Writes d c1 = avx512Writes d c2 := by
  cases d with
  | core i _ => cases i <;> simp [avx512Writes, MemAddr.eval, Core.readReg, h]
  | ext i _ => simp [avx512Writes]

theorem byteStepReads_registers {c1 c2 : Core} (h : c1.registers = c2.registers)
    (bytes : ByteArray) (relRip : Word) :
    byteStepReads bytes relRip c1 = byteStepReads bytes relRip c2 := by
  unfold byteStepReads
  cases Decode.decodeAt bytes relRip.toNat with
  | some d =>
      cases d with
      | mk op len =>
          cases op with
          | op o args => exact operationReads_registers h (.op o args)
  | none =>
      cases ByteEval.decodeAvx512At bytes relRip.toNat with
      | none => rfl
      | some d512 => exact avx512Reads_registers h d512

theorem byteStepWrites_registers {c1 c2 : Core} (h : c1.registers = c2.registers)
    (bytes : ByteArray) (relRip : Word) :
    byteStepWrites bytes relRip c1 = byteStepWrites bytes relRip c2 := by
  unfold byteStepWrites
  cases Decode.decodeAt bytes relRip.toNat with
  | some d =>
      cases d with
      | mk op len =>
          cases op with
          | op o args => exact operationWrites_registers h (.op o args)
  | none =>
      cases ByteEval.decodeAvx512At bytes relRip.toNat with
      | none => rfl
      | some d512 => exact avx512Writes_registers h d512

theorem byteStepHoles_registers {c1 c2 : Core} (h : c1.registers = c2.registers)
    (holes : Holes) (bytes : ByteArray) (relRip : Word) :
    byteStepHoles holes bytes relRip c1 = byteStepHoles holes bytes relRip c2 := by
  simp [byteStepHoles, byteStepWrites_registers h]

/-! ## 4. AVX-512 64-Byte Memory Relatedness & Outside-Bytes Preservation -/

theorem MemoryRelated.read512? {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (addr : Word)
    (data : ReadableData holes addr 64) :
    Avx512.read512? logical addr = Avx512.read512? physical addr := by
  unfold Avx512.read512?
  rw [related.readable]
  split
  · exact congrArg Except.ok (congrArg ofLanes8_512 (funext fun i => related.bytes _ (data i.val i.isLt)))
  · rfl

private theorem foldl_writeByte_perms (addr : Word) (v : Vec512) :
    ∀ (xs : List (Fin 64)) (m : Memory),
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).readable = m.readable ∧
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).writable = m.writable
  | [], _ => ⟨rfl, rfl⟩
  | _ :: xs, _ => foldl_writeByte_perms addr v xs _

private theorem foldl_writeByte_outside (addr : Word) (v : Vec512) (a : Word) :
    ∀ (xs : List (Fin 64)) (m : Memory),
      (∀ i ∈ xs, a ≠ addr + UInt64.ofNat i.val) →
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).bytes a = m.bytes a
  | [], _, _ => rfl
  | x :: xs, m, hout => by
      simp only [List.foldl_cons]
      rw [foldl_writeByte_outside addr v a xs _ (fun i hi => hout i (List.mem_cons_of_mem _ hi))]
      have hne : a ≠ addr + UInt64.ofNat x.val := hout x List.mem_cons_self
      simp [Memory.writeByte, hne]

private theorem foldl_writeByte_same (addr : Word) (v : Vec512) (a : Word) :
    ∀ (xs : List (Fin 64)) (m1 m2 : Memory),
      ((∃ i ∈ xs, a = addr + UInt64.ofNat i.val) ∨ m1.bytes a = m2.bytes a) →
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m1).bytes a =
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m2).bytes a
  | [], m1, m2, h => by
      rcases h with ⟨i, hi, _⟩ | heq
      · cases hi
      · exact heq
  | x :: xs, m1, m2, h => by
      simp only [List.foldl_cons]
      apply foldl_writeByte_same addr v a xs
      rcases h with ⟨i, hi, rfl⟩ | heq
      · rcases List.mem_cons.mp hi with rfl | htail
        · right; simp [Memory.writeByte]
        · left; exact ⟨i, htail, rfl⟩
      · right
        simp only [Memory.writeByte]
        split
        · rfl
        · exact heq

theorem writeBytes64_outside (m : Memory) (addr : Word) (v : Vec512) (a : Word)
    (hout : ∀ i < 64, a ≠ addr + UInt64.ofNat i) :
    (Avx512.writeBytes64 m addr v).bytes a = m.bytes a :=
  foldl_writeByte_outside addr v a (List.finRange 64) m (fun i _ => hout i.val i.isLt)

theorem MemoryRelated.writeBytes64_same {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (addr : Word) (v : Vec512) :
    MemoryRelated (clearRange holes addr 64)
      (Avx512.writeBytes64 logical addr v) (Avx512.writeBytes64 physical addr v) := by
  unfold Avx512.writeBytes64
  refine ⟨?_, ?_, ?_⟩
  · rw [(foldl_writeByte_perms addr v _ logical).1, (foldl_writeByte_perms addr v _ physical).1, related.readable]
  · rw [(foldl_writeByte_perms addr v _ logical).2, (foldl_writeByte_perms addr v _ physical).2, related.writable]
  · intro a hvis
    apply foldl_writeByte_same addr v a (List.finRange 64)
    by_cases hin : inRange addr 64 a
    · obtain ⟨i, hi, rfl⟩ := hin
      left
      exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    · right
      exact related.bytes a (fun hh => hvis ⟨hh, hin⟩)

/-! ## 5. Unified Core Relation & Single-Step Simulation -/

/-- Frame-free core correspondence (registers, XMMs, ZMMs, and `MemoryRelated holes`). -/
structure ByteCoreRel (holes : Holes) (logical physical : Core) : Prop where
  registers : logical.registers = physical.registers
  xmms : logical.xmms = physical.xmms
  zmms : logical.zmms = physical.zmms
  memory : MemoryRelated holes logical.memory physical.memory

theorem ByteCoreRel.readReg {holes : Holes} {l p : Core} (r : ByteCoreRel holes l p) (g : GPR) :
    l.readReg g = p.readReg g := congrFun r.registers g

theorem ByteCoreRel.address {holes : Holes} {l p : Core} (r : ByteCoreRel holes l p) (a : MemAddr) :
    a.eval l = a.eval p := by simp [MemAddr.eval, r.readReg]

theorem ByteCoreRel.toCoreRelated {holes : Holes} {l p : Core} (r : ByteCoreRel holes l p) :
    CoreRelated default 0 holes [] l p :=
  ⟨r.registers, r.xmms, r.zmms, r.memory, fun _ h => by cases h⟩

private theorem write_outside_writeLittle {m : Memory} {addr v a : Word} {n : Nat}
    (hout : ∀ i < n, a ≠ addr + UInt64.ofNat i) :
    (m.writeLittle addr v n).bytes a = m.bytes a :=
  Memory.writeLittle_bytes_outside m addr v a n hout

private theorem store_bytes_outside {before core after : Core} {w : Width} {v a : Word} {arg : Arg}
    (hs : arg.store before w v core = .ok after)
    (hout : ∀ acc ∈ arg.access before w, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) :
    after.memory.bytes a = core.memory.bytes a := by
  cases arg with
  | reg _ => cases hs; cases w <;> rfl
  | xmm _ => cases hs; rfl
  | imm _ => cases hs; rfl
  | mem addr =>
      simp only [Arg.store, Memory.write?] at hs
      split at hs
      · cases hs
        exact write_outside_writeLittle (hout ⟨addr.eval before, w.bytes⟩ (by simp [Arg.access, Arg.accessBytes]))
      · cases hs

private theorem storeVec_bytes_outside {before core after : Core} {slot : Slot} {v : RegVal} {a : Word} {arg : Arg}
    (hs : arg.storeVec before slot v core = .ok after)
    (hout : ∀ acc ∈ arg.accessBytes before slot.bytes, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) :
    after.memory.bytes a = core.memory.bytes a := by
  cases arg with
  | xmm _ => cases hs; rfl
  | reg _ => cases hs; cases slot.width <;> rfl
  | imm _ => cases hs; rfl
  | mem addr =>
      simp only [Arg.storeVec] at hs
      cases hv : slot.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hs
      · simp only [Memory.write?] at hs
        split at hs
        · cases hs
          exact write_outside_writeLittle (by simpa [Slot.bytes, hv] using hout ⟨addr.eval before, slot.bytes⟩ (by simp [Arg.accessBytes]))
        · cases hs
      · simp only [Memory.write128?] at hs
        split at hs
        · cases hs
          have h16 := hout ⟨addr.eval before, slot.bytes⟩ (by simp [Arg.accessBytes])
          simp only [Slot.bytes, hv, ↓reduceIte] at h16
          have h1 : ∀ i < 8, a ≠ (addr.eval before + 8) + UInt64.ofNat i := fun i hi => by
            have := h16 (8 + i) (by omega)
            rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this
          have h0 : ∀ i < 8, a ≠ addr.eval before + UInt64.ofNat i := fun i hi => h16 i (by omega)
          show ((core.memory.writeLittle (addr.eval before) v.asVec.lo 8).writeLittle
            (addr.eval before + 8) v.asVec.hi 8).bytes a = core.memory.bytes a
          rw [write_outside_writeLittle h1, write_outside_writeLittle h0]
        · cases hs

private theorem writeSlots_bytes_outside (before : Core) (a : Word) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List Word) {core after : Core},
      writeSlots before core slots args vals = .ok after →
      (∀ acc ∈ slotWrites before slots args, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
      after.memory.bytes a = core.memory.bytes a
  | [], _, _, _, _, hw, _ => by cases ‹List Arg› <;> (cases hw; rfl)
  | _ :: _, [], _, _, _, hw, _ => by cases hw; rfl
  | slot :: slots, arg :: args, vals, core, after, hw, hout => by
      simp only [slotWrites, List.mem_append] at hout
      cases hr : slot.role with
      | read | address =>
          simp only [writeSlots, hr] at hw
          exact writeSlots_bytes_outside before a slots args vals hw (fun acc ha => hout acc (Or.inr ha))
      | write | readWrite =>
          simp only [writeSlots, hr, bind, Except.bind] at hw
          cases hs : arg.store before slot.width (vals.headD 0) core with
          | error e => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              have htail := writeSlots_bytes_outside before a slots args vals.tail hw
                (fun acc ha => hout acc (Or.inr ha))
              have hhead : mid.memory.bytes a = core.memory.bytes a := by
                apply store_bytes_outside hs
                intro acc ha i hi
                cases arg with
                | mem addr =>
                    simp only [Arg.access, Arg.accessBytes, List.mem_singleton] at ha
                    subst ha
                    have hle : slot.width.bytes ≤ slot.bytes := by
                      cases hv : slot.vec <;> simp [Slot.bytes, hv]; cases slot.width <;> decide
                    exact hout ⟨addr.eval before, slot.bytes⟩ (Or.inl (by simp [hr, Arg.accessBytes])) i (Nat.lt_of_lt_of_le hi hle)
                | reg _ | xmm _ | imm _ => simp [Arg.access, Arg.accessBytes] at ha
              exact htail.trans hhead

private theorem writeVecSlots_bytes_outside (before : Core) (a : Word) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List RegVal) {core after : Core},
      writeVecSlots before core slots args vals = .ok after →
      (∀ acc ∈ slotWrites before slots args, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
      after.memory.bytes a = core.memory.bytes a
  | [], _, _, _, _, hw, _ => by cases ‹List Arg› <;> (cases hw; rfl)
  | _ :: _, [], _, _, _, hw, _ => by cases hw; rfl
  | slot :: slots, arg :: args, vals, core, after, hw, hout => by
      simp only [slotWrites, List.mem_append] at hout
      cases hr : slot.role with
      | read | address =>
          simp only [writeVecSlots, hr] at hw
          exact writeVecSlots_bytes_outside before a slots args vals hw (fun acc ha => hout acc (Or.inr ha))
      | write | readWrite =>
          simp only [writeVecSlots, hr, bind, Except.bind] at hw
          cases hs : arg.storeVec before slot (vals.headD (.vec 0)) core with
          | error e => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              have htail := writeVecSlots_bytes_outside before a slots args vals.tail hw
                (fun acc ha => hout acc (Or.inr ha))
              have hhead := storeVec_bytes_outside hs (fun acc ha => hout acc (Or.inl (by simpa [hr] using ha)))
              exact htail.trans hhead

private theorem writeImplicits_bytes (core : Core) (imps : List Implicit) (vals : List Word) :
    (writeImplicits core imps vals).memory = core.memory := by
  induction imps generalizing core vals with
  | nil => rfl
  | cons imp imps ih =>
      simp only [writeImplicits]
      split
      · rw [ih]; cases imp.width <;> rfl
      · exact ih core _

theorem op_run_bytes_outside {o : Op} {args : List Arg} {core after : Core} {fl : ByteEval.Flags} {out : SemOut}
    {a : Word} (hr : o.run args core fl = .ok (after, out))
    (hout : ∀ acc ∈ o.writes args core, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) :
    after.memory.bytes a = core.memory.bytes a := by
  unfold Op.run at hr
  simp only [Op.writes, List.mem_append] at hout
  cases hv : (desc o).vecSem with
  | some vsem =>
      simp only [hv, bind, Except.bind, Except.mapError] at hr
      cases hi : readVecSlots core (desc o).slots args with
      | error e => simp [hi] at hr
      | ok ins =>
          simp only [hi] at hr
          cases hw : writeVecSlots core core (desc o).slots args (vsem ins) with
          | error e => simp [hw] at hr
          | ok fin =>
              simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, _⟩ := hr
              exact writeVecSlots_bytes_outside core a _ _ _ hw (fun acc ha => hout acc (Or.inr ha))
  | none =>
      simp only [hv, bind, Except.bind, Except.mapError] at hr
      cases hi : o.inputs args core with
      | error e => simp [hi] at hr
      | ok ins =>
          simp only [hi] at hr
          cases hs : (desc o).sem ⟨ins, fl⟩ with
          | error e => simp [hs] at hr
          | ok res =>
              simp only [hs] at hr
              cases hst : o.stage core res with
              | error e => simp [hst] at hr
              | ok staged =>
                  simp only [hst] at hr
                  cases hw : writeSlots core staged (desc o).slots args res.results with
                  | error e => simp [hw] at hr
                  | ok fin =>
                      simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
                      obtain ⟨rfl, _⟩ := hr
                      rw [writeImplicits_bytes]
                      have h1 := writeSlots_bytes_outside core a _ _ _ hw (fun acc ha => hout acc (Or.inr ha))
                      have h2 : staged.memory.bytes a = core.memory.bytes a := by
                        unfold Op.stage at hst
                        cases hstack : (desc o).stack with
                        | none =>
                            simp only [hstack, pure, Except.pure, Except.ok.injEq] at hst
                            subst hst; rfl
                        | pop =>
                            simp only [hstack, pure, Except.pure, Except.ok.injEq] at hst
                            subst hst; rfl
                        | push =>
                            simp only [hstack, Memory.write64?, Memory.write?, Width.bytes] at hst
                            cases hallow : Memory.rangeAllowed core.memory.writable (core.readReg .rsp - 8) 8 with
                            | false => simp [hallow, bind, Except.bind] at hst
                            | true =>
                                simp only [hallow, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hst
                                subst hst
                                exact write_outside_writeLittle (hout ⟨core.readReg .rsp - 8, 8⟩ (Or.inl (by simp [Op.pushes, hstack])))
                      exact h1.trans h2

private theorem word_add_sub_cancel_left (a b : Word) : (a + b) - a = b := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem setZmm_core_rel {holes : Holes} {l p : Core} {z : Avx512.ZmmRegisters}
    {rl rp : Word} {fl fp : ByteEval.Flags} {r : Zmm} {v : Vec512}
    (rel : ByteCoreRel holes l p) :
    let stL : Avx512State := ⟨l, z, rl, fl⟩
    let stP : Avx512State := ⟨p, z, rp, fp⟩
    ByteCoreRel holes
      { (stL.setZmm r v).core with zmms := ByteEval.coreOfZmm (stL.setZmm r v).zmms }
      { (stP.setZmm r v).core with zmms := ByteEval.coreOfZmm (stP.setZmm r v).zmms } := by
  dsimp only [Avx512State.setZmm]
  cases r.toXmm? with
  | none =>
      exact ⟨rel.registers, rel.xmms, rfl, rel.memory⟩
  | some x =>
      exact ⟨rel.registers, congrArg (fun xmms => xmms.set x (lo128Of512 v)) rel.xmms,
        rfl, rel.memory⟩

private theorem execAvx512_pair {holes : Holes} {l p : Core} {d : ByteEval.DecodedAvx512}
    {rl rp : Word} {fl fp : ByteEval.Flags} {lNext : ByteEval.State}
    (rel : ByteCoreRel holes l p)
    (hreads : ∀ a ∈ avx512Reads d l, ReadableData holes a.address a.bytes)
    (hex : ByteEval.executeAvx512 d ⟨l, rl, fl⟩ = .ok lNext) :
    ∃ pNext, ByteEval.executeAvx512 d ⟨p, rp, fp⟩ = .ok pNext ∧
      pNext.rip = rp + (lNext.rip - rl) ∧
      pNext.flags = fp ∧
      ByteCoreRel (clearAccesses holes (avx512Writes d l)) lNext.core pNext.core ∧
      (∀ a, (∀ acc ∈ avx512Writes d l, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
        pNext.core.memory.bytes a = p.memory.bytes a) := by
  have hzmms : ByteEval.zmmOfCore l.zmms = ByteEval.zmmOfCore p.zmms := by rw [rel.zmms]
  cases d with
  | core instr len =>
      unfold ByteEval.executeAvx512 at hex ⊢
      cases instr with
      | vmovdqu64Load dst addr =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          have hrdata : ReadableData holes (addr.eval l) 64 := hreads ⟨addr.eval l, 64⟩ (by simp [avx512Reads])
          rw [← rel.address addr, ← hzmms, ← rel.memory.read512? (addr.eval l) hrdata]
          cases hread : Avx512.read512? l.memory (addr.eval l) with
          | error e => rw [hread] at hex; cases hex
          | ok v =>
              rw [hread] at hex; cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
              simpa [avx512Writes, clearAccesses] using
                setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) (v := v) rel
      | vmovdqa64Load dst addr =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          rw [← rel.address addr, ← hzmms]
          cases halign : ((addr.eval l).toNat % 64 != 0) with
          | true => simp [halign] at hex
          | false =>
              simp only [halign, Bool.false_eq_true, ↓reduceIte] at hex ⊢
              have hrdata : ReadableData holes (addr.eval l) 64 := hreads ⟨addr.eval l, 64⟩ (by simp [avx512Reads])
              rw [← rel.memory.read512? (addr.eval l) hrdata]
              cases hread : Avx512.read512? l.memory (addr.eval l) with
              | error e => rw [hread] at hex; cases hex
              | ok v =>
                  rw [hread] at hex; cases hex
                  refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                    simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
                  simpa [avx512Writes, clearAccesses] using
                    setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) (v := v) rel
      | vmovdqu64Store addr src =>
          simp only [Avx512State.execInstr, Avx512State.readZmm, Avx512.write512?,
            bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          rw [← rel.address addr, ← hzmms, ← rel.memory.writable]
          cases hw : Memory.rangeAllowed l.memory.writable (addr.eval l) 64 with
          | false => simp [hw] at hex
          | true =>
              simp only [hw, ↓reduceIte] at hex ⊢
              cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, ?_⟩
              · refine ⟨rel.registers, rel.xmms, rfl, ?_⟩
                simpa [avx512Writes, clearAccesses] using rel.memory.writeBytes64_same (addr.eval l) ((ByteEval.zmmOfCore l.zmms).read src)
              · intro a hout
                exact writeBytes64_outside p.memory (addr.eval l) _ a (hout ⟨addr.eval l, 64⟩ (by simp [avx512Writes]))
      | vmovdqa64Store addr src =>
          simp only [Avx512State.execInstr, Avx512State.readZmm, Avx512.write512?,
            bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          rw [← rel.address addr, ← hzmms, ← rel.memory.writable]
          cases halign : ((addr.eval l).toNat % 64 != 0) with
          | true => simp [halign] at hex
          | false =>
              simp only [halign, Bool.false_eq_true, ↓reduceIte] at hex ⊢
              cases hw : Memory.rangeAllowed l.memory.writable (addr.eval l) 64 with
              | false => simp [hw] at hex
              | true =>
                  simp only [hw, ↓reduceIte] at hex ⊢
                  cases hex
                  refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, ?_⟩
                  · refine ⟨rel.registers, rel.xmms, rfl, ?_⟩
                    simpa [avx512Writes, clearAccesses] using rel.memory.writeBytes64_same (addr.eval l) ((ByteEval.zmmOfCore l.zmms).read src)
                  · intro a hout
                    exact writeBytes64_outside p.memory (addr.eval l) _ a (hout ⟨addr.eval l, 64⟩ (by simp [avx512Writes]))
      | vpbroadcastqMem dst addr =>
          simp only [Avx512State.execInstr, Avx512.read64U?, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          have hrdata : ReadableData holes (addr.eval l) 8 := hreads ⟨addr.eval l, 8⟩ (by simp [avx512Reads])
          rw [← rel.address addr, ← hzmms, ← rel.memory.read? .w64 (addr.eval l) hrdata]
          cases hread : l.memory.read? .w64 (addr.eval l) with
          | error e => rw [hread] at hex; cases hex
          | ok w =>
              rw [hread] at hex; cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
              simpa [avx512Writes, clearAccesses] using
                setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) (v := vec512Broadcast64Word w) rel
      | vpbroadcastdMem dst addr =>
          simp only [Avx512State.execInstr, Avx2.read32U?, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          have hrdata : ReadableData holes (addr.eval l) 4 := hreads ⟨addr.eval l, 4⟩ (by simp [avx512Reads])
          rw [← rel.address addr, ← hzmms, ← rel.memory.read? .w32 (addr.eval l) hrdata]
          cases hread : l.memory.read? .w32 (addr.eval l) with
          | error e => rw [hread] at hex; cases hex
          | ok w =>
              rw [hread] at hex; cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
              simpa [avx512Writes, clearAccesses] using
                setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) (v := vec512Broadcast32Word w.toUInt32) rel
      | vpbroadcastbMem dst addr =>
          simp only [Avx512State.execInstr, Avx2.read8U?, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          have hrdata : ReadableData holes (addr.eval l) 1 := hreads ⟨addr.eval l, 1⟩ (by simp [avx512Reads])
          rw [← rel.address addr, ← hzmms, ← rel.memory.read? .w8 (addr.eval l) hrdata]
          cases hread : l.memory.read? .w8 (addr.eval l) with
          | error e => rw [hread] at hex; cases hex
          | ok w =>
              rw [hread] at hex; cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
              simpa [avx512Writes, clearAccesses] using
                setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) (v := vec512Broadcast8Byte w.toUInt8) rel
      | vzeroupper =>
          simp only [Avx512State.execInstr] at hex ⊢
          rw [← hzmms]
          cases hex
          refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => rfl⟩
          refine ⟨rel.registers, rel.xmms, rfl, ?_⟩
          simpa [avx512Writes, clearAccesses] using rel.memory
      | vmovdqu64RR dst src | vmovdqa64RR dst src | vpaddq dst _ _ | vpsubq dst _ _
      | vpaddd dst _ _ | vpsubd dst _ _ | vpaddb dst _ _ | vpsubb dst _ _
      | vpxorq dst _ _ | vpandq dst _ _ | vporq dst _ _
      | vpsllqImm dst _ _ | vpsrlqImm dst _ _ | vprorqImm dst _ _
      | vpslldImm dst _ _ | vpsrldImm dst _ _ | vpshufb dst _ _
      | vpbroadcastqRR dst _ | vpbroadcastdRR dst _ | vpbroadcastbRR dst _
      | vaesenc dst _ _ | vpclmulqdq dst _ _ _ | vpmullq dst _ _ | vpermb dst _ _ =>
          simp only [Avx512State.execInstr, Avx512State.readZmm] at hex ⊢
          rw [← hzmms]
          cases hex
          refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
            simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
          simpa [avx512Writes, clearAccesses] using
            setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) rel
  | ext instr len =>
      unfold ByteEval.executeAvx512 at hex ⊢
      cases instr with
      | vinserti64x2Mem dst s1 addr imm =>
          simp only [Ext.execExtInstr, Avx512State.readZmm, bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
          have hrdata : ReadableData holes (addr.eval l) 16 := hreads ⟨addr.eval l, 16⟩ (by simp [avx512Reads])
          rw [← rel.address addr, ← hzmms, ← rel.memory.read128? (addr.eval l) hrdata]
          cases hread : l.memory.read128? (addr.eval l) with
          | error e => rw [hread] at hex; cases hex
          | ok v =>
              rw [hread] at hex; cases hex
              refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
                simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
              simpa [avx512Writes, clearAccesses] using
                setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) rel
      | vpbroadcastqGPR dst src =>
          simp only [Ext.execExtInstr] at hex ⊢
          rw [← rel.readReg src, ← hzmms]
          cases hex
          refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
            simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
          simpa [avx512Writes, clearAccesses] using
            setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) rel
      | vpmuludq dst _ _ | vpminuq dst _ _ | vpermt2q dst _ _
      | vpunpcklqdq dst _ _ | vpunpckhqdq dst _ _ | vshufi64x2 dst _ _ _ =>
          simp only [Ext.execExtInstr, Avx512State.readZmm] at hex ⊢
          rw [← hzmms]
          cases hex
          refine ⟨_, rfl, by rw [word_add_sub_cancel_left], rfl, ?_, fun _ _ => by
            simp only [Avx512State.setZmm]; cases dst.toXmm? <;> rfl⟩
          simpa [avx512Writes, clearAccesses] using
            setZmm_core_rel (z := ByteEval.zmmOfCore l.zmms) (rl := rl) (rp := rp) (fl := fl) (fp := fp) (r := dst) rel

private theorem execOp_pair {holes : Holes} {o : Op} {args : List Arg} {logical physical : Core}
    {ksFlags physFlags : ByteEval.Flags} {lCore : Core} {lFlags : ByteEval.Flags}
    (hrel : ByteCoreRel holes logical physical)
    (hfl : Flags.le ksFlags physFlags)
    (hreads : ∀ a ∈ o.reads args logical, ReadableData holes a.address a.bytes)
    (hex : o.exec args logical ksFlags = .ok (lCore, lFlags)) :
    ∃ pCore pFlags, o.exec args physical physFlags = .ok (pCore, pFlags) ∧
      Flags.le lFlags pFlags ∧
      ByteCoreRel (clearAccesses holes (o.writes args logical)) lCore pCore ∧
      (∀ a, (∀ acc ∈ o.writes args logical, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
        pCore.memory.bytes a = physical.memory.bytes a) := by
  unfold Op.exec at hex ⊢
  cases hr : o.run args logical (ksFlags.restrict (desc o).flagsIn) with
  | error e => simp [hr, bind, Except.bind] at hex
  | ok res =>
      obtain ⟨cL, out⟩ := res
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      have hpair := run_pair hrel.toCoreRelated o args (ksFlags.restrict (desc o).flagsIn)
        ⟨hreads, fun _ _ _ h => by cases h⟩
      rw [hr] at hpair
      cases hrP : o.run args physical (ksFlags.restrict (desc o).flagsIn) with
      | error e => rw [hrP] at hpair; exact hpair.elim
      | ok resP =>
          obtain ⟨pCore, outP⟩ := resP
          rw [hrP] at hpair
          obtain ⟨rfl, hcr⟩ := hpair
          have hrP2 := op_run_flags_mono (Flags.le_restrict (desc o).flagsIn hfl) hrP
          rw [hrP2]
          refine ⟨pCore, physFlags.merge (desc o).flagsOut out.flags, rfl,
            Flags.le_merge (desc o).flagsOut hfl,
            ⟨hcr.registers, hcr.xmms, hcr.zmms, hcr.memory⟩, ?_⟩
          intro a hout
          have hwEq : o.writes args physical = o.writes args logical :=
            operationWrites_registers hrel.registers.symm (.op o args)
          exact op_run_bytes_outside hrP2 (hwEq ▸ hout)

private theorem jmp_writes_empty {o : Op} (hmn : o.mn = .jmp) (args : List Arg) (core : Core) :
    o.writes args core = [] := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  cases w <;> cases src <;> cases args <;>
    simp [Op.writes, Op.pushes, desc, Table.jmpDesc, slotWrites, Table.relSlot, Table.rel8Slot, Table.rmSlot]

private theorem jcc_writes_empty {o : Op} {c : Condition} (hmn : o.mn = .jcc c) (args : List Arg) (core : Core) :
    o.writes args core = [] := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  cases w <;> cases args <;>
    simp [Op.writes, Op.pushes, desc, Table.jccDesc, slotWrites, Table.relSlot, Table.rel8Slot]

private theorem execScalar_pair {holes : Holes} {o : Op} {args : List Arg} {len : Nat}
    {logical physical : Core} {relRip physRip shift : Word}
    {ksFlags physFlags : ByteEval.Flags} {next : ByteEval.State}
    (hnc : o.mn ≠ .call) (hnr : o.mn ≠ .ret)
    (hrel : ByteCoreRel holes logical physical)
    (hfl : Flags.le ksFlags physFlags)
    (hreads : ∀ a ∈ o.reads args logical, ReadableData holes a.address a.bytes)
    (hex : ByteEval.execute ⟨.op o args, len⟩ ⟨logical, relRip, ksFlags⟩ = .ok next)
    (hrip : physRip = shift + relRip) :
    ∃ physAfter,
      ByteEval.execute ⟨.op o args, len⟩ ⟨physical, physRip, physFlags⟩ = .ok physAfter ∧
      physAfter.rip = shift + next.rip ∧
      Flags.le next.flags physAfter.flags ∧
      ByteCoreRel (clearAccesses holes (o.writes args logical)) next.core physAfter.core ∧
      (∀ a, (∀ acc ∈ o.writes args logical, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
        physAfter.core.memory.bytes a = physical.memory.bytes a) := by
  have handleNormal :
      (do
        let res ← (o.exec args logical ksFlags).mapError ByteEval.Fault.ofExec
        pure ({ core := res.1, rip := relRip + UInt64.ofNat len, flags := res.2 } : ByteEval.State)) = .ok next →
      ∃ physAfter,
        (do
          let res ← (o.exec args physical physFlags).mapError ByteEval.Fault.ofExec
          pure ({ core := res.1, rip := physRip + UInt64.ofNat len, flags := res.2 } : ByteEval.State)) = .ok physAfter ∧
        physAfter.rip = shift + next.rip ∧
        Flags.le next.flags physAfter.flags ∧
        ByteCoreRel (clearAccesses holes (o.writes args logical)) next.core physAfter.core ∧
        (∀ a, (∀ acc ∈ o.writes args logical, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
          physAfter.core.memory.bytes a = physical.memory.bytes a) := by
    intro hdo
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hdo ⊢
    cases ho : o.exec args logical ksFlags with
    | error e => rw [ho] at hdo; cases hdo
    | ok res =>
        obtain ⟨lCore, lFlags⟩ := res
        rw [ho] at hdo; cases hdo
        obtain ⟨pCore, pFlags, hoP, hflP, hrelP, houtP⟩ := execOp_pair hrel hfl hreads ho
        rw [hoP]
        exact ⟨_, rfl, by rw [hrip, UInt64.add_assoc], hflP, hrelP, houtP⟩
  unfold ByteEval.execute at hex ⊢
  dsimp only at hex ⊢
  cases hm : o.mn with
  | call => exact absurd hm hnc
  | ret => exact absurd hm hnr
  | jmp =>
      simp only [hm] at hex ⊢
      cases args with
      | cons a rest =>
          cases a with
          | imm disp =>
              cases rest with
              | nil =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hex ⊢
                  subst hex
                  refine ⟨_, rfl, ?_, hfl, ?_, fun _ _ => rfl⟩
                  · dsimp only; rw [hrip, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.add_assoc relRip]
                  · simpa [jmp_writes_empty hm, clearAccesses] using hrel
              | cons _ _ => exact handleNormal hex
          | reg _ | xmm _ | mem _ => exact handleNormal hex
      | nil => exact handleNormal hex
  | jcc c =>
      simp only [hm] at hex ⊢
      cases args with
      | cons a rest =>
          cases a with
          | imm disp =>
              cases rest with
              | nil =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hex ⊢
                  cases hs : (desc o).sem ⟨[disp], ksFlags.restrict (desc o).flagsIn⟩ with
                  | error e => rw [hs] at hex; cases hex
                  | ok out =>
                      rw [hs] at hex
                      have hs2 := sem_flags_mono o (Flags.le_restrict (desc o).flagsIn hfl) hs
                      rw [hs2]
                      cases hex
                      refine ⟨_, rfl, ?_, hfl, ?_, fun _ _ => rfl⟩
                      · split
                        · dsimp only; rw [hrip, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.add_assoc relRip]
                        · dsimp only; rw [hrip, UInt64.add_assoc]
                      · simpa [jcc_writes_empty hm, clearAccesses] using hrel
              | cons _ _ => exact handleNormal hex
          | reg _ | xmm _ | mem _ => exact handleNormal hex
      | nil => exact handleNormal hex
  | add | adc | or | and | sub | sbb | xor | cmp
  | not | neg | dec | mov | movzx | movsx | movsxd | lea | imul | mul
  | test | shl | shr | sar | rol | ror | bswap | bsr | lzcnt | tzcnt | div | idiv
  | cdq | cqo | setcc _ | cmovcc _ | push | pop
  | movdqu | movdqa | pxor | por | pand | paddb | paddd | paddq | psubb | psubd
  | pslld | psrld | punpckldq | punpckhdq | pshufd | pcmpeqb | pcmpeqd
  | pmovmskb | movd | movq | pshufb | popcnt
  | aesenc | aesenclast | aesdec | aesdeclast | aesimc | aeskeygenassist | pclmulqdq
  | rorx | shlx | shrx | sarx | mulx | adcx | adox =>
      simp only [hm] at hex ⊢
      exact handleNormal hex

/-- **Unified single-step simulation** for any non-ret step inside a `Terminator.externBlob k`
block embedded at `off` in `text`. -/
theorem byteStep_sim_core {text : ByteArray} {base : Word} {off : Nat} {k : ExternBlob}
    {holes : Holes} {frames : List ReturnFrame} {logical physical : Core}
    {relRip physRip : Word} {ksFlags physFlags : ByteEval.Flags} {next : ByteEval.State}
    (hdrop : text.data.toList.drop off = k.bytes.data.toList ++ text.data.toList.drop (off + k.size))
    (hbound : off + k.size < UInt64.size)
    (hrel : ByteCoreRel holes logical physical)
    (hfl : Flags.le ksFlags physFlags)
    (hsafe : ByteStepSafe holes frames k.bytes relRip logical)
    (hstep : ByteEval.step k.bytes 0 ⟨logical, relRip, ksFlags⟩ = .ok next)
    (hrip : physRip = base + UInt64.ofNat off + relRip) :
    ∃ physAfter,
      ByteEval.step text base ⟨physical, physRip, physFlags⟩ = .ok physAfter ∧
      physAfter.rip = base + UInt64.ofNat off + next.rip ∧
      Flags.le next.flags physAfter.flags ∧
      ByteCoreRel (byteStepHoles holes k.bytes relRip logical) next.core physAfter.core ∧
      (∀ a, (∀ acc ∈ byteStepWrites k.bytes relRip logical, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
        physAfter.core.memory.bytes a = physical.memory.bytes a) := by
  have hrlt : relRip.toNat < k.size := by simpa [ExternBlob.bytes_size] using hsafe.1
  have hsub0 : (relRip - 0).toNat = relRip.toNat := by simp
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hsubBase : (physRip - base).toNat = off + relRip.toNat := by
    rw [hrip, UInt64.add_assoc, word_add_sub_cancel_left]
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold ByteEval.step at hstep ⊢
  dsimp only at hstep ⊢
  rw [hsub0] at hstep
  rw [hsubBase]
  cases hd : Decode.decodeAt k.bytes relRip.toNat with
  | some decoded =>
      rw [hd] at hstep
      have hdText : Decode.decodeAt text (off + relRip.toNat) = some decoded :=
        decodeAt_window (by simpa [ExternBlob.bytes_size] using hdrop) hd
      rw [hdText]
      have hmn := hsafe.2.1 decoded hd
      cases decoded with
      | mk op len =>
          cases op with
          | op o args =>
              have hreads : ∀ a ∈ o.reads args logical, ReadableData holes a.address a.bytes := by
                simpa [byteStepReads, hd] using hsafe.2.2.1
              obtain ⟨pNext, hpExec, hpRip, hpFl, hpRel, hpOut⟩ :=
                execScalar_pair hmn.1 hmn.2 hrel hfl hreads hstep hrip
              exact ⟨pNext, hpExec, hpRip, hpFl,
                by simpa [byteStepHoles, byteStepWrites, hd] using hpRel,
                by simpa [byteStepWrites, hd] using hpOut⟩
  | none =>
      rw [hd] at hstep
      cases h512 : ByteEval.decodeAvx512At k.bytes relRip.toNat with
      | none => rw [h512] at hstep; cases hstep
      | some d512 =>
          rw [h512] at hstep
          have h512Text : ByteEval.decodeAvx512At text (off + relRip.toNat) = some d512 :=
            ByteEval.decodeAvx512At_window (by simpa [ExternBlob.bytes_size] using hdrop) h512
          have hdNone : Decode.decodeAt text (off + relRip.toNat) = none :=
            ByteEval.decodeAt_none_of_avx512 h512Text
          rw [hdNone, h512Text]
          have hreads : ∀ a ∈ avx512Reads d512 logical, ReadableData holes a.address a.bytes := by
            simpa [byteStepReads, hd, h512] using hsafe.2.2.1
          obtain ⟨pNext, hpExec, hpRip, hpFl, hpRel, hpOut⟩ :=
            execAvx512_pair (rp := physRip) (fp := physFlags) hrel hreads hstep
          have hflNext : next.flags = ksFlags ∧
              ∃ len, next.rip = relRip + UInt64.ofNat len := by
            unfold ByteEval.executeAvx512 at hstep
            cases d512 with
            | core i len =>
                cases hres : Avx512State.execInstr i ⟨logical, ByteEval.zmmOfCore logical.zmms, relRip, ksFlags⟩ with
                | error e => cases e <;> simp [hres] at hstep
                | ok st' =>
                    simp only [hres, Except.ok.injEq] at hstep
                    rw [← hstep]; exact ⟨rfl, len, rfl⟩
            | ext i len =>
                cases hres : Ext.execExtInstr i ⟨logical, ByteEval.zmmOfCore logical.zmms, relRip, ksFlags⟩ with
                | error e => cases e <;> simp [hres] at hstep
                | ok st' =>
                    simp only [hres, Except.ok.injEq] at hstep
                    rw [← hstep]; exact ⟨rfl, len, rfl⟩
          obtain ⟨hflEq, len, hnextRip⟩ := hflNext
          refine ⟨pNext, hpExec, ?_, by rw [hflEq, hpFl]; exact hfl,
            by simpa [byteStepHoles, byteStepWrites, hd, h512] using hpRel,
            by simpa [byteStepWrites, hd, h512] using hpOut⟩
          rw [hpRip, hnextRip, word_add_sub_cancel_left, hrip, UInt64.add_assoc]

theorem Flags.le_antisym {a b : ByteEval.Flags} (h1 : Flags.le a b) (h2 : Flags.le b a) : a = b := by
  obtain ⟨ac, az, as, ao⟩ := a
  obtain ⟨bc, bz, bs, bo⟩ := b
  obtain ⟨h1c, h1z, h1s, h1o⟩ := h1
  obtain ⟨h2c, h2z, h2s, h2o⟩ := h2
  dsimp only at h1c h1z h1s h1o h2c h2z h2s h2o
  have eqOpt : ∀ {x y : Option Bool}, (∀ v, x = some v → y = some v) → (∀ v, y = some v → x = some v) → x = y := by
    intro x y hx hy
    cases x with
    | none =>
        cases y with
        | none => rfl
        | some v => exact absurd (hy v rfl) (by simp)
    | some v => exact (hx v rfl).symm
  congr 1
  · exact eqOpt h1c h2c
  · exact eqOpt h1z h2z
  · exact eqOpt h1s h2s
  · exact eqOpt h1o h2o

theorem ByteCoreRel.symm {holes : Holes} {l p : Core} (r : ByteCoreRel holes l p) :
    ByteCoreRel holes p l :=
  ⟨r.registers.symm, r.xmms.symm, r.zmms.symm,
   ⟨r.memory.readable.symm, r.memory.writable.symm, fun a ha => (r.memory.bytes a ha).symm⟩⟩

theorem ByteStepSafe.transfer_empty {holes : Holes} {frames : List ReturnFrame} {bytes : ByteArray}
    {relRip : Word} {l p : Core} (regs : l.registers = p.registers)
    (hs : ByteStepSafe holes frames bytes relRip l) :
    ByteStepSafe holes [] bytes relRip p :=
  ⟨hs.1, hs.2.1, by rw [← byteStepReads_registers regs]; exact hs.2.2.1,
    fun _ _ _ h => by cases h⟩

/-- Symmetric single-step pairing for `ByteEval.step k.bytes 0` on two `ByteCoreRel` cores
at the same `relRip` and `flags` (used by `Layout.Proof.Linearize` and `Proof.BackendSharing`). -/
theorem byteStep_pair {k : ExternBlob} {holes : Holes} {frames : List ReturnFrame}
    {l p : Core} {relRip : Word} {fl : ByteEval.Flags}
    (hwf : k.wellFormed = true)
    (hrel : ByteCoreRel holes l p)
    (hsafe : ByteStepSafe holes frames k.bytes relRip l) :
    match ByteEval.step k.bytes 0 ⟨l, relRip, fl⟩, ByteEval.step k.bytes 0 ⟨p, relRip, fl⟩ with
    | .ok lNext, .ok pNext =>
        pNext.rip = lNext.rip ∧
        pNext.flags = lNext.flags ∧
        ByteCoreRel (byteStepHoles holes k.bytes relRip l) lNext.core pNext.core ∧
        (∀ a, (∀ acc ∈ byteStepWrites k.bytes relRip l, ∀ i < acc.bytes, a ≠ acc.address + UInt64.ofNat i) →
          pNext.core.memory.bytes a = p.memory.bytes a)
    | .error _, .error _ => True
    | _, _ => False := by
  have hdrop : k.bytes.data.toList.drop 0 = k.bytes.data.toList ++ k.bytes.data.toList.drop (0 + k.size) := by
    have hlen : k.bytes.data.toList.length = k.size := by
      simp [ExternBlob.bytes_size]
    simp [List.drop_eq_nil_of_le (by omega : k.bytes.data.toList.length ≤ k.size)]
  have hbound : 0 + k.size < UInt64.size := by
    have hlt : k.size < externBlobMaxBytes := k.size_lt_of_wf hwf
    have hmax : externBlobMaxBytes = 65536 := rfl
    have hsz : UInt64.size = 2 ^ 64 := rfl
    omega
  have hrip : relRip = 0 + UInt64.ofNat 0 + relRip := by simp
  have hsafeP : ByteStepSafe holes [] k.bytes relRip p := hsafe.transfer_empty hrel.registers
  cases hl : ByteEval.step k.bytes 0 ⟨l, relRip, fl⟩ with
  | ok lNext =>
      obtain ⟨pNext, hp, hpRip, hpFl, hpRel, hpOut⟩ :=
        byteStep_sim_core hdrop hbound hrel (Flags.le_refl fl) hsafe hl hrip
      rw [hp]
      obtain ⟨lNext', hl', _, hlFl, _, _⟩ :=
        byteStep_sim_core hdrop hbound hrel.symm (Flags.le_refl fl) hsafeP hp hrip
      rw [hl] at hl'
      cases hl'
      exact ⟨by simpa using hpRip, (Flags.le_antisym hpFl hlFl).symm, hpRel, hpOut⟩
  | error eL =>
      cases hp : ByteEval.step k.bytes 0 ⟨p, relRip, fl⟩ with
      | error _ => trivial
      | ok pNext =>
          obtain ⟨lNext', hl', _, _, _, _⟩ :=
            byteStep_sim_core hdrop hbound hrel.symm (Flags.le_refl fl) hsafeP hp hrip
          rw [hl] at hl'
          cases hl'

/-! ## 5. Static External-Blob CFG & `rsp`-Depth Safety Checker -/

def expectedDepth (retOff : Nat) (push6 : Bool) (off : Nat) : Nat :=
  if !push6 then 0
  else if off == 0 then 0
  else if off == 1 then 8
  else if off == 2 then 16
  else if off == 4 then 24
  else if off == 6 then 32
  else if off == 8 then 40
  else if off == retOff - 8 then 40
  else if off == retOff - 6 then 32
  else if off == retOff - 4 then 24
  else if off == retOff - 2 then 16
  else if off == retOff - 1 then 8
  else if off == retOff then 0
  else 48

def unclearBytes (push6 : Bool) (off : Nat) : Nat :=
  if !push6 then 0
  else if off == 0 then 48
  else if off == 1 then 40
  else if off == 2 then 32
  else if off == 4 then 24
  else if off == 6 then 16
  else if off == 8 then 8
  else 0

inductive StepKind where
  | pushReg (r : GPR)
  | popReg (r : GPR)
  | normal
  deriving BEq, DecidableEq

def slotWritesRsp : List Slot → List Arg → Bool
  | [], _ => false
  | _, [] => false
  | s :: ss, a :: rest =>
      let hits :=
        (match s.role with | .write | .readWrite => true | _ => false) &&
        (match a with | .reg .rsp => true | _ => false)
      hits || slotWritesRsp ss rest

def opWritesRsp (o : Op) (args : List Arg) : Bool :=
  (match (desc o).stack with | .none => false | _ => true) ||
  slotWritesRsp (desc o).slots args ||
  (desc o).implicit.any (fun imp => imp.role.writes && match imp.reg with | .rsp => true | _ => false)

def isNonCallRet (o : Op) : Bool :=
  match o.mn with
  | .call | .ret => false
  | _ => true

def decodeEntry (bytes : ByteArray) (off : Nat) : Option (Nat × List Nat × StepKind) :=
  match Decode.decodeAt bytes off with
  | some ⟨.op o args, len⟩ =>
      if !isNonCallRet o || len == 0 then none
      else if (desc o).vecSem.isNone && !((desc o).slots.all fun s => !s.vec) then none
      else
        match o.mn, args with
        | .push, [.reg r] =>
            if r == .rsp then none else some (len, [off + len], .pushReg r)
        | .pop, [.reg r] =>
            if r == .rsp then none else some (len, [off + len], .popReg r)
        | .jmp, [.imm d] =>
            some (len, [((UInt64.ofNat off + UInt64.ofNat len) + d).toNat], .normal)
        | .jcc _, [.imm d] =>
            some (len, [off + len, ((UInt64.ofNat off + UInt64.ofNat len) + d).toNat], .normal)
        | _, _ =>
            if opWritesRsp o args then none else some (len, [off + len], .normal)
  | none =>
      match ByteEval.decodeAvx512At bytes off with
      | some d512 =>
          let len := match d512 with | .core _ l => l | .ext _ l => l
          if len == 0 then none else some (len, [off + len], .normal)
      | none => none

def checkEntry (bytes : ByteArray) (retOff : Nat) (push6 : Bool) (validSet : List Nat) (off : Nat) : Bool :=
  off < retOff &&
  match decodeEntry bytes off with
  | none => false
  | some (len, nexts, kind) =>
      off + len ≤ retOff &&
      let d := expectedDepth retOff push6 off
      let u := unclearBytes push6 off
      nexts.all (fun nxt =>
        (nxt == retOff || validSet.contains nxt) &&
        match kind with
        | .pushReg _ =>
            push6 && u ≥ 8 && unclearBytes push6 nxt + 8 == u &&
            d + 8 == expectedDepth retOff push6 nxt && 48 - d == u
        | .popReg _ =>
            push6 && u == 0 && unclearBytes push6 nxt == 0 &&
            expectedDepth retOff push6 nxt + 8 == d
        | .normal =>
            u == 0 && unclearBytes push6 nxt == 0 &&
            expectedDepth retOff push6 nxt == d)

/-- Generic static CFG & `rsp`-depth safety certificate for any `ExternBlob`. -/
def BlobCfgOk (blob : ExternBlob) : Prop :=
  ∃ validSet : List Nat,
    (blob.usesPush6 = true → 20 ≤ blob.retOffset) ∧
    validSet.contains 0 = true ∧
    ∀ off, validSet.contains off = true →
      checkEntry blob.bytes blob.retOffset blob.usesPush6 validSet off = true

/-- Linear instruction-boundary collector over raw bytes up to `retOff`, used by the
generic runtime CFG checker `checkBlobSafe` for external `.ixffi` blobs. -/
private def collectDecodedEntries (bytes : ByteArray) (retOff : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, off, acc => if off == retOff then some acc.reverse else none
  | fuel + 1, off, acc =>
      if off == retOff then some acc.reverse
      else if retOff < off then none
      else match decodeEntry bytes off with
        | none => none
        | some (len, _, _) =>
            if len == 0 || retOff < off + len then none
            else collectDecodedEntries bytes retOff fuel (off + len) (off :: acc)

/-- Pure, fail-closed static CFG & `rsp`-depth safety checker for an arbitrary
`ExternBlob` (invoked by `ixcc --extern-ffi` and `Xv.ExternLower` before admitting any
external blob, with zero Stage-1 proof dependencies). -/
def checkBlobSafe (blob : ExternBlob) : Bool :=
  blob.wellFormed &&
  (blob.retOffset + 1 == blob.size) &&
  let push6 := blob.usesPush6
  let retOff := blob.retOffset
  (!push6 || 20 ≤ retOff) &&
  match collectDecodedEntries blob.bytes retOff (retOff + 1) 0 [] with
  | none => false
  | some offs =>
      offs.contains 0 &&
      offs.all (checkEntry blob.bytes retOff push6 offs)

theorem blobCfgOk_of_checkBlobSafe {blob : ExternBlob} (h : checkBlobSafe blob = true) :
    blob.wellFormed = true ∧ BlobCfgOk blob := by
  unfold checkBlobSafe at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hwf, _⟩, h20, hrest⟩ := h
  split at hrest
  · exact absurd hrest (by decide)
  · rename_i offs _
    simp only [Bool.and_eq_true, List.all_eq_true] at hrest
    obtain ⟨hhas0, hall⟩ := hrest
    exact ⟨hwf, offs, fun hp => by simp [hp] at h20; exact h20, hhas0, fun off hoff =>
      hall off (List.contains_iff_mem.mp hoff)⟩

end IxCC.X86.Stream
