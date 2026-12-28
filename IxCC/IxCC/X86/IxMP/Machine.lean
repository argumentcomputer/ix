import IxCC.X86.Avx2.Avx512.Ext
import IxCC.X86.Spec.Bisim
import IxCC.X86.Memory
import IxCC.X86.ELF
import IxMP.Mpn.NttFast

/-!
# Certified Machine-Code Kernel Infrastructure (`IxCC.X86.IxMP.Machine`)

Provides the zero-TCB machine-code assembly, independent decoding, combined scalar + AVX-512
execution semantics, memory-array refinement lemmas, and relocatable ELF64 `.o` bundling
shared by all certified `IxMP` x86-64 ADX/BMI2 (`--isa modern`) and AVX-512 (`--isa avx512`)
kernels:

1. **`FlatInstr` & `encodeFlat`**: flat sequence of verified x86-64 table rows (`Op × List Arg`),
   core `Avx512Instr`, and extended `Avx512ExtInstr`, encoding directly to raw `.text` bytes.
2. **Independent decoder `decodeMixed` / `decodeMixedAt`**: tries `Avx512.decode`,
   `Avx512.Ext.decodeExt`, and `X86.Decode.one`; proves pairwise byte-stream disjointness and
   exact encode/decode round-trip (`decodeMixed_encode`, `decodeMixedAt_prefix`).
3. **Unified machine `MixedState := Avx512State`**:
   - Scalar instructions execute via `X86.ByteEval.execute`, proven lockstep-bisimilar to the
     independent architectural spec `X86.Spec.specExec` (`X86.Spec.Bisim.run_bisim`).
   - Pure-scalar kernels satisfy `mixedRun_eq_byteRun` and `specRun_of_byteRun`.
   - Straight-line slice stepping (`byteRun_seq`, `mixedRun_seq`) and control-transfer stepping
     (`byteStep_jmp`, `byteStep_jcc`, `byteStep_ret`, `mixedStep_jmp`, `mixedStep_jcc`,
     `mixedStep_ret`) decouple byte decoding from loop refinement proofs.
4. **Symbolic-label assembler `assembleFlat`**: resolves fixed-width 5-byte `jmp rel32` and
   6-byte `jcc rel32` displacements directly into `List FlatInstr`, guaranteeing exact
   byte-offset correspondence with zero post-hoc byte patching.
5. **Memory-array bridge**: `MemSlice` (8-byte-aligned readable/writable `UInt64` arrays),
   frame preservation, 64-bit read/write laws, 128-bit pair load (`read128_eq_pair64`), and
   512-bit 8-lane load/store (`read512_eq_lanes64`, `write512_updates_8`).
6. **Multi-symbol ELF64 `.o` bundler (`bundleToElf`)**: emits 16-byte-aligned relocatable
   objects exporting all kernels with zero external relocations via `IxCC.X86.ELF.write`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP

open IxCC.X86
open IxCC.X86.Encode
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext

/-! ## 1. Flat Instruction Vocabulary, Encoding & Disjointness -/

inductive FlatInstr where
  | scalar (o : Op) (args : List Arg)
  | avx512 (i : Avx512Instr)
  | ext (i : Avx512ExtInstr)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def FlatInstr.encode : FlatInstr → List UInt8
  | .scalar o args => Encode.encodeList o args
  | .avx512 i => Avx512.encode i
  | .ext i => encodeExt i

def FlatInstr.valid : FlatInstr → Bool
  | .scalar o args => Op.rows.contains o && o.argsOk args
  | .avx512 i => i.canonical
  | .ext i => i.canonical

def FlatInstr.isScalar : FlatInstr → Bool
  | .scalar _ _ => true
  | _ => false

def encodeFlatList (prog : List FlatInstr) : List UInt8 :=
  prog.flatMap FlatInstr.encode

def encodeFlat (prog : List FlatInstr) : ByteArray :=
  ⟨(encodeFlatList prog).toArray⟩

/-- Check that no row in `Op.rows` can emit `0x62` or `0xC5` as its leading byte. -/
private def rowLeadingByteSafe (o : Op) : Bool :=
  let enc := (desc o).enc
  if enc.map.isVex || enc.lprefix != .none || enc.rexW || enc.map != .legacy then true
  else
    match enc.emb with
    | .none => enc.opcode != 0x62 && enc.opcode != 0xC5
    | .regLow3 =>
        (List.range 8).all fun r =>
          let b := enc.opcode + UInt8.ofNat r
          b != 0x62 && b != 0xC5

private theorem op_rows_leadingByteSafe : Op.rows.all rowLeadingByteSafe = true := by
  decide +kernel

private theorem rexByte_ne_0x62_0xC5 (w r x b : Bool) :
    Encode.rexByte w r x b ≠ 0x62 ∧ Encode.rexByte w r x b ≠ 0xC5 := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

private theorem encodeList_head_ne_0x62_0xC5 {o : Op} (hrow : o ∈ Op.rows) (args : List Arg) :
    ∀ h t, Encode.encodeList o args = h :: t → h ≠ 0x62 ∧ h ≠ 0xC5 := by
  have hsafe := List.all_eq_true.mp op_rows_leadingByteSafe o hrow
  intro h t heq
  unfold Encode.encodeList at heq
  let enc := (desc o).enc
  let f := Encode.fields o.form args
  change (if enc.map.isVex then
      [0xc4, Encode.vexByte1 (Encode.rexR enc f) (Encode.tail enc f).rexX (Encode.tail enc f).rexB enc.map,
        Encode.vexByte2 enc.rexW f.vvvv enc.lprefix, enc.opcode] ++
        (Encode.tail enc f).bytes ++ Encode.immBytes enc.imm f.imm
    else
      enc.lprefix.bytes ++ Encode.rexPrefix enc f ++ Encode.opcodeBytes enc f ++
        (Encode.tail enc f).bytes ++ Encode.immBytes enc.imm f.imm) = h :: t at heq
  by_cases hvex : enc.map.isVex = true
  · simp only [hvex, ↓reduceIte, List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    exact ⟨by decide, by decide⟩
  · simp only [hvex, Bool.false_eq_true, ↓reduceIte] at heq
    cases hlp : enc.lprefix with
    | p66 =>
        simp only [hlp, LegacyPrefix.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
    | pF2 =>
        simp only [hlp, LegacyPrefix.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
    | pF3 =>
        simp only [hlp, LegacyPrefix.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
    | none =>
        simp only [hlp, LegacyPrefix.bytes, List.nil_append] at heq
        cases hrex : Encode.rexPrefix enc f with
        | cons rb rrest =>
            rw [hrex] at heq
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            unfold Encode.rexPrefix at hrex
            dsimp only at hrex
            split at hrex
            · simp only [List.cons.injEq] at hrex
              obtain ⟨rfl, _⟩ := hrex
              exact rexByte_ne_0x62_0xC5 _ _ _ _
            · cases hrex
        | nil =>
            rw [hrex, List.nil_append] at heq
            have hnotw : enc.rexW = false := by
              unfold Encode.rexPrefix at hrex
              cases hw : enc.rexW
              · rfl
              · simp [hw] at hrex
            cases hmap : enc.map with
            | x0F =>
                simp only [Encode.opcodeBytes, hmap, OpMap.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
                obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
            | x0F38 =>
                simp only [Encode.opcodeBytes, hmap, OpMap.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
                obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
            | x0F3A =>
                simp only [Encode.opcodeBytes, hmap, OpMap.bytes, List.cons_append, List.nil_append, List.cons.injEq] at heq
                obtain ⟨rfl, _⟩ := heq; exact ⟨by decide, by decide⟩
            | vex0F => simp [hmap, OpMap.isVex] at hvex
            | vex0F38 => simp [hmap, OpMap.isVex] at hvex
            | vex0F3A => simp [hmap, OpMap.isVex] at hvex
            | legacy =>
                simp only [rowLeadingByteSafe] at hsafe
                change (if enc.map.isVex || enc.lprefix != .none || enc.rexW || enc.map != .legacy then true
                  else match enc.emb with
                    | .none => enc.opcode != 0x62 && enc.opcode != 0xC5
                    | .regLow3 => (List.range 8).all fun r =>
                        let b := enc.opcode + UInt8.ofNat r
                        b != 0x62 && b != 0xC5) = true at hsafe
                simp only [hlp, hnotw, hmap, OpMap.isVex, bne_self_eq_false,
                  Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsafe
                simp only [Encode.opcodeBytes, hmap, OpMap.bytes, List.nil_append, List.cons_append, List.cons.injEq] at heq
                obtain ⟨rfl, _⟩ := heq
                cases hemb : enc.emb with
                | none =>
                    simp only [hemb, Bool.and_eq_true, bne_iff_ne] at hsafe
                    simpa [hemb] using hsafe
                | regLow3 =>
                    simp only [hemb, List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hsafe
                    cases hreg : f.reg with
                    | none => simpa [hemb, hreg] using hsafe 0 (by decide)
                    | some r =>
                        have hlt : Encode.registerLow (Encode.regOpCode r) < 8 := Nat.mod_lt _ (by decide)
                        simpa [hemb, hreg] using hsafe (Encode.registerLow (Encode.regOpCode r)) hlt

private theorem parseEvex_none_of_head_ne {b : UInt8} (h62 : b ≠ 0x62) (tail : List UInt8) :
    parseEvex (b :: tail) = none := by
  have hb : (b != 0x62) = true := bne_iff_ne.mpr h62
  unfold parseEvex
  simp only [bind, StateT.bind, Decode.byte, Option.bind_some, hb, ↓reduceIte, Decode.fail, Option.bind_none]

theorem avx512_decode_none_of_scalar {o : Op} (hrow : o ∈ Op.rows) (args : List Arg) (rest : List UInt8) :
    Avx512.decode (Encode.encodeList o args ++ rest) = none := by
  have hpos := Encode.encodeList_length_pos o args
  cases hlist : Encode.encodeList o args with
  | nil => simp [hlist] at hpos
  | cons b bs =>
      obtain ⟨h62, hc5⟩ := encodeList_head_ne_0x62_0xC5 hrow args b bs hlist
      rw [List.cons_append]
      unfold Avx512.decode
      split
      · rename_i r heq
        have hb : b = 0xC5 := by injection heq
        exact absurd hb hc5
      · change (parseEvex (b :: (bs ++ rest))).bind _ = none
        rw [parseEvex_none_of_head_ne h62]; rfl

theorem decodeExt_none_of_scalar {o : Op} (hrow : o ∈ Op.rows) (args : List Arg) (rest : List UInt8) :
    decodeExt (Encode.encodeList o args ++ rest) = none := by
  have hpos := Encode.encodeList_length_pos o args
  cases hlist : Encode.encodeList o args with
  | nil => simp [hlist] at hpos
  | cons b bs =>
      obtain ⟨h62, _⟩ := encodeList_head_ne_0x62_0xC5 hrow args b bs hlist
      rw [List.cons_append]
      unfold decodeExt
      change (parseEvex (b :: (bs ++ rest))).bind _ = none
      rw [parseEvex_none_of_head_ne h62]; rfl

/-! ## 2. Independent Combined Decoder (`decodeMixed` / `decodeMixedAt`) -/

def decodeMixed : Decode.Parser FlatInstr := fun bytes =>
  match Avx512.decode bytes with
  | some (i, rest) => some (.avx512 i, rest)
  | none =>
      match decodeExt bytes with
      | some (i, rest) => some (.ext i, rest)
      | none =>
          match Decode.one bytes with
          | some (.op o args, rest) => some (.scalar o args, rest)
          | none => none

theorem decodeMixed_encode {ins : FlatInstr} (hv : ins.valid = true) (rest : List UInt8) :
    decodeMixed (ins.encode ++ rest) = some (ins, rest) := by
  cases ins with
  | avx512 i =>
      unfold decodeMixed FlatInstr.encode
      rw [Avx512.decode_encode i hv rest]
  | ext i =>
      unfold decodeMixed FlatInstr.encode
      rw [avx512_decode_none_of_ext i hv rest, decodeExt_encodeExt i hv rest]
  | scalar o args =>
      simp only [FlatInstr.valid, Bool.and_eq_true, List.contains_iff_mem] at hv
      unfold decodeMixed FlatInstr.encode
      rw [avx512_decode_none_of_scalar hv.1 args rest,
          decodeExt_none_of_scalar hv.1 args rest,
          Proof.EncodeComplete.decode_encode_one hv.1 hv.2 rest]

structure DecodedMixed where
  instr : FlatInstr
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def decodeMixedAt (text : ByteArray) (offset : Nat) : Option DecodedMixed :=
  if offset ≥ text.size then none
  else
    let tail := text.data.toList.drop offset
    match decodeMixed tail with
    | some (instr, rest) =>
        let len := tail.length - rest.length
        if 0 < len then some ⟨instr, len⟩ else none
    | none => none

theorem flatInstr_encode_length_pos (ins : FlatInstr) : 0 < ins.encode.length := by
  cases ins with
  | scalar o args => exact Encode.encodeList_length_pos o args
  | avx512 i =>
      cases i with
      | vzeroupper => decide
      | _ => simp [FlatInstr.encode, Avx512.encode, Avx512.encodeUnaryRR, Avx512.encodeMem,
               Avx512.encodeRegReg, Avx512.encodeRegRegImm, Avx512.encodeShiftImm, Avx512.encodeEvex]
  | ext i =>
      cases i <;> simp [FlatInstr.encode, encodeExt, Avx512.encodeRegReg, encodeBroadcastGPR,
        encodeInsert64x2Mem, Avx512.encodeEvex]

theorem decodeMixedAt_prefix (pre suf : List UInt8) (ins : FlatInstr) (hv : ins.valid = true) :
    decodeMixedAt ⟨(pre ++ ins.encode ++ suf).toArray⟩ pre.length =
      some ⟨ins, ins.encode.length⟩ := by
  have hpos := flatInstr_encode_length_pos ins
  have hsz : (⟨(pre ++ ins.encode ++ suf).toArray⟩ : ByteArray).size =
      pre.length + ins.encode.length + suf.length := by
    simp [ByteArray.size, Nat.add_assoc]
  have hnotge : ¬ (pre.length ≥ (⟨(pre ++ ins.encode ++ suf).toArray⟩ : ByteArray).size) := by omega
  have hdrop : (⟨(pre ++ ins.encode ++ suf).toArray⟩ : ByteArray).data.toList.drop pre.length =
      ins.encode ++ suf := by
    change (pre ++ ins.encode ++ suf).drop pre.length = ins.encode ++ suf
    rw [List.append_assoc, List.drop_left]
  unfold decodeMixedAt
  simp only [hnotge, ↓reduceIte, hdrop, decodeMixed_encode hv suf,
    List.length_append, Nat.add_sub_cancel, hpos]

theorem decodeAt_scalar_prefix (pre suf : List UInt8) {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true) :
    Decode.decodeAt ⟨(pre ++ Encode.encodeList o args ++ suf).toArray⟩ pre.length =
      some ⟨.op o args, (Encode.encodeList o args).length⟩ := by
  have hpos := Encode.encodeList_length_pos o args
  have hle15 := Encode.encodeList_bounded hrow args
  have hsz : (⟨(pre ++ Encode.encodeList o args ++ suf).toArray⟩ : ByteArray).size =
      pre.length + (Encode.encodeList o args).length + suf.length := by
    simp [ByteArray.size, Nat.add_assoc]
  have hnotge : ¬ (pre.length ≥ (⟨(pre ++ Encode.encodeList o args ++ suf).toArray⟩ : ByteArray).size) := by omega
  have hdrop : (⟨(pre ++ Encode.encodeList o args ++ suf).toArray⟩ : ByteArray).data.toList.drop pre.length =
      Encode.encodeList o args ++ suf := by
    change (pre ++ Encode.encodeList o args ++ suf).drop pre.length = Encode.encodeList o args ++ suf
    rw [List.append_assoc, List.drop_left]
  unfold Decode.decodeAt
  simp only [hnotge, ↓reduceIte, hdrop, bind, Option.bind,
    Proof.EncodeComplete.decode_encode_one hrow hok suf,
    List.length_append, Nat.add_sub_cancel, hpos, hle15, decide_true, Bool.and_true, ↓reduceIte]

/-! ## 3. Unified Combined Machine (`MixedState := Avx512State`) -/

inductive MixedFault where
  | scalar (fault : ByteEval.Fault)
  | avx512 (fault : Avx512Fault)
  | decode (rip : Word)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def execFlat (ins : FlatInstr) (len : Nat) (st : Avx512State) : Except MixedFault Avx512State :=
  match ins with
  | .scalar o args =>
      match ByteEval.execute ⟨.op o args, len⟩ ⟨st.core, st.rip, st.flags⟩ with
      | .ok bs' => .ok { st with core := bs'.core, rip := bs'.rip, flags := bs'.flags }
      | .error bf => .error (.scalar bf)
  | .avx512 i =>
      match Avx512State.execInstr i st with
      | .ok st' => .ok { st' with rip := st.rip + UInt64.ofNat len }
      | .error af => .error (.avx512 af)
  | .ext i =>
      match execExtInstr i st with
      | .ok st' => .ok { st' with rip := st.rip + UInt64.ofNat len }
      | .error af => .error (.avx512 af)

def mixedStep (text : ByteArray) (textBase : Word) (st : Avx512State) :
    Except MixedFault Avx512State :=
  let offset := (st.rip - textBase).toNat
  match decodeMixedAt text offset with
  | none => .error (.decode st.rip)
  | some d => execFlat d.instr d.length st

def mixedRun (text : ByteArray) (textBase : Word) :
    Nat → Avx512State → Except MixedFault Avx512State
  | 0, st => .ok st
  | fuel + 1, st => do
      let st' ← mixedStep text textBase st
      mixedRun text textBase fuel st'

theorem mixedRun_add (text : ByteArray) (textBase : Word) (n m : Nat) (st : Avx512State) :
    mixedRun text textBase (n + m) st = (mixedRun text textBase n st).bind (mixedRun text textBase m) := by
  induction n generalizing st with
  | zero => simp [mixedRun, Except.bind]
  | succ k ih =>
      rw [Nat.succ_add, mixedRun, mixedRun]
      cases h : mixedStep text textBase st with
      | error e => rfl
      | ok mid => exact ih mid

theorem byteRun_add (text : ByteArray) (textBase : Word) (n m : Nat) (st : ByteEval.State) :
    ByteEval.run text textBase (n + m) st =
      (ByteEval.run text textBase n st).bind (ByteEval.run text textBase m) := by
  induction n generalizing st with
  | zero => simp [ByteEval.run, Except.bind]
  | succ k ih =>
      rw [Nat.succ_add, ByteEval.run, ByteEval.run]
      cases h : ByteEval.step text textBase st with
      | error e => rfl
      | ok mid => exact ih mid

theorem specRun_of_byteRun {text : ByteArray} {textBase : Word} {fuel : Nat}
    {st st' : ByteEval.State} (h : ByteEval.run text textBase fuel st = .ok st') :
    Spec.specRun text textBase fuel (Spec.SpecState.ofByte st) =
      .ok (Spec.SpecState.ofByte st') := by
  rw [Spec.specRun_eq_byteRun, h]

/-! ### Straight-Line Sequence Execution Lemmas -/

/-- Execute a straight-line sequence of `FlatInstr` directly on `Avx512State` (advancing `rip`
by each instruction's encoded byte length). -/
def execFlatSeq : List FlatInstr → Avx512State → Except MixedFault Avx512State
  | [], st => .ok st
  | ins :: rest, st => do
      let st' ← execFlat ins ins.encode.length st
      execFlatSeq rest st'

/-- Execute a straight-line sequence of scalar `(Op × List Arg)` directly on `ByteEval.State`. -/
def execScalarSeq : List (Op × List Arg) → ByteEval.State → Except ByteEval.Fault ByteEval.State
  | [], st => .ok st
  | (o, args) :: rest, st => do
      let st' ← ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ st
      execScalarSeq rest st'

/-- Straight-line slice stepping on `mixedRun`: if `sub` sits at offset `pre.length` in `text`,
every instruction in `sub` is valid and linear (advances `rip` by `ins.encode.length`), then
`mixedRun text textBase sub.length st = execFlatSeq sub st`. -/
theorem mixedRun_seq (pre suf : List UInt8) (sub : List FlatInstr)
    (hvalid : ∀ ins ∈ sub, ins.valid = true)
    (hlinear : ∀ ins ∈ sub, ∀ s s', execFlat ins ins.encode.length s = .ok s' →
      s'.rip = s.rip + UInt64.ofNat ins.encode.length)
    (textBase : Word) (st : Avx512State)
    (hrip : st.rip = textBase + UInt64.ofNat pre.length)
    (hbound : pre.length + (encodeFlatList sub).length < 2 ^ 64) :
    mixedRun ⟨(pre ++ encodeFlatList sub ++ suf).toArray⟩ textBase sub.length st =
      execFlatSeq sub st := by
  induction sub generalizing pre st with
  | nil => rfl
  | cons ins rest ih =>
      have hv := hvalid ins List.mem_cons_self
      have hlin := hlinear ins List.mem_cons_self
      have hpreLt : pre.length < 2 ^ 64 := by
        simp only [encodeFlatList, List.flatMap_cons, List.length_append] at hbound; omega
      have hoff : (st.rip - textBase).toNat = pre.length := by
        rw [hrip]
        have hsub : textBase + UInt64.ofNat pre.length - textBase = UInt64.ofNat pre.length := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpreLt]
          have hb := UInt64.toNat_lt textBase
          change (2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length) % 2 ^ 64) % 2 ^ 64 = pre.length
          by_cases h1 : textBase.toNat + pre.length < 2 ^ 64
          · rw [Nat.mod_eq_of_lt h1]
            have : 2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length) = pre.length + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hpreLt]
          · have h2 : (textBase.toNat + pre.length) % 2 ^ 64 = textBase.toNat + pre.length - 2 ^ 64 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : 2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length - 2 ^ 64) = pre.length := by omega
            rw [this, Nat.mod_eq_of_lt hpreLt]
        rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpreLt]
      have heqBytes : pre ++ encodeFlatList (ins :: rest) ++ suf =
          pre ++ ins.encode ++ (encodeFlatList rest ++ suf) := by
        simp [encodeFlatList, List.append_assoc]
      have hstep : mixedStep ⟨(pre ++ encodeFlatList (ins :: rest) ++ suf).toArray⟩ textBase st =
          execFlat ins ins.encode.length st := by
        unfold mixedStep
        dsimp only
        rw [hoff, heqBytes, decodeMixedAt_prefix pre (encodeFlatList rest ++ suf) ins hv]
      simp only [List.length_cons, mixedRun, execFlatSeq, hstep, bind, Except.bind]
      cases hx : execFlat ins ins.encode.length st with
      | error e => rfl
      | ok mid =>
          have hmidRip : mid.rip = textBase + UInt64.ofNat (pre ++ ins.encode).length := by
            rw [hlin st mid hx, hrip, List.length_append, UInt64.add_assoc]
            congr 1
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
            simp only [encodeFlatList, List.flatMap_cons, List.length_append] at hbound
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have heqNext : pre ++ encodeFlatList (ins :: rest) ++ suf =
              (pre ++ ins.encode) ++ encodeFlatList rest ++ suf := by
            simp [encodeFlatList, List.append_assoc]
          rw [heqNext]
          exact ih (pre ++ ins.encode)
            (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
            (fun x hx => hlinear x (List.mem_cons_of_mem _ hx))
            mid hmidRip
            (by simp only [encodeFlatList, List.flatMap_cons, List.length_append] at hbound ⊢; omega)

/-- Straight-line slice stepping on `ByteEval.run` for pure scalar sequences. -/
theorem byteRun_seq (pre suf : List UInt8) (sub : List (Op × List Arg))
    (hvalid : ∀ p ∈ sub, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true)
    (hlinear : ∀ p ∈ sub, ∀ s s',
      ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
      s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length)
    (textBase : Word) (st : ByteEval.State)
    (hrip : st.rip = textBase + UInt64.ofNat pre.length)
    (hbound : pre.length + (Encode.encodeRowsList sub).length < 2 ^ 64) :
    ByteEval.run ⟨(pre ++ Encode.encodeRowsList sub ++ suf).toArray⟩ textBase sub.length st =
      execScalarSeq sub st := by
  induction sub generalizing pre st with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨hrow, hok⟩ := hvalid p List.mem_cons_self
      have hlin := hlinear p List.mem_cons_self
      have hpreLt : pre.length < 2 ^ 64 := by
        simp only [Encode.encodeRowsList, List.length_append] at hbound; omega
      have hoff : (st.rip - textBase).toNat = pre.length := by
        rw [hrip]
        have hsub : textBase + UInt64.ofNat pre.length - textBase = UInt64.ofNat pre.length := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpreLt]
          have hb := UInt64.toNat_lt textBase
          change (2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length) % 2 ^ 64) % 2 ^ 64 = pre.length
          by_cases h1 : textBase.toNat + pre.length < 2 ^ 64
          · rw [Nat.mod_eq_of_lt h1]
            have : 2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length) = pre.length + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hpreLt]
          · have h2 : (textBase.toNat + pre.length) % 2 ^ 64 = textBase.toNat + pre.length - 2 ^ 64 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : 2 ^ 64 - textBase.toNat + (textBase.toNat + pre.length - 2 ^ 64) = pre.length := by omega
            rw [this, Nat.mod_eq_of_lt hpreLt]
        rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpreLt]
      have heqBytes : pre ++ Encode.encodeRowsList (p :: rest) ++ suf =
          pre ++ Encode.encodeList p.1 p.2 ++ (Encode.encodeRowsList rest ++ suf) := by
        simp [Encode.encodeRowsList, List.append_assoc]
      have hstep : ByteEval.step ⟨(pre ++ Encode.encodeRowsList (p :: rest) ++ suf).toArray⟩ textBase st =
          ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st := by
        unfold ByteEval.step
        dsimp only
        rw [hoff, heqBytes, decodeAt_scalar_prefix pre (Encode.encodeRowsList rest ++ suf) hrow hok]
      simp only [List.length_cons, ByteEval.run, execScalarSeq, hstep, bind, Except.bind]
      cases hx : ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st with
      | error e => rfl
      | ok mid =>
          have hmidRip : mid.rip = textBase + UInt64.ofNat (pre ++ Encode.encodeList p.1 p.2).length := by
            rw [hlin st mid hx, hrip, List.length_append, UInt64.add_assoc]
            congr 1
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
            simp only [Encode.encodeRowsList, List.length_append] at hbound
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have heqNext : pre ++ Encode.encodeRowsList (p :: rest) ++ suf =
              (pre ++ Encode.encodeList p.1 p.2) ++ Encode.encodeRowsList rest ++ suf := by
            simp [Encode.encodeRowsList, List.append_assoc]
          rw [heqNext]
          exact ih (pre ++ Encode.encodeList p.1 p.2)
            (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
            (fun x hx => hlinear x (List.mem_cons_of_mem _ hx))
            mid hmidRip
            (by simp only [Encode.encodeRowsList, List.length_append] at hbound ⊢; omega)

/-! ## 4. Ergonomic Symbolic-Label Assembler (`AsmItem` → `List FlatInstr`) -/

inductive AsmItem where
  | flat (ins : FlatInstr)
  | label (name : String)
  | jmp (target : String)
  | jcc (cond : Condition) (target : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def AsmItem.byteLen : AsmItem → Nat
  | .flat ins => ins.encode.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6

def collectLabels (items : List AsmItem) : List (String × Nat) :=
  (items.foldl (fun (acc : Nat × List (String × Nat)) item =>
    match item with
    | .label name => (acc.1, acc.2 ++ [(name, acc.1)])
    | other => (acc.1 + other.byteLen, acc.2)) (0, [])).2

def lookupLabel? (labels : List (String × Nat)) (name : String) : Option Nat :=
  (labels.find? (fun p => p.1 == name)).map (·.2)

/-- Resolve all symbolic `jmp` / `jcc` targets to fixed-width `rel32` `FlatInstr`s. -/
def assembleFlat (items : List AsmItem) : Except String (List FlatInstr) := do
  let labels := collectLabels items
  let mut cursor : Nat := 0
  let mut out : Array FlatInstr := #[]
  for item in items do
    match item with
    | .label _ => pure ()
    | .flat ins =>
        out := out.push ins
        cursor := cursor + ins.encode.length
    | .jmp target =>
        let some tgt := lookupLabel? labels target
          | throw s!"missing label: {target}"
        let nextOff := cursor + 5
        let disp : Int := Int.ofNat tgt - Int.ofNat nextOff
        let imm : Word := signExtend32 (Int32.ofInt disp).toUInt32
        out := out.push (.scalar Op.jmpRel32 [.imm imm])
        cursor := nextOff
    | .jcc cond target =>
        let some tgt := lookupLabel? labels target
          | throw s!"missing label: {target}"
        let nextOff := cursor + 6
        let disp : Int := Int.ofNat tgt - Int.ofNat nextOff
        let imm : Word := signExtend32 (Int32.ofInt disp).toUInt32
        out := out.push (.scalar (Op.jccRel32 cond) [.imm imm])
        cursor := nextOff
  return out.toList

/-- Total version returning `List FlatInstr` (for compile-time certified kernel defs). -/
def assembleFlat! (items : List AsmItem) : List FlatInstr :=
  match assembleFlat items with
  | .ok prog => prog
  | .error _ => []

/-! ### Concise Instruction Builders -/

namespace Asm

def mBase (b : GPR) (disp : Int32 := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := disp.toUInt32 }

def mSib (b : GPR) (idx : IndexReg) (sc : Scale := .one) (disp : Int32 := 0) : MemAddr :=
  { base := some b, index := some idx, scale := sc, displacement := disp.toUInt32 }

def sc (o : Op) (args : List Arg) : AsmItem := .flat (.scalar o args)
def v (i : Avx512Instr) : AsmItem := .flat (.avx512 i)
def ve (i : Avx512ExtInstr) : AsmItem := .flat (.ext i)

def movRR (dst src : GPR) : AsmItem := sc { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src]
def movImm32 (dst : GPR) (imm : UInt32) : AsmItem :=
  sc { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm imm.toUInt64]
def load64 (dst : GPR) (addr : MemAddr) : AsmItem :=
  sc { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr]
def store64 (addr : MemAddr) (src : GPR) : AsmItem :=
  sc { mn := .mov, w := .w64, form := .MR } [.mem addr, .reg src]
def lea64 (dst : GPR) (addr : MemAddr) : AsmItem :=
  sc { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr]

def addRR (dst src : GPR) : AsmItem := sc { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src]
def addRM (dst : GPR) (addr : MemAddr) : AsmItem := sc { mn := .add, w := .w64, form := .RM } [.reg dst, .mem addr]
def addImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .add, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]
def addImm32 (dst : GPR) (imm : Int32) : AsmItem :=
  sc { mn := .add, w := .w64, form := .MI } [.reg dst, .imm (signExtend32 imm.toUInt32)]
def subRR (dst src : GPR) : AsmItem := sc { mn := .sub, w := .w64, form := .MR } [.reg dst, .reg src]
def subImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .sub, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]
def subImm32 (dst : GPR) (imm : Int32) : AsmItem :=
  sc { mn := .sub, w := .w64, form := .MI } [.reg dst, .imm (signExtend32 imm.toUInt32)]
def dec64 (dst : GPR) : AsmItem := sc (Op.decM .w64) [.reg dst]
def neg64 (dst : GPR) : AsmItem := sc { mn := .neg, w := .w64, form := .M } [.reg dst]

def xor32RR (dst src : GPR) : AsmItem := sc { mn := .xor, w := .w32, form := .MR } [.reg dst, .reg src]
def andImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .and, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]
def shlImm (dst : GPR) (imm : UInt8) : AsmItem :=
  sc { mn := .shl, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]
def shrImm (dst : GPR) (imm : UInt8) : AsmItem :=
  sc { mn := .shr, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]

def adcRM (dst : GPR) (addr : MemAddr) : AsmItem := sc { mn := .adc, w := .w64, form := .RM } [.reg dst, .mem addr]
def adcImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .adc, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]
def sbbRM (dst : GPR) (addr : MemAddr) : AsmItem := sc { mn := .sbb, w := .w64, form := .RM } [.reg dst, .mem addr]
def sbbImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .sbb, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]

def mulxRR (lo hi src : GPR) : AsmItem := sc (Op.mulxVRM .w64) [.reg lo, .reg hi, .reg src]
def mulxRM (lo hi : GPR) (addr : MemAddr) : AsmItem := sc (Op.mulxVRM .w64) [.reg lo, .reg hi, .mem addr]
def adcxRR (dst src : GPR) : AsmItem := sc (Op.adcxRM .w64) [.reg dst, .reg src]
def adcxRM (dst : GPR) (addr : MemAddr) : AsmItem := sc (Op.adcxRM .w64) [.reg dst, .mem addr]
def adoxRR (dst src : GPR) : AsmItem := sc (Op.adoxRM .w64) [.reg dst, .reg src]
def adoxRM (dst : GPR) (addr : MemAddr) : AsmItem := sc (Op.adoxRM .w64) [.reg dst, .mem addr]

def imulRR (dst src : GPR) : AsmItem := sc { mn := .imul, w := .w64, form := .RM } [.reg dst, .reg src]
def imulRM (dst : GPR) (addr : MemAddr) : AsmItem := sc { mn := .imul, w := .w64, form := .RM } [.reg dst, .mem addr]

def cmpImm8 (dst : GPR) (imm : Int8) : AsmItem :=
  sc { mn := .cmp, w := .w64, form := .MI8 } [.reg dst, .imm (ImmKind.imm8.norm (signExtend8 imm.toUInt8))]
def testRR (a b : GPR) : AsmItem := sc { mn := .test, w := .w64, form := .MR } [.reg a, .reg b]
def cmovRR (cond : Condition) (dst src : GPR) : AsmItem :=
  sc (Op.cmovRM cond .w64) [.reg dst, .reg src]

def push64 (r : GPR) : AsmItem := sc { mn := .push, w := .w64, form := .O } [.reg r]
def pop64 (r : GPR) : AsmItem := sc { mn := .pop, w := .w64, form := .O } [.reg r]
def ret : AsmItem := sc Op.retZO []

end Asm

/-! ## 5. Memory-Array Refinement Bridge (`MemSlice`, 64-bit, 128-bit & 512-bit Laws) -/

/-- Byte-level memory matches `arr : Array UInt64` at 8-byte-aligned base address `base`
with no 64-bit address wraparound. -/
structure MemArray (m : Memory) (base : Word) (arr : Array UInt64) : Prop where
  aligned : base.toNat % 8 = 0
  noWrap : base.toNat + 8 * arr.size < 2 ^ 64
  readable : ∀ k, k < 8 * arr.size → m.readable (base + UInt64.ofNat k) = true
  matchesLimbs : ∀ i (hi : i < arr.size), m.read64 (base + UInt64.ofNat (8 * i)) = arr[i]'hi

/-- Additional writability of `[base, base + 8 * len)`. -/
def MemWritable (m : Memory) (base : Word) (len : Nat) : Prop :=
  ∀ k, k < 8 * len → m.writable (base + UInt64.ofNat k) = true

/-- Two 64-bit-word arrays are byte-disjoint (no overlap in `[0, 2^64)`). -/
def DisjointRanges (base1 : Word) (len1 : Nat) (base2 : Word) (len2 : Nat) : Prop :=
  base1.toNat + 8 * len1 ≤ base2.toNat ∨ base2.toNat + 8 * len2 ≤ base1.toNat

theorem read64?_of_memArray {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) {i : Nat} (hi : i < arr.size) :
    m.read64? (base + UInt64.ofNat (8 * i)) = .ok (arr[i]'hi) := by
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have h1 : 8 * i < 2 ^ 64 := by have := hm.noWrap; omega
      have h2 : off < 2 ^ 64 := by omega
      have h3 : 8 * i + off < 2 ^ 64 := by have := hm.noWrap; omega
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
    rw [heq]
    exact hm.readable (8 * i + off) (by omega)
  simp only [Memory.read64?, Memory.read?, Width.bytes, hallow, ↓reduceIte, Memory.read,
    Except.ok.injEq]
  exact hm.matchesLimbs i hi

theorem write64?_of_writable {m : Memory} {base : Word} {len i : Nat} {v : UInt64}
    (hnoWrap : base.toNat + 8 * len < 2 ^ 64) (hw : MemWritable m base len) (hi : i < len) :
    m.write64? (base + UInt64.ofNat (8 * i)) v = .ok (m.write64 (base + UInt64.ofNat (8 * i)) v) := by
  have hallow : Memory.rangeAllowed m.writable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]
    exact hw (8 * i + off) (by omega)
  simp only [Memory.write64?, Memory.write?, Width.bytes, hallow, ↓reduceIte, Memory.write]
  rfl

private theorem addr_aligned8 {base : Word} {i : Nat}
    (hal : base.toNat % 8 = 0) (hno : base.toNat + 8 * i < 2 ^ 64) :
    (base + UInt64.ofNat (8 * i)) % 8 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * i < 2 ^ 64 by omega)]
  change (base.toNat + 8 * i) % 8 = 0
  omega

theorem memArray_write64 {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) {i : Nat} (hi : i < arr.size) (v : UInt64) :
    MemArray (m.write64 (base + UInt64.ofNat (8 * i)) v) base (arr.set i v hi) := by
  refine ⟨hm.aligned, by rw [Array.size_set]; exact hm.noWrap,
    by rw [Array.size_set]; exact hm.readable, fun j hj => ?_⟩
  rw [Array.size_set] at hj
  by_cases hji : j = i
  · subst hji
    rw [Memory.read64_write64, Array.getElem_set_self]
  · have hne : base + UInt64.ofNat (8 * j) ≠ base + UInt64.ofNat (8 * i) := by
      intro heq
      have htn := congrArg UInt64.toNat heq
      have hno := hm.noWrap
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show base.toNat + 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show base.toNat + 8 * i < 2 ^ 64 by omega)] at htn
      omega
    rw [Memory.read64_write64_ne m _ _ v
          (addr_aligned8 hm.aligned (by have := hm.noWrap; omega))
          (addr_aligned8 hm.aligned (by have := hm.noWrap; omega)) hne,
        hm.matchesLimbs j hj, Array.getElem_set_ne _ _ (Ne.symm hji)]

theorem memArray_write64_disjoint {m : Memory} {b1 b2 : Word} {len1 : Nat} {arr2 : Array UInt64}
    (hm2 : MemArray m b2 arr2) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (hdisj : DisjointRanges b1 len1 b2 arr2.size) {i : Nat} (hi : i < len1) (v : UInt64) :
    MemArray (m.write64 (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 := by
  refine ⟨hm2.aligned, hm2.noWrap, hm2.readable, fun j hj => ?_⟩
  have hne : b2 + UInt64.ofNat (8 * j) ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq
    have htn := congrArg UInt64.toNat heq
    have hno2 := hm2.noWrap
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b2.toNat + 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega)] at htn
    rcases hdisj with h | h <;> omega
  rw [Memory.read64_write64_ne m _ _ v
        (addr_aligned8 hal1 (by omega))
        (addr_aligned8 hm2.aligned (by have := hm2.noWrap; omega)) hne]
  exact hm2.matchesLimbs j hj

/-- 512-bit read at `base + 8 * i` over a `MemArray` yields the exact 8 consecutive 64-bit limbs. -/
theorem read512?_of_memArray {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) {i : Nat} (hi : i + 8 ≤ arr.size) :
    Avx512.read512? m (base + UInt64.ofNat (8 * i)) =
      .ok (ofLanes64_512 fun k : Fin 8 => arr[i + k.val]'(by omega)) := by
  have hno := hm.noWrap
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]
    exact hm.readable (8 * i + off) (by omega)
  unfold Avx512.read512?
  simp only [hallow, ↓reduceIte, Except.ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hk : b / 64 < 8 := by omega
  have hj : b / 8 < 64 := by omega
  have hbit8 : b % 8 < 8 := Nat.mod_lt _ (by decide)
  have hbit64 : b % 64 < 64 := Nat.mod_lt _ (by decide)
  -- LHS: byte `b / 8` from memory
  have hlhs : (ofLanes8_512 fun j : Fin 64 => m.bytes (base + UInt64.ofNat (8 * i) + UInt64.ofNat j.val)).getLsbD b =
      (m.bytes (base + UInt64.ofNat (8 * i) + UInt64.ofNat (b / 8))).toBitVec.getLsbD (b % 8) := by
    have h := congrArg (fun x : UInt8 => x.toBitVec.getLsbD (b % 8))
      (lane8_512_ofLanes8_512 (fun j : Fin 64 => m.bytes (base + UInt64.ofNat (8 * i) + UInt64.ofNat j.val)) ⟨b / 8, hj⟩)
    simpa [lane8_512, BitVec.getLsbD_extractLsb', hbit8, show 8 * (b / 8) + b % 8 = b by omega] using h
  -- RHS: bit `b % 64` of `arr[i + b/64] = m.read64 (base + 8*(i + b/64))`
  have hrhs : (ofLanes64_512 fun k : Fin 8 => arr[i + k.val]'(by omega)).getLsbD b =
      (arr[i + b / 64]'(by omega)).toBitVec.getLsbD (b % 64) := by
    have h := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (b % 64))
      (lane64_512_ofLanes64_512 (fun k : Fin 8 => arr[i + k.val]'(by omega)) ⟨b / 64, hk⟩)
    simpa [lane64_512, BitVec.getLsbD_extractLsb', hbit64, show 64 * (b / 64) + b % 64 = b by omega] using h
  rw [hlhs, hrhs, ← hm.matchesLimbs (i + b / 64) (by omega)]
  -- Show bit `b % 64` of `m.read64 a` is bit `b % 8` of `m.bytes (a + (b % 64) / 8)`
  have haddr : base + UInt64.ofNat (8 * i) + UInt64.ofNat (b / 8) =
      base + UInt64.ofNat (8 * (i + b / 64)) + UInt64.ofNat ((b % 64) / 8) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b / 8 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * (i + b / 64) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (b % 64) / 8 < 2 ^ 64 by omega)]
    have : 8 * i + b / 8 = 8 * (i + b / 64) + (b % 64) / 8 := by omega
    rw [this]
  rw [haddr]
  let a := base + UInt64.ofNat (8 * (i + b / 64))
  let r := b % 64
  have hmod8 : b % 8 = r % 8 := by omega
  rw [hmod8]
  change (m.bytes (a + UInt64.ofNat (r / 8))).toBitVec.getLsbD (r % 8) =
    (m.readLittle a 8).toBitVec.getLsbD r
  have hrl : ∀ (cnt k j : Nat), cnt ≤ 8 → j < 8 →
      (m.readLittle a cnt).toBitVec.getLsbD (8 * k + j) =
        if k < cnt then (m.bytes (a + UInt64.ofNat k)).toBitVec.getLsbD j else false := by
    intro cnt
    induction cnt with
    | zero =>
        intro k j _ _
        exact BitVec.getLsbD_zero
    | succ c ih =>
        intro k j hc hj
        rw [Memory.readLittle]
        have hsh : ((UInt64.ofNat (8 * c)).toBitVec.toNat % (64 : BitVec 64).toNat) = 8 * c := by
          change ((8 * c) % 2 ^ 64) % 64 = 8 * c; omega
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or, ih k j (by omega) hj,
            UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
            BitVec.toNat_umod, hsh, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
        by_cases hlt : k < c
        · have hltShift : 8 * k + j < 8 * c := by omega
          have hltS : k < c + 1 := by omega
          simp [hlt, hltS, hltShift]
        · by_cases heq : k = c
          · subst heq
            have hnotlt : ¬ (k < k) := by omega
            have hltS : k < k + 1 := by omega
            have hnotShift : ¬ (8 * k + j < 8 * k) := by omega
            have hsub : 8 * k + j - 8 * k = j := by omega
            have hbound : 8 * k + j < 64 := by omega
            have hj64 : j < 64 := by omega
            simp [hnotlt, hltS, hnotShift, hbound, hsub, hj64]
          · have hnotlt : ¬ (k < c) := hlt
            have hnotS : ¬ (k < c + 1) := by omega
            have hge8 : BitVec.getLsbD (m.bytes (a + UInt64.ofNat c)).toBitVec (8 * k + j - 8 * c) = false := by
              rw [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (m.bytes (a + UInt64.ofNat c)).toBitVec.isLt
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hnotlt, hnotS, hge8]
  have hdiv := hrl 8 (r / 8) (r % 8) (Nat.le_refl _) (by omega)
  have hlt8 : r / 8 < 8 := by omega
  rw [show 8 * (r / 8) + r % 8 = r by omega, ite_eq_left hlt8] at hdiv
  exact hdiv.symm

/-- 128-bit read at `base + 8 * i` over a `MemArray` yields `Vec128.ofWords arr[i] arr[i+1]`. -/
theorem read128?_of_memArray {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) {i : Nat} (hi : i + 2 ≤ arr.size) :
    m.read128? (base + UInt64.ofNat (8 * i)) =
      .ok (Vec128.ofWords (arr[i]'(by omega)) (arr[i + 1]'(by omega))) := by
  have hno := hm.noWrap
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 16 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]; exact hm.readable (8 * i + off) (by omega)
  have hnext : base + UInt64.ofNat (8 * i) + 8 = base + UInt64.ofNat (8 * (i + 1)) := by
    rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show 8 * (i + 1) < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold Memory.read128? Memory.read128
  simp only [hallow, ↓reduceIte, hnext, hm.matchesLimbs i (by omega), hm.matchesLimbs (i + 1) (by omega)]

/-- 512-bit write permission check on a `MemWritable` range. -/
theorem write512?_of_writable {m : Memory} {base : Word} {len i : Nat} {v : Vec512}
    (hnoWrap : base.toNat + 8 * len < 2 ^ 64) (hw : MemWritable m base len) (hi : i + 8 ≤ len) :
    Avx512.write512? m (base + UInt64.ofNat (8 * i)) v =
      .ok (Avx512.writeBytes64 m (base + UInt64.ofNat (8 * i)) v) := by
  have hallow : Memory.rangeAllowed m.writable (base + UInt64.ofNat (8 * i)) 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]; exact hw (8 * i + off) (by omega)
  simp only [Avx512.write512?, hallow, ↓reduceIte]

private theorem foldl_writeByte_perms (xs : List (Fin 64)) (m : Memory) (addr : Word) (v : Vec512) :
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).readable = m.readable ∧
    (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) m).writable = m.writable := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih => exact ih (m.writeByte (addr + UInt64.ofNat x.val) (lane8_512 v x))

@[simp] theorem writeBytes64_readable (m : Memory) (addr : Word) (v : Vec512) :
    (Avx512.writeBytes64 m addr v).readable = m.readable :=
  (foldl_writeByte_perms (List.finRange 64) m addr v).1

@[simp] theorem writeBytes64_writable (m : Memory) (addr : Word) (v : Vec512) :
    (Avx512.writeBytes64 m addr v).writable = m.writable :=
  (foldl_writeByte_perms (List.finRange 64) m addr v).2

private theorem foldl_writeByte_mem (xs : List (Fin 64)) (hnd : xs.Nodup) (m : Memory)
    (addr : Word) (v : Vec512) (a : Word) :
    (∀ i ∈ xs, a = addr + UInt64.ofNat i.val →
      (xs.foldl (fun acc j => acc.writeByte (addr + UInt64.ofNat j.val) (lane8_512 v j)) m).bytes a =
        lane8_512 v i) ∧
    ((∀ i ∈ xs, a ≠ addr + UInt64.ofNat i.val) →
      (xs.foldl (fun acc j => acc.writeByte (addr + UInt64.ofNat j.val) (lane8_512 v j)) m).bytes a =
        m.bytes a) := by
  induction xs generalizing m with
  | nil =>
      exact And.intro (fun _ h => nomatch h) (fun _ => rfl)
  | cons x rest ih =>
      obtain ⟨hnotmem, hndRest⟩ := List.nodup_cons.mp hnd
      have hih := ih hndRest (m.writeByte (addr + UInt64.ofNat x.val) (lane8_512 v x))
      refine ⟨?_, ?_⟩
      · intro i hi ha
        rcases List.mem_cons.mp hi with rfl | hmem
        · have hne : ∀ j ∈ rest, a ≠ addr + UInt64.ofNat j.val := by
            intro j hj heq
            rw [ha] at heq
            have htn := congrArg UInt64.toNat heq
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at htn
            have hilt : i.val < 64 := i.isLt
            have hjlt : j.val < 64 := j.isLt
            have heqv : i = j := Fin.ext (by omega)
            exact hnotmem (heqv ▸ hj)
          rw [List.foldl_cons, hih.2 hne, ha]
          simp [Memory.writeByte]
        · rw [List.foldl_cons]
          exact hih.1 i hmem ha
      · intro hall
        rw [List.foldl_cons, hih.2 (fun j hj => hall j (List.mem_cons_of_mem _ hj))]
        have hne : a ≠ addr + UInt64.ofNat x.val := hall x List.mem_cons_self
        simp [Memory.writeByte, hne]

theorem writeBytes64_bytes_in (m : Memory) (addr : Word) (v : Vec512) (j : Fin 64) :
    (Avx512.writeBytes64 m addr v).bytes (addr + UInt64.ofNat j.val) = lane8_512 v j :=
  (foldl_writeByte_mem (List.finRange 64) (List.nodup_finRange 64) m addr v
    (addr + UInt64.ofNat j.val)).1 j (List.mem_finRange j) rfl

theorem writeBytes64_bytes_out (m : Memory) (addr : Word) (v : Vec512) (a : Word)
    (hout : ∀ j : Fin 64, a ≠ addr + UInt64.ofNat j.val) :
    (Avx512.writeBytes64 m addr v).bytes a = m.bytes a :=
  (foldl_writeByte_mem (List.finRange 64) (List.nodup_finRange 64) m addr v a).2
    (fun j _ => hout j)

/-- Update 8 consecutive limbs `[i .. i+7]` of an `Array UInt64` from the 8 64-bit lanes of `v`. -/
def setArray8 (arr : Array UInt64) (i : Nat) (v : Vec512) : Array UInt64 :=
  (arr.set! (i + 0) (lane64_512 v 0))
    |>.set! (i + 1) (lane64_512 v 1)
    |>.set! (i + 2) (lane64_512 v 2)
    |>.set! (i + 3) (lane64_512 v 3)
    |>.set! (i + 4) (lane64_512 v 4)
    |>.set! (i + 5) (lane64_512 v 5)
    |>.set! (i + 6) (lane64_512 v 6)
    |>.set! (i + 7) (lane64_512 v 7)

theorem size_setArray8 (arr : Array UInt64) (i : Nat) (v : Vec512) :
    (setArray8 arr i v).size = arr.size := by
  simp [setArray8]

private theorem getElem_setBang_ne {arr : Array UInt64} {p q : Nat} {x : UInt64}
    (hq : q < arr.size) (hne : p ≠ q) :
    (arr.set! p x)[q]'(by simp [hq]) = arr[q]'hq := by
  by_cases hp : p < arr.size
  · simp only [Array.set!, Array.setIfInBounds, hp, ↓reduceDIte]
    exact Array.getElem_set_ne hp hq hne
  · simp [Array.set!, Array.setIfInBounds, hp]

private theorem getElem_setBang_eq {arr : Array UInt64} {p : Nat} {x : UInt64}
    (hp : p < arr.size) :
    (arr.set! p x)[p]'(by simp [hp]) = x := by
  simp [Array.set!, Array.setIfInBounds, hp]

theorem getElem_setArray8_in {arr : Array UInt64} {i : Nat} (hi : i + 8 ≤ arr.size) (v : Vec512) :
    ∀ (k : Fin 8), (setArray8 arr i v)[i + k.val]'(by rw [size_setArray8]; omega) = lane64_512 v k
  | ⟨0, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by omega)]; rfl
  | ⟨1, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨2, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨3, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨4, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨5, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨6, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_ne (by simp; omega) (by omega),
          getElem_setBang_eq (by simp; omega)]; rfl
  | ⟨7, _⟩ => by
      dsimp only; unfold setArray8
      rw [getElem_setBang_eq (by simp; omega)]; rfl

theorem getElem_setArray8_out {arr : Array UInt64} {i j : Nat} (hj : j < arr.size)
    (hout : j < i ∨ i + 8 ≤ j) (v : Vec512) :
    (setArray8 arr i v)[j]'(by rw [size_setArray8]; exact hj) = arr[j]'hj := by
  unfold setArray8
  rw [getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne (by simp; omega) (by omega),
      getElem_setBang_ne hj (by omega)]

theorem read64_writeBytes64_in (m : Memory) (addr : Word) (v : Vec512) (k : Fin 8) :
    (Avx512.writeBytes64 m addr v).read64 (addr + UInt64.ofNat (8 * k.val)) = lane64_512 v k := by
  have hbytes : ∀ off < 8,
      (Avx512.writeBytes64 m addr v).bytes (addr + UInt64.ofNat (8 * k.val) + UInt64.ofNat off) =
        ((lane64_512 v k) >>> UInt64.ofNat (8 * off)).toUInt8 := by
    intro off hoff
    have hlt64 : 8 * k.val + off < 64 := by have := k.isLt; omega
    have hadd : addr + UInt64.ofNat (8 * k.val) + UInt64.ofNat off =
        addr + UInt64.ofNat (8 * k.val + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * k.val < 2 ^ 64 by have := k.isLt; omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * k.val + off < 2 ^ 64 by omega)]
    rw [hadd, writeBytes64_bytes_in m addr v ⟨8 * k.val + off, hlt64⟩]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    have hsh : ((UInt64.ofNat (8 * off)).toBitVec.toNat % (64 : BitVec 64).toNat) = 8 * off := by
      change ((8 * off) % 2 ^ 64) % 64 = 8 * off; omega
    simp only [lane8_512, lane64_512, UInt8.toBitVec_ofBitVec,
      UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      BitVec.ushiftRight_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', BitVec.toNat_umod, hsh, hbit, decide_true, Bool.true_and,
      show 8 * off + bit < 64 by omega,
      show 64 * k.val + (8 * off + bit) = 8 * (8 * k.val + off) + bit by omega]
  change (Avx512.writeBytes64 m addr v).readLittle (addr + UInt64.ofNat (8 * k.val)) 8 = lane64_512 v k
  rw [Memory.readLittle_congr (Avx512.writeBytes64 m addr v)
        (m.write64 (addr + UInt64.ofNat (8 * k.val)) (lane64_512 v k))
        (addr + UInt64.ofNat (8 * k.val)) 8
        (fun off hoff => by rw [hbytes off hoff, Memory.write64, Memory.write, Width.bytes,
          Memory.writeLittle_bytes _ _ _ (by decide) hoff])]
  exact Memory.read64_write64 m (addr + UInt64.ofNat (8 * k.val)) (lane64_512 v k)

/-- Storing 512 bits at `base + 8 * i` updates `arr[i..i+7]` in `MemArray`. -/
theorem memArray_write512 {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) {i : Nat} (hi : i + 8 ≤ arr.size) (v : Vec512) :
    MemArray (Avx512.writeBytes64 m (base + UInt64.ofNat (8 * i)) v) base (setArray8 arr i v) := by
  have hno := hm.noWrap
  refine ⟨hm.aligned, by rw [size_setArray8]; exact hno,
    by rw [size_setArray8, writeBytes64_readable]; exact hm.readable, fun j hj => ?_⟩
  rw [size_setArray8] at hj
  by_cases hin : i ≤ j ∧ j < i + 8
  · let k : Fin 8 := ⟨j - i, by omega⟩
    have hkval : k.val = j - i := rfl
    have hj_eq : j = i + k.val := by omega
    have haddr : base + UInt64.ofNat (8 * j) =
        base + UInt64.ofNat (8 * i) + UInt64.ofNat (8 * k.val) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * k.val < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, read64_writeBytes64_in]
    have hg := getElem_setArray8_in hi v k
    simpa [hj_eq] using hg.symm
  · have hout : j < i ∨ i + 8 ≤ j := by omega
    rw [getElem_setArray8_out hj hout v, ← hm.matchesLimbs j hj]
    apply Memory.readLittle_congr
    intro off hoff
    change off < 8 at hoff
    apply writeBytes64_bytes_out
    intro b
    intro heq
    have htn := congrArg UInt64.toNat heq
    have hblt : b.val < 64 := b.isLt
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * j + off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * i + b.val < 2 ^ 64 by omega)] at htn
    omega

/-- Storing 512 bits in a disjoint range preserves `MemArray`. -/
theorem memArray_write512_disjoint {m : Memory} {b1 b2 : Word} {len1 : Nat} {arr2 : Array UInt64}
    (hm2 : MemArray m b2 arr2) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64)
    (hdisj : DisjointRanges b1 len1 b2 arr2.size) {i : Nat} (hi : i + 8 ≤ len1) (v : Vec512) :
    MemArray (Avx512.writeBytes64 m (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 := by
  have hno2 := hm2.noWrap
  refine ⟨hm2.aligned, hno2, by rw [writeBytes64_readable]; exact hm2.readable, fun j hj => ?_⟩
  rw [← hm2.matchesLimbs j hj]
  apply Memory.readLittle_congr
  intro off hoff
  change off < 8 at hoff
  apply writeBytes64_bytes_out
  intro b heq
  have htn := congrArg UInt64.toNat heq
  have hblt : b.val < 64 := b.isLt
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j + off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i + b.val < 2 ^ 64 by omega)] at htn
  rcases hdisj with h | h <;> omega

/-! ### Predicated Exact-Footprint Memory-Array Views (`MemArrayP`, `MemArrayS`, `MemWritableP`, `DisjointRangesPL`) -/

/-- Exact-footprint memory-array view: read permissions hold for every limb index `i`
satisfying `Pr i`, and limb values match `arr[i]` for every `i` satisfying `Pv i`
(defaulting to `fun _ => True` for write-only outputs; use `MemArrayS` for `Pv = Pr`). -/
structure MemArrayP (m : Memory) (base : Word) (arr : Array UInt64)
    (Pr : Nat → Prop) (Pv : Nat → Prop := fun _ => True) : Prop where
  aligned : base.toNat % 8 = 0
  noWrap : base.toNat + 8 * arr.size < 2 ^ 64
  readable : ∀ i, i < arr.size → Pr i → ∀ off < 8, m.readable (base + UInt64.ofNat (8 * i + off)) = true
  matchesLimbs : ∀ i (hi : i < arr.size), Pv i → m.read64 (base + UInt64.ofNat (8 * i)) = arr[i]'hi

/-- Sparse predicated memory-array view: both read permissions and value matching hold on `P`. -/
abbrev MemArrayS (m : Memory) (base : Word) (arr : Array UInt64) (P : Nat → Prop) : Prop :=
  MemArrayP m base arr P P

/-- Exact-footprint writability: `[base + 8*i, base + 8*i + 8)` is writable for every `i < len` with `Pw i`. -/
def MemWritableP (m : Memory) (base : Word) (len : Nat) (Pw : Nat → Prop) : Prop :=
  ∀ i, i < len → Pw i → ∀ off < 8, m.writable (base + UInt64.ofNat (8 * i + off)) = true

/-- Predicated disjointness: every limb `i < n1` satisfying `P1 i` is disjoint from `[b2, b2 + 8*n2)`. -/
def DisjointRangesPL (b1 : Word) (n1 : Nat) (P1 : Nat → Prop) (b2 : Word) (n2 : Nat) : Prop :=
  ∀ i < n1, P1 i →
    (b1 + UInt64.ofNat (8 * i)).toNat + 8 ≤ b2.toNat ∨
    b2.toNat + 8 * n2 ≤ (b1 + UInt64.ofNat (8 * i)).toNat

theorem DisjointRanges.toPL {b1 b2 : Word} {n1 n2 : Nat} {P1 : Nat → Prop}
    (h : DisjointRanges b1 n1 b2 n2) (hno1 : b1.toNat + 8 * n1 < 2 ^ 64) :
    DisjointRangesPL b1 n1 P1 b2 n2 := by
  intro i hi _
  have htn : (b1 + UInt64.ofNat (8 * i)).toNat = b1.toNat + 8 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [htn]; rcases h with h1 | h2 <;> omega

theorem DisjointRanges.toPL_symm {b1 b2 : Word} {n1 n2 : Nat} {P1 : Nat → Prop}
    (h : DisjointRanges b2 n2 b1 n1) (hno1 : b1.toNat + 8 * n1 < 2 ^ 64) :
    DisjointRangesPL b1 n1 P1 b2 n2 :=
  DisjointRanges.toPL (Or.symm h) hno1

theorem MemArray.toP {m : Memory} {base : Word} {arr : Array UInt64} (hm : MemArray m base arr)
    (Pr : Nat → Prop := fun _ => True) : MemArrayP m base arr Pr :=
  ⟨hm.aligned, hm.noWrap, fun i hi _ off hoff => hm.readable (8 * i + off) (by omega),
    fun i hi _ => hm.matchesLimbs i hi⟩

theorem MemArray.toS {m : Memory} {base : Word} {arr : Array UInt64} (hm : MemArray m base arr)
    (P : Nat → Prop := fun _ => True) : MemArrayS m base arr P :=
  ⟨hm.aligned, hm.noWrap, fun i hi _ off hoff => hm.readable (8 * i + off) (by omega),
    fun i hi _ => hm.matchesLimbs i hi⟩

theorem MemArrayP.toMemArray {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArrayP m base arr (fun _ => True) (fun _ => True)) : MemArray m base arr :=
  ⟨hm.aligned, hm.noWrap, fun k hk => by
    have hdiv : 8 * (k / 8) + k % 8 = k := by omega
    rw [← hdiv]; exact hm.readable (k / 8) (by omega) trivial (k % 8) (by omega),
    fun i hi => hm.matchesLimbs i hi trivial⟩

theorem MemArrayP.mono {m : Memory} {base : Word} {arr : Array UInt64} {Pr1 Pr2 Pv1 Pv2 : Nat → Prop}
    (hm : MemArrayP m base arr Pr1 Pv1) (himpR : ∀ i, Pr2 i → Pr1 i) (himpV : ∀ i, Pv2 i → Pv1 i) :
    MemArrayP m base arr Pr2 Pv2 :=
  ⟨hm.aligned, hm.noWrap, fun i hi h2 => hm.readable i hi (himpR i h2),
    fun i hi h2 => hm.matchesLimbs i hi (himpV i h2)⟩

theorem MemWritable.toP {m : Memory} {base : Word} {len : Nat} (hw : MemWritable m base len)
    (Pw : Nat → Prop := fun _ => True) : MemWritableP m base len Pw :=
  fun i hi _ off hoff => hw (8 * i + off) (by omega)

theorem read64?_of_memArrayP {m : Memory} {base : Word} {arr : Array UInt64} {Pr : Nat → Prop}
    (hm : MemArrayP m base arr Pr) {i : Nat} (hi : i < arr.size) (hpr : Pr i) :
    m.read64? (base + UInt64.ofNat (8 * i)) = .ok (arr[i]'hi) := by
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      have hno := hm.noWrap
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]; exact hm.readable i hi hpr off hoff
  simp only [Memory.read64?, Memory.read?, Width.bytes, hallow, ↓reduceIte, Memory.read, Except.ok.injEq]
  exact hm.matchesLimbs i hi trivial

theorem read64?_of_memArrayS {m : Memory} {base : Word} {arr : Array UInt64} {P : Nat → Prop}
    (hm : MemArrayS m base arr P) {i : Nat} (hi : i < arr.size) (hp : P i) :
    m.read64? (base + UInt64.ofNat (8 * i)) = .ok (arr[i]'hi) := by
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      have hno := hm.noWrap
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]; exact hm.readable i hi hp off hoff
  simp only [Memory.read64?, Memory.read?, Width.bytes, hallow, ↓reduceIte, Memory.read, Except.ok.injEq]
  exact hm.matchesLimbs i hi hp

theorem write64?_of_writableP {m : Memory} {base : Word} {len i : Nat} {Pw : Nat → Prop} {v : UInt64}
    (hnoWrap : base.toNat + 8 * len < 2 ^ 64) (hw : MemWritableP m base len Pw)
    (hi : i < len) (hpw : Pw i) :
    m.write64? (base + UInt64.ofNat (8 * i)) v = .ok (m.write64 (base + UInt64.ofNat (8 * i)) v) := by
  have hallow : Memory.rangeAllowed m.writable (base + UInt64.ofNat (8 * i)) 8 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off = base + UInt64.ofNat (8 * i + off) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i + off < 2 ^ 64 by omega)]
    rw [heq]; exact hw i hi hpw off hoff
  simp only [Memory.write64?, Memory.write?, Width.bytes, hallow, ↓reduceIte, Memory.write]
  rfl

theorem memWritableP_write64 {m : Memory} {base : Word} {len : Nat} {Pw : Nat → Prop}
    (hw : MemWritableP m base len Pw) (addr v : Word) :
    MemWritableP (m.write64 addr v) base len Pw := hw

theorem memWritableP_writeBytes64 {m : Memory} {base : Word} {len : Nat} {Pw : Nat → Prop}
    (hw : MemWritableP m base len Pw) (addr : Word) (v : Vec512) :
    MemWritableP (Avx512.writeBytes64 m addr v) base len Pw := by
  intro i hi hp off hoff; rw [writeBytes64_writable]; exact hw i hi hp off hoff

theorem memArrayP_write64 {m : Memory} {base : Word} {arr : Array UInt64} {Pr Pv : Nat → Prop}
    (hm : MemArrayP m base arr Pr Pv) {i : Nat} (hi : i < arr.size) (v : UInt64) :
    MemArrayP (m.write64 (base + UInt64.ofNat (8 * i)) v) base (arr.set i v hi) Pr Pv := by
  refine ⟨hm.aligned, by rw [Array.size_set]; exact hm.noWrap,
    fun j hj hpr off hoff => by rw [Array.size_set] at hj; exact hm.readable j hj hpr off hoff,
    fun j hj hpv => ?_⟩
  rw [Array.size_set] at hj
  by_cases hji : j = i
  · subst hji; rw [Memory.read64_write64, Array.getElem_set_self]
  · have hne : base + UInt64.ofNat (8 * j) ≠ base + UInt64.ofNat (8 * i) := by
      intro heq
      have htn := congrArg UInt64.toNat heq; have hno := hm.noWrap
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show base.toNat + 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show base.toNat + 8 * i < 2 ^ 64 by omega)] at htn
      omega
    rw [Memory.read64_write64_ne m _ _ v
          (addr_aligned8 hm.aligned (by have := hm.noWrap; omega))
          (addr_aligned8 hm.aligned (by have := hm.noWrap; omega)) hne,
        hm.matchesLimbs j hj hpv, Array.getElem_set_ne _ _ (Ne.symm hji)]

theorem memArrayP_write64_disjoint {m : Memory} {b1 b2 : Word} {len1 : Nat}
    {arr2 : Array UInt64} {Pr Pv : Nat → Prop}
    (hm2 : MemArrayP m b2 arr2 Pr Pv) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (hdisj : DisjointRanges b1 len1 b2 arr2.size) {i : Nat} (hi : i < len1) (v : UInt64) :
    MemArrayP (m.write64 (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 Pr Pv := by
  refine ⟨hm2.aligned, hm2.noWrap, hm2.readable, fun j hj hpv => ?_⟩
  have hne : b2 + UInt64.ofNat (8 * j) ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq
    have htn := congrArg UInt64.toNat heq; have hno2 := hm2.noWrap
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b2.toNat + 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega)] at htn
    rcases hdisj with h | h <;> omega
  rw [Memory.read64_write64_ne m _ _ v
        (addr_aligned8 hal1 (by omega))
        (addr_aligned8 hm2.aligned (by have := hm2.noWrap; omega)) hne]
  exact hm2.matchesLimbs j hj hpv

/-- Writing to `[b1, b1 + 8*len1)` preserves `MemArrayP m b2 arr2 Pr Pv` when every `Pv`-limb of `b2` is disjoint from `b1`. -/
theorem memArrayP_write64_disjointPR {m : Memory} {b1 b2 : Word} {len1 : Nat}
    {arr2 : Array UInt64} {Pr Pv : Nat → Prop}
    (hm2 : MemArrayP m b2 arr2 Pr Pv) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (hdisj : DisjointRangesPL b2 arr2.size Pv b1 len1) {i : Nat} (hi : i < len1) (v : UInt64) :
    MemArrayP (m.write64 (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 Pr Pv := by
  refine ⟨hm2.aligned, hm2.noWrap, hm2.readable, fun j hj hpv => ?_⟩
  have hne : b2 + UInt64.ofNat (8 * j) ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq
    have htn := congrArg UInt64.toNat heq
    have h1 : (b1 + UInt64.ofNat (8 * i)).toNat = b1.toNat + 8 * i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [h1] at htn
    rcases hdisj j hj hpv with h | h <;> omega
  rw [Memory.read64_write64_ne m _ _ v
        (addr_aligned8 hal1 (by omega))
        (addr_aligned8 hm2.aligned (by have := hm2.noWrap; omega)) hne]
  exact hm2.matchesLimbs j hj hpv

/-- Writing to a single `P1`-limb `b1 + 8*i` preserves `MemArray m b2 arr2` under `DisjointRangesPL`. -/
theorem memArray_write64_disjointPL {m : Memory} {b1 b2 : Word} {len1 : Nat} {P1 : Nat → Prop}
    {arr2 : Array UInt64} (hm2 : MemArray m b2 arr2)
    (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (hdisj : DisjointRangesPL b1 len1 P1 b2 arr2.size) {i : Nat} (hi : i < len1) (hp1 : P1 i) (v : UInt64) :
    MemArray (m.write64 (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 := by
  refine ⟨hm2.aligned, hm2.noWrap, hm2.readable, fun j hj => ?_⟩
  have hne : b2 + UInt64.ofNat (8 * j) ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq
    have htn := congrArg UInt64.toNat heq; have hno2 := hm2.noWrap
    have h2 : (b2 + UInt64.ofNat (8 * j)).toNat = b2.toNat + 8 * j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [h2] at htn
    rcases hdisj i hi hp1 with h | h <;> omega
  rw [Memory.read64_write64_ne m _ _ v
        (addr_aligned8 hal1 (by omega))
        (addr_aligned8 hm2.aligned (by have := hm2.noWrap; omega)) hne]
  exact hm2.matchesLimbs j hj

theorem read64?_write64_disjointPL {m : Memory} {b1 addr : Word} {len1 i : Nat} {P1 : Nat → Prop} {v w : UInt64}
    (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hal1 : b1.toNat % 8 = 0)
    (halA : addr.toNat % 8 = 0)
    (hdisj : DisjointRangesPL b1 len1 P1 addr 1) (hi : i < len1) (hp1 : P1 i)
    (hr : m.read64? addr = .ok w) :
    (m.write64 (b1 + UInt64.ofNat (8 * i)) v).read64? addr = .ok w := by
  have hne : addr ≠ b1 + UInt64.ofNat (8 * i) := by
    intro heq; have htn := congrArg UInt64.toNat heq
    rcases hdisj i hi hp1 with h | h <;> omega
  have halA' : addr % 8 = 0 := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod]; exact halA
  unfold Memory.read64? Memory.read? at hr ⊢
  rw [Memory.write64_readable]
  cases hall : Memory.rangeAllowed m.readable addr Width.w64.bytes with
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at hr ⊢
      change (m.write64 (b1 + UInt64.ofNat (8 * i)) v).read64 addr = w
      rw [Memory.read64_write64_ne m _ _ v (addr_aligned8 hal1 (by omega)) halA' hne]
      exact hr
  | false => simp [hall] at hr

theorem read128?_of_memArrayS {m : Memory} {base : Word} {arr : Array UInt64} {P : Nat → Prop}
    (hm : MemArrayS m base arr P) {i : Nat} (hi : i + 2 ≤ arr.size)
    (hp0 : P i) (hp1 : P (i + 1)) :
    m.read128? (base + UInt64.ofNat (8 * i)) =
      .ok (Vec128.ofWords (arr[i]'(by omega)) (arr[i + 1]'(by omega))) := by
  have hno := hm.noWrap
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 16 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off =
        base + UInt64.ofNat (8 * (i + off / 8) + off % 8) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * (i + off / 8) + off % 8 < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [heq]
    by_cases h8 : off < 8
    · have hd : off / 8 = 0 := by omega
      rw [hd, Nat.add_zero]; exact hm.readable i (by omega) hp0 (off % 8) (by omega)
    · have hd : off / 8 = 1 := by omega
      rw [hd]; exact hm.readable (i + 1) (by omega) hp1 (off % 8) (by omega)
  have hnext : base + UInt64.ofNat (8 * i) + 8 = base + UInt64.ofNat (8 * (i + 1)) := by
    rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show 8 * (i + 1) < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold Memory.read128? Memory.read128
  simp only [hallow, ↓reduceIte, hnext, hm.matchesLimbs i (by omega) hp0, hm.matchesLimbs (i + 1) (by omega) hp1]

theorem read512?_of_memArrayS {m : Memory} {base : Word} {arr : Array UInt64} {P : Nat → Prop}
    (hm : MemArrayS m base arr P) {i : Nat} (hi : i + 8 ≤ arr.size)
    (hp : ∀ k < 8, P (i + k)) :
    Avx512.read512? m (base + UInt64.ofNat (8 * i)) =
      .ok (ofLanes64_512 fun k : Fin 8 => arr[i + k.val]'(by omega)) := by
  have hno := hm.noWrap
  have hallow : Memory.rangeAllowed m.readable (base + UInt64.ofNat (8 * i)) 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off =
        base + UInt64.ofNat (8 * (i + off / 8) + off % 8) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * (i + off / 8) + off % 8 < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [heq]
    exact hm.readable (i + off / 8) (by omega) (hp (off / 8) (by omega)) (off % 8) (by omega)
  let arrFull : Array UInt64 := Array.ofFn fun j : Fin arr.size => m.read64 (base + UInt64.ofNat (8 * j.val))
  have hmFull : MemArray { m with readable := fun _ => true } base arrFull :=
    ⟨hm.aligned, by simp [arrFull, hno], fun _ _ => rfl, fun j hj => by
      simp only [arrFull, Array.size_ofFn] at hj; simp only [arrFull, Array.getElem_ofFn]; rfl⟩
  have hb := read512?_of_memArray hmFull (show i + 8 ≤ arrFull.size by simp [arrFull, hi])
  unfold Avx512.read512? at hb ⊢
  have hbt : Memory.rangeAllowed (fun _ => true) (base + UInt64.ofNat (8 * i)) 64 = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun _ _ => rfl)
  simp only [hbt, hallow, ↓reduceIte, Except.ok.injEq] at hb ⊢
  rw [hb]; congr 1; funext k
  simp only [arrFull, Array.getElem_ofFn]
  exact hm.matchesLimbs (i + k.val) (by omega) (hp k.val k.isLt)

theorem write512?_of_writableP {m : Memory} {base : Word} {len i : Nat} {Pw : Nat → Prop} {v : Vec512}
    (hnoWrap : base.toNat + 8 * len < 2 ^ 64) (hw : MemWritableP m base len Pw)
    (hi : i + 8 ≤ len) (hp : ∀ k < 8, Pw (i + k)) :
    Avx512.write512? m (base + UInt64.ofNat (8 * i)) v =
      .ok (Avx512.writeBytes64 m (base + UInt64.ofNat (8 * i)) v) := by
  have hallow : Memory.rangeAllowed m.writable (base + UInt64.ofNat (8 * i)) 64 = true := by
    apply Memory.rangeAllowed_of_forall
    intro off hoff
    have heq : base + UInt64.ofNat (8 * i) + UInt64.ofNat off =
        base + UInt64.ofNat (8 * (i + off / 8) + off % 8) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * (i + off / 8) + off % 8 < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [heq]
    exact hw (i + off / 8) (by omega) (hp (off / 8) (by omega)) (off % 8) (by omega)
  simp only [Avx512.write512?, hallow, ↓reduceIte]

theorem memArrayP_write512 {m : Memory} {base : Word} {arr : Array UInt64} {Pr Pv : Nat → Prop}
    (hm : MemArrayP m base arr Pr Pv) {i : Nat} (hi : i + 8 ≤ arr.size) (v : Vec512) :
    MemArrayP (Avx512.writeBytes64 m (base + UInt64.ofNat (8 * i)) v) base (setArray8 arr i v) Pr Pv := by
  have hno := hm.noWrap
  refine ⟨hm.aligned, by rw [size_setArray8]; exact hno,
    fun j hj hpr off hoff => by rw [size_setArray8] at hj; rw [writeBytes64_readable]; exact hm.readable j hj hpr off hoff,
    fun j hj hpv => ?_⟩
  rw [size_setArray8] at hj
  by_cases hin : i ≤ j ∧ j < i + 8
  · let k : Fin 8 := ⟨j - i, by omega⟩
    have hj_eq : j = i + k.val := by dsimp [k]; omega
    have haddr : base + UInt64.ofNat (8 * j) =
        base + UInt64.ofNat (8 * i) + UInt64.ofNat (8 * k.val) := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * k.val < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, read64_writeBytes64_in]
    have hg := getElem_setArray8_in hi v k
    simpa [hj_eq] using hg.symm
  · have hout : j < i ∨ i + 8 ≤ j := by omega
    rw [getElem_setArray8_out hj hout v, ← hm.matchesLimbs j hj hpv]
    apply Memory.readLittle_congr
    intro off hoff; change off < 8 at hoff
    apply writeBytes64_bytes_out
    intro b heq
    have htn := congrArg UInt64.toNat heq; have hblt : b.val < 64 := b.isLt
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * j + off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * i + b.val < 2 ^ 64 by omega)] at htn
    omega

theorem memArrayP_write512_disjoint {m : Memory} {b1 b2 : Word} {len1 : Nat}
    {arr2 : Array UInt64} {Pr Pv : Nat → Prop}
    (hm2 : MemArrayP m b2 arr2 Pr Pv) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64)
    (hdisj : DisjointRanges b1 len1 b2 arr2.size) {i : Nat} (hi : i + 8 ≤ len1) (v : Vec512) :
    MemArrayP (Avx512.writeBytes64 m (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 Pr Pv := by
  have hno2 := hm2.noWrap
  refine ⟨hm2.aligned, hno2, fun j hj hpr off hoff => by rw [writeBytes64_readable]; exact hm2.readable j hj hpr off hoff,
    fun j hj hpv => ?_⟩
  rw [← hm2.matchesLimbs j hj hpv]
  apply Memory.readLittle_congr
  intro off hoff; change off < 8 at hoff
  apply writeBytes64_bytes_out
  intro b heq
  have htn := congrArg UInt64.toNat heq; have hblt : b.val < 64 := b.isLt
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j + off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i + b.val < 2 ^ 64 by omega)] at htn
  rcases hdisj with h | h <;> omega

theorem memArray_write512_disjointPL {m : Memory} {b1 b2 : Word} {len1 : Nat} {P1 : Nat → Prop}
    {arr2 : Array UInt64} (hm2 : MemArray m b2 arr2) (hno1 : b1.toNat + 8 * len1 < 2 ^ 64)
    (hdisj : DisjointRangesPL b1 len1 P1 b2 arr2.size) {i : Nat} (hi : i + 8 ≤ len1)
    (hp1 : ∀ k < 8, P1 (i + k)) (v : Vec512) :
    MemArray (Avx512.writeBytes64 m (b1 + UInt64.ofNat (8 * i)) v) b2 arr2 := by
  have hno2 := hm2.noWrap
  refine ⟨hm2.aligned, hno2, by rw [writeBytes64_readable]; exact hm2.readable, fun j hj => ?_⟩
  rw [← hm2.matchesLimbs j hj]
  apply Memory.readLittle_congr
  intro off hoff; change off < 8 at hoff
  apply writeBytes64_bytes_out
  intro b heq
  have htn := congrArg UInt64.toNat heq; have hblt : b.val < 64 := b.isLt
  have hk : b.val / 8 < 8 := by omega
  have hlimb : (b1 + UInt64.ofNat (8 * (i + b.val / 8))).toNat = b1.toNat + 8 * (i + b.val / 8) := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * (i + b.val / 8) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat + 8 * j + off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b1.toNat + 8 * i + b.val < 2 ^ 64 by omega)] at htn
  have hd := hdisj (i + b.val / 8) (by omega) (hp1 (b.val / 8) hk)
  rw [hlimb] at hd
  rcases hd with h | h <;> omega

theorem read64?_writeBytes64_disjointPL {m : Memory} {b1 addr : Word} {len1 i : Nat} {P1 : Nat → Prop}
    {v : Vec512} {w : UInt64}
    (hno1 : b1.toNat + 8 * len1 < 2 ^ 64) (hnoA : addr.toNat + 8 ≤ 2 ^ 64)
    (hdisj : DisjointRangesPL b1 len1 P1 addr 1) (hi : i + 8 ≤ len1) (hp1 : ∀ k < 8, P1 (i + k))
    (hr : m.read64? addr = .ok w) :
    (Avx512.writeBytes64 m (b1 + UInt64.ofNat (8 * i)) v).read64? addr = .ok w := by
  unfold Memory.read64? Memory.read? at hr ⊢
  rw [writeBytes64_readable]
  cases hall : Memory.rangeAllowed m.readable addr Width.w64.bytes with
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at hr ⊢
      rw [← hr]
      apply Memory.readLittle_congr
      intro off hoff; change off < 8 at hoff
      apply writeBytes64_bytes_out
      intro b heq
      have htn := congrArg UInt64.toNat heq; have hblt : b.val < 64 := b.isLt
      have hk : b.val / 8 < 8 := by omega
      have hlimb : (b1 + UInt64.ofNat (8 * (i + b.val / 8))).toNat = b1.toNat + 8 * (i + b.val / 8) := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * (i + b.val / 8) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b1.toNat + 8 * i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b1.toNat + 8 * i + b.val < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show addr.toNat + off < 2 ^ 64 by omega)] at htn
      have hd := hdisj (i + b.val / 8) (by omega) (hp1 (b.val / 8) hk)
      rw [hlimb] at hd
      rcases hd with h | h <;> omega
  | false => simp [hall] at hr

/-! ### Control-Transfer Stepping Helpers -/

theorem offset_of_rip_eq {textBase : Word} {off : Nat} (hoff : off < 2 ^ 64) :
    (textBase + UInt64.ofNat off - textBase).toNat = off := by
  have hsub : textBase + UInt64.ofNat off - textBase = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hoff]
    have hb := UInt64.toNat_lt textBase
    change (2 ^ 64 - textBase.toNat + (textBase.toNat + off) % 2 ^ 64) % 2 ^ 64 = off
    by_cases h1 : textBase.toNat + off < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h1]
      have : 2 ^ 64 - textBase.toNat + (textBase.toNat + off) = off + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hoff]
    · have h2 : (textBase.toNat + off) % 2 ^ 64 = textBase.toNat + off - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have : 2 ^ 64 - textBase.toNat + (textBase.toNat + off - 2 ^ 64) = off := by omega
      rw [this, Nat.mod_eq_of_lt hoff]
  rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hoff]

/-- Single-step lemma for any valid scalar instruction at offset `pre.length` in `ByteEval.step`. -/
theorem byteStep_at (pre suf : List UInt8) {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true)
    (textBase : Word) (st : ByteEval.State)
    (hrip : st.rip = textBase + UInt64.ofNat pre.length)
    (hpreLt : pre.length < 2 ^ 64) :
    ByteEval.step ⟨(pre ++ Encode.encodeList o args ++ suf).toArray⟩ textBase st =
      ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ st := by
  unfold ByteEval.step
  dsimp only
  rw [hrip, offset_of_rip_eq hpreLt, decodeAt_scalar_prefix pre suf hrow hok]

/-- Single-step lemma for any valid `FlatInstr` at offset `pre.length` in `mixedStep`. -/
theorem mixedStep_at (pre suf : List UInt8) (ins : FlatInstr) (hv : ins.valid = true)
    (textBase : Word) (st : Avx512State)
    (hrip : st.rip = textBase + UInt64.ofNat pre.length)
    (hpreLt : pre.length < 2 ^ 64) :
    mixedStep ⟨(pre ++ ins.encode ++ suf).toArray⟩ textBase st =
      execFlat ins ins.encode.length st := by
  unfold mixedStep
  dsimp only
  rw [hrip, offset_of_rip_eq hpreLt, decodeMixedAt_prefix pre suf ins hv]

/-! ## 6. Multi-Symbol ELF64 `.o` Bundler (`bundleToElf`) -/

/-- Pad a `ByteArray` to a 16-byte boundary using x86 `nop` (`0x90`). -/
def padText16 (bs : ByteArray) : ByteArray :=
  let target := ELF.alignUp16 bs.size
  bs ++ ByteArray.mk (Array.replicate (target - bs.size) 0x90)

/-- Bundle multiple self-contained zero-relocation kernel byte arrays into a single
relocatable ELF64 `.o` exporting every `(symbol, bytes)` pair at a 16-byte-aligned offset. -/
def bundleToElf (kernels : List (String × ByteArray)) (provenance : ELF.Provenance) :
    Except ELF.Error ByteArray :=
  match kernels with
  | [] => .error .invalidExportName
  | (firstName, firstBytes) :: rest =>
      let initText := padText16 firstBytes
      let (text, offsets, exports) := rest.foldl
        (fun (acc : ByteArray × Array Nat × List (String × BlockId)) (sym, bs) =>
          let (curText, curOffs, curExps) := acc
          let blkId : BlockId := UInt32.ofNat curOffs.size
          let off := curText.size
          (curText ++ padText16 bs, curOffs.push off, curExps ++ [(sym, blkId)]))
        (initText, #[0], [])
      ELF.write {
        encoded := { text, blockOffsets := offsets, relocations := #[] }
        entryBlock := 0
        exportName := firstName
        exports
        provenance
      }

/-! ## 7. Permission-Monotonicity, Frame Preservation & `mixedRun` → `ByteEval.run` Bridge -/

private theorem rangeAllowed_mem {p : Word → Bool} {addr : Word} :
    ∀ {n i : Nat}, Memory.rangeAllowed p addr n = true → i < n → p (addr + UInt64.ofNat i) = true
  | 0, _, _, hi => by omega
  | n + 1, i, h, hi => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      by_cases heq : i = n
      · subst heq; exact h.2
      · exact rangeAllowed_mem h.1 (by omega)

private theorem rangeAllowed_mono {p1 p2 : Word → Bool}
    (hsub : ∀ a, p1 a = true → p2 a = true) {addr : Word} {n : Nat}
    (h : Memory.rangeAllowed p1 addr n = true) : Memory.rangeAllowed p2 addr n = true := by
  apply Memory.rangeAllowed_of_forall
  intro i hi
  exact hsub _ (rangeAllowed_mem h hi)

private theorem rangeAllowed_false_ne {p : Word → Bool} {addr a : Word} {n : Nat}
    (h : Memory.rangeAllowed p addr n = true) (hf : p a = false) :
    ∀ i < n, a ≠ addr + UInt64.ofNat i := by
  intro i hi heq
  have ht := rangeAllowed_mem h hi
  rw [← heq, hf] at ht
  cases ht

private theorem writeLittle_readable (m : Memory) (addr v : Word) :
    ∀ n, (m.writeLittle addr v n).readable = m.readable
  | 0 => rfl
  | n + 1 => by unfold Memory.writeLittle Memory.writeByte; exact writeLittle_readable m addr v n

private theorem writeLittle_writable (m : Memory) (addr v : Word) :
    ∀ n, (m.writeLittle addr v n).writable = m.writable
  | 0 => rfl
  | n + 1 => by unfold Memory.writeLittle Memory.writeByte; exact writeLittle_writable m addr v n

private theorem writeLittle_bytes_congr {m1 m2 : Memory} (hb : m1.bytes = m2.bytes) (addr v : Word) :
    ∀ n, (m1.writeLittle addr v n).bytes = (m2.writeLittle addr v n).bytes
  | 0 => hb
  | n + 1 => by
      funext a
      simp only [Memory.writeLittle, Memory.writeByte]
      split
      · rfl
      · exact congrFun (writeLittle_bytes_congr hb addr v n) a

private theorem readLittle_congr_mem {m1 m2 : Memory} (hb : m1.bytes = m2.bytes) (addr : Word) :
    ∀ n, m1.readLittle addr n = m2.readLittle addr n
  | 0 => rfl
  | n + 1 => by simp [Memory.readLittle, hb, readLittle_congr_mem hb addr n]

private theorem write?_perms {m m' : Memory} {w : Width} {addr v : Word}
    (h : m.write? w addr v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) := by
  unfold Memory.write? at h
  split at h
  · rename_i hall
    cases h
    refine ⟨writeLittle_readable m addr v w.bytes, writeLittle_writable m addr v w.bytes, fun a ha => ?_⟩
    exact Memory.writeLittle_bytes_outside m addr v a w.bytes (rangeAllowed_false_ne hall ha)
  · cases h

private theorem write128?_perms {m m' : Memory} {addr : Word} {v : Vec128}
    (h : m.write128? addr v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) := by
  unfold Memory.write128? at h
  split at h
  · rename_i hall
    cases h
    refine ⟨by unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_readable, writeLittle_readable],
      by unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_writable, writeLittle_writable], fun a ha => ?_⟩
    have hne := rangeAllowed_false_ne hall ha
    unfold Memory.write128 Memory.write64 Memory.write
    have h1 := Memory.writeLittle_bytes_outside (m.writeLittle addr v.lo 8) (addr + 8) v.hi a 8 (fun i hi => by
      have h16 := hne (8 + i) (by omega)
      rw [show addr + 8 + UInt64.ofNat i = addr + UInt64.ofNat (8 + i) by
        rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat']]
      exact h16)
    have h2 := Memory.writeLittle_bytes_outside m addr v.lo a 8 (fun i hi => hne i (by omega))
    exact h1.trans h2
  · cases h

private theorem write512?_perms {m m' : Memory} {addr : Word} {v : Vec512}
    (h : Avx512.write512? m addr v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) := by
  unfold Avx512.write512? at h
  split at h
  · rename_i hall
    cases h
    refine ⟨writeBytes64_readable m addr v, writeBytes64_writable m addr v, fun a ha => ?_⟩
    exact writeBytes64_bytes_out m addr v a (fun b heq => rangeAllowed_false_ne hall ha b.val b.isLt heq)
  · cases h

private theorem arg_store_perms {before core after : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v core = .ok after) :
    after.memory.readable = core.memory.readable ∧ after.memory.writable = core.memory.writable ∧
    (∀ a, core.memory.writable a = false → after.memory.bytes a = core.memory.bytes a) := by
  cases arg with
  | reg _ => cases h; cases w <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | xmm _ => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | imm _ => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | mem addr =>
      simp only [Arg.store, bind, Except.bind, pure, Except.pure] at h
      cases hw : core.memory.write? w (addr.eval before) v with
      | error _ => rw [hw] at h; cases h
      | ok m' => rw [hw] at h; cases h; exact write?_perms hw

private theorem arg_storeVec_perms {before core after : Core} {slot : Slot} {v : RegVal} {arg : Arg}
    (h : arg.storeVec before slot v core = .ok after) :
    after.memory.readable = core.memory.readable ∧ after.memory.writable = core.memory.writable ∧
    (∀ a, core.memory.writable a = false → after.memory.bytes a = core.memory.bytes a) := by
  cases arg with
  | reg _ => cases h; cases slot.width <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | xmm _ => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | imm _ => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | mem addr =>
      simp only [Arg.storeVec] at h
      cases hv : slot.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      · cases hw : core.memory.write? slot.width (addr.eval before) v.asWord with
        | error _ => rw [hw] at h; cases h
        | ok m' => rw [hw] at h; cases h; exact write?_perms hw
      · cases hw : core.memory.write128? (addr.eval before) v.asVec with
        | error _ => rw [hw] at h; cases h
        | ok m' => rw [hw] at h; cases h; exact write128?_perms hw

private theorem writeSlots_perms (before : Core) (slots : List Slot) (args : List Arg) (res : List Word) :
    ∀ {core after : Core}, writeSlots before core slots args res = .ok after →
      after.memory.readable = core.memory.readable ∧ after.memory.writable = core.memory.writable ∧
      (∀ a, core.memory.writable a = false → after.memory.bytes a = core.memory.bytes a) := by
  induction slots generalizing args res with
  | nil => intro c a h; cases args <;> (cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩)
  | cons s ss ih =>
      intro c a h
      cases args with
      | nil => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
      | cons arg rest =>
          unfold writeSlots at h
          cases hr : s.role <;> rw [hr] at h
          case read | address => exact ih rest res h
          all_goals
            cases hs : arg.store before s.width (res.headD 0) c with
            | error _ => rw [hs] at h; cases h
            | ok mid =>
                rw [hs] at h
                obtain ⟨h1r, h1w, h1b⟩ := arg_store_perms hs
                obtain ⟨h2r, h2w, h2b⟩ := ih rest res.tail h
                exact ⟨h2r.trans h1r, h2w.trans h1w, fun x hx => (h2b x (by rw [h1w]; exact hx)).trans (h1b x hx)⟩

private theorem writeVecSlots_perms (before : Core) (slots : List Slot) (args : List Arg) (res : List RegVal) :
    ∀ {core after : Core}, writeVecSlots before core slots args res = .ok after →
      after.memory.readable = core.memory.readable ∧ after.memory.writable = core.memory.writable ∧
      (∀ a, core.memory.writable a = false → after.memory.bytes a = core.memory.bytes a) := by
  induction slots generalizing args res with
  | nil => intro c a h; cases args <;> (cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩)
  | cons s ss ih =>
      intro c a h
      cases args with
      | nil => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
      | cons arg rest =>
          unfold writeVecSlots at h
          cases hr : s.role <;> rw [hr] at h
          case read | address => exact ih rest res h
          all_goals
            cases hs : arg.storeVec before s (res.headD (.vec 0)) c with
            | error _ => rw [hs] at h; cases h
            | ok mid =>
                rw [hs] at h
                obtain ⟨h1r, h1w, h1b⟩ := arg_storeVec_perms hs
                obtain ⟨h2r, h2w, h2b⟩ := ih rest res.tail h
                exact ⟨h2r.trans h1r, h2w.trans h1w, fun x hx => (h2b x (by rw [h1w]; exact hx)).trans (h1b x hx)⟩

private theorem writeImplicits_mem (core : Core) (imps : List Implicit) (res : List Word) :
    (writeImplicits core imps res).memory = core.memory := by
  induction imps generalizing core res with
  | nil => rfl
  | cons imp rest ih =>
      simp only [writeImplicits]
      split
      · rw [ih]; cases imp.width <;> rfl
      · exact ih core res

private theorem stage_perms {o : Op} {core after : Core} {out : SemOut}
    (h : o.stage core out = .ok after) :
    after.memory.readable = core.memory.readable ∧ after.memory.writable = core.memory.writable ∧
    (∀ a, core.memory.writable a = false → after.memory.bytes a = core.memory.bytes a) := by
  unfold Op.stage at h
  cases hs : (desc o).stack <;> rw [hs] at h
  · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [bind, Except.bind, pure, Except.pure] at h
    cases hw : core.memory.write64? (core.readReg .rsp - 8) (out.results.headD 0) with
    | error _ => rw [hw] at h; cases h
    | ok m' => rw [hw] at h; cases h; exact write?_perms hw
  · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem op_exec_perms {o : Op} {args : List Arg} {core core' : Core} {fl fl' : ByteEval.Flags}
    (h : o.exec args core fl = .ok (core', fl')) :
    core'.memory.readable = core.memory.readable ∧ core'.memory.writable = core.memory.writable ∧
    (∀ a, core.memory.writable a = false → core'.memory.bytes a = core.memory.bytes a) := by
  unfold Op.exec at h
  cases hrun : o.run args core (fl.restrict (desc o).flagsIn) with
  | error _ => simp [hrun, bind, Except.bind] at h
  | ok res =>
      obtain ⟨c', out⟩ := res
      simp only [hrun, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      unfold Op.run at hrun
      cases hv : (desc o).vecSem with
      | some f =>
          simp only [hv] at hrun
          cases hvs : readVecSlots core (desc o).slots args with
          | error _ => simp [hvs, bind, Except.bind, Except.mapError] at hrun
          | ok vs =>
              simp only [hvs, bind, Except.bind, Except.mapError] at hrun
              cases hw : writeVecSlots core core (desc o).slots args (f vs) with
              | error _ => simp [hw] at hrun
              | ok c1 =>
                  simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
                  obtain ⟨rfl, _⟩ := hrun
                  exact writeVecSlots_perms core (desc o).slots args (f vs) hw
      | none =>
          simp only [hv] at hrun
          cases hin : o.inputs args core with
          | error _ => simp [hin, bind, Except.bind, Except.mapError] at hrun
          | ok ins =>
              simp only [hin, bind, Except.bind, Except.mapError] at hrun
              cases hsem : (desc o).sem ⟨ins, fl.restrict (desc o).flagsIn⟩ with
              | error _ => simp [hsem] at hrun
              | ok out' =>
                  simp only [hsem] at hrun
                  cases hst : o.stage core out' with
                  | error _ => simp [hst] at hrun
                  | ok c1 =>
                      simp only [hst] at hrun
                      cases hws : writeSlots core c1 (desc o).slots args out'.results with
                      | error _ => simp [hws] at hrun
                      | ok c2 =>
                          simp only [hws, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
                          obtain ⟨rfl, _⟩ := hrun
                          obtain ⟨h1r, h1w, h1b⟩ := stage_perms hst
                          obtain ⟨h2r, h2w, h2b⟩ := writeSlots_perms core (desc o).slots args out'.results hws
                          rw [writeImplicits_mem]
                          exact ⟨h2r.trans h1r, h2w.trans h1w, fun x hx => (h2b x (by rw [h1w]; exact hx)).trans (h1b x hx)⟩

theorem executeAvx512_perms {d : ByteEval.DecodedAvx512} {st st' : ByteEval.State}
    (h : ByteEval.executeAvx512 d st = .ok st') :
    st'.core.memory.readable = st.core.memory.readable ∧
    st'.core.memory.writable = st.core.memory.writable ∧
    (∀ a, st.core.memory.writable a = false → st'.core.memory.bytes a = st.core.memory.bytes a) := by
  cases d with
  | core instr len =>
      unfold ByteEval.executeAvx512 at h
      dsimp only at h
      cases hax : Avx512State.execInstr instr ⟨st.core, ByteEval.zmmOfCore st.core.zmms, st.rip, st.flags⟩ with
      | error e => rw [hax] at h; cases e <;> cases h
      | ok res =>
          rw [hax] at h; cases h
          cases instr with
          | vmovdqu64Store addr src =>
              simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hw : Avx512.write512? st.core.memory (addr.eval st.core) _ with
              | error _ => rw [hw] at hax; cases hax
              | ok m' => rw [hw] at hax; cases hax; exact write512?_perms hw
          | vmovdqa64Store addr src =>
              simp only [Avx512State.execInstr] at hax
              split at hax
              · cases hax
              · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hax
                cases hw : Avx512.write512? st.core.memory (addr.eval st.core) _ with
                | error _ => rw [hw] at hax; cases hax
                | ok m' => rw [hw] at hax; cases hax; exact write512?_perms hw
          | vmovdqu64Load _ addr =>
              simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hr : Avx512.read512? st.core.memory (addr.eval st.core) with
              | error _ => rw [hr] at hax; cases hax
              | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | vmovdqa64Load _ addr =>
              simp only [Avx512State.execInstr] at hax
              split at hax
              · cases hax
              · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hax
                cases hr : Avx512.read512? st.core.memory (addr.eval st.core) with
                | error _ => rw [hr] at hax; cases hax
                | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | vpbroadcastqMem _ addr =>
              simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hr : Avx512.read64U? st.core.memory (addr.eval st.core) with
              | error _ => rw [hr] at hax; cases hax
              | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | vpbroadcastdMem _ addr =>
              simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hr : Avx2.read32U? st.core.memory (addr.eval st.core) with
              | error _ => rw [hr] at hax; cases hax
              | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | vpbroadcastbMem _ addr =>
              simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hr : Avx2.read8U? st.core.memory (addr.eval st.core) with
              | error _ => rw [hr] at hax; cases hax
              | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | vzeroupper =>
              cases hax; exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | _ =>
              cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | ext instr len =>
      unfold ByteEval.executeAvx512 at h
      dsimp only at h
      cases hax : execExtInstr instr ⟨st.core, ByteEval.zmmOfCore st.core.zmms, st.rip, st.flags⟩ with
      | error e => rw [hax] at h; cases e <;> cases h
      | ok res =>
          rw [hax] at h; cases h
          cases instr with
          | vinserti64x2Mem _ _ addr _ =>
              simp only [execExtInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at hax
              cases hr : st.core.memory.read128? (addr.eval st.core) with
              | error _ => rw [hr] at hax; cases hax
              | ok _ => rw [hr] at hax; cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
          | _ =>
              cases hax; simp [Avx512State.setZmm]; split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem execute_perms {o : Op} {args : List Arg} {len : Nat} {st st' : ByteEval.State}
    (h : ByteEval.execute ⟨.op o args, len⟩ st = .ok st') :
    st'.core.memory.readable = st.core.memory.readable ∧
    st'.core.memory.writable = st.core.memory.writable ∧
    (∀ a, st.core.memory.writable a = false → st'.core.memory.bytes a = st.core.memory.bytes a) := by
  unfold ByteEval.execute at h
  dsimp only at h
  generalize hx : o.mn = mn at h
  cases mn with
  | call =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
                  cases hw : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.rip + UInt64.ofNat len) with
                  | error _ => rw [hw] at h; cases h
                  | ok m' => rw [hw] at h; cases h; exact write?_perms hw
              | cons _ _ =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
                  cases hex : o.exec _ st.core st.flags with
                  | error _ => rw [hex] at h; cases h
                  | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
          | _ =>
              simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
              cases hex : o.exec _ st.core st.flags with
              | error _ => rw [hex] at h; cases h
              | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
      | nil =>
          simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hex : o.exec _ st.core st.flags with
          | error _ => rw [hex] at h; cases h
          | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
  | jmp =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil => cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
              | cons _ _ =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
                  cases hex : o.exec _ st.core st.flags with
                  | error _ => rw [hex] at h; cases h
                  | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
          | _ =>
              simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
              cases hex : o.exec _ st.core st.flags with
              | error _ => rw [hex] at h; cases h
              | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
      | nil =>
          simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hex : o.exec _ st.core st.flags with
          | error _ => rw [hex] at h; cases h
          | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
  | jcc _ =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
                  cases hs : (desc o).sem ⟨[d], st.flags.restrict (desc o).flagsIn⟩ with
                  | error _ => rw [hs] at h; cases h
                  | ok _ => rw [hs] at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
              | cons _ _ =>
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
                  cases hex : o.exec _ st.core st.flags with
                  | error _ => rw [hex] at h; cases h
                  | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
          | _ =>
              simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
              cases hex : o.exec _ st.core st.flags with
              | error _ => rw [hex] at h; cases h
              | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
      | nil =>
          simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hex : o.exec _ st.core st.flags with
          | error _ => rw [hex] at h; cases h
          | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
  | ret =>
      cases args with
      | nil =>
          simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : st.core.memory.read64? (st.core.readReg .rsp) with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
      | cons _ _ =>
          simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hex : o.exec _ st.core st.flags with
          | error _ => rw [hex] at h; cases h
          | ok res => rw [hex] at h; cases h; exact op_exec_perms hex
  | _ =>
      simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hex : o.exec args st.core st.flags with
      | error _ => rw [hex] at h; cases h
      | ok res => rw [hex] at h; cases h; exact op_exec_perms hex

/-- Every successful `ByteEval.step` preserves `readable`/`writable` permissions and never
mutates any byte whose `writable` permission is `false`. -/
theorem byteStep_perms {text : ByteArray} {textBase : Word} {st st' : ByteEval.State}
    (h : ByteEval.step text textBase st = .ok st') :
    st'.core.memory.readable = st.core.memory.readable ∧
    st'.core.memory.writable = st.core.memory.writable ∧
    (∀ a, st.core.memory.writable a = false → st'.core.memory.bytes a = st.core.memory.bytes a) := by
  unfold ByteEval.step at h
  dsimp only at h
  cases hd : Decode.decodeAt text (st.rip - textBase).toNat with
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (st.rip - textBase).toNat with
      | none => rw [h512] at h; cases h
      | some d512 => rw [h512] at h; exact executeAvx512_perms h
  | some d =>
      rw [hd] at h
      cases d with
      | mk op len =>
          cases op with
          | op o args => exact execute_perms h

/-- Every successful `ByteEval.run` preserves `readable`/`writable` permissions and never
mutates any byte whose `writable` permission is `false`. -/
theorem byteRun_perms {text : ByteArray} {textBase : Word} :
    ∀ {fuel : Nat} {st st' : ByteEval.State},
      ByteEval.run text textBase fuel st = .ok st' →
      st'.core.memory.readable = st.core.memory.readable ∧
      st'.core.memory.writable = st.core.memory.writable ∧
      (∀ a, st.core.memory.writable a = false → st'.core.memory.bytes a = st.core.memory.bytes a)
  | 0, _, _, h => by simp [ByteEval.run] at h; subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | fuel + 1, st, st', h => by
      unfold ByteEval.run at h
      cases hs : ByteEval.step text textBase st with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp only [hs, bind, Except.bind] at h
          obtain ⟨h1r, h1w, h1b⟩ := byteStep_perms hs
          obtain ⟨h2r, h2w, h2b⟩ := byteRun_perms h
          exact ⟨h2r.trans h1r, h2w.trans h1w, fun a ha => (h2b a (by rw [h1w]; exact ha)).trans (h1b a ha)⟩

/-- Convert unified `ByteEval.State` (with `core.zmms`) into `Avx512State`. -/
def toAvx512State (st : ByteEval.State) : Avx512State :=
  { core := st.core, zmms := ByteEval.zmmOfCore st.core.zmms, rip := st.rip, flags := st.flags }

/-- Convert `Avx512State` back into unified `ByteEval.State`. -/
def ofAvx512State (st : Avx512State) : ByteEval.State :=
  { core := { st.core with zmms := ByteEval.coreOfZmm st.zmms }, rip := st.rip, flags := st.flags }

theorem toAvx512State_ofAvx512State (st : Avx512State) :
    toAvx512State (ofAvx512State st) =
      { st with core := { st.core with zmms := ByteEval.coreOfZmm st.zmms } } := by
  simp [toAvx512State, ofAvx512State, ByteEval.zmmOfCore_coreOfZmm]

private theorem ba_toList_loop (bs : ByteArray) :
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
      rw [ite_eq_left hi, ba_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem ba_extract_toList_eq_drop (bs : ByteArray) {off : Nat} (hle : off ≤ bs.size) :
    (bs.extract off bs.size).toList = bs.data.toList.drop off := by
  have htoList : (bs.extract off bs.size).toList = (bs.extract off bs.size).data.toList := by
    unfold ByteArray.toList; rw [ba_toList_loop _ _ 0 [] rfl]; simp
  rw [htoList]
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hlen1 : (bs.extract off bs.size).data.size = bs.size - off := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty, Array.size_extract]
    have hsz : bs.data.size = bs.size := rfl; omega
  have hlen2 : (bs.data.toList.drop off).length = bs.size - off := by
    simp only [List.length_drop, Array.length_toList]; rfl
  apply List.ext_getElem (by rw [Array.length_toList, hlen1, hlen2])
  intro i h1 h2
  simp only [Array.getElem_toList, List.getElem_drop]
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
    Array.extract_empty, Array.empty_append, Array.append_empty, Array.getElem_extract]

private theorem readSlots_with_zmms (c : Core) (z : ZMMRegisters) (slots : List Slot) (args : List Arg) :
    readSlots { c with zmms := z } slots args = readSlots c slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons s ss ih =>
      cases args with
      | nil => rfl
      | cons a rest =>
          unfold readSlots
          cases s.role <;> simp [Arg.load, Arg.address, MemAddr.eval, Core.readReg, ih]

private theorem readVecSlots_with_zmms (c : Core) (z : ZMMRegisters) (slots : List Slot) (args : List Arg) :
    readVecSlots { c with zmms := z } slots args = readVecSlots c slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons s ss ih =>
      cases args with
      | nil => rfl
      | cons a rest =>
          unfold readVecSlots
          cases s.role <;> simp [Arg.loadVec, Arg.address, MemAddr.eval, Core.readReg, Core.readXmm, ih]

private theorem arg_store_with_zmms (b c : Core) (zb zc : ZMMRegisters) (w : Width) (v : Word) (a : Arg) :
    a.store { b with zmms := zb } w v { c with zmms := zc } =
      (a.store b w v c).map fun r => { r with zmms := zc } := by
  cases a with
  | reg r => cases w <;> rfl
  | xmm x => rfl
  | imm _ => rfl
  | mem addr =>
      simp only [Arg.store, MemAddr.eval, Core.readReg, bind, Except.bind, pure, Except.pure, Except.map]
      cases c.memory.write? w _ v <;> rfl

private theorem arg_storeVec_with_zmms (b c : Core) (zb zc : ZMMRegisters) (s : Slot) (v : RegVal) (a : Arg) :
    a.storeVec { b with zmms := zb } s v { c with zmms := zc } =
      (a.storeVec b s v c).map fun r => { r with zmms := zc } := by
  cases a with
  | reg r =>
      simp only [Arg.storeVec, Except.map]
      cases s.width <;> rfl
  | xmm x => rfl
  | imm _ => rfl
  | mem addr =>
      simp only [Arg.storeVec, MemAddr.eval, Core.readReg]
      cases s.vec with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
          cases c.memory.write? s.width _ v.asWord <;> rfl
      | true =>
          simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, Except.map]
          cases c.memory.write128? _ v.asVec <;> rfl

private theorem writeSlots_with_zmms (b : Core) (zb zc : ZMMRegisters) (slots : List Slot) (args : List Arg) (res : List Word) :
    ∀ (c : Core), writeSlots { b with zmms := zb } { c with zmms := zc } slots args res =
      (writeSlots b c slots args res).map fun r => { r with zmms := zc } := by
  induction slots generalizing args res with
  | nil => intro c; cases args <;> rfl
  | cons s ss ih =>
      intro c
      cases args with
      | nil => rfl
      | cons a rest =>
          unfold writeSlots
          cases s.role
          case read | address => exact ih rest res c
          all_goals
            rw [arg_store_with_zmms]
            cases a.store b s.width (res.headD 0) c with
            | error _ => rfl
            | ok mid => exact ih rest res.tail mid

private theorem writeVecSlots_with_zmms (b : Core) (zb zc : ZMMRegisters) (slots : List Slot) (args : List Arg) (res : List RegVal) :
    ∀ (c : Core), writeVecSlots { b with zmms := zb } { c with zmms := zc } slots args res =
      (writeVecSlots b c slots args res).map fun r => { r with zmms := zc } := by
  induction slots generalizing args res with
  | nil => intro c; cases args <;> rfl
  | cons s ss ih =>
      intro c
      cases args with
      | nil => rfl
      | cons a rest =>
          unfold writeVecSlots
          cases s.role
          case read | address => exact ih rest res c
          all_goals
            rw [arg_storeVec_with_zmms]
            cases a.storeVec b s (res.headD (.vec 0)) c with
            | error _ => rfl
            | ok mid => exact ih rest res.tail mid

private theorem writeImplicits_with_zmms (z : ZMMRegisters) (imps : List Implicit) (res : List Word) :
    ∀ (c : Core), writeImplicits { c with zmms := z } imps res =
      { writeImplicits c imps res with zmms := z } := by
  induction imps generalizing res with
  | nil => intro _; rfl
  | cons imp rest ih =>
      intro c
      simp only [writeImplicits]
      split
      · have hw : ({ c with zmms := z } : Core).writeReg imp.width imp.reg (res.headD 0) =
            { c.writeReg imp.width imp.reg (res.headD 0) with zmms := z } := by
          cases imp.width <;> rfl
        rw [hw]; exact ih res.tail _
      · exact ih res c

private theorem op_exec_with_zmms (o : Op) (args : List Arg) (c : Core) (fl : ByteEval.Flags) (z : ZMMRegisters) :
    o.exec args { c with zmms := z } fl =
      (o.exec args c fl).map fun p => ({ p.1 with zmms := z }, p.2) := by
  unfold Op.exec Op.run
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [readVecSlots_with_zmms]
      cases readVecSlots c (desc o).slots args with
      | error _ => rfl
      | ok vs =>
          simp only [bind, Except.bind, Except.mapError, writeVecSlots_with_zmms]
          cases writeVecSlots c c (desc o).slots args (f vs) <;> rfl
  | none =>
      have hin : o.inputs args { c with zmms := z } = o.inputs args c := by
        unfold Op.inputs
        simp only [readSlots_with_zmms]
        cases readSlots c (desc o).slots args with
        | error _ => rfl
        | ok ss =>
            have hi : readImplicits { c with zmms := z } (desc o).implicit = readImplicits c (desc o).implicit := by
              unfold readImplicits; rfl
            simp only [bind, Except.bind, pure, Except.pure, hi]
            cases (desc o).stack <;> rfl
      simp only [hin]
      cases o.inputs args c with
      | error _ => rfl
      | ok ins =>
          simp only [bind, Except.bind, Except.mapError]
          cases (desc o).sem ⟨ins, fl.restrict (desc o).flagsIn⟩ with
          | error _ => rfl
          | ok out =>
              have hst : o.stage { c with zmms := z } out = (o.stage c out).map fun r => { r with zmms := z } := by
                unfold Op.stage
                cases (desc o).stack with
                | none => rfl
                | push =>
                    simp only [Core.readReg, bind, Except.bind, pure, Except.pure, Except.map]
                    cases c.memory.write64? _ _ <;> rfl
                | pop => rfl
              simp only [hst]
              cases o.stage c out with
              | error _ => rfl
              | ok c1 =>
                  simp only [Except.map, writeSlots_with_zmms]
                  cases writeSlots c c1 (desc o).slots args out.results with
                  | error _ => rfl
                  | ok c2 =>
                      simp only [pure, Except.pure, writeImplicits_with_zmms]

private theorem execute_with_zmms (d : Decode.Decoded) (st : ByteEval.State) (z : ZMMRegisters) :
    ByteEval.execute d { st with core := { st.core with zmms := z } } =
      (ByteEval.execute d st).map fun r => { r with core := { r.core with zmms := z } } := by
  cases d with
  | mk op len =>
      cases op with
      | op o args =>
          unfold ByteEval.execute
          dsimp only
          split
          · simp only [Core.readReg, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
            cases st.core.memory.write64? _ _ <;> rfl
          · rfl
          · simp only [bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
            cases (desc o).sem ⟨_, st.flags.restrict (desc o).flagsIn⟩ <;> rfl
          · simp only [Core.readReg, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
            cases st.core.memory.read64? _ <;> rfl
          · simp only [op_exec_with_zmms, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
            cases o.exec _ st.core st.flags <;> rfl

private theorem execInstr_flags {i : Avx512Instr} {s s' : Avx512State}
    (h : Avx512State.execInstr i s = .ok s') : s'.flags = s.flags := by
  have hsf : ∀ r v, (s.setZmm r v).flags = s.flags := fun _ _ => rfl
  cases i with
  | vmovdqu64Store addr src =>
      simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hw : Avx512.write512? s.core.memory (addr.eval s.core) _ with
      | error _ => rw [hw] at h; cases h
      | ok _ => rw [hw] at h; cases h; rfl
  | vmovdqa64Store addr src =>
      simp only [Avx512State.execInstr] at h
      split at h
      · cases h
      · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
        cases hw : Avx512.write512? s.core.memory (addr.eval s.core) _ with
        | error _ => rw [hw] at h; cases h
        | ok _ => rw [hw] at h; cases h; rfl
  | vmovdqu64Load _ addr =>
      simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : Avx512.read512? s.core.memory (addr.eval s.core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | vmovdqa64Load _ addr =>
      simp only [Avx512State.execInstr] at h
      split at h
      · cases h
      · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
        cases hr : Avx512.read512? s.core.memory (addr.eval s.core) with
        | error _ => rw [hr] at h; cases h
        | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | vpbroadcastqMem _ addr =>
      simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : Avx512.read64U? s.core.memory (addr.eval s.core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | vpbroadcastdMem _ addr =>
      simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : Avx2.read32U? s.core.memory (addr.eval s.core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | vpbroadcastbMem _ addr =>
      simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : Avx2.read8U? s.core.memory (addr.eval s.core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | vzeroupper => cases h; rfl
  | _ => cases h; exact hsf _ _

private theorem execExtInstr_flags {i : Avx512ExtInstr} {s s' : Avx512State}
    (h : execExtInstr i s = .ok s') : s'.flags = s.flags := by
  have hsf : ∀ r v, (s.setZmm r v).flags = s.flags := fun _ _ => rfl
  cases i with
  | vinserti64x2Mem _ _ addr _ =>
      simp only [execExtInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : s.core.memory.read128? (addr.eval s.core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => rw [hr] at h; cases h; exact hsf _ _
  | _ => cases h; exact hsf _ _

private theorem execInstr_with_zmms (i : Avx512Instr) (s : Avx512State) (z : ZMMRegisters) :
    Avx512State.execInstr i { s with core := { s.core with zmms := z } } =
      (Avx512State.execInstr i s).map fun r => { r with core := { r.core with zmms := z } } := by
  have hset : ∀ r v, ({ s with core := { s.core with zmms := z } }).setZmm r v =
      { s.setZmm r v with core := { (s.setZmm r v).core with zmms := z } } := by
    intro r v; simp only [Avx512State.setZmm]; cases r.toXmm? <;> rfl
  have heval : ∀ a : MemAddr, a.eval { s.core with zmms := z } = a.eval s.core := by
    intro a; simp [MemAddr.eval, Core.readReg]
  cases i with
  | vmovdqu64Store addr src =>
      simp only [Avx512State.execInstr, Avx512State.readZmm, heval, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases Avx512.write512? s.core.memory (addr.eval s.core) _ <;> rfl
  | vmovdqa64Store addr src =>
      simp only [Avx512State.execInstr, Avx512State.readZmm, heval]
      split
      · rfl
      · simp only [bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
        cases Avx512.write512? s.core.memory (addr.eval s.core) _ <;> rfl
  | vmovdqu64Load dst addr =>
      simp only [Avx512State.execInstr, heval, hset, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases Avx512.read512? s.core.memory (addr.eval s.core) <;> rfl
  | vmovdqa64Load dst addr =>
      simp only [Avx512State.execInstr, heval, hset]
      split
      · rfl
      · simp only [bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
        cases Avx512.read512? s.core.memory (addr.eval s.core) <;> rfl
  | vpbroadcastqMem dst addr =>
      simp only [Avx512State.execInstr, heval, hset, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases Avx512.read64U? s.core.memory (addr.eval s.core) <;> rfl
  | vpbroadcastdMem dst addr =>
      simp only [Avx512State.execInstr, heval, hset, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases Avx2.read32U? s.core.memory (addr.eval s.core) <;> rfl
  | vpbroadcastbMem dst addr =>
      simp only [Avx512State.execInstr, heval, hset, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases Avx2.read8U? s.core.memory (addr.eval s.core) <;> rfl
  | vzeroupper => rfl
  | _ => simp only [Avx512State.execInstr, Avx512State.readZmm, hset]; rfl

private theorem execExtInstr_with_zmms (i : Avx512ExtInstr) (s : Avx512State) (z : ZMMRegisters) :
    execExtInstr i { s with core := { s.core with zmms := z } } =
      (execExtInstr i s).map fun r => { r with core := { r.core with zmms := z } } := by
  have hset : ∀ r v, ({ s with core := { s.core with zmms := z } }).setZmm r v =
      { s.setZmm r v with core := { (s.setZmm r v).core with zmms := z } } := by
    intro r v; simp only [Avx512State.setZmm]; cases r.toXmm? <;> rfl
  have heval : ∀ a : MemAddr, a.eval { s.core with zmms := z } = a.eval s.core := by
    intro a; simp [MemAddr.eval, Core.readReg]
  cases i with
  | vinserti64x2Mem dst src1 addr imm =>
      simp only [execExtInstr, Avx512State.readZmm, heval, hset, bind, Except.bind, pure, Except.pure, Except.mapError, Except.map]
      cases s.core.memory.read128? (addr.eval s.core) <;> rfl
  | vpbroadcastqGPR dst src =>
      simp only [execExtInstr, Core.readReg, hset]; rfl
  | _ => simp only [execExtInstr, Avx512State.readZmm, hset]; rfl

theorem mixedStep_to_byteStep {text : ByteArray} {textBase : Word} {st st' : Avx512State}
    (hlen15 : ∀ o args len, decodeMixedAt text (st.rip - textBase).toNat = some ⟨.scalar o args, len⟩ → len ≤ 15)
    (h : mixedStep text textBase st = .ok st') :
    ByteEval.step text textBase (ofAvx512State st) = .ok (ofAvx512State st') := by
  unfold mixedStep at h
  dsimp only at h
  let off := (st.rip - textBase).toNat
  change (match decodeMixedAt text off with | none => _ | some d => _) = Except.ok st' at h
  cases hdm : decodeMixedAt text off with
  | none => rw [hdm] at h; cases h
  | some d =>
      rw [hdm] at h
      unfold decodeMixedAt at hdm
      by_cases hge : off ≥ text.size
      · simp [hge] at hdm
      · simp only [hge, ↓reduceIte] at hdm
        have hle : off ≤ text.size := by omega
        have hex : (text.extract off text.size).toList = text.data.toList.drop off :=
          ba_extract_toList_eq_drop text hle
        unfold decodeMixed at hdm
        cases ha : Avx512.decode (text.data.toList.drop off) with
        | some pa =>
            obtain ⟨instr, rest⟩ := pa
            simp only [ha] at hdm
            split at hdm
            · cases hdm
              have h512 : ByteEval.decodeAvx512At text off =
                  some (.core instr ((text.data.toList.drop off).length - rest.length)) := by
                unfold ByteEval.decodeAvx512At Avx512.decodeAt
                simp only [hle, ↓reduceIte, hex, ha, bind, Option.bind_some, pure]
              have hnone := ByteEval.decodeAt_none_of_avx512 h512
              unfold ByteEval.step
              change (match Decode.decodeAt text off with
                | some decoded => ByteEval.execute decoded (ofAvx512State st)
                | none => match ByteEval.decodeAvx512At text off with
                  | some d512 => ByteEval.executeAvx512 d512 (ofAvx512State st)
                  | none => .error (.decode (ofAvx512State st).rip)) = _
              rw [hnone, h512]
              unfold ByteEval.executeAvx512
              dsimp only [ofAvx512State]
              rw [ByteEval.zmmOfCore_coreOfZmm]
              simp only [execFlat] at h
              have hzm := execInstr_with_zmms instr st (ByteEval.coreOfZmm st.zmms)
              change (match Avx512State.execInstr instr { st with core := { st.core with zmms := ByteEval.coreOfZmm st.zmms } } with
                | Except.ok st' => Except.ok ({ core := { st'.core with zmms := ByteEval.coreOfZmm st'.zmms }, rip := st.rip + UInt64.ofNat _, flags := st.flags } : ByteEval.State)
                | Except.error (Avx512Fault.memory f) => Except.error (ByteEval.Fault.memory f)
                | Except.error (Avx512Fault.unaligned64 a) => Except.error (ByteEval.Fault.unaligned64 a)
                | Except.error (Avx512Fault.decode rip) => Except.error (ByteEval.Fault.decode rip)) = _
              rw [hzm]
              cases hax : Avx512State.execInstr instr st with
              | error _ => rw [hax] at h; cases h
              | ok mid =>
                  rw [hax] at h; cases h
                  have hfl := execInstr_flags hax
                  simp only [Except.map, hfl]
            · cases hdm
        | none =>
            simp only [ha] at hdm
            cases he : decodeExt (text.data.toList.drop off) with
            | some pe =>
                obtain ⟨instr, rest⟩ := pe
                simp only [he] at hdm
                split at hdm
                · cases hdm
                  have h512 : ByteEval.decodeAvx512At text off =
                      some (.ext instr ((text.data.toList.drop off).length - rest.length)) := by
                    unfold ByteEval.decodeAvx512At Avx512.decodeAt decodeExtAt
                    simp only [hle, ↓reduceIte, hex, ha, he, bind, Option.bind_none, Option.bind_some, pure]
                  have hnone := ByteEval.decodeAt_none_of_avx512 h512
                  unfold ByteEval.step
                  change (match Decode.decodeAt text off with
                    | some decoded => ByteEval.execute decoded (ofAvx512State st)
                    | none => match ByteEval.decodeAvx512At text off with
                      | some d512 => ByteEval.executeAvx512 d512 (ofAvx512State st)
                      | none => .error (.decode (ofAvx512State st).rip)) = _
                  rw [hnone, h512]
                  unfold ByteEval.executeAvx512
                  dsimp only [ofAvx512State]
                  rw [ByteEval.zmmOfCore_coreOfZmm]
                  simp only [execFlat] at h
                  have hzm := execExtInstr_with_zmms instr st (ByteEval.coreOfZmm st.zmms)
                  change (match execExtInstr instr { st with core := { st.core with zmms := ByteEval.coreOfZmm st.zmms } } with
                    | Except.ok st' => Except.ok ({ core := { st'.core with zmms := ByteEval.coreOfZmm st'.zmms }, rip := st.rip + UInt64.ofNat _, flags := st.flags } : ByteEval.State)
                    | Except.error (Avx512Fault.memory f) => Except.error (ByteEval.Fault.memory f)
                    | Except.error (Avx512Fault.unaligned64 a) => Except.error (ByteEval.Fault.unaligned64 a)
                    | Except.error (Avx512Fault.decode rip) => Except.error (ByteEval.Fault.decode rip)) = _
                  rw [hzm]
                  cases hax : execExtInstr instr st with
                  | error _ => rw [hax] at h; cases h
                  | ok mid =>
                      rw [hax] at h; cases h
                      have hfl := execExtInstr_flags hax
                      simp only [Except.map, hfl]
                · cases hdm
            | none =>
                simp only [he] at hdm
                cases ho : Decode.one (text.data.toList.drop off) with
                | none => simp [ho] at hdm
                | some po =>
                    obtain ⟨op, rest⟩ := po
                    cases op with
                    | op o args =>
                        simp only [ho] at hdm
                        split at hdm
                        · rename_i hpos
                          cases hdm
                          have h15 : (text.data.toList.drop off).length - rest.length ≤ 15 :=
                            hlen15 o args _ (by
                              change decodeMixedAt text off = _
                              unfold decodeMixedAt decodeMixed
                              simp only [hge, ↓reduceIte, ha, he, ho, hpos])
                          have hd : Decode.decodeAt text off =
                              some ⟨.op o args, (text.data.toList.drop off).length - rest.length⟩ := by
                            unfold Decode.decodeAt
                            simp only [hge, ↓reduceIte, ho, bind, Option.bind_some, hpos, h15,
                              decide_true, Bool.and_true]
                          unfold ByteEval.step
                          change (match Decode.decodeAt text off with
                            | some decoded => ByteEval.execute decoded (ofAvx512State st)
                            | none => _) = _
                          rw [hd]
                          simp only [execFlat] at h
                          have hexec := execute_with_zmms
                            ⟨.op o args, (text.data.toList.drop off).length - rest.length⟩
                            ⟨st.core, st.rip, st.flags⟩ (ByteEval.coreOfZmm st.zmms)
                          change ByteEval.execute _ _ = _ at hexec
                          change ByteEval.execute
                            ⟨.op o args, (text.data.toList.drop off).length - rest.length⟩
                            { (⟨st.core, st.rip, st.flags⟩ : ByteEval.State) with
                              core := { st.core with zmms := ByteEval.coreOfZmm st.zmms } } = _
                          rw [hexec]
                          cases hx : ByteEval.execute ⟨.op o args, (text.data.toList.drop off).length - rest.length⟩
                              ⟨st.core, st.rip, st.flags⟩ with
                          | error _ => rw [hx] at h; cases h
                          | ok bs' => rw [hx] at h; cases h; rfl
                        · cases hdm

theorem mixedRun_to_byteRun {text : ByteArray} {textBase : Word}
    (hlen15 : ∀ off o args len, decodeMixedAt text off = some ⟨.scalar o args, len⟩ → len ≤ 15) :
    ∀ {fuel : Nat} {st st' : Avx512State},
      mixedRun text textBase fuel st = .ok st' →
      ByteEval.run text textBase fuel (ofAvx512State st) = .ok (ofAvx512State st')
  | 0, _, _, h => by simp [mixedRun] at h; subst h; rfl
  | fuel + 1, st, st', h => by
      unfold mixedRun at h
      cases hs : mixedStep text textBase st with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp only [hs, bind, Except.bind] at h
          unfold ByteEval.run
          rw [mixedStep_to_byteStep (hlen15 _) hs]
          exact mixedRun_to_byteRun hlen15 h

/-- Monotonicity of memory permissions: `m1` has the same bytes as `m2` and strictly fewer
or equal readable/writable bytes. -/
structure MemMask (m1 m2 : Memory) : Prop where
  bytes : m1.bytes = m2.bytes
  readSub : ∀ a, m1.readable a = true → m2.readable a = true
  writeSub : ∀ a, m1.writable a = true → m2.writable a = true

private theorem mem_ext {m1 m2 : Memory}
    (hb : m1.bytes = m2.bytes) (hr : m1.readable = m2.readable) (hw : m1.writable = m2.writable) :
    m1 = m2 := by
  cases m1; cases m2; simp only at hb hr hw; subst hb; subst hr; subst hw; rfl

private theorem read?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {w : Width} {addr v : Word}
    (h : m1.read? w addr = .ok v) : m2.read? w addr = .ok v := by
  unfold Memory.read? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.readSub hall)]
    simp [Memory.read, readLittle_congr_mem hm.bytes]
  · cases h

private theorem read128?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {addr : Word} {v : Vec128}
    (h : m1.read128? addr = .ok v) : m2.read128? addr = .ok v := by
  unfold Memory.read128? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.readSub hall)]
    simp [Memory.read128, Memory.read64, Memory.read, readLittle_congr_mem hm.bytes]
  · cases h

private theorem read512?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {addr : Word} {v : Vec512}
    (h : Avx512.read512? m1 addr = .ok v) : Avx512.read512? m2 addr = .ok v := by
  unfold Avx512.read512? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.readSub hall)]
    simp [hm.bytes]
  · cases h

private theorem read32U?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {addr : Word} {v : UInt32}
    (h : Avx2.read32U? m1 addr = .ok v) : Avx2.read32U? m2 addr = .ok v := by
  unfold Avx2.read32U? at h ⊢
  cases hr : m1.read? .w32 addr with
  | error _ => rw [hr] at h; cases h
  | ok w => rw [hr] at h; cases h; rw [read?_mask hm hr]; rfl

private theorem read8U?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {addr : Word} {v : UInt8}
    (h : Avx2.read8U? m1 addr = .ok v) : Avx2.read8U? m2 addr = .ok v := by
  unfold Avx2.read8U? at h ⊢
  cases hr : m1.read? .w8 addr with
  | error _ => rw [hr] at h; cases h
  | ok w => rw [hr] at h; cases h; rw [read?_mask hm hr]; rfl

private theorem write?_mask {m1 m2 m1' : Memory} (hm : MemMask m1 m2) {w : Width} {addr v : Word}
    (h : m1.write? w addr v = .ok m1') :
    m2.write? w addr v = .ok { m1' with readable := m2.readable, writable := m2.writable } ∧
    MemMask m1' { m1' with readable := m2.readable, writable := m2.writable } := by
  unfold Memory.write? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.writeSub hall)]
    have hwb : (m2.write w addr v).bytes = (m1.write w addr v).bytes :=
      writeLittle_bytes_congr hm.bytes.symm addr v w.bytes
    have hr1 : (m1.write w addr v).readable = m1.readable := writeLittle_readable m1 addr v w.bytes
    have hw1 : (m1.write w addr v).writable = m1.writable := writeLittle_writable m1 addr v w.bytes
    have hr2 : (m2.write w addr v).readable = m2.readable := writeLittle_readable m2 addr v w.bytes
    have hw2 : (m2.write w addr v).writable = m2.writable := writeLittle_writable m2 addr v w.bytes
    refine ⟨congrArg Except.ok (mem_ext hwb hr2 hw2),
      ⟨rfl, by rw [hr1]; exact hm.readSub, by rw [hw1]; exact hm.writeSub⟩⟩
  · cases h

private theorem write128?_mask {m1 m2 m1' : Memory} (hm : MemMask m1 m2) {addr : Word} {v : Vec128}
    (h : m1.write128? addr v = .ok m1') :
    m2.write128? addr v = .ok { m1' with readable := m2.readable, writable := m2.writable } ∧
    MemMask m1' { m1' with readable := m2.readable, writable := m2.writable } := by
  unfold Memory.write128? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.writeSub hall)]
    have hwb : (m2.write128 addr v).bytes = (m1.write128 addr v).bytes :=
      writeLittle_bytes_congr (writeLittle_bytes_congr hm.bytes.symm addr v.lo 8) (addr + 8) v.hi 8
    have hr1 : (m1.write128 addr v).readable = m1.readable := by
      unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_readable, writeLittle_readable]
    have hw1 : (m1.write128 addr v).writable = m1.writable := by
      unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_writable, writeLittle_writable]
    have hr2 : (m2.write128 addr v).readable = m2.readable := by
      unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_readable, writeLittle_readable]
    have hw2 : (m2.write128 addr v).writable = m2.writable := by
      unfold Memory.write128 Memory.write64 Memory.write; rw [writeLittle_writable, writeLittle_writable]
    refine ⟨congrArg Except.ok (mem_ext hwb hr2 hw2),
      ⟨rfl, by rw [hr1]; exact hm.readSub, by rw [hw1]; exact hm.writeSub⟩⟩
  · cases h

private theorem write512?_mask {m1 m2 m1' : Memory} (hm : MemMask m1 m2) {addr : Word} {v : Vec512}
    (h : Avx512.write512? m1 addr v = .ok m1') :
    Avx512.write512? m2 addr v = .ok { m1' with readable := m2.readable, writable := m2.writable } ∧
    MemMask m1' { m1' with readable := m2.readable, writable := m2.writable } := by
  unfold Avx512.write512? at h ⊢
  split at h
  · rename_i hall
    cases h
    rw [ite_eq_left (rangeAllowed_mono hm.writeSub hall)]
    have hwb : (Avx512.writeBytes64 m2 addr v).bytes = (Avx512.writeBytes64 m1 addr v).bytes := by
      funext a
      by_cases hin : ∃ b : Fin 64, a = addr + UInt64.ofNat b.val
      · obtain ⟨b, rfl⟩ := hin
        rw [writeBytes64_bytes_in m2 addr v b, writeBytes64_bytes_in m1 addr v b]
      · have hne : ∀ b : Fin 64, a ≠ addr + UInt64.ofNat b.val := fun b hb => hin ⟨b, hb⟩
        rw [writeBytes64_bytes_out m2 addr v a hne, writeBytes64_bytes_out m1 addr v a hne, hm.bytes]
    have hr1 := writeBytes64_readable m1 addr v
    have hw1 := writeBytes64_writable m1 addr v
    have hr2 := writeBytes64_readable m2 addr v
    have hw2 := writeBytes64_writable m2 addr v
    refine ⟨congrArg Except.ok (mem_ext hwb hr2 hw2),
      ⟨rfl, by rw [hr1]; exact hm.readSub, by rw [hw1]; exact hm.writeSub⟩⟩
  · cases h

private theorem read64?_mask {m1 m2 : Memory} (hm : MemMask m1 m2) {addr v : Word}
    (h : m1.read64? addr = .ok v) : m2.read64? addr = .ok v :=
  read?_mask hm h

private theorem write64?_mask {m1 m2 m1' : Memory} (hm : MemMask m1 m2) {addr v : Word}
    (h : m1.write64? addr v = .ok m1') :
    m2.write64? addr v = .ok { m1' with readable := m2.readable, writable := m2.writable } ∧
    MemMask m1' { m1' with readable := m2.readable, writable := m2.writable } :=
  write?_mask hm h

/-- Core lifting relation: identical registers/XMMs/ZMMs, with `c1.memory` masked under `c2.memory`. -/
structure CoreMask (c1 c2 : Core) : Prop where
  regs : c1.registers = c2.registers
  xmms : c1.xmms = c2.xmms
  zmms : c1.zmms = c2.zmms
  mem : MemMask c1.memory c2.memory

private theorem readSlots_mask {c1 c2 : Core} (hc : CoreMask c1 c2) (slots : List Slot) (args : List Arg)
    {vs : List Word} (h : readSlots c1 slots args = .ok vs) : readSlots c2 slots args = .ok vs := by
  induction slots generalizing args vs with
  | nil => cases args <;> exact h
  | cons s ss ih =>
      cases args with
      | nil => exact h
      | cons a rest =>
          unfold readSlots at h ⊢
          cases hr : s.role
          case write => simp only [hr] at h ⊢; exact ih rest h
          case address =>
              simp only [hr, bind, Except.bind, pure, Except.pure] at h ⊢
              have hl : a.address c2 = a.address c1 := by
                cases a <;> simp [Arg.address, MemAddr.eval, Core.readReg, hc.regs]
              rw [hl]
              cases h2 : readSlots c1 ss rest with
              | error _ => rw [h2] at h; cases h
              | ok vs' => rw [h2] at h; rw [ih rest h2]; exact h
          all_goals
              simp only [hr, bind, Except.bind, pure, Except.pure] at h ⊢
              have hl : ∀ v, a.load c1 s.width = .ok v → a.load c2 s.width = .ok v := by
                intro v hv
                cases a with
                | reg _ | xmm _ | imm _ => simpa [Arg.load, Core.readReg, hc.regs] using hv
                | mem addr =>
                    simp only [Arg.load, MemAddr.eval, Core.readReg] at hv ⊢
                    rw [← hc.regs]; exact read?_mask hc.mem hv
              cases h1 : a.load c1 s.width with
              | error _ => rw [h1] at h; cases h
              | ok v =>
                  rw [h1] at h; rw [hl v h1]
                  cases h2 : readSlots c1 ss rest with
                  | error _ => rw [h2] at h; cases h
                  | ok vs' => rw [h2] at h; rw [ih rest h2]; exact h

private theorem readVecSlots_mask {c1 c2 : Core} (hc : CoreMask c1 c2) (slots : List Slot) (args : List Arg)
    {vs : List RegVal} (h : readVecSlots c1 slots args = .ok vs) : readVecSlots c2 slots args = .ok vs := by
  induction slots generalizing args vs with
  | nil => cases args <;> exact h
  | cons s ss ih =>
      cases args with
      | nil => exact h
      | cons a rest =>
          unfold readVecSlots at h ⊢
          cases hr : s.role
          case write => simp only [hr] at h ⊢; exact ih rest h
          case address =>
              simp only [hr, bind, Except.bind, pure, Except.pure] at h ⊢
              have hl : a.address c2 = a.address c1 := by
                cases a <;> simp [Arg.address, MemAddr.eval, Core.readReg, hc.regs]
              rw [hl]
              cases h2 : readVecSlots c1 ss rest with
              | error _ => rw [h2] at h; cases h
              | ok vs' => rw [h2] at h; rw [ih rest h2]; exact h
          all_goals
              simp only [hr, bind, Except.bind, pure, Except.pure] at h ⊢
              have hl : ∀ v, a.loadVec c1 s = .ok v → a.loadVec c2 s = .ok v := by
                intro v hv
                cases a with
                | reg _ | xmm _ | imm _ => simpa [Arg.loadVec, Core.readReg, Core.readXmm, hc.regs, hc.xmms] using hv
                | mem addr =>
                    simp only [Arg.loadVec, MemAddr.eval, Core.readReg] at hv ⊢
                    rw [← hc.regs]
                    cases hvec : s.vec with
                    | false =>
                        simp only [hvec, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hv ⊢
                        cases hread : c1.memory.read? s.width _ with
                        | error _ => rw [hread] at hv; cases hv
                        | ok w => rw [hread] at hv; cases hv; rw [read?_mask hc.mem hread]
                    | true =>
                        simp only [hvec, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hv ⊢
                        cases hread : c1.memory.read128? _ with
                        | error _ => rw [hread] at hv; cases hv
                        | ok w => rw [hread] at hv; cases hv; rw [read128?_mask hc.mem hread]
              cases h1 : a.loadVec c1 s with
              | error _ => rw [h1] at h; cases h
              | ok v =>
                  rw [h1] at h; rw [hl v h1]
                  cases h2 : readVecSlots c1 ss rest with
                  | error _ => rw [h2] at h; cases h
                  | ok vs' => rw [h2] at h; rw [ih rest h2]; exact h

private theorem writeSlots_mask {b1 b2 : Core} (hb : b1.registers = b2.registers)
    (slots : List Slot) (args : List Arg) (res : List Word) :
    ∀ {c1 c2 c1' : Core}, CoreMask c1 c2 → writeSlots b1 c1 slots args res = .ok c1' →
      ∃ c2', writeSlots b2 c2 slots args res = .ok c2' ∧ CoreMask c1' c2' := by
  induction slots generalizing args res with
  | nil => intro c1 c2 c1' hc h; cases args <;> (cases h; exact ⟨c2, rfl, hc⟩)
  | cons s ss ih =>
      intro c1 c2 c1' hc h
      cases args with
      | nil => cases h; exact ⟨c2, rfl, hc⟩
      | cons a rest =>
          unfold writeSlots at h ⊢
          cases hr : s.role
          case read | address => simp only [hr] at h ⊢; exact ih rest res hc h
          all_goals
            simp only [hr, bind, Except.bind] at h ⊢
            cases hs : a.store b1 s.width (res.headD 0) c1 with
            | error _ => rw [hs] at h; cases h
            | ok mid1 =>
                rw [hs] at h
                have hst : ∃ mid2, a.store b2 s.width (res.headD 0) c2 = .ok mid2 ∧ CoreMask mid1 mid2 := by
                  cases a with
                  | reg r =>
                      cases hs
                      refine ⟨c2.writeReg s.width r (res.headD 0), rfl, ?_⟩
                      cases s.width <;> exact ⟨by simp [Core.writeReg, Core.setReg, Core.readReg, hc.regs], hc.xmms, hc.zmms, hc.mem⟩
                  | xmm _ | imm _ => cases hs; exact ⟨c2, rfl, hc⟩
                  | mem addr =>
                      simp only [Arg.store, MemAddr.eval, Core.readReg, bind, Except.bind, pure, Except.pure] at hs ⊢
                      rw [← hb]
                      cases hw : c1.memory.write? s.width _ (res.headD 0) with
                      | error _ => rw [hw] at hs; cases hs
                      | ok m1' =>
                          rw [hw] at hs; cases hs
                          obtain ⟨hw2, hm'⟩ := write?_mask hc.mem hw
                          rw [hw2]
                          exact ⟨{ c2 with memory := { m1' with readable := c2.memory.readable, writable := c2.memory.writable } },
                            rfl, ⟨hc.regs, hc.xmms, hc.zmms, hm'⟩⟩
                obtain ⟨mid2, hst2, hcm⟩ := hst
                rw [hst2]
                exact ih rest res.tail hcm h

private theorem writeVecSlots_mask {b1 b2 : Core} (hb : b1.registers = b2.registers)
    (slots : List Slot) (args : List Arg) (res : List RegVal) :
    ∀ {c1 c2 c1' : Core}, CoreMask c1 c2 → writeVecSlots b1 c1 slots args res = .ok c1' →
      ∃ c2', writeVecSlots b2 c2 slots args res = .ok c2' ∧ CoreMask c1' c2' := by
  induction slots generalizing args res with
  | nil => intro c1 c2 c1' hc h; cases args <;> (cases h; exact ⟨c2, rfl, hc⟩)
  | cons s ss ih =>
      intro c1 c2 c1' hc h
      cases args with
      | nil => cases h; exact ⟨c2, rfl, hc⟩
      | cons a rest =>
          unfold writeVecSlots at h ⊢
          cases hr : s.role
          case read | address => simp only [hr] at h ⊢; exact ih rest res hc h
          all_goals
            simp only [hr, bind, Except.bind] at h ⊢
            cases hs : a.storeVec b1 s (res.headD (.vec 0)) c1 with
            | error _ => rw [hs] at h; cases h
            | ok mid1 =>
                rw [hs] at h
                have hst : ∃ mid2, a.storeVec b2 s (res.headD (.vec 0)) c2 = .ok mid2 ∧ CoreMask mid1 mid2 := by
                  cases a with
                  | reg r =>
                      cases hs
                      refine ⟨c2.writeReg s.width r (res.headD (.vec 0)).asWord, rfl, ?_⟩
                      cases s.width <;> exact ⟨by simp [Core.writeReg, Core.setReg, Core.readReg, hc.regs], hc.xmms, hc.zmms, hc.mem⟩
                  | xmm x =>
                      cases hs
                      exact ⟨c2.setXmm x (res.headD (.vec 0)).asVec, rfl,
                        ⟨hc.regs, by simp [Core.setXmm, hc.xmms], hc.zmms, hc.mem⟩⟩
                  | imm _ => cases hs; exact ⟨c2, rfl, hc⟩
                  | mem addr =>
                      simp only [Arg.storeVec, MemAddr.eval, Core.readReg] at hs ⊢
                      rw [← hb]
                      cases hvec : s.vec with
                      | false =>
                          simp only [hvec, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hs ⊢
                          cases hw : c1.memory.write? s.width _ _ with
                          | error _ => rw [hw] at hs; cases hs
                          | ok m1' =>
                              rw [hw] at hs; cases hs
                              obtain ⟨hw2, hm'⟩ := write?_mask hc.mem hw
                              rw [hw2]
                              exact ⟨{ c2 with memory := { m1' with readable := c2.memory.readable, writable := c2.memory.writable } },
                                rfl, ⟨hc.regs, hc.xmms, hc.zmms, hm'⟩⟩
                      | true =>
                          simp only [hvec, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hs ⊢
                          cases hw : c1.memory.write128? _ _ with
                          | error _ => rw [hw] at hs; cases hs
                          | ok m1' =>
                              rw [hw] at hs; cases hs
                              obtain ⟨hw2, hm'⟩ := write128?_mask hc.mem hw
                              rw [hw2]
                              exact ⟨{ c2 with memory := { m1' with readable := c2.memory.readable, writable := c2.memory.writable } },
                                rfl, ⟨hc.regs, hc.xmms, hc.zmms, hm'⟩⟩
                obtain ⟨mid2, hst2, hcm⟩ := hst
                rw [hst2]
                exact ih rest res.tail hcm h

private theorem writeImplicits_mask (imps : List Implicit) (res : List Word) :
    ∀ {c1 c2 : Core}, CoreMask c1 c2 → CoreMask (writeImplicits c1 imps res) (writeImplicits c2 imps res) := by
  induction imps generalizing res with
  | nil => intro _ _ hc; exact hc
  | cons imp rest ih =>
      intro c1 c2 hc
      simp only [writeImplicits]
      split
      · apply ih res.tail
        cases imp.width <;> exact ⟨by simp [Core.writeReg, Core.setReg, Core.readReg, hc.regs], hc.xmms, hc.zmms, hc.mem⟩
      · exact ih res hc

private theorem op_exec_mask_lift {o : Op} {args : List Arg} {c1 c2 c1' : Core} {fl fl' : ByteEval.Flags}
    (hc : CoreMask c1 c2) (h : o.exec args c1 fl = .ok (c1', fl')) :
    ∃ c2', o.exec args c2 fl = .ok (c2', fl') ∧ CoreMask c1' c2' := by
  unfold Op.exec Op.run at h ⊢
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
      cases hrs : readVecSlots c1 (desc o).slots args with
      | error _ => rw [hrs] at h; cases h
      | ok vs =>
          rw [hrs] at h; rw [readVecSlots_mask hc _ _ hrs]
          dsimp only at h ⊢
          cases hws : writeVecSlots c1 c1 (desc o).slots args (f vs) with
          | error _ => rw [hws] at h; cases h
          | ok c1'' =>
              rw [hws] at h; cases h
              obtain ⟨c2'', hws2, hc''⟩ := writeVecSlots_mask hc.regs _ _ _ hc hws
              rw [hws2]; exact ⟨c2'', rfl, hc''⟩
  | none =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
      have hin : ∀ ins, o.inputs args c1 = .ok ins → o.inputs args c2 = .ok ins := by
        intro ins hi
        unfold Op.inputs at hi ⊢
        simp only [bind, Except.bind, pure, Except.pure] at hi ⊢
        cases hrs : readSlots c1 (desc o).slots args with
        | error _ => rw [hrs] at hi; cases hi
        | ok ss =>
            rw [hrs] at hi; rw [readSlots_mask hc _ _ hrs]
            dsimp only at hi ⊢
            have himp : readImplicits c2 (desc o).implicit = readImplicits c1 (desc o).implicit := by
              unfold readImplicits; simp [Core.readReg, hc.regs]
            rw [himp]
            cases hs : (desc o).stack with
            | none | push => simpa [hs] using hi
            | pop =>
                simp only [hs, Core.readReg, hc.regs] at hi ⊢
                cases hpop : c1.memory.read64? (c2.registers .rsp) with
                | error _ => rw [hpop] at hi; cases hi
                | ok w => rw [hpop] at hi; rw [read64?_mask hc.mem hpop]; exact hi
      cases hi : o.inputs args c1 with
      | error _ => rw [hi] at h; cases h
      | ok ins =>
          rw [hi] at h; rw [hin ins hi]
          dsimp only at h ⊢
          cases hsem : (desc o).sem ⟨ins, fl.restrict (desc o).flagsIn⟩ with
          | error _ => rw [hsem] at h; cases h
          | ok out =>
              rw [hsem] at h
              dsimp only at h ⊢
              have hst : ∀ c1a, o.stage c1 out = .ok c1a →
                  ∃ c2a, o.stage c2 out = .ok c2a ∧ CoreMask c1a c2a := by
                intro c1a h1
                unfold Op.stage at h1 ⊢
                cases hs : (desc o).stack
                · simp only [hs, pure, Except.pure] at h1 ⊢; cases h1; exact ⟨c2, rfl, hc⟩
                · simp only [hs, Core.readReg, hc.regs, bind, Except.bind, pure, Except.pure] at h1 ⊢
                  cases hw : c1.memory.write64? (c2.registers .rsp - 8) (out.results.headD 0) with
                  | error _ => rw [hw] at h1; cases h1
                  | ok m1' =>
                      rw [hw] at h1; cases h1
                      obtain ⟨hw2, hm'⟩ := write64?_mask hc.mem hw
                      rw [hw2]
                      exact ⟨{ c2.setReg .rsp (c2.registers .rsp - 8) with
                          memory := { m1' with readable := c2.memory.readable, writable := c2.memory.writable } },
                        rfl, ⟨by simp [Core.setReg, hc.regs], hc.xmms, hc.zmms, hm'⟩⟩
                · simp only [hs, pure, Except.pure] at h1 ⊢
                  cases h1
                  exact ⟨c2.setReg .rsp (c2.readReg .rsp + 8), rfl,
                    ⟨by simp [Core.setReg, Core.readReg, hc.regs], hc.xmms, hc.zmms, hc.mem⟩⟩
              cases hs1 : o.stage c1 out with
              | error _ => rw [hs1] at h; cases h
              | ok c1a =>
                  rw [hs1] at h
                  obtain ⟨c2a, hs2, hca⟩ := hst c1a hs1
                  rw [hs2]
                  dsimp only at h ⊢
                  cases hws1 : writeSlots c1 c1a (desc o).slots args out.results with
                  | error _ => rw [hws1] at h; cases h
                  | ok c1b =>
                      rw [hws1] at h; cases h
                      obtain ⟨c2b, hws2, hcb⟩ := writeSlots_mask hc.regs _ _ _ hca hws1
                      rw [hws2]
                      exact ⟨writeImplicits c2b (desc o).implicit out.implicit, rfl, writeImplicits_mask _ _ hcb⟩

private theorem execute_mask_lift {o : Op} {args : List Arg} {len : Nat}
    {st1 st2 st1' : ByteEval.State}
    (hc : CoreMask st1.core st2.core) (hrip : st1.rip = st2.rip) (hfl : st1.flags = st2.flags)
    (h : ByteEval.execute ⟨.op o args, len⟩ st1 = .ok st1') :
    ∃ st2', ByteEval.execute ⟨.op o args, len⟩ st2 = .ok st2' ∧
      CoreMask st1'.core st2'.core ∧ st1'.rip = st2'.rip ∧ st1'.flags = st2'.flags := by
  have hdef : ∀ (args' : List Arg),
      (do
        let (core, flags) ← (o.exec args' st1.core st1.flags).mapError ByteEval.Fault.ofExec
        return ({ core, rip := st1.rip + UInt64.ofNat len, flags } : ByteEval.State)) = .ok st1' →
      ∃ st2', (do
        let (core, flags) ← (o.exec args' st2.core st2.flags).mapError ByteEval.Fault.ofExec
        return ({ core, rip := st2.rip + UInt64.ofNat len, flags } : ByteEval.State)) = .ok st2' ∧
        CoreMask st1'.core st2'.core ∧ st1'.rip = st2'.rip ∧ st1'.flags = st2'.flags := by
    intro args' hx0
    rw [← hrip, ← hfl]
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hx0 ⊢
    cases hx : o.exec args' st1.core st1.flags with
    | error _ => rw [hx] at hx0; cases hx0
    | ok res =>
        obtain ⟨c1', fl'⟩ := res
        rw [hx] at hx0; cases hx0
        obtain ⟨c2', hx2, hc'⟩ := op_exec_mask_lift hc hx
        rw [hx2]; exact ⟨_, rfl, hc', rfl, rfl⟩
  unfold ByteEval.execute at h ⊢
  dsimp only at h ⊢
  generalize hmn : o.mn = mn at h ⊢
  cases mn with
  | call =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil =>
                  rw [← hrip, ← hfl]
                  simp only [Core.readReg, hc.regs, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hw : st1.core.memory.write64? (st2.core.registers .rsp - 8) (st1.rip + UInt64.ofNat len) with
                  | error _ => rw [hw] at h; cases h
                  | ok m1' =>
                      rw [hw] at h; cases h
                      obtain ⟨hw2, hm'⟩ := write64?_mask hc.mem hw
                      rw [hw2]
                      exact ⟨_, rfl, ⟨by simp [Core.setReg, hc.regs], hc.xmms, hc.zmms, hm'⟩, rfl, rfl⟩
              | cons _ _ => exact hdef _ h
          | _ => exact hdef _ h
      | nil => exact hdef _ h
  | jmp =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil => rw [← hrip, ← hfl]; cases h; exact ⟨_, rfl, hc, rfl, rfl⟩
              | cons _ _ => exact hdef _ h
          | _ => exact hdef _ h
      | nil => exact hdef _ h
  | jcc _ =>
      cases args with
      | cons a rest =>
          cases a with
          | imm d =>
              cases rest with
              | nil =>
                  rw [← hrip, ← hfl]
                  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hsem : (desc o).sem ⟨[d], st1.flags.restrict (desc o).flagsIn⟩ with
                  | error _ => rw [hsem] at h; cases h
                  | ok out => rw [hsem] at h; cases h; exact ⟨_, rfl, hc, rfl, rfl⟩
              | cons _ _ => exact hdef _ h
          | _ => exact hdef _ h
      | nil => exact hdef _ h
  | ret =>
      cases args with
      | nil =>
          rw [← hrip, ← hfl]
          simp only [Core.readReg, hc.regs, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
          cases hr : st1.core.memory.read64? (st2.core.registers .rsp) with
          | error _ => rw [hr] at h; cases h
          | ok tgt =>
              rw [hr] at h; cases h
              rw [read64?_mask hc.mem hr]
              exact ⟨_, rfl, ⟨by simp [Core.setReg, hc.regs], hc.xmms, hc.zmms, hc.mem⟩, rfl, rfl⟩
      | cons _ _ => exact hdef _ h
  | _ => exact hdef _ h

/-- Lifting a successful `ByteEval.step` from a permission-masked memory to the full memory. -/
theorem byteStep_mask_lift {text : ByteArray} {textBase : Word}
    {st1 st2 st1' : ByteEval.State}
    (hc : CoreMask st1.core st2.core) (hrip : st1.rip = st2.rip) (hfl : st1.flags = st2.flags)
    (h : ByteEval.step text textBase st1 = .ok st1') :
    ∃ st2', ByteEval.step text textBase st2 = .ok st2' ∧
      CoreMask st1'.core st2'.core ∧ st1'.rip = st2'.rip ∧ st1'.flags = st2'.flags := by
  unfold ByteEval.step at h ⊢
  dsimp only at h ⊢
  rw [← hrip]
  cases hd : Decode.decodeAt text (st1.rip - textBase).toNat with
  | some d =>
      rw [hd] at h
      cases d with
      | mk op len =>
          cases op with
          | op o args => exact execute_mask_lift hc hrip hfl h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (st1.rip - textBase).toNat with
      | none => rw [h512] at h; cases h
      | some d512 =>
          rw [h512] at h
          have setZmm_mask : ∀ (r : Zmm) (v : Vec512) (s1 s2 : Avx512State),
              CoreMask s1.core s2.core → s1.zmms = s2.zmms →
              CoreMask ({ (s1.setZmm r v).core with zmms := ByteEval.coreOfZmm (s1.setZmm r v).zmms })
                       ({ (s2.setZmm r v).core with zmms := ByteEval.coreOfZmm (s2.setZmm r v).zmms }) := by
            intro r v s1 s2 hcs hz
            simp only [Avx512State.setZmm]
            cases r.toXmm? with
            | none => exact ⟨hcs.regs, hcs.xmms, by rw [hz], hcs.mem⟩
            | some x => exact ⟨hcs.regs, by simp [Core.setXmm, hcs.xmms], by rw [hz], hcs.mem⟩
          cases d512 with
          | core instr len =>
              unfold ByteEval.executeAvx512 at h ⊢
              dsimp only at h ⊢
              rw [← hrip, ← hfl, ← hc.zmms]
              cases instr with
              | vmovdqu64Store addr src =>
                  simp only [Avx512State.execInstr, Avx512State.readZmm, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hw : Avx512.write512? st1.core.memory _ _ with
                  | error _ => rw [hw] at h; cases h
                  | ok m1' =>
                      rw [hw] at h; cases h
                      obtain ⟨hw2, hm'⟩ := write512?_mask hc.mem hw
                      rw [hw2]; exact ⟨_, rfl, ⟨rfl, hc.xmms, rfl, hm'⟩, rfl, rfl⟩
              | vmovdqa64Store addr src =>
                  have hev : addr.eval st1.core = addr.eval st2.core := by simp [MemAddr.eval, Core.readReg, hc.regs]
                  simp only [Avx512State.execInstr, Avx512State.readZmm, hev] at h ⊢
                  by_cases hal : ((addr.eval st2.core).toNat % 64 != 0) = true
                  · simp only [hal, ↓reduceIte] at h; cases h
                  · simp only [hal, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                    cases hw : Avx512.write512? st1.core.memory (addr.eval st2.core) _ with
                    | error _ => rw [hw] at h; cases h
                    | ok m1' =>
                        rw [hw] at h; cases h
                        obtain ⟨hw2, hm'⟩ := write512?_mask hc.mem hw
                        rw [hw2]; exact ⟨_, rfl, ⟨hc.regs, hc.xmms, rfl, hm'⟩, rfl, rfl⟩
              | vmovdqu64Load dst addr =>
                  simp only [Avx512State.execInstr, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hr : Avx512.read512? st1.core.memory _ with
                  | error _ => rw [hr] at h; cases h
                  | ok v =>
                      rw [hr] at h; cases h
                      rw [read512?_mask hc.mem hr]
                      exact ⟨_, rfl, setZmm_mask dst v _ _ hc rfl, rfl, rfl⟩
              | vmovdqa64Load dst addr =>
                  have hev : addr.eval st1.core = addr.eval st2.core := by simp [MemAddr.eval, Core.readReg, hc.regs]
                  simp only [Avx512State.execInstr, hev] at h ⊢
                  by_cases hal : ((addr.eval st2.core).toNat % 64 != 0) = true
                  · simp only [hal, ↓reduceIte] at h; cases h
                  · simp only [hal, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                    cases hr : Avx512.read512? st1.core.memory (addr.eval st2.core) with
                    | error _ => rw [hr] at h; cases h
                    | ok v =>
                        rw [hr] at h; cases h
                        rw [read512?_mask hc.mem hr]
                        exact ⟨_, rfl, setZmm_mask dst v _ _ hc rfl, rfl, rfl⟩
              | vpbroadcastqMem dst addr =>
                  simp only [Avx512State.execInstr, Avx512.read64U?, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hr : st1.core.memory.read? .w64 _ with
                  | error _ => rw [hr] at h; cases h
                  | ok v =>
                      rw [hr] at h; cases h
                      rw [read?_mask hc.mem hr]
                      exact ⟨_, rfl, setZmm_mask dst _ _ _ hc rfl, rfl, rfl⟩
              | vpbroadcastdMem dst addr =>
                  simp only [Avx512State.execInstr, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hr : Avx2.read32U? st1.core.memory _ with
                  | error _ => rw [hr] at h; cases h
                  | ok v =>
                      rw [hr] at h; cases h
                      rw [read32U?_mask hc.mem hr]
                      exact ⟨_, rfl, setZmm_mask dst _ _ _ hc rfl, rfl, rfl⟩
              | vpbroadcastbMem dst addr =>
                  simp only [Avx512State.execInstr, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hr : Avx2.read8U? st1.core.memory _ with
                  | error _ => rw [hr] at h; cases h
                  | ok v =>
                      rw [hr] at h; cases h
                      rw [read8U?_mask hc.mem hr]
                      exact ⟨_, rfl, setZmm_mask dst _ _ _ hc rfl, rfl, rfl⟩
              | vzeroupper =>
                  cases h; exact ⟨_, rfl, ⟨hc.regs, hc.xmms, rfl, hc.mem⟩, rfl, rfl⟩
              | _ =>
                  cases h; exact ⟨_, rfl, setZmm_mask _ _ _ _ hc rfl, rfl, rfl⟩
          | ext instr len =>
              unfold ByteEval.executeAvx512 at h ⊢
              dsimp only at h ⊢
              rw [← hrip, ← hfl, ← hc.zmms]
              cases instr with
              | vinserti64x2Mem dst src1 addr imm =>
                  simp only [execExtInstr, Avx512State.readZmm, MemAddr.eval, Core.readReg, hc.regs,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
                  cases hr : st1.core.memory.read128? _ with
                  | error _ => rw [hr] at h; cases h
                  | ok v =>
                      rw [hr] at h; cases h
                      rw [read128?_mask hc.mem hr]
                      exact ⟨_, rfl, setZmm_mask dst _ _ _ hc rfl, rfl, rfl⟩
              | vpbroadcastqGPR dst src =>
                  simp only [execExtInstr, Core.readReg, hc.regs] at h ⊢
                  cases h; exact ⟨_, rfl, setZmm_mask dst _ _ _ hc rfl, rfl, rfl⟩
              | _ =>
                  cases h; exact ⟨_, rfl, setZmm_mask _ _ _ _ hc rfl, rfl, rfl⟩

/-- Multi-step lifting of `ByteEval.run` from a permission-masked memory to the full memory. -/
theorem byteRun_mask_lift {text : ByteArray} {textBase : Word} :
    ∀ {fuel : Nat} {st1 st2 st1' : ByteEval.State},
      CoreMask st1.core st2.core → st1.rip = st2.rip → st1.flags = st2.flags →
      ByteEval.run text textBase fuel st1 = .ok st1' →
      ∃ st2', ByteEval.run text textBase fuel st2 = .ok st2' ∧
        CoreMask st1'.core st2'.core ∧ st1'.rip = st2'.rip ∧ st1'.flags = st2'.flags
  | 0, _, st2, _, hc, hrip, hfl, h => by
      simp [ByteEval.run] at h; subst h; exact ⟨st2, rfl, hc, hrip, hfl⟩
  | fuel + 1, st1, st2, st1', hc, hrip, hfl, h => by
      unfold ByteEval.run at h ⊢
      cases hs1 : ByteEval.step text textBase st1 with
      | error _ => simp [hs1, bind, Except.bind] at h
      | ok mid1 =>
          simp only [hs1, bind, Except.bind] at h
          obtain ⟨mid2, hs2, hcm, hrm, hfm⟩ := byteStep_mask_lift hc hrip hfl hs1
          rw [hs2]
          exact byteRun_mask_lift hcm hrm hfm h

end IxCC.X86.IxMP
