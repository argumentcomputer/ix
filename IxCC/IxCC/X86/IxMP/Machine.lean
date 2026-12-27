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

end IxCC.X86.IxMP
