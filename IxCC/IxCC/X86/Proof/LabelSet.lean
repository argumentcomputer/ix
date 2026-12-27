import IxCC.X86.IxMP.Machine

/-!
# Layout-Polymorphic Label Sets & Symbolic Assembly Blocks (`IxCC.X86.Proof.LabelSet`)

Port of Kraken's `Kraken/Layout.lean` + `Kraken/X64/LabelSet.lean` (MIT License,
Copyright (c) 2026 AeneasVerif; see `IxCC/IxCC/X86/Proof/NOTICE`) adapted to
`IxCC.X86.IxMP.FlatInstr` (covering scalar x86-64, ADX/BMI2, AVX-512, and
AVX-512-Ext instructions, plus symbolic `jmp`/`jcc`/`call` rel32 targets and
`nopPad` / `rawBytes` alignment blocks matching `IxCC.X86.IxMP.Emit`).

Enables verifying each function/kernel once under an abstract `[WellFormedLayout p]`
and composing multi-kernel bundles without manual byte-offset threading!
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86
open IxCC.X86.IxMP

/-! ## 1. Label Environment & Monotonicity Relation -/

abbrev Label := String

/-- Abstract label resolution environment mapping symbolic labels to 64-bit addresses. -/
class Labels where
  label? : Label → Option Word

/-- `L₁ ⊆ L₂` means every label resolved in `L₁` resolves to the exact same address in `L₂`. -/
instance : HasSubset Labels where
  Subset L₁ L₂ := ∀ l a, L₁.label? l = some a → L₂.label? l = some a

theorem Labels.subset_refl (L : Labels) : L ⊆ L := fun _ _ h => h

theorem Labels.subset_trans {L₁ L₂ L₃ : Labels} (h₁ : L₁ ⊆ L₂) (h₂ : L₂ ⊆ L₃) : L₁ ⊆ L₃ :=
  fun l a ha => h₂ l a (h₁ l a ha)

def Labels.label! [Labels] (l : Label) : Word :=
  match Labels.label? l with
  | some a => a
  | none => 0

@[simp] theorem Labels.label!_of_label? {_ : Labels} {l : Label} {a : Word}
    (h : Labels.label? l = some a) : Labels.label! l = a := by
  simp [Labels.label!, h]

theorem Labels.label!_mono {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂) {l : Label}
    (h : (L₁.label? l).isSome = true) :
    @Labels.label! L₁ l = @Labels.label! L₂ l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [Labels.label!_of_label? ha, Labels.label!_of_label? (hL l a ha)]

/-! ## 2. Symbolic Assembly Directives & Programs over `IxCC.X86.IxMP.FlatInstr` -/

/-- A layout-polymorphic symbolic assembly directive directly backed by `IxCC.X86.IxMP.FlatInstr`. -/
inductive AsmDirective where
  | flat (ins : FlatInstr)
  | label (name : Label)
  | jmp (target : Label)
  | jcc (cond : Condition) (target : Label)
  | call (target : Label)
  | nopPad (bytes : Nat)
  | rawBytes (bs : List UInt8)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A symbolic x86-64 program block (sequence of directives). -/
abbrev AsmProgram := List AsmDirective

namespace AsmDirective

def isLabel (lbl : Label) : AsmDirective → Bool
  | .label l => l == lbl
  | _ => false

/-- Exact encoded byte length of a directive (independent of final linked addresses because
`jmp`/`jcc`/`call` always use canonical fixed-width `rel32` encodings!). -/
def byteLen : AsmDirective → Nat
  | .flat ins => ins.encode.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5
  | .nopPad n => n
  | .rawBytes bs => bs.length

/-- Labels referenced by a directive. -/
def usedLabels : AsmDirective → List Label
  | .jmp t | .jcc _ t | .call t => [t]
  | .flat _ | .label _ | .nopPad _ | .rawBytes _ => []

/-- Whether a directive is structurally valid for machine-code decoding. -/
def valid : AsmDirective → Bool
  | .flat ins => ins.valid
  | .label _ | .jmp _ | .jcc _ _ | .call _ | .nopPad _ => true
  | .rawBytes _ => false

/-- Relative 32-bit signed displacement from `nextAddr` to `targetAddr`. -/
def rel32Word (nextAddr targetAddr : Word) : Word :=
  let diff : Int := Int.ofNat targetAddr.toNat - Int.ofNat nextAddr.toNat
  signExtend32 (Int32.ofInt diff).toUInt32

/-- Resolve a symbolic directive to a concrete list of `FlatInstr`s under `L` at address `curAddr`. -/
def resolveInstrs (L : Labels) (curAddr : Word) : AsmDirective → List FlatInstr
  | .flat ins => [ins]
  | .label _ => []
  | .jmp t =>
      let tgt := @Labels.label! L t
      [.scalar Op.jmpRel32 [.imm (rel32Word (curAddr + 5) tgt)]]
  | .jcc cond t =>
      let tgt := @Labels.label! L t
      [.scalar (Op.jccRel32 cond) [.imm (rel32Word (curAddr + 6) tgt)]]
  | .call t =>
      let tgt := @Labels.label! L t
      [.scalar Op.callRel32 [.imm (rel32Word (curAddr + 5) tgt)]]
  | .nopPad _ | .rawBytes _ => []

/-- Encode a single directive to raw x86-64 bytes under label environment `L` at `curAddr`. -/
def encodeWith (L : Labels) (curAddr : Word) : AsmDirective → List UInt8
  | .flat ins => ins.encode
  | .label _ => []
  | .jmp t =>
      let tgt := @Labels.label! L t
      Encode.encodeList Op.jmpRel32 [.imm (rel32Word (curAddr + 5) tgt)]
  | .jcc cond t =>
      let tgt := @Labels.label! L t
      Encode.encodeList (Op.jccRel32 cond) [.imm (rel32Word (curAddr + 6) tgt)]
  | .call t =>
      let tgt := @Labels.label! L t
      Encode.encodeList Op.callRel32 [.imm (rel32Word (curAddr + 5) tgt)]
  | .nopPad n => List.replicate n 0x90
  | .rawBytes bs => bs

theorem encodeList_jmpRel32_len (w : Word) :
    (Encode.encodeList Op.jmpRel32 [.imm w]).length = 5 := rfl

theorem encodeList_callRel32_len (w : Word) :
    (Encode.encodeList Op.callRel32 [.imm w]).length = 5 := rfl

theorem encodeList_jccRel32_len (cond : Condition) (w : Word) :
    (Encode.encodeList (Op.jccRel32 cond) [.imm w]).length = 6 := by
  cases cond <;> rfl

/-- `encodeWith` ALWAYS emits exact `d.byteLen` bytes regardless of label addresses! -/
theorem encodeWith_length (L : Labels) (curAddr : Word) (d : AsmDirective) :
    (d.encodeWith L curAddr).length = d.byteLen := by
  cases d with
  | flat ins => rfl
  | label _ => rfl
  | jmp _ => exact encodeList_jmpRel32_len _
  | jcc cond _ => exact encodeList_jccRel32_len cond _
  | call _ => exact encodeList_callRel32_len _
  | nopPad n => simp [encodeWith, byteLen]
  | rawBytes bs => rfl

theorem byteLen_pos_of_nonLabel {d : AsmDirective}
    (h : match d with | .label _ => False | .nopPad 0 => False | .rawBytes [] => False | _ => True) :
    0 < d.byteLen := by
  cases d with
  | flat ins => exact flatInstr_encode_length_pos ins
  | label _ => exact h.elim
  | jmp _ => exact Nat.succ_pos 4
  | jcc _ _ => exact Nat.succ_pos 5
  | call _ => exact Nat.succ_pos 4
  | nopPad n =>
      cases n with
      | zero => exact h.elim
      | succ k => exact Nat.succ_pos k
  | rawBytes bs =>
      cases bs with
      | nil => exact h.elim
      | cons _ _ => exact Nat.succ_pos _

end AsmDirective

namespace AsmProgram

/-- Total encoded byte size of a symbolic program. -/
def byteSize (p : AsmProgram) : Nat :=
  (p.map AsmDirective.byteLen).sum

@[simp] theorem byteSize_nil : byteSize [] = 0 := rfl

@[simp] theorem byteSize_cons (d : AsmDirective) (p : AsmProgram) :
    byteSize (d :: p) = d.byteLen + byteSize p := rfl

theorem byteSize_append (p₁ p₂ : AsmProgram) :
    byteSize (p₁ ++ p₂) = byteSize p₁ + byteSize p₂ := by
  simp [byteSize, List.map_append, List.sum_append]

/-- Byte offset of directive `k` within `p`. -/
def offsetOf (p : AsmProgram) (k : Nat) : Nat :=
  byteSize (p.take k)

@[simp] theorem offsetOf_zero (p : AsmProgram) : offsetOf p 0 = 0 := rfl

theorem offsetOf_length (p : AsmProgram) : offsetOf p p.length = byteSize p := by
  simp [offsetOf]

theorem offsetOf_succ {p : AsmProgram} {k : Nat} {d : AsmDirective} (hd : p[k]? = some d) :
    offsetOf p (k + 1) = offsetOf p k + d.byteLen := by
  simp [offsetOf, List.take_add_one, hd, byteSize_append]

theorem offsetOf_le_byteSize (p : AsmProgram) (k : Nat) : offsetOf p k ≤ byteSize p := by
  calc p.offsetOf k
      = byteSize (p.take k) := rfl
    _ ≤ byteSize (p.take k) + byteSize (p.drop k) := Nat.le_add_right _ _
    _ = byteSize (p.take k ++ p.drop k) := (byteSize_append _ _).symm
    _ = byteSize p := by rw [List.take_append_drop]

/-- All labels defined inside `p`. -/
def labels (p : AsmProgram) : List Label :=
  p.filterMap fun
    | .label l => some l
    | _ => none

/-- All labels referenced by instructions inside `p`. -/
def usedLabels (p : AsmProgram) : List Label :=
  p.flatMap AsmDirective.usedLabels

/-- `p` is `LabelClosed` iff every label referenced inside `p` is defined inside `p`
(Kraken's `Program.LabelClosed`). -/
abbrev LabelClosed (p : AsmProgram) : Prop :=
  ∀ l ∈ p.usedLabels, l ∈ p.labels

/-- Decidable check for `LabelClosed` (dischargeable by `decide +kernel`). -/
def isLabelClosed (p : AsmProgram) : Bool :=
  p.usedLabels.all fun l => p.labels.contains l

theorem labelClosed_of_bool {p : AsmProgram} (h : p.isLabelClosed = true) : p.LabelClosed := by
  intro l hl
  have h1 := List.all_eq_true.mp h l hl
  exact List.contains_iff_mem.mp h1

theorem labels_append (p₁ p₂ : AsmProgram) :
    (p₁ ++ p₂).labels = p₁.labels ++ p₂.labels := by
  simp [labels, List.filterMap_append]

theorem usedLabels_append (p₁ p₂ : AsmProgram) :
    (p₁ ++ p₂).usedLabels = p₁.usedLabels ++ p₂.usedLabels := by
  simp [usedLabels, List.flatMap_append]

theorem mem_labels_iff {p : AsmProgram} {l : Label} :
    l ∈ p.labels ↔ AsmDirective.label l ∈ p := by
  induction p with
  | nil => simp [labels]
  | cons d ds ih =>
      cases d with
      | label l' =>
          simp only [labels, List.filterMap_cons, List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (ih.mp h)
          · rintro (h | h)
            · cases h; exact Or.inl rfl
            · exact Or.inr (ih.mpr h)
      | _ =>
          simp only [labels, List.filterMap_cons, List.mem_cons]
          constructor
          · intro h; exact Or.inr (ih.mp h)
          · rintro (h | h)
            · cases h
            · exact ih.mpr h

/-- Encode an `AsmProgram` starting at address `curAddr` under label map `L`. -/
def encodeFrom (L : Labels) : Word → AsmProgram → List UInt8
  | _, [] => []
  | curAddr, d :: rest =>
      d.encodeWith L curAddr ++ encodeFrom L (curAddr + UInt64.ofNat d.byteLen) rest

theorem encodeFrom_length (L : Labels) (curAddr : Word) (p : AsmProgram) :
    (encodeFrom L curAddr p).length = p.byteSize := by
  induction p generalizing curAddr with
  | nil => rfl
  | cons d rest ih =>
      simp only [encodeFrom, List.length_append, AsmDirective.encodeWith_length, byteSize_cons, ih]

theorem encodeFrom_append (L : Labels) (curAddr : Word) (p₁ p₂ : AsmProgram) :
    encodeFrom L curAddr (p₁ ++ p₂) =
      encodeFrom L curAddr p₁ ++ encodeFrom L (curAddr + UInt64.ofNat p₁.byteSize) p₂ := by
  induction p₁ generalizing curAddr with
  | nil => simp [encodeFrom]
  | cons d rest ih =>
      simp only [List.cons_append, encodeFrom, List.append_assoc, byteSize_cons]
      congr 1
      rw [ih (curAddr + UInt64.ofNat d.byteLen), UInt64.add_assoc, UInt64.ofNat_add]

/-- Convert a pure scalar `(Op × List Arg)` list into an `AsmProgram` (always `LabelClosed`). -/
def ofScalarRows (rows : List (Op × List Arg)) : AsmProgram :=
  rows.map fun p => .flat (.scalar p.1 p.2)

/-- Convert a `List FlatInstr` into an `AsmProgram` (always `LabelClosed`). -/
def ofFlatInstrs (prog : List FlatInstr) : AsmProgram :=
  prog.map AsmDirective.flat

/-- Convert an `IxMP.AsmItem` list directly into an `AsmProgram`. -/
def ofAsmItems (items : List AsmItem) : AsmProgram :=
  items.map fun
    | .flat ins => .flat ins
    | .label l => .label l
    | .jmp t => .jmp t
    | .jcc c t => .jcc c t

theorem ofScalarRows_labelClosed (rows : List (Op × List Arg)) :
    (ofScalarRows rows).LabelClosed := by
  intro l hl
  simp only [ofScalarRows, usedLabels, List.mem_flatMap, List.mem_map] at hl
  obtain ⟨_, ⟨_, _, rfl⟩, h2⟩ := hl
  cases h2

theorem ofFlatInstrs_labelClosed (prog : List FlatInstr) :
    (ofFlatInstrs prog).LabelClosed := by
  intro l hl
  simp only [ofFlatInstrs, usedLabels, List.mem_flatMap, List.mem_map] at hl
  obtain ⟨_, ⟨_, _, rfl⟩, h2⟩ := hl
  cases h2

theorem encodeFrom_ofScalarRows (L : Labels) (curAddr : Word) (rows : List (Op × List Arg)) :
    encodeFrom L curAddr (ofScalarRows rows) = Encode.encodeRowsList rows := by
  induction rows generalizing curAddr with
  | nil => rfl
  | cons p rest ih =>
      change Encode.encodeList p.1 p.2 ++ encodeFrom L _ (ofScalarRows rest) =
        Encode.encodeList p.1 p.2 ++ Encode.encodeRowsList rest
      rw [ih]

theorem encodeFrom_ofFlatInstrs (L : Labels) (curAddr : Word) (prog : List FlatInstr) :
    encodeFrom L curAddr (ofFlatInstrs prog) = encodeFlatList prog := by
  induction prog generalizing curAddr with
  | nil => rfl
  | cons ins rest ih =>
      change ins.encode ++ encodeFrom L _ (ofFlatInstrs rest) =
        ins.encode ++ encodeFlatList rest
      rw [ih]

end AsmProgram

/-! ## 3. Layout-Polymorphic Placement (`Layout` & `WellFormedLayout`) -/

/-- A placement of `p` at base address `start`. -/
class Layout (p : AsmProgram) where
  start : Word

/-- A well-formed placement of `p`: fits within signed-`rel32` bounds (`byteSize < 2^31`),
does not wrap 64-bit address space, and has duplicate-free labels. -/
class WellFormedLayout (p : AsmProgram) extends Layout p where
  size_lt : p.byteSize < 2 ^ 31
  no_wrap : start.toNat + p.byteSize < 2 ^ 64
  unique_labels : p.labels.Nodup

namespace Layout

/-- Address of the `k`-th directive of `p` under layout `l`. -/
def addrOf (p : AsmProgram) [l : Layout p] (k : Nat) : Word :=
  l.start + UInt64.ofNat (p.offsetOf k)

@[simp] theorem addrOf_zero (p : AsmProgram) [l : Layout p] :
    addrOf p 0 = l.start := by
  simp [addrOf]

theorem addrOf_length (p : AsmProgram) [l : Layout p] :
    addrOf p p.length = l.start + UInt64.ofNat p.byteSize := by
  simp [addrOf, AsmProgram.offsetOf_length]

theorem addrOf_succ (p : AsmProgram) [l : Layout p] {k : Nat} {d : AsmDirective}
    (hd : p[k]? = some d) :
    addrOf p (k + 1) = addrOf p k + UInt64.ofNat d.byteLen := by
  simp [addrOf, AsmProgram.offsetOf_succ hd, UInt64.add_assoc, UInt64.ofNat_add]

/-- Concrete label map induced by `p` and its placement `l`. -/
@[instance_reducible]
def toLabels (p : AsmProgram) [l : Layout p] : Labels where
  label? lbl :=
    (p.findIdx? (AsmDirective.isLabel lbl)).map (addrOf p)

/-- Prefix sub-layout of `p₁` inside `p₁ ++ p₂`. -/
@[instance_reducible]
def take (p₁ : AsmProgram) {p₂ : AsmProgram} [l : Layout (p₁ ++ p₂)] : Layout p₁ where
  start := l.start

/-- Suffix sub-layout of `p₂` inside `p₁ ++ p₂`. -/
@[instance_reducible]
def drop (p₁ : AsmProgram) {p₂ : AsmProgram} [l : Layout (p₁ ++ p₂)] : Layout p₂ where
  start := l.start + UInt64.ofNat p₁.byteSize

/-- Encoded raw byte array of `p` placed at `l.start` with its own labels. -/
def encodeBytes (p : AsmProgram) [l : Layout p] : ByteArray :=
  ⟨(AsmProgram.encodeFrom (toLabels p) l.start p).toArray⟩

/-- Concrete label lookup at a known index `k`. -/
theorem label?_eq_some_addrOf {p : AsmProgram} [l : Layout p] {lbl : Label} {k : Nat}
    (hk : p.findIdx? (AsmDirective.isLabel lbl) = some k) :
    (toLabels p).label? lbl = some (addrOf p k) := by
  change (p.findIdx? (AsmDirective.isLabel lbl)).map (addrOf p) = some (addrOf p k)
  rw [hk]; rfl

theorem label?_isSome_of_mem {p : AsmProgram} [l : Layout p] {lbl : Label}
    (h : lbl ∈ p.labels) : ((toLabels p).label? lbl).isSome = true := by
  have hmem := AsmProgram.mem_labels_iff.mp h
  have hex : ∃ d ∈ p, AsmDirective.isLabel lbl d = true :=
    ⟨.label lbl, hmem, by simp [AsmDirective.isLabel]⟩
  have hsome : (p.findIdx? (AsmDirective.isLabel lbl)).isSome = true :=
    List.findIdx?_isSome.trans (List.any_eq_true.mpr hex)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  rw [label?_eq_some_addrOf hk]; rfl

theorem addrOf_take (p₁ p₂ : AsmProgram) [l : Layout (p₁ ++ p₂)] {k : Nat} (hk : k ≤ p₁.length) :
    @addrOf p₁ (l.take p₁) k = @addrOf (p₁ ++ p₂) l k := by
  change l.start + UInt64.ofNat (AsmProgram.byteSize (p₁.take k)) =
    l.start + UInt64.ofNat (AsmProgram.byteSize ((p₁ ++ p₂).take k))
  rw [List.take_append_of_le_length hk]

theorem addrOf_drop (p₁ p₂ : AsmProgram) [l : Layout (p₁ ++ p₂)] (k : Nat) :
    @addrOf p₂ (l.drop p₁) k = @addrOf (p₁ ++ p₂) l (p₁.length + k) := by
  change (l.start + UInt64.ofNat p₁.byteSize) + UInt64.ofNat (AsmProgram.byteSize (p₂.take k)) =
    l.start + UInt64.ofNat (AsmProgram.byteSize ((p₁ ++ p₂).take (p₁.length + k)))
  have htake : (p₁ ++ p₂).take (p₁.length + k) = p₁ ++ p₂.take k := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [htake, AsmProgram.byteSize_append, UInt64.add_assoc, UInt64.ofNat_add]

theorem addrOf_take_length (p₁ p₂ : AsmProgram) [l : Layout (p₁ ++ p₂)] :
    @addrOf p₁ (l.take p₁) p₁.length = (l.drop p₁).start := by
  change l.start + UInt64.ofNat (p₁.offsetOf p₁.length) = l.start + UInt64.ofNat p₁.byteSize
  rw [AsmProgram.offsetOf_length]

end Layout

namespace WellFormedLayout

/-- Prefix well-formed sub-layout of `p₁` inside `p₁ ++ p₂`. -/
@[instance_reducible]
def take (p₁ : AsmProgram) {p₂ : AsmProgram} [l : WellFormedLayout (p₁ ++ p₂)] :
    WellFormedLayout p₁ where
  start := l.start
  size_lt := by have := l.size_lt; rw [AsmProgram.byteSize_append] at this; omega
  no_wrap := by have := l.no_wrap; rw [AsmProgram.byteSize_append] at this; omega
  unique_labels := by
    have hu := l.unique_labels
    rw [AsmProgram.labels_append, List.nodup_append] at hu
    exact hu.1

/-- Suffix well-formed sub-layout of `p₂` inside `p₁ ++ p₂`. -/
@[instance_reducible]
def drop (p₁ : AsmProgram) {p₂ : AsmProgram} [l : WellFormedLayout (p₁ ++ p₂)] :
    WellFormedLayout p₂ where
  start := l.start + UInt64.ofNat p₁.byteSize
  size_lt := by have := l.size_lt; rw [AsmProgram.byteSize_append] at this; omega
  no_wrap := by
    have hnw := l.no_wrap
    have hsl := l.size_lt
    rw [AsmProgram.byteSize_append] at hnw hsl
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  unique_labels := by
    have hu := l.unique_labels
    rw [AsmProgram.labels_append, List.nodup_append] at hu
    exact hu.2.1

end WellFormedLayout

/-- Exact signed 32-bit relative jump target resolution inside any `WellFormedLayout`:
`addrOf p kCur + rel32Word (addrOf p kCur) (addrOf p kTgt) = addrOf p kTgt`! -/
theorem Layout.addrOf_add_rel32 {p : AsmProgram} [l : WellFormedLayout p] (kCur kTgt : Nat) :
    Layout.addrOf p kCur + AsmDirective.rel32Word (Layout.addrOf p kCur) (Layout.addrOf p kTgt) =
      Layout.addrOf p kTgt := by
  have hcurLe : p.offsetOf kCur ≤ p.byteSize := AsmProgram.offsetOf_le_byteSize p kCur
  have htgtLe : p.offsetOf kTgt ≤ p.byteSize := AsmProgram.offsetOf_le_byteSize p kTgt
  have hcurLt : p.offsetOf kCur < 2 ^ 31 := Nat.lt_of_le_of_lt hcurLe l.size_lt
  have htgtLt : p.offsetOf kTgt < 2 ^ 31 := Nat.lt_of_le_of_lt htgtLe l.size_lt
  have hcurNo : l.start.toNat + p.offsetOf kCur < 2 ^ 64 := by have := l.no_wrap; omega
  have htgtNo : l.start.toNat + p.offsetOf kTgt < 2 ^ 64 := by have := l.no_wrap; omega
  have hcurNat : (Layout.addrOf p kCur).toNat = l.start.toNat + p.offsetOf kCur := by
    unfold Layout.addrOf
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show p.offsetOf kCur < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hcurNo]
  have htgtNat : (Layout.addrOf p kTgt).toNat = l.start.toNat + p.offsetOf kTgt := by
    unfold Layout.addrOf
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show p.offsetOf kTgt < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt htgtNo]
  unfold AsmDirective.rel32Word signExtend32
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, hcurNat, htgtNat]
  let d : Int := ((l.start.toNat + p.offsetOf kTgt : Nat) : Int) - ((l.start.toNat + p.offsetOf kCur : Nat) : Int)
  let v32 : UInt32 := (Int32.ofInt d).toUInt32
  have hv_toNat : v32.toNat = (d % (2 ^ 32 : Int)).toNat := by
    change (BitVec.ofInt 32 d).toNat = _
    rw [BitVec.toNat_ofInt]
    rfl
  by_cases hge : p.offsetOf kCur ≤ p.offsetOf kTgt
  · have hmod : d % (2 ^ 32 : Int) = ((p.offsetOf kTgt - p.offsetOf kCur : Nat) : Int) := by
      dsimp only [d]; omega
    have hv : v32.toNat = p.offsetOf kTgt - p.offsetOf kCur := by rw [hv_toNat, hmod]; rfl
    have hlt : v32 < 0x80000000 := by
      apply UInt32.lt_iff_toNat_lt.mpr; rw [hv]; change _ < 2 ^ 31; omega
    change ((l.start.toNat + p.offsetOf kCur) +
      (if v32 < 0x80000000 then v32.toUInt64 else v32.toUInt64 ||| 0xffffffff00000000).toNat) % 2 ^ 64 =
      l.start.toNat + p.offsetOf kTgt
    rw [ite_eq_left hlt, UInt32.toNat_toUInt64, hv,
        show l.start.toNat + p.offsetOf kCur + (p.offsetOf kTgt - p.offsetOf kCur) =
          l.start.toNat + p.offsetOf kTgt by omega,
        Nat.mod_eq_of_lt htgtNo]
  · have hmod : d % (2 ^ 32 : Int) = ((2 ^ 32 - (p.offsetOf kCur - p.offsetOf kTgt) : Nat) : Int) := by
      dsimp only [d]; omega
    have hv : v32.toNat = 2 ^ 32 - (p.offsetOf kCur - p.offsetOf kTgt) := by rw [hv_toNat, hmod]; rfl
    have hnotlt : ¬ (v32 < 0x80000000) := by
      intro hc; have h1 := UInt32.lt_iff_toNat_lt.mp hc; rw [hv] at h1; change _ < 2 ^ 31 at h1; omega
    change ((l.start.toNat + p.offsetOf kCur) +
      (if v32 < 0x80000000 then v32.toUInt64 else v32.toUInt64 ||| 0xffffffff00000000).toNat) % 2 ^ 64 =
      l.start.toNat + p.offsetOf kTgt
    rw [ite_eq_right hnotlt]
    have hor : (v32.toUInt64 ||| 0xffffffff00000000).toNat = 2 ^ 64 - (p.offsetOf kCur - p.offsetOf kTgt) := by
      have hv_lt : v32.toUInt64.toNat < 2 ^ 32 := by rw [UInt32.toNat_toUInt64, hv]; omega
      have hshift : (0xffffffff00000000 : UInt64).toNat = (2 ^ 32 - 1) * 2 ^ 32 := rfl
      rw [UInt64.toNat_or]
      have hdisj : v32.toUInt64.toNat ||| (0xffffffff00000000 : UInt64).toNat =
          v32.toUInt64.toNat + (0xffffffff00000000 : UInt64).toNat := by
        apply Nat.eq_of_testBit_eq; intro bit
        rw [Nat.testBit_or, hshift, Nat.mul_comm (2 ^ 32 - 1) (2 ^ 32),
            Nat.add_comm v32.toUInt64.toNat (2 ^ 32 * (2 ^ 32 - 1)),
            Nat.testBit_two_pow_mul_add _ hv_lt, Nat.testBit_two_pow_mul]
        by_cases hb : bit < 32
        · have hge' : ¬ (32 ≤ bit) := by omega
          simp [hb, hge']
        · have hge' : 32 ≤ bit := by omega
          have hlt2 : v32.toNat < 2 ^ bit := by
            rw [← UInt32.toNat_toUInt64]
            exact Nat.lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by decide) hge')
          simp [hb, hge', Nat.testBit_lt_two_pow hlt2]
      rw [hdisj, UInt32.toNat_toUInt64, hv, hshift]; omega
    rw [hor, show l.start.toNat + p.offsetOf kCur + (2 ^ 64 - (p.offsetOf kCur - p.offsetOf kTgt)) =
        (l.start.toNat + p.offsetOf kTgt) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt htgtNo]

end IxCC.X86.Proof
