import IxCCAiur.WitnessIO
import IxCCAiur.Backward
import Aiur.Library.Bytes.Correctness
import Batteries.Tactic.OpenPrivate

/-! # Certified Existential Witness-Stream Soundness Proofs (`IxCCAiur.WitnessIOProofs`)

Operational `EvalFn` / `EvalFnN` soundness, completeness, and NP existential wrapper
theorems for the `StarkIO`, `KzgIO`, and `IxVMIO` modules defined in `IxCCAiur.WitnessIO`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.WitnessIO

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn vE litE letE seqE matchE callE addE subE assertion
   hasDoubleColon qualifyName qualifyExprF isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.TypedGadgets (evalExpr_call3_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable checkNoFunction_sound checkMap_sound
   checkTable_sound worldHasFn_of_check)
open IxCC.AiurBackend.Backward
  (BytesRep EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv evalExprN_literal_inv
   evalExprN_var_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_call_inv evalExprN_store_inv evalExprN_binary_inv)
open IxCC.AiurBackend.Blake3Spec
  (byteStreamEnum bv w4 wv w4_eq_wv bv_ofNat byte_lt toNat_ofNat_lt
   evalExpr_match_inv selectArm_nil_inv selectArm_cons_inv evalExpr_store_inv
   evalExpr_let_array4_inv)

open private listNilE listConsE starkIoRead1Arm starkIoRead8Arm starkIoReadStreamBody kzgReadWordsBody kzgSizedChannelBody kzgReadWordsStreamBody kzgReadStreamBody checkFnBody witnessLetChain ixvmReadByteE ixvmByteVar ixvmU8Var ixvmHintBytesFrom ixvmValidatePairsFrom ixvmConsChainFrom ixvmReadTailArm ixvmReadTail4Body ixvmReadChunksBody ixvmReadByteStreamBody ixvmReadStreamBody ixvmReadClaimBody ixvmReadInfoBody ixvmReadTagBody ixvmStreamConsBody ixvmStreamStepBody ixvmStreamCons2Body ixvmStreamCons4Body ixvmUnpackWord4 ixvmWithKey32 ixvmReadInfoWordsBody ixvmReadTagWordsBody ixvmAddrByteVar ixvmAddrRestVar ixvmAddressToStreamAux ixvmStreamToAddr32Aux addrByteVar addrRestVar dataByteListToAddr32BodyAux fields32ToDataByteListAux objByteListToAddr32BodyAux fields32ToObjByteListAux addrPtrByteVar addrPtrRestVar objSpineToAddr32BodyAux fields32ToObjSpineAux from IxCCAiur.WitnessIO

theorem isValidByteList_nil : isValidByteList [] := by
  intro b hb; cases hb

theorem isValidByteList_cons {b : Nat} {bs : List Nat} (hb : b < 256)
    (hbs : isValidByteList bs) : isValidByteList (b :: bs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hb
  · exact hbs x hx'

theorem isValidByteList_ofUInt8List (bs : List UInt8) :
    isValidByteList (bs.map UInt8.toNat) := by
  intro b hb
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
  exact u.toNat_lt

section Representations

variable {F : Type} [Field F]

theorem WordListRel.mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {ws : List UInt32} {ptr : SourceValue F} (hr : WordListRel h₁ ws ptr) :
    WordListRel h₂ ws ptr :=
  Aiur.Library.List.repList_heapMono₂ wordStreamEnum (fun _ _ _ _ _ h => h) ext hr

theorem WordListRel.allocNil (h : Heap F) :
    WordListRel (h ++ [.construct wordStreamEnum "Nil" []]) []
      (.ptr (.enum wordStreamEnum) h.length) :=
  .nil (by simp)

theorem WordListRel.allocCons {h : Heap F} {w : UInt32} {ws : List UInt32}
    {tailPtr : SourceValue F} (htail : WordListRel h ws tailPtr) :
    WordListRel (h ++ [.construct wordStreamEnum "Cons" [wv w, tailPtr]]) (w :: ws)
      (.ptr (.enum wordStreamEnum) h.length) :=
  .cons (by simp) rfl (htail.mono (Heap.Extends.snoc h _))

theorem KzgInputRel.mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {bs : List UInt8} {v : SourceValue F} (hr : KzgInputRel h₁ bs v) :
    KzgInputRel h₂ bs v := by
  obtain ⟨ws, off, ptr, hoff, rfl, hws, rfl⟩ := hr
  exact ⟨ws, off, ptr, hoff, rfl, hws.mono ext, rfl⟩

theorem DataByteListRel.mono {enumName nilCtor consCtor : String}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {bs : List UInt8} {v : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h₁ bs v) :
    DataByteListRel enumName nilCtor consCtor h₂ bs v := by
  induction hr with
  | nil => exact .nil
  | cons atAddr _ ih => exact .cons (ext.getElem?_eq atAddr) ih

/-- `DataByteListRel "Prog::Bytes" "Nil" "Cons"` coincides with `Backward.BytesRep`. -/
theorem dataByteListRel_iff_bytesRep {be : String} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} :
    DataByteListRel be "Nil" "Cons" h bs v ↔ BytesRep be h bs v := by
  constructor
  · intro hr
    induction hr with
    | nil => exact .nil
    | cons atAddr _ ih => exact .cons atAddr ih
  · intro hr
    induction hr with
    | nil => exact .nil
    | cons atAddr _ ih => exact .cons atAddr ih

/-! ### Computable `byteListDecode` for `Bytes::Stream` and `Prog::D<id>` / `Prog::Bytes` -/

/-- Soundness of `byteStreamDecode`: any decoded `bs` satisfies `ByteStreamRel` and
`isValidByteList`, provided `toNat` is a right inverse of `Nat.cast` below `256`. -/
theorem byteStreamDecode_sound {toNat : F → Nat}
    (hCast : ∀ x : F, toNat x < 256 → ((toNat x : Nat) : F) = x)
    {h : Heap F} :
    ∀ {fuel : Nat} {v : SourceValue F} {bs : List UInt8},
      byteStreamDecode toNat h fuel v = some bs →
      ByteStreamRel h bs v ∧ isValidByteList (bs.map UInt8.toNat)
  | 0, _, _, hdec => by simp [byteStreamDecode] at hdec
  | fuel + 1, v, bs, hdec => by
    cases v with
    | ptr ty addr =>
      cases ty with
      | «enum» en =>
        simp only [byteStreamDecode] at hdec
        split at hdec
        · next hen =>
          have henEq : en = byteStreamEnum := beq_iff_eq.mp hen
          subst henEq
          cases hcell : h[addr]? with
          | none => simp [hcell] at hdec
          | some cell =>
            rw [hcell] at hdec
            cases cell with
            | construct en' ctor args =>
              cases args with
              | nil =>
                by_cases hnil : ctor = "Nil"
                · subst hnil
                  simp only at hdec
                  split at hdec
                  · next hen' =>
                    have hEq : en' = byteStreamEnum := beq_iff_eq.mp hen'
                    subst hEq
                    cases hdec
                    exact ⟨.nil hcell, isValidByteList_nil⟩
                  · simp at hdec
                · cases ctor; simp [hnil] at hdec
              | cons a rest =>
                cases rest with
                | nil =>
                  cases ctor; simp at hdec
                | cons tailPtr rest2 =>
                  cases rest2 with
                  | cons _ _ => cases ctor; simp at hdec
                  | nil =>
                    cases a with
                    | field x =>
                      by_cases hcons : ctor = "Cons"
                      · subst hcons
                        simp only at hdec
                        split at hdec
                        · next hen' =>
                          have hEq : en' = byteStreamEnum := beq_iff_eq.mp hen'
                          subst hEq
                          split at hdec
                          · next hlt =>
                            cases ht : byteStreamDecode toNat h fuel tailPtr with
                            | none => simp [ht] at hdec
                            | some tail =>
                              rw [ht] at hdec
                              simp only [Option.map_some, Option.some.injEq] at hdec
                              subst hdec
                              obtain ⟨htRel, _⟩ := byteStreamDecode_sound hCast ht
                              have hbx : (bv (UInt8.ofNat (toNat x)) : SourceValue F) = .field x := by
                                rw [bv_ofNat hlt, hCast x hlt]
                              have hRel : ByteStreamRel h (UInt8.ofNat (toNat x) :: tail)
                                  (.ptr (.enum byteStreamEnum) addr) :=
                                .cons hcell (by rw [Aiur.Library.RepU8]; exact hbx.symm) htRel
                              exact ⟨hRel, isValidByteList_ofUInt8List _⟩
                          · simp at hdec
                        · simp at hdec
                      · cases ctor; simp [hcons] at hdec
                    | tuple _ | ptr _ _ | construct _ _ _ =>
                      cases ctor; simp at hdec
            | field _ | tuple _ | ptr _ _ => simp at hdec
        · simp at hdec
      | field | tuple _ | ptr _ => simp [byteStreamDecode] at hdec
    | field _ | tuple _ | construct _ _ _ => simp [byteStreamDecode] at hdec

/-- Soundness of `dataByteListDecode`: any decoded `bs` satisfies `DataByteListRel` and
`isValidByteList`, provided `toNat` is a right inverse of `Nat.cast` below `256`. -/
theorem dataByteListDecode_sound {enumName nilCtor consCtor : String} {toNat : F → Nat}
    (hCast : ∀ x : F, toNat x < 256 → ((toNat x : Nat) : F) = x)
    {h : Heap F} :
    ∀ {fuel : Nat} {v : SourceValue F} {bs : List UInt8},
      dataByteListDecode enumName nilCtor consCtor toNat h fuel v = some bs →
      DataByteListRel enumName nilCtor consCtor h bs v ∧ isValidByteList (bs.map UInt8.toNat)
  | 0, _, _, hdec => by simp [dataByteListDecode] at hdec
  | fuel + 1, v, bs, hdec => by
    cases v with
    | construct en ctor args =>
      cases args with
      | nil =>
        simp only [dataByteListDecode] at hdec
        split at hdec
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, rfl⟩ := hcond
          cases hdec
          exact ⟨.nil, isValidByteList_nil⟩
        · simp at hdec
      | cons a rest =>
        cases rest with
        | nil => simp [dataByteListDecode] at hdec
        | cons tail rest2 =>
          cases rest2 with
          | cons _ _ => simp [dataByteListDecode] at hdec
          | nil =>
            cases a with
            | field x =>
              cases tail with
              | ptr ty addr =>
                cases ty with
                | «enum» enTail =>
                  simp only [dataByteListDecode] at hdec
                  split at hdec
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
                    split at hdec
                    · next hlt =>
                      cases hcell : h[addr]? with
                      | none => simp [hcell] at hdec
                      | some tailVal =>
                        simp only [hcell] at hdec
                        cases ht : dataByteListDecode enTail nilCtor ctor toNat h fuel tailVal with
                        | none => simp [ht] at hdec
                        | some tailBs =>
                          simp only [ht, Option.map_some, Option.some.injEq] at hdec
                          subst hdec
                          obtain ⟨htRel, _⟩ := dataByteListDecode_sound hCast ht
                          have hx : ((UInt8.ofNat (toNat x)).toNat : F) = x := by
                            rw [toNat_ofNat_lt hlt, hCast x hlt]
                          have hCons : DataByteListRel enTail nilCtor ctor h
                              (UInt8.ofNat (toNat x) :: tailBs)
                              (.construct enTail ctor [.field ((UInt8.ofNat (toNat x)).toNat : F), .ptr (.enum enTail) addr]) :=
                            .cons hcell htRel
                          rw [hx] at hCons
                          exact ⟨hCons, isValidByteList_ofUInt8List _⟩
                    · simp at hdec
                  · simp at hdec
                | field | tuple _ | ptr _ => simp [dataByteListDecode] at hdec
              | field _ | tuple _ | construct _ _ _ => simp [dataByteListDecode] at hdec
            | tuple _ | ptr _ _ | construct _ _ _ => simp [dataByteListDecode] at hdec
    | field _ | tuple _ | ptr _ _ => simp [dataByteListDecode] at hdec

/-- Unified soundness of `byteListDecode` for both `Bytes::Stream` and `Prog::D<id>`. -/
theorem byteListDecode_sound {enumName nilCtor consCtor : String} {toNat : F → Nat}
    (hCast : ∀ x : F, toNat x < 256 → ((toNat x : Nat) : F) = x)
    {h : Heap F} {fuel : Nat} {v : SourceValue F} {bs : List UInt8}
    (hdec : byteListDecode enumName nilCtor consCtor toNat h fuel v = some bs) :
    (ByteStreamRel h bs v ∨ DataByteListRel enumName nilCtor consCtor h bs v) ∧
    isValidByteList (bs.map UInt8.toNat) := by
  cases v with
  | ptr _ _ =>
    obtain ⟨hr, hv⟩ := byteStreamDecode_sound hCast hdec
    exact ⟨.inl hr, hv⟩
  | construct _ _ _ =>
    obtain ⟨hr, hv⟩ := dataByteListDecode_sound hCast hdec
    exact ⟨.inr hr, hv⟩
  | field _ | tuple _ => simp [byteListDecode] at hdec

end Representations

/-- Completeness of `byteStreamDecode` over any prime field `ZMod p` with `256 ≤ p`. -/
theorem byteStreamDecode_complete {p : Nat} [Fact (Nat.Prime p)] (hp : 256 ≤ p)
    {h : Heap (ZMod p)} {bs : List UInt8} {v : SourceValue (ZMod p)}
    (hr : ByteStreamRel h bs v) :
    ∀ {fuel : Nat}, bs.length < fuel → byteStreamDecode ZMod.val h fuel v = some bs := by
  induction hr with
  | @nil addr hcell =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      simp [byteStreamDecode, hcell]
  | @cons b bs addr headVal tailPtr hcell hhead _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hheadEq : headVal = Value.field (b.toNat : ZMod p) := hhead
      subst hheadEq
      have hbLt : b.toNat < 256 := b.toNat_lt
      have hval : (b.toNat : ZMod p).val = b.toNat :=
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hbLt hp)
      have hof : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
      have hf : bs.length < f := by simp at hlt; omega
      simp [byteStreamDecode, hcell, hval, hbLt, ih hf, hof]

/-- Completeness of `dataByteListDecode` over any prime field `ZMod p` with `256 ≤ p`. -/
theorem dataByteListDecode_complete {p : Nat} [Fact (Nat.Prime p)] (hp : 256 ≤ p)
    {enumName nilCtor consCtor : String} {h : Heap (ZMod p)} {bs : List UInt8}
    {v : SourceValue (ZMod p)} (hr : DataByteListRel enumName nilCtor consCtor h bs v) :
    ∀ {fuel : Nat}, bs.length < fuel →
      dataByteListDecode enumName nilCtor consCtor ZMod.val h fuel v = some bs := by
  induction hr with
  | nil =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f => simp [dataByteListDecode]
  | @cons b bs addr tailVal hcell _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hbLt : b.toNat < 256 := b.toNat_lt
      have hval : (b.toNat : ZMod p).val = b.toNat :=
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hbLt hp)
      have hof : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
      have hf : bs.length < f := by simp at hlt; omega
      simp [dataByteListDecode, hcell, hval, hbLt, ih hf, hof]

/-! ## Section 2: Formal Aiur `StarkIO` & `KzgIO` Ingress Modules -/

theorem isPlainExpr_starkIoReadStreamFn : isPlainExpr starkIoReadStreamFn.body = true := rfl

theorem isPlainExpr_starkIoChannelFn : isPlainExpr starkIoChannelFn.body = true := rfl

theorem isPlainExpr_kzgIoReadWordsFn : isPlainExpr kzgIoReadWordsFn.body = true := rfl

theorem isPlainExpr_kzgIoReadByteFn : isPlainExpr kzgIoReadByteFn.body = true := rfl

theorem isPlainExpr_kzgIoSplit4Fn : isPlainExpr kzgIoSplit4Fn.body = true := rfl

theorem isPlainExpr_kzgIoSizedChannelFn : isPlainExpr kzgIoSizedChannelFn.body = true := rfl

theorem isPlainExpr_kzgIoReadWordsStreamFn : isPlainExpr kzgIoReadWordsStreamFn.body = true := rfl

theorem isPlainExpr_kzgIoReadStreamFn : isPlainExpr kzgIoReadStreamFn.body = true := rfl

/-! ## Section 3: Elaborated Bodies, World Hypotheses & Executable World Checkers -/

section WorldContracts

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem isPlainExpr_starkIoReadStreamBodyF : isPlainExpr (starkIoReadStreamBodyF (F := F)) = true := by
  rw [starkIoReadStreamBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_starkIoChannelBodyF : isPlainExpr (starkIoChannelBodyF (F := F)) = true := by
  rw [starkIoChannelBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoReadWordsBodyF : isPlainExpr (kzgIoReadWordsBodyF (F := F)) = true := by
  rw [kzgIoReadWordsBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoReadByteBodyF : isPlainExpr (kzgIoReadByteBodyF (F := F)) = true := by
  rw [kzgIoReadByteBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoSplit4BodyF : isPlainExpr (kzgIoSplit4BodyF (F := F)) = true := by
  rw [kzgIoSplit4BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoSizedChannelBodyF : isPlainExpr (kzgIoSizedChannelBodyF (F := F)) = true := by
  rw [kzgIoSizedChannelBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoReadWordsStreamBodyF : isPlainExpr (kzgIoReadWordsStreamBodyF (F := F)) = true := by
  rw [kzgIoReadWordsStreamBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_kzgIoReadStreamBodyF : isPlainExpr (kzgIoReadStreamBodyF (F := F)) = true := by
  rw [kzgIoReadStreamBodyF, Lower.isPlainExpr_map]; rfl

theorem starkIOWorld_of_check {s : Generic.Source F}
    (hb : WitnessByteContracts s.world) (h : checkStarkIOFunctions s = true) :
    StarkIOWorld s.world := by
  simp only [checkStarkIOFunctions, checkFnBody, Bool.and_eq_true] at h
  exact {
    bytes := hb
    read_byte_stream := worldHasFn_of_check s (by decide) h.1
    read_channel := worldHasFn_of_check s (by decide) h.2
  }

theorem kzgIOWorld_of_check {s : Generic.Source F}
    (hw : WitnessWordContracts s.world) (h : checkKzgIOFunctions s = true) :
    KzgIOWorld s.world := by
  simp only [checkKzgIOFunctions, checkFnBody, Bool.and_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact {
    words := hw
    read_words := worldHasFn_of_check s (by decide) h1
    read_byte := worldHasFn_of_check s (by decide) h2
    split4 := worldHasFn_of_check s (by decide) h3
    sized_channel := worldHasFn_of_check s (by decide) h4
    read_words_stream := worldHasFn_of_check s (by decide) h5
    read_stream := worldHasFn_of_check s (by decide) h6
  }

/-- Build `WitnessByteContracts` directly from `Blake3Spec.Blake3LibraryWorld`. -/
theorem witnessByteContracts_of_blake3 {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) : WitnessByteContracts world where
  u8_from_field := lib.maps.from_field
  u8_from_fields := fun v1 v2 h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u8_from_fields rfl ev
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
    obtain ⟨va, vb, _, _, eva, evb, hcal⟩ := evalExpr_call2_inv hcall
    obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva
    obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb
    simp at hla hlb
    subst hla hlb
    obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := lib.maps.range_pair _ _ _ _ _ hcal
    obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
    obtain ⟨hla', rfl⟩ := evalExpr_var_inv eva'
    obtain ⟨hlb', rfl⟩ := evalExpr_var_inv evb'
    simp at hla' hlb'
    subst hla' hlb'
    exact ⟨rfl, rfl, a, b', ha, hb, rfl, rfl⟩

/-- Build `WitnessWordContracts` directly from `Blake3Spec.Blake3LibraryWorld`. -/
theorem witnessWordContracts_of_blake3 {world : World F}
    (lib : Blake3Spec.Blake3LibraryWorld world) : WitnessWordContracts world where
  u8_from_field := lib.maps.from_field
  u32_from_fields := fun v h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u32_from_fields rfl ev
    obtain ⟨va, vb, h1, hcal1, rest1⟩ := evalExpr_let_tuple2_inv b
    obtain ⟨v0, v1, h2, h3, e0, e1, hc1⟩ := evalExpr_call2_inv hcal1
    obtain ⟨w0, ew0, _⟩ := evalExpr_index_inv e0
    obtain ⟨hl0, rfl⟩ := evalExpr_var_inv ew0
    simp at hl0; subst hl0
    obtain ⟨w1, ew1, _⟩ := evalExpr_index_inv e1
    obtain ⟨hl1, rfl⟩ := evalExpr_var_inv ew1
    simp at hl1; subst hl1
    have hb := witnessByteContracts_of_blake3 lib
    obtain ⟨htup1, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hb.u8_from_fields _ _ _ _ _ hc1
    injection htup1 with hcons1
    injection hcons1 with hva hcons1'
    injection hcons1' with hvb _
    subst hva hvb
    obtain ⟨vc, vd, h4, hcal2, rest2⟩ := evalExpr_let_tuple2_inv rest1
    obtain ⟨v2, v3, h5, h6, e2, e3, hc2⟩ := evalExpr_call2_inv hcal2
    obtain ⟨w2, ew2, _⟩ := evalExpr_index_inv e2
    obtain ⟨hl2, rfl⟩ := evalExpr_var_inv ew2
    simp at hl2; subst hl2
    obtain ⟨w3, ew3, _⟩ := evalExpr_index_inv e3
    obtain ⟨hl3, rfl⟩ := evalExpr_var_inv ew3
    simp at hl3; subst hl3
    obtain ⟨htup2, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ := hb.u8_from_fields _ _ _ _ _ hc2
    injection htup2 with hcons2
    injection hcons2 with hvc hcons2'
    injection hcons2' with hvd _
    subst hvc hvd
    cases rest2 with
    | array hargs =>
      cases hargs with | cons p0 t0 =>
      cases t0 with | cons p1 t1 =>
      cases t1 with | cons p2 t2 =>
      cases t2 with | cons p3 t3 =>
      cases t3
      obtain ⟨hlp0, rfl⟩ := evalExpr_var_inv p0
      obtain ⟨hlp1, rfl⟩ := evalExpr_var_inv p1
      obtain ⟨hlp2, rfl⟩ := evalExpr_var_inv p2
      obtain ⟨hlp3, rfl⟩ := evalExpr_var_inv p3
      simp at hlp0 hlp1 hlp2 hlp3
      subst hlp0 hlp1 hlp2 hlp3
      refine ⟨rfl, Aiur.Library.Blake3.wordOfBytes
        (UInt8.ofNat a0) (UInt8.ofNat a1) (UInt8.ofNat a2) (UInt8.ofNat a3), ?_⟩
      rw [Blake3Spec.wv_wordOfBytes, w4, bv_ofNat ha0, bv_ofNat ha1, bv_ofNat ha2, bv_ofNat ha3]
  u32_from_bytes := fun v h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u32_from_bytes rfl ev
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv b
    simp at hl
    exact ⟨hl.symm, rfl⟩
  u32_to_bytes := fun v h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u32_to_bytes rfl ev
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv b
    simp at hl
    exact ⟨hl.symm, rfl⟩

end WorldContracts

section SoundnessProofs

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExprN_hint_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {ty : Generic.Ty} {e : Aiur.Generic.Expr F} {ch : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.hint ty e ch) h r h') :
    ∃ (inp : SourceValue F) (c : Constant F),
      EvalExprN world d types locals e h inp h' ∧
      world.typed (ty.subst types).toCore c = true ∧
      r = c.toValue := by
  cases ev with
  | hint hk hty => exact ⟨_, _, hk, hty, rfl⟩

private theorem evalExprN_match_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {scr : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue scr arms) h r h') :
    ∃ v hm bs body,
      EvalExprN world d types locals scr h v hm ∧
      selectArm world types hm v arms = .ok (some (bs, body)) ∧
      EvalExprN world d types (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hv hsel hb => exact ⟨_, _, _, _, hv, hsel, hb⟩

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x y : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .bind y]) e b) h r h') :
    ∃ vx vy hm,
      EvalExprN world d types locals e h (.tuple [vx, vy]) hm ∧
      EvalExprN world d types ((x, vx) :: (y, vy) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_array1_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.array [.bind x]) e b) h r h') :
    ∃ vx hm,
      EvalExprN world d types locals e h (.tuple [vx]) hm ∧
      EvalExprN world d types ((x, vx) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | _⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_array8_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExprN world d types
        ([(x0, v0), (x1, v1), (x2, v2), (x3, v3),
          (x4, v4), (x5, v5), (x6, v6), (x7, v7)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 hm ∧
      EvalFnN world d' name [v0] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, hm, hlt, h0, hcal⟩

private theorem evalExprN_call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 hm ∧
      EvalFnN world d' name [v0, v1] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, hm, hlt, h0, h1, hcal⟩

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ d' v0 v1 v2 h1 h2 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 hm ∧
      EvalFnN world d' name [v0, v1, v2] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  exact ⟨d', _, _, _, _, _, hm, hlt, h0, h1, h2, hcal⟩

private theorem ty_subst_nil_field : Generic.Ty.field.subst [] = .field := by
  simp

private theorem ty_subst_nil_arr4 : (Generic.Ty.array .field 4).subst [] = .array .field 4 := by
  simp

private theorem evalExprN_store_listNil_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty} (hsub : elemTy.subst [] = elemTy)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [elemTy]) "Nil" [])) h r h') :
    let en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
    r = .ptr (.enum en) h.length ∧ h' = h ++ [.construct en "Nil" []] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs
    simp [instanceName, hsub]

private theorem evalExprN_store_listCons_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {elemTy : Generic.Ty}
    {ehd etl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hsub : elemTy.subst [] = elemTy)
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [elemTy]) "Cons" [ehd, etl])) h r h') :
    let en := (Aiur.Generic.Instance.mk "Lists::Node" [elemTy]).symbol
    ∃ vhd vtl h1 hm,
      EvalExprN world d [] locals ehd h vhd h1 ∧
      EvalExprN world d [] locals etl h1 vtl hm ∧
      r = .ptr (.enum en) hm.length ∧
      h' = hm ++ [.construct en "Cons" [vhd, vtl]] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs with | cons hhd t1 =>
    cases t1 with | cons htl t2 =>
    cases t2
    refine ⟨_, _, _, hm, hhd, htl, ?_, ?_⟩ <;> simp [instanceName, hsub]

private theorem evalExprN_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [e0, e1]) h r h') :
    ∃ v0 v1 hm,
      EvalExprN world d types locals e0 h v0 hm ∧
      EvalExprN world d types locals e1 hm v1 h' ∧
      r = .tuple [v0, v1] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1
    exact ⟨_, _, _, h0, h1, rfl⟩

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {idx : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e idx) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with | index hv hp => exact ⟨_, hv, hp⟩

omit [Field F] in
private theorem selectArm_lit_inv {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} {c : F} {b : Aiur.Generic.Expr F}
    {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world types h v ((.literal c, b) :: rest) = .ok (some (bs, body))) :
    (bs = [] ∧ body = b) ∨ selectArm world types h v rest = .ok (some (bs, body)) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hrest⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      split at hm
      · simp only [Except.ok.injEq, Option.some.injEq] at hm
        exact .inl ⟨hm.symm, rfl⟩
      · simp at hm
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
  · exact .inr hrest

omit [Field F] in
private theorem selectArm_wild_singleton_inv {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} {b : Aiur.Generic.Expr F}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world types h v [(.wildcard, b)] = .ok (some (bs, body))) :
    bs = [] ∧ body = b := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · exact False.elim (selectArm_nil_inv hrest)

omit [Field F] in
private theorem selectArm_lit_field_inv {world : World F} {types : Types} {h : Heap F}
    {x c : F} {b : Aiur.Generic.Expr F}
    {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world types h (.field x) ((.literal c, b) :: rest) = .ok (some (bs, body))) :
    (x = c ∧ bs = [] ∧ body = b) ∨
      (x ≠ c ∧ selectArm world types h (.field x) rest = .ok (some (bs, body))) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hm, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
    split at hm
    · rename_i hxc
      simp only [Except.ok.injEq, Option.some.injEq] at hm
      exact .inl ⟨hxc.symm, hm.symm, rfl⟩
    · simp at hm
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
    split at hm
    · simp at hm
    · rename_i hxc
      exact .inr ⟨Ne.symm hxc, hrest⟩

private theorem evalExprN_sub_len_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {x : F} {k : Nat} {h h' : Heap F} {r : SourceValue F}
    (hLen : locals.find? (fun p => p.1 == "len") = some ("len", .field x))
    (ev : EvalExprN world d [] locals (.binary .sub (.var "len") (.literal (k : F))) h r h') :
    r = .field (x - (k : F)) := by
  obtain ⟨vx, vy, _, ex, ey, hop⟩ := evalExprN_binary_inv ev
  obtain ⟨hx, rfl⟩ := evalExprN_var_inv ex
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ey
  rw [hLen] at hx
  injection hx with hxeq
  injection hxeq with _ hvx
  subst hvx
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact hop.symm

/-! ### `StarkIO::read_byte_stream` & `StarkIO::read_channel` Soundness -/

private theorem heap_extends_snoc_right {F : Type} {h₁ h₂ : Heap F} (v : SourceValue F)
    (h : Heap.Extends h₁ h₂) : Heap.Extends h₁ (h₂ ++ [v]) :=
  h.trans (Heap.Extends.snoc h₂ v)

private theorem starkIo_read1Arm_sound_gen
    {world : World F} {d : Nat} {P : SourceValue F → List UInt8 → Prop} (hsio : StarkIOWorld world)
    (ih : ∀ d' < d, ∀ ch' idx' len' h0 r0 h1,
      EvalFnN world d' "StarkIO::read_byte_stream" [ch', idx', len'] h0 r0 h1 →
      Heap.Extends h0 h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs r0 ∧ P len' bs)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      ((starkIoRead1Arm "StarkIO::read_byte_stream" .field).map (Nat.cast : Nat → F)) h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧
      (∀ x : F, locals.find? (fun p => p.1 == "len") = some ("len", .field x) →
        ∃ tailBs : List UInt8, bs.length = 1 + tailBs.length ∧ P (.field (x - 1)) tailBs) := by
  simp only [starkIoRead1Arm, letE, callE, vE, litE, addE, subE, listConsE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨vByte, h1, evHint, evLetTail⟩ := evalExprN_let_array1_inv ev
  have ext01 : Heap.Extends h h1 := evHint.heap_extends
  obtain ⟨vTail, h2, evRecCall, evCons⟩ := evalExprN_let_bind_inv evLetTail
  obtain ⟨d', vc, vi, vl, h1a, h1b, h1c, hlt, ec, ei, el, evRec⟩ := evalExprN_call3_inv evRecCall
  have ext1c : Heap.Extends h1 h1c :=
    ec.heap_extends.trans (ei.heap_extends.trans el.heap_extends)
  obtain ⟨extTail, tailBs, hTailRel, hPTail⟩ := ih d' hlt vc vi vl h1c vTail h2 evRec
  obtain ⟨vHd, vTl, h3, h4, evFromField, evTlVar, rfl, rfl⟩ :=
    evalExprN_store_listCons_inv ty_subst_nil_field evCons
  obtain ⟨d1, vb1, h2a, _, evBVar, evFF⟩ := evalExprN_call1_inv evFromField
  obtain ⟨_, rfl⟩ := evalExprN_var_inv evBVar
  obtain ⟨rfl, rfl, b, hbLt, rfl⟩ := hsio.bytes.u8_from_field _ _ _ _ evFF.toEvalFn
  obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTlVar
  simp at hlTl
  subst hlTl
  have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat b) hTailRel
  refine ⟨heap_extends_snoc_right _ (ext01.trans (ext1c.trans extTail)),
    UInt8.ofNat b :: tailBs, by simpa [byteStreamEnum, bv_ofNat hbLt] using hRel, ?_⟩
  intro x hLen
  have hvl : vl = .field (x - (1 : Nat)) :=
    evalExprN_sub_len_inv (by simp [hLen]) el
  rw [hvl, Nat.cast_one] at hPTail
  exact ⟨tailBs, by simp [Nat.add_comm], hPTail⟩

private theorem starkIo_read8Arm_sound_gen
    {world : World F} {d : Nat} {P : SourceValue F → List UInt8 → Prop} (hsio : StarkIOWorld world)
    (ih : ∀ d' < d, ∀ ch' idx' len' h0 r0 h1,
      EvalFnN world d' "StarkIO::read_byte_stream" [ch', idx', len'] h0 r0 h1 →
      Heap.Extends h0 h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs r0 ∧ P len' bs)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      ((starkIoRead8Arm "StarkIO::read_byte_stream" .field).map (Nat.cast : Nat → F)) h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧
      (∀ x : F, locals.find? (fun p => p.1 == "len") = some ("len", .field x) →
        ∃ tailBs : List UInt8, bs.length = 8 + tailBs.length ∧ P (.field (x - 8)) tailBs) := by
  simp only [starkIoRead8Arm, letE, callE, vE, litE, addE, subE, listConsE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, h1, evHint, ev01⟩ := evalExprN_let_array8_inv ev
  have ext01 : Heap.Extends h h1 := evHint.heap_extends
  -- Check pair (b0, b1) -> (c0, c1)
  obtain ⟨vc0, vc1, h2, evFF01, ev23⟩ := evalExprN_let_tuple2_inv ev01
  obtain ⟨_, _, _, _, _, _, e0, e1, hcal01⟩ := evalExprN_call2_inv evFF01
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e0; obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨ht01, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hsio.bytes.u8_from_fields _ _ _ _ _ hcal01.toEvalFn
  injection ht01 with hc01; injection hc01 with hEqc0 hc01'; injection hc01' with hEqc1 _
  subst hEqc0 hEqc1
  -- Check pair (b2, b3) -> (c2, c3)
  obtain ⟨vc2, vc3, h3, evFF23, ev45⟩ := evalExprN_let_tuple2_inv ev23
  obtain ⟨_, _, _, _, _, _, e2, e3, hcal23⟩ := evalExprN_call2_inv evFF23
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e2; obtain ⟨_, rfl⟩ := evalExprN_var_inv e3
  obtain ⟨ht23, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ := hsio.bytes.u8_from_fields _ _ _ _ _ hcal23.toEvalFn
  injection ht23 with hc23; injection hc23 with hEqc2 hc23'; injection hc23' with hEqc3 _
  subst hEqc2 hEqc3
  -- Check pair (b4, b5) -> (c4, c5)
  obtain ⟨vc4, vc5, h4, evFF45, ev67⟩ := evalExprN_let_tuple2_inv ev45
  obtain ⟨_, _, _, _, _, _, e4, e5, hcal45⟩ := evalExprN_call2_inv evFF45
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e4; obtain ⟨_, rfl⟩ := evalExprN_var_inv e5
  obtain ⟨ht45, rfl, a4, a5, ha4, ha5, rfl, rfl⟩ := hsio.bytes.u8_from_fields _ _ _ _ _ hcal45.toEvalFn
  injection ht45 with hc45; injection hc45 with hEqc4 hc45'; injection hc45' with hEqc5 _
  subst hEqc4 hEqc5
  -- Check pair (b6, b7) -> (c6, c7)
  obtain ⟨vc6, vc7, h5, evFF67, evTailLet⟩ := evalExprN_let_tuple2_inv ev67
  obtain ⟨_, _, _, _, _, _, e6, e7, hcal67⟩ := evalExprN_call2_inv evFF67
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e6; obtain ⟨_, rfl⟩ := evalExprN_var_inv e7
  obtain ⟨ht67, rfl, a6, a7, ha6, ha7, rfl, rfl⟩ := hsio.bytes.u8_from_fields _ _ _ _ _ hcal67.toEvalFn
  injection ht67 with hc67; injection hc67 with hEqc6 hc67'; injection hc67' with hEqc7 _
  subst hEqc6 hEqc7
  -- Recursive tail call
  obtain ⟨vTail, h6, evRecCall, evCons0⟩ := evalExprN_let_bind_inv evTailLet
  obtain ⟨d', vc, vi, vl, _, _, h5c, hlt, ec, ei, el, evRec⟩ := evalExprN_call3_inv evRecCall
  have ext5c : Heap.Extends _ h5c :=
    ec.heap_extends.trans (ei.heap_extends.trans el.heap_extends)
  obtain ⟨extTail, tailBs, hTailRel, hPTail⟩ := ih d' hlt vc vi vl h5c vTail h6 evRec
  -- 8 nested `Cons` heap stores
  obtain ⟨v0, vt0, _, _, evc0, evCons1, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons0
  obtain ⟨hlc0, rfl⟩ := evalExprN_var_inv evc0; simp at hlc0; subst hlc0
  obtain ⟨v1, vt1, _, _, evc1, evCons2, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons1
  obtain ⟨hlc1, rfl⟩ := evalExprN_var_inv evc1; simp at hlc1; subst hlc1
  obtain ⟨v2, vt2, _, _, evc2, evCons3, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons2
  obtain ⟨hlc2, rfl⟩ := evalExprN_var_inv evc2; simp at hlc2; subst hlc2
  obtain ⟨v3, vt3, _, _, evc3, evCons4, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons3
  obtain ⟨hlc3, rfl⟩ := evalExprN_var_inv evc3; simp at hlc3; subst hlc3
  obtain ⟨v4, vt4, _, _, evc4, evCons5, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons4
  obtain ⟨hlc4, rfl⟩ := evalExprN_var_inv evc4; simp at hlc4; subst hlc4
  obtain ⟨v5, vt5, _, _, evc5, evCons6, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons5
  obtain ⟨hlc5, rfl⟩ := evalExprN_var_inv evc5; simp at hlc5; subst hlc5
  obtain ⟨v6, vt6, _, _, evc6, evCons7, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons6
  obtain ⟨hlc6, rfl⟩ := evalExprN_var_inv evc6; simp at hlc6; subst hlc6
  obtain ⟨v7, vt7, _, _, evc7, evTlVar, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons7
  obtain ⟨hlc7, rfl⟩ := evalExprN_var_inv evc7; simp at hlc7; subst hlc7
  obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTlVar; simp at hlTl; subst hlTl
  have hRel7 := ByteStreamRel.allocCons (b := UInt8.ofNat a7) hTailRel
  have hRel6 := ByteStreamRel.allocCons (b := UInt8.ofNat a6) hRel7
  have hRel5 := ByteStreamRel.allocCons (b := UInt8.ofNat a5) hRel6
  have hRel4 := ByteStreamRel.allocCons (b := UInt8.ofNat a4) hRel5
  have hRel3 := ByteStreamRel.allocCons (b := UInt8.ofNat a3) hRel4
  have hRel2 := ByteStreamRel.allocCons (b := UInt8.ofNat a2) hRel3
  have hRel1 := ByteStreamRel.allocCons (b := UInt8.ofNat a1) hRel2
  have hRel0 := ByteStreamRel.allocCons (b := UInt8.ofNat a0) hRel1
  refine ⟨heap_extends_snoc_right _ (heap_extends_snoc_right _ (heap_extends_snoc_right _
      (heap_extends_snoc_right _ (heap_extends_snoc_right _ (heap_extends_snoc_right _
        (heap_extends_snoc_right _ (heap_extends_snoc_right _
          (ext01.trans (ext5c.trans extTail))))))))), _, by
    simpa [byteStreamEnum, bv_ofNat ha0, bv_ofNat ha1, bv_ofNat ha2, bv_ofNat ha3,
           bv_ofNat ha4, bv_ofNat ha5, bv_ofNat ha6, bv_ofNat ha7] using hRel0, ?_⟩
  intro x hLen
  have hvl : vl = .field (x - (8 : Nat)) :=
    evalExprN_sub_len_inv (by simp [hLen]) el
  rw [hvl, Nat.cast_ofNat] at hPTail
  exact ⟨tailBs, by simp; omega, hPTail⟩

private theorem starkIo_read_byte_stream_sound_N
    {world : World F} (hsio : StarkIOWorld world) :
    ∀ (d : Nat) (ch idx len : SourceValue F) (h r h'),
      EvalFnN world d "StarkIO::read_byte_stream" [ch, idx, len] h r h' →
      Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  suffices hgen : ∀ (d : Nat) (ch idx len : SourceValue F) (h r h'),
      EvalFnN world d "StarkIO::read_byte_stream" [ch, idx, len] h r h' →
      Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ True by
    intro d ch idx len h r h' ev
    obtain ⟨ext, bs, hrel, _⟩ := hgen d ch idx len h r h' ev
    exact ⟨ext, bs, hrel⟩
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro ch idx len h r h' ev
    obtain ⟨_, body⟩ := evalFnN_plain_inv hsio.read_byte_stream isPlainExpr_starkIoReadStreamBodyF ev
    simp only [starkIoReadStreamBodyF, starkIoReadStreamBody, matchE, vE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vlen, hm, _, _, evLen, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨_, rfl⟩ := evalExprN_var_inv evLen
    -- Arm 0: Nil
    rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hsel1
    · simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evArm
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evArm
      exact ⟨Heap.Extends.snoc _ _, [], ByteStreamRel.allocNil _, trivial⟩
    -- Arms 1..7: read1
    rcases selectArm_lit_inv hsel1 with ⟨rfl, rfl⟩ | hsel2
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hsel3
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel3 with ⟨rfl, rfl⟩ | hsel4
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel4 with ⟨rfl, rfl⟩ | hsel5
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel5 with ⟨rfl, rfl⟩ | hsel6
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel6 with ⟨rfl, rfl⟩ | hsel7
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    rcases selectArm_lit_inv hsel7 with ⟨rfl, rfl⟩ | hselW
    · obtain ⟨ext, bs, hrel, _⟩ := starkIo_read1Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
      exact ⟨ext, bs, hrel, trivial⟩
    -- Wildcard arm: read8
    obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
    obtain ⟨ext, bs, hrel, _⟩ := starkIo_read8Arm_sound_gen (P := fun _ _ => True) hsio ih (by simpa using evArm)
    exact ⟨ext, bs, hrel, trivial⟩

private theorem starkIo_read_byte_stream_len_sound_N
    {world : World F} (field : Gadgets.FieldCompatible F) (hsio : StarkIOWorld world) :
    ∀ (d : Nat) (ch idx len : SourceValue F) (h r h'),
      EvalFnN world d "StarkIO::read_byte_stream" [ch, idx, len] h r h' →
      Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧
        (∀ n : Nat, n < 2 ^ 57 → len = .field (n : F) → bs.length = n) := by
  let P : SourceValue F → List UInt8 → Prop :=
    fun v bs => ∀ n : Nat, n < 2 ^ 57 → v = .field (n : F) → bs.length = n
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro ch idx len h r h' ev
    cases len with
    | tuple _ | ptr _ _ | construct _ _ _ =>
      obtain ⟨ext, bs, hrel⟩ := starkIo_read_byte_stream_sound_N hsio d ch idx _ h r h' ev
      exact ⟨ext, bs, hrel, fun _ _ heq => by cases heq⟩
    | field x =>
      obtain ⟨_, body⟩ := evalFnN_plain_inv hsio.read_byte_stream isPlainExpr_starkIoReadStreamBodyF ev
      simp only [starkIoReadStreamBodyF, starkIoReadStreamBody, matchE, vE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
      obtain ⟨vlen, hm, _, _, evLen, hsel, evArm⟩ := evalExprN_match_inv body
      obtain ⟨hLenLookup, rfl⟩ := evalExprN_var_inv evLen
      have hLenEq : vlen = .field x := by
        simp at hLenLookup
        exact hLenLookup.symm
      subst hLenEq
      have handleRead1 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k < 8) (hxk : x = (k : F))
          (evA : EvalExprN world d [] ([] ++ [("channel", ch), ("idx", idx), ("len", .field x)])
            ((starkIoRead1Arm "StarkIO::read_byte_stream" .field).map (Nat.cast : Nat → F)) hm r h') :
          Heap.Extends hm h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ P (.field x) bs := by
        obtain ⟨ext, bs, hrel, hP⟩ := starkIo_read1Arm_sound_gen (P := P) hsio ih evA
        refine ⟨ext, bs, hrel, fun n hn hnx => ?_⟩
        obtain ⟨tailBs, hblen, hPTail⟩ := hP x (by simp)
        injection hnx with hnx'
        have hnk : n = k := field hn (lt_trans hk8 (by decide)) (hxk.symm.trans hnx').symm
        subst hnk
        have hsub : (n : F) - 1 = ((n - 1 : Nat) : F) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have htl := hPTail (n - 1) (by omega) (by rw [hxk, hsub])
        omega
      -- Arm 0: Nil
      rcases selectArm_lit_field_inv hsel with ⟨hx0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
      · simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evArm
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evArm
        refine ⟨Heap.Extends.snoc _ _, [], ByteStreamRel.allocNil _, fun n hn hnx => ?_⟩
        injection hnx with hnx'
        have hn0 : n = 0 := field hn (by decide) (by simpa [hx0] using hnx'.symm)
        simp [hn0]
      -- Arms 1..7: read1
      rcases selectArm_lit_field_inv hsel1 with ⟨hx1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
      · exact handleRead1 (k := 1) (by decide) (by decide) hx1 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel2 with ⟨hx2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
      · exact handleRead1 (k := 2) (by decide) (by decide) hx2 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel3 with ⟨hx3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
      · exact handleRead1 (k := 3) (by decide) (by decide) hx3 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel4 with ⟨hx4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
      · exact handleRead1 (k := 4) (by decide) (by decide) hx4 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel5 with ⟨hx5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
      · exact handleRead1 (k := 5) (by decide) (by decide) hx5 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel6 with ⟨hx6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
      · exact handleRead1 (k := 6) (by decide) (by decide) hx6 (by simpa using evArm)
      rcases selectArm_lit_field_inv hsel7 with ⟨hx7, rfl, rfl⟩ | ⟨hne7, hselW⟩
      · exact handleRead1 (k := 7) (by decide) (by decide) hx7 (by simpa using evArm)
      -- Wildcard arm: read8
      obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
      obtain ⟨ext, bs, hrel, hP⟩ := starkIo_read8Arm_sound_gen (P := P) hsio ih (by simpa using evArm)
      refine ⟨ext, bs, hrel, fun n hn hnx => ?_⟩
      obtain ⟨tailBs, hblen, hPTail⟩ := hP x (by simp)
      injection hnx with hnx'
      have hge8 : 8 ≤ n := by
        by_contra hlt8
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hne0 (by simpa using hnx')
        · exact hne1 (by simpa using hnx')
        · exact hne2 (by simpa using hnx')
        · exact hne3 (by simpa using hnx')
        · exact hne4 (by simpa using hnx')
        · exact hne5 (by simpa using hnx')
        · exact hne6 (by simpa using hnx')
        · exact hne7 (by simpa using hnx')
      have hsub : (n : F) - 8 = ((n - 8 : Nat) : F) := by
        rw [Nat.cast_sub hge8, Nat.cast_ofNat]
      have htl := hPTail (n - 8) (by omega) (by rw [hnx', hsub])
      omega

/-- **Certified length-preserving soundness of `StarkIO::read_byte_stream`**: when invoked with a
range-checked field length `n < 2 ^ 57`, the returned byte stream has exact length `n`. -/
theorem starkIo_read_byte_stream_len_sound
    {world : World F} (field : Gadgets.FieldCompatible F) (hsio : StarkIOWorld world)
    {ch idx r : SourceValue F} {n : Nat} {h h' : Heap F}
    (hn : n < 2 ^ 57)
    (ev : EvalFn world "StarkIO::read_byte_stream" [ch, idx, .field (n : F)] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) ∧
      bs.length = n := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨ext, bs, hrel, hlen⟩ := starkIo_read_byte_stream_len_sound_N field hsio d ch idx _ h r h' evN
  exact ⟨ext, bs, hrel, isValidByteList_ofUInt8List bs, hlen n hn rfl⟩

/-- **Certified soundness of `StarkIO::read_byte_stream`**: regardless of untrusted hint answers,
any successful derivation extends the heap and produces a finite `List UInt8` satisfying
`ByteStreamRel` and `isValidByteList`. -/
theorem starkIo_read_byte_stream_sound
    {world : World F} (hsio : StarkIOWorld world)
    {ch idx len r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "StarkIO::read_byte_stream" [ch, idx, len] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨ext, bs, hrel⟩ := starkIo_read_byte_stream_sound_N hsio d ch idx len h r h' evN
  exact ⟨ext, bs, hrel, isValidByteList_ofUInt8List bs⟩

/-- **Certified soundness of `StarkIO::read_channel`**: regardless of untrusted `"stark.io.info"`,
`"stark.io.read1"`, and `"stark.io.read8"` advice, any derivation extends the heap and yields
a valid finite `List UInt8` byte stream. -/
theorem starkIo_read_channel_sound
    {world : World F} (hsio : StarkIOWorld world)
    {ch r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "StarkIO::read_channel" [ch] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hsio.read_channel isPlainExpr_starkIoChannelBodyF ev
  simp only [starkIoChannelBodyF, callE, vE, litE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vIdx, vLen, h1, evHint, evCall⟩ := evalExpr_let_tuple2_inv body
  generalize hrH : (Value.tuple [vIdx, vLen] : SourceValue F) = rh at evHint
  cases evHint with
  | hint evKey _ =>
    obtain ⟨vch, v0, hm, evCh, evLit0, _⟩ := evalExpr_tuple2_inv evKey
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv evLit0
    obtain ⟨c0, c1, c2, _, _, _, e0, e1, e2, evRead⟩ := evalExpr_call3_inv evCall
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e0
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e1
    obtain ⟨_, rfl⟩ := evalExpr_var_inv e2
    exact starkIo_read_byte_stream_sound hsio evRead

/-! ### `KzgIO` Ingress Soundness (`read_words`, `read_byte`, `split4`, `sized_channel`, `read_stream`) -/

theorem kzgIo_read_byte_sound
    {world : World F} (hkio : KzgIOWorld world)
    {ch off r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KzgIO::read_byte" [ch, off] h r h') :
    h' = h ∧ ∃ b : UInt8, r = bv b := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hkio.read_byte isPlainExpr_kzgIoReadByteBodyF ev
  simp only [kzgIoReadByteBodyF, kzgIoReadByteFn, callE, vE,
    Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vHint, hm, evHint, evFF⟩ := evalExpr_call1_inv body
  cases evHint with
  | hint evKey _ =>
    obtain ⟨_, _, _, evC, evO, _⟩ := evalExpr_tuple2_inv evKey
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evC
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evO
    obtain ⟨rfl, rfl, b, hbLt, hbEq⟩ := hkio.words.u8_from_field _ _ _ _ evFF
    exact ⟨rfl, UInt8.ofNat b, by rw [hbEq, bv_ofNat hbLt]⟩

theorem kzgIo_split4_sound
    {world : World F} (hkio : KzgIOWorld world)
    {cnt r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KzgIO::split4" [cnt] h r h') :
    h' = h ∧ ∃ (wVal : SourceValue F) (lead : Nat),
      lead < 4 ∧ r = .tuple [wVal, .field (lead : F)] := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hkio.split4 isPlainExpr_kzgIoSplit4BodyF ev
  simp only [kzgIoSplit4BodyF, kzgIoSplit4Fn, letE, subE, matchE, vE, litE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨wVal, h1, evHint, evLeadLet⟩ := evalExpr_let_bind_inv body
  cases evHint with
  | hint evKey _ =>
    obtain ⟨_, _, _, evCnt, ev4, _⟩ := evalExpr_tuple2_inv evKey
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evCnt
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv ev4
    obtain ⟨lVal, h2, evLead, evMatch⟩ := evalExpr_let_bind_inv evLeadLet
    obtain ⟨_, _, _, evCnt2, evMul, _⟩ := evalExpr_binary_inv evLead
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evCnt2
    obtain ⟨_, _, _, ev4', evW, _⟩ := evalExpr_binary_inv evMul
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv ev4'
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evW
    obtain ⟨_, _, bs, armBody, evLVar, hsel, evArm⟩ := evalExpr_match_inv evMatch
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evLVar
    rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hsel1
    · obtain ⟨v0, v1, _, ew, el, rfl⟩ := evalExpr_tuple2_inv evArm
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ew; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el
      exact ⟨rfl, v0, 0, by omega, by simp⟩
    rcases selectArm_lit_inv hsel1 with ⟨rfl, rfl⟩ | hsel2
    · obtain ⟨v0, v1, _, ew, el, rfl⟩ := evalExpr_tuple2_inv evArm
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ew; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el
      exact ⟨rfl, v0, 1, by omega, by simp⟩
    rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hsel3
    · obtain ⟨v0, v1, _, ew, el, rfl⟩ := evalExpr_tuple2_inv evArm
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ew; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el
      exact ⟨rfl, v0, 2, by omega, by simp⟩
    rcases selectArm_lit_inv hsel3 with ⟨rfl, rfl⟩ | hselNil
    · obtain ⟨v0, v1, _, ew, el, rfl⟩ := evalExpr_tuple2_inv evArm
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ew; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el
      exact ⟨rfl, v0, 3, by omega, by simp⟩
    exact False.elim (selectArm_nil_inv hselNil)

private theorem kzgIo_read_words_sound_N
    {world : World F} (hkio : KzgIOWorld world) :
    ∀ (d : Nat) (ch rem off : SourceValue F) (h r h'),
      EvalFnN world d "KzgIO::read_words" [ch, rem, off] h r h' →
      Heap.Extends h h' ∧ ∃ ws : List UInt32, WordListRel h' ws r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro ch rem off h r h' ev
    obtain ⟨_, body⟩ := evalFnN_plain_inv hkio.read_words isPlainExpr_kzgIoReadWordsBodyF ev
    simp only [kzgIoReadWordsBodyF, kzgReadWordsBody, matchE, vE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨_, _, _, _, evRem, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨_, rfl⟩ := evalExprN_var_inv evRem
    rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hselW
    · simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evArm
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr4 evArm
      exact ⟨Heap.Extends.snoc _ _, [], WordListRel.allocNil _⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
      simp only [letE, callE, litE, addE, subE, listConsE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evArm
      obtain ⟨vWord, h1, evWordCall, evCons⟩ := evalExprN_let_bind_inv evArm
      obtain ⟨_, vHint, h0a, _, evHint, evFF⟩ := evalExprN_call1_inv evWordCall
      have ext0a : Heap.Extends _ h0a := evHint.heap_extends
      obtain ⟨rfl, w, rfl⟩ := hkio.words.u32_from_fields _ _ _ _ evFF.toEvalFn
      obtain ⟨vhd, vtl, h2, h3, evWVar, evRecCall, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_arr4 evCons
      obtain ⟨hlW, rfl⟩ := evalExprN_var_inv evWVar
      simp at hlW; subst hlW
      obtain ⟨d', vc, vr, vo, _, _, h2c, hlt, ec, er, eo, evRec⟩ := evalExprN_call3_inv evRecCall
      have ext2c : Heap.Extends _ h2c :=
        ec.heap_extends.trans (er.heap_extends.trans eo.heap_extends)
      obtain ⟨extTail, ws, hWsRel⟩ := ih d' hlt vc vr vo h2c vtl h3 evRec
      have hExt : Heap.Extends _ (h3 ++ [.construct wordStreamEnum "Cons" [wv w, vtl]]) :=
        ext0a.trans (ext2c.trans (extTail.trans (Heap.Extends.snoc h3 _)))
      exact ⟨hExt, w :: ws, WordListRel.allocCons hWsRel⟩

/-- **Certified soundness of `KzgIO::read_words`**: any derivation extends the heap and yields
a finite checked `List UInt32` word list. -/
theorem kzgIo_read_words_sound
    {world : World F} (hkio : KzgIOWorld world)
    {ch rem off r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KzgIO::read_words" [ch, rem, off] h r h') :
    Heap.Extends h h' ∧ ∃ ws : List UInt32, WordListRel h' ws r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact kzgIo_read_words_sound_N hkio d ch rem off h r h' evN

private theorem evalExpr_array4_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h3 ∧
      EvalExpr world types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

/-- **Certified soundness of `KzgIO::sized_channel`**: regardless of untrusted `"kzg.io.length"`,
`"kzg.io.div"`, `"kzg.io.read1"`, and `"kzg.io.read4"` advice, any derivation extends the heap
and yields a valid finite `List UInt8` byte stream satisfying `KzgInputRel` and `isValidByteList`. -/
theorem kzgIo_sized_channel_sound
    {world : World F} (hkio : KzgIOWorld world)
    {ch r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KzgIO::sized_channel" [ch] h r h') :
    Heap.Extends h h' ∧
    ∃ (bs : List UInt8) (inp lenVal : SourceValue F),
      r = .tuple [inp, lenVal] ∧ KzgInputRel h' bs inp ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hkio.sized_channel isPlainExpr_kzgIoSizedChannelBodyF ev
  simp only [kzgIoSizedChannelBodyF, kzgSizedChannelBody, letE, seqE, matchE, callE, vE, litE,
    listConsE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨lenVal, h1, evLenHint, evSeq⟩ := evalExpr_let_bind_inv body
  have ext01 : Heap.Extends h h1 := by
    cases evLenHint with | hint evCh _ =>
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh; exact Heap.Extends.refl _
  obtain ⟨_, h2, evAssert, evSplitLet⟩ := evalExpr_let_wildcard_inv evSeq
  have ext12 : Heap.Extends h1 h2 := by
    obtain ⟨dA, evAN⟩ := Backward.EvalExprN.ofEvalExpr evAssert
    exact evAN.heap_extends
  obtain ⟨wVal, lVal, h3, evSplitCall, evZeroLet⟩ := evalExpr_let_tuple2_inv evSplitLet
  obtain ⟨_, _, evLV, evSplitFn⟩ := evalExpr_call1_inv evSplitCall
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evLV
  obtain ⟨rfl, wVal', lead, _, hSplitEq⟩ := kzgIo_split4_sound hkio evSplitFn
  injection hSplitEq with hsc; injection hsc with hwEq hsc'; injection hsc' with hlEq _
  subst hwEq hlEq
  obtain ⟨zVal, h4, evZeroCall, evInpLet⟩ := evalExpr_let_bind_inv evZeroLet
  obtain ⟨_, _, evZ0, evZFF⟩ := evalExpr_call1_inv evZeroCall
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evZ0
  obtain ⟨rfl, rfl, bz, hbzLt, hbzEq⟩ := hkio.words.u8_from_field _ _ _ _ evZFF
  have hzBv : (.field (0 : F) : SourceValue F) = bv (UInt8.ofNat bz) := by
    rw [bv_ofNat hbzLt, ← hbzEq]
  obtain ⟨inpVal, h5, evInpMatch, evRet⟩ := evalExpr_let_bind_inv evInpLet
  obtain ⟨v0, v1, _, evIR, evLR, rfl⟩ := evalExpr_tuple2_inv evRet
  obtain ⟨hlIR, rfl⟩ := evalExpr_var_inv evIR; simp at hlIR; subst hlIR
  obtain ⟨hlLR, rfl⟩ := evalExpr_var_inv evLR; simp at hlLR; subst hlLR
  obtain ⟨_, _, _, _, evLeadVar, hsel, evArm⟩ := evalExpr_match_inv evInpMatch
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evLeadVar
  -- Case split on the 4 arms `0 | 1 | 2 | 3`
  rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hsel1
  · -- lead = 0
    obtain ⟨vp, voff, _, evRW, evLit0, rfl⟩ := evalExpr_tuple2_inv evArm
    obtain ⟨_, _, _, _, _, _, ec, ew, e0, evRWFn⟩ := evalExpr_call3_inv evRW
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨extRW, ws, hWs⟩ := kzgIo_read_words_sound hkio evRWFn
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit0
    refine ⟨ext01.trans (ext12.trans extRW), wordsToBytes ws, _, lenVal, rfl,
      ⟨ws, 0, vp, by omega, by simp, hWs, by simp⟩, isValidByteList_ofUInt8List _⟩
  rcases selectArm_lit_inv hsel1 with ⟨rfl, rfl⟩ | hsel2
  · -- lead = 1
    obtain ⟨vp, voff, _, evCons, evLit3, rfl⟩ := evalExpr_tuple2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit3
    obtain ⟨vNode, h5a, evCtor, rfl, rfl⟩ := evalExpr_store_inv evCons
    cases evCtor with
    | construct hargs =>
      cases hargs with | cons evW t1 =>
      cases t1 with | cons evRW t2 =>
      cases t2
      obtain ⟨vArr, _, evArr, evFB⟩ := evalExpr_call1_inv evW
      obtain ⟨a0, a1, a2, a3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
      obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
      obtain ⟨hl1, rfl⟩ := evalExpr_var_inv e1; simp at hl1; subst hl1
      obtain ⟨hl2, rfl⟩ := evalExpr_var_inv e2; simp at hl2; subst hl2
      obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv e3
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
      obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
      obtain ⟨rfl, rfl⟩ := hkio.words.u32_from_bytes _ _ _ _ evFB
      obtain ⟨_, _, _, _, _, _, ec, ew, e1', evRWFn⟩ := evalExpr_call3_inv evRW
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
      obtain ⟨_, rfl⟩ := evalExpr_literal_inv e1'
      obtain ⟨extRW, ws, hWs⟩ := kzgIo_read_words_sound hkio evRWFn
      let w0 := Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat bz) (UInt8.ofNat bz) (UInt8.ofNat bz) b0
      have hw0 : (.tuple [.field (0 : F), .field (0 : F), .field (0 : F), bv b0] : SourceValue F) = wv w0 := by
        rw [hzBv, Blake3Spec.wv_wordOfBytes]; rfl
      have hRel := WordListRel.allocCons (w := w0) hWs
      exact ⟨ext01.trans (ext12.trans (extRW.trans (Heap.Extends.snoc _ _))),
        (wordsToBytes (w0 :: ws)).drop 3, _, lenVal, rfl,
        ⟨w0 :: ws, 3, _, by omega, rfl,
          by simpa [wordStreamEnum, instanceName, ty_subst_nil_arr4, Value.type, hw0] using hRel, rfl⟩,
        isValidByteList_ofUInt8List _⟩
  rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hsel3
  · -- lead = 2
    obtain ⟨vp, voff, _, evCons, evLit2, rfl⟩ := evalExpr_tuple2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit2
    obtain ⟨vNode, h5a, evCtor, rfl, rfl⟩ := evalExpr_store_inv evCons
    cases evCtor with
    | construct hargs =>
      cases hargs with | cons evW t1 =>
      cases t1 with | cons evRW t2 =>
      cases t2
      obtain ⟨vArr, _, evArr, evFB⟩ := evalExpr_call1_inv evW
      obtain ⟨a0, a1, a2, a3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
      obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
      obtain ⟨hl1, rfl⟩ := evalExpr_var_inv e1; simp at hl1; subst hl1
      obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv e2
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
      obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
      obtain ⟨_, _, _, _, ec1, el1, evRB1⟩ := evalExpr_call2_inv e3
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec1; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el1
      obtain ⟨rfl, b1, rfl⟩ := kzgIo_read_byte_sound hkio evRB1
      obtain ⟨rfl, rfl⟩ := hkio.words.u32_from_bytes _ _ _ _ evFB
      obtain ⟨_, _, _, _, _, _, ec, ew, e2', evRWFn⟩ := evalExpr_call3_inv evRW
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
      obtain ⟨_, rfl⟩ := evalExpr_literal_inv e2'
      obtain ⟨extRW, ws, hWs⟩ := kzgIo_read_words_sound hkio evRWFn
      let w0 := Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat bz) (UInt8.ofNat bz) b0 b1
      have hw0 : (.tuple [.field (0 : F), .field (0 : F), bv b0, bv b1] : SourceValue F) = wv w0 := by
        rw [hzBv, Blake3Spec.wv_wordOfBytes]; rfl
      have hRel := WordListRel.allocCons (w := w0) hWs
      exact ⟨ext01.trans (ext12.trans (extRW.trans (Heap.Extends.snoc _ _))),
        (wordsToBytes (w0 :: ws)).drop 2, _, lenVal, rfl,
        ⟨w0 :: ws, 2, _, by omega, rfl,
          by simpa [wordStreamEnum, instanceName, ty_subst_nil_arr4, Value.type, hw0] using hRel, rfl⟩,
        isValidByteList_ofUInt8List _⟩
  rcases selectArm_lit_inv hsel3 with ⟨rfl, rfl⟩ | hselNil
  · -- lead = 3
    obtain ⟨vp, voff, _, evCons, evLit1, rfl⟩ := evalExpr_tuple2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
    obtain ⟨vNode, h5a, evCtor, rfl, rfl⟩ := evalExpr_store_inv evCons
    cases evCtor with
    | construct hargs =>
      cases hargs with | cons evW t1 =>
      cases t1 with | cons evRW t2 =>
      cases t2
      obtain ⟨vArr, _, evArr, evFB⟩ := evalExpr_call1_inv evW
      obtain ⟨a0, a1, a2, a3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
      obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
      obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv e1
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
      obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
      obtain ⟨_, _, _, _, ec1, el1, evRB1⟩ := evalExpr_call2_inv e2
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec1; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el1
      obtain ⟨rfl, b1, rfl⟩ := kzgIo_read_byte_sound hkio evRB1
      obtain ⟨_, _, _, _, ec2, el2, evRB2⟩ := evalExpr_call2_inv e3
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec2; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el2
      obtain ⟨rfl, b2, rfl⟩ := kzgIo_read_byte_sound hkio evRB2
      obtain ⟨rfl, rfl⟩ := hkio.words.u32_from_bytes _ _ _ _ evFB
      obtain ⟨_, _, _, _, _, _, ec, ew, e3', evRWFn⟩ := evalExpr_call3_inv evRW
      obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
      obtain ⟨_, rfl⟩ := evalExpr_literal_inv e3'
      obtain ⟨extRW, ws, hWs⟩ := kzgIo_read_words_sound hkio evRWFn
      let w0 := Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat bz) b0 b1 b2
      have hw0 : (.tuple [.field (0 : F), bv b0, bv b1, bv b2] : SourceValue F) = wv w0 := by
        rw [hzBv, Blake3Spec.wv_wordOfBytes]; rfl
      have hRel := WordListRel.allocCons (w := w0) hWs
      exact ⟨ext01.trans (ext12.trans (extRW.trans (Heap.Extends.snoc _ _))),
        (wordsToBytes (w0 :: ws)).drop 1, _, lenVal, rfl,
        ⟨w0 :: ws, 1, _, by omega, rfl,
          by simpa [wordStreamEnum, instanceName, ty_subst_nil_arr4, Value.type, hw0] using hRel, rfl⟩,
        isValidByteList_ofUInt8List _⟩
  exact False.elim (selectArm_nil_inv hselNil)

private theorem kzgIo_read_words_stream_sound_N
    {world : World F} (hkio : KzgIOWorld world) :
    ∀ (d : Nat) (ch rem off : SourceValue F) (h r h'),
      EvalFnN world d "KzgIO::read_words_stream" [ch, rem, off] h r h' →
      Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro ch rem off h r h' ev
    obtain ⟨_, body⟩ := evalFnN_plain_inv hkio.read_words_stream isPlainExpr_kzgIoReadWordsStreamBodyF ev
    simp only [kzgIoReadWordsStreamBodyF, kzgReadWordsStreamBody, matchE, vE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨_, _, _, _, evRem, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨_, rfl⟩ := evalExprN_var_inv evRem
    rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hselW
    · simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evArm
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evArm
      exact ⟨Heap.Extends.snoc _ _, [], ByteStreamRel.allocNil _⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
      simp only [letE, callE, litE, addE, subE, listConsE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evArm
      obtain ⟨vWord, h1, evWordCall, evBsLet⟩ := evalExprN_let_bind_inv evArm
      obtain ⟨_, _, h0a, _, evHint, evFF⟩ := evalExprN_call1_inv evWordCall
      have ext0a : Heap.Extends _ h0a := evHint.heap_extends
      obtain ⟨rfl, w, rfl⟩ := hkio.words.u32_from_fields _ _ _ _ evFF.toEvalFn
      obtain ⟨vBs, h2, evToBytes, evTailLet⟩ := evalExprN_let_bind_inv evBsLet
      obtain ⟨_, _, _, _, evWVar, evTB⟩ := evalExprN_call1_inv evToBytes
      obtain ⟨hlW, rfl⟩ := evalExprN_var_inv evWVar; simp at hlW; subst hlW
      obtain ⟨rfl, rfl⟩ := hkio.words.u32_to_bytes _ _ _ _ evTB.toEvalFn
      obtain ⟨vTail, h3, evRecCall, evCons0⟩ := evalExprN_let_bind_inv evTailLet
      obtain ⟨d', vc, vr, vo, _, _, h2c, hlt, ec, er, eo, evRec⟩ := evalExprN_call3_inv evRecCall
      have ext2c : Heap.Extends _ h2c :=
        ec.heap_extends.trans (er.heap_extends.trans eo.heap_extends)
      obtain ⟨extTail, tailBs, hTailRel⟩ := ih d' hlt vc vr vo h2c vTail h3 evRec
      -- 4 nested `Cons` heap stores for the 4 bytes of `w`
      obtain ⟨v0, _, _, _, ei0, evCons1, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons0
      obtain ⟨_, evBs0, hp0⟩ := evalExprN_index_inv ei0
      obtain ⟨hlBs0, rfl⟩ := evalExprN_var_inv evBs0; simp at hlBs0; subst hlBs0
      have hv0 : v0 = bv (Blake3.Pure.wordBytes w)[0] := by
        have hproj : projectValue (wv w : SourceValue F) 0 = .ok (bv (Blake3.Pure.wordBytes w)[0]) := rfl
        exact (Except.ok.inj (hp0.symm.trans hproj))
      subst hv0
      obtain ⟨v1, _, _, _, ei1, evCons2, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons1
      obtain ⟨_, evBs1, hp1⟩ := evalExprN_index_inv ei1
      obtain ⟨hlBs1, rfl⟩ := evalExprN_var_inv evBs1; simp at hlBs1; subst hlBs1
      have hv1 : v1 = bv (Blake3.Pure.wordBytes w)[1] := by
        have hproj : projectValue (wv w : SourceValue F) 1 = .ok (bv (Blake3.Pure.wordBytes w)[1]) := rfl
        exact (Except.ok.inj (hp1.symm.trans hproj))
      subst hv1
      obtain ⟨v2, _, _, _, ei2, evCons3, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons2
      obtain ⟨_, evBs2, hp2⟩ := evalExprN_index_inv ei2
      obtain ⟨hlBs2, rfl⟩ := evalExprN_var_inv evBs2; simp at hlBs2; subst hlBs2
      have hv2 : v2 = bv (Blake3.Pure.wordBytes w)[2] := by
        have hproj : projectValue (wv w : SourceValue F) 2 = .ok (bv (Blake3.Pure.wordBytes w)[2]) := rfl
        exact (Except.ok.inj (hp2.symm.trans hproj))
      subst hv2
      obtain ⟨v3, _, _, _, ei3, evTlVar, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons3
      obtain ⟨_, evBs3, hp3⟩ := evalExprN_index_inv ei3
      obtain ⟨hlBs3, rfl⟩ := evalExprN_var_inv evBs3; simp at hlBs3; subst hlBs3
      have hv3 : v3 = bv (Blake3.Pure.wordBytes w)[3] := by
        have hproj : projectValue (wv w : SourceValue F) 3 = .ok (bv (Blake3.Pure.wordBytes w)[3]) := rfl
        exact (Except.ok.inj (hp3.symm.trans hproj))
      subst hv3
      obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTlVar; simp at hlTl; subst hlTl
      have hRel3 := ByteStreamRel.allocCons (b := (Blake3.Pure.wordBytes w)[3]) hTailRel
      have hRel2 := ByteStreamRel.allocCons (b := (Blake3.Pure.wordBytes w)[2]) hRel3
      have hRel1 := ByteStreamRel.allocCons (b := (Blake3.Pure.wordBytes w)[1]) hRel2
      have hRel0 := ByteStreamRel.allocCons (b := (Blake3.Pure.wordBytes w)[0]) hRel1
      exact ⟨heap_extends_snoc_right _ (heap_extends_snoc_right _ (heap_extends_snoc_right _
          (heap_extends_snoc_right _ (ext0a.trans (ext2c.trans extTail))))), _,
        by simpa [byteStreamEnum] using hRel0⟩

/-- **Certified soundness of `KzgIO::read_stream`**: regardless of untrusted `"kzg.io.*"` advice,
any derivation extends the heap and yields a valid finite `List UInt8` `Bytes::Stream`. -/
theorem kzgIo_read_stream_sound
    {world : World F} (hkio : KzgIOWorld world)
    {ch r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KzgIO::read_stream" [ch] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hkio.read_stream isPlainExpr_kzgIoReadStreamBodyF ev
  simp only [kzgIoReadStreamBodyF, kzgReadStreamBody, letE, seqE, matchE, callE, vE, litE,
    listConsE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨lenVal, h1, evLenHint, evSeq⟩ := evalExpr_let_bind_inv body
  have ext01 : Heap.Extends h h1 := by
    cases evLenHint with | hint evCh _ =>
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh; exact Heap.Extends.refl _
  obtain ⟨_, h2, evAssert, evSplitLet⟩ := evalExpr_let_wildcard_inv evSeq
  have ext12 : Heap.Extends h1 h2 := by
    obtain ⟨dA, evAN⟩ := Backward.EvalExprN.ofEvalExpr evAssert
    exact evAN.heap_extends
  obtain ⟨wVal, lVal, h3, evSplitCall, evMatch⟩ := evalExpr_let_tuple2_inv evSplitLet
  obtain ⟨_, _, evLV, evSplitFn⟩ := evalExpr_call1_inv evSplitCall
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evLV
  obtain ⟨rfl, wVal', lead, _, hSplitEq⟩ := kzgIo_split4_sound hkio evSplitFn
  injection hSplitEq with hsc; injection hsc with hwEq hsc'; injection hsc' with hlEq _
  subst hwEq hlEq
  obtain ⟨_, _, _, _, evLeadVar, hsel, evArm⟩ := evalExpr_match_inv evMatch
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evLeadVar
  rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hsel1
  · obtain ⟨_, _, _, _, _, _, ec, ew, e0, evRWFn⟩ := evalExpr_call3_inv evArm
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨dR, evRWN⟩ := EvalFnN.ofEvalFn evRWFn
    obtain ⟨extRW, bs, hRel⟩ := kzgIo_read_words_stream_sound_N hkio dR _ _ _ _ _ _ evRWN
    exact ⟨ext01.trans (ext12.trans extRW), bs, hRel, isValidByteList_ofUInt8List bs⟩
  rcases selectArm_lit_inv hsel1 with ⟨rfl, rfl⟩ | hsel2
  · obtain ⟨vb0, _, evB0, evTlLet⟩ := evalExpr_let_bind_inv evArm
    obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv evB0
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
    obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
    obtain ⟨vTl, _, evTlCall, evCons0⟩ := evalExpr_let_bind_inv evTlLet
    obtain ⟨_, _, _, _, _, _, ec, ew, e1, evRWFn⟩ := evalExpr_call3_inv evTlCall
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv e1
    obtain ⟨dR, evRWN⟩ := EvalFnN.ofEvalFn evRWFn
    obtain ⟨extRW, bs, hRel⟩ := kzgIo_read_words_stream_sound_N hkio dR _ _ _ _ _ _ evRWN
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCons0
    obtain ⟨_, _, _, _, evb0, evtl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCN
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evb0; simp at hl0; subst hl0
    obtain ⟨hlt, rfl⟩ := evalExprN_var_inv evtl; simp at hlt; subst hlt
    exact ⟨ext01.trans (ext12.trans (extRW.trans (Heap.Extends.snoc _ _))),
      b0 :: bs, ByteStreamRel.allocCons hRel, isValidByteList_ofUInt8List _⟩
  rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hsel3
  · obtain ⟨vb0, _, evB0, evB1Let⟩ := evalExpr_let_bind_inv evArm
    obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv evB0
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
    obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
    obtain ⟨vb1, _, evB1, evTlLet⟩ := evalExpr_let_bind_inv evB1Let
    obtain ⟨_, _, _, _, ec1, el1, evRB1⟩ := evalExpr_call2_inv evB1
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec1; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el1
    obtain ⟨rfl, b1, rfl⟩ := kzgIo_read_byte_sound hkio evRB1
    obtain ⟨vTl, _, evTlCall, evCons0⟩ := evalExpr_let_bind_inv evTlLet
    obtain ⟨_, _, _, _, _, _, ec, ew, e2, evRWFn⟩ := evalExpr_call3_inv evTlCall
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv e2
    obtain ⟨dR, evRWN⟩ := EvalFnN.ofEvalFn evRWFn
    obtain ⟨extRW, bs, hRel⟩ := kzgIo_read_words_stream_sound_N hkio dR _ _ _ _ _ _ evRWN
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCons0
    obtain ⟨_, _, _, _, evb0, evCons1, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCN
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evb0; simp at hl0; subst hl0
    obtain ⟨_, _, _, _, evb1, evtl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evb1; simp at hl1; subst hl1
    obtain ⟨hlt, rfl⟩ := evalExprN_var_inv evtl; simp at hlt; subst hlt
    exact ⟨ext01.trans (ext12.trans (extRW.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))),
      b0 :: b1 :: bs, ByteStreamRel.allocCons (ByteStreamRel.allocCons hRel),
      isValidByteList_ofUInt8List _⟩
  rcases selectArm_lit_inv hsel3 with ⟨rfl, rfl⟩ | hselNil
  · obtain ⟨vb0, _, evB0, evB1Let⟩ := evalExpr_let_bind_inv evArm
    obtain ⟨_, _, _, _, ec0, el0, evRB0⟩ := evalExpr_call2_inv evB0
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec0; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el0
    obtain ⟨rfl, b0, rfl⟩ := kzgIo_read_byte_sound hkio evRB0
    obtain ⟨vb1, _, evB1, evB2Let⟩ := evalExpr_let_bind_inv evB1Let
    obtain ⟨_, _, _, _, ec1, el1, evRB1⟩ := evalExpr_call2_inv evB1
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec1; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el1
    obtain ⟨rfl, b1, rfl⟩ := kzgIo_read_byte_sound hkio evRB1
    obtain ⟨vb2, _, evB2, evTlLet⟩ := evalExpr_let_bind_inv evB2Let
    obtain ⟨_, _, _, _, ec2, el2, evRB2⟩ := evalExpr_call2_inv evB2
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec2; obtain ⟨_, rfl⟩ := evalExpr_literal_inv el2
    obtain ⟨rfl, b2, rfl⟩ := kzgIo_read_byte_sound hkio evRB2
    obtain ⟨vTl, _, evTlCall, evCons0⟩ := evalExpr_let_bind_inv evTlLet
    obtain ⟨_, _, _, _, _, _, ec, ew, e3, evRWFn⟩ := evalExpr_call3_inv evTlCall
    obtain ⟨_, rfl⟩ := evalExpr_var_inv ec; obtain ⟨_, rfl⟩ := evalExpr_var_inv ew
    obtain ⟨_, rfl⟩ := evalExpr_literal_inv e3
    obtain ⟨dR, evRWN⟩ := EvalFnN.ofEvalFn evRWFn
    obtain ⟨extRW, bs, hRel⟩ := kzgIo_read_words_stream_sound_N hkio dR _ _ _ _ _ _ evRWN
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCons0
    obtain ⟨_, _, _, _, evb0, evCons1, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCN
    obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evb0; simp at hl0; subst hl0
    obtain ⟨_, _, _, _, evb1, evCons2, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons1
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evb1; simp at hl1; subst hl1
    obtain ⟨_, _, _, _, evb2, evtl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evCons2
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evb2; simp at hl2; subst hl2
    obtain ⟨hlt, rfl⟩ := evalExprN_var_inv evtl; simp at hlt; subst hlt
    exact ⟨ext01.trans (ext12.trans (extRW.trans
        ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))))),
      b0 :: b1 :: b2 :: bs,
      ByteStreamRel.allocCons (ByteStreamRel.allocCons (ByteStreamRel.allocCons hRel)),
      isValidByteList_ofUInt8List _⟩
  exact False.elim (selectArm_nil_inv hselNil)

/-! ### Unified `WitnessChannelKind` & Existential NP Soundness Theorems -/

theorem qualifyName_readerFn (k : WitnessChannelKind) :
    qualifyName k.readerFn = k.readerFn := by
  cases k <;> rfl

/-- **Unified Witness-Stream Existence Theorem (`witness_stream_exists`)**:
for ANY checked witness channel (`StarkIO::read_channel` or `KzgIO::read_stream`),
regardless of untrusted prover hint answers, any successful Formal Aiur derivation
extends the heap and produces a finite, checked `List UInt8` satisfying
`ByteStreamRel` and `isValidByteList`. -/
theorem witness_stream_exists
    {world : World F} (hsio : StarkIOWorld world) (hkio : KzgIOWorld world)
    (kind : WitnessChannelKind) {ch r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world kind.readerFn [ch] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  cases kind with
  | stark => exact starkIo_read_channel_sound hsio ev
  | kzg => exact kzgIo_read_stream_sound hkio ev

private theorem isPlainList_map_vE (ns : List String) :
    isPlainList (ns.map vE) = true := by
  induction ns with
  | nil => rfl
  | cons a tl ih => simp [vE, isPlainList, isPlainExpr, ih]

private theorem isPlainExpr_witnessLetChain (idx : Nat) (chs : List (WitnessChannelKind × Nat))
    {body : Expr} (hb : isPlainExpr body = true) :
    isPlainExpr (witnessLetChain idx chs body) = true := by
  induction chs generalizing idx with
  | nil => exact hb
  | cons c rest ih =>
    rcases c with ⟨kind, chId⟩
    simp only [witnessLetChain, letE, callE, litE, isPlainExpr, isPlainList, Bool.and_true,
      Bool.true_and]
    exact ih (idx + 1)

/-- `witnessWrapperBody` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem isPlainExpr_witnessWrapperBody (pubParamNames : List String)
    (channels : List (WitnessChannelKind × Nat)) (checkFnName : String) (assertOk : Bool) :
    isPlainExpr (witnessWrapperBody pubParamNames channels checkFnName assertOk) = true := by
  unfold witnessWrapperBody
  apply isPlainExpr_witnessLetChain
  cases assertOk
  · simp only [Bool.false_eq_true, ↓reduceIte, callE, isPlainExpr]
    exact isPlainList_map_vE _
  · simp only [↓reduceIte, letE, seqE, callE, vE, litE, isPlainExpr, isPlainList, Bool.and_true]
    exact isPlainList_map_vE _

private theorem evalArgs_vars_eq {world : World F} {locals : Environment F Nat} :
    ∀ {names : List String} {vals : List (SourceValue F)} {h h' : Heap F}
      {res : List (SourceValue F)}
      (hlen : names.length = vals.length),
      (∀ i (hi : i < names.length),
        locals.find? (·.1 == names[i]) = some (names[i], vals[i]'(by rw [← hlen]; exact hi))) →
      EvalArgs world [] locals (names.map (fun nm => .var nm)) h res h' →
      res = vals ∧ h' = h
  | [], [], _, _, _, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | n :: ns, v :: vs, h, h', res, hlen, hlook, ev => by
    cases ev with
    | cons evHd evTl =>
      obtain ⟨hln, rfl⟩ := evalExpr_var_inv evHd
      have h0 := hlook 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hln
      have hvEq : v = _ := hln.2
      subst hvEq
      have hlook' : ∀ i (hi : i < ns.length),
          locals.find? (·.1 == ns[i]) = some (ns[i], vs[i]'(by simp at hlen; omega)) := by
        intro i hi
        have := hlook (i + 1) (by simp; omega)
        simpa using this
      obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq (by simp at hlen; omega) hlook' evTl
      exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem find?_zip_nodup {names : List String} {vals : List (SourceValue F)}
    (hnd : names.Nodup) (hlen : names.length = vals.length) :
    ∀ i (hi : i < names.length),
      (names.zip vals).find? (·.1 == names[i]) = some (names[i], vals[i]'(by omega)) := by
  induction names generalizing vals with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hne : (a == tl[j]'(by simp at hi; omega)) = false := by
          apply beq_false_of_ne
          intro heq
          apply hnd.1
          rw [heq]
          exact List.getElem_mem _
        simp only [List.zip_cons_cons, List.find?_cons, hne, List.getElem_cons_succ]
        exact ih hnd.2 (by simp at hlen; omega) j (by simp at hi; omega)

omit [Field F] [DecidableEq F] in
private theorem find?_append_left_of_not_mem {env1 env2 : Environment F Nat}
    {nm : String} (hnot : nm ∉ env1.map Prod.fst) :
    (env1 ++ env2).find? (·.1 == nm) = env2.find? (·.1 == nm) := by
  induction env1 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : (hd.1 == nm) = false := beq_false_of_ne (Ne.symm hnot.1)
    simp [hne, ih hnot.2]

private theorem read_stream {world : World F} (kind : WitnessChannelKind)
    (reader : ReaderWorld world kind) {ch r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world kind.readerFn [ch] h r h') :
    Heap.Extends h h' ∧
      ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  cases kind with
  | stark => exact starkIo_read_channel_sound reader ev
  | kzg => exact kzgIo_read_stream_sound reader ev

private theorem witnessLetChain_inv
    {world : World F}
    (body : Expr) :
    ∀ (idx : Nat) (chs : List (WitnessChannelKind × Nat))
      (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      (∀ ch ∈ chs, ReaderWorld world ch.1) →
      EvalExpr world [] locals (qualifyExprF F (witnessLetChain idx chs body)) h r h' →
      ∃ (wPtrs : List (SourceValue F)) (ws : List (List UInt8)) (hMid : Heap F),
        wPtrs.length = chs.length ∧
        Heap.Extends h hMid ∧
        List.Forall₂ (ByteStreamRel hMid) ws wPtrs ∧
        EvalExpr world []
          ((((List.range chs.length).map (fun j => witnessVarName (idx + j))).zip wPtrs).reverse ++ locals)
          (qualifyExprF F body) hMid r h' := by
  intro idx chs
  induction chs generalizing idx with
  | nil =>
    intro locals h h' r readers ev
    exact ⟨[], [], h, rfl, Heap.Extends.refl h, .nil, by simpa [witnessLetChain] using ev⟩
  | cons hd tl ih =>
    rcases hd with ⟨kind, chId⟩
    intro locals h h' r readers ev
    simp only [witnessLetChain, letE, callE, litE, qualifyExprF, Lower.qualifyExpr,
      Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
      qualifyName_readerFn] at ev
    obtain ⟨wPtr, h1, evCall, evRest⟩ := evalExpr_let_bind_inv ev
    obtain ⟨_, _, evLit, evReader⟩ := evalExpr_call1_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit
    obtain ⟨ext01, bs, hBsRel, _⟩ := read_stream kind (readers (kind, chId) List.mem_cons_self) evReader
    obtain ⟨wPtrs, ws, hMid, hlenPtrs, ext1m, hTailRel, evBody⟩ :=
      ih (idx + 1) ((witnessVarName idx, wPtr) :: locals) h1 h' r
        (fun ch hm => readers ch (List.mem_cons_of_mem _ hm)) evRest
    have hBsMid : ByteStreamRel hMid bs wPtr := hBsRel.mono ext1m
    refine ⟨wPtr :: wPtrs, bs :: ws, hMid, by simp [hlenPtrs], ext01.trans ext1m,
      .cons hBsMid hTailRel, ?_⟩
    have hEqZip :
        (((List.range (tl.length + 1)).map (fun j => witnessVarName (idx + j))).zip (wPtr :: wPtrs)).reverse ++ locals =
        (((List.range tl.length).map (fun j => witnessVarName (idx + 1 + j))).zip wPtrs).reverse ++
          (witnessVarName idx, wPtr) :: locals := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
          List.reverse_cons, List.append_assoc]
      congr 2
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      congr 1; omega
    simpa [hEqZip] using evBody

omit [Field F] [DecidableEq F] in
private theorem find?_reverse_zip_nodup {names : List String} {vals : List (SourceValue F)}
    (hnd : names.Nodup) (hlen : names.length = vals.length) :
    ∀ i (hi : i < names.length),
      (names.zip vals).reverse.find? (·.1 == names[i]) = some (names[i], vals[i]'(by omega)) := by
  intro i hi
  have hrevMap : ((names.zip vals).reverse).map Prod.fst = names.reverse := by
    rw [List.map_reverse, List.map_fst_zip (by omega)]
  have hndRev : (((names.zip vals).reverse).map Prod.fst).Nodup := by
    rw [hrevMap]; exact List.nodup_reverse.mpr hnd
  have hmem : (names[i], vals[i]'(by omega)) ∈ (names.zip vals).reverse := by
    rw [List.mem_reverse]
    have hget : (names.zip vals)[i]'(by rw [List.length_zip, hlen, min_self]; omega) =
        (names[i], vals[i]'(by omega)) := by
      simp [List.getElem_zip]
    rw [← hget]
    exact List.getElem_mem _
  have aux : ∀ (l : Environment F Nat) (k : String) (v : SourceValue F),
      (l.map Prod.fst).Nodup → (k, v) ∈ l → l.find? (·.1 == k) = some (k, v) := by
    intro l k v hnod hM
    induction l with
    | nil => cases hM
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnod
      rcases List.mem_cons.mp hM with rfl | hM'
      · simp
      · have hne : hd.1 ≠ k := by
          intro heq
          apply hnod.1
          rw [heq]
          exact List.mem_map.mpr ⟨(k, v), hM', rfl⟩
        simp [beq_false_of_ne hne, ih hnod.2 hM']
  exact aux _ _ _ hndRev hmem

omit [Field F] [DecidableEq F] in
private theorem find?_append_some_left {env1 env2 : Environment F Nat}
    {p : String × SourceValue F → Bool} {a : String × SourceValue F}
    (h : env1.find? p = some a) : (env1 ++ env2).find? p = some a := by
  induction env1 with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.find?_cons] at h ⊢
    cases hp : p hd <;> simp_all

omit [DecidableEq F] in
private theorem qualifyExprF_map_vE (ns : List String) :
    ns.map (fun x => (Lower.qualifyExpr (vE x)).map (Nat.cast : Nat → F)) =
      ns.map (fun nm => .var nm) := by
  induction ns with
  | nil => rfl
  | cons a tl ih => simp [vE, Lower.qualifyExpr, Aiur.Generic.Expr.map]

/-- A checked wrapper supplies a byte-stream witness for each listed channel and, when
`assertOk` is enabled, passes only if its inner predicate returns one. -/
theorem witness_wrapper_eval_inner_of_readers
    {world : World F}
    {wrapperEntry checkFnName : String}
    {pubParams : List String} {channels : List (WitnessChannelKind × Nat)}
    {assertOk : Bool}
    (readers : ∀ ch ∈ channels, ReaderWorld world ch.1)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn world wrapperEntry pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName assertOk)))
    {pub : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world wrapperEntry pub h r h') :
    ∃ (ws : List (List UInt8)) (wPtrs : List (SourceValue F)) (hMid : Heap F),
      ws.length = channels.length ∧
      Heap.Extends h hMid ∧
      List.Forall₂ (ByteStreamRel hMid) ws wPtrs ∧
      if assertOk then
        r = .tuple [] ∧ EvalFn world checkFnName (pub ++ wPtrs) hMid (.field 1) h'
      else
        EvalFn world checkFnName (pub ++ wPtrs) hMid r h' := by
  have hplain : isPlainExpr (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName assertOk)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    exact isPlainExpr_witnessWrapperBody pubParams channels checkFnName assertOk
  obtain ⟨hlenPub, body⟩ := evalFn_plain_inv hwrap hplain ev
  unfold witnessWrapperBody at body
  obtain ⟨wPtrs, ws, hMid, hlenPtrs, extMid, hWsRel, evTail⟩ :=
    witnessLetChain_inv _ 0 channels (pubParams.zip pub) h h' r readers body
  have hWNamesEq : (List.range channels.length).map (fun j => witnessVarName (0 + j)) =
      (List.range channels.length).map witnessVarName := by
    apply List.map_congr_left; intro j _; simp
  rw [hWNamesEq] at evTail
  set wNames := (List.range channels.length).map witnessVarName
  have hndPub : pubParams.Nodup := (List.nodup_append.mp hnd).1
  have hndW : wNames.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj : ∀ a ∈ pubParams, ∀ b ∈ wNames, a ≠ b := (List.nodup_append.mp hnd).2.2
  have hlenW : wNames.length = wPtrs.length := by simp [wNames, hlenPtrs]
  have hlenWs : ws.length = channels.length := by
    rw [List.Forall₂.length_eq hWsRel, hlenPtrs]
  set envAll := (wNames.zip wPtrs).reverse ++ pubParams.zip pub
  have hlookAll : ∀ i (hi : i < (pubParams ++ wNames).length),
      envAll.find? (·.1 == (pubParams ++ wNames)[i]) =
        some ((pubParams ++ wNames)[i], (pub ++ wPtrs)[i]'(by simp [hlenPub, hlenW] at hi ⊢; omega)) := by
    intro i hi
    by_cases hlt : i < pubParams.length
    · have hgetL : (pubParams ++ wNames)[i] = pubParams[i] := List.getElem_append_left hlt
      have hgetR : (pub ++ wPtrs)[i]'(by simp [hlenPub, hlenW] at hi ⊢; omega) =
          pub[i]'(by omega) := List.getElem_append_left (by omega)
      rw [hgetL, hgetR]
      have hnot : pubParams[i] ∉ ((wNames.zip wPtrs).reverse).map Prod.fst := by
        rw [List.map_reverse, List.map_fst_zip (by omega), List.mem_reverse]
        intro hmem
        exact hdisj pubParams[i] (List.getElem_mem _) pubParams[i] hmem rfl
      rw [find?_append_left_of_not_mem hnot]
      exact find?_zip_nodup hndPub hlenPub.symm i hlt
    · have hj : i - pubParams.length < wNames.length := by simp at hi; omega
      have hgetL : (pubParams ++ wNames)[i] = wNames[i - pubParams.length] :=
        List.getElem_append_right (by omega)
      have hgetR : (pub ++ wPtrs)[i]'(by simp [hlenPub, hlenW] at hi ⊢; omega) =
          wPtrs[i - pubParams.length]'(by omega) := by
        have h1 : pub.length ≤ i := by omega
        rw [List.getElem_append_right h1]
        congr 1; omega
      rw [hgetL, hgetR]
      exact find?_append_some_left (find?_reverse_zip_nodup hndW hlenW (i - pubParams.length) hj)
  have hqName : qualifyName checkFnName = checkFnName := by
    simp [qualifyName, hchkQual]
  have hEvalInner : ∀ {h0 h1 : Heap F} {v : SourceValue F},
      EvalExpr world [] envAll
        (qualifyExprF F (callE checkFnName ((pubParams ++ wNames).map vE))) h0 v h1 →
      EvalFn world checkFnName (pub ++ wPtrs) h0 v h1 := by
    intro h0 h1 v evC
    simp only [callE, qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map, hqName] at evC
    obtain ⟨vs, hm, evArgs, evFn⟩ := evalExpr_call_inv evC
    rw [List.map_map, List.map_map] at evArgs
    have evArgs' : EvalArgs world [] envAll ((pubParams ++ wNames).map (fun nm => .var nm)) h0 vs hm := by
      have hmap := qualifyExprF_map_vE (F := F) (pubParams ++ wNames)
      simpa [Function.comp_def, hmap] using evArgs
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_eq (by simp [hlenPub, hlenW]) hlookAll evArgs'
    exact evFn
  cases assertOk
  · simp only [Bool.false_eq_true, ↓reduceIte] at evTail ⊢
    exact ⟨ws, wPtrs, hMid, hlenWs, extMid, hWsRel, hEvalInner evTail⟩
  · simp only [↓reduceIte] at evTail ⊢
    simp only [letE, seqE, vE, litE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_one] at evTail
    obtain ⟨vOk, h1, evCall, evAssertSeq⟩ := evalExpr_let_bind_inv evTail
    have evFn := hEvalInner evCall
    obtain ⟨_, h2, evAssert, evUnit⟩ := evalExpr_let_wildcard_inv evAssertSeq
    cases evAssert with
    | builtin hargs happ =>
      cases hargs with | cons evVar t1 =>
      cases t1 with | cons evLit1 t2 =>
      cases t2
      obtain ⟨hlOk, rfl⟩ := evalExpr_var_inv evVar; simp at hlOk; subst hlOk
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
      simp only [Builtin.apply] at happ
      obtain ⟨_, hEq1, _⟩ := Aiur.evalAssertEq_ok.mp happ
      subst hEq1
      cases evUnit with
      | tuple htu =>
        cases htu
        exact ⟨ws, wPtrs, hMid, hlenWs, extMid, hWsRel, rfl, evFn⟩

/-- **Certified NP Existential Backward Soundness (`witness_wrapper_sound`)**:
if `wrapperEntry` reads checked `StarkIO` / `KzgIO` witness channels and delegates to any
backward-sound inner predicate `checkFnName`, then ANY accepted derivation
`EvalFn world wrapperEntry pub h (.field 1) h'` guarantees the existence of finite,
valid (`< 256`) byte-list witnesses `ws : List (List UInt8)` satisfying `Spec pub ws` —
regardless of untrusted host hint responses! -/
theorem witness_wrapper_sound
    {world : World F} (hsio : StarkIOWorld world) (hkio : KzgIOWorld world)
    {wrapperEntry checkFnName : String}
    {pubParams : List String} {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn world wrapperEntry pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn world checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue F)} {h h' : Heap F}
    (ev : EvalFn world wrapperEntry pub h (.field 1) h') :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws := by
  obtain ⟨ws, wPtrs, hMid, hlen, _, hRel, evInner⟩ :=
    witness_wrapper_eval_inner_of_readers (fun ⟨kind, _⟩ _ => by
      cases kind with
      | stark => exact hsio
      | kzg => exact hkio) hchkQual hnd hwrap ev
  exact ⟨ws, hlen, fun b _ => isValidByteList_ofUInt8List b,
    hSpec pub hMid h' wPtrs ws hRel evInner⟩

/-- **Certified NP Existential Backward Soundness for `--assert-ok` (`()`-returning) wrappers**:
any successful `EvalFn world wrapperEntry pub h (.tuple []) h'` guarantees the existence of
finite, valid (`< 256`) byte-list witnesses `ws : List (List UInt8)` satisfying `Spec pub ws`. -/
theorem witness_wrapper_assertOk_sound
    {world : World F} (hsio : StarkIOWorld world) (hkio : KzgIOWorld world)
    {wrapperEntry checkFnName : String}
    {pubParams : List String} {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn world wrapperEntry pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName true)))
    {Spec : List (SourceValue F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn world checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue F)} {h h' : Heap F}
    (ev : EvalFn world wrapperEntry pub h (.tuple []) h') :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws := by
  obtain ⟨ws, wPtrs, hMid, hlen, _, hRel, _, evInner⟩ :=
    witness_wrapper_eval_inner_of_readers (fun ⟨kind, _⟩ _ => by
      cases kind with
      | stark => exact hsio
      | kzg => exact hkio) hchkQual hnd hwrap ev
  exact ⟨ws, hlen, fun b _ => isValidByteList_ofUInt8List b,
    hSpec pub hMid h' wPtrs ws hRel evInner⟩

end SoundnessProofs

theorem isPlainExpr_ixvmIoReadTail4Fn : isPlainExpr ixvmIoReadTail4Fn.body = true := rfl

theorem isPlainExpr_ixvmIoReadChunks4Fn : isPlainExpr ixvmIoReadChunks4Fn.body = true := rfl

theorem isPlainExpr_ixvmIoReadChunks32Fn : isPlainExpr ixvmIoReadChunks32Fn.body = true := rfl

theorem isPlainExpr_ixvmIoReadByteStreamFn : isPlainExpr ixvmIoReadByteStreamFn.body = true := rfl

theorem isPlainExpr_ixvmIoReadStreamFn : isPlainExpr ixvmIoReadStreamFn.body = true := rfl

theorem isPlainExpr_ixvmIoReadClaimFn : isPlainExpr ixvmIoReadClaimFn.body = true := rfl

theorem isPlainExpr_ixvmIoReadInfoFn : isPlainExpr ixvmIoReadInfoFn.body = true := rfl

theorem isPlainExpr_ixvmIoReadInfoWordsFn : isPlainExpr ixvmIoReadInfoWordsFn.body = true := by decide

theorem isPlainExpr_ixvmIoReadTagFn : isPlainExpr ixvmIoReadTagFn.body = true := rfl

theorem isPlainExpr_ixvmIoReadTagWordsFn : isPlainExpr ixvmIoReadTagWordsFn.body = true := by decide

theorem isPlainExpr_ixvmIoStreamNilFn : isPlainExpr ixvmIoStreamNilFn.body = true := rfl

theorem isPlainExpr_ixvmIoStreamConsFn : isPlainExpr ixvmIoStreamConsFn.body = true := rfl

theorem isPlainExpr_ixvmIoStreamCons2Fn : isPlainExpr ixvmIoStreamCons2Fn.body = true := rfl

theorem isPlainExpr_ixvmIoStreamCons4Fn : isPlainExpr ixvmIoStreamCons4Fn.body = true := rfl

theorem isPlainExpr_ixvmIoStreamStepFn : isPlainExpr ixvmIoStreamStepFn.body = true := rfl

theorem isPlainExpr_ixvmIoAddressToStreamFn : isPlainExpr ixvmIoAddressToStreamFn.body = true := rfl

theorem isPlainExpr_ixvmIoStreamToAddr32Fn : isPlainExpr ixvmIoStreamToAddr32Fn.body = true := by decide

/-! ### Certified `Prog::D<id>` ↔ `Bytes::Stream` / `[Field; 32]` / `DigestWords` Adapters -/

theorem isPlainExpr_streamToDataByteListBody (d : DataByteListDesc) :
    isPlainExpr (streamToDataByteListBody d) = true := rfl

theorem isPlainExpr_dataByteListToStreamBody (d : DataByteListDesc) :
    isPlainExpr (dataByteListToStreamBody d) = true := rfl

private theorem isPlainExpr_dataByteListToAddr32BodyAux (d : DataByteListDesc) :
    ∀ k (cur : Expr), isPlainExpr cur = true →
      isPlainExpr (dataByteListToAddr32BodyAux d k cur) = true
  | 0, cur, hcur => by
    simp [dataByteListToAddr32BodyAux, isPlainExpr, hcur]
    rfl
  | k + 1, cur, hcur => by
    simp only [dataByteListToAddr32BodyAux, isPlainExpr, hcur, Bool.true_and]
    exact isPlainExpr_dataByteListToAddr32BodyAux d k _ rfl

theorem isPlainExpr_dataByteListToAddr32Body (d : DataByteListDesc) :
    isPlainExpr (dataByteListToAddr32Body d) = true :=
  isPlainExpr_dataByteListToAddr32BodyAux d 32 (vE "xs") rfl

private theorem isPlainExpr_fields32ToDataByteListAux (d : DataByteListDesc) (fsVar : String) :
    ∀ k, isPlainExpr (fields32ToDataByteListAux d fsVar k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [fields32ToDataByteListAux, isPlainExpr, isPlainList, vE, Bool.true_and, Bool.and_true]
    exact isPlainExpr_fields32ToDataByteListAux d fsVar k

theorem isPlainExpr_fields32ToDataByteListExpr (d : DataByteListDesc) (fsVar : String) :
    isPlainExpr (fields32ToDataByteListExpr d fsVar) = true :=
  isPlainExpr_fields32ToDataByteListAux d fsVar 32

theorem isPlainExpr_fields8ToDigestWordsExpr (d : DigestWordsDesc) (wsVar : String) :
    isPlainExpr (fields8ToDigestWordsExpr d wsVar) = true := by simp [fields8ToDigestWordsExpr, isPlainExpr, isPlainList, vE, List.range_succ]

/-! ### `Obj`-Boxed Element Adapters for `DataByteList` & `DigestWords`

When `ShapeInfer` widens a `ByteList.cons` byte field or a `DigestWords` word field to
`Obj` (e.g. through polymorphic `Option`/`List` flows in larger circuits), these adapters
pack/unpack `Obj::N(b)` directly so `IxVMIO::*` and `Blake3::*` remain exact. -/

theorem isPlainExpr_streamToObjByteListBody (d : DataByteListDesc) :
    isPlainExpr (streamToObjByteListBody d) = true := rfl

theorem isPlainExpr_objByteListToStreamBody (d : DataByteListDesc) :
    isPlainExpr (objByteListToStreamBody d) = true := rfl

private theorem isPlainExpr_objByteListToAddr32BodyAux (d : DataByteListDesc) :
    ∀ k (cur : Expr), isPlainExpr cur = true →
      isPlainExpr (objByteListToAddr32BodyAux d k cur) = true
  | 0, cur, hcur => by
    simp [objByteListToAddr32BodyAux, isPlainExpr, hcur]
    rfl
  | k + 1, cur, hcur => by
    simp only [objByteListToAddr32BodyAux, isPlainExpr, hcur, Bool.true_and]
    exact isPlainExpr_objByteListToAddr32BodyAux d k _ rfl

theorem isPlainExpr_objByteListToAddr32Body (d : DataByteListDesc) :
    isPlainExpr (objByteListToAddr32Body d) = true :=
  isPlainExpr_objByteListToAddr32BodyAux d 32 (vE "xs") rfl

private theorem isPlainExpr_fields32ToObjByteListAux (d : DataByteListDesc) (fsVar : String) :
    ∀ k, isPlainExpr (fields32ToObjByteListAux d fsVar k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [fields32ToObjByteListAux, Lower.natE, Lower.mk, isPlainExpr, isPlainList, vE,
      Bool.true_and, Bool.and_true]
    exact isPlainExpr_fields32ToObjByteListAux d fsVar k

theorem isPlainExpr_fields32ToObjByteListExpr (d : DataByteListDesc) (fsVar : String) :
    isPlainExpr (fields32ToObjByteListExpr d fsVar) = true :=
  isPlainExpr_fields32ToObjByteListAux d fsVar 32

private theorem isPlainExpr_field8Item (fieldIsObj : List Bool) (wsVar : String) (i : Nat) :
    isPlainExpr (if fieldIsObj[i]?.getD false then Lower.natE (.index (vE wsVar) i) else .index (vE wsVar) i) = true := by
  cases fieldIsObj[i]?.getD false <;> rfl

theorem isPlainExpr_fields8ToDigestWordsMixedExpr (d : DigestWordsDesc)
    (fieldIsObj : List Bool) (wsVar : String) :
    isPlainExpr (fields8ToDigestWordsMixedExpr d fieldIsObj wsVar) = true := by
  simp only [fields8ToDigestWordsMixedExpr, isPlainExpr, List.range, List.range.loop, List.map,
    isPlainList, isPlainExpr_field8Item, Bool.and_self]

/-! ### `Obj`-Spine & `tailIsObj` Adapters for `DataByteList`

When `ShapeInfer` widens the recursive tail of `ByteList.cons` to `Obj` (producing
`D<id>::C_cons(head, tail : Obj)` where `tail` holds `Obj::C_nil()` /
`Obj::C_cons(&Obj::N(b), &rest)`), these adapters bridge `Bytes::Stream` and `[Field; 32]`
directly to `D<id>` and `Obj`. -/

theorem isPlainExpr_streamToObjSpineBody (d : DataByteListDesc) :
    isPlainExpr (streamToObjSpineBody d) = true := rfl

theorem isPlainExpr_objSpineToStreamBody (d : DataByteListDesc) :
    isPlainExpr (objSpineToStreamBody d) = true := rfl

theorem isPlainExpr_streamToTailObjByteListBody (d : DataByteListDesc) (headIsObj : Bool) :
    isPlainExpr (streamToTailObjByteListBody d headIsObj) = true := by
  cases headIsObj <;> rfl

theorem isPlainExpr_tailObjByteListToStreamBody (d : DataByteListDesc) (headIsObj : Bool) :
    isPlainExpr (tailObjByteListToStreamBody d headIsObj) = true := by
  cases headIsObj <;> rfl

private theorem isPlainExpr_objSpineToAddr32BodyAux (d : DataByteListDesc) :
    ∀ k (cur : Expr), isPlainExpr cur = true →
      isPlainExpr (objSpineToAddr32BodyAux d k cur) = true
  | 0, cur, hcur => by
    simp [objSpineToAddr32BodyAux, isPlainExpr, hcur]
    rfl
  | k + 1, cur, hcur => by
    simp only [objSpineToAddr32BodyAux, isPlainExpr, hcur, Bool.true_and]
    exact isPlainExpr_objSpineToAddr32BodyAux d k _ rfl

theorem isPlainExpr_tailObjByteListToAddr32Body (d : DataByteListDesc) (headIsObj : Bool) :
    isPlainExpr (tailObjByteListToAddr32Body d headIsObj) = true := by
  cases headIsObj <;>
    exact isPlainExpr_objSpineToAddr32BodyAux d 31 (vE (addrRestVar 0)) rfl

private theorem isPlainExpr_fields32ToObjSpineAux (d : DataByteListDesc) (fsVar : String) :
    ∀ k, isPlainExpr (fields32ToObjSpineAux d fsVar k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [fields32ToObjSpineAux, Lower.natE, Lower.mk, isPlainExpr, isPlainList, vE,
      Bool.true_and, Bool.and_true]
    exact isPlainExpr_fields32ToObjSpineAux d fsVar k

theorem isPlainExpr_objSpineToAddr32Body (d : DataByteListDesc) :
    isPlainExpr (objSpineToAddr32Body d) = true :=
  isPlainExpr_objSpineToAddr32BodyAux d 32 (vE "xs") rfl

theorem isPlainExpr_fields32ToObjSpineExpr (d : DataByteListDesc) (fsVar : String) :
    isPlainExpr (fields32ToObjSpineExpr d fsVar) = true :=
  isPlainExpr_fields32ToObjSpineAux d fsVar 32

theorem isPlainExpr_fields32ToTailObjByteListExpr (d : DataByteListDesc) (headIsObj : Bool)
    (fsVar : String) :
    isPlainExpr (fields32ToTailObjByteListExpr d headIsObj fsVar) = true := by
  cases headIsObj with
  | false =>
    simp [fields32ToTailObjByteListExpr, isPlainExpr, isPlainList, vE,
      isPlainExpr_fields32ToObjSpineAux]
  | true =>
    simp [fields32ToTailObjByteListExpr, Lower.natE, Lower.mk, isPlainExpr, isPlainList, vE,
      isPlainExpr_fields32ToObjSpineAux]

section IxVMWorldAndSoundness

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadTail4BodyF : isPlainExpr (ixvmIoReadTail4BodyF (F := F)) = true := by
  rw [ixvmIoReadTail4BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadChunks4BodyF : isPlainExpr (ixvmIoReadChunks4BodyF (F := F)) = true := by
  rw [ixvmIoReadChunks4BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadChunks32BodyF : isPlainExpr (ixvmIoReadChunks32BodyF (F := F)) = true := by
  rw [ixvmIoReadChunks32BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadByteStreamBodyF : isPlainExpr (ixvmIoReadByteStreamBodyF (F := F)) = true := by
  rw [ixvmIoReadByteStreamBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadStreamBodyF : isPlainExpr (ixvmIoReadStreamBodyF (F := F)) = true := by
  rw [ixvmIoReadStreamBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadClaimBodyF : isPlainExpr (ixvmIoReadClaimBodyF (F := F)) = true := by
  rw [ixvmIoReadClaimBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadInfoBodyF : isPlainExpr (ixvmIoReadInfoBodyF (F := F)) = true := by
  rw [ixvmIoReadInfoBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadInfoWordsBodyF : isPlainExpr (ixvmIoReadInfoWordsBodyF (F := F)) = true := by
  rw [ixvmIoReadInfoWordsBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadTagBodyF : isPlainExpr (ixvmIoReadTagBodyF (F := F)) = true := by
  rw [ixvmIoReadTagBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoReadTagWordsBodyF : isPlainExpr (ixvmIoReadTagWordsBodyF (F := F)) = true := by
  rw [ixvmIoReadTagWordsBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamNilBodyF : isPlainExpr (ixvmIoStreamNilBodyF (F := F)) = true := by
  rw [ixvmIoStreamNilBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamConsBodyF : isPlainExpr (ixvmIoStreamConsBodyF (F := F)) = true := by
  rw [ixvmIoStreamConsBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamCons2BodyF : isPlainExpr (ixvmIoStreamCons2BodyF (F := F)) = true := by
  rw [ixvmIoStreamCons2BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamCons4BodyF : isPlainExpr (ixvmIoStreamCons4BodyF (F := F)) = true := by
  rw [ixvmIoStreamCons4BodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamStepBodyF : isPlainExpr (ixvmIoStreamStepBodyF (F := F)) = true := by
  rw [ixvmIoStreamStepBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoAddressToStreamBodyF : isPlainExpr (ixvmIoAddressToStreamBodyF (F := F)) = true := by
  rw [ixvmIoAddressToStreamBodyF, Lower.isPlainExpr_map]; rfl

omit [DecidableEq F] in
theorem isPlainExpr_ixvmIoStreamToAddr32BodyF : isPlainExpr (ixvmIoStreamToAddr32BodyF (F := F)) = true := by
  rw [ixvmIoStreamToAddr32BodyF, Lower.isPlainExpr_map]; rfl

theorem ixvmIOWorld_of_check {s : Generic.Source F}
    (hb : WitnessByteContracts s.world)
    (htf : ∀ v h r h', EvalFn s.world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h)
    (h : checkIxvmIOFunctions s = true) :
    IxVMIOWorld s.world := by
  simp only [checkIxvmIOFunctions, checkFnBody, Bool.and_eq_true, and_assoc] at h
  obtain ⟨ht4, hc4, hc16, h1, h2, h3, h4, h4w, h5, h5_64, h5w, h6, h7, h7b, h7d, h8, h9, h10⟩ := h
  exact {
    bytes := hb
    u8_to_field := htf
    read_tail4 := worldHasFn_of_check s (by decide) ht4
    read_chunks4 := worldHasFn_of_check s (by decide) hc4
    read_chunks32 := worldHasFn_of_check s (by decide) hc16
    read_byte_stream := worldHasFn_of_check s (by decide) h1
    read_stream := worldHasFn_of_check s (by decide) h2
    read_claim := worldHasFn_of_check s (by decide) h3
    read_info := worldHasFn_of_check s (by decide) h4
    read_info_words := worldHasFn_of_check s (by decide) h4w
    read_tag := worldHasFn_of_check s (by decide) h5
    read_tag64 := worldHasFn_of_check s (by decide) h5_64
    read_tag_words := worldHasFn_of_check s (by decide) h5w
    stream_nil := worldHasFn_of_check s (by decide) h6
    stream_cons := worldHasFn_of_check s (by decide) h7
    stream_cons2 := worldHasFn_of_check s (by decide) h7b
    stream_cons4 := worldHasFn_of_check s (by decide) h7d
    stream_step := worldHasFn_of_check s (by decide) h8
    address_to_stream := worldHasFn_of_check s (by decide) h9
    stream_to_addr32 := worldHasFn_of_check s (by decide) h10
  }

/-- Build `IxVMIOWorld` directly from `Blake3Spec.Blake3LibraryWorld` and `checkIxvmIOFunctions`. -/
theorem ixvmIOWorld_of_blake3 {s : Generic.Source F}
    (lib : Blake3Spec.Blake3LibraryWorld s.world)
    (h : checkIxvmIOFunctions s = true) :
    IxVMIOWorld s.world :=
  ixvmIOWorld_of_check (witnessByteContracts_of_blake3 lib)
    (fun _ _ _ _ ev => Blake3Spec.eval_u8_to_field lib ev) h

private theorem evalExpr_let_array8_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 x4 x5 x6 x7 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .bind x4, .bind x5, .bind x6, .bind x7]) e b) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExpr world types
        ([(x0, v0), (x1, v1), (x2, v2), (x3, v3),
          (x4, v4), (x5, v5), (x6, v6), (x7, v7)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world d types locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world d types ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_assertEq_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExpr world types locals e0 h v h1 ∧
      EvalExpr world types locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

private theorem evalExpr_tuple3_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.tuple [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h' ∧
      r = .tuple [v0, v1, v2] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    exact ⟨_, _, _, _, _, h0, h1, h2, rfl⟩

private theorem evalExprN_call0_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < d ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call4_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2, e3]) h r h') :
    ∃ d' v0 v1 v2 v3 h1 h2 h3 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 hm ∧
      EvalFnN world d' name [v0, v1, v2, v3] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  exact ⟨d', _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, hcal⟩

private theorem find?_cons_ne {α : Type} {x nm : String} {v : α} {xs : List (String × α)}
    (hne : nm ≠ x) : ((x, v) :: xs).find? (·.1 == nm) = xs.find? (·.1 == nm) := by
  simp [List.find?, beq_eq_false_iff_ne.mpr (Ne.symm hne)]

private theorem find?_cons_eq {α : Type} {x : String} {v : α} {xs : List (String × α)} :
    ((x, v) :: xs).find? (·.1 == x) = some (x, v) := by
  simp [List.find?]

private theorem ixvmU8Var_inj {i j : Nat} (h : ixvmU8Var i = ixvmU8Var j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 1) h
  simp [ixvmU8Var, String.toList_append] at h1
  exact Lower.localName_inj (by simp [Lower.localName, h1])

private theorem ixvmU8Var_ne_of_ne {i j : Nat} (hne : i ≠ j) :
    ixvmU8Var i ≠ ixvmU8Var j :=
  fun h => hne (ixvmU8Var_inj h)

private theorem ixvmU8Var_ne_upad (i : Nat) :
    ixvmU8Var i ≠ "_upad" := by
  intro h
  have h1 := congrArg (fun s => s.toList[0]?) h
  simp [ixvmU8Var, String.toList_append] at h1

private theorem ixvmU8Var_ne_tail (i : Nat) :
    ixvmU8Var i ≠ "tail" := by
  intro h
  have h1 := congrArg (fun s => s.toList[0]?) h
  simp [ixvmU8Var, String.toList_append] at h1

private theorem ixvmByteVar_ne_tail (i : Nat) :
    ixvmByteVar i ≠ "tail" := by
  intro h
  have h1 := congrArg (fun s => s.toList[0]?) h
  simp [ixvmByteVar, String.toList_append] at h1

private theorem evalExprN_ixvmHintBytesFrom_inv {world : World F} {d : Nat}
    {body : Aiur.Generic.Expr Nat} :
    ∀ (k i : Nat) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExprN world d [] locals ((ixvmHintBytesFrom i k body).map (Nat.cast : Nat → F)) h r h' →
      ∃ (locals' : Environment F Nat) (hm : Heap F),
        Heap.Extends h hm ∧
        (∀ nm, (∀ j < k, nm ≠ ixvmByteVar (i + j)) →
          locals'.find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
        EvalExprN world d [] locals' (body.map (Nat.cast : Nat → F)) hm r h'
  | 0, _, locals, h, _, _, ev => ⟨locals, h, Heap.Extends.refl _, fun _ _ => rfl, ev⟩
  | k + 1, i, locals, _, h', r, ev => by
    simp only [ixvmHintBytesFrom, letE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
    obtain ⟨vb, h1, evH, evRest⟩ := evalExprN_let_bind_inv ev
    obtain ⟨locals', hm, ext1m, hkeep, evBody⟩ :=
      evalExprN_ixvmHintBytesFrom_inv k (i + 1) ((ixvmByteVar i, vb) :: locals) h1 h' r evRest
    refine ⟨locals', hm, evH.heap_extends.trans ext1m, ?_, evBody⟩
    intro nm hne
    rw [hkeep nm (fun j hj => by
          have hidx : i + 1 + j = i + (j + 1) := by omega
          rw [hidx]; exact hne (j + 1) (by omega)),
        find?_cons_ne (by simpa using hne 0 (by omega))]

private theorem evalExprN_ixvmValidatePairsFrom_inv {world : World F} {d : Nat}
    (hix : IxVMIOWorld world) {body : Aiur.Generic.Expr Nat} :
    ∀ (k i : Nat) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExprN world d [] locals ((ixvmValidatePairsFrom i k body).map (Nat.cast : Nat → F)) h r h' →
      ∃ (locals' : Environment F Nat) (bs : List UInt8) (hlen : bs.length = k),
        (∀ j (hj : j < k),
          locals'.find? (·.1 == ixvmU8Var (i + j)) =
            some (ixvmU8Var (i + j), .field ((bs[j]'(by omega)).toNat : F))) ∧
        (∀ nm, (∀ j < k, nm ≠ ixvmU8Var (i + j)) → nm ≠ "_upad" →
          locals'.find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
        EvalExprN world d [] locals' (body.map (Nat.cast : Nat → F)) h r h' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i locals h h' r ev
    match k with
    | 0 =>
      exact ⟨locals, [], rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl, ev⟩
    | 1 =>
      simp only [ixvmValidatePairsFrom, callE, vE, litE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨vu0, vup, h1, evFF, evBody⟩ := evalExprN_let_tuple2_inv ev
      obtain ⟨_, _, _, _, _, _, e0, e1, hcal⟩ := evalExprN_call2_inv evFF
      obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
      obtain ⟨ht, rfl, a0, _, ha0, _, hEq0, _⟩ := hix.bytes.u8_from_fields _ _ _ _ _ hcal.toEvalFn
      subst hEq0
      injection ht with hc; injection hc with heq0 hc'; injection hc' with heq1 _
      subst heq0 heq1
      refine ⟨(ixvmU8Var i, .field (a0 : F)) :: ("_upad", .field ((0 : Nat) : F)) :: locals,
        [UInt8.ofNat a0], rfl, ?_, ?_, evBody⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.add_zero, List.getElem_cons_zero, toNat_ofNat_lt ha0]
        exact find?_cons_eq
      · intro nm hne hup
        rw [find?_cons_ne (by simpa using hne 0 (by omega)), find?_cons_ne hup]
    | k' + 2 =>
      simp only [ixvmValidatePairsFrom, callE, vE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨vu0, vu1, h1, evFF, evRest⟩ := evalExprN_let_tuple2_inv ev
      obtain ⟨_, _, _, _, _, _, e0, e1, hcal⟩ := evalExprN_call2_inv evFF
      obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
      obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
      obtain ⟨ht, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hix.bytes.u8_from_fields _ _ _ _ _ hcal.toEvalFn
      injection ht with hc; injection hc with heq0 hc'; injection hc' with heq1 _
      subst heq0 heq1
      obtain ⟨locals', restBs, hlenR, hgetR, hkeepR, evBody⟩ :=
        ih k' (by omega) (i + 2)
          ((ixvmU8Var i, .field (a0 : F)) :: (ixvmU8Var (i + 1), .field (a1 : F)) :: locals)
          _ h' r evRest
      refine ⟨locals', UInt8.ofNat a0 :: UInt8.ofNat a1 :: restBs, by simp [hlenR], ?_, ?_, evBody⟩
      · intro j hj
        match j with
        | 0 =>
          simp only [Nat.add_zero, List.getElem_cons_zero, toNat_ofNat_lt ha0]
          rw [hkeepR (ixvmU8Var i)
                (fun m _ => ixvmU8Var_ne_of_ne (by omega))
                (ixvmU8Var_ne_upad i)]
          exact find?_cons_eq
        | 1 =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, toNat_ofNat_lt ha1]
          rw [hkeepR (ixvmU8Var (i + 1))
                (fun m _ => ixvmU8Var_ne_of_ne (by omega))
                (ixvmU8Var_ne_upad (i + 1)),
              find?_cons_ne (ixvmU8Var_ne_of_ne (by omega))]
          exact find?_cons_eq
        | j' + 2 =>
          have hidx : i + (j' + 2) = (i + 2) + j' := by omega
          simp only [hidx, List.getElem_cons_succ]
          exact hgetR j' (by omega)
      · intro nm hne hup
        rw [hkeepR nm (fun m hm => by
              have hidx : i + 2 + m = i + (m + 2) := by omega
              rw [hidx]; exact hne (m + 2) (by omega)) hup,
            find?_cons_ne (by simpa using hne 0 (by omega)),
            find?_cons_ne (hne 1 (by omega))]

private theorem evalExprN_ixvmConsChainFrom_inv {world : World F} {d : Nat}
    {tail : Aiur.Generic.Expr Nat} :
    ∀ (k i : Nat) (bs : List UInt8) (hlen : bs.length = k)
      (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F)
      (_ : ∀ j (hj : j < k),
        locals.find? (·.1 == ixvmU8Var (i + j)) =
          some (ixvmU8Var (i + j), .field ((bs[j]'(by omega)).toNat : F)))
      (_ : ∀ vTl hTl,
        EvalExprN world d [] locals (tail.map (Nat.cast : Nat → F)) h vTl hTl →
        Heap.Extends h hTl ∧ ∃ tailBs : List UInt8, ByteStreamRel hTl tailBs vTl),
      EvalExprN world d [] locals
        ((ixvmConsChainFrom .field i k tail).map (Nat.cast : Nat → F)) h r h' →
      Heap.Extends h h' ∧ ∃ tailBs : List UInt8, ByteStreamRel h' (bs ++ tailBs) r
  | 0, _, bs, hlen, _, _, h', r, _, hTail, ev => by
    cases bs with
    | nil => exact hTail r h' ev
    | cons _ _ => simp at hlen
  | k + 1, i, bs, hlen, locals, h, h', r, hlU, hTail, ev => by
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [ixvmConsChainFrom, listConsE, vE, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨vHd, vTl, h1, h2, evU, evRest, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field ev
      obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evU
      have h0 := hlU 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [h0] at hl0; injection hl0 with hp; injection hp with _ hEq; subst hEq
      have hlenR : rest.length = k := by simpa using hlen
      have hlUR : ∀ j (hj : j < k),
          locals.find? (·.1 == ixvmU8Var (i + 1 + j)) =
            some (ixvmU8Var (i + 1 + j), .field ((rest[j]'(by omega)).toNat : F)) := by
        intro j hj
        have h1 := hlU (j + 1) (Nat.succ_lt_succ hj)
        have hidx : i + 1 + j = i + (j + 1) := by omega
        rw [hidx]
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨extRest, tailBs, hRelRest⟩ :=
        evalExprN_ixvmConsChainFrom_inv k (i + 1) rest hlenR locals _ h2 vTl hlUR hTail evRest
      have hRel := ByteStreamRel.allocCons (b := b) hRelRest
      exact ⟨heap_extends_snoc_right _ extRest, tailBs, by simpa [byteStreamEnum, bv] using hRel⟩

private theorem evalExprN_ixvmReadTailArm_sound {world : World F} {d : Nat}
    (hix : IxVMIOWorld world) (k : Nat)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      ((ixvmReadTailArm k .field).map (Nat.cast : Nat → F)) h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  unfold ixvmReadTailArm at ev
  obtain ⟨locals1, h1, ext01, _, evVal⟩ := evalExprN_ixvmHintBytesFrom_inv k 0 locals h h' r ev
  obtain ⟨locals2, bs, hlen, hlU, _, evChain⟩ :=
    evalExprN_ixvmValidatePairsFrom_inv hix k 0 locals1 h1 h' r evVal
  obtain ⟨ext12, tailBs, hRel⟩ :=
    evalExprN_ixvmConsChainFrom_inv k 0 bs hlen locals2 h1 h' r hlU (fun vTl hTl evNil => by
      simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evNil
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evNil
      exact ⟨Heap.Extends.snoc _ _, [], ByteStreamRel.allocNil _⟩) evChain
  exact ⟨ext01.trans ext12, bs ++ tailBs, hRel⟩

private theorem ixvmIo_read_tail4_sound_N
    {world : World F} (hix : IxVMIOWorld world) {d : Nat}
    {ch idx rem r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d "IxVMIO::read_tail4" [ch, idx, rem] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  obtain ⟨_, body⟩ := evalFnN_plain_inv hix.read_tail4 isPlainExpr_ixvmIoReadTail4BodyF ev
  simp only [ixvmIoReadTail4BodyF, ixvmReadTail4Body, matchE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, hm, _, _, evRem, hsel, evArm⟩ := evalExprN_match_inv body
  obtain ⟨_, hhm⟩ := evalExprN_var_inv evRem; subst hm
  rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hsel2
  · exact evalExprN_ixvmReadTailArm_sound hix 1 evArm
  rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hselW
  · exact evalExprN_ixvmReadTailArm_sound hix 2 evArm
  obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
  exact evalExprN_ixvmReadTailArm_sound hix 3 evArm

private theorem evalFnN_ixvmReadChunks_sound
    {world : World F} (hix : IxVMIOWorld world) (k : Nat) (fnName : String)
    (hfn : WorldHasFn world fnName ["channel", "idx", "q", "tail"]
      ((ixvmReadChunksBody k fnName .field).map (Nat.cast : Nat → F)))
    (hplain : isPlainExpr ((ixvmReadChunksBody k fnName .field).map (Nat.cast : Nat → F)) = true) :
    ∀ (d : Nat) (ch idx q tail : SourceValue F) (tailBs : List UInt8) (h r h'),
      ByteStreamRel h tailBs tail →
      EvalFnN world d fnName [ch, idx, q, tail] h r h' →
      Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro ch idx q tail tailBs h r h' htail ev
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain ev
    simp only [ixvmReadChunksBody, matchE, vE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨_, hm, _, _, evQ, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨_, hhm⟩ := evalExprN_var_inv evQ; subst hm
    rcases selectArm_lit_inv hsel with ⟨rfl, rfl⟩ | hselW
    · obtain ⟨hl, hhr⟩ := evalExprN_var_inv evArm
      subst hhr
      dsimp only [List.nil_append, List.zip, List.zipWith] at hl
      rw [find?_cons_ne (by decide), find?_cons_ne (by decide), find?_cons_ne (by decide),
          find?_cons_eq] at hl
      injection hl with hp; injection hp with _ hEq; subst hEq
      exact ⟨Heap.Extends.refl _, tailBs, htail⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
      obtain ⟨locals1, h1, ext01, hkeep1, evVal⟩ :=
        evalExprN_ixvmHintBytesFrom_inv k 0 _ h h' r evArm
      obtain ⟨locals2, bs, hlen, hlU, hkeep2, evTailLet⟩ :=
        evalExprN_ixvmValidatePairsFrom_inv hix k 0 locals1 h1 h' r evVal
      simp only [letE, callE, litE, addE, subE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evTailLet
      obtain ⟨vTail, h2, evRecCall, evChain⟩ := evalExprN_let_bind_inv evTailLet
      obtain ⟨d', vc, vi, vq, vt, h1a, h1b, h1c, h1d, hlt, ec, ei, eq, et, evRec⟩ :=
        evalExprN_call4_inv evRecCall
      obtain ⟨hlT, hht⟩ := evalExprN_var_inv et
      subst h1d
      rw [hkeep2 "tail" (fun m _ => Ne.symm (ixvmU8Var_ne_tail _)) (by decide),
          hkeep1 "tail" (fun m _ => Ne.symm (ixvmByteVar_ne_tail _))] at hlT
      dsimp only [List.nil_append, List.zip, List.zipWith] at hlT
      rw [find?_cons_ne (by decide), find?_cons_ne (by decide), find?_cons_ne (by decide),
          find?_cons_eq] at hlT
      injection hlT with hp; injection hp with _ hEqT; subst vt
      have ext1c : Heap.Extends h1 h1c :=
        ec.heap_extends.trans (ei.heap_extends.trans eq.heap_extends)
      obtain ⟨extTail, recBs, hTailRel⟩ :=
        ih d' hlt vc vi vq tail tailBs h1c vTail h2 (htail.mono (ext01.trans ext1c)) evRec
      have hlU' : ∀ j (hj : j < k),
          (("tail", vTail) :: locals2).find? (·.1 == ixvmU8Var (0 + j)) =
            some (ixvmU8Var (0 + j), .field ((bs[j]'(by omega)).toNat : F)) := by
        intro j hj
        rw [find?_cons_ne (by simpa using ixvmU8Var_ne_tail j)]
        exact hlU j hj
      obtain ⟨extChain, tailBs', hRel⟩ :=
        evalExprN_ixvmConsChainFrom_inv k 0 bs hlen (("tail", vTail) :: locals2) h2 h' r hlU'
          (fun vTl hTl evTl => by
            simp only [Aiur.Generic.Expr.map] at evTl
            obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTl
            rw [find?_cons_eq] at hlTl; injection hlTl with hp; injection hp with _ hEq; subst hEq
            exact ⟨Heap.Extends.refl _, recBs, hTailRel⟩) evChain
      exact ⟨ext01.trans (ext1c.trans (extTail.trans extChain)), bs ++ tailBs', hRel⟩

private theorem ixvmIo_read_byte_stream_sound_N
    {world : World F} (hix : IxVMIOWorld world)
    {d : Nat} {ch idx len r : SourceValue F} {h h' : Heap F}
    (ev : EvalFnN world d "IxVMIO::read_byte_stream" [ch, idx, len] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, ByteStreamRel h' bs r := by
  obtain ⟨_, body⟩ := evalFnN_plain_inv hix.read_byte_stream isPlainExpr_ixvmIoReadByteStreamBodyF ev
  simp only [ixvmIoReadByteStreamBodyF, ixvmReadByteStreamBody, letE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
  obtain ⟨_, h1, ev1, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, h2, ev2, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, h3, ev3, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, h4, ev4, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨_, h5, ev5, k5⟩ := evalExprN_let_bind_inv k4
  obtain ⟨_, h6, ev6, k6⟩ := evalExprN_let_bind_inv k5
  obtain ⟨_, h7, ev7, k7⟩ := evalExprN_let_bind_inv k6
  obtain ⟨_, h8, ev8, k8⟩ := evalExprN_let_bind_inv k7
  have ext08 : Heap.Extends h h8 :=
    ev1.heap_extends.trans (ev2.heap_extends.trans (ev3.heap_extends.trans
      (ev4.heap_extends.trans (ev5.heap_extends.trans (ev6.heap_extends.trans
        (ev7.heap_extends.trans ev8.heap_extends))))))
  obtain ⟨vt0, ht0, evT0, kT1⟩ := evalExprN_let_bind_inv k8
  simp only [matchE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evT0
  have hT0 : Heap.Extends h8 ht0 ∧ ∃ bs0 : List UInt8, ByteStreamRel ht0 bs0 vt0 := by
    obtain ⟨_, hm0, _, _, evLo2, hsel0, evArm0⟩ := evalExprN_match_inv evT0
    obtain ⟨_, hhm0⟩ := evalExprN_var_inv evLo2; subst hm0
    rcases selectArm_lit_inv hsel0 with ⟨rfl, rfl⟩ | hsel0W
    · simp only [listNilE, Aiur.Generic.Expr.map, List.map] at evArm0
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evArm0
      exact ⟨Heap.Extends.snoc _ _, [], ByteStreamRel.allocNil _⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hsel0W
      obtain ⟨_, _, _, _, h8a, h8b, h8c, _, e0, e1, e2, evRT4⟩ := evalExprN_call3_inv evArm0
      obtain ⟨_, hh8a⟩ := evalExprN_var_inv e0; subst h8a
      obtain ⟨_, hh8b⟩ := evalExprN_var_inv e1; subst h8b
      obtain ⟨_, hh8c⟩ := evalExprN_var_inv e2; subst h8c
      exact ixvmIo_read_tail4_sound_N hix evRT4
  obtain ⟨extT0, bs0, hRel0⟩ := hT0
  obtain ⟨vt1, ht1, evT1, kQ16⟩ := evalExprN_let_bind_inv kT1
  simp only [matchE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evT1
  have hT1 : Heap.Extends ht0 ht1 ∧ ∃ bs1 : List UInt8, ByteStreamRel ht1 bs1 vt1 := by
    obtain ⟨_, hm1, _, _, evMid2, hsel1, evArm1⟩ := evalExprN_match_inv evT1
    obtain ⟨_, hhm1⟩ := evalExprN_var_inv evMid2; subst hm1
    rcases selectArm_lit_inv hsel1 with ⟨rfl, rfl⟩ | hsel1W
    · obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evArm1
      dsimp only [List.nil_append] at hl0
      rw [find?_cons_eq] at hl0; injection hl0 with hp; injection hp with _ hEq0
      rw [← hEq0]
      exact ⟨Heap.Extends.refl _, bs0, hRel0⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hsel1W
      obtain ⟨_, _, _, _, v3, h9a, h9b, h9c, h9d, _, e0, e1, e2, e3, evRC4⟩ :=
        evalExprN_call4_inv evArm1
      obtain ⟨_, hh9a⟩ := evalExprN_var_inv e0; subst h9a
      obtain ⟨_, hh9b⟩ := evalExprN_var_inv e1; subst h9b
      obtain ⟨_, hh9c⟩ := evalExprN_var_inv e2; subst h9c
      obtain ⟨hl0, hh9d⟩ := evalExprN_var_inv e3; subst h9d
      dsimp only [List.nil_append] at hl0
      rw [find?_cons_eq] at hl0; injection hl0 with hp; injection hp with _ hEq0; subst v3
      exact evalFnN_ixvmReadChunks_sound hix 4 "IxVMIO::read_chunks4" hix.read_chunks4
        isPlainExpr_ixvmIoReadChunks4BodyF _ _ _ _ _ bs0 _ _ _ hRel0 evRC4
  obtain ⟨extT1, bs1, hRel1⟩ := hT1
  simp only [matchE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at kQ16
  have hQ16 : Heap.Extends ht1 h' ∧ ∃ bs2 : List UInt8, ByteStreamRel h' bs2 r := by
    obtain ⟨_, hm2, _, _, evQ16, hsel2, evArm2⟩ := evalExprN_match_inv kQ16
    obtain ⟨_, hhm2⟩ := evalExprN_var_inv evQ16; subst hm2
    rcases selectArm_lit_inv hsel2 with ⟨rfl, rfl⟩ | hsel2W
    · obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evArm2
      dsimp only [List.nil_append] at hl1
      rw [find?_cons_eq] at hl1; injection hl1 with hp; injection hp with _ hEq1
      rw [← hEq1]
      exact ⟨Heap.Extends.refl _, bs1, hRel1⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hsel2W
      obtain ⟨_, _, _, _, v3, ha0, ha1, ha2, ha3, _, e0, e1, e2, e3, evRC16⟩ :=
        evalExprN_call4_inv evArm2
      obtain ⟨_, hha0⟩ := evalExprN_var_inv e0; subst ha0
      obtain ⟨_, hha1⟩ := evalExprN_var_inv e1; subst ha1
      obtain ⟨_, hha2⟩ := evalExprN_var_inv e2; subst ha2
      obtain ⟨hl1, hha3⟩ := evalExprN_var_inv e3; subst ha3
      dsimp only [List.nil_append] at hl1
      rw [find?_cons_eq] at hl1; injection hl1 with hp; injection hp with _ hEq1; subst v3
      exact evalFnN_ixvmReadChunks_sound hix 32 "IxVMIO::read_chunks32" hix.read_chunks32
        isPlainExpr_ixvmIoReadChunks32BodyF _ _ _ _ _ bs1 _ _ _ hRel1 evRC16
  obtain ⟨extQ16, bs2, hRel2⟩ := hQ16
  exact ⟨ext08.trans (extT0.trans (extT1.trans extQ16)), bs2, hRel2⟩

/-- **Certified soundness of `IxVMIO::read_byte_stream`**. -/
theorem ixvmIo_read_byte_stream_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch idx len r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_byte_stream" [ch, idx, len] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨ext, bs, hrel⟩ := ixvmIo_read_byte_stream_sound_N hix evN
  exact ⟨ext, bs, hrel, isValidByteList_ofUInt8List bs⟩

/-- **Certified soundness of `IxVMIO::read_stream`**. -/
theorem ixvmIo_read_stream_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch idx len r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_stream" [ch, idx, len] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.read_stream isPlainExpr_ixvmIoReadStreamBodyF ev
  simp only [ixvmIoReadStreamBodyF, ixvmReadStreamBody, callE, vE,
    Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨_, _, _, _, _, _, ec, ei, el, evCall⟩ := evalExpr_call3_inv body
  obtain ⟨_, rfl⟩ := evalExpr_var_inv ec
  obtain ⟨_, rfl⟩ := evalExpr_var_inv ei
  obtain ⟨_, rfl⟩ := evalExpr_var_inv el
  exact ixvmIo_read_byte_stream_sound hix evCall

/-- **Certified soundness of `IxVMIO::read_claim`**: regardless of untrusted `"ixvm.io.claim"`
and `"ixvm.io.read"` advice, any successful derivation extends the heap and yields a valid
finite `List UInt8` `Bytes::Stream`. -/
theorem ixvmIo_read_claim_sound
    {world : World F} (hix : IxVMIOWorld world)
    {d0 d1 d2 d3 d4 d5 d6 d7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_claim" [d0, d1, d2, d3, d4, d5, d6, d7] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.read_claim isPlainExpr_ixvmIoReadClaimBodyF ev
  simp only [ixvmIoReadClaimBodyF, ixvmReadClaimBody, callE, vE, litE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vIdx, vLen, h1, evHint, evCall⟩ := evalExpr_let_tuple2_inv body
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dH, evHN⟩ := Backward.EvalExprN.ofEvalExpr evHint
    exact evHN.heap_extends
  obtain ⟨_, _, _, _, _, _, e0, e1, e2, evRead⟩ := evalExpr_call3_inv evCall
  obtain ⟨_, rfl⟩ := evalExpr_literal_inv e0
  obtain ⟨_, rfl⟩ := evalExpr_var_inv e1
  obtain ⟨_, rfl⟩ := evalExpr_var_inv e2
  obtain ⟨extR, bs, hrel, hval⟩ := ixvmIo_read_stream_sound hix evRead
  exact ⟨ext01.trans extR, bs, hrel, hval⟩

/-- **Certified soundness of `IxVMIO::read_info`**: regardless of untrusted `"ixvm.io.info"`
and `"ixvm.io.read"` advice, any successful derivation extends the heap and yields a valid
finite `List UInt8` `Bytes::Stream`. -/
theorem ixvmIo_read_info_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_info" [ch, key] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.read_info isPlainExpr_ixvmIoReadInfoBodyF ev
  simp only [ixvmIoReadInfoBodyF, ixvmReadInfoBody, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vIdx, vLen, h1, evHint, evCall⟩ := evalExpr_let_tuple2_inv body
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dH, evHN⟩ := Backward.EvalExprN.ofEvalExpr evHint
    exact evHN.heap_extends
  obtain ⟨_, _, _, _, _, _, e0, e1, e2, evRead⟩ := evalExpr_call3_inv evCall
  obtain ⟨_, rfl⟩ := evalExpr_var_inv e0
  obtain ⟨_, rfl⟩ := evalExpr_var_inv e1
  obtain ⟨_, rfl⟩ := evalExpr_var_inv e2
  obtain ⟨extR, bs, hrel, hval⟩ := ixvmIo_read_stream_sound hix evRead
  exact ⟨ext01.trans extR, bs, hrel, hval⟩

private theorem evalExpr_let_hint_var_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {pat : Aiur.Generic.Pattern F}
    {ty : Aiur.Generic.Ty} {x nm : String} {b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.letValue pat (.hint ty (.var x) nm) b) h r h') :
    ∃ bindings, EvalExpr world types (bindings ++ locals) b h r h' := by
  cases ev with
  | letValue hv _ hb =>
    cases hv with
    | hint evX _ =>
      obtain ⟨_, rfl⟩ := evalExpr_var_inv evX
      exact ⟨_, hb⟩

private theorem evalArgs_all_var_heap {world : World F} {types : Types}
    {locals : Environment F Nat} {h h' : Heap F} :
    ∀ {es : List (Aiur.Generic.Expr F)} {vs : List (SourceValue F)},
      (∀ e ∈ es, ∃ x, e = .var x) →
      EvalArgs world types locals es h vs h' →
      h' = h
  | [], _, _, .nil => rfl
  | _ :: _, _, hvars, .cons hev hrest => by
    obtain ⟨x, rfl⟩ := hvars _ List.mem_cons_self
    obtain ⟨_, rfl⟩ := evalExpr_var_inv hev
    exact evalArgs_all_var_heap (fun e he => hvars e (List.mem_cons_of_mem _ he)) hrest

private theorem evalExpr_array_map_var_inv {α : Type} {world : World F} {types : Types}
    {locals : Environment F Nat} {xs : List α} {nameOf : α → String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.array (xs.map fun i => .var (nameOf i))) h r h') :
    h' = h := by
  cases ev with
  | array hargs =>
    exact evalArgs_all_var_heap (by
      intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      exact ⟨nameOf i, rfl⟩) hargs

private theorem evalExpr_foldr_unpackWord4_inv {world : World F} {types : Types}
    {idxs : List Nat} {body : Expr} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      ((idxs.foldr ixvmUnpackWord4 body).map (Nat.cast : Nat → F)) h r h') :
    ∃ locals', EvalExpr world types locals' (body.map (Nat.cast : Nat → F)) h r h' := by
  induction idxs generalizing locals with
  | nil => exact ⟨locals, ev⟩
  | cons i rest ih =>
    simp only [List.foldr_cons, ixvmUnpackWord4, vE, Aiur.Generic.Expr.map] at ev
    obtain ⟨_, evNext⟩ := evalExpr_let_hint_var_inv ev
    exact ih evNext

/-- **Certified soundness of `IxVMIO::read_info_words`**: unpacks 8 LE u32 words via
`"bytes_le"` and delegates to `IxVMIO::read_info`, returning a checked `Bytes::Stream`
extending the heap monotonically. -/
theorem ixvmIo_read_info_words_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch d0 d1 d2 d3 d4 d5 d6 d7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_info_words" [ch, d0, d1, d2, d3, d4, d5, d6, d7] h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.read_info_words isPlainExpr_ixvmIoReadInfoWordsBodyF ev
  simp only [ixvmIoReadInfoWordsBodyF, ixvmReadInfoWordsBody, ixvmWithKey32] at body
  obtain ⟨_, body'⟩ := evalExpr_foldr_unpackWord4_inv body
  simp only [callE, vE, Aiur.Generic.Expr.map, List.map, List.map_map, Function.comp_def] at body'
  obtain ⟨_, _, _, _, evCh, evKey, evRead⟩ := evalExpr_call2_inv body'
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh
  have hh2 := evalExpr_array_map_var_inv evKey
  subst hh2
  exact ixvmIo_read_info_sound hix evRead

/-- Shared soundness proof for `IxVMIO::read_tag` (`[Field; 32]`) and `IxVMIO::read_tag64`
(`[Field; 64]`): regardless of untrusted `"ixvm.io.tag"` and `"bytes_le"` advice, any
successful derivation leaves the heap unchanged and yields a canonical field element `< 2^56`. -/
private theorem ixvmIo_read_tag_common_sound
    {world : World F} (hix : IxVMIOWorld world)
    {fnName : String}
    (hFn : WorldHasFn world fnName ["channel", "key"] ixvmIoReadTagBodyF)
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world fnName [ch, key] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hFn isPlainExpr_ixvmIoReadTagBodyF ev
  simp only [ixvmIoReadTagBodyF, ixvmReadTagBody, letE, seqE, callE, vE, litE, addE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨vTag, h1, evTagH, body1⟩ := evalExpr_let_bind_inv body
  cases evTagH with | hint evTagKey _ =>
  obtain ⟨_, _, _, evCh, evKey, _⟩ := evalExpr_tuple2_inv evTagKey
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evKey
  obtain ⟨vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, h2, evBytesH, body2⟩ := evalExpr_let_array8_inv body1
  generalize hrB : (Value.tuple [vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7] : SourceValue F) = rb at evBytesH
  cases evBytesH with | hint evTV _ =>
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evTV
  -- Check b0, b1
  obtain ⟨_, _, evC01, body3⟩ := evalExpr_let_wildcard_inv body2
  obtain ⟨_, _, _, _, e0, e1, hcal01⟩ := evalExpr_call2_inv evC01
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv e1; simp at hl1; subst hl1
  obtain ⟨_, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := hix.bytes.u8_from_fields _ _ _ _ _ hcal01
  -- Check b2, b3
  obtain ⟨_, _, evC23, body4⟩ := evalExpr_let_wildcard_inv body3
  obtain ⟨_, _, _, _, e2, e3, hcal23⟩ := evalExpr_call2_inv evC23
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv e3; simp at hl3; subst hl3
  obtain ⟨_, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ := hix.bytes.u8_from_fields _ _ _ _ _ hcal23
  -- Check b4, b5
  obtain ⟨_, _, evC45, body5⟩ := evalExpr_let_wildcard_inv body4
  obtain ⟨_, _, _, _, e4, e5, hcal45⟩ := evalExpr_call2_inv evC45
  obtain ⟨hl4, rfl⟩ := evalExpr_var_inv e4; simp at hl4; subst hl4
  obtain ⟨hl5, rfl⟩ := evalExpr_var_inv e5; simp at hl5; subst hl5
  obtain ⟨_, rfl, a4, a5, ha4, ha5, rfl, rfl⟩ := hix.bytes.u8_from_fields _ _ _ _ _ hcal45
  -- Check b6
  obtain ⟨_, _, evC6, body6⟩ := evalExpr_let_wildcard_inv body5
  obtain ⟨_, _, e6, hcal6⟩ := evalExpr_call1_inv evC6
  obtain ⟨hl6, rfl⟩ := evalExpr_var_inv e6; simp at hl6; subst hl6
  obtain ⟨_, rfl, a6, ha6, rfl⟩ := hix.bytes.u8_from_field _ _ _ _ hcal6
  -- Assert b7 = 0
  obtain ⟨_, _, evA7, body7⟩ := evalExpr_let_wildcard_inv body6
  obtain ⟨_, _, e7, e0z, _⟩ := evalExpr_assertEq_inv evA7
  obtain ⟨hl7, rfl⟩ := evalExpr_var_inv e7; simp at hl7; subst hl7
  obtain ⟨_, rfl⟩ := evalExpr_literal_inv e0z
  -- Evaluate rec = a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6)))))
  obtain ⟨vRec, _, evRec, body8⟩ := evalExpr_let_bind_inv body7
  obtain ⟨_, _, _, er0, em0, hopA0⟩ := evalExpr_binary_inv evRec
  obtain ⟨hlr0, rfl⟩ := evalExpr_var_inv er0; simp at hlr0; subst hlr0
  obtain ⟨_, _, _, el256_0, ea1, hopM0⟩ := evalExpr_binary_inv em0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_0
  obtain ⟨_, _, _, er1, em1, hopA1⟩ := evalExpr_binary_inv ea1
  obtain ⟨hlr1, rfl⟩ := evalExpr_var_inv er1; simp at hlr1; subst hlr1
  obtain ⟨_, _, _, el256_1, ea2, hopM1⟩ := evalExpr_binary_inv em1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_1
  obtain ⟨_, _, _, er2, em2, hopA2⟩ := evalExpr_binary_inv ea2
  obtain ⟨hlr2, rfl⟩ := evalExpr_var_inv er2; simp at hlr2; subst hlr2
  obtain ⟨_, _, _, el256_2, ea3, hopM2⟩ := evalExpr_binary_inv em2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_2
  obtain ⟨_, _, _, er3, em3, hopA3⟩ := evalExpr_binary_inv ea3
  obtain ⟨hlr3, rfl⟩ := evalExpr_var_inv er3; simp at hlr3; subst hlr3
  obtain ⟨_, _, _, el256_3, ea4, hopM3⟩ := evalExpr_binary_inv em3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_3
  obtain ⟨_, _, _, er4, em4, hopA4⟩ := evalExpr_binary_inv ea4
  obtain ⟨hlr4, rfl⟩ := evalExpr_var_inv er4; simp at hlr4; subst hlr4
  obtain ⟨_, _, _, el256_4, ea5, hopM4⟩ := evalExpr_binary_inv em4
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_4
  obtain ⟨_, _, _, er5, em5, hopA5⟩ := evalExpr_binary_inv ea5
  obtain ⟨hlr5, rfl⟩ := evalExpr_var_inv er5; simp at hlr5; subst hlr5
  obtain ⟨_, _, _, el256_5, er6, hopM5⟩ := evalExpr_binary_inv em5
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el256_5
  obtain ⟨hlr6, rfl⟩ := evalExpr_var_inv er6; simp at hlr6; subst hlr6
  simp only [evalBinOp, Except.ok.injEq] at hopM5; subst hopM5
  simp only [evalBinOp, Except.ok.injEq] at hopA5; subst hopA5
  simp only [evalBinOp, Except.ok.injEq] at hopM4; subst hopM4
  simp only [evalBinOp, Except.ok.injEq] at hopA4; subst hopA4
  simp only [evalBinOp, Except.ok.injEq] at hopM3; subst hopM3
  simp only [evalBinOp, Except.ok.injEq] at hopA3; subst hopA3
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hopA2; subst hopA2
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hopA1; subst hopA1
  simp only [evalBinOp, Except.ok.injEq] at hopM0; subst hopM0
  simp only [evalBinOp, Except.ok.injEq] at hopA0; subst hopA0
  -- Assert rec = tag and return tag
  obtain ⟨_, _, evARec, evRet⟩ := evalExpr_let_wildcard_inv body8
  obtain ⟨vEq, _, eRecV, eTagV, _⟩ := evalExpr_assertEq_inv evARec
  obtain ⟨hlRec, rfl⟩ := evalExpr_var_inv eRecV; simp at hlRec; subst hlRec
  obtain ⟨hlTag, rfl⟩ := evalExpr_var_inv eTagV; simp at hlTag
  obtain ⟨hlRet, rfl⟩ := evalExpr_var_inv evRet; simp at hlRet
  refine ⟨rfl, a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * a6))))),
    by omega, ?_⟩
  rw [← hlRet, hlTag]
  push_cast
  rfl

/-- **Certified soundness of `IxVMIO::read_tag`**: regardless of untrusted `"ixvm.io.tag"`
and `"bytes_le"` advice, any successful derivation leaves the heap unchanged and yields
a canonical field element `< 2^56`. -/
theorem ixvmIo_read_tag_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_tag" [ch, key] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) :=
  ixvmIo_read_tag_common_sound hix hix.read_tag ev

/-- **Certified soundness of `IxVMIO::read_tag64`**: regardless of untrusted `"ixvm.io.tag"`
(64-byte `B2M16` key) and `"bytes_le"` advice, any successful derivation leaves the heap
unchanged and yields a canonical field element `< 2^56`. -/
theorem ixvmIo_read_tag64_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_tag64" [ch, key] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) :=
  ixvmIo_read_tag_common_sound hix hix.read_tag64 ev

/-- **Certified soundness of `IxVMIO::read_tag_words`**: unpacks 8 LE u32 words via
`"bytes_le"` and delegates to `IxVMIO::read_tag`, leaving the heap unchanged and returning
a canonical `< 2^56` field element. -/
theorem ixvmIo_read_tag_words_sound
    {world : World F} (hix : IxVMIOWorld world)
    {ch d0 d1 d2 d3 d4 d5 d6 d7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::read_tag_words" [ch, d0, d1, d2, d3, d4, d5, d6, d7] h r h') :
    h' = h ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.read_tag_words isPlainExpr_ixvmIoReadTagWordsBodyF ev
  simp only [ixvmIoReadTagWordsBodyF, ixvmReadTagWordsBody, ixvmWithKey32] at body
  obtain ⟨_, body'⟩ := evalExpr_foldr_unpackWord4_inv body
  simp only [callE, vE, Aiur.Generic.Expr.map, List.map, List.map_map, Function.comp_def] at body'
  obtain ⟨_, _, _, _, evCh, evKey, evTag⟩ := evalExpr_call2_inv body'
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evCh
  have hh2 := evalExpr_array_map_var_inv evKey
  subst hh2
  exact ixvmIo_read_tag_sound hix evTag

/-- **Certified soundness of `IxVMIO::stream_nil`**. -/
theorem ixvmIo_stream_nil_sound
    {world : World F} (hix : IxVMIOWorld world)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::stream_nil" [] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' [] r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_nil isPlainExpr_ixvmIoStreamNilBodyF ev
  simp only [ixvmIoStreamNilBodyF, listNilE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨dN, evN⟩ := Backward.EvalExprN.ofEvalExpr body
  obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field evN
  exact ⟨Heap.Extends.snoc _ _, ByteStreamRel.allocNil _⟩

/-- **Certified soundness of `IxVMIO::stream_cons`**. -/
theorem ixvmIo_stream_cons_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} {vb tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h bs tailPtr)
    (ev : EvalFn world "IxVMIO::stream_cons" [vb, tailPtr] h r h') :
    Heap.Extends h h' ∧ ∃ b : UInt8, vb = .field (b.toNat : F) ∧ ByteStreamRel h' (b :: bs) r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_cons isPlainExpr_ixvmIoStreamConsBodyF ev
  simp only [ixvmIoStreamConsBodyF, ixvmStreamConsBody, listConsE, callE, vE,
    Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨dN, evN⟩ := Backward.EvalExprN.ofEvalExpr body
  obtain ⟨_, _, _, _, evFF, evTl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evN
  obtain ⟨_, _, _, _, evB, hcal⟩ := evalExprN_call1_inv evFF
  obtain ⟨hlB, rfl⟩ := evalExprN_var_inv evB; simp at hlB; subst hlB
  obtain ⟨rfl, rfl, a, ha, rfl⟩ := hix.bytes.u8_from_field _ _ _ _ hcal.toEvalFn
  obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTl; simp at hlTl; subst hlTl
  have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat a) htail
  refine ⟨Heap.Extends.snoc _ _, UInt8.ofNat a, ?_, ?_⟩
  · rw [toNat_ofNat_lt ha]
  · simpa [byteStreamEnum, bv_ofNat ha] using hRel

/-- **Certified soundness of `IxVMIO::stream_cons2`**. -/
theorem ixvmIo_stream_cons2_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} {vb0 vb1 tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h bs tailPtr)
    (ev : EvalFn world "IxVMIO::stream_cons2" [vb0, vb1, tailPtr] h r h') :
    Heap.Extends h h' ∧ ∃ b0 b1 : UInt8,
      vb0 = .field (b0.toNat : F) ∧ vb1 = .field (b1.toNat : F) ∧
      ByteStreamRel h' (b0 :: b1 :: bs) r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_cons2 isPlainExpr_ixvmIoStreamCons2BodyF ev
  simp only [ixvmIoStreamCons2BodyF, ixvmStreamCons2Body, listConsE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨dN, evN⟩ := Backward.EvalExprN.ofEvalExpr body
  obtain ⟨vu0, vu1, _, evPair, evBody⟩ := evalExprN_let_tuple2_inv evN
  obtain ⟨_, _, _, _, _, _, evB0, evB1, hcal01⟩ := evalExprN_call2_inv evPair
  obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
  obtain ⟨hlB1, rfl⟩ := evalExprN_var_inv evB1; simp at hlB1; subst hlB1
  obtain ⟨hPairEq, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal01.toEvalFn
  injection hPairEq with htl0; injection htl0 with hu0 htl1; injection htl1 with hu1 _
  subst hu0 hu1
  obtain ⟨_, _, _, _, evU0, evInner, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evBody
  obtain ⟨hlU0, rfl⟩ := evalExprN_var_inv evU0; simp at hlU0; subst hlU0
  obtain ⟨_, _, _, _, evU1, evTl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evInner
  obtain ⟨hlU1, rfl⟩ := evalExprN_var_inv evU1; simp at hlU1; subst hlU1
  obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTl; simp at hlTl; subst hlTl
  have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat a0)
    (ByteStreamRel.allocCons (b := UInt8.ofNat a1) htail)
  refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
    UInt8.ofNat a0, UInt8.ofNat a1, ?_, ?_, ?_⟩
  · rw [toNat_ofNat_lt ha0]
  · rw [toNat_ofNat_lt ha1]
  · simpa [byteStreamEnum, bv_ofNat ha0, bv_ofNat ha1] using hRel

/-- **Certified soundness of `IxVMIO::stream_cons4`**. -/
theorem ixvmIo_stream_cons4_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} {vb0 vb1 vb2 vb3 tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h bs tailPtr)
    (ev : EvalFn world "IxVMIO::stream_cons4" [vb0, vb1, vb2, vb3, tailPtr] h r h') :
    Heap.Extends h h' ∧ ∃ b0 b1 b2 b3 : UInt8,
      vb0 = .field (b0.toNat : F) ∧ vb1 = .field (b1.toNat : F) ∧
      vb2 = .field (b2.toNat : F) ∧ vb3 = .field (b3.toNat : F) ∧
      ByteStreamRel h' (b0 :: b1 :: b2 :: b3 :: bs) r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_cons4 isPlainExpr_ixvmIoStreamCons4BodyF ev
  simp only [ixvmIoStreamCons4BodyF, ixvmStreamCons4Body, listConsE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨dN, evN⟩ := Backward.EvalExprN.ofEvalExpr body
  obtain ⟨vu0, vu1, _, evPair01, evRest1⟩ := evalExprN_let_tuple2_inv evN
  obtain ⟨_, _, _, _, _, _, evB0, evB1, hcal01⟩ := evalExprN_call2_inv evPair01
  obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
  obtain ⟨hlB1, rfl⟩ := evalExprN_var_inv evB1; simp at hlB1; subst hlB1
  obtain ⟨hPair01, rfl, a0, a1, ha0, ha1, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal01.toEvalFn
  injection hPair01 with htl0; injection htl0 with hu0 htl1; injection htl1 with hu1 _
  subst hu0 hu1
  obtain ⟨vu2, vu3, _, evPair23, evBody⟩ := evalExprN_let_tuple2_inv evRest1
  obtain ⟨_, _, _, _, _, _, evB2, evB3, hcal23⟩ := evalExprN_call2_inv evPair23
  obtain ⟨hlB2, rfl⟩ := evalExprN_var_inv evB2; simp at hlB2; subst hlB2
  obtain ⟨hlB3, rfl⟩ := evalExprN_var_inv evB3; simp at hlB3; subst hlB3
  obtain ⟨hPair23, rfl, a2, a3, ha2, ha3, rfl, rfl⟩ :=
    hix.bytes.u8_from_fields _ _ _ _ _ hcal23.toEvalFn
  injection hPair23 with htl2; injection htl2 with hu2 htl3; injection htl3 with hu3 _
  subst hu2 hu3
  obtain ⟨_, _, _, _, evU0, evInner1, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evBody
  obtain ⟨hlU0, rfl⟩ := evalExprN_var_inv evU0; simp at hlU0; subst hlU0
  obtain ⟨_, _, _, _, evU1, evInner2, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evInner1
  obtain ⟨hlU1, rfl⟩ := evalExprN_var_inv evU1; simp at hlU1; subst hlU1
  obtain ⟨_, _, _, _, evU2, evInner3, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evInner2
  obtain ⟨hlU2, rfl⟩ := evalExprN_var_inv evU2; simp at hlU2; subst hlU2
  obtain ⟨_, _, _, _, evU3, evTl, rfl, rfl⟩ := evalExprN_store_listCons_inv ty_subst_nil_field evInner3
  obtain ⟨hlU3, rfl⟩ := evalExprN_var_inv evU3; simp at hlU3; subst hlU3
  obtain ⟨hlTl, rfl⟩ := evalExprN_var_inv evTl; simp at hlTl; subst hlTl
  have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat a0)
    (ByteStreamRel.allocCons (b := UInt8.ofNat a1)
      (ByteStreamRel.allocCons (b := UInt8.ofNat a2)
        (ByteStreamRel.allocCons (b := UInt8.ofNat a3) htail)))
  refine ⟨(((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
      (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
    UInt8.ofNat a0, UInt8.ofNat a1, UInt8.ofNat a2, UInt8.ofNat a3,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [toNat_ofNat_lt ha0]
  · rw [toNat_ofNat_lt ha1]
  · rw [toNat_ofNat_lt ha2]
  · rw [toNat_ofNat_lt ha3]
  · simpa [byteStreamEnum, bv_ofNat ha0, bv_ofNat ha1, bv_ofNat ha2, bv_ofNat ha3] using hRel

/-- **Certified soundness of `IxVMIO::stream_step`**. -/
theorem ixvmIo_stream_step_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxVMIO::stream_step" [sPtr] h r h') :
    h' = h ∧
    match bs with
    | [] => r = .tuple [.field 0, .field 0, sPtr]
    | b :: rest => ∃ restPtr, r = .tuple [.field 1, .field (b.toNat : F), restPtr] ∧
        ByteStreamRel h rest restPtr := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_step isPlainExpr_ixvmIoStreamStepBodyF ev
  simp only [ixvmIoStreamStepBodyF, ixvmStreamStepBody, matchE, callE, vE, litE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨vNode, hm, patBinds, armBody, evLoad, hsel, evArm⟩ := evalExpr_match_inv body
  cases evLoad with
  | load evS hget =>
    obtain ⟨hlS, rfl⟩ := evalExpr_var_inv evS; simp at hlS; subst hlS
    cases hbs with
    | @nil addr hcell =>
      simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
      subst hget
      rcases selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hmiss, _⟩
      · simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm0
        subst hm0
        obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExpr_tuple3_inv evArm
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        obtain ⟨hlS', rfl⟩ := evalExpr_var_inv e2; simp at hlS'; subst hlS'
        exact ⟨rfl, rfl⟩
      · simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hmiss
    | @cons b rest addr headVal tailPtr hcell hhead htail =>
      have hheadEq : headVal = .field (b.toNat : F) := hhead
      subst hheadEq
      simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
      subst hget
      rcases selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hsel1⟩
      · simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
          pure, Except.pure] at hm0
      · rcases selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hmiss1, _⟩
        · simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm1
          subst hm1
          obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExpr_tuple3_inv evArm
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
          obtain ⟨vb, _, evB, hcalTF⟩ := evalExpr_call1_inv e1
          obtain ⟨hlB, rfl⟩ := evalExpr_var_inv evB; simp at hlB; subst hlB
          obtain ⟨rfl, rfl⟩ := hix.u8_to_field _ _ _ _ hcalTF
          obtain ⟨hlR, rfl⟩ := evalExpr_var_inv e2; simp at hlR; subst hlR
          exact ⟨rfl, tailPtr, rfl, htail⟩
        · simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            matchListWith, bind, Except.bind, pure, Except.pure] at hmiss1

private theorem qualifyName_of_noDoubleColon {s : String} (h : hasDoubleColon s.toList = false) :
    qualifyName s = Lower.qualified s := by
  simp [qualifyName, h]

private theorem evalExprN_call5_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h1 h2 h3 h4 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 hm ∧
      EvalFnN world d' name [v0, v1, v2, v3, v4] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3 with | cons h4 t4 =>
  cases t4
  exact ⟨d', _, _, _, _, _, _, _, _, _, hm, hlt, h0, h1, h2, h3, h4, hcal⟩

/-- A byte-stream step enters the nil branch or binds the decoded byte and the related tail
before evaluating the cons branch. -/
theorem evalExprN_step_branch_inv
    {world : World F} (hix : IxVMIOWorld world) {depth : Nat}
    {locals : Environment F Nat}
    {hVar bVar rVar sVar : String} {eNil eCons : Aiur.Generic.Expr F}
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hlS : locals.find? (·.1 == sVar) = some (sVar, sPtr))
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalExprN world depth [] locals
      (.letValue (.tuple [.bind hVar, .bind bVar, .bind rVar])
        (.call "IxVMIO::stream_step" (some []) [.var sVar])
        (.matchValue (.var hVar) [(.literal 0, eNil), (.wildcard, eCons)])) h r h') :
    match bs with
    | [] =>
      EvalExprN world depth [] ((hVar, .field 0) :: (bVar, .field 0) :: (rVar, sPtr) :: locals)
        eNil h r h'
    | b :: restBs =>
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        EvalExprN world depth []
          ((hVar, .field 1) :: (bVar, .field (b.toNat : F)) :: (rVar, restPtr) :: locals)
          eCons h r h' := by
  obtain ⟨vHas, vB, vRest, h1, evStepCall, evMatch⟩ := evalExprN_let_tuple3_inv ev
  obtain ⟨_, vs1, _, _, evSV, evStepFn⟩ := evalExprN_call1_inv evStepCall
  obtain ⟨hlS', rfl⟩ := evalExprN_var_inv evSV
  rw [hlS] at hlS'; injection hlS' with hpeq; injection hpeq with _ hsEq; subst hsEq
  obtain ⟨rfl, hStepRes⟩ := ixvmIo_stream_step_sound hix hbs evStepFn.toEvalFn
  obtain ⟨_, _, _, _, evHasV, hsel, evArm⟩ := evalExprN_match_inv evMatch
  obtain ⟨hlH, rfl⟩ := evalExprN_var_inv evHasV; simp at hlH; subst hlH
  cases bs with
  | nil =>
    injection hStepRes with hsc; injection hsc with hhEq hsc'
    injection hsc' with hbEq hsc''; injection hsc'' with hrEq _
    subst hhEq hbEq hrEq
    rcases selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hmiss, _⟩
    · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm0
      subst hm0
      exact evArm
    · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hmiss
  | cons b restBs =>
    obtain ⟨restPtr, hStepEq, hRestRel⟩ := hStepRes
    injection hStepEq with hsc; injection hsc with hhEq hsc'
    injection hsc' with hbEq hsc''; injection hsc'' with hrEq _
    subst hhEq hbEq hrEq
    rcases selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hselW⟩
    · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_singleton_inv hselW
      exact ⟨_, hRestRel, evArm⟩

private theorem evalExprN_mkNil_data_inv {world : World F} {depth : Nat}
    {d : DataByteListDesc} {locals : Environment F Nat}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExprN world depth [] locals
      (.construct (Lower.qualified d.enumName) (some []) d.nilCtor []) h r h') :
    Heap.Extends h h' ∧ DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' [] r := by
  cases ev with
  | construct hargs =>
    cases hargs
    have hInst : instanceName [] (Lower.qualified d.enumName) (some []) = Lower.qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    rw [hInst]
    exact ⟨Heap.Extends.refl _, .nil⟩

private theorem evalExprN_mkCons_data_inv {world : World F} {depth : Nat}
    {d : DataByteListDesc} {locals : Environment F Nat}
    {bVar : String} {eTail : Aiur.Generic.Expr F}
    {b : UInt8} {restBs : List UInt8} {r : SourceValue F} {h h' : Heap F}
    (hlB : locals.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)))
    (ev : EvalExprN world depth [] locals
      (.construct (Lower.qualified d.enumName) (some []) d.consCtor [.var bVar, .store eTail]) h r h')
    (hTailSound : ∀ vTail hTail,
      EvalExprN world depth [] locals eTail h vTail hTail →
      Heap.Extends h hTail ∧ DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor hTail restBs vTail) :
    Heap.Extends h h' ∧ DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' (b :: restBs) r := by
  cases ev with
  | construct hargs =>
    cases hargs with | cons evBV t1 =>
    cases t1 with | cons evSt t2 =>
    cases t2
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv evBV
    rw [hlB] at hl; injection hl with hpeq; injection hpeq with _ hbEq; subst hbEq
    obtain ⟨vTail, hTail, evTail, rfl, rfl⟩ := evalExprN_store_inv evSt
    obtain ⟨extTail, hTailRel⟩ := hTailSound vTail hTail evTail
    have hInst : instanceName [] (Lower.qualified d.enumName) (some []) = Lower.qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    rw [hInst]
    have hValTy : vTail.type = .enum (Lower.qualified d.enumName) := by
      cases hTailRel <;> simp
    rw [hValTy]
    exact ⟨heap_extends_snoc_right _ extTail,
      .cons (by simp) (hTailRel.mono (Heap.Extends.snoc _ _))⟩

private theorem streamToDataByteList_sound_N
    {world : World F} (hix : IxVMIOWorld world)
    (d : DataByteListDesc) (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (streamToDataByteListName d).toList = false)
    (hFn : WorldHasFn world (Lower.qualified (streamToDataByteListName d)) ["s"]
      (qualifyExprF F (streamToDataByteListBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (sPtr r : SourceValue F) (h h' : Heap F),
      ByteStreamRel h bs sPtr →
      EvalFnN world depth (Lower.qualified (streamToDataByteListName d)) [sPtr] h r h' →
      Heap.Extends h h' ∧ DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs sPtr r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (streamToDataByteListBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_streamToDataByteListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    simp only [streamToDataByteListBody, matchE, callE, vE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, qualifyName_of_noDoubleColon hNoCol,
      qualifyName_of_noDoubleColon hNoColFn] at body
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    rw [hqStep] at body
    have h0 := evalExprN_step_branch_inv hix rfl hbs body
    cases bs with
    | nil => exact evalExprN_mkNil_data_inv h0
    | cons b0 rest1 =>
      obtain ⟨r1Ptr, hRel1, ev1⟩ := h0
      have h1 := evalExprN_step_branch_inv hix rfl hRel1 ev1
      cases rest1 with
      | nil =>
        exact evalExprN_mkCons_data_inv rfl h1 fun _ _ e => evalExprN_mkNil_data_inv e
      | cons b1 rest2 =>
        obtain ⟨r2Ptr, hRel2, ev2⟩ := h1
        have h2 := evalExprN_step_branch_inv hix rfl hRel2 ev2
        cases rest2 with
        | nil =>
          exact evalExprN_mkCons_data_inv rfl h2 fun _ _ e1 =>
            evalExprN_mkCons_data_inv rfl e1 fun _ _ e0 =>
              evalExprN_mkNil_data_inv e0
        | cons b2 rest3 =>
          obtain ⟨r3Ptr, hRel3, ev3⟩ := h2
          have h3 := evalExprN_step_branch_inv hix rfl hRel3 ev3
          cases rest3 with
          | nil =>
            exact evalExprN_mkCons_data_inv rfl h3 fun _ _ e2 =>
              evalExprN_mkCons_data_inv rfl e2 fun _ _ e1 =>
                evalExprN_mkCons_data_inv rfl e1 fun _ _ e0 =>
                  evalExprN_mkNil_data_inv e0
          | cons b3 rest4 =>
            obtain ⟨r4Ptr, hRel4, ev4⟩ := h3
            exact evalExprN_mkCons_data_inv rfl ev4 fun _ _ e3 =>
              evalExprN_mkCons_data_inv rfl e3 fun _ _ e2 =>
                evalExprN_mkCons_data_inv rfl e2 fun _ _ e1 =>
                  evalExprN_mkCons_data_inv rfl e1 fun vTail hTail evRecCall => by
                    obtain ⟨d', _, _, hlt, evRV, evRecFn⟩ := evalExprN_call1_inv evRecCall
                    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evRV; simp at hlR; subst hlR
                    exact ih d' hlt rest4 r4Ptr vTail _ hTail hRel4 evRecFn

/-- **Certified soundness of `Prog::_ixvm_stream_to_<D>`**: faithfully converts any
`Bytes::Stream` representing `bs : List UInt8` into `DataByteListRel` for the exact
same `bs`, extending the heap monotonically. -/
theorem streamToDataByteList_sound
    {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (streamToDataByteListName d).toList = false)
    (hFn : WorldHasFn world (Lower.qualified (streamToDataByteListName d)) ["s"]
      (qualifyExprF F (streamToDataByteListBody d)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (Lower.qualified (streamToDataByteListName d)) [sPtr] h r h') :
    Heap.Extends h h' ∧ DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact streamToDataByteList_sound_N hix d hNoCol hNoColFn hFn depth bs sPtr r h h' hbs evN

omit [DecidableEq F] in
private theorem u8_eq_of_field_eq
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {b b' : UInt8} (h : (Value.field (b.toNat : F) : SourceValue F) = .field (b'.toNat : F)) :
    b' = b := by
  injection h with hF
  have hNatEq : b.toNat = b'.toNat := hInj b.toNat b'.toNat b.toNat_lt b'.toNat_lt hF
  cases b; cases b'; simp [UInt8.toNat] at hNatEq; congr 1
  exact BitVec.eq_of_toNat_eq hNatEq.symm

private theorem evalExprN_match_dataByteList_inv
    {world : World F} {depth : Nat} {d : DataByteListDesc}
    {locals : Environment F Nat}
    {eScrut eNil eCons : Aiur.Generic.Expr F} {bVar rVar : String}
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hevScrut : ∀ v' h1, EvalExprN world depth [] locals eScrut h v' h1 → v' = v ∧ h1 = h)
    (hbs : DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalExprN world depth [] locals
      (.matchValue eScrut
        [(.construct (.named (Lower.qualified d.enumName) []) d.nilCtor [], eNil),
         (.construct (.named (Lower.qualified d.enumName) []) d.consCtor [.bind bVar, .bind rVar], eCons)])
      h r h') :
    match bs with
    | [] => EvalExprN world depth [] locals eNil h r h'
    | b :: restBs =>
      ∃ addr tailVal,
        h[addr]? = some tailVal ∧
        DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h restBs tailVal ∧
        EvalExprN world depth []
          ((bVar, .field (b.toNat : F)) :: (rVar, .ptr (.enum (Lower.qualified d.enumName)) addr) :: locals)
          eCons h r h' := by
  obtain ⟨vS, h1, _, _, evScrut, hsel, evArm⟩ := evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := hevScrut vS h1 evScrut
  have hCtorNm : constructorName [] (.named (Lower.qualified d.enumName) []) = Lower.qualified d.enumName := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  cases hbs with
  | nil =>
    rcases selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hmiss, _⟩
    · simp [World.matchPattern, matchPatternWith, hCtorNm,
        matchListWith, bind, Except.bind, pure, Except.pure] at hm0
      subst hm0
      exact evArm
    · simp [World.matchPattern, matchPatternWith, hCtorNm,
        matchListWith, bind, Except.bind, pure, Except.pure] at hmiss
  | @cons b restBs addr tailVal atAddr hTailRel =>
    rcases selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hsel1⟩
    · simp [World.matchPattern, matchPatternWith, hCtorNm, pure, Except.pure] at hm0
    · rcases selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hmiss1, _⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm1
        subst hm1
        exact ⟨addr, tailVal, atAddr, hTailRel, evArm⟩
      · simp [World.matchPattern, matchPatternWith, hCtorNm,
          matchListWith, bind, Except.bind, pure, Except.pure] at hmiss1

private theorem evalExprN_load_dataByteList_inv
    {world : World F} {depth : Nat} {d : DataByteListDesc}
    {locals : Environment F Nat}
    {rPtrVar bVar rVar : String} {eNil eCons : Aiur.Generic.Expr F}
    {bs : List UInt8} {addr : Nat} {tailVal r : SourceValue F} {h h' : Heap F}
    (hlPtr : locals.find? (·.1 == rPtrVar) = some (rPtrVar, .ptr (.enum (Lower.qualified d.enumName)) addr))
    (atAddr : h[addr]? = some tailVal)
    (hbs : DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h bs tailVal)
    (ev : EvalExprN world depth [] locals
      (.matchValue (.load (.var rPtrVar))
        [(.construct (.named (Lower.qualified d.enumName) []) d.nilCtor [], eNil),
         (.construct (.named (Lower.qualified d.enumName) []) d.consCtor [.bind bVar, .bind rVar], eCons)])
      h r h') :
    match bs with
    | [] => EvalExprN world depth [] locals eNil h r h'
    | b :: restBs =>
      ∃ addr' tailVal',
        h[addr']? = some tailVal' ∧
        DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h restBs tailVal' ∧
        EvalExprN world depth []
          ((bVar, .field (b.toNat : F)) :: (rVar, .ptr (.enum (Lower.qualified d.enumName)) addr') :: locals)
          eCons h r h' := by
  refine evalExprN_match_dataByteList_inv (fun v' h1 evL => ?_) hbs ev
  cases evL with
  | load evR hget =>
    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evR
    rw [hlPtr] at hlR; injection hlR with hpeq; injection hpeq with _ hpEq; subst hpEq
    have hTailTy : tailVal.type = .enum (Lower.qualified d.enumName) := by
      cases hbs <;> simp
    simp [loadValue, atAddr, hTailTy, bind, Except.bind, pure, Except.pure] at hget
    exact ⟨hget.symm, rfl⟩

private theorem dataByteListToStream_sound_N
    {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    (d : DataByteListDesc) (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName d).toList = false)
    (hFn : WorldHasFn world (Lower.qualified (dataByteListToStreamName d)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (v r : SourceValue F) (h h' : Heap F),
      DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h bs v →
      EvalFnN world depth (Lower.qualified (dataByteListToStreamName d)) [v] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs v r h h' hbs ev
    have hplain : isPlainExpr (qualifyExprF F (dataByteListToStreamBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_dataByteListToStreamBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    simp only [dataByteListToStreamBody, matchE, callE, vE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, Option.map_some, qualifyName_of_noDoubleColon hNoCol,
      qualifyName_of_noDoubleColon hNoColFn] at body
    have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
    have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
    have hqCons2 : qualifyName "IxVMIO::stream_cons2" = "IxVMIO::stream_cons2" := rfl
    have hqCons4 : qualifyName "IxVMIO::stream_cons4" = "IxVMIO::stream_cons4" := rfl
    rw [hqNil, hqCons, hqCons2, hqCons4] at body
    have h0 := evalExprN_match_dataByteList_inv (fun v' h1 evXs => by
      obtain ⟨hlXs, rfl⟩ := evalExprN_var_inv evXs; simp at hlXs; exact ⟨hlXs.symm, rfl⟩) hbs body
    cases bs with
    | nil =>
      obtain ⟨_, _, evNilFn⟩ := evalExprN_call0_inv h0
      exact ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
    | cons b0 rest1 =>
      obtain ⟨a1, tv1, at1, hRel1, ev1⟩ := h0
      have h1 := evalExprN_load_dataByteList_inv rfl at1 hRel1 ev1
      cases rest1 with
      | nil =>
        obtain ⟨_, _, _, _, _, _, evB0, evNilCall, evConsFn⟩ := evalExprN_call2_inv h1
        obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
        obtain ⟨_, _, evNilFn⟩ := evalExprN_call0_inv evNilCall
        obtain ⟨extNil, hNilStream⟩ := ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
        obtain ⟨extCons, b0', hb0Eq, hConsStream⟩ :=
          ixvmIo_stream_cons_sound hix hNilStream evConsFn.toEvalFn
        have hEq0 := u8_eq_of_field_eq hInj hb0Eq; subst hEq0
        exact ⟨extNil.trans extCons, hConsStream⟩
      | cons b1 rest2 =>
        obtain ⟨a2, tv2, at2, hRel2, ev2⟩ := h1
        have h2 := evalExprN_load_dataByteList_inv rfl at2 hRel2 ev2
        cases rest2 with
        | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evNilCall, evCons2Fn⟩ := evalExprN_call3_inv h2
          obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
          obtain ⟨hlB1, rfl⟩ := evalExprN_var_inv evB1; simp at hlB1; subst hlB1
          obtain ⟨_, _, evNilFn⟩ := evalExprN_call0_inv evNilCall
          obtain ⟨extNil, hNilStream⟩ := ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
          obtain ⟨extC2, b0', b1', hb0Eq, hb1Eq, hStream⟩ :=
            ixvmIo_stream_cons2_sound hix hNilStream evCons2Fn.toEvalFn
          have hEq0 := u8_eq_of_field_eq hInj hb0Eq; subst hEq0
          have hEq1 := u8_eq_of_field_eq hInj hb1Eq; subst hEq1
          exact ⟨extNil.trans extC2, hStream⟩
        | cons b2 rest3 =>
          obtain ⟨a3, tv3, at3, hRel3, ev3⟩ := h2
          have h3 := evalExprN_load_dataByteList_inv rfl at3 hRel3 ev3
          cases rest3 with
          | nil =>
            obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evC1Call, evCons2Fn⟩ := evalExprN_call3_inv h3
            obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
            obtain ⟨hlB1, rfl⟩ := evalExprN_var_inv evB1; simp at hlB1; subst hlB1
            obtain ⟨_, _, _, _, _, _, evB2, evNilCall, evCons1Fn⟩ := evalExprN_call2_inv evC1Call
            obtain ⟨hlB2, rfl⟩ := evalExprN_var_inv evB2; simp at hlB2; subst hlB2
            obtain ⟨_, _, evNilFn⟩ := evalExprN_call0_inv evNilCall
            obtain ⟨extNil, hNilStream⟩ := ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
            obtain ⟨extC1, b2', hb2Eq, hStream1⟩ :=
              ixvmIo_stream_cons_sound hix hNilStream evCons1Fn.toEvalFn
            obtain ⟨extC2, b0', b1', hb0Eq, hb1Eq, hStream2⟩ :=
              ixvmIo_stream_cons2_sound hix hStream1 evCons2Fn.toEvalFn
            have hEq0 := u8_eq_of_field_eq hInj hb0Eq; subst hEq0
            have hEq1 := u8_eq_of_field_eq hInj hb1Eq; subst hEq1
            have hEq2 := u8_eq_of_field_eq hInj hb2Eq; subst hEq2
            exact ⟨(extNil.trans extC1).trans extC2, hStream2⟩
          | cons b3 rest4 =>
            obtain ⟨a4, tv4, at4, hRel4, ev4⟩ := h3
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hRec, _,
              evB0, evB1, evB2, evB3, evRecCall, evCons4Fn⟩ := evalExprN_call5_inv ev4
            obtain ⟨hlB0, rfl⟩ := evalExprN_var_inv evB0; simp at hlB0; subst hlB0
            obtain ⟨hlB1, rfl⟩ := evalExprN_var_inv evB1; simp at hlB1; subst hlB1
            obtain ⟨hlB2, rfl⟩ := evalExprN_var_inv evB2; simp at hlB2; subst hlB2
            obtain ⟨hlB3, rfl⟩ := evalExprN_var_inv evB3; simp at hlB3; subst hlB3
            obtain ⟨d', _, _, hlt, evLoad4, evRecFn⟩ := evalExprN_call1_inv evRecCall
            cases evLoad4 with
            | load evR4 hget4 =>
              obtain ⟨hlR4, rfl⟩ := evalExprN_var_inv evR4; simp at hlR4; subst hlR4
              have hTailTy4 : tv4.type = .enum (Lower.qualified d.enumName) := by
                cases hRel4 <;> simp
              simp [loadValue, at4, hTailTy4, bind, Except.bind, pure, Except.pure] at hget4
              subst hget4
              obtain ⟨extTail, hRestStream⟩ := ih d' hlt rest4 tv4 _ _ hRec hRel4 evRecFn
              obtain ⟨extC4, b0', b1', b2', b3', hb0Eq, hb1Eq, hb2Eq, hb3Eq, hConsStream⟩ :=
                ixvmIo_stream_cons4_sound hix hRestStream evCons4Fn.toEvalFn
              have hEq0 := u8_eq_of_field_eq hInj hb0Eq; subst hEq0
              have hEq1 := u8_eq_of_field_eq hInj hb1Eq; subst hEq1
              have hEq2 := u8_eq_of_field_eq hInj hb2Eq; subst hEq2
              have hEq3 := u8_eq_of_field_eq hInj hb3Eq; subst hEq3
              exact ⟨extTail.trans extC4, hConsStream⟩

/-- **Certified soundness of `Prog::_ixvm_<D>_to_stream`**: faithfully converts any
`DataByteListRel` representing `bs : List UInt8` into a checked `Bytes::Stream` for
the exact same `bs`, extending the heap monotonically. -/
theorem dataByteListToStream_sound
    {world : World F} (hix : IxVMIOWorld world)
    (hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b)
    {d : DataByteListDesc}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNoColFn : hasDoubleColon (dataByteListToStreamName d).toList = false)
    (hFn : WorldHasFn world (Lower.qualified (dataByteListToStreamName d)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody d)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (Lower.qualified (dataByteListToStreamName d)) [v] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact dataByteListToStream_sound_N hix hInj d hNoCol hNoColFn hFn depth bs v r h h' hbs evN

private theorem evalExprN_ixvmAddressToStreamAux_sound
    {world : World F} {depth : Nat} {bs : List UInt8} (hlen : bs.length = 32) :
    ∀ (k : Nat), k ≤ 32 → ∀ (h h' : Heap F) (r : SourceValue F),
      EvalExprN world depth []
        [("addr", .tuple (bs.map fun b => .field (b.toNat : F)))]
        ((ixvmAddressToStreamAux .field k).map (Nat.cast : Nat → F)) h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' (bs.drop (32 - k)) r
  | 0, _, h, h', r, ev => by
    simp only [ixvmAddressToStreamAux, listNilE, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_field ev
    have hdrop : bs.drop (32 - 0) = [] := by simp [List.drop_eq_nil_iff, hlen]
    rw [hdrop]
    exact ⟨Heap.Extends.snoc _ _, ByteStreamRel.allocNil _⟩
  | k + 1, hk, h, h', r, ev => by
    simp only [ixvmAddressToStreamAux, listConsE, vE, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vHd, vTl, h1, h2, evIdx, evRest, rfl, rfl⟩ :=
      evalExprN_store_listCons_inv ty_subst_nil_field ev
    obtain ⟨vArr, evVar, hproj⟩ := evalExprN_index_inv evIdx
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv evVar
    rw [find?_cons_eq] at hl; injection hl with hp; injection hp with _ hArr; subst hArr
    have hidxLt : 31 - k < bs.length := by omega
    have hmapLt : 31 - k < (bs.map fun b => (Value.field (b.toNat : F) : SourceValue F)).length := by
      simp [hidxLt]
    simp only [projectValue, List.getElem?_eq_getElem hmapLt, List.getElem_map,
      pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨extRest, hRelRest⟩ :=
      evalExprN_ixvmAddressToStreamAux_sound hlen k (by omega) _ h2 vTl evRest
    have hdropEq : bs.drop (32 - (k + 1)) = bs[31 - k]'hidxLt :: bs.drop (32 - k) := by
      have h1 : 32 - (k + 1) = 31 - k := by omega
      have h2 : 32 - k = (31 - k) + 1 := by omega
      rw [h1, h2]
      exact List.drop_eq_getElem_cons hidxLt
    rw [hdropEq]
    have hRel := ByteStreamRel.allocCons (b := bs[31 - k]'hidxLt) hRelRest
    exact ⟨heap_extends_snoc_right _ extRest, by simpa [byteStreamEnum, bv] using hRel⟩

/-- **Certified soundness of `IxVMIO::address_to_stream`**: faithfully packs any 32-byte
`[UInt8::U8; 32]` array into a `Bytes::Stream` for the exact same 32 bytes. -/
theorem ixvmIo_address_to_stream_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} (hlen : bs.length = 32)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxVMIO::address_to_stream"
      [.tuple (bs.map fun b => .field (b.toNat : F))] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.address_to_stream isPlainExpr_ixvmIoAddressToStreamBodyF ev
  obtain ⟨depth, evN⟩ := Backward.EvalExprN.ofEvalExpr body
  have hres := evalExprN_ixvmAddressToStreamAux_sound hlen 32 (by omega) h h' r evN
  simpa using hres

private theorem ixvmAddrByteVar_inj {i j : Nat} (h : ixvmAddrByteVar i = ixvmAddrByteVar j) :
    i = j := by
  have h1 := congrArg (fun s => s.toList.drop 3) h
  simp [ixvmAddrByteVar, String.toList_append] at h1
  exact Lower.localName_inj (by simp [Lower.localName, h1])

private theorem ixvmAddrByteVar_ne_of_ne {i j : Nat} (hne : i ≠ j) :
    ixvmAddrByteVar i ≠ ixvmAddrByteVar j :=
  fun h => hne (ixvmAddrByteVar_inj h)

private theorem ixvmAddrByteVar_ne_rest (i j : Nat) :
    ixvmAddrByteVar i ≠ ixvmAddrRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[2]?) h
  simp [ixvmAddrByteVar, ixvmAddrRestVar, String.toList_append] at hc

private theorem evalArgs_ixvmAddrToField_inv
    {world : World F} (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {pfx : List UInt8} :
    ∀ (idxs : List Nat) {h h' : Heap F} {vs : List (SourceValue F)},
      (∀ i ∈ idxs, ∃ hi : i < pfx.length,
        locals.find? (·.1 == ixvmAddrByteVar i) =
          some (ixvmAddrByteVar i, .field ((pfx[i]'hi).toNat : F))) →
      EvalArgs world [] locals
        (idxs.map fun i => .call "UInt8::to_field" (some []) [.var (ixvmAddrByteVar i)]) h vs h' →
      h' = h ∧ vs = idxs.map fun i => .field ((pfx.getD i 0).toNat : F) := by
  intro idxs
  induction idxs with
  | nil =>
    intro h h' vs _ ev
    cases ev; exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    intro h h' vs hLook ev
    cases ev with
    | cons ev1 evRest =>
      obtain ⟨vb, _, evV, hcal⟩ := evalExpr_call1_inv ev1
      obtain ⟨hl, rfl⟩ := evalExpr_var_inv evV
      obtain ⟨hi, hfind⟩ := hLook i List.mem_cons_self
      rw [hfind] at hl; injection hl with hp; injection hp with _ hvb; subst hvb
      obtain ⟨rfl, rfl⟩ := hix.u8_to_field _ _ _ _ hcal
      obtain ⟨rfl, hvs⟩ :=
        ih (fun j hj => hLook j (List.mem_cons_of_mem _ hj)) evRest
      have hgetD : pfx.getD i 0 = pfx[i]'hi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact ⟨rfl, by simp only [List.map_cons, hvs, hgetD]⟩

private theorem evalExpr_ixvmStreamToAddr32Aux_sound
    {world : World F} (hix : IxVMIOWorld world) :
    ∀ (k : Nat), k ≤ 32 →
      ∀ (pfx bsRest : List UInt8) (hpfx : pfx.length = 32 - k)
      (locals : Environment F Nat) (cur : Aiur.Generic.Expr Nat)
      (curPtr r : SourceValue F) (h h' : Heap F)
      (_ : ∀ v h1, EvalExpr world [] locals (cur.map (Nat.cast : Nat → F)) h v h1 →
        v = curPtr ∧ h1 = h)
      (_ : ByteStreamRel h bsRest curPtr)
      (_ : ∀ i (hi : i < 32 - k),
        locals.find? (·.1 == ixvmAddrByteVar i) =
          some (ixvmAddrByteVar i, .field ((pfx[i]'(by omega)).toNat : F))),
      EvalExpr world [] locals
        ((ixvmStreamToAddr32Aux .field k cur).map (Nat.cast : Nat → F)) h r h' →
      h' = h ∧ bsRest.length = k ∧
      r = .tuple ((pfx ++ bsRest).map fun b => .field (b.toNat : F))
  | 0, _, pfx, bsRest, hpfx, locals, cur, curPtr, r, h, h', hevCur, hbs, hlPfx, ev => by
    simp only [ixvmStreamToAddr32Aux, callE, vE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, List.map_map, Function.comp_def] at ev
    cases ev with
    | letValue evLoad hm evArr =>
      cases evLoad with
      | load evC hget =>
        obtain ⟨rfl, hh⟩ := hevCur _ _ evC
        rw [hh] at hget hm evArr
        cases hbs with
        | @nil addr hcell =>
          simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
          subst hget
          simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm
          subst hm
          cases evArr with
          | array evArgs =>
            obtain ⟨rfl, hvs⟩ := evalArgs_ixvmAddrToField_inv hix (List.range 32)
              (fun i hi => by
                have hiLt : i < 32 := List.mem_range.mp hi
                exact ⟨by omega, hlPfx i (by omega)⟩) evArgs
            refine ⟨rfl, rfl, ?_⟩
            rw [hvs, List.append_nil]
            congr 1
            apply List.ext_getElem
            · simp [hpfx]
            · intro i h1 h2
              have hiLt : i < pfx.length := by
                have : i < 32 := by simpa using h1
                omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]
        | @cons b rest addr headVal tailPtr hcell hhead _ =>
          have hheadEq : headVal = .field (b.toNat : F) := hhead
          subst hheadEq
          simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
          subst hget
          simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            pure, Except.pure] at hm
  | k + 1, hk, pfx, bsRest, hpfx, locals, cur, curPtr, r, h, h', hevCur, hbs, hlPfx, ev => by
    simp only [ixvmStreamToAddr32Aux, vE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at ev
    cases ev with
    | letValue evLoad hm evNext =>
      cases evLoad with
      | load evC hget =>
        obtain ⟨rfl, hh⟩ := hevCur _ _ evC
        rw [hh] at hget hm evNext
        cases hbs with
        | @nil addr hcell =>
          simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
          subst hget
          simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            pure, Except.pure] at hm
        | @cons b rest addr headVal tailPtr hcell hhead htail =>
          have hheadEq : headVal = .field (b.toNat : F) := hhead
          subst hheadEq
          simp [loadValue, hcell, bind, Except.bind, pure, Except.pure] at hget
          subst hget
          simp [World.matchPattern, matchPatternWith, Blake3Spec.byteStreamEnum_ctor,
            matchListWith, bind, Except.bind, pure, Except.pure] at hm
          subst hm
          let locals' : Environment F Nat :=
            (ixvmAddrByteVar (31 - k), .field (b.toNat : F)) ::
            (ixvmAddrRestVar (31 - k), tailPtr) :: locals
          have hcur' : ∀ v h1,
              EvalExpr world [] locals' ((vE (ixvmAddrRestVar (31 - k))).map (Nat.cast : Nat → F)) h v h1 →
              v = tailPtr ∧ h1 = h := by
            intro v h1 evV
            simp only [vE, Aiur.Generic.Expr.map] at evV
            obtain ⟨hl, rfl⟩ := evalExpr_var_inv evV
            rw [find?_cons_ne (Ne.symm (ixvmAddrByteVar_ne_rest _ _)), find?_cons_eq] at hl
            injection hl with hp; injection hp with _ hv
            exact ⟨hv.symm, rfl⟩
          have hlPfx' : ∀ i (hi : i < 32 - k),
              locals'.find? (·.1 == ixvmAddrByteVar i) =
                some (ixvmAddrByteVar i, .field (((pfx ++ [b])[i]'(by simp [hpfx]; omega)).toNat : F)) := by
            intro i hi
            by_cases heq : i = 31 - k
            · subst heq
              have hidxEq : (pfx ++ [b])[31 - k]'(by simp [hpfx]) = b := by
                rw [List.getElem_append_right (by omega)]
                simp [show 31 - k - pfx.length = 0 by omega]
              rw [hidxEq]
              exact find?_cons_eq
            · have hiPrev : i < 32 - (k + 1) := by omega
              have hidxEq : (pfx ++ [b])[i]'(by simp [hpfx]; omega) = pfx[i]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [hidxEq]
              dsimp only [locals']
              rw [find?_cons_ne (ixvmAddrByteVar_ne_of_ne heq),
                  find?_cons_ne (ixvmAddrByteVar_ne_rest _ _)]
              exact hlPfx i hiPrev
          obtain ⟨rfl, hlenR, hrEq⟩ :=
            evalExpr_ixvmStreamToAddr32Aux_sound hix k (by omega) (pfx ++ [b]) rest
              (by simp [hpfx]; omega) locals' (vE (ixvmAddrRestVar (31 - k))) tailPtr r h h'
              hcur' htail hlPfx' evNext
          refine ⟨rfl, by simp [hlenR], ?_⟩
          simpa [List.append_assoc] using hrEq

/-- **Certified soundness of `IxVMIO::stream_to_addr32`**: unpacks any `Bytes::Stream`
into `[Field; 32]`, checking exact length 32 with zero heap mutation. -/
theorem ixvmIo_stream_to_addr32_sound
    {world : World F} (hix : IxVMIOWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxVMIO::stream_to_addr32" [sPtr] h r h') :
    h' = h ∧ bs.length = 32 ∧ r = .tuple (bs.map fun b => .field (b.toNat : F)) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hix.stream_to_addr32 isPlainExpr_ixvmIoStreamToAddr32BodyF ev
  have hcur : ∀ v h1,
      EvalExpr world [] [("s", sPtr)] ((vE "s").map (Nat.cast : Nat → F)) h v h1 →
      v = sPtr ∧ h1 = h := by
    intro v h1 evV
    simp only [vE, Aiur.Generic.Expr.map] at evV
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv evV
    rw [find?_cons_eq] at hl; injection hl with hp; injection hp with _ hv
    exact ⟨hv.symm, rfl⟩
  have hres := evalExpr_ixvmStreamToAddr32Aux_sound hix 32 (by omega) [] bs rfl
    [("s", sPtr)] (vE "s") sPtr r h h' hcur hbs (fun _ hi => absurd hi (Nat.not_lt_zero _)) body
  simpa using hres

end IxVMWorldAndSoundness

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_byte_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ixvmIo_read_byte_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_address_to_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ixvmIo_address_to_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_to_addr32_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ixvmIo_stream_to_addr32_sound

end IxCC.AiurBackend.WitnessIO
