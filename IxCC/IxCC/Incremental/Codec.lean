import IxCC.Crypto.B2M16
import IxCC.Lir.Opt.TraceCodec
import IxCC.Lir.Opt.TraceCodecRoundTrip
import IxCC.Xv.Syntax
import IxCC.Xv.Alloc.Output
import IxCC.Xv.Stacking.Frame
import IxCC.Xv.Select.IsaTarget

/-!
# Canonical Binary Codec & Self-Validating `B2M16` Envelope (`IxCC.Incremental.Codec`)

Total, deterministic, canonical binary codecs for all per-function incremental
compilation artifacts, paired with a self-validating `B2M16` (`BLAKE2b-512`)
integrity envelope (`wrapEntry` / `unwrapEntry`).

**Security & Determinism Guarantees (all kernel-proved in this module):**
- Every cached artifact (`Lir.Func`, `LirPlannedArtifact`, `Xv.Func VReg`, `Xv.Alloc.Output`,
  `Xv.Stacking.FrameLayout`, `AllocStackArtifact`, `BackendFuncArtifact`) has a
  proved round-trip theorem `decode*_encode*`.
- Every on-disk entry is wrapped in a 150-byte `HMAC-B2M16` / `B2M16` authenticated header:
  `magic[8] || schemaVersion[4] || kind[1] || authMode[1] || key[64] || payloadLen[8] || tag[64] || payload`.
- `unwrapEntryKeyed` rejects truncated files, trailing bytes, `payloadLen ≥ 2^64`, wrong
  magic/schema/kind/authMode, wrong embedded 64-byte cache key (preventing file-swap substitution),
  unkeyed downgrades, and any 1-bit corruption in header or payload.
- Strictly producer-only: never imported by `Recheck.run`, `Verify`, or `verify-exe`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Codec

open IxCC.Crypto.B2M16
open IxCC.Lir (VReg Label FunId Word)
open IxCC.Lir.Opt.TraceCodec
  (Put Dec enc Reads Appends fail remaining
   putByte getByte putNat getNat getNatBig getNatSpec putInt getInt putWord getWord putBool getBool
   putSeq putList getList putOption getOption putPair getPair
   putWidth getWidth putScale getScale putBlock getBlock putPlanCode getPlanCode
   natFits bigNatFits optFits listFits blockFits planCodeFits natFits_of_lt_2_64
   bind_apply putByte_eq size_enc_putByte getByte_reads putNat_eq size_enc_putNat_pos
   getNat_reads getNatBig_reads getNatSpec_reads
   appends_putByte appends_putNat appends_putInt appends_putWord appends_putBool
   appends_putWidth appends_putScale appends_putSeq appends_putList appends_putOption
   appends_putPair appends_putBlock appends_putPlanCode
   getInt_reads getWord_reads getBool_reads getWidth_reads getScale_reads
   getPlanCode_reads
   getList_reads getOption_reads getPair_reads getBlock_reads
   size_enc_putOption_pos size_enc_putPair_pos)

/-! ## General Helper Lemmas for `Put` / `Dec` -/

theorem size_enc_putBool (b : Bool) : (enc putBool b).size = 1 := by
  cases b <;> rfl

theorem size_enc_putWord_pos (w : Word) : 0 < (enc putWord w).size :=
  size_enc_putNat_pos w.toNat

theorem size_enc_putWidth (w : Lir.Width) : (enc putWidth w).size = 1 := by
  cases w <;> rfl

theorem size_enc_putScale (s : X86.Scale) : (enc putScale s).size = 1 := by
  cases s <;> rfl

theorem size_enc_putList_pos {α : Type} {f : α → Put} (hf : Appends f) (xs : List α) :
    0 < (enc (putList f) xs).size := by
  have he : enc (putList f) xs = enc putNat xs.length ++ enc (putSeq f) xs := by
    show putSeq f xs (putNat xs.length .empty) = _
    rw [appends_putSeq hf, putNat_eq, ByteArray.empty_append]
  rw [he, ByteArray.size_append]
  exact Nat.lt_of_lt_of_le (size_enc_putNat_pos xs.length) (Nat.le_add_right _ _)

theorem size_enc_putBlock_pos (b : Lir.Block) : 0 < (enc putBlock b).size := by
  have he : putBlock b .empty =
      enc (putList putNat) b.params ++ enc (putList IxCC.Lir.Opt.TraceCodec.putStmt) b.body.toList ++
      enc IxCC.Lir.Opt.TraceCodec.putTerm b.term ++ enc putBool b.cold := by
    simp only [putBlock]
    rw [appends_putBool, IxCC.Lir.Opt.TraceCodec.appends_putTerm,
        appends_putList IxCC.Lir.Opt.TraceCodec.appends_putStmt,
        appends_putList appends_putNat, ByteArray.empty_append]
  change 0 < (putBlock b .empty).size
  rw [he, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
  exact Nat.lt_of_lt_of_le (size_enc_putList_pos appends_putNat b.params) (by omega)

/-- Decode a full `ByteArray` using `d`, refusing trailing bytes. -/
def decodeExact {α : Type} (d : Dec α) (bs : ByteArray) : Option α :=
  match d bs 0 with
  | some (a, pos) => if pos = bs.size then some a else none
  | none => none

theorem decodeExact_of_reads {α : Type} {d : Dec α} {a : α} {e : ByteArray}
    (h : Reads d a e) : decodeExact d e = some a := by
  have h0 := h .empty .empty
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty,
    Nat.zero_add] at h0
  simp [decodeExact, h0]

/-- Injectivity of any encoder paired with a `Reads` decoder. -/
theorem enc_injective_of_reads {α : Type} {d : Dec α} {p : α → Put}
    (h : ∀ a, Reads d a (enc p a)) {a b : α} (heq : enc p a = enc p b) : a = b := by
  have ha := decodeExact_of_reads (h a)
  have hb := decodeExact_of_reads (h b)
  rw [heq] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-- Bind a tag-byte read against a `match` branch. -/
theorem reads_tag {α : Type} (tag : UInt8) (body : UInt8 → Dec α) (a : α) (e : ByteArray)
    (hb : Reads (body tag) a e) :
    Reads (getByte >>= body) a (enc putByte tag ++ e) :=
  Reads.bind (getByte_reads tag) hb

theorem reads_tag_pure {α : Type} (tag : UInt8) (body : UInt8 → Dec α) (a : α)
    (hb : body tag = Pure.pure a) :
    Reads (getByte >>= body) a (enc putByte tag) := by
  have h := Reads.bind (getByte_reads tag) (hb ▸ Reads.pure a)
  rw [ByteArray.append_empty] at h
  exact h

/-! ## Extended Primitives: `ByteArray`, `String`, `Int32`, `Array` -/

/-- Append raw bytes preceded by their LEB128 byte length. -/
def putBytes (bs : ByteArray) : Put := fun out =>
  putNat bs.size out ++ bs

/-- Read a length-prefixed `ByteArray`. -/
def getBytes : Dec ByteArray := do
  let n ← getNat
  let rem ← remaining
  if n ≤ rem then
    fun bs pos => some (bs.extract pos (pos + n), pos + n)
  else fail

theorem appends_putBytes : Appends putBytes := by
  intro bs out
  show putNat bs.size out ++ bs = out ++ (putNat bs.size .empty ++ bs)
  rw [putNat_eq, ByteArray.append_assoc]
  rfl

theorem enc_putBytes (bs : ByteArray) : enc putBytes bs = enc putNat bs.size ++ bs := rfl

theorem size_enc_putBytes_pos (bs : ByteArray) : 0 < (enc putBytes bs).size := by
  rw [enc_putBytes, ByteArray.size_append]
  exact Nat.lt_of_lt_of_le (size_enc_putNat_pos bs.size) (Nat.le_add_right _ _)

theorem extract_append_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  apply Array.ext
  · rw [← ByteArray.size, ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]
    change min (a.size + b.size) (a.size + b.size + c.size) - a.size = b.size
    omega
  · intro i h1 h2
    have hlt : i < b.size := h2
    have hlo : a.size + i < (a ++ b ++ c).size := by
      rw [ByteArray.size_append, ByteArray.size_append]; omega
    have hget : ((a ++ b ++ c).extract a.size (a.size + b.size))[i]'(by
        rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega) =
        (a ++ b ++ c)[a.size + i]'hlo := by
      rw [ByteArray.getElem_extract]
    have hget' : ((a ++ b ++ c).extract a.size (a.size + b.size)).data[i]'h1 =
        (a ++ b ++ c).data[a.size + i]'hlo := hget
    rw [hget']
    simp only [ByteArray.data_append]
    have hleft_lt : a.size + i < (a.data ++ b.data).size := by
      rw [Array.size_append]; exact Nat.add_lt_add_left hlt a.data.size
    rw [Array.getElem_append_left hleft_lt]
    change (a.data ++ b.data)[a.data.size + i] = b.data[i]
    rw [Array.getElem_append_right (Nat.le_add_right a.data.size i)]
    simp only [Nat.add_sub_cancel_left]

/-- Whether `bs.size` fits within `getNat`'s LEB128 byte cap. -/
def bytesFits (bs : ByteArray) : Bool := natFits bs.size

/-- Whether `s.toUTF8.size` fits within `getNat`'s LEB128 byte cap. -/
def stringFits (s : String) : Bool := bytesFits s.toUTF8

/-- Whether an `Array` length and all its elements satisfy `p`. -/
def arrayFits {α : Type} (p : α → Bool) (xs : Array α) : Bool :=
  listFits p xs.toList

theorem getBytes_reads (bs : ByteArray) (hfit : bytesFits bs = true) :
    Reads getBytes bs (enc putBytes bs) := by
  rw [enc_putBytes]
  intro out post
  have hbuf : out ++ (enc putNat bs.size ++ bs) ++ post =
      out ++ enc putNat bs.size ++ (bs ++ post) := by
    simp only [ByteArray.append_assoc]
  show (getNat >>= fun n => remaining >>= fun rem =>
    if n ≤ rem then fun buf pos => some (buf.extract pos (pos + n), pos + n) else fail)
    (out ++ (enc putNat bs.size ++ bs) ++ post) out.size = _
  rw [bind_apply, hbuf, getNat_reads bs.size hfit out (bs ++ post)]
  simp only [bind_apply, remaining]
  have hle : bs.size ≤ (out ++ enc putNat bs.size ++ (bs ++ post)).size -
      (out.size + (enc putNat bs.size).size) := by
    simp only [ByteArray.size_append]; omega
  simp only [hle, ↓reduceIte]
  have hsz : out.size + (enc putNat bs.size).size = (out ++ enc putNat bs.size).size := by
    rw [ByteArray.size_append]
  have hbuf2 : out ++ enc putNat bs.size ++ (bs ++ post) =
      (out ++ enc putNat bs.size) ++ bs ++ post := by
    simp only [ByteArray.append_assoc]
  rw [hbuf2, hsz, extract_append_mid, ByteArray.size_append, ByteArray.size_append, Nat.add_assoc]

/-- Specification-only unbounded length-prefixed `ByteArray` decoder (NEVER called at runtime;
used solely as a pure left-inverse proof witness for `Key.preimage_injective`). -/
def getBytesSpec : Dec ByteArray := do
  let n ← getNatSpec
  let rem ← remaining
  if n ≤ rem then
    fun bs pos => some (bs.extract pos (pos + n), pos + n)
  else fail

theorem getBytesSpec_reads (bs : ByteArray) : Reads getBytesSpec bs (enc putBytes bs) := by
  rw [enc_putBytes]
  intro out post
  have hbuf : out ++ (enc putNat bs.size ++ bs) ++ post =
      out ++ enc putNat bs.size ++ (bs ++ post) := by
    simp only [ByteArray.append_assoc]
  show (getNatSpec >>= fun n => remaining >>= fun rem =>
    if n ≤ rem then fun buf pos => some (buf.extract pos (pos + n), pos + n) else fail)
    (out ++ (enc putNat bs.size ++ bs) ++ post) out.size = _
  rw [bind_apply, hbuf, getNatSpec_reads bs.size out (bs ++ post)]
  simp only [bind_apply, remaining]
  have hle : bs.size ≤ (out ++ enc putNat bs.size ++ (bs ++ post)).size -
      (out.size + (enc putNat bs.size).size) := by
    simp only [ByteArray.size_append]; omega
  simp only [hle, ↓reduceIte]
  have hsz : out.size + (enc putNat bs.size).size = (out ++ enc putNat bs.size).size := by
    rw [ByteArray.size_append]
  have hbuf2 : out ++ enc putNat bs.size ++ (bs ++ post) =
      (out ++ enc putNat bs.size) ++ bs ++ post := by
    simp only [ByteArray.append_assoc]
  rw [hbuf2, hsz, extract_append_mid, ByteArray.size_append, ByteArray.size_append, Nat.add_assoc]

/-- Encode a UTF-8 `String` as length-prefixed UTF-8 bytes. -/
def putString (s : String) : Put := putBytes s.toUTF8

/-- Decode a length-prefixed UTF-8 `String`, rejecting invalid UTF-8. -/
def getString : Dec String := do
  let bs ← getBytes
  match String.fromUTF8? bs with
  | some s => pure s
  | none => fail

/-- Specification-only unbounded UTF-8 `String` decoder (used solely in injectivity proofs). -/
def getStringSpec : Dec String := do
  let bs ← getBytesSpec
  match String.fromUTF8? bs with
  | some s => pure s
  | none => fail

theorem appends_putString : Appends putString := fun s out => appends_putBytes s.toUTF8 out

theorem size_enc_putString_pos (s : String) : 0 < (enc putString s).size :=
  size_enc_putBytes_pos s.toUTF8

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = some s
  simp [String.fromUTF8?, s.isValidUTF8]

theorem getString_reads (s : String) (hfit : stringFits s = true) :
    Reads getString s (enc putString s) := by
  have hk : Reads (match String.fromUTF8? s.toUTF8 with | some x => pure x | none => fail)
      s .empty := by
    rw [fromUTF8?_toUTF8]
    exact Reads.pure s
  have h := Reads.bind
    (k := fun bs => match String.fromUTF8? bs with | some x => pure x | none => fail)
    (getBytes_reads s.toUTF8 hfit) hk
  rw [ByteArray.append_empty] at h
  exact h

theorem getStringSpec_reads (s : String) : Reads getStringSpec s (enc putString s) := by
  have hk : Reads (match String.fromUTF8? s.toUTF8 with | some x => pure x | none => fail)
      s .empty := by
    rw [fromUTF8?_toUTF8]
    exact Reads.pure s
  have h := Reads.bind
    (k := fun bs => match String.fromUTF8? bs with | some x => pure x | none => fail)
    (getBytesSpec_reads s.toUTF8) hk
  rw [ByteArray.append_empty] at h
  exact h

/-- Encode a signed 32-bit integer via its unsigned 32-bit two's-complement bit pattern. -/
def putInt32 (i : Int32) : Put := putNat i.toUInt32.toNat

/-- Decode a signed 32-bit integer, rejecting values `≥ 2^32`. -/
def getInt32 : Dec Int32 := do
  let n ← getNat
  if n < 2 ^ 32 then pure (Int32.ofUInt32 (UInt32.ofNat n)) else fail

theorem appends_putInt32 : Appends putInt32 := fun i out => appends_putNat i.toUInt32.toNat out

theorem size_enc_putInt32_pos (i : Int32) : 0 < (enc putInt32 i).size :=
  size_enc_putNat_pos i.toUInt32.toNat

private theorem int32_roundtrip (i : Int32) :
    Int32.ofUInt32 (UInt32.ofNat i.toUInt32.toNat) = i := by
  simp [UInt32.ofNat_toNat]

theorem getInt32_reads (i : Int32) : Reads getInt32 i (enc putInt32 i) := by
  have hlt : i.toUInt32.toNat < 2 ^ 32 := i.toUInt32.toBitVec.isLt
  have hfit : natFits i.toUInt32.toNat = true :=
    natFits_of_lt_2_64 (Nat.lt_trans hlt (by decide))
  have hk : Reads (if i.toUInt32.toNat < 2 ^ 32 then
      (Pure.pure (Int32.ofUInt32 (UInt32.ofNat i.toUInt32.toNat)) : Dec Int32) else fail)
      i .empty := by
    simp only [hlt, ↓reduceIte, int32_roundtrip]
    exact Reads.pure i
  have h := Reads.bind
    (k := fun n => if n < 2 ^ 32 then
      (Pure.pure (Int32.ofUInt32 (UInt32.ofNat n)) : Dec Int32) else fail)
    (getNat_reads i.toUInt32.toNat hfit) hk
  rw [ByteArray.append_empty] at h
  exact h

/-- Encode an `Array` as its length-prefixed list of elements. -/
def putArray {α : Type} (f : α → Put) (xs : Array α) : Put := putList f xs.toList

/-- Decode an `Array`. -/
def getArray {α : Type} (d : Dec α) : Dec (Array α) := Array.mk <$> getList d

theorem appends_putArray {α : Type} {f : α → Put} (hf : Appends f) : Appends (putArray f) :=
  fun xs out => appends_putList hf xs.toList out

theorem size_enc_putArray_pos {α : Type} {f : α → Put} (hf : Appends f) (xs : Array α) :
    0 < (enc (putArray f) xs).size :=
  size_enc_putList_pos hf xs.toList

theorem getArray_reads {α : Type} {d : Dec α} {f : α → Put} (hf : Appends f) (xs : Array α)
    (hlen : natFits xs.toList.length = true)
    (hne : ∀ x ∈ xs.toList, 0 < (enc f x).size)
    (hxs : ∀ x ∈ xs.toList, Reads d x (enc f x)) :
    Reads (getArray d) xs (enc (putArray f) xs) := by
  have h := Reads.map Array.mk (getList_reads hf xs.toList hlen hne hxs)
  cases xs
  exact h

/-! ## `Lir.Conv` & `Lir.Func` Codec -/

def convFits : Lir.Conv → Bool
  | .internal => true
  | .sysvExport sym => stringFits sym

def lirFuncFits (f : Lir.Func) : Bool :=
  stringFits f.name && listFits natFits f.params && natFits f.results &&
    arrayFits blockFits f.blocks && convFits f.conv

def putConv : Lir.Conv → Put
  | .internal => putByte 0
  | .sysvExport sym => fun out => putString sym (putByte 1 out)

def getConv : Dec Lir.Conv := do
  match ← getByte with
  | 0 => pure .internal
  | 1 => .sysvExport <$> getString
  | _ => fail

theorem appends_putConv : Appends putConv := by
  intro c out
  cases c with
  | internal => exact putByte_eq 0 out
  | sysvExport sym =>
    show putString sym (putByte 1 out) = out ++ putString sym (putByte 1 .empty)
    rw [appends_putString, appends_putString sym (putByte 1 .empty), putByte_eq,
      putByte_eq 1 .empty, ByteArray.empty_append, ByteArray.append_assoc]

theorem size_enc_putConv_pos (c : Lir.Conv) : 0 < (enc putConv c).size := by
  cases c with
  | internal => exact Nat.zero_lt_one
  | sysvExport sym =>
    show 0 < (putString sym (putByte 1 .empty)).size
    rw [appends_putString, ByteArray.size_append, putByte_eq, ByteArray.empty_append,
      size_enc_putByte]
    omega

theorem getConv_reads (c : Lir.Conv) (hfit : convFits c = true) :
    Reads getConv c (enc putConv c) := by
  cases c with
  | internal => exact reads_tag_pure 0 _ Lir.Conv.internal rfl
  | sysvExport sym =>
    have he : enc putConv (.sysvExport sym) = enc putByte 1 ++ enc putString sym := by
      show putString sym (putByte 1 .empty) = _
      rw [appends_putString, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 1 _ (Lir.Conv.sysvExport sym) (enc putString sym)
      (Reads.map Lir.Conv.sysvExport (getString_reads sym hfit))

def putLirFunc (f : Lir.Func) : Put := fun out =>
  putConv f.conv
    (putArray putBlock f.blocks
      (putNat f.results
        (putList putNat f.params
          (putString f.name out))))

def getLirFunc : Dec Lir.Func := do
  let name ← getString
  let params ← getList getNat
  let results ← getNat
  let blocks ← getArray getBlock
  let conv ← getConv
  pure { name, params, results, blocks, conv }

theorem appends_putLirFunc : Appends putLirFunc := by
  intro f out
  show putConv f.conv (putArray putBlock f.blocks (putNat f.results
    (putList putNat f.params (putString f.name out)))) =
    out ++ putConv f.conv (putArray putBlock f.blocks (putNat f.results
    (putList putNat f.params (putString f.name .empty))))
  rw [appends_putConv, appends_putConv f.conv _,
      appends_putArray appends_putBlock, appends_putArray appends_putBlock f.blocks _,
      putNat_eq, putNat_eq f.results _,
      appends_putList appends_putNat, appends_putList appends_putNat f.params _,
      appends_putString, appends_putString f.name .empty, ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem size_enc_putLirFunc_pos (f : Lir.Func) : 0 < (enc putLirFunc f).size := by
  have he : enc putLirFunc f =
      enc putString f.name ++ enc (putList putNat) f.params ++ enc putNat f.results ++
      enc (putArray putBlock) f.blocks ++ enc putConv f.conv := by
    show putConv f.conv (putArray putBlock f.blocks (putNat f.results
      (putList putNat f.params (putString f.name .empty)))) = _
    rw [appends_putConv, appends_putArray appends_putBlock, putNat_eq,
        appends_putList appends_putNat, appends_putString, ByteArray.empty_append]
  rw [he, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      ByteArray.size_append]
  have := size_enc_putString_pos f.name
  omega

theorem getLirFunc_reads (f : Lir.Func) (hfit : lirFuncFits f = true) :
    Reads getLirFunc f (enc putLirFunc f) := by
  obtain ⟨name, params, results, blocks, conv⟩ := f
  simp only [lirFuncFits, arrayFits, listFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨⟨hname, ⟨hplen, hpall⟩⟩, hres⟩, ⟨hblen, hball⟩⟩, hconv⟩ := hfit
  have he : enc putLirFunc { name, params, results, blocks, conv } =
      enc putString name ++ (enc (putList putNat) params ++ (enc putNat results ++
        (enc (putArray putBlock) blocks ++ enc putConv conv))) := by
    show putConv conv (putArray putBlock blocks (putNat results
      (putList putNat params (putString name .empty)))) = _
    rw [appends_putConv, appends_putArray appends_putBlock, putNat_eq,
        appends_putList appends_putNat, appends_putString, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getString_reads name hname) ?_
  refine Reads.bind (getList_reads appends_putNat params hplen (fun n _ => size_enc_putNat_pos n)
    (fun n hn => getNat_reads n (List.all_eq_true.1 hpall n hn))) ?_
  refine Reads.bind (getNat_reads results hres) ?_
  refine Reads.bind (getArray_reads appends_putBlock blocks hblen (fun b _ => size_enc_putBlock_pos b)
    (fun b hb => getBlock_reads b (List.all_eq_true.1 hball b hb))) ?_
  have hc := Reads.bind (k := fun c => (Pure.pure { name, params, results, blocks, conv := c } : Dec Lir.Func))
    (getConv_reads conv hconv) (Reads.pure _)
  rw [ByteArray.append_empty] at hc
  exact hc

def encodeLirFunc (f : Lir.Func) : ByteArray := enc putLirFunc f
def decodeLirFunc (bs : ByteArray) : Option Lir.Func := decodeExact getLirFunc bs

theorem decodeLirFunc_encodeLirFunc (f : Lir.Func) (hfit : lirFuncFits f = true) :
    decodeLirFunc (encodeLirFunc f) = some f :=
  decodeExact_of_reads (getLirFunc_reads f hfit)

/-! ## `X86` Primitive Enums & `IsaTarget` -/

def gprTag : X86.GPR → UInt8
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8  | .r9 => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def gprOfTag? : UInt8 → Option X86.GPR
  | 0 => some .rax | 1 => some .rcx | 2 => some .rdx | 3 => some .rbx
  | 4 => some .rsp | 5 => some .rbp | 6 => some .rsi | 7 => some .rdi
  | 8 => some .r8  | 9 => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _ => none

theorem gprOfTag?_gprTag (r : X86.GPR) : gprOfTag? (gprTag r) = some r := by
  cases r <;> rfl

def putGpr (r : X86.GPR) : Put := putByte (gprTag r)
def getGpr : Dec X86.GPR := do
  match gprOfTag? (← getByte) with
  | some r => pure r
  | none => fail

theorem appends_putGpr : Appends putGpr := fun r out => putByte_eq (gprTag r) out
theorem size_enc_putGpr (r : X86.GPR) : (enc putGpr r).size = 1 := rfl
theorem getGpr_reads (r : X86.GPR) : Reads getGpr r (enc putGpr r) := by
  have hk : Reads (match gprOfTag? (gprTag r) with | some x => pure x | none => fail) r .empty := by
    rw [gprOfTag?_gprTag]; exact Reads.pure r
  have h := Reads.bind (k := fun b => match gprOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (gprTag r)) hk
  rw [ByteArray.append_empty] at h; exact h

def xmmTag : X86.XMM → UInt8
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

def xmmOfTag? : UInt8 → Option X86.XMM
  | 0 => some .xmm0 | 1 => some .xmm1 | 2 => some .xmm2 | 3 => some .xmm3
  | 4 => some .xmm4 | 5 => some .xmm5 | 6 => some .xmm6 | 7 => some .xmm7
  | 8 => some .xmm8 | 9 => some .xmm9 | 10 => some .xmm10 | 11 => some .xmm11
  | 12 => some .xmm12 | 13 => some .xmm13 | 14 => some .xmm14 | 15 => some .xmm15
  | _ => none

theorem xmmOfTag?_xmmTag (r : X86.XMM) : xmmOfTag? (xmmTag r) = some r := by
  cases r <;> rfl

def putXmm (r : X86.XMM) : Put := putByte (xmmTag r)
def getXmm : Dec X86.XMM := do
  match xmmOfTag? (← getByte) with
  | some r => pure r
  | none => fail

theorem appends_putXmm : Appends putXmm := fun r out => putByte_eq (xmmTag r) out
theorem size_enc_putXmm (r : X86.XMM) : (enc putXmm r).size = 1 := rfl
theorem getXmm_reads (r : X86.XMM) : Reads getXmm r (enc putXmm r) := by
  have hk : Reads (match xmmOfTag? (xmmTag r) with | some x => pure x | none => fail) r .empty := by
    rw [xmmOfTag?_xmmTag]; exact Reads.pure r
  have h := Reads.bind (k := fun b => match xmmOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (xmmTag r)) hk
  rw [ByteArray.append_empty] at h; exact h

def x86CondTag : X86.Condition → UInt8
  | .eq => 0 | .ne => 1 | .unsignedLt => 2 | .unsignedLe => 3
  | .unsignedGt => 4 | .unsignedGe => 5 | .signedLt => 6
  | .signedLe => 7 | .signedGt => 8 | .signedGe => 9

def x86CondOfTag? : UInt8 → Option X86.Condition
  | 0 => some .eq | 1 => some .ne | 2 => some .unsignedLt | 3 => some .unsignedLe
  | 4 => some .unsignedGt | 5 => some .unsignedGe | 6 => some .signedLt
  | 7 => some .signedLe | 8 => some .signedGt | 9 => some .signedGe
  | _ => none

theorem x86CondOfTag?_tag (c : X86.Condition) : x86CondOfTag? (x86CondTag c) = some c := by
  cases c <;> rfl

def putX86Cond (c : X86.Condition) : Put := putByte (x86CondTag c)
def getX86Cond : Dec X86.Condition := do
  match x86CondOfTag? (← getByte) with
  | some c => pure c
  | none => fail

theorem appends_putX86Cond : Appends putX86Cond := fun c out => putByte_eq (x86CondTag c) out
theorem getX86Cond_reads (c : X86.Condition) : Reads getX86Cond c (enc putX86Cond c) := by
  have hk : Reads (match x86CondOfTag? (x86CondTag c) with | some x => pure x | none => fail)
      c .empty := by
    rw [x86CondOfTag?_tag]; exact Reads.pure c
  have h := Reads.bind (k := fun b => match x86CondOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (x86CondTag c)) hk
  rw [ByteArray.append_empty] at h; exact h

def putOp (o : X86.Op) : Put := fun out =>
  putWidth o.src (putNat o.form.toTag (putWidth o.w (putNat o.mn.toTag out)))

def getOp : Dec X86.Op := do
  let mnTag ← getNat
  let some mn := X86.Mnemonic.ofTag? mnTag | fail
  let w ← getWidth
  let formTag ← getNat
  let some form := X86.OpEn.ofTag? formTag | fail
  let src ← getWidth
  pure { mn, w, form, src }

theorem appends_putOp : Appends putOp := by
  intro o out
  show putWidth o.src (putNat o.form.toTag (putWidth o.w (putNat o.mn.toTag out))) =
    out ++ putWidth o.src (putNat o.form.toTag (putWidth o.w (putNat o.mn.toTag .empty)))
  rw [appends_putWidth, appends_putWidth o.src _, putNat_eq, putNat_eq o.form.toTag _,
      appends_putWidth, appends_putWidth o.w _, putNat_eq, putNat_eq o.mn.toTag .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem size_enc_putOp_pos (o : X86.Op) : 0 < (enc putOp o).size := by
  have he : enc putOp o =
      enc putNat o.mn.toTag ++ enc putWidth o.w ++ enc putNat o.form.toTag ++ enc putWidth o.src := by
    show putWidth o.src (putNat o.form.toTag (putWidth o.w (putNat o.mn.toTag .empty))) = _
    rw [appends_putWidth, putNat_eq, appends_putWidth, putNat_eq, ByteArray.empty_append]
  rw [he, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
  have := size_enc_putNat_pos o.mn.toTag
  omega

private theorem natFits_mnemonic (m : X86.Mnemonic) : natFits m.toTag = true := by
  cases m with
  | setcc c | cmovcc c | jcc c => cases c <;> decide
  | _ => decide

private theorem natFits_opEn (e : X86.OpEn) : natFits e.toTag = true := by
  cases e <;> decide

theorem getOp_reads (o : X86.Op) : Reads getOp o (enc putOp o) := by
  obtain ⟨mn, w, form, src⟩ := o
  have he : enc putOp { mn, w, form, src } =
      enc putNat mn.toTag ++ (enc putWidth w ++ (enc putNat form.toTag ++ enc putWidth src)) := by
    show putWidth src (putNat form.toTag (putWidth w (putNat mn.toTag .empty))) = _
    rw [appends_putWidth, putNat_eq, appends_putWidth, putNat_eq, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getNat_reads mn.toTag (natFits_mnemonic mn)) ?_
  simp only [X86.Mnemonic.ofTag_toTag]
  refine Reads.bind (getWidth_reads w) ?_
  refine Reads.bind (getNat_reads form.toTag (natFits_opEn form)) ?_
  simp only [X86.OpEn.ofTag_toTag]
  have h := Reads.bind
    (k := fun s => (Pure.pure { mn, w, form, src := s } : Dec X86.Op))
    (getWidth_reads src) (Reads.pure _)
  rw [ByteArray.append_empty] at h
  exact h

def vec16OpTag : X86.Vec16Op → UInt8
  | .zero16 => 0 | .copy16 => 1 | .xor16 => 2 | .and16 => 3
  | .or16 => 4 | .add8x16 => 5 | .add32x4 => 6

def vec16OpOfTag? : UInt8 → Option X86.Vec16Op
  | 0 => some .zero16 | 1 => some .copy16 | 2 => some .xor16 | 3 => some .and16
  | 4 => some .or16 | 5 => some .add8x16 | 6 => some .add32x4
  | _ => none

theorem vec16OpOfTag?_tag (op : X86.Vec16Op) : vec16OpOfTag? (vec16OpTag op) = some op := by
  cases op <;> rfl

def putVec16Op (op : X86.Vec16Op) : Put := putByte (vec16OpTag op)
def getVec16Op : Dec X86.Vec16Op := do
  match vec16OpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putVec16Op : Appends putVec16Op := fun op out => putByte_eq (vec16OpTag op) out
theorem getVec16Op_reads (op : X86.Vec16Op) : Reads getVec16Op op (enc putVec16Op op) := by
  have hk : Reads (match vec16OpOfTag? (vec16OpTag op) with | some x => pure x | none => fail)
      op .empty := by
    rw [vec16OpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match vec16OpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (vec16OpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def vecBinOpTag : X86.VecBinOp → UInt8
  | .pxor => 0 | .por => 1 | .pand => 2 | .paddb => 3 | .paddd => 4 | .paddq => 5
  | .psubb => 6 | .psubd => 7 | .punpckldq => 8 | .punpckhdq => 9
  | .pcmpeqb => 10 | .pcmpeqd => 11 | .pshufb => 12

def vecBinOpOfTag? : UInt8 → Option X86.VecBinOp
  | 0 => some .pxor | 1 => some .por | 2 => some .pand | 3 => some .paddb | 4 => some .paddd
  | 5 => some .paddq | 6 => some .psubb | 7 => some .psubd | 8 => some .punpckldq
  | 9 => some .punpckhdq | 10 => some .pcmpeqb | 11 => some .pcmpeqd | 12 => some .pshufb
  | _ => none

theorem vecBinOpOfTag?_tag (op : X86.VecBinOp) : vecBinOpOfTag? (vecBinOpTag op) = some op := by
  cases op <;> rfl

def putVecBinOp (op : X86.VecBinOp) : Put := putByte (vecBinOpTag op)
def getVecBinOp : Dec X86.VecBinOp := do
  match vecBinOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putVecBinOp : Appends putVecBinOp := fun op out => putByte_eq (vecBinOpTag op) out
theorem getVecBinOp_reads (op : X86.VecBinOp) : Reads getVecBinOp op (enc putVecBinOp op) := by
  have hk : Reads (match vecBinOpOfTag? (vecBinOpTag op) with | some x => pure x | none => fail)
      op .empty := by
    rw [vecBinOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match vecBinOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (vecBinOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def putVecShiftOp : X86.VecShiftOp → Put
  | .pslld => putByte 0
  | .psrld => putByte 1

def getVecShiftOp : Dec X86.VecShiftOp := do
  match ← getByte with
  | 0 => pure .pslld
  | 1 => pure .psrld
  | _ => fail

theorem appends_putVecShiftOp : Appends putVecShiftOp := by
  intro op out; cases op <;> exact putByte_eq _ out

theorem getVecShiftOp_reads (op : X86.VecShiftOp) :
    Reads getVecShiftOp op (enc putVecShiftOp op) := by
  cases op with
  | pslld => exact reads_tag_pure 0 _ X86.VecShiftOp.pslld rfl
  | psrld => exact reads_tag_pure 1 _ X86.VecShiftOp.psrld rfl

def putIsaTarget (t : Xv.Select.IsaTarget) : Put := putByte t.toUInt8
def getIsaTarget : Dec Xv.Select.IsaTarget := do
  match Xv.Select.IsaTarget.ofUInt8? (← getByte) with
  | some t => pure t
  | none => fail

theorem appends_putIsaTarget : Appends putIsaTarget := fun t out => putByte_eq t.toUInt8 out
theorem getIsaTarget_reads (t : Xv.Select.IsaTarget) :
    Reads getIsaTarget t (enc putIsaTarget t) := by
  have hk : Reads (match Xv.Select.IsaTarget.ofUInt8? t.toUInt8 with
      | some x => pure x | none => fail) t .empty := by
    rw [Xv.Select.IsaTarget.ofUInt8?_toUInt8]; exact Reads.pure t
  have h := Reads.bind
    (k := fun b => match Xv.Select.IsaTarget.ofUInt8? b with | some x => pure x | none => fail)
    (getByte_reads t.toUInt8) hk
  rw [ByteArray.append_empty] at h; exact h

/-! ## `Xv.Func VReg` Codec -/

def putXvBase : Xv.Base VReg → Put
  | .r x => fun out => putNat x (putByte 0 out)
  | .ctx => putByte 1

def getXvBase : Dec (Xv.Base VReg) := do
  match ← getByte with
  | 0 => .r <$> getNat
  | 1 => pure .ctx
  | _ => fail

theorem appends_putXvBase : Appends putXvBase := by
  intro b out
  cases b with
  | r x =>
    show putNat x (putByte 0 out) = out ++ putNat x (putByte 0 .empty)
    rw [putNat_eq, putNat_eq x (putByte 0 .empty), putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | ctx => exact putByte_eq 1 out

def xvBaseFits : Xv.Base VReg → Bool
  | .r x => natFits x
  | .ctx => true

def amodeFits (a : Xv.Amode VReg) : Bool :=
  optFits xvBaseFits a.base && optFits (fun p => natFits p.1) a.index

def xargFits : Xv.XArg VReg → Bool
  | .r x => natFits x
  | .m a => amodeFits a
  | .i _ => true

def vecInstFits : Xv.VecInst VReg → Bool
  | .vload128 _ src => amodeFits src
  | .vstore128 dst _ => amodeFits dst
  | .vmov _ _ | .vzero _ | .vbin _ _ _ | .vshift _ _ _ | .vpshufd _ _ _ => true
  | .vmovdFromGpr _ src | .vmovqFromGpr _ src => natFits src
  | .vmovdToGpr dst _ | .vmovqToGpr dst _ | .vpmovmskb dst _ => natFits dst

def chainPartFits (p : X86.Op × List VReg × List (Xv.XArg VReg)) : Bool :=
  listFits natFits p.2.1 && listFits xargFits p.2.2

def xvInstFits : Xv.Inst VReg → Bool
  | .op _ defs args => listFits natFits defs && listFits xargFits args
  | .fused _ pargs _ defs cargs =>
      listFits xargFits pargs && listFits natFits defs && listFits xargFits cargs
  | .chain parts => listFits chainPartFits parts
  | .move dst src => natFits dst && natFits src
  | .zero x => natFits x
  | .vec16 _ dst s1 s2 => amodeFits dst && optFits amodeFits s1 && optFits amodeFits s2
  | .vec vi => vecInstFits vi
  | .call f args rets | .externCall f args rets =>
      natFits f && listFits natFits args && listFits natFits rets

def xvEdgeFits (e : Xv.Edge VReg) : Bool :=
  natFits e.target && listFits natFits e.args

def xvTermFits : Xv.Term VReg → Bool
  | .jmp e => xvEdgeFits e
  | .jcc _ pargs defs _ t f =>
      listFits xargFits pargs && listFits natFits defs && xvEdgeFits t && xvEdgeFits f
  | .ret vs => listFits natFits vs
  | .tail f args => natFits f && listFits natFits args
  | .fail _ | .trap => true

def xvBlockFits (b : Xv.Block VReg) : Bool :=
  listFits natFits b.params && arrayFits xvInstFits b.body && xvTermFits b.term

def xvFuncFits (f : Xv.Func VReg) : Bool :=
  stringFits f.name && listFits natFits f.params && natFits f.results &&
    arrayFits xvBlockFits f.blocks && convFits f.conv

theorem getXvBase_reads (b : Xv.Base VReg) (hfit : xvBaseFits b = true) :
    Reads getXvBase b (enc putXvBase b) := by
  cases b with
  | r x =>
    have he : enc putXvBase (.r x) = enc putByte 0 ++ enc putNat x := by
      show putNat x (putByte 0 .empty) = _
      rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 0 _ (Xv.Base.r x) (enc putNat x) (Reads.map Xv.Base.r (getNat_reads x hfit))
  | ctx => exact reads_tag_pure 1 _ (Xv.Base.ctx : Xv.Base VReg) rfl

def putAmode (a : Xv.Amode VReg) : Put := fun out =>
  putInt32 a.disp
    (putOption (putPair putNat putScale) a.index
      (putOption putXvBase a.base out))

def getAmode : Dec (Xv.Amode VReg) := do
  let base ← getOption getXvBase
  let index ← getOption (getPair getNat getScale)
  let disp ← getInt32
  pure { base, index, disp }

theorem appends_putAmode : Appends putAmode := by
  intro a out
  show putInt32 a.disp (putOption (putPair putNat putScale) a.index
    (putOption putXvBase a.base out)) =
    out ++ putInt32 a.disp (putOption (putPair putNat putScale) a.index
    (putOption putXvBase a.base .empty))
  rw [appends_putInt32, appends_putInt32 a.disp _,
      appends_putOption (appends_putPair appends_putNat appends_putScale),
      appends_putOption (appends_putPair appends_putNat appends_putScale) a.index _,
      appends_putOption appends_putXvBase, appends_putOption appends_putXvBase a.base .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getAmode_reads (a : Xv.Amode VReg) (hfit : amodeFits a = true) :
    Reads getAmode a (enc putAmode a) := by
  obtain ⟨base, index, disp⟩ := a
  simp only [amodeFits, Bool.and_eq_true] at hfit
  obtain ⟨hbase, hidx⟩ := hfit
  have he : enc putAmode { base, index, disp } =
      enc (putOption putXvBase) base ++
      (enc (putOption (putPair putNat putScale)) index ++ enc putInt32 disp) := by
    show putInt32 disp (putOption (putPair putNat putScale) index
      (putOption putXvBase base .empty)) = _
    rw [appends_putInt32,
        appends_putOption (appends_putPair appends_putNat appends_putScale),
        appends_putOption appends_putXvBase, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getOption_reads appends_putXvBase base fun b hb => by
    subst hb; exact getXvBase_reads b hbase) ?_
  refine Reads.bind (getOption_reads (appends_putPair appends_putNat appends_putScale) index
    fun p hp => by
      subst hp
      exact getPair_reads appends_putNat appends_putScale p
        (getNat_reads p.1 hidx) (getScale_reads p.2)) ?_
  have hd := Reads.bind
    (k := fun d => (Pure.pure { base, index, disp := d } : Dec (Xv.Amode VReg)))
    (getInt32_reads disp) (Reads.pure _)
  rw [ByteArray.append_empty] at hd
  exact hd

def putXArg : Xv.XArg VReg → Put
  | .r x => fun out => putNat x (putByte 0 out)
  | .m a => fun out => putAmode a (putByte 1 out)
  | .i w => fun out => putWord w (putByte 2 out)

def getXArg : Dec (Xv.XArg VReg) := do
  match ← getByte with
  | 0 => .r <$> getNat
  | 1 => .m <$> getAmode
  | 2 => .i <$> getWord
  | _ => fail

theorem appends_putXArg : Appends putXArg := by
  intro a out
  cases a with
  | r x =>
    show putNat x (putByte 0 out) = out ++ putNat x (putByte 0 .empty)
    rw [putNat_eq, putNat_eq x _, putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | m a =>
    show putAmode a (putByte 1 out) = out ++ putAmode a (putByte 1 .empty)
    rw [appends_putAmode, appends_putAmode a _, putByte_eq, putByte_eq 1 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | i w =>
    show putWord w (putByte 2 out) = out ++ putWord w (putByte 2 .empty)
    rw [appends_putWord, appends_putWord w _, putByte_eq, putByte_eq 2 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

theorem size_enc_putXArg_pos (a : Xv.XArg VReg) : 0 < (enc putXArg a).size := by
  cases a with
  | r x =>
    show 0 < (putNat x (putByte 0 .empty)).size
    rw [putNat_eq, ByteArray.size_append, putByte_eq, ByteArray.empty_append, size_enc_putByte]; omega
  | m a =>
    show 0 < (putAmode a (putByte 1 .empty)).size
    rw [appends_putAmode, ByteArray.size_append, putByte_eq, ByteArray.empty_append, size_enc_putByte]; omega
  | i w =>
    show 0 < (putWord w (putByte 2 .empty)).size
    rw [appends_putWord, ByteArray.size_append, putByte_eq, ByteArray.empty_append, size_enc_putByte]; omega

theorem getXArg_reads (a : Xv.XArg VReg) (hfit : xargFits a = true) :
    Reads getXArg a (enc putXArg a) := by
  cases a with
  | r x =>
    have he : enc putXArg (.r x) = enc putByte 0 ++ enc putNat x := by
      show putNat x (putByte 0 .empty) = _
      rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 0 _ (Xv.XArg.r x) (enc putNat x) (Reads.map Xv.XArg.r (getNat_reads x hfit))
  | m a =>
    have he : enc putXArg (.m a) = enc putByte 1 ++ enc putAmode a := by
      show putAmode a (putByte 1 .empty) = _
      rw [appends_putAmode, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 1 _ (Xv.XArg.m a) (enc putAmode a) (Reads.map Xv.XArg.m (getAmode_reads a hfit))
  | i w =>
    have he : enc putXArg (.i w) = enc putByte 2 ++ enc putWord w := by
      show putWord w (putByte 2 .empty) = _
      rw [appends_putWord, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 2 _ (Xv.XArg.i w) (enc putWord w) (Reads.map Xv.XArg.i (getWord_reads w))

def putVecInst : Xv.VecInst VReg → Put
  | .vload128 dst src => fun out => putAmode src (putXmm dst (putByte 0 out))
  | .vstore128 dst src => fun out => putXmm src (putAmode dst (putByte 1 out))
  | .vmov dst src => fun out => putXmm src (putXmm dst (putByte 2 out))
  | .vzero dst => fun out => putXmm dst (putByte 3 out)
  | .vbin op dst src => fun out => putXmm src (putXmm dst (putVecBinOp op (putByte 4 out)))
  | .vshift op dst imm => fun out => putByte imm (putXmm dst (putVecShiftOp op (putByte 5 out)))
  | .vpshufd dst src imm => fun out => putByte imm (putXmm src (putXmm dst (putByte 6 out)))
  | .vmovdFromGpr dst src => fun out => putNat src (putXmm dst (putByte 7 out))
  | .vmovdToGpr dst src => fun out => putXmm src (putNat dst (putByte 8 out))
  | .vmovqFromGpr dst src => fun out => putNat src (putXmm dst (putByte 9 out))
  | .vmovqToGpr dst src => fun out => putXmm src (putNat dst (putByte 10 out))
  | .vpmovmskb dst src => fun out => putXmm src (putNat dst (putByte 11 out))

def getVecInst : Dec (Xv.VecInst VReg) := do
  match ← getByte with
  | 0 => return .vload128 (← getXmm) (← getAmode)
  | 1 => return .vstore128 (← getAmode) (← getXmm)
  | 2 => return .vmov (← getXmm) (← getXmm)
  | 3 => .vzero <$> getXmm
  | 4 => return .vbin (← getVecBinOp) (← getXmm) (← getXmm)
  | 5 => return .vshift (← getVecShiftOp) (← getXmm) (← getByte)
  | 6 => return .vpshufd (← getXmm) (← getXmm) (← getByte)
  | 7 => return .vmovdFromGpr (← getXmm) (← getNat)
  | 8 => return .vmovdToGpr (← getNat) (← getXmm)
  | 9 => return .vmovqFromGpr (← getXmm) (← getNat)
  | 10 => return .vmovqToGpr (← getNat) (← getXmm)
  | 11 => return .vpmovmskb (← getNat) (← getXmm)
  | _ => fail

theorem appends_putVecInst : Appends putVecInst := by
  intro vi out
  cases vi with
  | vload128 dst src =>
    show putAmode src (putXmm dst (putByte 0 out)) = out ++ putAmode src (putXmm dst (putByte 0 .empty))
    rw [appends_putAmode, appends_putAmode src _, appends_putXmm, appends_putXmm dst _,
        putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vstore128 dst src =>
    show putXmm src (putAmode dst (putByte 1 out)) = out ++ putXmm src (putAmode dst (putByte 1 .empty))
    rw [appends_putXmm, appends_putXmm src _, appends_putAmode, appends_putAmode dst _,
        putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vmov dst src =>
    show putXmm src (putXmm dst (putByte 2 out)) = out ++ putXmm src (putXmm dst (putByte 2 .empty))
    rw [appends_putXmm, appends_putXmm src _, appends_putXmm, appends_putXmm dst _,
        putByte_eq, putByte_eq 2 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vzero dst =>
    show putXmm dst (putByte 3 out) = out ++ putXmm dst (putByte 3 .empty)
    rw [appends_putXmm, appends_putXmm dst _, putByte_eq, putByte_eq 3 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | vbin op dst src =>
    show putXmm src (putXmm dst (putVecBinOp op (putByte 4 out))) =
      out ++ putXmm src (putXmm dst (putVecBinOp op (putByte 4 .empty)))
    rw [appends_putXmm, appends_putXmm src _, appends_putXmm, appends_putXmm dst _,
        appends_putVecBinOp, appends_putVecBinOp op _, putByte_eq, putByte_eq 4 .empty,
        ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vshift op dst imm =>
    show putByte imm (putXmm dst (putVecShiftOp op (putByte 5 out))) =
      out ++ putByte imm (putXmm dst (putVecShiftOp op (putByte 5 .empty)))
    rw [putByte_eq, putByte_eq imm _, appends_putXmm, appends_putXmm dst _,
        appends_putVecShiftOp, appends_putVecShiftOp op _, putByte_eq, putByte_eq 5 .empty,
        ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vpshufd dst src imm =>
    show putByte imm (putXmm src (putXmm dst (putByte 6 out))) =
      out ++ putByte imm (putXmm src (putXmm dst (putByte 6 .empty)))
    rw [putByte_eq, putByte_eq imm _, appends_putXmm, appends_putXmm src _,
        appends_putXmm, appends_putXmm dst _, putByte_eq, putByte_eq 6 .empty,
        ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vmovdFromGpr dst src =>
    show putNat src (putXmm dst (putByte 7 out)) = out ++ putNat src (putXmm dst (putByte 7 .empty))
    rw [putNat_eq, putNat_eq src _, appends_putXmm, appends_putXmm dst _,
        putByte_eq, putByte_eq 7 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vmovdToGpr dst src =>
    show putXmm src (putNat dst (putByte 8 out)) = out ++ putXmm src (putNat dst (putByte 8 .empty))
    rw [appends_putXmm, appends_putXmm src _, putNat_eq, putNat_eq dst _,
        putByte_eq, putByte_eq 8 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vmovqFromGpr dst src =>
    show putNat src (putXmm dst (putByte 9 out)) = out ++ putNat src (putXmm dst (putByte 9 .empty))
    rw [putNat_eq, putNat_eq src _, appends_putXmm, appends_putXmm dst _,
        putByte_eq, putByte_eq 9 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vmovqToGpr dst src =>
    show putXmm src (putNat dst (putByte 10 out)) = out ++ putXmm src (putNat dst (putByte 10 .empty))
    rw [appends_putXmm, appends_putXmm src _, putNat_eq, putNat_eq dst _,
        putByte_eq, putByte_eq 10 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]
  | vpmovmskb dst src =>
    show putXmm src (putNat dst (putByte 11 out)) = out ++ putXmm src (putNat dst (putByte 11 .empty))
    rw [appends_putXmm, appends_putXmm src _, putNat_eq, putNat_eq dst _,
        putByte_eq, putByte_eq 11 .empty, ByteArray.empty_append]; simp only [ByteArray.append_assoc]

theorem getVecInst_reads (vi : Xv.VecInst VReg) (hfit : vecInstFits vi = true) :
    Reads getVecInst vi (enc putVecInst vi) := by
  cases vi with
  | vload128 dst src =>
    have he : enc putVecInst (.vload128 dst src) =
        enc putByte 0 ++ (enc putXmm dst ++ enc putAmode src) := by
      show putAmode src (putXmm dst (putByte 0 .empty)) = _
      rw [appends_putAmode, appends_putXmm, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 0 _ _ _ (Reads.bind (getXmm_reads dst) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vload128 dst s) : Dec (Xv.VecInst VReg)))
      (getAmode_reads src hfit) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vstore128 dst src =>
    have he : enc putVecInst (.vstore128 dst src) =
        enc putByte 1 ++ (enc putAmode dst ++ enc putXmm src) := by
      show putXmm src (putAmode dst (putByte 1 .empty)) = _
      rw [appends_putXmm, appends_putAmode, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 1 _ _ _ (Reads.bind (getAmode_reads dst hfit) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vstore128 dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vmov dst src =>
    have he : enc putVecInst (.vmov dst src) =
        enc putByte 2 ++ (enc putXmm dst ++ enc putXmm src) := by
      show putXmm src (putXmm dst (putByte 2 .empty)) = _
      rw [appends_putXmm, appends_putXmm, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 2 _ _ _ (Reads.bind (getXmm_reads dst) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vmov dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vzero dst =>
    have he : enc putVecInst (.vzero dst) = enc putByte 3 ++ enc putXmm dst := by
      show putXmm dst (putByte 3 .empty) = _
      rw [appends_putXmm, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 3 _ _ _ (Reads.map Xv.VecInst.vzero (getXmm_reads dst))
  | vbin op dst src =>
    have he : enc putVecInst (.vbin op dst src) =
        enc putByte 4 ++ (enc putVecBinOp op ++ (enc putXmm dst ++ enc putXmm src)) := by
      show putXmm src (putXmm dst (putVecBinOp op (putByte 4 .empty))) = _
      rw [appends_putXmm, appends_putXmm, appends_putVecBinOp, putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 4 _ _ _ (Reads.bind (getVecBinOp_reads op) (Reads.bind (getXmm_reads dst) ?_))
    have h := Reads.bind (k := fun s => (Pure.pure (.vbin op dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vshift op dst imm =>
    have he : enc putVecInst (.vshift op dst imm) =
        enc putByte 5 ++ (enc putVecShiftOp op ++ (enc putXmm dst ++ enc putByte imm)) := by
      show putByte imm (putXmm dst (putVecShiftOp op (putByte 5 .empty))) = _
      rw [putByte_eq, appends_putXmm, appends_putVecShiftOp, putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 5 _ _ _ (Reads.bind (getVecShiftOp_reads op) (Reads.bind (getXmm_reads dst) ?_))
    have h := Reads.bind (k := fun b => (Pure.pure (.vshift op dst b) : Dec (Xv.VecInst VReg)))
      (getByte_reads imm) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vpshufd dst src imm =>
    have he : enc putVecInst (.vpshufd dst src imm) =
        enc putByte 6 ++ (enc putXmm dst ++ (enc putXmm src ++ enc putByte imm)) := by
      show putByte imm (putXmm src (putXmm dst (putByte 6 .empty))) = _
      rw [putByte_eq, appends_putXmm, appends_putXmm, putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 6 _ _ _ (Reads.bind (getXmm_reads dst) (Reads.bind (getXmm_reads src) ?_))
    have h := Reads.bind (k := fun b => (Pure.pure (.vpshufd dst src b) : Dec (Xv.VecInst VReg)))
      (getByte_reads imm) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vmovdFromGpr dst src =>
    have he : enc putVecInst (.vmovdFromGpr dst src) =
        enc putByte 7 ++ (enc putXmm dst ++ enc putNat src) := by
      show putNat src (putXmm dst (putByte 7 .empty)) = _
      rw [putNat_eq, appends_putXmm, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 7 _ _ _ (Reads.bind (getXmm_reads dst) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vmovdFromGpr dst s) : Dec (Xv.VecInst VReg)))
      (getNat_reads src hfit) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vmovdToGpr dst src =>
    have he : enc putVecInst (.vmovdToGpr dst src) =
        enc putByte 8 ++ (enc putNat dst ++ enc putXmm src) := by
      show putXmm src (putNat dst (putByte 8 .empty)) = _
      rw [appends_putXmm, putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 8 _ _ _ (Reads.bind (getNat_reads dst hfit) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vmovdToGpr dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vmovqFromGpr dst src =>
    have he : enc putVecInst (.vmovqFromGpr dst src) =
        enc putByte 9 ++ (enc putXmm dst ++ enc putNat src) := by
      show putNat src (putXmm dst (putByte 9 .empty)) = _
      rw [putNat_eq, appends_putXmm, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 9 _ _ _ (Reads.bind (getXmm_reads dst) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vmovqFromGpr dst s) : Dec (Xv.VecInst VReg)))
      (getNat_reads src hfit) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vmovqToGpr dst src =>
    have he : enc putVecInst (.vmovqToGpr dst src) =
        enc putByte 10 ++ (enc putNat dst ++ enc putXmm src) := by
      show putXmm src (putNat dst (putByte 10 .empty)) = _
      rw [appends_putXmm, putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 10 _ _ _ (Reads.bind (getNat_reads dst hfit) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vmovqToGpr dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vpmovmskb dst src =>
    have he : enc putVecInst (.vpmovmskb dst src) =
        enc putByte 11 ++ (enc putNat dst ++ enc putXmm src) := by
      show putXmm src (putNat dst (putByte 11 .empty)) = _
      rw [appends_putXmm, putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 11 _ _ _ (Reads.bind (getNat_reads dst hfit) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.vpmovmskb dst s) : Dec (Xv.VecInst VReg)))
      (getXmm_reads src) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h

def putChainPart : X86.Op × List VReg × List (Xv.XArg VReg) → Put :=
  putPair putOp (putPair (putList putNat) (putList putXArg))

def getChainPart : Dec (X86.Op × List VReg × List (Xv.XArg VReg)) :=
  getPair getOp (getPair (getList getNat) (getList getXArg))

theorem appends_putChainPart : Appends putChainPart :=
  appends_putPair appends_putOp
    (appends_putPair (appends_putList appends_putNat) (appends_putList appends_putXArg))

theorem size_enc_putChainPart_pos (p : X86.Op × List VReg × List (Xv.XArg VReg)) :
    0 < (enc putChainPart p).size :=
  size_enc_putPair_pos
    (appends_putPair (appends_putList appends_putNat) (appends_putList appends_putXArg))
    p (size_enc_putOp_pos p.1)

theorem getChainPart_reads (p : X86.Op × List VReg × List (Xv.XArg VReg))
    (hfit : chainPartFits p = true) :
    Reads getChainPart p (enc putChainPart p) := by
  simp only [chainPartFits, listFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨h1len, h1all⟩, ⟨h2len, h2all⟩⟩ := hfit
  exact getPair_reads appends_putOp
    (appends_putPair (appends_putList appends_putNat) (appends_putList appends_putXArg))
    p (getOp_reads p.1)
    (getPair_reads (appends_putList appends_putNat) (appends_putList appends_putXArg) p.2
      (getList_reads appends_putNat p.2.1 h1len (fun n _ => size_enc_putNat_pos n)
        (fun n hn => getNat_reads n (List.all_eq_true.1 h1all n hn)))
      (getList_reads appends_putXArg p.2.2 h2len (fun a _ => size_enc_putXArg_pos a)
        (fun a ha => getXArg_reads a (List.all_eq_true.1 h2all a ha))))

def putXvInst : Xv.Inst VReg → Put
  | .op o defs args => fun out =>
      putList putXArg args (putList putNat defs (putOp o (putByte 0 out)))
  | .fused p pargs c defs cargs => fun out =>
      putList putXArg cargs (putList putNat defs (putOp c (putList putXArg pargs (putOp p (putByte 1 out)))))
  | .chain parts => fun out =>
      putList putChainPart parts (putByte 2 out)
  | .move dst src => fun out =>
      putNat src (putNat dst (putByte 3 out))
  | .zero x => fun out =>
      putNat x (putByte 4 out)
  | .vec16 op dst s1 s2 => fun out =>
      putOption putAmode s2 (putOption putAmode s1 (putAmode dst (putVec16Op op (putByte 5 out))))
  | .vec vi => fun out =>
      putVecInst vi (putByte 6 out)
  | .call f args rets => fun out =>
      putList putNat rets (putList putNat args (putNat f (putByte 7 out)))
  | .externCall id args rets => fun out =>
      putList putNat rets (putList putNat args (putNat id (putByte 8 out)))

def getXvInst : Dec (Xv.Inst VReg) := do
  match ← getByte with
  | 0 => return .op (← getOp) (← getList getNat) (← getList getXArg)
  | 1 => return .fused (← getOp) (← getList getXArg) (← getOp) (← getList getNat) (← getList getXArg)
  | 2 => .chain <$> getList getChainPart
  | 3 => return .move (← getNat) (← getNat)
  | 4 => .zero <$> getNat
  | 5 => return .vec16 (← getVec16Op) (← getAmode) (← getOption getAmode) (← getOption getAmode)
  | 6 => .vec <$> getVecInst
  | 7 => return .call (← getNat) (← getList getNat) (← getList getNat)
  | 8 => return .externCall (← getNat) (← getList getNat) (← getList getNat)
  | _ => fail

theorem appends_putXvInst : Appends putXvInst := by
  intro i out
  cases i with
  | op o defs args =>
    show putList putXArg args (putList putNat defs (putOp o (putByte 0 out))) =
      out ++ putList putXArg args (putList putNat defs (putOp o (putByte 0 .empty)))
    rw [appends_putList appends_putXArg, appends_putList appends_putXArg args _,
        appends_putList appends_putNat, appends_putList appends_putNat defs _,
        appends_putOp, appends_putOp o _, putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | fused p pargs c defs cargs =>
    show putList putXArg cargs (putList putNat defs (putOp c (putList putXArg pargs (putOp p (putByte 1 out))))) =
      out ++ putList putXArg cargs (putList putNat defs (putOp c (putList putXArg pargs (putOp p (putByte 1 .empty)))))
    rw [appends_putList appends_putXArg, appends_putList appends_putXArg cargs _,
        appends_putList appends_putNat, appends_putList appends_putNat defs _,
        appends_putOp, appends_putOp c _,
        appends_putList appends_putXArg, appends_putList appends_putXArg pargs _,
        appends_putOp, appends_putOp p _, putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | chain parts =>
    show putList putChainPart parts (putByte 2 out) = out ++ putList putChainPart parts (putByte 2 .empty)
    rw [appends_putList appends_putChainPart, appends_putList appends_putChainPart parts _,
        putByte_eq, putByte_eq 2 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  | move dst src =>
    show putNat src (putNat dst (putByte 3 out)) = out ++ putNat src (putNat dst (putByte 3 .empty))
    rw [putNat_eq, putNat_eq src _, putNat_eq, putNat_eq dst _, putByte_eq, putByte_eq 3 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | zero x =>
    show putNat x (putByte 4 out) = out ++ putNat x (putByte 4 .empty)
    rw [putNat_eq, putNat_eq x _, putByte_eq, putByte_eq 4 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | vec16 op dst s1 s2 =>
    show putOption putAmode s2 (putOption putAmode s1 (putAmode dst (putVec16Op op (putByte 5 out)))) =
      out ++ putOption putAmode s2 (putOption putAmode s1 (putAmode dst (putVec16Op op (putByte 5 .empty))))
    rw [appends_putOption appends_putAmode, appends_putOption appends_putAmode s2 _,
        appends_putOption appends_putAmode, appends_putOption appends_putAmode s1 _,
        appends_putAmode, appends_putAmode dst _,
        appends_putVec16Op, appends_putVec16Op op _, putByte_eq, putByte_eq 5 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | vec vi =>
    show putVecInst vi (putByte 6 out) = out ++ putVecInst vi (putByte 6 .empty)
    rw [appends_putVecInst, appends_putVecInst vi _, putByte_eq, putByte_eq 6 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | call f args rets =>
    show putList putNat rets (putList putNat args (putNat f (putByte 7 out))) =
      out ++ putList putNat rets (putList putNat args (putNat f (putByte 7 .empty)))
    rw [appends_putList appends_putNat, appends_putList appends_putNat rets _,
        appends_putList appends_putNat, appends_putList appends_putNat args _,
        putNat_eq, putNat_eq f _, putByte_eq, putByte_eq 7 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | externCall id args rets =>
    show putList putNat rets (putList putNat args (putNat id (putByte 8 out))) =
      out ++ putList putNat rets (putList putNat args (putNat id (putByte 8 .empty)))
    rw [appends_putList appends_putNat, appends_putList appends_putNat rets _,
        appends_putList appends_putNat, appends_putList appends_putNat args _,
        putNat_eq, putNat_eq id _, putByte_eq, putByte_eq 8 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]

theorem size_enc_putXvInst_pos (i : Xv.Inst VReg) : 0 < (enc putXvInst i).size := by
  cases i with
  | op o defs args =>
    show 0 < (putList putXArg args (putList putNat defs (putOp o (putByte 0 .empty)))).size
    rw [appends_putList appends_putXArg, appends_putList appends_putNat, appends_putOp,
        putByte_eq, ByteArray.empty_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, size_enc_putByte]; omega
  | fused p pargs c defs cargs =>
    show 0 < (putList putXArg cargs (putList putNat defs (putOp c (putList putXArg pargs (putOp p (putByte 1 .empty)))))).size
    rw [appends_putList appends_putXArg, appends_putList appends_putNat, appends_putOp,
        appends_putList appends_putXArg, appends_putOp, putByte_eq, ByteArray.empty_append,
        ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, ByteArray.size_append, size_enc_putByte]; omega
  | chain parts =>
    show 0 < (putList putChainPart parts (putByte 2 .empty)).size
    rw [appends_putList appends_putChainPart, putByte_eq, ByteArray.empty_append,
        ByteArray.size_append, size_enc_putByte]; omega
  | move dst src =>
    show 0 < (putNat src (putNat dst (putByte 3 .empty))).size
    rw [putNat_eq, putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append,
        ByteArray.size_append, size_enc_putByte]; omega
  | zero x =>
    show 0 < (putNat x (putByte 4 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | vec16 op dst s1 s2 =>
    show 0 < (putOption putAmode s2 (putOption putAmode s1 (putAmode dst (putVec16Op op (putByte 5 .empty))))).size
    rw [appends_putOption appends_putAmode, appends_putOption appends_putAmode, appends_putAmode,
        appends_putVec16Op, putByte_eq, ByteArray.empty_append, ByteArray.size_append,
        ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, size_enc_putByte]; omega
  | vec vi =>
    show 0 < (putVecInst vi (putByte 6 .empty)).size
    rw [appends_putVecInst, putByte_eq, ByteArray.empty_append, ByteArray.size_append,
        size_enc_putByte]; omega
  | call f args rets =>
    show 0 < (putList putNat rets (putList putNat args (putNat f (putByte 7 .empty)))).size
    rw [appends_putList appends_putNat, appends_putList appends_putNat, putNat_eq,
        putByte_eq, ByteArray.empty_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, size_enc_putByte]; omega
  | externCall id args rets =>
    show 0 < (putList putNat rets (putList putNat args (putNat id (putByte 8 .empty)))).size
    rw [appends_putList appends_putNat, appends_putList appends_putNat, putNat_eq,
        putByte_eq, ByteArray.empty_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, size_enc_putByte]; omega

private theorem getListNat_reads' (xs : List Nat) (hfit : listFits natFits xs = true) :
    Reads (getList getNat) xs (enc (putList putNat) xs) := by
  simp only [listFits, Bool.and_eq_true] at hfit
  exact getList_reads appends_putNat xs hfit.1 (fun n _ => size_enc_putNat_pos n)
    (fun n hn => getNat_reads n (List.all_eq_true.1 hfit.2 n hn))

private theorem getListXArg_reads (xs : List (Xv.XArg VReg)) (hfit : listFits xargFits xs = true) :
    Reads (getList getXArg) xs (enc (putList putXArg) xs) := by
  simp only [listFits, Bool.and_eq_true] at hfit
  exact getList_reads appends_putXArg xs hfit.1 (fun a _ => size_enc_putXArg_pos a)
    (fun a ha => getXArg_reads a (List.all_eq_true.1 hfit.2 a ha))

theorem getXvInst_reads (i : Xv.Inst VReg) (hfit : xvInstFits i = true) :
    Reads getXvInst i (enc putXvInst i) := by
  cases i with
  | op o defs args =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨h1, h2⟩ := hfit
    have he : enc putXvInst (.op o defs args) =
        enc putByte 0 ++ (enc putOp o ++ (enc (putList putNat) defs ++ enc (putList putXArg) args)) := by
      show putList putXArg args (putList putNat defs (putOp o (putByte 0 .empty))) = _
      rw [appends_putList appends_putXArg, appends_putList appends_putNat, appends_putOp,
          putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 0 _ _ _ (Reads.bind (getOp_reads o) (Reads.bind (getListNat_reads' defs h1) ?_))
    have h := Reads.bind (k := fun a => (Pure.pure (.op o defs a) : Dec (Xv.Inst VReg)))
      (getListXArg_reads args h2) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | fused p pargs c defs cargs =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨⟨h1, h2⟩, h3⟩ := hfit
    have he : enc putXvInst (.fused p pargs c defs cargs) =
        enc putByte 1 ++ (enc putOp p ++ (enc (putList putXArg) pargs ++
          (enc putOp c ++ (enc (putList putNat) defs ++ enc (putList putXArg) cargs)))) := by
      show putList putXArg cargs (putList putNat defs (putOp c (putList putXArg pargs (putOp p (putByte 1 .empty))))) = _
      rw [appends_putList appends_putXArg, appends_putList appends_putNat, appends_putOp,
          appends_putList appends_putXArg, appends_putOp, putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 1 _ _ _ (Reads.bind (getOp_reads p) (Reads.bind (getListXArg_reads pargs h1)
      (Reads.bind (getOp_reads c) (Reads.bind (getListNat_reads' defs h2) ?_))))
    have h := Reads.bind (k := fun ca => (Pure.pure (.fused p pargs c defs ca) : Dec (Xv.Inst VReg)))
      (getListXArg_reads cargs h3) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | chain parts =>
    simp only [xvInstFits, listFits, Bool.and_eq_true] at hfit; obtain ⟨hlen, hall⟩ := hfit
    have he : enc putXvInst (.chain parts) = enc putByte 2 ++ enc (putList putChainPart) parts := by
      show putList putChainPart parts (putByte 2 .empty) = _
      rw [appends_putList appends_putChainPart, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 2 _ _ _ (Reads.map Xv.Inst.chain
      (getList_reads appends_putChainPart parts hlen (fun p _ => size_enc_putChainPart_pos p)
        (fun p hp => getChainPart_reads p (List.all_eq_true.1 hall p hp))))
  | move dst src =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨h1, h2⟩ := hfit
    have he : enc putXvInst (.move dst src) = enc putByte 3 ++ (enc putNat dst ++ enc putNat src) := by
      show putNat src (putNat dst (putByte 3 .empty)) = _
      rw [putNat_eq, putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 3 _ _ _ (Reads.bind (getNat_reads dst h1) ?_)
    have h := Reads.bind (k := fun s => (Pure.pure (.move dst s) : Dec (Xv.Inst VReg)))
      (getNat_reads src h2) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | zero x =>
    have he : enc putXvInst (.zero x) = enc putByte 4 ++ enc putNat x := by
      show putNat x (putByte 4 .empty) = _
      rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 4 _ _ _ (Reads.map Xv.Inst.zero (getNat_reads x hfit))
  | vec16 op dst s1 s2 =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨⟨hd, h1⟩, h2⟩ := hfit
    have he : enc putXvInst (.vec16 op dst s1 s2) =
        enc putByte 5 ++ (enc putVec16Op op ++ (enc putAmode dst ++
          (enc (putOption putAmode) s1 ++ enc (putOption putAmode) s2))) := by
      show putOption putAmode s2 (putOption putAmode s1 (putAmode dst (putVec16Op op (putByte 5 .empty)))) = _
      rw [appends_putOption appends_putAmode, appends_putOption appends_putAmode, appends_putAmode,
          appends_putVec16Op, putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 5 _ _ _ (Reads.bind (getVec16Op_reads op) (Reads.bind (getAmode_reads dst hd)
      (Reads.bind (getOption_reads appends_putAmode s1 fun a ha => by subst ha; exact getAmode_reads a h1) ?_)))
    have h := Reads.bind (k := fun o2 => (Pure.pure (.vec16 op dst s1 o2) : Dec (Xv.Inst VReg)))
      (getOption_reads appends_putAmode s2 fun a ha => by subst ha; exact getAmode_reads a h2) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | vec vi =>
    have he : enc putXvInst (.vec vi) = enc putByte 6 ++ enc putVecInst vi := by
      show putVecInst vi (putByte 6 .empty) = _
      rw [appends_putVecInst, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 6 _ _ _ (Reads.map Xv.Inst.vec (getVecInst_reads vi hfit))
  | call f args rets =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨⟨hf, ha⟩, hr⟩ := hfit
    have he : enc putXvInst (.call f args rets) =
        enc putByte 7 ++ (enc putNat f ++ (enc (putList putNat) args ++ enc (putList putNat) rets)) := by
      show putList putNat rets (putList putNat args (putNat f (putByte 7 .empty))) = _
      rw [appends_putList appends_putNat, appends_putList appends_putNat, putNat_eq,
          putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 7 _ _ _ (Reads.bind (getNat_reads f hf) (Reads.bind (getListNat_reads' args ha) ?_))
    have h := Reads.bind (k := fun rs => (Pure.pure (.call f args rs) : Dec (Xv.Inst VReg)))
      (getListNat_reads' rets hr) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | externCall id args rets =>
    simp only [xvInstFits, Bool.and_eq_true] at hfit; obtain ⟨⟨hf, ha⟩, hr⟩ := hfit
    have he : enc putXvInst (.externCall id args rets) =
        enc putByte 8 ++ (enc putNat id ++ (enc (putList putNat) args ++ enc (putList putNat) rets)) := by
      show putList putNat rets (putList putNat args (putNat id (putByte 8 .empty))) = _
      rw [appends_putList appends_putNat, appends_putList appends_putNat, putNat_eq,
          putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 8 _ _ _ (Reads.bind (getNat_reads id hf) (Reads.bind (getListNat_reads' args ha) ?_))
    have h := Reads.bind (k := fun rs => (Pure.pure (.externCall id args rs) : Dec (Xv.Inst VReg)))
      (getListNat_reads' rets hr) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h

def putXvEdge (e : Xv.Edge VReg) : Put := fun out =>
  putList putNat e.args (putNat e.target out)

def getXvEdge : Dec (Xv.Edge VReg) := do
  let target ← getNat
  let args ← getList getNat
  pure { target, args }

theorem appends_putXvEdge : Appends putXvEdge := by
  intro e out
  show putList putNat e.args (putNat e.target out) =
    out ++ putList putNat e.args (putNat e.target .empty)
  rw [appends_putList appends_putNat, appends_putList appends_putNat e.args _,
      putNat_eq, putNat_eq e.target .empty, ByteArray.empty_append, ByteArray.append_assoc]

theorem getXvEdge_reads (e : Xv.Edge VReg) (hfit : xvEdgeFits e = true) :
    Reads getXvEdge e (enc putXvEdge e) := by
  obtain ⟨target, args⟩ := e
  simp only [xvEdgeFits, Bool.and_eq_true] at hfit; obtain ⟨ht, ha⟩ := hfit
  have he : enc putXvEdge { target, args } = enc putNat target ++ enc (putList putNat) args := by
    show putList putNat args (putNat target .empty) = _
    rw [appends_putList appends_putNat, putNat_eq, ByteArray.empty_append]
  rw [he]
  refine Reads.bind (getNat_reads target ht) ?_
  have h := Reads.bind (k := fun a => (Pure.pure { target, args := a } : Dec (Xv.Edge VReg)))
    (getListNat_reads' args ha) (Reads.pure _)
  rw [ByteArray.append_empty] at h; exact h

def putXvTerm : Xv.Term VReg → Put
  | .jmp e => fun out => putXvEdge e (putByte 0 out)
  | .jcc p pargs defs c t f => fun out =>
      putXvEdge f (putXvEdge t (putX86Cond c (putList putNat defs
        (putList putXArg pargs (putOp p (putByte 1 out))))))
  | .ret vs => fun out => putList putNat vs (putByte 2 out)
  | .tail f args => fun out => putList putNat args (putNat f (putByte 3 out))
  | .fail r => fun out => IxCC.Lir.Opt.TraceCodec.putResource r (putByte 4 out)
  | .trap => putByte 5

def getXvTerm : Dec (Xv.Term VReg) := do
  match ← getByte with
  | 0 => .jmp <$> getXvEdge
  | 1 => do
      let p ← getOp
      let pargs ← getList getXArg
      let defs ← getList getNat
      let c ← getX86Cond
      let t ← getXvEdge
      let f ← getXvEdge
      pure (.jcc p pargs defs c t f)
  | 2 => .ret <$> getList getNat
  | 3 => return .tail (← getNat) (← getList getNat)
  | 4 => .fail <$> IxCC.Lir.Opt.TraceCodec.getResource
  | 5 => pure .trap
  | _ => fail

theorem appends_putXvTerm : Appends putXvTerm := by
  intro t out
  cases t with
  | jmp e =>
    show putXvEdge e (putByte 0 out) = out ++ putXvEdge e (putByte 0 .empty)
    rw [appends_putXvEdge, appends_putXvEdge e _, putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | jcc p pargs defs c t f =>
    show putXvEdge f (putXvEdge t (putX86Cond c (putList putNat defs
      (putList putXArg pargs (putOp p (putByte 1 out)))))) =
      out ++ putXvEdge f (putXvEdge t (putX86Cond c (putList putNat defs
      (putList putXArg pargs (putOp p (putByte 1 .empty))))))
    rw [appends_putXvEdge, appends_putXvEdge f _, appends_putXvEdge, appends_putXvEdge t _,
        appends_putX86Cond, appends_putX86Cond c _,
        appends_putList appends_putNat, appends_putList appends_putNat defs _,
        appends_putList appends_putXArg, appends_putList appends_putXArg pargs _,
        appends_putOp, appends_putOp p _, putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | ret vs =>
    show putList putNat vs (putByte 2 out) = out ++ putList putNat vs (putByte 2 .empty)
    rw [appends_putList appends_putNat, appends_putList appends_putNat vs _,
        putByte_eq, putByte_eq 2 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  | tail f args =>
    show putList putNat args (putNat f (putByte 3 out)) =
      out ++ putList putNat args (putNat f (putByte 3 .empty))
    rw [appends_putList appends_putNat, appends_putList appends_putNat args _,
        putNat_eq, putNat_eq f _, putByte_eq, putByte_eq 3 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | fail r =>
    show IxCC.Lir.Opt.TraceCodec.putResource r (putByte 4 out) =
      out ++ IxCC.Lir.Opt.TraceCodec.putResource r (putByte 4 .empty)
    rw [IxCC.Lir.Opt.TraceCodec.appends_putResource, IxCC.Lir.Opt.TraceCodec.appends_putResource r _,
        putByte_eq, putByte_eq 4 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  | trap => exact putByte_eq 5 out

theorem getXvTerm_reads (t : Xv.Term VReg) (hfit : xvTermFits t = true) :
    Reads getXvTerm t (enc putXvTerm t) := by
  cases t with
  | jmp e =>
    have he : enc putXvTerm (.jmp e) = enc putByte 0 ++ enc putXvEdge e := by
      show putXvEdge e (putByte 0 .empty) = _
      rw [appends_putXvEdge, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 0 _ _ _ (Reads.map Xv.Term.jmp (getXvEdge_reads e hfit))
  | jcc p pargs defs c t f =>
    simp only [xvTermFits, Bool.and_eq_true] at hfit; obtain ⟨⟨⟨hpa, hde⟩, ht⟩, hf⟩ := hfit
    have he : enc putXvTerm (.jcc p pargs defs c t f) =
        enc putByte 1 ++ (enc putOp p ++ (enc (putList putXArg) pargs ++
          (enc (putList putNat) defs ++ (enc putX86Cond c ++
            (enc putXvEdge t ++ enc putXvEdge f))))) := by
      show putXvEdge f (putXvEdge t (putX86Cond c (putList putNat defs
        (putList putXArg pargs (putOp p (putByte 1 .empty)))))) = _
      rw [appends_putXvEdge, appends_putXvEdge, appends_putX86Cond,
          appends_putList appends_putNat, appends_putList appends_putXArg, appends_putOp,
          putByte_eq, ByteArray.empty_append]
      simp only [ByteArray.append_assoc]
    rw [he]
    refine reads_tag 1 _ _ _ (Reads.bind (getOp_reads p) (Reads.bind (getListXArg_reads pargs hpa)
      (Reads.bind (getListNat_reads' defs hde) (Reads.bind (getX86Cond_reads c)
        (Reads.bind (getXvEdge_reads t ht) ?_)))))
    have h := Reads.bind (k := fun ef => (Pure.pure (.jcc p pargs defs c t ef) : Dec (Xv.Term VReg)))
      (getXvEdge_reads f hf) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | ret vs =>
    have he : enc putXvTerm (.ret vs) = enc putByte 2 ++ enc (putList putNat) vs := by
      show putList putNat vs (putByte 2 .empty) = _
      rw [appends_putList appends_putNat, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 2 _ _ _ (Reads.map Xv.Term.ret (getListNat_reads' vs hfit))
  | tail f args =>
    simp only [xvTermFits, Bool.and_eq_true] at hfit; obtain ⟨hf, ha⟩ := hfit
    have he : enc putXvTerm (.tail f args) =
        enc putByte 3 ++ (enc putNat f ++ enc (putList putNat) args) := by
      show putList putNat args (putNat f (putByte 3 .empty)) = _
      rw [appends_putList appends_putNat, putNat_eq, putByte_eq, ByteArray.empty_append,
          ByteArray.append_assoc]
    rw [he]
    refine reads_tag 3 _ _ _ (Reads.bind (getNat_reads f hf) ?_)
    have h := Reads.bind (k := fun a => (Pure.pure (.tail f a) : Dec (Xv.Term VReg)))
      (getListNat_reads' args ha) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h
  | fail r =>
    have he : enc putXvTerm (.fail r) =
        enc putByte 4 ++ enc IxCC.Lir.Opt.TraceCodec.putResource r := by
      show IxCC.Lir.Opt.TraceCodec.putResource r (putByte 4 .empty) = _
      rw [IxCC.Lir.Opt.TraceCodec.appends_putResource, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact reads_tag 4 _ _ _ (Reads.map Xv.Term.fail (IxCC.Lir.Opt.TraceCodec.getResource_reads r))
  | trap => exact reads_tag_pure 5 _ (Xv.Term.trap : Xv.Term VReg) rfl

def putXvBlock (b : Xv.Block VReg) : Put := fun out =>
  putBool b.cold (putXvTerm b.term (putArray putXvInst b.body (putList putNat b.params out)))

def getXvBlock : Dec (Xv.Block VReg) := do
  let params ← getList getNat
  let body ← getArray getXvInst
  let term ← getXvTerm
  let cold ← getBool
  pure { params, body, term, cold }

theorem appends_putXvBlock : Appends putXvBlock := by
  intro b out
  show putBool b.cold (putXvTerm b.term (putArray putXvInst b.body (putList putNat b.params out))) =
    out ++ putBool b.cold (putXvTerm b.term (putArray putXvInst b.body (putList putNat b.params .empty)))
  rw [appends_putBool, appends_putBool b.cold _,
      appends_putXvTerm, appends_putXvTerm b.term _,
      appends_putArray appends_putXvInst, appends_putArray appends_putXvInst b.body _,
      appends_putList appends_putNat, appends_putList appends_putNat b.params .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem size_enc_putXvBlock_pos (b : Xv.Block VReg) : 0 < (enc putXvBlock b).size := by
  have he : enc putXvBlock b =
      enc (putList putNat) b.params ++ enc (putArray putXvInst) b.body ++
      enc putXvTerm b.term ++ enc putBool b.cold := by
    show putBool b.cold (putXvTerm b.term (putArray putXvInst b.body (putList putNat b.params .empty))) = _
    rw [appends_putBool, appends_putXvTerm, appends_putArray appends_putXvInst,
        appends_putList appends_putNat, ByteArray.empty_append]
  rw [he, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
  have := size_enc_putList_pos appends_putNat b.params
  omega

theorem getXvBlock_reads (b : Xv.Block VReg) (hfit : xvBlockFits b = true) :
    Reads getXvBlock b (enc putXvBlock b) := by
  obtain ⟨params, body, term, cold⟩ := b
  simp only [xvBlockFits, arrayFits, listFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨hplen, hpall⟩, ⟨hblen, hball⟩⟩, ht⟩ := hfit
  have he : enc putXvBlock { params, body, term, cold } =
      enc (putList putNat) params ++ (enc (putArray putXvInst) body ++
        (enc putXvTerm term ++ enc putBool cold)) := by
    show putBool cold (putXvTerm term (putArray putXvInst body (putList putNat params .empty))) = _
    rw [appends_putBool, appends_putXvTerm, appends_putArray appends_putXvInst,
        appends_putList appends_putNat, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getListNat_reads' params (by simp [listFits, hplen, hpall])) ?_
  refine Reads.bind (getArray_reads appends_putXvInst body hblen
    (fun i _ => size_enc_putXvInst_pos i)
    (fun i hi => getXvInst_reads i (List.all_eq_true.1 hball i hi))) ?_
  refine Reads.bind (getXvTerm_reads term ht) ?_
  have hc := Reads.bind
    (k := fun c => (Pure.pure { params, body, term, cold := c } : Dec (Xv.Block VReg)))
    (getBool_reads cold) (Reads.pure _)
  rw [ByteArray.append_empty] at hc
  exact hc

def putXvFunc (f : Xv.Func VReg) : Put := fun out =>
  putConv f.conv
    (putArray putXvBlock f.blocks
      (putNat f.results
        (putList putNat f.params
          (putString f.name out))))

def getXvFunc : Dec (Xv.Func VReg) := do
  let name ← getString
  let params ← getList getNat
  let results ← getNat
  let blocks ← getArray getXvBlock
  let conv ← getConv
  pure { name, params, results, blocks, conv }

theorem appends_putXvFunc : Appends putXvFunc := by
  intro f out
  show putConv f.conv (putArray putXvBlock f.blocks (putNat f.results
    (putList putNat f.params (putString f.name out)))) =
    out ++ putConv f.conv (putArray putXvBlock f.blocks (putNat f.results
    (putList putNat f.params (putString f.name .empty))))
  rw [appends_putConv, appends_putConv f.conv _,
      appends_putArray appends_putXvBlock, appends_putArray appends_putXvBlock f.blocks _,
      putNat_eq, putNat_eq f.results _,
      appends_putList appends_putNat, appends_putList appends_putNat f.params _,
      appends_putString, appends_putString f.name .empty, ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getXvFunc_reads (f : Xv.Func VReg) (hfit : xvFuncFits f = true) :
    Reads getXvFunc f (enc putXvFunc f) := by
  obtain ⟨name, params, results, blocks, conv⟩ := f
  simp only [xvFuncFits, arrayFits, listFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨⟨hname, ⟨hplen, hpall⟩⟩, hres⟩, ⟨hblen, hball⟩⟩, hconv⟩ := hfit
  have he : enc putXvFunc { name, params, results, blocks, conv } =
      enc putString name ++ (enc (putList putNat) params ++ (enc putNat results ++
        (enc (putArray putXvBlock) blocks ++ enc putConv conv))) := by
    show putConv conv (putArray putXvBlock blocks (putNat results
      (putList putNat params (putString name .empty)))) = _
    rw [appends_putConv, appends_putArray appends_putXvBlock, putNat_eq,
        appends_putList appends_putNat, appends_putString, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getString_reads name hname) ?_
  refine Reads.bind (getListNat_reads' params (by simp [listFits, hplen, hpall])) ?_
  refine Reads.bind (getNat_reads results hres) ?_
  refine Reads.bind (getArray_reads appends_putXvBlock blocks hblen
    (fun b _ => size_enc_putXvBlock_pos b)
    (fun b hb => getXvBlock_reads b (List.all_eq_true.1 hball b hb))) ?_
  have hc := Reads.bind
    (k := fun c => (Pure.pure { name, params, results, blocks, conv := c } : Dec (Xv.Func VReg)))
    (getConv_reads conv hconv) (Reads.pure _)
  rw [ByteArray.append_empty] at hc
  exact hc

def encodeXvFunc (f : Xv.Func VReg) : ByteArray := enc putXvFunc f
def decodeXvFunc (bs : ByteArray) : Option (Xv.Func VReg) := decodeExact getXvFunc bs

theorem decodeXvFunc_encodeXvFunc (f : Xv.Func VReg) (hfit : xvFuncFits f = true) :
    decodeXvFunc (encodeXvFunc f) = some f :=
  decodeExact_of_reads (getXvFunc_reads f hfit)

/-! ## `Xv.Loc`, `Xv.Alloc.Output`, and `Xv.Stacking.FrameLayout` Codecs -/

def locFits : Xv.Loc → Bool
  | .reg _ => true
  | .slot i | .inArg i | .outArg i => natFits i

def editFits : Xv.Alloc.Edit → Bool
  | .move d s => locFits d && locFits s

def blockOutFits (b : Xv.Alloc.BlockOut) : Bool :=
  listFits (listFits locFits) b.locs &&
    listFits locFits b.termLocs &&
    listFits (fun p => natFits p.1 && editFits p.2) b.edits &&
    listFits (fun p => locFits p.1 && listFits natFits p.2) b.cert

def allocOutputFits (o : Xv.Alloc.Output) : Bool :=
  natFits o.numSlots && listFits blockOutFits o.blocks

def frameLayoutFits (l : Xv.Stacking.FrameLayout) : Bool :=
  natFits l.size && listFits natFits l.slotOff &&
    listFits (fun p => natFits p.2) l.saveOff && natFits l.outArgs

def putLoc : Xv.Loc → Put
  | .reg r => fun out => putGpr r (putByte 0 out)
  | .slot i => fun out => putNat i (putByte 1 out)
  | .inArg i => fun out => putNat i (putByte 2 out)
  | .outArg i => fun out => putNat i (putByte 3 out)

def getLoc : Dec Xv.Loc := do
  match ← getByte with
  | 0 => .reg <$> getGpr
  | 1 => .slot <$> getNat
  | 2 => .inArg <$> getNat
  | 3 => .outArg <$> getNat
  | _ => fail

theorem appends_putLoc : Appends putLoc := by
  intro l out
  cases l with
  | reg r =>
    show putGpr r (putByte 0 out) = out ++ putGpr r (putByte 0 .empty)
    rw [appends_putGpr, appends_putGpr r _, putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | slot i =>
    show putNat i (putByte 1 out) = out ++ putNat i (putByte 1 .empty)
    rw [putNat_eq, putNat_eq i _, putByte_eq, putByte_eq 1 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | inArg i =>
    show putNat i (putByte 2 out) = out ++ putNat i (putByte 2 .empty)
    rw [putNat_eq, putNat_eq i _, putByte_eq, putByte_eq 2 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | outArg i =>
    show putNat i (putByte 3 out) = out ++ putNat i (putByte 3 .empty)
    rw [putNat_eq, putNat_eq i _, putByte_eq, putByte_eq 3 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

theorem size_enc_putLoc_pos (l : Xv.Loc) : 0 < (enc putLoc l).size := by
  cases l with
  | reg r =>
    show 0 < (putGpr r (putByte 0 .empty)).size
    rw [appends_putGpr, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | slot i =>
    show 0 < (putNat i (putByte 1 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | inArg i =>
    show 0 < (putNat i (putByte 2 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | outArg i =>
    show 0 < (putNat i (putByte 3 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega

theorem getLoc_reads (l : Xv.Loc) (hfit : locFits l = true) : Reads getLoc l (enc putLoc l) := by
  cases l with
  | reg r =>
    have he : enc putLoc (.reg r) = enc putByte 0 ++ enc putGpr r := by
      show putGpr r (putByte 0 .empty) = _; rw [appends_putGpr, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 0 _ _ _ (Reads.map Xv.Loc.reg (getGpr_reads r))
  | slot i =>
    have he : enc putLoc (.slot i) = enc putByte 1 ++ enc putNat i := by
      show putNat i (putByte 1 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 1 _ _ _ (Reads.map Xv.Loc.slot (getNat_reads i hfit))
  | inArg i =>
    have he : enc putLoc (.inArg i) = enc putByte 2 ++ enc putNat i := by
      show putNat i (putByte 2 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 2 _ _ _ (Reads.map Xv.Loc.inArg (getNat_reads i hfit))
  | outArg i =>
    have he : enc putLoc (.outArg i) = enc putByte 3 ++ enc putNat i := by
      show putNat i (putByte 3 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 3 _ _ _ (Reads.map Xv.Loc.outArg (getNat_reads i hfit))

def putEdit : Xv.Alloc.Edit → Put
  | .move d s => fun out => putLoc s (putLoc d out)

def getEdit : Dec Xv.Alloc.Edit := do
  let d ← getLoc
  let s ← getLoc
  pure (.move d s)

theorem appends_putEdit : Appends putEdit := by
  intro e out
  cases e with
  | move d s =>
    show putLoc s (putLoc d out) = out ++ putLoc s (putLoc d .empty)
    rw [appends_putLoc, appends_putLoc s _, appends_putLoc, appends_putLoc d .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

theorem size_enc_putEdit_pos (e : Xv.Alloc.Edit) : 0 < (enc putEdit e).size := by
  cases e with
  | move d s =>
    show 0 < (putLoc s (putLoc d .empty)).size
    rw [appends_putLoc, appends_putLoc, ByteArray.empty_append, ByteArray.size_append]
    have := size_enc_putLoc_pos d; omega

theorem getEdit_reads (e : Xv.Alloc.Edit) (hfit : editFits e = true) :
    Reads getEdit e (enc putEdit e) := by
  cases e with
  | move d s =>
    simp only [editFits, Bool.and_eq_true] at hfit; obtain ⟨hd, hs⟩ := hfit
    have he : enc putEdit (.move d s) = enc putLoc d ++ enc putLoc s := by
      show putLoc s (putLoc d .empty) = _
      rw [appends_putLoc, appends_putLoc, ByteArray.empty_append]
    rw [he]
    refine Reads.bind (getLoc_reads d hd) ?_
    have h := Reads.bind (k := fun src => (Pure.pure (.move d src) : Dec Xv.Alloc.Edit))
      (getLoc_reads s hs) (Reads.pure _)
    rw [ByteArray.append_empty] at h; exact h

def putBlockOut (b : Xv.Alloc.BlockOut) : Put := fun out =>
  putList (putPair putLoc (putList putNat)) b.cert
    (putList (putPair putNat putEdit) b.edits
      (putList putLoc b.termLocs
        (putList (putList putLoc) b.locs out)))

def getBlockOut : Dec Xv.Alloc.BlockOut := do
  let locs ← getList (getList getLoc)
  let termLocs ← getList getLoc
  let edits ← getList (getPair getNat getEdit)
  let cert ← getList (getPair getLoc (getList getNat))
  pure { locs, termLocs, edits, cert }

theorem appends_putBlockOut : Appends putBlockOut := by
  intro b out
  show putList (putPair putLoc (putList putNat)) b.cert
    (putList (putPair putNat putEdit) b.edits
      (putList putLoc b.termLocs (putList (putList putLoc) b.locs out))) =
    out ++ putList (putPair putLoc (putList putNat)) b.cert
    (putList (putPair putNat putEdit) b.edits
      (putList putLoc b.termLocs (putList (putList putLoc) b.locs .empty)))
  rw [appends_putList (appends_putPair appends_putLoc (appends_putList appends_putNat)),
      appends_putList (appends_putPair appends_putLoc (appends_putList appends_putNat)) b.cert _,
      appends_putList (appends_putPair appends_putNat appends_putEdit),
      appends_putList (appends_putPair appends_putNat appends_putEdit) b.edits _,
      appends_putList appends_putLoc, appends_putList appends_putLoc b.termLocs _,
      appends_putList (appends_putList appends_putLoc),
      appends_putList (appends_putList appends_putLoc) b.locs .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem size_enc_putBlockOut_pos (b : Xv.Alloc.BlockOut) : 0 < (enc putBlockOut b).size := by
  have he : enc putBlockOut b =
      enc (putList (putList putLoc)) b.locs ++ enc (putList putLoc) b.termLocs ++
      enc (putList (putPair putNat putEdit)) b.edits ++
      enc (putList (putPair putLoc (putList putNat))) b.cert := by
    show putList (putPair putLoc (putList putNat)) b.cert
      (putList (putPair putNat putEdit) b.edits
        (putList putLoc b.termLocs (putList (putList putLoc) b.locs .empty))) = _
    rw [appends_putList (appends_putPair appends_putLoc (appends_putList appends_putNat)),
        appends_putList (appends_putPair appends_putNat appends_putEdit),
        appends_putList appends_putLoc,
        appends_putList (appends_putList appends_putLoc), ByteArray.empty_append]
  rw [he, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
  have := size_enc_putList_pos (appends_putList appends_putLoc) b.locs
  omega

private theorem getListLoc_reads (ls : List Xv.Loc) (hfit : listFits locFits ls = true) :
    Reads (getList getLoc) ls (enc (putList putLoc) ls) := by
  simp only [listFits, Bool.and_eq_true] at hfit
  exact getList_reads appends_putLoc ls hfit.1 (fun l _ => size_enc_putLoc_pos l)
    (fun l hl => getLoc_reads l (List.all_eq_true.1 hfit.2 l hl))

theorem getBlockOut_reads (b : Xv.Alloc.BlockOut) (hfit : blockOutFits b = true) :
    Reads getBlockOut b (enc putBlockOut b) := by
  obtain ⟨locs, termLocs, edits, cert⟩ := b
  simp only [blockOutFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨hlocs, hterm⟩, hedits⟩, hcert⟩ := hfit
  simp only [listFits, Bool.and_eq_true] at hlocs hedits hcert
  have he : enc putBlockOut { locs, termLocs, edits, cert } =
      enc (putList (putList putLoc)) locs ++ (enc (putList putLoc) termLocs ++
        (enc (putList (putPair putNat putEdit)) edits ++
          enc (putList (putPair putLoc (putList putNat))) cert)) := by
    show putList (putPair putLoc (putList putNat)) cert
      (putList (putPair putNat putEdit) edits
        (putList putLoc termLocs (putList (putList putLoc) locs .empty))) = _
    rw [appends_putList (appends_putPair appends_putLoc (appends_putList appends_putNat)),
        appends_putList (appends_putPair appends_putNat appends_putEdit),
        appends_putList appends_putLoc,
        appends_putList (appends_putList appends_putLoc), ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getList_reads (appends_putList appends_putLoc) locs hlocs.1
    (fun ls _ => size_enc_putList_pos appends_putLoc ls)
    (fun ls hls => getListLoc_reads ls (List.all_eq_true.1 hlocs.2 ls hls))) ?_
  refine Reads.bind (getListLoc_reads termLocs hterm) ?_
  refine Reads.bind (getList_reads (appends_putPair appends_putNat appends_putEdit) edits hedits.1
    (fun p _ => size_enc_putPair_pos appends_putEdit p (size_enc_putNat_pos p.1))
    (fun p hp => by
      have hpf := List.all_eq_true.1 hedits.2 p hp
      simp only [Bool.and_eq_true] at hpf
      exact getPair_reads appends_putNat appends_putEdit p
        (getNat_reads p.1 hpf.1) (getEdit_reads p.2 hpf.2))) ?_
  have hc := Reads.bind
    (k := fun c => (Pure.pure { locs, termLocs, edits, cert := c } : Dec Xv.Alloc.BlockOut))
    (getList_reads (appends_putPair appends_putLoc (appends_putList appends_putNat)) cert hcert.1
      (fun p _ => size_enc_putPair_pos (appends_putList appends_putNat) p (size_enc_putLoc_pos p.1))
      (fun p hp => by
        have hpf := Bool.and_eq_true_iff.mp (List.all_eq_true.1 hcert.2 p hp)
        exact getPair_reads appends_putLoc (appends_putList appends_putNat) p
          (getLoc_reads p.1 hpf.1) (getListNat_reads' p.2 (by simpa [listFits] using hpf.2))))
    (Reads.pure _)
  rw [ByteArray.append_empty] at hc
  exact hc

def putAllocOutput (o : Xv.Alloc.Output) : Put := fun out =>
  putList putBlockOut o.blocks (putNat o.numSlots out)

def getAllocOutput : Dec Xv.Alloc.Output := do
  let numSlots ← getNat
  let blocks ← getList getBlockOut
  pure { blocks, numSlots }

theorem appends_putAllocOutput : Appends putAllocOutput := by
  intro o out
  show putList putBlockOut o.blocks (putNat o.numSlots out) =
    out ++ putList putBlockOut o.blocks (putNat o.numSlots .empty)
  rw [appends_putList appends_putBlockOut, appends_putList appends_putBlockOut o.blocks _,
      putNat_eq, putNat_eq o.numSlots .empty, ByteArray.empty_append, ByteArray.append_assoc]

theorem getAllocOutput_reads (o : Xv.Alloc.Output) (hfit : allocOutputFits o = true) :
    Reads getAllocOutput o (enc putAllocOutput o) := by
  obtain ⟨blocks, numSlots⟩ := o
  simp only [allocOutputFits, listFits, Bool.and_eq_true] at hfit
  obtain ⟨hns, hblen, hball⟩ := hfit
  have he : enc putAllocOutput { blocks, numSlots } =
      enc putNat numSlots ++ enc (putList putBlockOut) blocks := by
    show putList putBlockOut blocks (putNat numSlots .empty) = _
    rw [appends_putList appends_putBlockOut, putNat_eq, ByteArray.empty_append]
  rw [he]
  refine Reads.bind (getNat_reads numSlots hns) ?_
  have hb := Reads.bind
    (k := fun bs => (Pure.pure { blocks := bs, numSlots } : Dec Xv.Alloc.Output))
    (getList_reads appends_putBlockOut blocks hblen
      (fun b _ => size_enc_putBlockOut_pos b)
      (fun b hb => getBlockOut_reads b (List.all_eq_true.1 hball b hb)))
    (Reads.pure _)
  rw [ByteArray.append_empty] at hb
  exact hb

def encodeAllocOutput (o : Xv.Alloc.Output) : ByteArray := enc putAllocOutput o
def decodeAllocOutput (bs : ByteArray) : Option Xv.Alloc.Output := decodeExact getAllocOutput bs

theorem decodeAllocOutput_encodeAllocOutput (o : Xv.Alloc.Output)
    (hfit : allocOutputFits o = true) :
    decodeAllocOutput (encodeAllocOutput o) = some o :=
  decodeExact_of_reads (getAllocOutput_reads o hfit)

def putFrameLayout (l : Xv.Stacking.FrameLayout) : Put := fun out =>
  putNat l.outArgs
    (putList (putPair putGpr putNat) l.saveOff
      (putList putNat l.slotOff
        (putNat l.size out)))

def getFrameLayout : Dec Xv.Stacking.FrameLayout := do
  let size ← getNat
  let slotOff ← getList getNat
  let saveOff ← getList (getPair getGpr getNat)
  let outArgs ← getNat
  pure { size, slotOff, saveOff, outArgs }

theorem appends_putFrameLayout : Appends putFrameLayout := by
  intro l out
  show putNat l.outArgs (putList (putPair putGpr putNat) l.saveOff
    (putList putNat l.slotOff (putNat l.size out))) =
    out ++ putNat l.outArgs (putList (putPair putGpr putNat) l.saveOff
    (putList putNat l.slotOff (putNat l.size .empty)))
  rw [putNat_eq, putNat_eq l.outArgs _,
      appends_putList (appends_putPair appends_putGpr appends_putNat),
      appends_putList (appends_putPair appends_putGpr appends_putNat) l.saveOff _,
      appends_putList appends_putNat, appends_putList appends_putNat l.slotOff _,
      putNat_eq, putNat_eq l.size .empty, ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getFrameLayout_reads (l : Xv.Stacking.FrameLayout) (hfit : frameLayoutFits l = true) :
    Reads getFrameLayout l (enc putFrameLayout l) := by
  obtain ⟨size, slotOff, saveOff, outArgs⟩ := l
  simp only [frameLayoutFits, Bool.and_eq_true] at hfit
  obtain ⟨⟨⟨hsz, hslot⟩, hsave⟩, hoa⟩ := hfit
  simp only [listFits, Bool.and_eq_true] at hsave
  have he : enc putFrameLayout { size, slotOff, saveOff, outArgs } =
      enc putNat size ++ (enc (putList putNat) slotOff ++
        (enc (putList (putPair putGpr putNat)) saveOff ++ enc putNat outArgs)) := by
    show putNat outArgs (putList (putPair putGpr putNat) saveOff
      (putList putNat slotOff (putNat size .empty))) = _
    rw [putNat_eq, appends_putList (appends_putPair appends_putGpr appends_putNat),
        appends_putList appends_putNat, putNat_eq, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getNat_reads size hsz) ?_
  refine Reads.bind (getListNat_reads' slotOff hslot) ?_
  refine Reads.bind (getList_reads (appends_putPair appends_putGpr appends_putNat) saveOff hsave.1
    (fun p _ => size_enc_putPair_pos appends_putNat p (by rw [size_enc_putGpr]; omega))
    (fun p hp => getPair_reads appends_putGpr appends_putNat p
      (getGpr_reads p.1) (getNat_reads p.2 (List.all_eq_true.1 hsave.2 p hp)))) ?_
  have ho := Reads.bind
    (k := fun oa => (Pure.pure { size, slotOff, saveOff, outArgs := oa } : Dec Xv.Stacking.FrameLayout))
    (getNat_reads outArgs hoa) (Reads.pure _)
  rw [ByteArray.append_empty] at ho
  exact ho

def encodeFrameLayout (l : Xv.Stacking.FrameLayout) : ByteArray := enc putFrameLayout l
def decodeFrameLayout (bs : ByteArray) : Option Xv.Stacking.FrameLayout := decodeExact getFrameLayout bs

theorem decodeFrameLayout_encodeFrameLayout (l : Xv.Stacking.FrameLayout)
    (hfit : frameLayoutFits l = true) :
    decodeFrameLayout (encodeFrameLayout l) = some l :=
  decodeExact_of_reads (getFrameLayout_reads l hfit)

/-! ## Composite Cached Back-End Artifacts -/

/-- Cached per-function `Alloc` + `Stacking` artifact (used after `ExternLower`). -/
structure AllocStackArtifact where
  alloc : Xv.Alloc.Output
  frame : Xv.Stacking.FrameLayout
  deriving DecidableEq, Repr, Inhabited

def allocStackFits (a : AllocStackArtifact) : Bool :=
  allocOutputFits a.alloc && frameLayoutFits a.frame

def putAllocStack (a : AllocStackArtifact) : Put := fun out =>
  putFrameLayout a.frame (putAllocOutput a.alloc out)

def getAllocStack : Dec AllocStackArtifact := do
  let alloc ← getAllocOutput
  let frame ← getFrameLayout
  pure { alloc, frame }

theorem appends_putAllocStack : Appends putAllocStack := by
  intro a out
  show putFrameLayout a.frame (putAllocOutput a.alloc out) =
    out ++ putFrameLayout a.frame (putAllocOutput a.alloc .empty)
  rw [appends_putFrameLayout, appends_putFrameLayout a.frame _,
      appends_putAllocOutput, appends_putAllocOutput a.alloc .empty,
      ByteArray.empty_append, ByteArray.append_assoc]

theorem getAllocStack_reads (a : AllocStackArtifact) (hfit : allocStackFits a = true) :
    Reads getAllocStack a (enc putAllocStack a) := by
  obtain ⟨alloc, frame⟩ := a
  simp only [allocStackFits, Bool.and_eq_true] at hfit; obtain ⟨ha, hf'⟩ := hfit
  have he : enc putAllocStack { alloc, frame } =
      enc putAllocOutput alloc ++ enc putFrameLayout frame := by
    show putFrameLayout frame (putAllocOutput alloc .empty) = _
    rw [appends_putFrameLayout, appends_putAllocOutput, ByteArray.empty_append]
  rw [he]
  refine Reads.bind (getAllocOutput_reads alloc ha) ?_
  have hf := Reads.bind
    (k := fun fr => (Pure.pure { alloc, frame := fr } : Dec AllocStackArtifact))
    (getFrameLayout_reads frame hf') (Reads.pure _)
  rw [ByteArray.append_empty] at hf
  exact hf

def encodeAllocStack (a : AllocStackArtifact) : ByteArray := enc putAllocStack a
def decodeAllocStack (bs : ByteArray) : Option AllocStackArtifact := decodeExact getAllocStack bs

theorem decodeAllocStack_encodeAllocStack (a : AllocStackArtifact)
    (hfit : allocStackFits a = true) :
    decodeAllocStack (encodeAllocStack a) = some a :=
  decodeExact_of_reads (getAllocStack_reads a hfit)

/-- Cached per-function combined back-end artifact (`Select` + `Alloc` + `Stacking`). -/
structure BackendFuncArtifact where
  xvFunc : Xv.Func VReg
  alloc : Xv.Alloc.Output
  frame : Xv.Stacking.FrameLayout
  deriving DecidableEq, Repr, Inhabited

def backendFuncFits (a : BackendFuncArtifact) : Bool :=
  xvFuncFits a.xvFunc && allocOutputFits a.alloc && frameLayoutFits a.frame

def putBackendFunc (a : BackendFuncArtifact) : Put := fun out =>
  putFrameLayout a.frame (putAllocOutput a.alloc (putXvFunc a.xvFunc out))

def getBackendFunc : Dec BackendFuncArtifact := do
  let xvFunc ← getXvFunc
  let alloc ← getAllocOutput
  let frame ← getFrameLayout
  pure { xvFunc, alloc, frame }

theorem appends_putBackendFunc : Appends putBackendFunc := by
  intro a out
  show putFrameLayout a.frame (putAllocOutput a.alloc (putXvFunc a.xvFunc out)) =
    out ++ putFrameLayout a.frame (putAllocOutput a.alloc (putXvFunc a.xvFunc .empty))
  rw [appends_putFrameLayout, appends_putFrameLayout a.frame _,
      appends_putAllocOutput, appends_putAllocOutput a.alloc _,
      appends_putXvFunc, appends_putXvFunc a.xvFunc .empty, ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getBackendFunc_reads (a : BackendFuncArtifact) (hfit : backendFuncFits a = true) :
    Reads getBackendFunc a (enc putBackendFunc a) := by
  obtain ⟨xvFunc, alloc, frame⟩ := a
  simp only [backendFuncFits, Bool.and_eq_true] at hfit; obtain ⟨⟨hx, ha⟩, hf'⟩ := hfit
  have he : enc putBackendFunc { xvFunc, alloc, frame } =
      enc putXvFunc xvFunc ++ (enc putAllocOutput alloc ++ enc putFrameLayout frame) := by
    show putFrameLayout frame (putAllocOutput alloc (putXvFunc xvFunc .empty)) = _
    rw [appends_putFrameLayout, appends_putAllocOutput, appends_putXvFunc,
        ByteArray.empty_append, ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getXvFunc_reads xvFunc hx) ?_
  refine Reads.bind (getAllocOutput_reads alloc ha) ?_
  have hf := Reads.bind
    (k := fun fr => (Pure.pure { xvFunc, alloc, frame := fr } : Dec BackendFuncArtifact))
    (getFrameLayout_reads frame hf') (Reads.pure _)
  rw [ByteArray.append_empty] at hf
  exact hf

def encodeBackendFunc (a : BackendFuncArtifact) : ByteArray := enc putBackendFunc a
def decodeBackendFunc (bs : ByteArray) : Option BackendFuncArtifact := decodeExact getBackendFunc bs

theorem decodeBackendFunc_encodeBackendFunc (a : BackendFuncArtifact)
    (hfit : backendFuncFits a = true) :
    decodeBackendFunc (encodeBackendFunc a) = some a :=
  decodeExact_of_reads (getBackendFunc_reads a hfit)

/-- Cached per-function `Lir.Opt` artifact carrying both the optimized `Lir.Func` and its
optional relational simulation witness (`PlanCode`) so every cache hit is checked by the
kernel-proved validator `Lir.Opt.checkFuncWithPlan` before acceptance. -/
structure LirPlannedArtifact where
  func : Lir.Func
  plan? : Option Lir.Opt.PlanCode := none
  deriving DecidableEq, Repr, Inhabited

def lirPlannedFits (a : LirPlannedArtifact) : Bool :=
  lirFuncFits a.func && optFits planCodeFits a.plan?

def putLirPlanned (a : LirPlannedArtifact) : Put := fun out =>
  putOption putPlanCode a.plan? (putLirFunc a.func out)

def getLirPlanned : Dec LirPlannedArtifact := do
  let func ← getLirFunc
  let plan? ← getOption getPlanCode
  pure { func, plan? }

theorem appends_putLirPlanned : Appends putLirPlanned := by
  intro a out
  show putOption putPlanCode a.plan? (putLirFunc a.func out) =
    out ++ putOption putPlanCode a.plan? (putLirFunc a.func .empty)
  rw [appends_putOption appends_putPlanCode, appends_putOption appends_putPlanCode a.plan? _,
      appends_putLirFunc, appends_putLirFunc a.func .empty,
      ByteArray.empty_append, ByteArray.append_assoc]

theorem getLirPlanned_reads (a : LirPlannedArtifact) (hfit : lirPlannedFits a = true) :
    Reads getLirPlanned a (enc putLirPlanned a) := by
  obtain ⟨func, plan?⟩ := a
  simp only [lirPlannedFits, Bool.and_eq_true] at hfit
  obtain ⟨hf, hp⟩ := hfit
  have he : enc putLirPlanned { func, plan? } =
      enc putLirFunc func ++ enc (putOption putPlanCode) plan? := by
    show putOption putPlanCode plan? (putLirFunc func .empty) = _
    rw [appends_putOption appends_putPlanCode, appends_putLirFunc, ByteArray.empty_append]
  rw [he]
  refine Reads.bind (getLirFunc_reads func hf) ?_
  have hpo : Reads (getOption getPlanCode) plan? (enc (putOption putPlanCode) plan?) :=
    getOption_reads appends_putPlanCode plan? fun pc hpc => by
      subst hpc
      exact getPlanCode_reads pc (by simpa [optFits] using hp)
  have hr := Reads.bind
    (k := fun pl => (Pure.pure { func, plan? := pl } : Dec LirPlannedArtifact))
    hpo (Reads.pure _)
  rw [ByteArray.append_empty] at hr
  exact hr

def encodeLirPlanned (a : LirPlannedArtifact) : ByteArray := enc putLirPlanned a
def decodeLirPlanned (bs : ByteArray) : Option LirPlannedArtifact := decodeExact getLirPlanned bs

theorem decodeLirPlanned_encodeLirPlanned (a : LirPlannedArtifact)
    (hfit : lirPlannedFits a = true) :
    decodeLirPlanned (encodeLirPlanned a) = some a :=
  decodeExact_of_reads (getLirPlanned_reads a hfit)

/-- Codec for `Option Lir.Func` (used by `.lirVerOddFn`: `none` = did not simplify,
`some G` = simplified and transformed). -/
def optLirFuncFits (o : Option Lir.Func) : Bool := optFits lirFuncFits o

def encodeOptLirFunc (o : Option Lir.Func) : ByteArray := enc (putOption putLirFunc) o
def decodeOptLirFunc (bs : ByteArray) : Option (Option Lir.Func) :=
  decodeExact (getOption getLirFunc) bs

theorem decodeOptLirFunc_encodeOptLirFunc (o : Option Lir.Func) (hfit : optLirFuncFits o = true) :
    decodeOptLirFunc (encodeOptLirFunc o) = some o :=
  decodeExact_of_reads <| getOption_reads appends_putLirFunc o fun f hf => by
    subst hf; exact getLirFunc_reads f (by simpa [optLirFuncFits, optFits] using hfit)

/-- Codec for `Bool × Lir.Func` (used by single-step cached passes `.lirInlHelp`, `.lirIfConv`,
`.lirInlSelf`: `(changed, func)`). -/
def boolLirFuncFits (x : Bool × Lir.Func) : Bool := lirFuncFits x.2

def encodeBoolLirFunc (x : Bool × Lir.Func) : ByteArray := enc (putPair putBool putLirFunc) x
def decodeBoolLirFunc (bs : ByteArray) : Option (Bool × Lir.Func) :=
  decodeExact (getPair getBool getLirFunc) bs

theorem decodeBoolLirFunc_encodeBoolLirFunc (x : Bool × Lir.Func)
    (hfit : boolLirFuncFits x = true) :
    decodeBoolLirFunc (encodeBoolLirFunc x) = some x :=
  decodeExact_of_reads <|
    getPair_reads appends_putBool appends_putLirFunc x (getBool_reads x.1) (getLirFunc_reads x.2 hfit)

/-! ## Self-Validating `B2M16` / `HMAC-B2M16` On-Disk Entry Envelope (v2) -/

/-- Schema version tag bound into every cache key and on-disk envelope header.
Bumped to `2` for complete compiler/pass-parameter key binding, bounded LEB128 decoding,
per-hit validation, and keyed `HMAC-B2M16` authentication. -/
def schemaVersion : UInt32 := 2

/-- 8-byte magic prefix for on-disk incremental cache entries (`"IXCCINC\x02"`). -/
def envelopeMagic : ByteArray :=
  ByteArray.mk #[0x49, 0x58, 0x43, 0x43, 0x49, 0x4E, 0x43, 0x02]

theorem envelopeMagic_size : envelopeMagic.size = 8 := rfl

/-- Standard RFC 2104 HMAC over `B2M16` (`BLAKE2b-512`, 128-byte internal block size). -/
def hmacB2M16 (secret msg : ByteArray) : Digest64 :=
  let k0 := if secret.size > 128 then (root secret).toBytes else secret
  let ipad := ByteArray.mk <| (Array.range 128).map fun i =>
    (if i < k0.size then k0.get! i else 0) ^^^ 0x36
  let opad := ByteArray.mk <| (Array.range 128).map fun i =>
    (if i < k0.size then k0.get! i else 0) ^^^ 0x5c
  let inner := (root (ipad ++ msg)).toBytes
  root (opad ++ inner)

/-- Authenticate `(pfx ++ payload)` with either `HMAC-B2M16` (when `macKey? = some k`) or
unkeyed `B2M16` (when `macKey? = none`). Always returns exact 64 bytes. -/
def entryTag (macKey? : Option ByteArray) (pfx payload : ByteArray) : ByteArray :=
  match macKey? with
  | some k => (hmacB2M16 k (pfx ++ payload)).toBytes
  | none => (root (pfx ++ payload)).toBytes

theorem entryTag_size (macKey? : Option ByteArray) (pfx payload : ByteArray) :
    (entryTag macKey? pfx payload).size = 64 := by
  cases macKey? <;> exact Digest64.toBytes_size _

/-- Distinct cache artifact namespace kind (bound in both cache key and file header). -/
inductive ArtifactKind where
  | lirLocal
  | lirLocalSums
  | lirSlowExit
  | lirMergeJump
  | lirMergeJumpOnly
  | lirTailLoop
  | lirLoopVersion
  | lirStripMine
  | xvSelect
  | xvAllocStack
  | backendFunc
  | anfConst
  | lirVerOddFn
  | lirInlHelp
  | lirVerOdd
  | lirIfConv
  | lirInlSelf
  | lirUnroll
  | lirSinkLoad
  deriving DecidableEq, BEq, Repr, Inhabited

namespace ArtifactKind

def toUInt8 : ArtifactKind → UInt8
  | .lirLocal => 1
  | .lirLocalSums => 2
  | .lirSlowExit => 3
  | .lirMergeJump => 4
  | .lirMergeJumpOnly => 5
  | .lirTailLoop => 6
  | .lirLoopVersion => 7
  | .lirStripMine => 8
  | .xvSelect => 9
  | .xvAllocStack => 10
  | .backendFunc => 11
  | .anfConst => 12
  | .lirVerOddFn => 13
  | .lirInlHelp => 14
  | .lirVerOdd => 15
  | .lirIfConv => 16
  | .lirInlSelf => 17
  | .lirUnroll => 18
  | .lirSinkLoad => 19

def ofUInt8? : UInt8 → Option ArtifactKind
  | 1 => some .lirLocal
  | 2 => some .lirLocalSums
  | 3 => some .lirSlowExit
  | 4 => some .lirMergeJump
  | 5 => some .lirMergeJumpOnly
  | 6 => some .lirTailLoop
  | 7 => some .lirLoopVersion
  | 8 => some .lirStripMine
  | 9 => some .xvSelect
  | 10 => some .xvAllocStack
  | 11 => some .backendFunc
  | 12 => some .anfConst
  | 13 => some .lirVerOddFn
  | 14 => some .lirInlHelp
  | 15 => some .lirVerOdd
  | 16 => some .lirIfConv
  | 17 => some .lirInlSelf
  | 18 => some .lirUnroll
  | 19 => some .lirSinkLoad
  | _ => none

theorem ofUInt8?_toUInt8 (k : ArtifactKind) : ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

theorem toUInt8_inj {a b : ArtifactKind} (h : a.toUInt8 = b.toUInt8) : a = b := by
  have ha := ofUInt8?_toUInt8 a
  have hb := ofUInt8?_toUInt8 b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

def dirName : ArtifactKind → String
  | .lirLocal => "lir-local"
  | .lirLocalSums => "lir-local-sums"
  | .lirSlowExit => "lir-slow-exit"
  | .lirMergeJump => "lir-merge-jump"
  | .lirMergeJumpOnly => "lir-merge-jump-only"
  | .lirTailLoop => "lir-tail-loop"
  | .lirLoopVersion => "lir-loop-version"
  | .lirStripMine => "lir-strip-mine"
  | .xvSelect => "xv-select"
  | .xvAllocStack => "xv-alloc-stack"
  | .backendFunc => "backend-func"
  | .anfConst => "anf-const"
  | .lirVerOddFn => "lir-ver-odd-fn"
  | .lirInlHelp => "lir-inl-help"
  | .lirVerOdd => "lir-ver-odd"
  | .lirIfConv => "lir-if-conv"
  | .lirInlSelf => "lir-inl-self"
  | .lirUnroll => "lir-unroll"
  | .lirSinkLoad => "lir-sink-load"

def domainTag : ArtifactKind → String
  | .lirLocal => "ixcc/inc/v2/lir-local"
  | .lirLocalSums => "ixcc/inc/v2/lir-local-sums"
  | .lirSlowExit => "ixcc/inc/v2/lir-slow-exit"
  | .lirMergeJump => "ixcc/inc/v2/lir-merge-jump"
  | .lirMergeJumpOnly => "ixcc/inc/v2/lir-merge-jump-only"
  | .lirTailLoop => "ixcc/inc/v2/lir-tail-loop"
  | .lirLoopVersion => "ixcc/inc/v2/lir-loop-version"
  | .lirStripMine => "ixcc/inc/v2/lir-strip-mine"
  | .xvSelect => "ixcc/inc/v2/xv-select"
  | .xvAllocStack => "ixcc/inc/v2/xv-alloc-stack"
  | .backendFunc => "ixcc/inc/v2/backend-func"
  | .anfConst => "ixcc/inc/v2/anf-const"
  | .lirVerOddFn => "ixcc/inc/v2/lir-ver-odd-fn"
  | .lirInlHelp => "ixcc/inc/v2/lir-inl-help"
  | .lirVerOdd => "ixcc/inc/v2/lir-ver-odd"
  | .lirIfConv => "ixcc/inc/v2/lir-if-conv"
  | .lirInlSelf => "ixcc/inc/v2/lir-inl-self"
  | .lirUnroll => "ixcc/inc/v2/lir-unroll"
  | .lirSinkLoad => "ixcc/inc/v2/lir-sink-load"

end ArtifactKind

/-- Fixed 14-byte header prefix: `magic[8] || schemaVersion[4] || kind[1] || authMode[1]`,
where `authMode = 1` denotes keyed `HMAC-B2M16` and `0` denotes unkeyed `B2M16`. -/
def envelopeHeader14 (kind : ArtifactKind) (keyed : Bool) : ByteArray :=
  ((pushWord32 envelopeMagic schemaVersion).push kind.toUInt8).push (if keyed then 1 else 0)

theorem envelopeHeader14_size (kind : ArtifactKind) (keyed : Bool) :
    (envelopeHeader14 kind keyed).size = 14 := by
  unfold envelopeHeader14
  simp only [pushWord32, ByteArray.size_push, envelopeMagic_size]

/-- Fixed 86-byte authenticated envelope prefix:
`magic[8] || schemaVersion[4] || kind[1] || authMode[1] || key[64] || payloadLen[8]`. -/
def envelopePrefix (kind : ArtifactKind) (keyed : Bool) (key : Digest64) (payloadLen : Nat) :
    ByteArray :=
  envelopeHeader14 kind keyed ++ key.toBytes ++ pushWord64 .empty (UInt64.ofNat payloadLen)

theorem envelopePrefix_size (kind : ArtifactKind) (keyed : Bool) (key : Digest64) (payloadLen : Nat) :
    (envelopePrefix kind keyed key payloadLen).size = 86 := by
  unfold envelopePrefix
  simp only [ByteArray.size_append, envelopeHeader14_size, Digest64.toBytes_size,
    pushWord64, ByteArray.size_push, ByteArray.size_empty]

/-- Exact fixed byte length of the authenticated header (`86 + 64 = 150` bytes). -/
def envelopeHeaderSize : Nat := 150

/-- Wrap `payload` into a self-validating `HMAC-B2M16` (when `macKey? = some k`) or `B2M16`
(when `macKey? = none`) cache entry bound to `(kind, key, authMode, payloadLen)`. -/
def wrapEntryKeyed (macKey? : Option ByteArray) (kind : ArtifactKind) (key : Digest64)
    (payload : ByteArray) : ByteArray :=
  let pfx := envelopePrefix kind macKey?.isSome key payload.size
  let tag := entryTag macKey? pfx payload
  pfx ++ tag ++ payload

/-- Unkeyed `B2M16` wrapper (`macKey? = none`). -/
def wrapEntry (kind : ArtifactKind) (key : Digest64) (payload : ByteArray) : ByteArray :=
  wrapEntryKeyed none kind key payload

theorem wrapEntryKeyed_size (macKey? : Option ByteArray) (kind : ArtifactKind) (key : Digest64)
    (payload : ByteArray) :
    (wrapEntryKeyed macKey? kind key payload).size = envelopeHeaderSize + payload.size := by
  unfold wrapEntryKeyed envelopeHeaderSize
  simp only [ByteArray.size_append, envelopePrefix_size, entryTag_size]

theorem wrapEntry_size (kind : ArtifactKind) (key : Digest64) (payload : ByteArray) :
    (wrapEntry kind key payload).size = envelopeHeaderSize + payload.size :=
  wrapEntryKeyed_size none kind key payload

/-- Constant-time byte-slice equality over two `ByteArray`s: XOR-OR accumulates across
every byte index without data-dependent early exits on mismatch (`P2-3`). -/
def ctBytesEqAux (a b : ByteArray) :
    (i : Nat) → i ≤ a.size → i ≤ b.size → UInt8 → Bool
  | 0, _, _, acc => acc == 0
  | k + 1, h₁, h₂, acc =>
      let diff := a[k]'(by omega) ^^^ b[k]'(by omega)
      ctBytesEqAux a b k (by omega) (by omega) (acc ||| diff)

/-- Constant-time equality on `ByteArray`s (returns `false` immediately only on length
mismatch; compares all bytes unconditionally when lengths match). -/
def ctBytesEq (a b : ByteArray) : Bool :=
  if h : a.size = b.size then
    ctBytesEqAux a b a.size (Nat.le_refl _) (by omega) 0
  else false

private theorem uint8_or_eq_zero_iff (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← UInt8.toBitVec_inj, ← UInt8.toBitVec_inj, ← UInt8.toBitVec_inj,
      UInt8.toBitVec_or, UInt8.toBitVec_zero]
  exact BitVec.or_eq_zero_iff

private theorem uint8_xor_eq_zero_iff (x y : UInt8) : (x ^^^ y) = 0 ↔ x = y := by
  rw [← UInt8.toBitVec_inj, ← UInt8.toBitVec_inj,
      UInt8.toBitVec_xor, UInt8.toBitVec_zero]
  exact BitVec.xor_eq_zero_iff

private theorem ctBytesEqAux_eq_true (a b : ByteArray) :
    ∀ (i : Nat) (h₁ : i ≤ a.size) (h₂ : i ≤ b.size) (acc : UInt8),
      ctBytesEqAux a b i h₁ h₂ acc = true ↔
        acc = 0 ∧ ∀ (j : Nat) (hj : j < i), a[j]'(by omega) = b[j]'(by omega)
  | 0, _, _, acc => by
      simp [ctBytesEqAux]
  | k + 1, h₁, h₂, acc => by
      unfold ctBytesEqAux
      rw [ctBytesEqAux_eq_true a b k (by omega) (by omega)]
      rw [uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨hacc, hk⟩, hlt⟩
        refine ⟨hacc, fun j hj => ?_⟩
        by_cases hjk : j < k
        · exact hlt j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          exact hk
      · rintro ⟨hacc, hall⟩
        exact ⟨⟨hacc, hall k (Nat.lt_succ_self k)⟩, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

/-- Exact logical equivalence between constant-time `ctBytesEq` and propositional `ByteArray`
equality. -/
theorem ctBytesEq_iff_eq (a b : ByteArray) : ctBytesEq a b = true ↔ a = b := by
  unfold ctBytesEq
  by_cases hsz : a.size = b.size
  · simp only [hsz, ↓reduceDIte]
    rw [ctBytesEqAux_eq_true]
    constructor
    · rintro ⟨_, hall⟩
      cases a with | mk ad =>
      cases b with | mk bd =>
      congr 1
      exact Array.ext hsz (fun i hi1 hi2 => hall i hi2)
    · intro heq
      subst heq
      exact ⟨rfl, fun _ _ => rfl⟩
  · simp only [hsz, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq
    exact hsz (congrArg ByteArray.size heq)

theorem ctBytesEq_self (a : ByteArray) : ctBytesEq a a = true :=
  (ctBytesEq_iff_eq a a).mpr rfl

/-- Verify and unwrap an on-disk cache entry against expected `(macKey?, kind, key)`.
Rejects fail-closed (`none`) on truncation, `payloadLen ≥ 2^64`, trailing bytes, wrong
magic/schema/kind/authMode, wrong embedded 64-byte key, or any bit flip in header or payload.
Compares the 64-byte authentication tag in constant time (`ctBytesEq`, `P2-3`). -/
def unwrapEntryKeyed (macKey? : Option ByteArray) (expectedKind : ArtifactKind)
    (expectedKey : Digest64) (raw : ByteArray) : Option ByteArray :=
  if raw.size < envelopeHeaderSize then none
  else
    let payloadLen := raw.size - envelopeHeaderSize
    if payloadLen ≥ UInt64.size then none
    else
      let expectedPfx := envelopePrefix expectedKind macKey?.isSome expectedKey payloadLen
      if raw.extract 0 86 != expectedPfx then none
      else
        let storedTag := raw.extract 86 150
        let payload := raw.extract 150 raw.size
        let computedTag := entryTag macKey? expectedPfx payload
        if ctBytesEq storedTag computedTag then some payload else none

/-- Unkeyed `B2M16` unwrapper (`macKey? = none`). -/
def unwrapEntry (expectedKind : ArtifactKind) (expectedKey : Digest64) (raw : ByteArray) :
    Option ByteArray :=
  unwrapEntryKeyed none expectedKind expectedKey raw

private theorem extract_prefix (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  have h := extract_append_mid .empty a b
  simpa [ByteArray.empty_append, ByteArray.size_empty] using h

private theorem extract_suffix (a b : ByteArray) : (a ++ b).extract a.size (a.size + b.size) = b := by
  have h := extract_append_mid a b .empty
  simpa [ByteArray.append_empty] using h

/-- **Keyed envelope round-trip theorem**: every entry produced by `wrapEntryKeyed` (with
`payload.size < UInt64.size`) passes `unwrapEntryKeyed` with matching `(macKey?, kind, key)`. -/
theorem unwrapEntryKeyed_wrapEntryKeyed (macKey? : Option ByteArray) (kind : ArtifactKind)
    (key : Digest64) (payload : ByteArray) (hsz64 : payload.size < UInt64.size) :
    unwrapEntryKeyed macKey? kind key (wrapEntryKeyed macKey? kind key payload) = some payload := by
  unfold unwrapEntryKeyed
  have hsz : (wrapEntryKeyed macKey? kind key payload).size = 150 + payload.size :=
    wrapEntryKeyed_size macKey? kind key payload
  have hge : ¬ (wrapEntryKeyed macKey? kind key payload).size < envelopeHeaderSize := by
    unfold envelopeHeaderSize at *; omega
  simp only [hge, ↓reduceIte]
  have hlen : (wrapEntryKeyed macKey? kind key payload).size - envelopeHeaderSize = payload.size := by
    unfold envelopeHeaderSize at *; omega
  rw [hlen]
  have hlt64 : ¬ payload.size ≥ UInt64.size := by omega
  simp only [hlt64, ↓reduceIte]
  unfold wrapEntryKeyed
  let pfx := envelopePrefix kind macKey?.isSome key payload.size
  let tag := entryTag macKey? pfx payload
  have hpfxSz : pfx.size = 86 := envelopePrefix_size kind macKey?.isSome key payload.size
  have htagSz : tag.size = 64 := entryTag_size macKey? pfx payload
  have h1 : (pfx ++ tag ++ payload).extract 0 86 = pfx := by
    rw [ByteArray.append_assoc, ← hpfxSz]
    exact extract_prefix pfx (tag ++ payload)
  have h2 : (pfx ++ tag ++ payload).extract 86 150 = tag := by
    have h86 : pfx.size = 86 := hpfxSz
    have h150 : pfx.size + tag.size = 150 := by omega
    rw [← h150, ← h86]
    exact extract_append_mid pfx tag payload
  have h3 : (pfx ++ tag ++ payload).extract 150 (pfx ++ tag ++ payload).size = payload := by
    have h150 : (pfx ++ tag).size = 150 := by simp [ByteArray.size_append, hpfxSz, htagSz]
    have htot : (pfx ++ tag ++ payload).size = (pfx ++ tag).size + payload.size :=
      ByteArray.size_append
    rw [htot, ← h150]
    exact extract_suffix (pfx ++ tag) payload
  change (if (pfx ++ tag ++ payload).extract 0 86 != pfx then none
          else if ctBytesEq ((pfx ++ tag ++ payload).extract 86 150)
              (entryTag macKey? pfx ((pfx ++ tag ++ payload).extract 150 (pfx ++ tag ++ payload).size))
          then some ((pfx ++ tag ++ payload).extract 150 (pfx ++ tag ++ payload).size)
          else none) = some payload
  rw [h1, h2, h3]
  have htagEq : ctBytesEq tag (entryTag macKey? pfx payload) = true := ctBytesEq_self tag
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, htagEq]

/-- **Unkeyed envelope round-trip theorem**. -/
theorem unwrapEntry_wrapEntry (kind : ArtifactKind) (key : Digest64) (payload : ByteArray)
    (hsz64 : payload.size < UInt64.size) :
    unwrapEntry kind key (wrapEntry kind key payload) = some payload :=
  unwrapEntryKeyed_wrapEntryKeyed none kind key payload hsz64

/-- Truncated inputs strictly shorter than 150 bytes are always refused. -/
theorem unwrapEntry_too_short (kind : ArtifactKind) (key : Digest64) (raw : ByteArray)
    (h : raw.size < envelopeHeaderSize) : unwrapEntry kind key raw = none := by
  unfold unwrapEntry unwrapEntryKeyed
  simp [h]

private theorem envelopeHeader14_kind_byte (kind : ArtifactKind) (keyed : Bool) :
    (envelopeHeader14 kind keyed)[12]'(by rw [envelopeHeader14_size]; decide) = kind.toUInt8 := by
  cases kind <;> cases keyed <;> rfl

private theorem envelopeHeader14_auth_byte (kind : ArtifactKind) (keyed : Bool) :
    (envelopeHeader14 kind keyed)[13]'(by rw [envelopeHeader14_size]; decide) =
      (if keyed then 1 else 0) := by
  cases kind <;> cases keyed <;> rfl

private theorem envelopePrefix_kind_byte (kind : ArtifactKind) (keyed : Bool) (key : Digest64)
    (len : Nat) :
    (envelopePrefix kind keyed key len)[12]'(by rw [envelopePrefix_size]; decide) = kind.toUInt8 := by
  have h14 : (envelopeHeader14 kind keyed).size = 14 := envelopeHeader14_size kind keyed
  have h1 : 12 < (envelopeHeader14 kind keyed ++ key.toBytes).data.size := by
    rw [ByteArray.data_append, Array.size_append]
    change 12 < (envelopeHeader14 kind keyed).size + key.toBytes.size; omega
  have h2 : 12 < (envelopeHeader14 kind keyed).data.size := by
    change 12 < (envelopeHeader14 kind keyed).size; omega
  simp only [envelopePrefix, ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  rw [Array.getElem_append_left (by simpa [ByteArray.data_append] using h1),
      Array.getElem_append_left h2]
  exact envelopeHeader14_kind_byte kind keyed

private theorem envelopePrefix_auth_byte (kind : ArtifactKind) (keyed : Bool) (key : Digest64)
    (len : Nat) :
    (envelopePrefix kind keyed key len)[13]'(by rw [envelopePrefix_size]; decide) =
      (if keyed then 1 else 0) := by
  have h14 : (envelopeHeader14 kind keyed).size = 14 := envelopeHeader14_size kind keyed
  have h1 : 13 < (envelopeHeader14 kind keyed ++ key.toBytes).data.size := by
    rw [ByteArray.data_append, Array.size_append]
    change 13 < (envelopeHeader14 kind keyed).size + key.toBytes.size; omega
  have h2 : 13 < (envelopeHeader14 kind keyed).data.size := by
    change 13 < (envelopeHeader14 kind keyed).size; omega
  simp only [envelopePrefix, ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  rw [Array.getElem_append_left (by simpa [ByteArray.data_append] using h1),
      Array.getElem_append_left h2]
  exact envelopeHeader14_auth_byte kind keyed

/-- **Auth-mode separation theorem**: an unkeyed `wrapEntry` payload is always rejected by
keyed `unwrapEntryKeyed (some k)` regardless of key or payload contents. -/
theorem unwrapEntryKeyed_rejects_unkeyed (macKey : ByteArray) (kind : ArtifactKind)
    (key : Digest64) (payload : ByteArray) :
    unwrapEntryKeyed (some macKey) kind key (wrapEntry kind key payload) = none := by
  unfold unwrapEntryKeyed wrapEntry
  have hsz : (wrapEntryKeyed none kind key payload).size = 150 + payload.size :=
    wrapEntryKeyed_size none kind key payload
  have hge : ¬ (wrapEntryKeyed none kind key payload).size < envelopeHeaderSize := by
    unfold envelopeHeaderSize at *; omega
  simp only [hge, ↓reduceIte]
  have hlen : (wrapEntryKeyed none kind key payload).size - envelopeHeaderSize = payload.size := by
    unfold envelopeHeaderSize at *; omega
  rw [hlen]
  by_cases h64 : payload.size ≥ UInt64.size
  · simp [h64]
  · simp only [h64, ↓reduceIte]
    have h1 : (wrapEntryKeyed none kind key payload).extract 0 86 =
        envelopePrefix kind false key payload.size := by
      unfold wrapEntryKeyed
      rw [ByteArray.append_assoc, ← envelopePrefix_size kind false key payload.size]
      exact extract_prefix _ _
    rw [h1]
    have hneq : envelopePrefix kind false key payload.size ≠
        envelopePrefix kind true key payload.size := by
      intro heq
      have hb : (envelopePrefix kind false key payload.size)[13]'(by rw [envelopePrefix_size]; decide) =
                (envelopePrefix kind true key payload.size)[13]'(by rw [envelopePrefix_size]; decide) := by
        simp [heq]
      rw [envelopePrefix_auth_byte, envelopePrefix_auth_byte] at hb
      simp at hb
    have hbne : (envelopePrefix kind false key payload.size !=
        envelopePrefix kind true key payload.size) = true := bne_iff_ne.mpr hneq
    simp [hbne]

/-- **Kind-separation theorem**: an entry wrapped under `k₁` is rejected under any `k₂ ≠ k₁`. -/
theorem unwrapEntry_wrong_kind {k₁ k₂ : ArtifactKind} (hne : k₁ ≠ k₂)
    (key : Digest64) (payload : ByteArray) :
    unwrapEntry k₂ key (wrapEntry k₁ key payload) = none := by
  unfold unwrapEntry unwrapEntryKeyed wrapEntry
  have hsz : (wrapEntryKeyed none k₁ key payload).size = 150 + payload.size :=
    wrapEntryKeyed_size none k₁ key payload
  have hge : ¬ (wrapEntryKeyed none k₁ key payload).size < envelopeHeaderSize := by
    unfold envelopeHeaderSize at *; omega
  simp only [hge, ↓reduceIte]
  have hlen : (wrapEntryKeyed none k₁ key payload).size - envelopeHeaderSize = payload.size := by
    unfold envelopeHeaderSize at *; omega
  rw [hlen]
  by_cases h64 : payload.size ≥ UInt64.size
  · simp [h64]
  · simp only [h64, ↓reduceIte]
    have h1 : (wrapEntryKeyed none k₁ key payload).extract 0 86 =
        envelopePrefix k₁ false key payload.size := by
      unfold wrapEntryKeyed
      rw [ByteArray.append_assoc, ← envelopePrefix_size k₁ false key payload.size]
      exact extract_prefix _ _
    rw [h1]
    have hneq : envelopePrefix k₁ false key payload.size ≠
        envelopePrefix k₂ false key payload.size := by
      intro heq
      have hb : (envelopePrefix k₁ false key payload.size)[12]'(by rw [envelopePrefix_size]; decide) =
                (envelopePrefix k₂ false key payload.size)[12]'(by rw [envelopePrefix_size]; decide) := by
        simp [heq]
      rw [envelopePrefix_kind_byte, envelopePrefix_kind_byte] at hb
      exact hne (ArtifactKind.toUInt8_inj hb)
    have hbne : (envelopePrefix k₁ false key payload.size !=
        envelopePrefix k₂ false key payload.size) = true := bne_iff_ne.mpr hneq
    simp [hbne]

/-- **Key-substitution rejection theorem**: an entry wrapped under `key₁` is rejected under any
`key₂` with distinct serialized bytes (`key₁.toBytes ≠ key₂.toBytes`). -/
theorem unwrapEntry_wrong_key_bytes (kind : ArtifactKind) {key₁ key₂ : Digest64}
    (hne : key₁.toBytes ≠ key₂.toBytes) (payload : ByteArray) :
    unwrapEntry kind key₂ (wrapEntry kind key₁ payload) = none := by
  unfold unwrapEntry unwrapEntryKeyed wrapEntry
  have hsz : (wrapEntryKeyed none kind key₁ payload).size = 150 + payload.size :=
    wrapEntryKeyed_size none kind key₁ payload
  have hge : ¬ (wrapEntryKeyed none kind key₁ payload).size < envelopeHeaderSize := by
    unfold envelopeHeaderSize at *; omega
  simp only [hge, ↓reduceIte]
  have hlen : (wrapEntryKeyed none kind key₁ payload).size - envelopeHeaderSize = payload.size := by
    unfold envelopeHeaderSize at *; omega
  rw [hlen]
  by_cases h64 : payload.size ≥ UInt64.size
  · simp [h64]
  · simp only [h64, ↓reduceIte]
    have h1 : (wrapEntryKeyed none kind key₁ payload).extract 0 86 =
        envelopePrefix kind false key₁ payload.size := by
      unfold wrapEntryKeyed
      rw [ByteArray.append_assoc, ← envelopePrefix_size kind false key₁ payload.size]
      exact extract_prefix _ _
    rw [h1]
    have hneq : envelopePrefix kind false key₁ payload.size ≠
        envelopePrefix kind false key₂ payload.size := by
      intro heq
      have hex : (envelopePrefix kind false key₁ payload.size).extract 14 78 =
                 (envelopePrefix kind false key₂ payload.size).extract 14 78 := by
        rw [heq]
      have hkeyExt : ∀ (k : Digest64),
          (envelopePrefix kind false k payload.size).extract 14 78 = k.toBytes := by
        intro k
        unfold envelopePrefix
        have h14 : (envelopeHeader14 kind false).size = 14 := envelopeHeader14_size kind false
        have h78 : (envelopeHeader14 kind false).size + k.toBytes.size = 78 := by
          rw [h14, Digest64.toBytes_size]
        rw [← h78, ← h14]
        exact extract_append_mid (envelopeHeader14 kind false) k.toBytes
          (pushWord64 .empty (UInt64.ofNat payload.size))
      rw [hkeyExt key₁, hkeyExt key₂] at hex
      exact hne hex
    have hbne : (envelopePrefix kind false key₁ payload.size !=
        envelopePrefix kind false key₂ payload.size) = true := bne_iff_ne.mpr hneq
    simp [hbne]

end IxCC.Incremental.Codec
