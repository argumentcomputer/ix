import IxCCAiur.WitnessIO
import IxCCAiur.HeapOrdered

/-! # Direct slot reads into the program byte list

`StarkIO::read_byte_stream` returns a `Bytes::Stream` that a converter then copies into the
program's byte list, so every private byte is consed twice. For the plain layout (field bytes,
unboxed list) the functions below read a slot straight into the program's byte list, eight bytes
per row, with the same hint channels and byte range checks as `StarkIO::read_byte_stream`.

A slot is read in blocks of `2^16` bytes, the last block first, each block onto the list of the
blocks after it. One query per row nested `len / 8` deep would hold a register frame per row at
once; blocking bounds the nesting by `2^16` blocks plus `2^13` rows.

Soundness: whatever the hints answer, a successful read returns a `DataByteListRel` list of
checked bytes of length below `2^32`, ordered in the heap (`HeapOrdered`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.DirectByteRead

open Aiur
open Lower (Fn Expr qualified litE vE callE letE seqE assertion)

def readBytesName : String := "_aggregation_read_bytes"

def readSlotBytesName : String := "_aggregation_read_slot_bytes"

def readBlocksName : String := "_aggregation_read_blocks"

/-- `Cons(b, store tail)` in the program byte list. -/
def consE (d : WitnessIO.DataByteListDesc) (b tail : Expr) : Expr :=
  Aiur.Generic.Expr.construct d.enumName (some []) d.consCtor [b, .store tail]

def byteE (c : String) : Expr := callE "UInt8::to_field" [vE c]

/-- One byte from `idx` onto the rest of the read. -/
def readBytesArm1 (d : WitnessIO.DataByteListDesc) : Expr :=
  .letValue (.array [.bind "b"])
    (.hint (.array .field 1) (.tuple [vE "channel", vE "idx"]) "stark.io.read1") <|
  letE "c" (callE "UInt8::from_field" [vE "b"]) <|
  consE d (byteE "c")
    (callE readBytesName
      [vE "channel", Lower.addE (vE "idx") (litE 1), Lower.subE (vE "len") (litE 1), vE "tail"])

/-- Eight bytes from `idx` onto the rest of the read. -/
def readBytesArm8 (d : WitnessIO.DataByteListDesc) : Expr :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (.tuple [vE "channel", vE "idx"]) "stark.io.read8") <|
  .letValue (.tuple [.bind "c0", .bind "c1"]) (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  .letValue (.tuple [.bind "c2", .bind "c3"]) (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  .letValue (.tuple [.bind "c4", .bind "c5"]) (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  .letValue (.tuple [.bind "c6", .bind "c7"]) (callE "UInt8::from_fields" [vE "b6", vE "b7"]) <|
  letE "rest"
    (callE readBytesName
      [vE "channel", Lower.addE (vE "idx") (litE 8), Lower.subE (vE "len") (litE 8), vE "tail"]) <|
  consE d (byteE "c0") <| consE d (byteE "c1") <| consE d (byteE "c2") <| consE d (byteE "c3") <|
  consE d (byteE "c4") <| consE d (byteE "c5") <| consE d (byteE "c6") <| consE d (byteE "c7") (vE "rest")

/-- `len` bytes from `idx` onto `tail`: one byte per row below eight, else eight per row. -/
def readBytesBody (d : WitnessIO.DataByteListDesc) : Expr :=
  Lower.matchE (vE "len")
    [(.literal 0, vE "tail"),
     (.literal 1, readBytesArm1 d), (.literal 2, readBytesArm1 d), (.literal 3, readBytesArm1 d),
     (.literal 4, readBytesArm1 d), (.literal 5, readBytesArm1 d), (.literal 6, readBytesArm1 d),
     (.literal 7, readBytesArm1 d), (.wildcard, readBytesArm8 d)]

def readBytesFn (d : WitnessIO.DataByteListDesc) : Fn :=
  { name := readBytesName
    params := [("channel", .field), ("idx", .field), ("len", .field), ("tail", .named d.enumName [])]
    result := .named d.enumName []
    isInline := false
    body := readBytesBody d }

/-- `hi` full blocks of `2^16` bytes from `idx`, then `lo` bytes. -/
def readBlocksBody (d : WitnessIO.DataByteListDesc) : Expr :=
  let nil := Aiur.Generic.Expr.construct d.enumName (some []) d.nilCtor []
  Lower.matchE (vE "hi")
    [(.literal 0, callE readBytesName [vE "channel", vE "idx", vE "lo", nil]),
     (.wildcard,
      letE "rest"
        (callE readBlocksName
          [vE "channel", Lower.addE (vE "idx") (litE 65536), Lower.subE (vE "hi") (litE 1), vE "lo"]) <|
      callE readBytesName [vE "channel", vE "idx", litE 65536, vE "rest"])]

def readBlocksFn (d : WitnessIO.DataByteListDesc) : Fn :=
  { name := readBlocksName
    params := [("channel", .field), ("idx", .field), ("hi", .field), ("lo", .field)]
    result := .named d.enumName []
    isInline := false
    body := readBlocksBody d }

/-- The slot length is split into two checked 16-bit halves, which must recompose to the
length the slot reports. -/
def readSlotBytesBody : Expr :=
  .letValue (.tuple [.bind "offset", .bind "length"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "channel", vE "key"]) "stark.io.info") <|
  .letValue (.array [.bind "l0", .bind "l1", .bind "l2", .bind "l3",
                     .wildcard, .wildcard, .wildcard, .wildcard])
    (.hint (.array .field 8) (vE "length") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "l0", vE "l1"]) <|
  seqE (callE "UInt8::from_fields" [vE "l2", vE "l3"]) <|
  letE "lo" (Lower.addE (vE "l0") (.binary .mul (litE 256) (vE "l1"))) <|
  letE "hi" (Lower.addE (vE "l2") (.binary .mul (litE 256) (vE "l3"))) <|
  seqE (.builtin (.assertEq (assertion "aggregation slot length u32 range check"))
    [Lower.addE (vE "lo") (.binary .mul (litE 65536) (vE "hi")), vE "length"]) <|
  callE readBlocksName [vE "channel", vE "offset", vE "hi", vE "lo"]

def readSlotBytes (d : WitnessIO.DataByteListDesc) : Fn :=
  { name := readSlotBytesName
    params := [("channel", .field), ("key", .field)]
    result := .named d.enumName []
    body := readSlotBytesBody }

/-! ## Soundness -/

section Soundness

open Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.AiurBackend.Lower (qualifyName qualifyExprF isPlainExpr)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv evalExprN_literal_inv
   evalExprN_var_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_call_inv evalExprN_store_inv evalExprN_binary_inv evalExprN_construct_inv)
open IxCC.AiurBackend.Blake3Spec (selectArm_nil_inv selectArm_cons_inv)
open IxCC.AiurBackend.WitnessIO (DataByteListDesc DataByteListRel IxVMIOWorld)
open IxCC.AiurBackend.HeapOrdered (HeapOrdered)

variable {F : Type} [Field F] [DecidableEq F]

/-- A program byte list over `bs` whose pointers are ordered in `h`. -/
def ByteListOrd (d : DataByteListDesc) (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  DataByteListRel (qualifyName d.enumName) d.nilCtor d.consCtor h bs v ∧ HeapOrdered h h.length v

omit [DecidableEq F] in
theorem ByteListOrd.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h')
    {bs : List UInt8} {v : SourceValue F} (hv : ByteListOrd d h bs v) : ByteListOrd d h' bs v := by
  obtain ⟨s, rfl⟩ := ext
  exact ⟨hv.1.mono ⟨s, rfl⟩,
    HeapOrdered.HeapOrdered.le v (by simp)
      (HeapOrdered.HeapOrdered.mono ⟨s, rfl⟩ _ v hv.2)⟩

omit [DecidableEq F] in
theorem ByteListOrd.nil (d : DataByteListDesc) (h : Heap F) :
    ByteListOrd d h [] (.construct (qualifyName d.enumName) d.nilCtor []) := by
  refine ⟨.nil, ?_⟩
  unfold HeapOrdered
  simp

/-! ### Evaluation inversions -/

private theorem match_inv {world : World F} {d : Nat} {types : Types}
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

private theorem let_tuple2_inv {world : World F} {d : Nat} {types : Types}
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

private theorem let_array1_inv {world : World F} {d : Nat} {types : Types}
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

private theorem let_array8_inv {world : World F} {d : Nat} {types : Types}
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

private theorem call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 hm ∧
      EvalFnN world d' name [v0] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, hm, hlt, h0, hcal⟩

private theorem call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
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

private theorem call4_inv {world : World F} {d : Nat} {locals : Environment F Nat}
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

omit [Field F] in
private theorem selectArm_lit_inv {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} {c : F} {b : Aiur.Generic.Expr F}
    {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world types h v ((.literal c, b) :: rest) = .ok (some (bs, body))) :
    (v = .field c ∧ bs = [] ∧ body = b) ∨
      (v ≠ .field c ∧ selectArm world types h v rest = .ok (some (bs, body))) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hm, hrest⟩
  · cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      split at hm
      · rename_i hxc
        simp only [Except.ok.injEq, Option.some.injEq] at hm
        exact .inl ⟨by rw [hxc], hm.symm, rfl⟩
      · simp at hm
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
  · refine .inr ⟨?_, hrest⟩
    cases v with
    | field x =>
      simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      split at hm
      · simp at hm
      · rename_i hxc
        intro heq
        injection heq with heq
        exact hxc heq.symm
    | tuple _ | ptr _ _ | construct _ _ _ => simp

omit [Field F] in
private theorem selectArm_wild_inv {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} {b : Aiur.Generic.Expr F}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm world types h v [(.wildcard, b)] = .ok (some (bs, body))) :
    bs = [] ∧ body = b := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · exact False.elim (selectArm_nil_inv hrest)

private theorem sub_var_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {x : F} {k : Nat} {h h' : Heap F} {r : SourceValue F}
    (hv : locals.find? (·.1 == name) = some (name, .field x))
    (ev : EvalExprN world d [] locals (.binary .sub (.var name) (.literal (k : F))) h r h') :
    r = .field (x - (k : F)) := by
  obtain ⟨vx, vy, _, ex, ey, hop⟩ := evalExprN_binary_inv ev
  obtain ⟨hx, rfl⟩ := evalExprN_var_inv ex
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ey
  rw [hv] at hx
  injection hx with hxeq
  injection hxeq with _ hvx
  subst hvx
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact hop.symm

/-! ### One cons cell -/

/-- `Cons(UInt8::to_field(c), store tail)` for a checked byte `c` conses that byte onto the list
`tail` evaluates to, and keeps the result ordered. -/
private theorem cons_sound {world : World F} (io : IxVMIOWorld world) {d : DataByteListDesc}
    {depth : Nat} {locals : Environment F Nat} {c : String} {a : Nat} (ha : a < 256)
    (hc : locals.find? (·.1 == c) = some (c, .field (a : F)))
    {eTail : Aiur.Generic.Expr F} {R R' : List UInt8 → Prop}
    (hR : ∀ tb, R tb → R' (UInt8.ofNat a :: tb)) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals
      (.construct (qualifyName d.enumName) (some []) d.consCtor
        [.call "UInt8::to_field" (some []) [.var c], .store eTail]) h r h')
    (hTail : ∀ vt ht, EvalExprN world depth [] locals eTail h vt ht →
      Heap.Extends h ht ∧ ∃ tb, ByteListOrd d ht tb vt ∧ R tb) :
    Heap.Extends h h' ∧ ∃ tb, ByteListOrd d h' tb r ∧ R' tb := by
  obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv ev
  cases hargs with | cons evB t1 =>
  cases t1 with | cons evSt t2 =>
  cases t2
  obtain ⟨_, varg, hm0, _, evVar, evFn⟩ := call1_inv evB
  obtain ⟨hl, rfl⟩ := evalExprN_var_inv evVar
  rw [hc] at hl
  injection hl with hl
  injection hl with _ hl
  subst hl
  obtain ⟨rfl, rfl⟩ := io.u8_to_field _ _ _ _ evFn.toEvalFn
  obtain ⟨vt, hm, evTail, rfl, rfl⟩ := evalExprN_store_inv evSt
  obtain ⟨ext, tb, ⟨hrel, hord⟩, hRtb⟩ := hTail vt hm evTail
  have hty : vt.type = .enum (qualifyName d.enumName) := by
    cases hrel <;> simp
  have hbyte : (((UInt8.ofNat a).toNat : Nat) : F) = (a : F) := by
    rw [Blake3Spec.toNat_ofNat_lt ha]
  refine ⟨ext.trans (Heap.Extends.snoc _ _), UInt8.ofNat a :: tb, ⟨?_, ?_⟩, hR tb hRtb⟩
  · rw [hty, ← hbyte]
    exact .cons (by simp) (hrel.mono (Heap.Extends.snoc _ _))
  · unfold HeapOrdered
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact HeapOrdered.HeapOrdered.field _ _
    · exact HeapOrdered.HeapOrdered.ptr_snoc _ hord (by simp)

/-! ### `_aggregation_read_bytes` -/

/-- A read of field length `n < 2^57` delivers exactly `n` bytes. -/
def LenOk (len : SourceValue F) (bs : List UInt8) : Prop :=
  ∀ n : Nat, n < 2 ^ 57 → len = .field (n : F) → bs.length = n

/-- The postcondition of `_aggregation_read_bytes` onto a tail list over `tailBs`. -/
def ReadOk (d : DataByteListDesc) (h h' : Heap F) (len : SourceValue F) (tailBs : List UInt8)
    (r : SourceValue F) : Prop :=
  Heap.Extends h h' ∧ ∃ bs, ByteListOrd d h' (bs ++ tailBs) r ∧ LenOk len bs

private def ReadBytesIH (world : World F) (d : DataByteListDesc) (depth : Nat) : Prop :=
  ∀ d' < depth, ∀ (ch idx len tail : SourceValue F) (h : Heap F) (r : SourceValue F) (h' : Heap F)
    (tailBs : List UInt8),
    ByteListOrd d h tailBs tail →
    EvalFnN world d' (qualified readBytesName) [ch, idx, len, tail] h r h' →
    ReadOk d h h' len tailBs r

private theorem qn_readBytes : qualifyName readBytesName = qualified readBytesName := by decide
private theorem qn_from_field : qualifyName "UInt8::from_field" = "UInt8::from_field" := by decide
private theorem qn_from_fields : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := by decide
private theorem qn_to_field : qualifyName "UInt8::to_field" = "UInt8::to_field" := by decide

/-- The recursive call of either arm reads onto the caller's `tail`. -/
private theorem recCall_sound {world : World F} {d : DataByteListDesc} {depth : Nat}
    (ih : ReadBytesIH world d depth) {locals : Environment F Nat}
    {tail : SourceValue F} {tailBs : List UInt8} {h0 h : Heap F}
    (htail : ByteListOrd d h0 tailBs tail) (ext0 : Heap.Extends h0 h)
    (hTailVar : locals.find? (·.1 == "tail") = some ("tail", tail))
    {e0 e1 e2 : Aiur.Generic.Expr F} {vt : SourceValue F} {ht : Heap F}
    (ev : EvalExprN world depth [] locals
      (.call (qualified readBytesName) (some []) [e0, e1, e2, .var "tail"]) h vt ht) :
    ∃ v2 h2 h3, EvalExprN world depth [] locals e2 h2 v2 h3 ∧
      Heap.Extends h ht ∧ ∃ rest, ByteListOrd d ht (rest ++ tailBs) vt ∧ LenOk v2 rest := by
  obtain ⟨d', v0, v1, v2, v3, h1, h2, h3, hm, hlt, ev0, ev1, ev2, ev3, evRec⟩ := call4_inv ev
  obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev3
  rw [hTailVar] at hl
  injection hl with hl
  injection hl with _ hl
  subst hl
  have ext := ev0.heap_extends.trans (ev1.heap_extends.trans ev2.heap_extends)
  obtain ⟨ext', rest, hord, hlen⟩ :=
    ih d' hlt v0 v1 v2 tail _ vt ht tailBs (htail.mono (ext0.trans ext)) evRec
  exact ⟨v2, _, _, ev2, ext.trans ext', rest, hord, hlen⟩

private theorem arm1_sound {world : World F} (io : IxVMIOWorld world) {d : DataByteListDesc}
    {depth : Nat} (ih : ReadBytesIH world d depth)
    {ch idx len tail : SourceValue F} {tailBs : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (htail : ByteListOrd d h tailBs tail)
    (ev : EvalExprN world depth [] [("channel", ch), ("idx", idx), ("len", len), ("tail", tail)]
      ((Lower.qualifyExpr (readBytesArm1 d)).map (Nat.cast : Nat → F)) h r h') :
    Heap.Extends h h' ∧ ∃ bs, ByteListOrd d h' (bs ++ tailBs) r ∧
      ∀ x : F, len = .field x →
        ∃ rest : List UInt8, bs.length = 1 + rest.length ∧ LenOk (.field (x - 1)) rest := by
  simp only [readBytesArm1, consE, byteE, Lower.letE, Lower.callE, Lower.vE, Lower.litE,
    Lower.addE, Lower.subE, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
    Generic.Pattern.map, List.map, Option.map_some,
    qn_readBytes, qn_from_field, qn_to_field] at ev
  obtain ⟨vb, h1, evHint, ev2⟩ := let_array1_inv ev
  have ext1 : Heap.Extends h h1 := evHint.heap_extends
  obtain ⟨vc, h2, evFF, evCons⟩ := evalExprN_let_bind_inv ev2
  obtain ⟨_, varg, hm, _, evVar, evFn⟩ := call1_inv evFF
  obtain ⟨hl, rfl⟩ := evalExprN_var_inv evVar
  simp at hl
  subst hl
  obtain ⟨rfl, rfl, a, ha, rfl⟩ := io.bytes.u8_from_field _ _ _ _ evFn.toEvalFn
  obtain ⟨ext, tb, hord, bs, rfl, hlen⟩ :=
    cons_sound (d := d) io ha (by simp)
      (R := fun tb => ∃ rest, tb = rest ++ tailBs ∧
        ∀ x : F, len = .field x → LenOk (.field (x - 1)) rest)
      (R' := fun tb => ∃ bs, tb = bs ++ tailBs ∧
        ∀ x : F, len = .field x →
          ∃ rest : List UInt8, bs.length = 1 + rest.length ∧ LenOk (.field (x - 1)) rest)
      (fun tb ⟨rest, htb, hrest⟩ => ⟨UInt8.ofNat a :: rest, by simp [htb],
        fun x hx => ⟨rest, by simp [Nat.add_comm], hrest x hx⟩⟩)
      evCons
      (fun vt ht evRec => by
        obtain ⟨v2, _, _, ev2, ext, rest, hord, hlen⟩ :=
          recCall_sound ih htail ext1 (by simp) evRec
        refine ⟨ext, rest ++ tailBs, hord, rest, rfl, fun x hx => ?_⟩
        subst hx
        have hv2 := sub_var_inv (x := x) (k := 1) (by simp) ev2
        rw [hv2, Nat.cast_one] at hlen
        exact hlen)
  exact ⟨ext1.trans ext, bs, hord, hlen⟩

/-- `pre ++ tail` with `pre` of length `k`. -/
private def PreOk (k : Nat) (tail tb : List UInt8) : Prop :=
  ∃ pre : List UInt8, pre.length = k ∧ tb = pre ++ tail

private theorem PreOk.step {k : Nat} {tail tb : List UInt8} (b : UInt8) (h : PreOk k tail tb) :
    PreOk (k + 1) tail (b :: tb) := by
  obtain ⟨pre, hl, rfl⟩ := h
  exact ⟨b :: pre, by simp [hl], rfl⟩

private theorem fromFields_inv {world : World F} (io : IxVMIOWorld world) {depth : Nat}
    {locals : Environment F Nat} {x y : String} {vx vy : SourceValue F} {h h' : Heap F}
    (ev : EvalExprN world depth [] locals
      (.call "UInt8::from_fields" (some []) [.var x, .var y]) h (.tuple [vx, vy]) h') :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ vx = .field (a : F) ∧ vy = .field (b : F) := by
  obtain ⟨_, v0, v1, _, _, _, e0, e1, hcal⟩ := call2_inv ev
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨_, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨ht, rfl, a, b, ha, hb, rfl, rfl⟩ := io.bytes.u8_from_fields _ _ _ _ _ hcal.toEvalFn
  injection ht with ht
  injection ht with h0 ht
  injection ht with h1 _
  exact ⟨rfl, a, b, ha, hb, h0, h1⟩

private theorem arm8_sound {world : World F} (io : IxVMIOWorld world) {d : DataByteListDesc}
    {depth : Nat} (ih : ReadBytesIH world d depth)
    {ch idx len tail : SourceValue F} {tailBs : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (htail : ByteListOrd d h tailBs tail)
    (ev : EvalExprN world depth [] [("channel", ch), ("idx", idx), ("len", len), ("tail", tail)]
      ((Lower.qualifyExpr (readBytesArm8 d)).map (Nat.cast : Nat → F)) h r h') :
    Heap.Extends h h' ∧ ∃ bs, ByteListOrd d h' (bs ++ tailBs) r ∧
      ∀ x : F, len = .field x →
        ∃ rest : List UInt8, bs.length = 8 + rest.length ∧ LenOk (.field (x - 8)) rest := by
  simp only [readBytesArm8, consE, byteE, Lower.letE, Lower.callE, Lower.vE, Lower.litE,
    Lower.addE, Lower.subE, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
    Generic.Pattern.map, List.map, Option.map_some,
    qn_readBytes, qn_from_fields, qn_to_field] at ev
  obtain ⟨_, _, _, _, _, _, _, _, h1, evHint, ev01⟩ := let_array8_inv ev
  have ext1 : Heap.Extends h h1 := evHint.heap_extends
  obtain ⟨_, _, _, eF01, ev23⟩ := let_tuple2_inv ev01
  obtain ⟨rfl, a0, a1, ha0, ha1, rfl, rfl⟩ := fromFields_inv io eF01
  obtain ⟨_, _, _, eF23, ev45⟩ := let_tuple2_inv ev23
  obtain ⟨rfl, a2, a3, ha2, ha3, rfl, rfl⟩ := fromFields_inv io eF23
  obtain ⟨_, _, _, eF45, ev67⟩ := let_tuple2_inv ev45
  obtain ⟨rfl, a4, a5, ha4, ha5, rfl, rfl⟩ := fromFields_inv io eF45
  obtain ⟨_, _, _, eF67, evRestLet⟩ := let_tuple2_inv ev67
  obtain ⟨rfl, a6, a7, ha6, ha7, rfl, rfl⟩ := fromFields_inv io eF67
  obtain ⟨vRest, h6, evRecCall, evCons0⟩ := evalExprN_let_bind_inv evRestLet
  obtain ⟨v2, _, _, ev2, extR, restBs, hordR, hlenR⟩ :=
    recCall_sound ih htail ext1 (by simp) evRecCall
  obtain ⟨ext, tb, hord, pre, hpre, rfl⟩ :=
    cons_sound (d := d) io ha0 (by simp) (R := PreOk 7 (restBs ++ tailBs))
      (R' := PreOk 8 (restBs ++ tailBs)) (fun _ hp => PreOk.step _ hp) evCons0 fun _ _ e1 =>
    cons_sound (d := d) io ha1 (by simp) (R := PreOk 6 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e1 fun _ _ e2 =>
    cons_sound (d := d) io ha2 (by simp) (R := PreOk 5 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e2 fun _ _ e3 =>
    cons_sound (d := d) io ha3 (by simp) (R := PreOk 4 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e3 fun _ _ e4 =>
    cons_sound (d := d) io ha4 (by simp) (R := PreOk 3 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e4 fun _ _ e5 =>
    cons_sound (d := d) io ha5 (by simp) (R := PreOk 2 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e5 fun _ _ e6 =>
    cons_sound (d := d) io ha6 (by simp) (R := PreOk 1 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e6 fun _ _ e7 =>
    cons_sound (d := d) io ha7 (by simp) (R := PreOk 0 (restBs ++ tailBs))
      (fun _ hp => PreOk.step _ hp) e7 fun _ _ eR => by
        obtain ⟨hl, rfl⟩ := evalExprN_var_inv eR
        simp at hl
        subst hl
        exact ⟨Heap.Extends.refl _, _, hordR, [], rfl, rfl⟩
  refine ⟨ext1.trans (extR.trans ext), pre ++ restBs, by simpa using hord, fun x hx => ?_⟩
  refine ⟨restBs, by simp [hpre], ?_⟩
  subst hx
  have hv2 := sub_var_inv (x := x) (k := 8) (by simp) ev2
  rw [hv2, Nat.cast_ofNat] at hlenR
  exact hlenR

omit [DecidableEq F] in
private theorem lit_len {field : FieldCompatible F} {len : SourceValue F} {k : Nat}
    (hk : k < 2 ^ 57) (hx : len = .field (k : F)) :
    ∀ n : Nat, n < 2 ^ 57 → len = .field (n : F) → n = k := by
  intro n hn hnx
  rw [hx] at hnx
  injection hnx with hnx
  exact field hn hk hnx.symm

/-- `_aggregation_read_bytes` onto an ordered list: whatever the hints answer, the result is the
ordered list of some checked bytes followed by the tail, of exactly `len` bytes. -/
theorem readBytes_sound_N {world : World F} (field : FieldCompatible F) (io : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hFn : WorldHasFn world (qualified readBytesName) ["channel", "idx", "len", "tail"]
      (qualifyExprF F (readBytesBody d))) :
    ∀ (depth : Nat) (ch idx len tail : SourceValue F) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (tailBs : List UInt8),
      ByteListOrd d h tailBs tail →
      EvalFnN world depth (qualified readBytesName) [ch, idx, len, tail] h r h' →
      ReadOk d h h' len tailBs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
  intro ch idx len tail h r h' tailBs htail ev
  have hplain : isPlainExpr (qualifyExprF F (readBytesBody d)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]; rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
  simp only [readBytesBody, Lower.matchE, Lower.vE, qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map,
    List.zip_cons_cons, List.zip_nil_right] at body
  obtain ⟨vlen, hm, bs, body', evLen, hsel, evArm⟩ := match_inv body
  obtain ⟨hl, hhm⟩ := evalExprN_var_inv evLen
  subst hm
  simp at hl
  subst hl
  have handle1 {k : Nat} (hk1 : 1 ≤ k) (hk8 : k < 8) (hx : len = .field (k : F))
      (evA : EvalExprN world depth [] (bs ++ [("channel", ch), ("idx", idx), ("len", len), ("tail", tail)])
        body' h r h') (hbs : bs = []) (hbody : body' =
          (Lower.qualifyExpr (readBytesArm1 d)).map (Nat.cast : Nat → F)) :
      ReadOk d h h' len tailBs r := by
    subst hbs hbody
    obtain ⟨ext, out, hord, hout⟩ := arm1_sound io ih htail evA
    refine ⟨ext, out, hord, fun n hn hnx => ?_⟩
    have hnk := lit_len (field := field) (k := k) (by omega) hx n hn hnx
    subst hnk
    obtain ⟨rest, hlen, hrest⟩ := hout _ hx
    have hsub : (n : F) - 1 = ((n - 1 : Nat) : F) := by rw [Nat.cast_sub hk1, Nat.cast_one]
    have := hrest (n - 1) (by omega) (by rw [hsub])
    omega
  rcases selectArm_lit_inv hsel with ⟨hx0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
  · obtain ⟨hl, rfl⟩ := evalExprN_var_inv evArm
    simp at hl
    subst hl
    refine ⟨Heap.Extends.refl _, [], by simpa using htail, fun n hn hnx => ?_⟩
    have := lit_len (field := field) (k := 0) (by decide) hx0 n hn hnx
    simp [this]
  rcases selectArm_lit_inv hsel1 with ⟨hx, hb, hbody⟩ | ⟨hne1, hsel2⟩
  · exact handle1 (k := 1) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel2 with ⟨hx, hb, hbody⟩ | ⟨hne2, hsel3⟩
  · exact handle1 (k := 2) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel3 with ⟨hx, hb, hbody⟩ | ⟨hne3, hsel4⟩
  · exact handle1 (k := 3) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel4 with ⟨hx, hb, hbody⟩ | ⟨hne4, hsel5⟩
  · exact handle1 (k := 4) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel5 with ⟨hx, hb, hbody⟩ | ⟨hne5, hsel6⟩
  · exact handle1 (k := 5) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel6 with ⟨hx, hb, hbody⟩ | ⟨hne6, hsel7⟩
  · exact handle1 (k := 6) (by decide) (by decide) hx evArm hb hbody
  rcases selectArm_lit_inv hsel7 with ⟨hx, hb, hbody⟩ | ⟨hne7, hselW⟩
  · exact handle1 (k := 7) (by decide) (by decide) hx evArm hb hbody
  obtain ⟨rfl, rfl⟩ := selectArm_wild_inv hselW
  obtain ⟨ext, out, hord, hout⟩ := arm8_sound io ih htail (by simpa using evArm)
  refine ⟨ext, out, hord, fun n hn hnx => ?_⟩
  obtain ⟨rest, hlen, hrest⟩ := hout _ hnx
  have hge8 : 8 ≤ n := by
    by_contra hlt8
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne0 hnx
    · exact hne1 hnx
    · exact hne2 hnx
    · exact hne3 hnx
    · exact hne4 hnx
    · exact hne5 hnx
    · exact hne6 hnx
    · exact hne7 hnx
  have hsub : (n : F) - 8 = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hge8, Nat.cast_ofNat]
  have := hrest (n - 8) (by omega) (by rw [hsub])
  omega

/-! ### `_aggregation_read_blocks` and `_aggregation_read_slot_bytes` -/

private theorem qn_readBlocks : qualifyName readBlocksName = qualified readBlocksName := by decide

/-- `hi = m` blocks of `2^16` bytes then `lo = n` bytes: an ordered list of exactly
`n + 2^16 m` checked bytes. -/
theorem readBlocks_sound_N {world : World F} (field : FieldCompatible F) (io : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hBytes : WorldHasFn world (qualified readBytesName) ["channel", "idx", "len", "tail"]
      (qualifyExprF F (readBytesBody d)))
    (hBlocks : WorldHasFn world (qualified readBlocksName) ["channel", "idx", "hi", "lo"]
      (qualifyExprF F (readBlocksBody d))) :
    ∀ (depth : Nat) (ch idx : SourceValue F) (m n : Nat) (h : Heap F) (r : SourceValue F)
      (h' : Heap F), m < 2 ^ 16 → n < 2 ^ 16 →
      EvalFnN world depth (qualified readBlocksName) [ch, idx, .field (m : F), .field (n : F)] h r h' →
      Heap.Extends h h' ∧ ∃ bs, ByteListOrd d h' bs r ∧ bs.length = n + 65536 * m := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
  intro ch idx m n h r h' hm16 hn16 ev
  have hext := ev.heap_extends
  have hplain : isPlainExpr (qualifyExprF F (readBlocksBody d)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]; rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hBlocks hplain ev
  simp only [readBlocksBody, Lower.matchE, Lower.vE, Lower.letE, Lower.callE, Lower.litE,
    Lower.addE, Lower.subE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
    Generic.Pattern.map, List.map, Option.map_some, List.zip_cons_cons, List.zip_nil_right,
    qn_readBytes, qn_readBlocks] at body
  obtain ⟨vhi, hm, bs, body', evHi, hsel, evArm⟩ := match_inv body
  obtain ⟨hl, hhm⟩ := evalExprN_var_inv evHi
  subst hm
  simp at hl
  subst hl
  rcases selectArm_lit_inv hsel with ⟨hx0, rfl, rfl⟩ | ⟨hne0, hselW⟩
  · have hm0 : m = 0 := lit_len (field := field) (k := 0) (by decide) hx0 m (by omega) rfl
    subst hm0
    obtain ⟨d', v0, v1, v2, v3, _, _, _, _, hlt, _, _, e2, e3, evRead⟩ := call4_inv evArm
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2
    simp at hl2
    subst hl2
    obtain ⟨vs, hargs, rfl⟩ := evalExprN_construct_inv e3
    cases hargs
    obtain ⟨_, out, hord, hlen⟩ := readBytes_sound_N field io hBytes d' _ _ _ _ _ _ _ []
      (ByteListOrd.nil d _) evRead
    refine ⟨hext, out, by simpa using hord, ?_⟩
    simp [hlen n (by omega) rfl]
  obtain ⟨rfl, rfl⟩ := selectArm_wild_inv hselW
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (by simp) hne0
    · exact hpos
  obtain ⟨vRest, h1, evRB, evCall⟩ := evalExprN_let_bind_inv evArm
  obtain ⟨dB, u0, u1, u2, u3, _, _, _, _, hltB, _, _, f2, f3, evBlocks⟩ := call4_inv evRB
  have hu2 := sub_var_inv (x := (m : F)) (k := 1) (by simp) f2
  have hsub : (m : F) - ((1 : Nat) : F) = ((m - 1 : Nat) : F) := by
    rw [Nat.cast_sub hm1]
  rw [hsub] at hu2
  subst hu2
  obtain ⟨hl3, _⟩ := evalExprN_var_inv f3
  simp at hl3
  subst hl3
  obtain ⟨_, restBs, hordR, hlenR⟩ :=
    ih dB hltB u0 u1 (m - 1) n _ vRest h1 (by omega) hn16 evBlocks
  obtain ⟨dR, w0, w1, w2, w3, _, _, _, _, hltR, g0, g1, g2, g3, evRead⟩ := call4_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv g2
  obtain ⟨hl4, rfl⟩ := evalExprN_var_inv g3
  simp at hl4
  subst hl4
  have extA := g0.heap_extends.trans g1.heap_extends
  obtain ⟨_, out, hord, hlen⟩ := readBytes_sound_N field io hBytes dR _ _ _ _ _ _ _ restBs
    (hordR.mono extA) evRead
  refine ⟨hext, out ++ restBs, hord, ?_⟩
  have := hlen 65536 (by decide) rfl
  simp only [List.length_append, this, hlenR]
  omega

private theorem let_array4w_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 x3 : String}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3,
                          .wildcard, .wildcard, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm, Heap.Extends h hm ∧
      EvalExprN world d types ([(x0, v0), (x1, v1), (x2, v2), (x3, v3)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv.heap_extends, by simpa using hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem fromFields_var_inv {world : World F} (io : IxVMIOWorld world) {depth : Nat}
    {locals : Environment F Nat} {x y : String} {vx vy v : SourceValue F} {h h' : Heap F}
    (hx : locals.find? (·.1 == x) = some (x, vx)) (hy : locals.find? (·.1 == y) = some (y, vy))
    (ev : EvalExprN world depth [] locals
      (.call "UInt8::from_fields" (some []) [.var x, .var y]) h v h') :
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ vx = .field (a : F) ∧ vy = .field (b : F) := by
  obtain ⟨_, v0, v1, _, _, _, e0, e1, hcal⟩ := call2_inv ev
  obtain ⟨h0, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨h1, rfl⟩ := evalExprN_var_inv e1
  rw [hx] at h0
  rw [hy] at h1
  injection h0 with h0
  injection h0 with _ h0
  injection h1 with h1
  injection h1 with _ h1
  subst h0 h1
  obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := io.bytes.u8_from_fields _ _ _ _ _ hcal.toEvalFn
  exact ⟨rfl, a, b, ha, hb, rfl, rfl⟩

private theorem addMul_inv {world : World F} {depth : Nat} {locals : Environment F Nat}
    {x y : String} {a b : Nat} {h h' : Heap F} {r : SourceValue F}
    (hx : locals.find? (·.1 == x) = some (x, .field (a : F)))
    (hy : locals.find? (·.1 == y) = some (y, .field (b : F)))
    (ev : EvalExprN world depth [] locals
      (.binary .add (.var x) (.binary .mul (.literal ((256 : Nat) : F)) (.var y))) h r h') :
    r = .field ((a + 256 * b : Nat) : F) := by
  obtain ⟨_, _, _, ex, ey, hop⟩ := evalExprN_binary_inv ev
  obtain ⟨hlx, rfl⟩ := evalExprN_var_inv ex
  obtain ⟨_, _, _, el, ev', hop'⟩ := evalExprN_binary_inv ey
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv el
  obtain ⟨hly, rfl⟩ := evalExprN_var_inv ev'
  rw [hx] at hlx
  rw [hy] at hly
  injection hlx with hlx
  injection hlx with _ hlx
  injection hly with hly
  injection hly with _ hly
  subst hlx hly
  simp only [evalBinOp, Except.ok.injEq] at hop'
  subst hop'
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop]
  push_cast
  ring_nf

private theorem qn_readSlotBytes :
    qualifyName readSlotBytesName = qualified readSlotBytesName := by decide

/-- **Soundness of the direct slot read.** Whatever the slot metadata and byte hints answer, a
successful `_aggregation_read_slot_bytes` returns the ordered program byte list of some checked
bytes, fewer than `2^32` of them. -/
theorem readSlotBytes_sound {world : World F} (field : FieldCompatible F) (io : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hBytes : WorldHasFn world (qualified readBytesName) ["channel", "idx", "len", "tail"]
      (qualifyExprF F (readBytesBody d)))
    (hBlocks : WorldHasFn world (qualified readBlocksName) ["channel", "idx", "hi", "lo"]
      (qualifyExprF F (readBlocksBody d)))
    (hSlot : WorldHasFn world (qualified readSlotBytesName) ["channel", "key"]
      (qualifyExprF F readSlotBytesBody))
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified readSlotBytesName) [ch, key] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8,
      DataByteListRel (qualifyName d.enumName) d.nilCtor d.consCtor h' bs r ∧
      HeapOrdered h' h'.length r ∧ bs.length < 2 ^ 32 := by
  obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  have hplain : isPlainExpr (qualifyExprF F readSlotBytesBody) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]; rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hSlot hplain evN
  simp only [readSlotBytesBody, Lower.seqE, Lower.vE, Lower.letE, Lower.callE, Lower.litE,
    Lower.addE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map,
    Generic.Pattern.map, List.map, Option.map_some, List.zip_cons_cons, List.zip_nil_right,
    qn_readBlocks, qn_from_fields] at body
  obtain ⟨voff, vlen, _, _, ev1⟩ := let_tuple2_inv body
  obtain ⟨l0, l1, l2, l3, _, _, ev2⟩ := let_array4w_inv ev1
  obtain ⟨_, _, eF01, ev3⟩ := evalExprN_let_wildcard_inv ev2
  obtain ⟨_, a0, a1, ha0, ha1, rfl, rfl⟩ := fromFields_var_inv io (vx := l0) (vy := l1) (by simp) (by simp) eF01
  obtain ⟨_, _, eF23, ev4⟩ := evalExprN_let_wildcard_inv ev3
  obtain ⟨_, a2, a3, ha2, ha3, rfl, rfl⟩ := fromFields_var_inv io (vx := l2) (vy := l3) (by simp) (by simp) eF23
  obtain ⟨vlo, _, eLo, ev5⟩ := evalExprN_let_bind_inv ev4
  have hlo := addMul_inv (a := a0) (b := a1) (by simp) (by simp) eLo
  subst hlo
  obtain ⟨vhi, _, eHi, ev6⟩ := evalExprN_let_bind_inv ev5
  have hhi := addMul_inv (a := a2) (b := a3) (by simp) (by simp) eHi
  subst hhi
  obtain ⟨_, _, _, ev7⟩ := evalExprN_let_wildcard_inv ev6
  obtain ⟨dB, u0, u1, u2, u3, _, _, _, _, _, _, _, e2, e3, evBlocks⟩ := call4_inv ev7
  obtain ⟨hl2, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨hl3, rfl⟩ := evalExprN_var_inv e3
  simp at hl2 hl3
  subst hl2 hl3
  obtain ⟨_, bs, ⟨hrel, hord⟩, hlen⟩ := readBlocks_sound_N field io hBytes hBlocks dB u0 u1
    (a2 + 256 * a3) (a0 + 256 * a1) _ r h' (by omega) (by omega) (by push_cast; exact evBlocks)
  exact ⟨evN.heap_extends, bs, hrel, hord, by omega⟩

omit [Field F] [DecidableEq F] in
private theorem head_qualified (nm : String) : (qualified nm).toList.head? ≠ some '$' := by
  simp [qualified, Lower.moduleName, String.toList_append]

/-- `readSlotBytes_sound` for a source whose world check covers the three readers. -/
theorem readSlotBytes_sound_of_check {s : Generic.Source F} (field : FieldCompatible F)
    (io : IxVMIOWorld s.world) {d : DataByteListDesc}
    (checkedBytes : World.checkFunction s (readBytesFn d) = true)
    (checkedBlocks : World.checkFunction s (readBlocksFn d) = true)
    (checkedSlot : World.checkFunction s (readSlotBytes d) = true)
    {ch key r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified readSlotBytesName) [ch, key] h r h') :
    Heap.Extends h h' ∧ ∃ bs : List UInt8,
      DataByteListRel (qualifyName d.enumName) d.nilCtor d.consCtor h' bs r ∧
      HeapOrdered h' h'.length r ∧ bs.length < 2 ^ 32 :=
  readSlotBytes_sound field io
    (World.worldHasFn_of_check s (head_qualified _) checkedBytes)
    (World.worldHasFn_of_check s (head_qualified _) checkedBlocks)
    (World.worldHasFn_of_check s (head_qualified _) checkedSlot) ev

/-! ### Spine ordering -/

omit [DecidableEq F] in
/-- An address-ordered program byte list is spine-ordered (`HeapOrdered.SpineOrd`), the ordering
the recursive entry carries for its byte arguments. -/
theorem spineOrd_of_byteListOrd {en nilC consC : String} {h : Heap F} :
    ∀ {bs : List UInt8} {v : SourceValue F} {b : Nat},
      DataByteListRel en nilC consC h bs v → HeapOrdered h b v → HeapOrdered.SpineOrd h b v
  | _, _, _, .nil, _ => .nil
  | _, _, b, .cons (addr := addr) (tailVal := tailVal) atAddr tail, hord => by
    unfold HeapOrdered at hord
    have hptr := hord (.ptr (.enum en) addr) (by simp)
    unfold HeapOrdered at hptr
    obtain ⟨lt, w, hw, hrec⟩ := hptr
    rw [atAddr] at hw
    cases hw
    exact .cons lt atAddr (spineOrd_of_byteListOrd tail hrec)

end Soundness

/-- info: 'IxCC.AiurBackend.DirectByteRead.readSlotBytes_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSlotBytes_sound_of_check

end IxCC.AiurBackend.DirectByteRead

