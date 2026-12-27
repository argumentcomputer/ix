import IxVM_A_Refinement.Ingress.B2M16
import IxVM_A_Refinement.Lib.WordHints
import IxVM_A.Obs.IxByteStream
import IxVM_A.Obs.IxVMCompat

/-! # Byte streams read from the host at source level

The bytes are hints (`ixvm.io.read`), each checked as a byte by `UInt8::from_field` or, two at
a time, `UInt8::from_fields`; nothing about their values is assumed. What the circuit fixes is
the shape: `IxByteStream::read_byte_stream(channel, idx, len)` builds a stream of exactly `len`
bytes (`read_byte_stream_spec`), and `IxByteStream::read_finite_byte_stream` range-checks `len`
below `2^32` first (`UInt32::less_than_fields(0, len)`, `lt_fields_zero_spec`), so it returns a
stream of `len < 2^32` bytes (`read_finite_byte_stream_spec`). `IxVMCompat::io_get_info` returns
an arbitrary hint and leaves the heap unchanged (`io_get_info_spec`).

Also re-exports the 64-byte `B2M16` digest-value helpers (`type_tuple_ix`,
`digestV64`, `proj_digestV64`, `digest64_eq_of_proj`) on `IxVM.Refinement.Obs.W`.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

namespace IxVM.Refinement.Ingress

open IxVM_A (F)
open IxVM.Refinement.Obs

/-! ## Shared 64-byte value and digest helpers on `Obs.W` -/

theorem type_tuple_ix (vs : List (SourceValue F)) :
    (Value.tuple vs).type = .tuple (vs.map Value.type) := by
  simp [Value.type]

abbrev digestV64 (d : Vector UInt8 64) : SourceValue F :=
  .tuple (IxVM.Refinement.addrCell64 d)

theorem proj_digestV64 (d : Vector UInt8 64) (i : Nat) (hi : i < 64) :
    projectValue (digestV64 d) i = .ok (bv64 d[i]) :=
  IxVM.Refinement.projectValue_addrCell64 d i hi

theorem digest64_eq_of_proj {d₁ d₂ : Vector UInt8 64} {v : SourceValue F}
    (hv : v = digestV64 d₁)
    (h : ∀ i, (hi : i < 64) → projectValue v i = .ok (bv64 d₂[i])) : d₂ = d₁ := by
  subst hv
  apply Vector.ext
  intro i hi
  exact (bv64_inj (ok_inj_ix ((proj_digestV64 d₁ i hi).symm.trans (h i hi)))).symm

/-- The cast of naturals below `3 * 2^32` into the field is injective. -/
theorem natCast_inj3 {a b : Nat} (ha : a < 3 * 4294967296) (hb : b < 3 * 4294967296)
    (h : (a : F) = (b : F)) : a = b :=
  Aiur.Library.U32.Goldilocks.compatible ha hb h

/-- **`UInt32::less_than_fields(0, x)`** range-checks `x` below `2^32` and tests `0 < x`. -/
theorem lt_fields_zero_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [.field 0, x] h r h' cs) :
    ∃ n : Nat, n < 4294967296 ∧ x = .field (n : F) ∧ r = .field (if 0 < n then 1 else 0) ∧
      h' = h := by
  obtain ⟨a, b, ha, hb, _, hlb, hr, hh⟩ := Lib.less_than_fields_spec ev
  injection ha with ha
  subst ha
  simp only [ZMod.val_zero] at hr
  refine ⟨b.val, hlb, ?_, hr, hh⟩
  rw [hb, ZMod.natCast_zmod_val]

/-! ## `IxByteStream::read_byte_stream` -/

theorem field_ne_of_ne {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (hab : a ≠ b)
    (h : (a : F) = (b : F)) : False :=
  hab (natCast_inj3 (by omega) (by omega) h)

theorem field_eq_lit {n : Nat} (hn : n < 4294967296) {k : Nat} (hk : k < 8) {x : F}
    (hx : x = (k : F)) (h : (.field (n : F) : SourceValue F) = .field x) : n = k := by
  subst hx
  exact natCast_inj3 (by omega) (by omega) (Value.field.inj h)

private theorem obsLetHintByte_ix {locals : Environment F Nat} {name : String}
    {keyExpr body : Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.letValue (.bind name) (.hint .field keyExpr "ixvm.io.read") body)
      h r h' cs)
    (hkey : ∀ v m c, ObsExpr W [] locals keyExpr h v m c → m = h) :
    ∃ (bv_raw : SourceValue F) (c' : List (Call F)),
      ObsExpr W [] ((name, bv_raw) :: locals) body h r h' c' := by
  obtain ⟨inp, m, bs, c1, c2, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨kv, val, dk, _, rfl⟩ := dv.hint_inv
  obtain rfl := hkey _ _ _ dk
  obtain rfl := matchPattern_bind_inv mt
  exact ⟨val.toValue, c2, db⟩

private theorem obsKeyVar_ix {locals : Environment F Nat} :
    ∀ v m c, ObsExpr W [] locals (.tuple [.var "channel", .var "idx"]) h v m c → m = h := by
  intro v m c d
  obtain ⟨_, a0, rfl⟩ := d.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := a0.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨_, rfl, rfl⟩ := d0.var_inv
  obtain ⟨_, rfl, rfl⟩ := d1.var_inv
  rfl

private theorem obsKeyAdd_ix {locals : Environment F Nat} {k : F} :
    ∀ v m c, ObsExpr W [] locals
      (.tuple [.var "channel", .binary .add (.var "idx") (.literal k)]) h v m c → m = h := by
  intro v m c d
  obtain ⟨_, a0, rfl⟩ := d.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := a0.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨_, rfl, rfl⟩ := d0.var_inv
  obtain ⟨_, _, _, _, _, dl, dr, _, -⟩ := d1.binary_inv
  obtain ⟨_, rfl, rfl⟩ := dl.var_inv
  obtain ⟨_, rfl, rfl⟩ := dr.literal_inv
  rfl

private theorem obsLetPairU8_ix {locals : Environment F Nat} {b0 b1 u0 u1 : String}
    {body : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.tuple [.bind u0, .bind u1])
        (.call "UInt8::from_fields" (some []) [.var b0, .var b1]) body) h r h' cs) :
    ∃ (a b : UInt8) (c' : List (Call F)),
      ObsExpr W [] ((u0, bv64 a) :: (u1, bv64 b) :: locals) body h r h' c' := by
  obtain ⟨inp, m, bs, _, c2, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨vs, hm, _, _, args0, evc, -⟩ := dv.call_inv
  rw [instanceName_plain_some] at evc
  obtain ⟨x0, _, _, _, _, rfl, dx0, a1, -⟩ := args0.cons_inv
  obtain ⟨x1, _, _, _, _, rfl, dx1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨lx0, rfl, rfl⟩ := dx0.var_inv
  obtain ⟨lx1, rfl, rfl⟩ := dx1.var_inv
  obtain ⟨e, hm_eq, na, nb, hna, hnb, hka, hkb⟩ := KernelLevels.u8FromFields_eval_inv evc.erase
  subst hm_eq
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_tuple_inv mt
  obtain ⟨p0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨p1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  let a := UInt8.ofNatLT na hna
  let b := UInt8.ofNatLT nb hnb
  have ha : (Value.field (na : F) : SourceValue F) = bv64 a := by simp [bv64, a]
  have hb : (Value.field (nb : F) : SourceValue F) = bv64 b := by simp [bv64, b]
  rw [hka, hkb, ha, hb] at db
  exact ⟨a, b, c2, db⟩

private theorem obsLetPairU8Zero_ix {locals : Environment F Nat} {b0 u0 u1 : String}
    {body : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.tuple [.bind u0, .bind u1])
        (.call "UInt8::from_fields" (some []) [.var b0, .literal 0]) body) h r h' cs) :
    ∃ (a b : UInt8) (c' : List (Call F)),
      ObsExpr W [] ((u0, bv64 a) :: (u1, bv64 b) :: locals) body h r h' c' := by
  obtain ⟨inp, m, bs, _, c2, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨vs, hm, _, _, args0, evc, -⟩ := dv.call_inv
  rw [instanceName_plain_some] at evc
  obtain ⟨x0, _, _, _, _, rfl, dx0, a1, -⟩ := args0.cons_inv
  obtain ⟨x1, _, _, _, _, rfl, dx1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨lx0, rfl, rfl⟩ := dx0.var_inv
  obtain ⟨rfl, rfl, rfl⟩ := dx1.literal_inv
  obtain ⟨e, hm_eq, na, nb, hna, hnb, hka, hkb⟩ := KernelLevels.u8FromFields_eval_inv evc.erase
  subst hm_eq
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_tuple_inv mt
  obtain ⟨p0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨p1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  let a := UInt8.ofNatLT na hna
  let b := UInt8.ofNatLT nb hnb
  have ha : (Value.field (na : F) : SourceValue F) = bv64 a := by simp [bv64, a]
  have hb : (Value.field (nb : F) : SourceValue F) = bv64 b := by simp [bv64, b]
  rw [hka, hkb, ha, hb] at db
  exact ⟨a, b, c2, db⟩

private theorem obsStoreNilStream_ix {locals : Environment F Nat} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Nil" [])) h r h' cs) :
    Heap.Extends h h' ∧ Stream64 h' [] r := by
  obtain ⟨v, m, dc, rfl, rfl⟩ := d.store_inv
  obtain ⟨vs, a0, rfl⟩ := dc.construct_inv
  obtain ⟨rfl, rfl, rfl⟩ := a0.nil_inv
  rw [byteStream_inst_ix]
  simp only [Value.type]
  exact ⟨Heap.Extends.snoc _ _, stream64_nil_snoc _⟩

private theorem obsStoreConsVar_ix {locals : Environment F Nat} {uVar : String} {a : UInt8}
    {tailExpr : Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    {n : Nat}
    (hu : locals.find? (·.1 == uVar) = some (uVar, bv64 a))
    (d : ObsExpr W [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var uVar, tailExpr])) h r h' cs)
    (htail : ∀ rt ht ct, ObsExpr W [] locals tailExpr h rt ht ct →
      Heap.Extends h ht ∧ ∃ bs : List UInt8, bs.length = n ∧ Stream64 ht bs rt) :
    Heap.Extends h h' ∧ ∃ bs : List UInt8, bs.length = n + 1 ∧ Stream64 h' bs r := by
  obtain ⟨v, m, dc, rfl, rfl⟩ := d.store_inv
  obtain ⟨vs, a0, rfl⟩ := dc.construct_inv
  obtain ⟨v0, _, _, _, _, rfl, d0, a1, -⟩ := a0.cons_inv
  obtain ⟨v1, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨lu, rfl, rfl⟩ := d0.var_inv
  have hv0 : v0 = bv64 a := (Prod.mk.inj (Option.some.inj (lu.symm.trans hu))).2
  subst hv0
  obtain ⟨ext1, bs, hlen, hst⟩ := htail _ _ _ d1
  rw [byteStream_inst_ix]
  simp only [Value.type]
  exact ⟨ext1.trans (Heap.Extends.snoc _ _), a :: bs, by simp [hlen], stream64_cons_snoc (x := a) hst⟩

private theorem selectArm_lit_match {n k : Nat} (hn : n < 4294967296) (hk : k < 8)
    {body : Generic.Expr F} {arms : List (Generic.Pattern F × Generic.Expr F)}
    {h : Heap F} {bs : Environment F Nat} {selBody : Generic.Expr F}
    (hsel : selectArm W [] h (.field (n : F)) ((Generic.Pattern.literal (k : F), body) :: arms) =
      .ok (some (bs, selBody))) :
    (n = k ∧ bs = [] ∧ selBody = body) ∨
    (n ≠ k ∧ selectArm W [] h (.field (n : F)) arms = .ok (some (bs, selBody))) := by
  rcases selectArm_cons_inv hsel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
  · obtain ⟨hv, hbs⟩ := MatchesConst.some_inv (MatchesConst.literal (k : F)) mt
    exact .inl ⟨natCast_inj3 (by omega) (by omega) (Value.field.inj hv), hbs, rfl⟩
  · refine .inr ⟨fun heq => ?_, sel2⟩
    subst heq
    exact MatchesConst.none_inv (MatchesConst.literal (n : F)) nm rfl

private theorem obsStoreCons8_ix {locals : Environment F Nat}
    {u0 u1 u2 u3 u4 u5 u6 u7 : String} {a0 a1 a2 a3 a4 a5 a6 a7 : UInt8}
    {tailPtr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {rest : List UInt8}
    (hu0 : locals.find? (·.1 == u0) = some (u0, bv64 a0))
    (hu1 : locals.find? (·.1 == u1) = some (u1, bv64 a1))
    (hu2 : locals.find? (·.1 == u2) = some (u2, bv64 a2))
    (hu3 : locals.find? (·.1 == u3) = some (u3, bv64 a3))
    (hu4 : locals.find? (·.1 == u4) = some (u4, bv64 a4))
    (hu5 : locals.find? (·.1 == u5) = some (u5, bv64 a5))
    (hu6 : locals.find? (·.1 == u6) = some (u6, bv64 a6))
    (hu7 : locals.find? (·.1 == u7) = some (u7, bv64 a7))
    (htail : locals.find? (·.1 == "tail") = some ("tail", tailPtr))
    (hst : Stream64 h rest tailPtr)
    (d : ObsExpr W [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u0,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u1,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u2,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u3,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u4,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u5,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u6,
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [.var u7, .var "tail"]))]))]))]))]))]))]))]))
      h r h' cs) :
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length = rest.length + 8 ∧ Stream64 h' bytes r := by
  have hcons := obsStoreConsVar_ix hu0 d (fun _ _ _ d =>
    obsStoreConsVar_ix hu1 d (fun _ _ _ d =>
      obsStoreConsVar_ix hu2 d (fun _ _ _ d =>
        obsStoreConsVar_ix hu3 d (fun _ _ _ d =>
          obsStoreConsVar_ix hu4 d (fun _ _ _ d =>
            obsStoreConsVar_ix hu5 d (fun _ _ _ d =>
              obsStoreConsVar_ix hu6 d (fun _ _ _ d =>
                obsStoreConsVar_ix hu7 d (fun rt ht ct dt => by
                  obtain ⟨lt, rfl, rfl⟩ := dt.var_inv
                  rw [htail, Option.some.injEq, Prod.mk.injEq] at lt
                  rcases lt with ⟨_, rfl⟩
                  exact ⟨Heap.Extends.refl _, rest, rfl, hst⟩))))))))
  obtain ⟨ext, bytes, hlen, hst'⟩ := hcons
  exact ⟨ext, bytes, by omega, hst'⟩

/-- **`IxByteStream::read_byte_stream(channel, idx, len)`** builds a stream of exactly `len`
bytes (32 bytes/row for `len ≥ 32`, 8 bytes/row for `8 ≤ len < 32`, and 0..7 inline). -/
theorem read_byte_stream_spec : ∀ (n : Nat) {ch idx r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, n < 4294967296 →
    ObsFn W "IxByteStream::read_byte_stream" [ch, idx, .field (n : F)] h r h' cs →
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length = n ∧ Stream64 h' bytes r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ch idx r h h' cs hn ev
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.IxByteStream.read_byte_stream.lookup
      (by simp [IxVM_A.IxByteStream.read_byte_stream, ControlLower.hasControl]) ev
    simp only [IxVM_A.IxByteStream.read_byte_stream, List.map, List.zip, List.zipWith] at d0
    obtain ⟨v, _, bs, body, _, _, dv, sel, db, -⟩ := d0.matchValue_inv
    obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
    have hv : v = .field (n : F) := by
      have hlook : ([("channel", ch), ("idx", idx), ("len", .field (n : F))] :
          List (String × SourceValue F)).find? (·.1 == "len") = some ("len", .field (n : F)) := by simp
      exact (Prod.mk.inj (Option.some.inj (lv.symm.trans hlook))).2
    subst hv
    rcases selectArm_lit_match hn (k := 0) (by decide) sel with ⟨rfl, rfl, rfl⟩ | ⟨hne0, sel1⟩
    · obtain ⟨ext, hs⟩ := obsStoreNilStream_ix db; exact ⟨ext, [], rfl, hs⟩
    rcases selectArm_lit_match hn (k := 1) (by decide) sel1 with ⟨rfl, rfl, rfl⟩ | ⟨hne1, sel2⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, _, d2⟩ := obsLetPairU8Zero_ix d1
      exact obsStoreConsVar_ix (by simp; rfl) d2 (fun _ _ _ d => by
        obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩)
    rcases selectArm_lit_match hn (k := 2) (by decide) sel2 with ⟨rfl, rfl, rfl⟩ | ⟨hne2, sel3⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, _, d3⟩ := obsLetPairU8_ix d2
      exact obsStoreConsVar_ix (by simp; rfl) d3 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
          obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩))
    rcases selectArm_lit_match hn (k := 3) (by decide) sel3 with ⟨rfl, rfl, rfl⟩ | ⟨hne3, sel4⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
      obtain ⟨_, _, _, d4⟩ := obsLetPairU8_ix d3
      obtain ⟨_, _, _, d5⟩ := obsLetPairU8Zero_ix d4
      exact obsStoreConsVar_ix (by simp; rfl) d5 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
          obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
            obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩)))
    rcases selectArm_lit_match hn (k := 4) (by decide) sel4 with ⟨rfl, rfl, rfl⟩ | ⟨hne4, sel5⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
      obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
      obtain ⟨_, _, _, d5⟩ := obsLetPairU8_ix d4
      obtain ⟨_, _, _, d6⟩ := obsLetPairU8_ix d5
      exact obsStoreConsVar_ix (by simp; rfl) d6 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
          obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
            obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
              obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩))))
    rcases selectArm_lit_match hn (k := 5) (by decide) sel5 with ⟨rfl, rfl, rfl⟩ | ⟨hne5, sel6⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
      obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
      obtain ⟨_, _, d5⟩ := obsLetHintByte_ix d4 obsKeyAdd_ix
      obtain ⟨_, _, _, d6⟩ := obsLetPairU8_ix d5
      obtain ⟨_, _, _, d7⟩ := obsLetPairU8_ix d6
      obtain ⟨_, _, _, d8⟩ := obsLetPairU8Zero_ix d7
      exact obsStoreConsVar_ix (by simp; rfl) d8 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
          obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
            obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
              obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
                obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩)))))
    rcases selectArm_lit_match hn (k := 6) (by decide) sel6 with ⟨rfl, rfl, rfl⟩ | ⟨hne6, sel7⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
      obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
      obtain ⟨_, _, d5⟩ := obsLetHintByte_ix d4 obsKeyAdd_ix
      obtain ⟨_, _, d6⟩ := obsLetHintByte_ix d5 obsKeyAdd_ix
      obtain ⟨_, _, _, d7⟩ := obsLetPairU8_ix d6
      obtain ⟨_, _, _, d8⟩ := obsLetPairU8_ix d7
      obtain ⟨_, _, _, d9⟩ := obsLetPairU8_ix d8
      exact obsStoreConsVar_ix (by simp; rfl) d9 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
          obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
            obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
              obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
                obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
                  obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩))))))
    rcases selectArm_lit_match hn (k := 7) (by decide) sel7 with ⟨rfl, rfl, rfl⟩ | ⟨hne7, sel8⟩
    · obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db obsKeyVar_ix
      obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
      obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
      obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
      obtain ⟨_, _, d5⟩ := obsLetHintByte_ix d4 obsKeyAdd_ix
      obtain ⟨_, _, d6⟩ := obsLetHintByte_ix d5 obsKeyAdd_ix
      obtain ⟨_, _, d7⟩ := obsLetHintByte_ix d6 obsKeyAdd_ix
      obtain ⟨_, _, _, d8⟩ := obsLetPairU8_ix d7
      obtain ⟨_, _, _, d9⟩ := obsLetPairU8_ix d8
      obtain ⟨_, _, _, d10⟩ := obsLetPairU8_ix d9
      obtain ⟨_, _, _, d11⟩ := obsLetPairU8Zero_ix d10
      exact obsStoreConsVar_ix (by simp; rfl) d11 (fun _ _ _ d =>
        obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
          obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
            obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
              obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
                obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d =>
                  obsStoreConsVar_ix (by simp; rfl) d (fun _ _ _ d => by
                    obtain ⟨ext, hs⟩ := obsStoreNilStream_ix d; exact ⟨ext, [], rfl, hs⟩)))))))
    rcases selectArm_cons_inv sel8 with ⟨mt8, rfl⟩ | ⟨nm8, _⟩
    · have hbs := matchPattern_wildcard_inv mt8
      subst hbs
      have hn8 : 8 ≤ n := by omega
      obtain ⟨vlt, mlt, bs_lt, body_lt, _, _, dlt, sel_lt, db_lt, -⟩ := db.matchValue_inv
      obtain ⟨_, _, _, _, args_lt, ev_lt, -⟩ := dlt.call_inv
      rw [instanceName_plain_some] at ev_lt
      obtain ⟨x0, _, _, _, _, rfl, dx0, a1, -⟩ := args_lt.cons_inv
      obtain ⟨x1, _, _, _, _, rfl, dx1, a2, -⟩ := a1.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
      obtain ⟨lx0, rfl, rfl⟩ := dx0.var_inv
      simp at lx0; subst lx0
      obtain ⟨rfl, rfl, rfl⟩ := dx1.literal_inv
      obtain ⟨fa, fb, ha, hb, hlt_a, hlt_b, hr_lt, hmlt⟩ := Lib.less_than_fields_spec ev_lt
      subst hmlt
      have hfa : fa.val = n := by
        have := Value.field.inj ha
        rw [← this, ZMod.val_natCast_of_lt (by show n < 18446744069414584321; omega)]
      have hfb : fb.val = 32 := by
        have := Value.field.inj hb
        rw [← this, show ((32 : F)).val = 32 by decide]
      rw [hfa, hfb] at hr_lt
      subst hr_lt
      rcases selectArm_cons_inv sel_lt with ⟨mt1, rfl⟩ | ⟨nm1, sel_lt2⟩
      · obtain ⟨_, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mt1
        obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db_lt obsKeyVar_ix
        obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
        obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
        obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
        obtain ⟨_, _, d5⟩ := obsLetHintByte_ix d4 obsKeyAdd_ix
        obtain ⟨_, _, d6⟩ := obsLetHintByte_ix d5 obsKeyAdd_ix
        obtain ⟨_, _, d7⟩ := obsLetHintByte_ix d6 obsKeyAdd_ix
        obtain ⟨_, _, d8⟩ := obsLetHintByte_ix d7 obsKeyAdd_ix
        obtain ⟨_, _, _, d9⟩ := obsLetPairU8_ix d8
        obtain ⟨_, _, _, d10⟩ := obsLetPairU8_ix d9
        obtain ⟨_, _, _, d11⟩ := obsLetPairU8_ix d10
        obtain ⟨_, _, _, d12⟩ := obsLetPairU8_ix d11
        obtain ⟨tailVal, htail, bs_t, _, _, dtail, mtt, dbody, -⟩ := d12.letValue_inv
        obtain ⟨cvals, _, _, _, cargs, evrec, -⟩ := dtail.call_inv
        rw [instanceName_plain_some] at evrec
        obtain ⟨c0, _, _, _, _, rfl, dc0, ca1, -⟩ := cargs.cons_inv
        obtain ⟨c1, _, _, _, _, rfl, dc1, ca2, -⟩ := ca1.cons_inv
        obtain ⟨c2, _, _, _, _, rfl, dc2, ca3, -⟩ := ca2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := ca3.nil_inv
        obtain ⟨_, rfl, rfl⟩ := dc0.var_inv
        obtain ⟨_, _, _, _, _, d1l, d1r, _, -⟩ := dc1.binary_inv
        obtain ⟨_, rfl, rfl⟩ := d1l.var_inv
        obtain ⟨_, rfl, rfl⟩ := d1r.literal_inv
        obtain ⟨x2, y2, _, _, _, d2l, d2r, op2, -⟩ := dc2.binary_inv
        obtain ⟨l2, rfl, rfl⟩ := d2l.var_inv
        have hx2 : x2 = .field (n : F) := by simp at l2; exact l2.symm
        subst hx2
        obtain ⟨rfl, rfl, rfl⟩ := d2r.literal_inv
        simp only [evalBinOp, Except.ok.injEq] at op2
        subst op2
        have hsub : ((n : F) - (8 : F)) = ((n - 8 : Nat) : F) := by
          have : n = (n - 8) + 8 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hsub] at evrec
        obtain ⟨ext_rec, rest, hlen_rest, hst_rest⟩ := ih (n - 8) (by omega) (by omega) evrec
        obtain rfl := matchPattern_bind_inv mtt
        obtain ⟨ext_body, bytes, hlen_b, hst_b⟩ := obsStoreCons8_ix
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
          rfl hst_rest dbody
        exact ⟨ext_rec.trans ext_body, bytes, by omega, hst_b⟩
      · have hne1 := MatchesConst.none_inv (MatchesConst.literal 1) nm1
        have hn32 : 32 ≤ n := by
          by_contra hlt
          simp only [show n < 32 by omega, ↓reduceIte] at hne1
          exact hne1 rfl
        rcases selectArm_cons_inv sel_lt2 with ⟨mt2, rfl⟩ | ⟨nm2, _⟩
        · have hbs2 := matchPattern_wildcard_inv mt2
          subst hbs2
          obtain ⟨_, _, d1⟩ := obsLetHintByte_ix db_lt obsKeyVar_ix
          obtain ⟨_, _, d2⟩ := obsLetHintByte_ix d1 obsKeyAdd_ix
          obtain ⟨_, _, d3⟩ := obsLetHintByte_ix d2 obsKeyAdd_ix
          obtain ⟨_, _, d4⟩ := obsLetHintByte_ix d3 obsKeyAdd_ix
          obtain ⟨_, _, d5⟩ := obsLetHintByte_ix d4 obsKeyAdd_ix
          obtain ⟨_, _, d6⟩ := obsLetHintByte_ix d5 obsKeyAdd_ix
          obtain ⟨_, _, d7⟩ := obsLetHintByte_ix d6 obsKeyAdd_ix
          obtain ⟨_, _, d8⟩ := obsLetHintByte_ix d7 obsKeyAdd_ix
          obtain ⟨_, _, d9⟩ := obsLetHintByte_ix d8 obsKeyAdd_ix
          obtain ⟨_, _, d10⟩ := obsLetHintByte_ix d9 obsKeyAdd_ix
          obtain ⟨_, _, d11⟩ := obsLetHintByte_ix d10 obsKeyAdd_ix
          obtain ⟨_, _, d12⟩ := obsLetHintByte_ix d11 obsKeyAdd_ix
          obtain ⟨_, _, d13⟩ := obsLetHintByte_ix d12 obsKeyAdd_ix
          obtain ⟨_, _, d14⟩ := obsLetHintByte_ix d13 obsKeyAdd_ix
          obtain ⟨_, _, d15⟩ := obsLetHintByte_ix d14 obsKeyAdd_ix
          obtain ⟨_, _, d16⟩ := obsLetHintByte_ix d15 obsKeyAdd_ix
          obtain ⟨_, _, d17⟩ := obsLetHintByte_ix d16 obsKeyAdd_ix
          obtain ⟨_, _, d18⟩ := obsLetHintByte_ix d17 obsKeyAdd_ix
          obtain ⟨_, _, d19⟩ := obsLetHintByte_ix d18 obsKeyAdd_ix
          obtain ⟨_, _, d20⟩ := obsLetHintByte_ix d19 obsKeyAdd_ix
          obtain ⟨_, _, d21⟩ := obsLetHintByte_ix d20 obsKeyAdd_ix
          obtain ⟨_, _, d22⟩ := obsLetHintByte_ix d21 obsKeyAdd_ix
          obtain ⟨_, _, d23⟩ := obsLetHintByte_ix d22 obsKeyAdd_ix
          obtain ⟨_, _, d24⟩ := obsLetHintByte_ix d23 obsKeyAdd_ix
          obtain ⟨_, _, d25⟩ := obsLetHintByte_ix d24 obsKeyAdd_ix
          obtain ⟨_, _, d26⟩ := obsLetHintByte_ix d25 obsKeyAdd_ix
          obtain ⟨_, _, d27⟩ := obsLetHintByte_ix d26 obsKeyAdd_ix
          obtain ⟨_, _, d28⟩ := obsLetHintByte_ix d27 obsKeyAdd_ix
          obtain ⟨_, _, d29⟩ := obsLetHintByte_ix d28 obsKeyAdd_ix
          obtain ⟨_, _, d30⟩ := obsLetHintByte_ix d29 obsKeyAdd_ix
          obtain ⟨_, _, d31⟩ := obsLetHintByte_ix d30 obsKeyAdd_ix
          obtain ⟨_, _, d32⟩ := obsLetHintByte_ix d31 obsKeyAdd_ix
          obtain ⟨_, _, _, d33⟩ := obsLetPairU8_ix d32
          obtain ⟨_, _, _, d34⟩ := obsLetPairU8_ix d33
          obtain ⟨_, _, _, d35⟩ := obsLetPairU8_ix d34
          obtain ⟨_, _, _, d36⟩ := obsLetPairU8_ix d35
          obtain ⟨_, _, _, d37⟩ := obsLetPairU8_ix d36
          obtain ⟨_, _, _, d38⟩ := obsLetPairU8_ix d37
          obtain ⟨_, _, _, d39⟩ := obsLetPairU8_ix d38
          obtain ⟨_, _, _, d40⟩ := obsLetPairU8_ix d39
          obtain ⟨_, _, _, d41⟩ := obsLetPairU8_ix d40
          obtain ⟨_, _, _, d42⟩ := obsLetPairU8_ix d41
          obtain ⟨_, _, _, d43⟩ := obsLetPairU8_ix d42
          obtain ⟨_, _, _, d44⟩ := obsLetPairU8_ix d43
          obtain ⟨_, _, _, d45⟩ := obsLetPairU8_ix d44
          obtain ⟨_, _, _, d46⟩ := obsLetPairU8_ix d45
          obtain ⟨_, _, _, d47⟩ := obsLetPairU8_ix d46
          obtain ⟨_, _, _, d48⟩ := obsLetPairU8_ix d47
          obtain ⟨tailVal, htail, bs_t, _, _, dtail, mtt, dbody1, -⟩ := d48.letValue_inv
          obtain ⟨cvals, _, _, _, cargs, evrec, -⟩ := dtail.call_inv
          rw [instanceName_plain_some] at evrec
          obtain ⟨c0, _, _, _, _, rfl, dc0, ca1, -⟩ := cargs.cons_inv
          obtain ⟨c1, _, _, _, _, rfl, dc1, ca2, -⟩ := ca1.cons_inv
          obtain ⟨c2, _, _, _, _, rfl, dc2, ca3, -⟩ := ca2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := ca3.nil_inv
          obtain ⟨_, rfl, rfl⟩ := dc0.var_inv
          obtain ⟨_, _, _, _, _, d1l, d1r, _, -⟩ := dc1.binary_inv
          obtain ⟨_, rfl, rfl⟩ := d1l.var_inv
          obtain ⟨_, rfl, rfl⟩ := d1r.literal_inv
          obtain ⟨x2, y2, _, _, _, d2l, d2r, op2, -⟩ := dc2.binary_inv
          obtain ⟨l2, rfl, rfl⟩ := d2l.var_inv
          have hx2 : x2 = .field (n : F) := by simp at l2; exact l2.symm
          subst hx2
          obtain ⟨rfl, rfl, rfl⟩ := d2r.literal_inv
          simp only [evalBinOp, Except.ok.injEq] at op2
          subst op2
          have hsub : ((n : F) - (32 : F)) = ((n - 32 : Nat) : F) := by
            have : n = (n - 32) + 32 := by omega
            conv_lhs => rw [this]
            push_cast; ring
          rw [hsub] at evrec
          obtain ⟨ext_rec, rest0, hlen_r0, hst_r0⟩ := ih (n - 32) (by omega) (by omega) evrec
          obtain rfl := matchPattern_bind_inv mtt
          obtain ⟨t1Val, ht1, _, _, _, dt1, mtt1, dbody2, -⟩ := dbody1.letValue_inv
          obtain ⟨ext1, rest1, hlen_r1, hst_r1⟩ := obsStoreCons8_ix
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            rfl hst_r0 dt1
          obtain rfl := matchPattern_bind_inv mtt1
          obtain ⟨t2Val, ht2, _, _, _, dt2, mtt2, dbody3, -⟩ := dbody2.letValue_inv
          obtain ⟨ext2, rest2, hlen_r2, hst_r2⟩ := obsStoreCons8_ix
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            rfl hst_r1 dt2
          obtain rfl := matchPattern_bind_inv mtt2
          obtain ⟨t3Val, ht3, _, _, _, dt3, mtt3, dbody4, -⟩ := dbody3.letValue_inv
          obtain ⟨ext3, rest3, hlen_r3, hst_r3⟩ := obsStoreCons8_ix
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            rfl hst_r2 dt3
          obtain rfl := matchPattern_bind_inv mtt3
          obtain ⟨ext4, bytes, hlen_b, hst_b⟩ := obsStoreCons8_ix
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
            rfl hst_r3 dbody4
          exact ⟨(((ext_rec.trans ext1).trans ext2).trans ext3).trans ext4, bytes, by omega, hst_b⟩
        · exact (matchPattern_wildcard_none nm2).elim
    · exact (matchPattern_wildcard_none nm8).elim

/-- **`IxByteStream::read_finite_byte_stream(channel, idx, len)`** returns a stream of `len`
bytes, `len < 2^32`. -/
theorem read_finite_byte_stream_spec {ch idx len r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "IxByteStream::read_finite_byte_stream" [ch, idx, len] h r h' cs) :
    Heap.Extends h h' ∧ ∃ bytes : List UInt8, bytes.length < 4294967296 ∧
      len = .field (bytes.length : F) ∧ Stream64 h' bytes r := by
  rcases «IxByteStream::read_finite_byte_stream».obs ev with
    ⟨m2, cs13, ev15, he39, hm38, -⟩ | ⟨v1, m2, cs13, cs51, ev15, hne44, ev53, -⟩
  · obtain ⟨n, hn, rfl, hr, hm2⟩ := lt_fields_zero_spec ev15
    subst m2
    have hn0 : n = 0 := by
      by_contra hne
      simp only [show 0 < n by omega, ↓reduceIte] at hr
      exact one_ne_zero (Value.field.inj hr).symm
    subst hn0 he39 hm38
    exact ⟨Heap.Extends.snoc _ _, [], by decide, by simp, stream64_nil_snoc h⟩
  · obtain ⟨n, hn, rfl, rfl, hm2⟩ := lt_fields_zero_spec ev15
    subst m2
    obtain ⟨ext1, bytes, hlen, hst⟩ := read_byte_stream_spec n hn ev53
    exact ⟨ext1, bytes, by omega, by rw [hlen], hst⟩

/-- **`IxVMCompat::io_get_info`** returns a hint and leaves the heap unchanged. -/
theorem io_get_info_spec {ch key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "IxVMCompat::io_get_info" [ch, key] h r h' cs) : h' = h := by
  obtain ⟨k2, v9, m18, cs26, he5, ev28, he37, ty4, -⟩ := «IxVMCompat::io_get_info».obs ev
  obtain ⟨hm18, -⟩ := address_to_fields64_spec ev28
  rw [he37, hm18]

end IxVM.Refinement.Ingress
