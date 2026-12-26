import IxVM_A_Refinement.Lib.WordSub
import IxVM_A.Obs.UInt32

/-! # `UInt64::from_field`, over observed derivations

`UInt64::from_field` decomposes a field element into bytes from a hint (`bytes_le`) and
checks the decomposition: each pair of bytes is range-checked (`UInt8::from_fields`), and
the bytes must recompose to the value through `UInt64::to_field`, which also bounds it below
`2^56`. Whatever the hint, a derivation returns the bytes of the value. The generator emits
no path lemma for it (its first `let` destructures the hint's array); the inversion is
written out here, with each byte range read off `UInt8::from_fields`. -/

namespace IxVM.Refinement.Lib

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxVM.Refinement.Obs (W)
open IxVM_A (F)

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 2000000 in
/-- **`UInt64::from_field(x)`**: a derivation exists only on a field element below `2^56`, and
returns its eight bytes; no allocation. -/
theorem u64_from_field_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt64::from_field" [x] h r h' cs) :
    ∃ n : Nat, n < 72057594037927936 ∧ x = .field (n : F) ∧ r = TagN.u64Value n ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.UInt64.from_field.lookup
    (by simp [IxVM_A.UInt64.from_field, ControlLower.hasControl]) ev
  simp only [IxVM_A.UInt64.from_field] at d0
  -- `let [h0, …, h7] = hint::<[Field; 8]>("bytes_le", value)`
  obtain ⟨v1, m2, bs3, c4, c5, d6, mt7, d8, rfl⟩ := d0.letValue_inv
  obtain ⟨x9, k10, d11, ty12, rfl⟩ := d6.hint_inv
  obtain ⟨l13, rfl, rfl⟩ := d11.var_inv
  simp at l13
  subst l13
  obtain ⟨vs14, hv15, -, ml16⟩ := matchPattern_array_inv mt7
  obtain ⟨y0, vs17, b18, b19, rfl, mt20, ml21, rfl⟩ := matchListWith_cons_inv ml16
  obtain rfl := matchPattern_bind_inv mt20
  obtain ⟨y1, vs22, b23, b24, rfl, mt25, ml26, rfl⟩ := matchListWith_cons_inv ml21
  obtain rfl := matchPattern_bind_inv mt25
  obtain ⟨y2, vs27, b28, b29, rfl, mt30, ml31, rfl⟩ := matchListWith_cons_inv ml26
  obtain rfl := matchPattern_bind_inv mt30
  obtain ⟨y3, vs32, b33, b34, rfl, mt35, ml36, rfl⟩ := matchListWith_cons_inv ml31
  obtain rfl := matchPattern_bind_inv mt35
  obtain ⟨y4, vs37, b38, b39, rfl, mt40, ml41, rfl⟩ := matchListWith_cons_inv ml36
  obtain rfl := matchPattern_bind_inv mt40
  obtain ⟨y5, vs42, b43, b44, rfl, mt45, ml46, rfl⟩ := matchListWith_cons_inv ml41
  obtain rfl := matchPattern_bind_inv mt45
  obtain ⟨y6, vs47, b48, b49, rfl, mt50, ml51, rfl⟩ := matchListWith_cons_inv ml46
  obtain rfl := matchPattern_bind_inv mt50
  obtain ⟨y7, vs52, b53, b54, rfl, mt55, ml56, rfl⟩ := matchListWith_cons_inv ml51
  obtain rfl := matchPattern_bind_inv mt55
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml56
  -- `let (b0, b1) = UInt8::from_fields(h0, h1)`
  obtain ⟨v60, m61, bs62, c63, c64, d65, mt66, d67, rfl⟩ := d8.letValue_inv
  obtain ⟨vs68, m69, c70, cs71, a72, ev73, rfl⟩ := d65.call_inv
  rw [instanceName_plain_some] at ev73
  obtain ⟨u74, us75, m76, c77, c78, rfl, d79, a80, rfl⟩ := a72.cons_inv
  obtain ⟨l81, rfl, rfl⟩ := d79.var_inv
  simp at l81
  subst l81
  obtain ⟨u82, us83, m84, c85, c86, rfl, d87, a88, rfl⟩ := a80.cons_inv
  obtain ⟨l89, rfl, rfl⟩ := d87.var_inv
  simp at l89
  subst l89
  obtain ⟨rfl, rfl, rfl⟩ := a88.nil_inv
  obtain ⟨ys90, rfl, -, ml91⟩ := matchPattern_tuple_inv mt66
  obtain ⟨z92, zs93, b94, b95, rfl, mt96, ml97, rfl⟩ := matchListWith_cons_inv ml91
  obtain rfl := matchPattern_bind_inv mt96
  obtain ⟨z98, zs99, b100, b101, rfl, mt102, ml103, rfl⟩ := matchListWith_cons_inv ml97
  obtain rfl := matchPattern_bind_inv mt102
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml103
  obtain ⟨hr104, rfl, n0, n1, hn0, hn1, hy0, hy1⟩ := KernelLevels.u8FromFields_eval_inv ev73.erase
  injection hr104 with hr104
  injection hr104 with hz92 hr104
  injection hr104 with hz98 _
  subst hz92 hz98
  subst hy0 hy1
  -- `let (b2, b3) = UInt8::from_fields(h2, h3)`
  obtain ⟨v110, m111, bs112, c113, c114, d115, mt116, d117, rfl⟩ := d67.letValue_inv
  obtain ⟨vs118, m119, c120, cs121, a122, ev123, rfl⟩ := d115.call_inv
  rw [instanceName_plain_some] at ev123
  obtain ⟨u124, us125, m126, c127, c128, rfl, d129, a130, rfl⟩ := a122.cons_inv
  obtain ⟨l131, rfl, rfl⟩ := d129.var_inv
  simp at l131
  subst l131
  obtain ⟨u132, us133, m134, c135, c136, rfl, d137, a138, rfl⟩ := a130.cons_inv
  obtain ⟨l139, rfl, rfl⟩ := d137.var_inv
  simp at l139
  subst l139
  obtain ⟨rfl, rfl, rfl⟩ := a138.nil_inv
  obtain ⟨ys140, rfl, -, ml141⟩ := matchPattern_tuple_inv mt116
  obtain ⟨z142, zs143, b144, b145, rfl, mt146, ml147, rfl⟩ := matchListWith_cons_inv ml141
  obtain rfl := matchPattern_bind_inv mt146
  obtain ⟨z148, zs149, b150, b151, rfl, mt152, ml153, rfl⟩ := matchListWith_cons_inv ml147
  obtain rfl := matchPattern_bind_inv mt152
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml153
  obtain ⟨hr154, rfl, n2, n3, hn2, hn3, hy2, hy3⟩ := KernelLevels.u8FromFields_eval_inv ev123.erase
  injection hr154 with hr154
  injection hr154 with hz142 hr154
  injection hr154 with hz148 _
  subst hz142 hz148
  subst hy2 hy3
  -- `let (b4, b5) = UInt8::from_fields(h4, h5)`
  obtain ⟨v160, m161, bs162, c163, c164, d165, mt166, d167, rfl⟩ := d117.letValue_inv
  obtain ⟨vs168, m169, c170, cs171, a172, ev173, rfl⟩ := d165.call_inv
  rw [instanceName_plain_some] at ev173
  obtain ⟨u174, us175, m176, c177, c178, rfl, d179, a180, rfl⟩ := a172.cons_inv
  obtain ⟨l181, rfl, rfl⟩ := d179.var_inv
  simp at l181
  subst l181
  obtain ⟨u182, us183, m184, c185, c186, rfl, d187, a188, rfl⟩ := a180.cons_inv
  obtain ⟨l189, rfl, rfl⟩ := d187.var_inv
  simp at l189
  subst l189
  obtain ⟨rfl, rfl, rfl⟩ := a188.nil_inv
  obtain ⟨ys190, rfl, -, ml191⟩ := matchPattern_tuple_inv mt166
  obtain ⟨z192, zs193, b194, b195, rfl, mt196, ml197, rfl⟩ := matchListWith_cons_inv ml191
  obtain rfl := matchPattern_bind_inv mt196
  obtain ⟨z198, zs199, b200, b201, rfl, mt202, ml203, rfl⟩ := matchListWith_cons_inv ml197
  obtain rfl := matchPattern_bind_inv mt202
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml203
  obtain ⟨hr204, rfl, n4, n5, hn4, hn5, hy4, hy5⟩ := KernelLevels.u8FromFields_eval_inv ev173.erase
  injection hr204 with hr204
  injection hr204 with hz192 hr204
  injection hr204 with hz198 _
  subst hz192 hz198
  subst hy4 hy5
  -- `let (b6, b7) = UInt8::from_fields(h6, h7)`
  obtain ⟨v210, m211, bs212, c213, c214, d215, mt216, d217, rfl⟩ := d167.letValue_inv
  obtain ⟨vs218, m219, c220, cs221, a222, ev223, rfl⟩ := d215.call_inv
  rw [instanceName_plain_some] at ev223
  obtain ⟨u224, us225, m226, c227, c228, rfl, d229, a230, rfl⟩ := a222.cons_inv
  obtain ⟨l231, rfl, rfl⟩ := d229.var_inv
  simp at l231
  subst l231
  obtain ⟨u232, us233, m234, c235, c236, rfl, d237, a238, rfl⟩ := a230.cons_inv
  obtain ⟨l239, rfl, rfl⟩ := d237.var_inv
  simp at l239
  subst l239
  obtain ⟨rfl, rfl, rfl⟩ := a238.nil_inv
  obtain ⟨ys240, rfl, -, ml241⟩ := matchPattern_tuple_inv mt216
  obtain ⟨z242, zs243, b244, b245, rfl, mt246, ml247, rfl⟩ := matchListWith_cons_inv ml241
  obtain rfl := matchPattern_bind_inv mt246
  obtain ⟨z248, zs249, b250, b251, rfl, mt252, ml253, rfl⟩ := matchListWith_cons_inv ml247
  obtain rfl := matchPattern_bind_inv mt252
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml253
  obtain ⟨hr254, rfl, n6, n7, hn6, hn7, hy6, hy7⟩ := KernelLevels.u8FromFields_eval_inv ev223.erase
  injection hr254 with hr254
  injection hr254 with hz242 hr254
  injection hr254 with hz248 _
  subst hz242 hz248
  subst hy6 hy7
  -- `let bytes = [b0, …, b7]`
  obtain ⟨v260, m261, bs262, c263, c264, d265, mt266, d267, rfl⟩ := d217.letValue_inv
  obtain ⟨vals268, a269, rfl⟩ := d265.array_inv
  obtain ⟨w270, ws271, m272, c273, c274, rfl, d275, a276, rfl⟩ := a269.cons_inv
  obtain ⟨l277, rfl, rfl⟩ := d275.var_inv
  simp at l277
  subst l277
  obtain ⟨w278, ws279, m280, c281, c282, rfl, d283, a284, rfl⟩ := a276.cons_inv
  obtain ⟨l285, rfl, rfl⟩ := d283.var_inv
  simp at l285
  subst l285
  obtain ⟨w286, ws287, m288, c289, c290, rfl, d291, a292, rfl⟩ := a284.cons_inv
  obtain ⟨l293, rfl, rfl⟩ := d291.var_inv
  simp at l293
  subst l293
  obtain ⟨w294, ws295, m296, c297, c298, rfl, d299, a300, rfl⟩ := a292.cons_inv
  obtain ⟨l301, rfl, rfl⟩ := d299.var_inv
  simp at l301
  subst l301
  obtain ⟨w302, ws303, m304, c305, c306, rfl, d307, a308, rfl⟩ := a300.cons_inv
  obtain ⟨l309, rfl, rfl⟩ := d307.var_inv
  simp at l309
  subst l309
  obtain ⟨w310, ws311, m312, c313, c314, rfl, d315, a316, rfl⟩ := a308.cons_inv
  obtain ⟨l317, rfl, rfl⟩ := d315.var_inv
  simp at l317
  subst l317
  obtain ⟨w318, ws319, m320, c321, c322, rfl, d323, a324, rfl⟩ := a316.cons_inv
  obtain ⟨l325, rfl, rfl⟩ := d323.var_inv
  simp at l325
  subst l325
  obtain ⟨w326, ws327, m328, c329, c330, rfl, d331, a332, rfl⟩ := a324.cons_inv
  obtain ⟨l333, rfl, rfl⟩ := d331.var_inv
  simp at l333
  subst l333
  obtain ⟨rfl, rfl, rfl⟩ := a332.nil_inv
  obtain rfl := matchPattern_bind_inv mt266
  -- `constrain_eq!(to_field(bytes), value)`
  obtain ⟨v340, m341, bs342, c343, c344, d345, mt346, d347, rfl⟩ := d267.letValue_inv
  obtain ⟨vs348, a349, ap350⟩ := d345.builtin_inv
  obtain ⟨t351, ts352, m353, c354, c355, rfl, d356, a357, rfl⟩ := a349.cons_inv
  obtain ⟨vs358, m359, c360, cs361, a362, ev363, rfl⟩ := d356.call_inv
  rw [instanceName_plain_some] at ev363
  obtain ⟨q364, qs365, m366, c367, c368, rfl, d369, a370, rfl⟩ := a362.cons_inv
  obtain ⟨l371, rfl, rfl⟩ := d369.var_inv
  simp at l371
  subst l371
  obtain ⟨rfl, rfl, rfl⟩ := a370.nil_inv
  obtain ⟨t372, ts373, m374, c375, c376, rfl, d377, a378, rfl⟩ := a357.cons_inv
  obtain ⟨l379, rfl, rfl⟩ := d377.var_inv
  simp at l379
  subst l379
  obtain ⟨rfl, rfl, rfl⟩ := a378.nil_inv
  obtain ⟨heq380, rfl⟩ := Builtin.assertEq_inv ap350
  obtain rfl := matchPattern_wildcard_inv mt346
  -- `bytes`
  obtain ⟨l381, rfl, rfl⟩ := d347.var_inv
  simp at l381
  subst l381
  -- the bytes recompose to the value, below `2^56`
  have hlt := leBytes8_lt hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7
  have hval := u64Value_leBytes8 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7
  have hrep : ∀ hp : Heap F, RepU64 hp (UInt64.ofNatLT _ hlt)
      (.tuple [.field (n0 : F), .field (n1 : F), .field (n2 : F), .field (n3 : F),
        .field (n4 : F), .field (n5 : F), .field (n6 : F), .field (n7 : F)]) := by
    intro hp
    have e := repU64_ofNatLT hp hlt
    rw [hval] at e
    exact e
  obtain ⟨h56, ht, rfl⟩ := u64_to_field_spec (hrep _) ev363
  rw [UInt64.toNat_ofNatLT] at h56 ht
  subst ht
  exact ⟨leBytes8 n0 n1 n2 n3 n4 n5 n6 n7, h56, by first | exact heq380.symm | exact heq380,
    hval.symm, rfl⟩

/-! ## `UInt32` byte-tuple and field conversions -/

/-- **`UInt32::to_bytes(x)`** returns its byte-tuple argument; no allocation. -/
theorem u32_to_bytes_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::to_bytes" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨he, hh, -⟩ := Obs.«UInt32::to_bytes».obs ev
  exact ⟨he, hh⟩

/-- **`UInt32::from_fields(x)`** range-checks four bytes and returns their 4-byte tuple; no
allocation. -/
theorem u32_from_fields_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_fields" [x] h r h' cs) :
    ∃ c0 c1 c2 c3 : UInt8,
      r = .tuple [.field (c0.toNat : F), .field (c1.toNat : F),
                  .field (c2.toNat : F), .field (c3.toNat : F)] ∧ h' = h := by
  obtain ⟨m2, cs12, v15, v16, x_b0, x_b1, m51, cs61, v64, v65, x_b2, x_b3, pr25, pr35, ev14, pr74,
    pr84, ev63, rfl, rfl, -⟩ := Obs.«UInt32::from_fields».obs ev
  obtain ⟨hr1, rfl, n0, n1, hn0, hn1, rfl, rfl⟩ := KernelLevels.u8FromFields_eval_inv ev14.erase
  obtain ⟨hr2, rfl, n2, n3, hn2, hn3, rfl, rfl⟩ := KernelLevels.u8FromFields_eval_inv ev63.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1 hr2
  obtain ⟨rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl⟩ := hr2
  refine ⟨UInt8.ofNatLT n0 hn0, UInt8.ofNatLT n1 hn1,
          UInt8.ofNatLT n2 hn2, UInt8.ofNatLT n3 hn3, ?_, rfl⟩
  simp only [UInt8.toNat_ofNatLT]

/-- **`UInt32::compact([b0, b1, b2, b3])`** packs four bytes into a Goldilocks field element;
no allocation. -/
theorem u32_compact_spec {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::compact"
      [.tuple [.field (b0.toNat : F), .field (b1.toNat : F),
               .field (b2.toNat : F), .field (b3.toNat : F)]] h r h' cs) :
    r = .field ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : F) ∧
      h' = h := by
  obtain ⟨x1, y2, m3, x9, y10, m11, x17, y18, m19, cs28, v31, y43, cs53, v56, y68, cs78, v81, y93,
    cs103, v106, pr40, ev30, pr65, ev55, op49, op24, pr90, ev80, op74, op16, pr115, ev105, op99,
    op8, -⟩ := Obs.«UInt32::compact».obs ev
  have ok_inj : ∀ {α : Type} {a b : α}, (Except.ok a : Except String α) = .ok b → a = b :=
    fun e => Except.ok.inj e
  obtain rfl := ok_inj (by simpa [projectValue] using pr40)
  obtain rfl := ok_inj (by simpa [projectValue] using pr65)
  obtain rfl := ok_inj (by simpa [projectValue] using pr90)
  obtain rfl := ok_inj (by simpa [projectValue] using pr115)
  obtain ⟨rfl, rfl⟩ := u8_to_field_spec ev30
  obtain ⟨rfl, rfl⟩ := u8_to_field_spec ev55
  obtain ⟨rfl, rfl⟩ := u8_to_field_spec ev80
  obtain ⟨rfl, rfl⟩ := u8_to_field_spec ev105
  simp only [evalBinOp, Except.ok.injEq] at op49; subst op49
  simp only [evalBinOp, Except.ok.injEq] at op24; subst op24
  simp only [evalBinOp, Except.ok.injEq] at op74; subst op74
  simp only [evalBinOp, Except.ok.injEq] at op16; subst op16
  simp only [evalBinOp, Except.ok.injEq] at op99; subst op99
  simp only [evalBinOp, Except.ok.injEq] at op8; subst op8
  refine ⟨?_, rfl⟩
  congr 1
  push_cast
  ring

/-- **`UInt32::from_field(x)`** unpacks a field element below `2^32` into its four little-endian
bytes; no allocation. -/
theorem u32_from_field_spec {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::from_field" [.field x] h r h' cs) :
    ∃ c0 c1 c2 c3 : UInt8,
      r = .tuple [.field (c0.toNat : F), .field (c1.toNat : F),
                  .field (c2.toNat : F), .field (c3.toNat : F)] ∧
      h' = h ∧
      ZMod.val x = c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * c3.toNat)) ∧
      ZMod.val x < 4294967296 := by
  obtain ⟨k10, v14, m15, cs25, v47, m50, cs58, -, ev27, ev60, heq76, rfl, rfl, -⟩ :=
    Obs.«UInt32::from_field».obs ev
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := u32_from_fields_spec ev27
  obtain ⟨rfl, rfl⟩ := u32_compact_spec ev60
  have hlt : c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * c3.toNat)) < 4294967296 := by
    have := c0.toNat_lt; have := c1.toNat_lt; have := c2.toNat_lt; have := c3.toNat_lt; omega
  have hx : ((c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * c3.toNat)) : Nat) : F) = x :=
    Value.field.inj heq76
  have hval : ZMod.val x = c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * c3.toNat)) := by
    rw [← hx]
    exact ZMod.val_natCast_of_lt (lt_trans hlt (by decide))
  exact ⟨c0, c1, c2, c3, rfl, rfl, hval, hval ▸ hlt⟩

end IxVM.Refinement.Lib
