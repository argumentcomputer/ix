import IxCCAiur.TypedClaim
import IxCCAiur.PolySpec
import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs

/-! # Structured, Fixed-Width `Word`, Tuple, `Option`, and `ByteArray` Typed Claims (`IxCCAiur.TypedClaimExt`)

Extends `IxCCAiur.TypedClaim` to support rich unboxed public output ABIs through
`TypedBackward` + `WitnessIO` + `PolySpec`:

1. **Fixed-width `Word` outputs (`UInt8`, `UInt16`, `UInt32`, `UInt64`)**:
   - `result_typed_word_u8`, `result_typed_word_u16`, `result_typed_word_u32`,
     `result_typed_word_u64` (exact `TVR` + `Aiur.Represents` extractors across all four widths).
   - `typed_accepted_word_backward`, `typed_accepted_word_sound`, `typed_accepted_word`
     (end-to-end Goldilocks `Accepted` + `checkTypedWorld` + `Recheck.runFir` +
     `Progress.checkShape` proving `y.val < w.size` and source observation `some (.nat y.val)`).
2. **Flat `Nat`-tuple / `QualityMetrics`-shaped struct outputs (`Prod Nat Nat`, N-field structs)**:
   - `result_typed_natTuple`: extracts exact field naturals `< natLimit` from any inline unboxed
     `D<d>` constructor whose public arguments are `.field yᵢ`.
   - `typed_accepted_natTuple_backward`, `typed_accepted_natTuple_sound`, `typed_accepted_natTuple`.
3. **`Option Nat` & `Option (Nat-Tuple)` outputs (e.g. `Option QualityMetrics`)**:
   - `result_typed_optionNat_none`, `result_typed_optionNat_some`
   - `result_typed_optionTuple_none`, `result_typed_optionTuple_some`
   - `typed_accepted_optionNat`, `typed_accepted_optionTuple_backward`,
     `typed_accepted_optionTuple_sound`, `typed_accepted_optionTuple`
   - `poly_typed_accepted_optionTuple`: end-to-end composition with `PolySpec` for polyvariantly
     specialized `Option (Nat-Tuple)` circuits!
4. **`List UInt8` & `ByteArray` outputs via `TypedBackward` + `WitnessIO`**:
   - `DataByteListDecl`, `DataByteListRomRel`, `obsByteList`, `obsByteArray`
   - `result_typed_byteList`, `result_typed_byteArray` (connecting directly to
     `WitnessIO.DataByteListRel`, `WitnessIO.isValidByteList`, and
     `WitnessIO.dataByteListDecode_complete`!)
   - `typed_accepted_byteList`, `typed_accepted_byteArray`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedClaimExt

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Fir.PolyShape
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (isU64Val isU64Val_lt)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets (isU32Val isU32Val_lt FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Compose
open IxCC.AiurBackend.Claim
open IxCC.AiurBackend.Progress
open IxCC.AiurBackend.TypedClaim
open IxCC.AiurBackend.PolySpec
open IxCC.AiurBackend.WitnessIO

/-! ## 1. Observation & Constructor-Name Helpers -/

/-- Observation of a flat `Nat`-tuple constructor (`Prod Nat Nat`, `QualityMetrics`, etc.). -/
def obsNatTuple (cid : Src.CId) (ns : List Nat) : Sem.Obs :=
  .ctor cid (ns.map Sem.Obs.nat)

/-- Observation of a `List UInt8` encoded by `nilCid` / `consCid`. -/
def obsByteList (nilCid consCid : Src.CId) : List UInt8 → Sem.Obs
  | [] => .ctor nilCid []
  | b :: bs => .ctor consCid [.nat b.toNat, obsByteList nilCid consCid bs]

/-- Observation of a canonical `ByteArray` (`ByteArray.mk (Array.mk bytes)`). -/
def obsByteArray (baMkCid arrMkCid nilCid consCid : Src.CId) (ba : ByteArray) : Sem.Obs :=
  .ctor baMkCid [.ctor arrMkCid [obsByteList nilCid consCid ba.data.toList]]

theorem obsList_map_nat (ns : List Nat) :
    Fir.obsList (ns.map fun n => Fir.Val.lit (.nat n)) = some (ns.map Sem.Obs.nat) := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, Fir.obsList, Fir.obsV, ih]

theorem obsV_natTuple {c : Fir.CtorInfo} {cid : Src.CId} (hk : c.key = .src cid)
    (ns : List Nat) :
    Fir.obsV (.ctor c (ns.map fun n => .lit (.nat n))) = some (obsNatTuple cid ns) := by
  simp [Fir.obsV, hk, obsList_map_nat, obsNatTuple]

theorem obsV_option_some_nat {c : Fir.CtorInfo} {cid : Src.CId} (hk : c.key = .src cid)
    (n : Nat) :
    Fir.obsV (.ctor c [.lit (.nat n)]) = some (.ctor cid [.nat n]) := by
  simp [Fir.obsV, Fir.obsList, hk]

theorem obsV_option_some_tuple {cOpt cTup : Fir.CtorInfo} {optCid tupCid : Src.CId}
    (hkOpt : cOpt.key = .src optCid) (hkTup : cTup.key = .src tupCid) (ns : List Nat) :
    Fir.obsV (.ctor cOpt [.ctor cTup (ns.map fun n => .lit (.nat n))]) =
      some (.ctor optCid [obsNatTuple tupCid ns]) := by
  simp [Fir.obsV, Fir.obsList, hkOpt, hkTup, obsList_map_nat, obsNatTuple]

/-- `dataQName d` is distinct from `enumQName ind` (different leading tag `'D'` vs `'E'`). -/
theorem dataQName_ne_enumQName (d : Nat) (ind : Src.CId) :
    dataQName d ≠ enumQName ind := by
  intro h
  have hL := congrArg String.toList h
  simp only [dataQName, enumQName, dataName, enumName, Lower.qualified, Lower.moduleName,
    String.toList_append, String.toList_ofList] at hL
  simp at hL

/-- `dataQName d` is distinct from `objQName` (`'D'` vs `'O'`). -/
theorem dataQName_ne_objQName (d : Nat) : dataQName d ≠ objQName := by
  intro h
  have hL := congrArg String.toList h
  simp only [dataQName, objQName, dataName, objName, Lower.qualified, Lower.moduleName,
    String.toList_append, String.toList_ofList] at hL
  simp at hL

/-! ## 2. Generic `TVR` Inversion for Raw Field and Dedicated Data Results -/

section GenericInv

variable {F : Type} [Field F]

/-- Any `TVR` value whose Aiur representation is `.field y` must be a small `Fir.Val.lit (.nat n)`
with `n < natLimit` and `(n : F) = y` (independent of which `Rep` produced it). -/
theorem TVR_field_inv {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {h : Heap F} {r : Rep} {w : Fir.Val} {y : F}
    (htvr : TVR P cert feat h r w (.field y)) :
    ∃ n : Nat, n < natLimit ∧ w = .lit (.nat n) ∧ (n : F) = y := by
  cases htvr with
  | nat hsmall => exact ⟨_, lt_of_lt_of_le hsmall (Nat.min_le_right _ _), rfl, rfl⟩
  | w8 hsmall => exact ⟨_, lt_trans hsmall (by decide), rfl, rfl⟩
  | w16 hsmall => exact ⟨_, lt_trans hsmall (by decide), rfl, rfl⟩
  | w32 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := hw
    cases hEq
  | w64 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := hw
    cases hEq
  | obj hvr =>
    cases hvr

/-- Any `TVR` value whose Aiur representation is `.construct (dataQName d) ctorNm ws` must have
`r = .data d'` for some `d'` with `dataQName d' = dataQName d`. -/
theorem TVR_construct_data_inv {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {h : Heap F} {r : Rep} {d : Nat} {ctorNm : String} {w : Fir.Val} {ws : List (SourceValue F)}
    (htvr : TVR P cert feat h r w (.construct (dataQName d) ctorNm ws)) :
    ∃ (d' : Nat) (D : IxCC.Shape.DataDecl Key.CtorKey) (c : Fir.CtorInfo)
      (fl : List IxCC.Shape.Shape) (idx : Nat) (entry : Lam.CtorInfo) (fs : List Fir.Val),
      r = .data d' ∧
      dataQName d' = dataQName d ∧
      cert.data? d' = some D ∧
      (c.key, fl) ∈ D.ctors ∧
      P.ctors[idx]? = some entry ∧
      entry.key = c.key ∧
      ctorNameOf idx c.key = ctorNm ∧
      fs.length = entry.arity ∧
      fl.length = entry.arity ∧
      TVRDataFields P cert feat h d' fl fs ws ∧
      w = .ctor c fs := by
  generalize hv : (Value.construct (dataQName d) ctorNm ws : SourceValue F) = v at htvr
  cases htvr with
  | irr | nat _ | w8 _ | w16 _ => cases hv
  | w32 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := hw
    rw [hEq] at hv; cases hv
  | w64 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := hw
    rw [hEq] at hv; cases hv
  | enumVal =>
    have hq := (Value.construct.inj hv).1
    exact absurd hq (dataQName_ne_enumQName d _)
  | dataVal _ hdata hctor atIdx keyEq arityEq flLen fields =>
    obtain ⟨hq, hnm, hws⟩ := Value.construct.inj hv
    subst hnm; subst hws
    exact ⟨_, _, _, _, _, _, _, rfl, hq.symm, hdata, hctor, atIdx, keyEq, rfl, arityEq, flLen,
      fields, rfl⟩
  | dataPtrVal _ _ _ _ _ _ _ _ _ => cases hv
  | obj hvr =>
    cases hvr with
    | nat | erased | str | ctor =>
      have hq := (Value.construct.inj hv).1
      exact absurd hq (dataQName_ne_objQName d)

private theorem TVR_data_construct_inv {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {feat : Features} {h : Heap F} {d : Nat} {w : Fir.Val}
    {en ctor : String} {ws : List (SourceValue F)}
    (htvr : TVR P cert feat h (.data d) w (.construct en ctor ws)) :
    TVRDataNode P cert feat h d w (.construct en ctor ws) := by
  rcases TVR_data_unbox htvr with ⟨_, hnd⟩ | ⟨_, _, _, hptr, _, _⟩
  · exact hnd
  · cases hptr

omit [Field F] in
private theorem represents_ptr_not_field {rom : Aiur.ROM F} {h : Heap F}
    {ty : Aiur.Ty} {addr : Nat} {y : F}
    (hr : Aiur.Represents rom h (.ptr ty addr) (.field y)) : False := by
  generalize hs : (Value.ptr ty addr : SourceValue F) = s at hr
  generalize ht : (Value.field y : Value F) = t at hr
  cases hr with
  | field | tuple _ | construct _ => cases hs
  | ptr _ _ _ => cases ht

omit [Field F] in
private theorem represents_ptr_not_construct {rom : Aiur.ROM F} {h : Heap F}
    {ty : Aiur.Ty} {addr : Nat} {en ctor : String} {args : List (Value F)}
    (hr : Aiur.Represents rom h (.ptr ty addr) (.construct en ctor args)) : False := by
  generalize hs : (Value.ptr ty addr : SourceValue F) = s at hr
  generalize ht : (Value.construct en ctor args : Value F) = t at hr
  cases hr with
  | field | tuple _ | construct _ => cases hs
  | ptr _ _ _ => cases ht

omit [Field F] in
private theorem represents_ptr_inv {rom : Aiur.ROM F} {h : Heap F}
    {ty : Aiur.Ty} {addr : Nat} {target : Value F}
    (hr : Aiur.Represents rom h (.ptr ty addr) target) :
    ∃ (stored : SourceValue F) (romAddr : F) (encoded : Value F),
      ty = stored.type ∧
      h[addr]? = some stored ∧
      (romAddr, encoded) ∈ rom.entries ∧
      Aiur.Represents rom h stored encoded ∧
      target = .ptr encoded.type romAddr := by
  generalize hs : (Value.ptr ty addr : SourceValue F) = s at hr
  cases hr with
  | field | tuple _ | construct _ => cases hs
  | ptr h1 h2 h3 =>
    obtain ⟨rfl, rfl⟩ := Value.ptr.inj hs
    exact ⟨_, _, _, rfl, h1, h2, h3, rfl⟩

/-- Extract a list of small naturals from `TVRDataFields` whenever every public target argument is
`.field y`. -/
theorem TVRDataFields_allFields_inv {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {rom : Aiur.ROM F} {h : Heap F} {owner : Nat} :
    ∀ {fl : List IxCC.Shape.Shape} {fs : List Fir.Val} {ws : List (SourceValue F)} {ys : List F},
      TVRDataFields P cert feat h owner fl fs ws →
      List.Forall₂ (Aiur.Represents rom h) ws (ys.map Aiur.Value.field) →
      ∃ ns : List Nat,
        ns.length = ys.length ∧
        (∀ n ∈ ns, n < natLimit) ∧
        fs = ns.map (fun n => .lit (.nat n)) ∧
        ys = ns.map Nat.cast
  | [], [], [], [], .nil, .nil => ⟨[], rfl, (fun _ h => by cases h), rfl, rfl⟩
  | [], [], [], _ :: _, .nil, hrep => by cases hrep
  | _ :: _, _ :: _, _ :: _, [], .consInline _ _ _, hrep => by cases hrep
  | _ :: _, _ :: _, _ :: _, [], .consPtr _ _ _ _, hrep => by cases hrep
  | _ :: _, _ :: _, _ :: _, y :: ys, .consPtr _ _ _ _, hrep => by
    cases hrep with
    | cons head _ => exact absurd head represents_ptr_not_field
  | _ :: _, _ :: _, _ :: _, y :: ys, .consInline _ head tail, hrep => by
    cases hrep with
    | cons hHead hTail =>
      cases hHead
      obtain ⟨n, hn, rfl, hy⟩ := TVR_field_inv head
      obtain ⟨ns, hlen, hns, rfl, hys⟩ := TVRDataFields_allFields_inv tail hTail
      refine ⟨n :: ns, by simp [hlen], ?_, rfl, by simp [hy, hys]⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hn
      · exact hns m htl

end GenericInv

/-! ## 3. Fixed-Width `Word` Public Results & Accepted Goldilocks Claims -/

section WordResults

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- **`UInt8` public result (`.w8` → `.field y`)**: extracts exact `u : UInt8`. -/
theorem result_typed_word_u8 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F} {y : F}
    (htvr : TVR P cert feat heap .w8 w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ u : UInt8, w = .lit (.nat u.toNat) ∧ (u.toNat : F) = y := by
  obtain ⟨n, hlt, rfl, rfl⟩ := TVR_w8_inv htvr
  cases hrep
  let u : UInt8 := UInt8.ofNat n
  have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
  exact ⟨u, by rw [hu], by rw [hu]⟩

omit [DecidableEq F] in
/-- **`UInt16` public result (`.w16` → `.field y`)**: extracts exact `u : UInt16`. -/
theorem result_typed_word_u16 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F} {y : F}
    (htvr : TVR P cert feat heap .w16 w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ u : UInt16, w = .lit (.nat u.toNat) ∧ (u.toNat : F) = y := by
  obtain ⟨n, hlt, rfl, rfl⟩ := TVR_w16_inv htvr
  cases hrep
  let u : UInt16 := UInt16.ofNat n
  have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
  exact ⟨u, by rw [hu], by rw [hu]⟩

omit [DecidableEq F] in
/-- **`UInt32` public result (`.w32` → 4-byte tuple)**: extracts exact `u : UInt32`. -/
theorem result_typed_word_u32 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    {b0 b1 b2 b3 : F}
    (htvr : TVR P cert feat heap .w32 w value)
    (hrep : Aiur.Represents rom heap value (.tuple [.field b0, .field b1, .field b2, .field b3])) :
    ∃ u : UInt32,
      w = .lit (.nat u.toNat) ∧
      isU32Val u.toNat value ∧
      value = .tuple [.field b0, .field b1, .field b2, .field b3] := by
  obtain ⟨n, hw, rfl⟩ := TVR_w32_inv htvr
  have hlt : n < 2 ^ 32 := isU32Val_lt hw
  obtain ⟨n0, n1, n2, n3, h0, h1, h2, h3, hpack, hvEq⟩ := hw
  subst hvEq
  cases hrep with
  | tuple items =>
    cases items with | cons r0 t1 =>
    cases t1 with | cons r1 t2 =>
    cases t2 with | cons r2 t3 =>
    cases t3 with | cons r3 t4 =>
    cases t4
    cases r0; cases r1; cases r2; cases r3
    let u : UInt32 := UInt32.ofNat n
    have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
    refine ⟨u, by rw [hu], ?_, rfl⟩
    rw [hu]
    exact ⟨n0, n1, n2, n3, h0, h1, h2, h3, hpack, rfl⟩

omit [DecidableEq F] in
/-- **`UInt64` public result (`.w64` → 8-byte tuple)**: extracts exact `u : UInt64`. -/
theorem result_typed_word_u64 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    {b0 b1 b2 b3 b4 b5 b6 b7 : F}
    (htvr : TVR P cert feat heap .w64 w value)
    (hrep : Aiur.Represents rom heap value
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7])) :
    ∃ u : UInt64,
      w = .lit (.nat u.toNat) ∧
      isU64Val u.toNat value ∧
      value = .tuple [.field b0, .field b1, .field b2, .field b3,
                      .field b4, .field b5, .field b6, .field b7] := by
  obtain ⟨n, hw, rfl⟩ := TVR_w64_inv htvr
  have hlt : n < 2 ^ 64 := isU64Val_lt hw
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, hvEq⟩ := hw
  subst hvEq
  cases hrep with
  | tuple items =>
    cases items with | cons r0 t1 =>
    cases t1 with | cons r1 t2 =>
    cases t2 with | cons r2 t3 =>
    cases t3 with | cons r3 t4 =>
    cases t4 with | cons r4 t5 =>
    cases t5 with | cons r5 t6 =>
    cases t6 with | cons r6 t7 =>
    cases t7 with | cons r7 t8 =>
    cases t8
    cases r0; cases r1; cases r2; cases r3; cases r4; cases r5; cases r6; cases r7
    let u : UInt64 := UInt64.ofNat n
    have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
    refine ⟨u, by rw [hu], ?_, rfl⟩
    rw [hu]
    exact ⟨n0, n1, n2, n3, n4, n5, n6, n7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩

omit [DecidableEq F] in
/-- **Field-represented fixed-width word result (`retR.isFieldNat = true`, `retR.fieldBound ≤ width.size`)**:
covers `.w8`, `.w16`, and bounded `.nat (2^32)` / `.nat (2^16)` / `.nat (2^8)`. -/
theorem result_typed_word_field {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    {heap : Heap F} {retR : Rep} {width : Src.Width} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {y : F}
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    (htvr : TVR P cert feat heap retR w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ n : Nat, n < width.size ∧ n < natLimit ∧ w = .lit (.nat n) ∧ (n : F) = y := by
  obtain ⟨n, hsm, hlt, rfl, rfl⟩ := htvr.fieldNat_inv hfn
  cases hrep
  exact ⟨n, lt_of_lt_of_le hsm hbd, hlt, rfl, rfl⟩

end WordResults

/-- **Accepted Goldilocks fixed-width `Word` claim (with stuck-source disjunct)**:
for any `width : Src.Width` whose lowered export rep is field-represented with
`retR.fieldBound ≤ width.size` (e.g. `.w8`, `.w16`, or `.nat width.size` for `w8`/`w16`/`w32`),
proves `y.val < width.size` and source observation `some (.nat y.val)`. -/
theorem typed_accepted_word_backward {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[i]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    y.val < width.size ∧
      ((∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
          Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
        ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck) := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hltW, hltN, rfl, hy⟩ := result_typed_word_field hfn hbd htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hltN
  refine ⟨by rw [hval]; exact hltW, ?_⟩
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted Goldilocks fixed-width `Word` claim, under `NeverStuck`.** -/
theorem typed_accepted_word_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[i]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    y.val < width.size ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨hlt, hdisj⟩ :=
    typed_accepted_word_backward hf hnc hlow prepared hw hexp hret hfn hbd acc hcov
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **Accepted Goldilocks fixed-width `Word` claim (`typed_accepted_word`), with NO escape
disjunct** (discharging `NeverStuck` from `Progress.checkShape`). -/
theorem typed_accepted_word {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[i]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    y.val < width.size ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  typed_accepted_word_sound hf hnc hlow prepared hw hexp hret hfn hbd acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-! ## 4. Flat `Nat`-Tuple / `QualityMetrics`-Shaped Struct Results & Claims -/

section NatTupleResults

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- **Flat `Nat`-tuple public result (`Prog::D<d>::<ctor>(y₀, …, yₖ₋₁)`)**:
covers `Prod Nat Nat`, `QualityMetrics`-shaped flat structs of `Nat`/`UInt8`/`UInt16` fields,
and any acyclic multi-field struct with raw field payloads. -/
theorem result_typed_natTuple {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    (hnd : (objCtorNames P).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} (hget : P.ctors[idx]? = some entry)
    {d : Nat} {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    {ys : List F}
    (htvr : TVR P cert feat heap (.data d) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct (dataQName d) (ctorNameOf idx entry.key) (ys.map Aiur.Value.field))) :
    ∃ (c : Fir.CtorInfo) (ns : List Nat),
      w = .ctor c (ns.map fun n => .lit (.nat n)) ∧
      c.key = entry.key ∧
      ns.length = ys.length ∧
      (∀ n ∈ ns, n < natLimit) ∧
      ys = ns.map Nat.cast := by
  cases hrep with
  | construct items =>
    obtain ⟨_, c, _, idx', entry', _, _, _, _, hget', hkey', _, _, hfields, rfl, heq⟩ :=
      TVR_data_construct_inv htvr
    have hname : ctorNameOf idx' entry'.key = ctorNameOf idx entry.key := by
      rw [hkey']
      exact (Value.construct.inj heq).2.1.symm
    have hws : _ = _ := (Value.construct.inj heq).2.2
    obtain ⟨_, hEntryEq⟩ := ctorNameOf_inj_of_nodup hnd hget' hget hname
    have hckey : c.key = entry.key := hkey'.symm.trans (congrArg Lam.CtorInfo.key hEntryEq)
    rw [hws] at items
    obtain ⟨ns, hlen, hns, rfl, hys⟩ := TVRDataFields_allFields_inv hfields items
    exact ⟨c, ns, rfl, hckey, hlen, hns, hys⟩

end NatTupleResults

private theorem map_val_eq_of_natCast {ys : List G} {ns : List Nat}
    (hns : ∀ n ∈ ns, n < natLimit) (hys : ys = ns.map Nat.cast) :
    ys.map ZMod.val = ns := by
  subst hys
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, val_natCast_lt (hns n List.mem_cons_self)]
    rw [ih (fun m hm => hns m (List.mem_cons_of_mem _ hm))]

/-- **Accepted Goldilocks flat `Nat`-tuple claim (with stuck-source disjunct)**:
reads back a flat struct (`Prod Nat Nat`, `QualityMetrics`, etc.) directly at `SrcEval`. -/
theorem typed_accepted_natTuple_backward {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {d : Nat} (hret : lp.exportReps[i]? = some (.data d))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId} {ys : List G}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (dataQName d) (ctorNameOf idx entry.key) (ys.map Aiur.Value.field)))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (obsNatTuple cid (ys.map ZMod.val))) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = .data d := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨ci, ms, rfl, hci, _, hms, hys⟩ :=
    result_typed_natTuple (typedLowerProgram_inv hlow).2.1 hget htvr hrep
  have hyvals : ys.map ZMod.val = ms := map_val_eq_of_natCast hms hys
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, by rw [hyvals]; exact Eq.trans hobs (obsV_natTuple (hci.trans hkey) ms)⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted Goldilocks flat `Nat`-tuple claim, under `NeverStuck`.** -/
theorem typed_accepted_natTuple_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {d : Nat} (hret : lp.exportReps[i]? = some (.data d))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId} {ys : List G}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (dataQName d) (ctorNameOf idx entry.key) (ys.map Aiur.Value.field)))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (obsNatTuple cid (ys.map ZMod.val)) := by
  rcases typed_accepted_natTuple_backward hf hnc hlow prepared hw hexp hret hget hkey acc hcov with
    h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **Accepted Goldilocks flat `Nat`-tuple claim (`typed_accepted_natTuple`), with NO escape
disjunct** (discharging `NeverStuck` via `Progress.checkShape`). -/
theorem typed_accepted_natTuple {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {d : Nat} (hret : lp.exportReps[i]? = some (.data d))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId} {ys : List G}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (dataQName d) (ctorNameOf idx entry.key) (ys.map Aiur.Value.field)))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (obsNatTuple cid (ys.map ZMod.val)) :=
  typed_accepted_natTuple_sound hf hnc hlow prepared hw hexp hret hget hkey acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-! ## 5. `Option Nat` and `Option (Nat-Tuple)` (`Option QualityMetrics`) Results & Claims -/

section OptionResults

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- **`Option.none` public result (`Prog::D<dOpt>::<none>()`)**. -/
theorem result_typed_option_none {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    (hnd : (objCtorNames P).Nodup)
    {idxNone : Nat} {noneEntry : Lam.CtorInfo} (hgetNone : P.ctors[idxNone]? = some noneEntry)
    {dOpt : Nat} {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    (htvr : TVR P cert feat heap (.data dOpt) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct (dataQName dOpt) (ctorNameOf idxNone noneEntry.key) [])) :
    ∃ c : Fir.CtorInfo, w = .ctor c [] ∧ c.key = noneEntry.key := by
  have h := result_typed_natTuple (ys := []) hnd hgetNone htvr hrep
  obtain ⟨c, ns, rfl, hckey, hlen, _, _⟩ := h
  cases ns with
  | nil => exact ⟨c, rfl, hckey⟩
  | cons _ _ => simp at hlen

omit [DecidableEq F] in
/-- **`Option.some n` public result (`Prog::D<dOpt>::<some>(y)`)**. -/
theorem result_typed_optionNat_some {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    (hnd : (objCtorNames P).Nodup)
    {idxSome : Nat} {someEntry : Lam.CtorInfo} (hgetSome : P.ctors[idxSome]? = some someEntry)
    {dOpt : Nat} {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    {y : F}
    (htvr : TVR P cert feat heap (.data dOpt) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct (dataQName dOpt) (ctorNameOf idxSome someEntry.key) [.field y])) :
    ∃ (c : Fir.CtorInfo) (n : Nat),
      n < natLimit ∧ w = .ctor c [.lit (.nat n)] ∧ c.key = someEntry.key ∧ (n : F) = y := by
  have h := result_typed_natTuple (ys := [y]) hnd hgetSome htvr hrep
  obtain ⟨c, ns, rfl, hckey, hlen, hns, hys⟩ := h
  cases ns with
  | nil => simp at hlen
  | cons n rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hys
      exact ⟨c, n, hns n List.mem_cons_self, rfl, hckey, hys.symm⟩

omit [DecidableEq F] in
/-- **`Option.some (tuple)` public result
(`Prog::D<dOpt>::<some>(Prog::D<dTup>::<mk>(y₀, …, yₖ₋₁))`)**:
inline unboxed `Option (Prod Nat Nat)` / `Option QualityMetrics`! -/
theorem result_typed_optionTuple_some {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {feat : Features} (hnd : (objCtorNames P).Nodup)
    {idxSome idxTup : Nat} {someEntry tupEntry : Lam.CtorInfo}
    (hgetSome : P.ctors[idxSome]? = some someEntry)
    (hgetTup : P.ctors[idxTup]? = some tupEntry)
    {dOpt dTup : Nat} {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    {ys : List F}
    (htvr : TVR P cert feat heap (.data dOpt) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct (dataQName dOpt) (ctorNameOf idxSome someEntry.key)
        [.construct (dataQName dTup) (ctorNameOf idxTup tupEntry.key)
          (ys.map Aiur.Value.field)])) :
    ∃ (cOpt cTup : Fir.CtorInfo) (ns : List Nat),
      w = .ctor cOpt [.ctor cTup (ns.map fun n => .lit (.nat n))] ∧
      cOpt.key = someEntry.key ∧
      cTup.key = tupEntry.key ∧
      ns.length = ys.length ∧
      (∀ n ∈ ns, n < natLimit) ∧
      ys = ns.map Nat.cast := by
  cases hrep with
  | construct items =>
    obtain ⟨_, cOpt, _, idx', entry', _, _, _, _, hget', hkey', _, _, hfields, rfl, heq⟩ :=
      TVR_data_construct_inv htvr
    have hname : ctorNameOf idx' entry'.key = ctorNameOf idxSome someEntry.key := by
      rw [hkey']
      exact (Value.construct.inj heq).2.1.symm
    have hws : _ = _ := (Value.construct.inj heq).2.2
    obtain ⟨_, hEntryEq⟩ := ctorNameOf_inj_of_nodup hnd hget' hgetSome hname
    have hcOptKey : cOpt.key = someEntry.key :=
      hkey'.symm.trans (congrArg Lam.CtorInfo.key hEntryEq)
    rw [hws] at items
    cases hfields with
    | nil => cases items
    | consPtr _ _ _ _ =>
      cases items with
      | cons hHead _ => exact absurd hHead represents_ptr_not_construct
    | consInline _ hHeadTvr hTailFields =>
      cases items with
      | cons hHeadRep hTailRep =>
        cases hTailFields with
        | nil =>
          cases hTailRep
          cases hHeadRep with
          | construct tupItems =>
            obtain ⟨_, _, cTup, _, idxT', entryT', _, _, _, _, _, hgetT', hkeyT', hnmT', _, _,
              htupFields, rfl⟩ := TVR_construct_data_inv hHeadTvr
            have hnameT : ctorNameOf idxT' entryT'.key = ctorNameOf idxTup tupEntry.key := by
              rw [hkeyT']; exact hnmT'
            obtain ⟨_, hTupEntryEq⟩ := ctorNameOf_inj_of_nodup hnd hgetT' hgetTup hnameT
            have hcTupKey : cTup.key = tupEntry.key :=
              hkeyT'.symm.trans (congrArg Lam.CtorInfo.key hTupEntryEq)
            obtain ⟨ns, hlen, hns, rfl, hys⟩ := TVRDataFields_allFields_inv htupFields tupItems
            exact ⟨cOpt, cTup, ns, rfl, hcOptKey, hcTupKey, hlen, hns, hys⟩
        | consInline _ _ _ => cases hTailRep
        | consPtr _ _ _ _ => cases hTailRep

end OptionResults

/-- Public result tag for an `Option (Nat-Tuple)` output (`none` or `some ys`). -/
inductive OptionTupleResult (F : Type) where
  | none
  | some (fields : List F)
  deriving DecidableEq, Repr

/-- Map an `OptionTupleResult G` to its public Aiur `Value G`. -/
def OptionTupleResult.toAiurValue (dOpt dTup idxNone idxSome idxTup : Nat)
    (noneKey someKey tupKey : Key.CtorKey) : OptionTupleResult G → Aiur.Value G
  | .none => .construct (dataQName dOpt) (ctorNameOf idxNone noneKey) []
  | .some ys =>
    .construct (dataQName dOpt) (ctorNameOf idxSome someKey)
      [.construct (dataQName dTup) (ctorNameOf idxTup tupKey) (ys.map Aiur.Value.field)]

/-- Map an `OptionTupleResult G` to its expected `Sem.Obs` observation. -/
def OptionTupleResult.toObs (noneCid someCid tupCid : Src.CId) : OptionTupleResult G → Sem.Obs
  | .none => .ctor noneCid []
  | .some ys => .ctor someCid [obsNatTuple tupCid (ys.map ZMod.val)]

/-- **Accepted Goldilocks `Option Nat` claim (both `none` and `some y`, NO escape disjunct).** -/
theorem typed_accepted_optionNat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dOpt : Nat} (hret : lp.exportReps[i]? = some (.data dOpt))
    {idxNone idxSome : Nat} {noneEntry someEntry : Lam.CtorInfo} {noneCid someCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    {as : List G} {res : Option G}
    (acc : Accepted prepared i (as.map Value.field)
      (match res with
       | none => .construct (dataQName dOpt) (ctorNameOf idxNone noneEntry.key) []
       | some y => .construct (dataQName dOpt) (ctorNameOf idxSome someEntry.key) [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v =
        some (match res with
              | none => .ctor noneCid []
              | some y => .ctor someCid [.nat y.val]) := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = .data dOpt := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · cases res with
    | none =>
      obtain ⟨ci, rfl, hci⟩ := result_typed_option_none (typedLowerProgram_inv hlow).2.1
        hgetNone htvr hrep
      exact ⟨k, v, hrun, Eq.trans hobs (obs_ctor_nil (hci.trans hkeyNone))⟩
    | some y =>
      obtain ⟨ci, n, hn, rfl, hci, hy⟩ := result_typed_optionNat_some
        (typedLowerProgram_inv hlow).2.1 hgetSome htvr hrep
      have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hn
      exact ⟨k, v, hrun, by
        dsimp only; rw [hval]
        exact Eq.trans hobs (obsV_option_some_nat (hci.trans hkeySome) n)⟩
  · exact absurd hstuck (hp k)

/-- **Accepted Goldilocks `Option (Nat-Tuple)` claim (with stuck-source disjunct)**:
supports `Option (Prod Nat Nat)` and `Option QualityMetrics`-shaped outputs! -/
theorem typed_accepted_optionTuple_backward {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dOpt dTup : Nat} (hret : lp.exportReps[i]? = some (.data dOpt))
    {idxNone idxSome idxTup : Nat} {noneEntry someEntry tupEntry : Lam.CtorInfo}
    {noneCid someCid tupCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    (hgetTup : f.fir.ctors[idxTup]? = some tupEntry) (hkeyTup : tupEntry.key = .src tupCid)
    {as : List G} {res : OptionTupleResult G}
    (acc : Accepted prepared i (as.map Value.field)
      (res.toAiurValue dOpt dTup idxNone idxSome idxTup noneEntry.key someEntry.key tupEntry.key))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (res.toObs noneCid someCid tupCid)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = .data dOpt := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · cases res with
    | none =>
      obtain ⟨ci, rfl, hci⟩ := result_typed_option_none (typedLowerProgram_inv hlow).2.1
        hgetNone htvr hrep
      exact Or.inl ⟨k, v, hrun, Eq.trans hobs (obs_ctor_nil (hci.trans hkeyNone))⟩
    | some ys =>
      obtain ⟨cOpt, cTup, ms, rfl, hcOpt, hcTup, _, hms, hys⟩ :=
        result_typed_optionTuple_some (typedLowerProgram_inv hlow).2.1
          hgetSome hgetTup htvr hrep
      have hyvals : ys.map ZMod.val = ms := map_val_eq_of_natCast hms hys
      exact Or.inl ⟨k, v, hrun, by
        simp only [OptionTupleResult.toObs, hyvals]
        exact Eq.trans hobs (obsV_option_some_tuple (hcOpt.trans hkeySome) (hcTup.trans hkeyTup) ms)⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted Goldilocks `Option (Nat-Tuple)` claim, under `NeverStuck`.** -/
theorem typed_accepted_optionTuple_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dOpt dTup : Nat} (hret : lp.exportReps[i]? = some (.data dOpt))
    {idxNone idxSome idxTup : Nat} {noneEntry someEntry tupEntry : Lam.CtorInfo}
    {noneCid someCid tupCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    (hgetTup : f.fir.ctors[idxTup]? = some tupEntry) (hkeyTup : tupEntry.key = .src tupCid)
    {as : List G} {res : OptionTupleResult G}
    (acc : Accepted prepared i (as.map Value.field)
      (res.toAiurValue dOpt dTup idxNone idxSome idxTup noneEntry.key someEntry.key tupEntry.key))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (res.toObs noneCid someCid tupCid) := by
  rcases typed_accepted_optionTuple_backward hf hnc hlow prepared hw hexp hret
      hgetNone hkeyNone hgetSome hkeySome hgetTup hkeyTup acc hcov with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **Accepted Goldilocks `Option (Nat-Tuple)` claim (`typed_accepted_optionTuple`),
with NO escape disjunct** (discharging `NeverStuck` via `Progress.checkShape`). -/
theorem typed_accepted_optionTuple {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dOpt dTup : Nat} (hret : lp.exportReps[i]? = some (.data dOpt))
    {idxNone idxSome idxTup : Nat} {noneEntry someEntry tupEntry : Lam.CtorInfo}
    {noneCid someCid tupCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    (hgetTup : f.fir.ctors[idxTup]? = some tupEntry) (hkeyTup : tupEntry.key = .src tupCid)
    {as : List G} {res : OptionTupleResult G}
    (acc : Accepted prepared i (as.map Value.field)
      (res.toAiurValue dOpt dTup idxNone idxSome idxTup noneEntry.key someEntry.key tupEntry.key))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (res.toObs noneCid someCid tupCid) :=
  typed_accepted_optionTuple_sound hf hnc hlow prepared hw hexp hret
    hgetNone hkeyNone hgetSome hkeySome hgetTup hkeyTup acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-- **Polyvariantly specialized `Option (Nat-Tuple)` end-to-end Goldilocks claim
(`poly_typed_accepted_optionTuple`)**: composes `PolySpec` with `result_typed_optionTuple_some`
so a program using multiple instantiations of `Option` / `Prod` (returning e.g.
`Option (Prod Nat Nat)`) proves its unspecialized `SrcEval` observation with zero escape disjunct. -/
theorem poly_typed_accepted_optionTuple
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {plan : PolyPlan} {P' : Fir.Program}
    (hspec : specializeFir f.fir plan = .ok P')
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P' cert = true)
    (hlow : TypedLower.lowerProgram P' cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dOpt dTup : Nat} (hret : lp.exportReps[i]? = some (.data dOpt))
    {idxNone idxSome idxTup : Nat} {noneEntry someEntry tupEntry : Lam.CtorInfo}
    {noneCid someCid tupCid : Src.CId}
    (hgetNone : P'.ctors[idxNone]? = some noneEntry)
    (hkeyNone : plan.instMap.eraseKey noneEntry.key = .src noneCid)
    (hgetSome : P'.ctors[idxSome]? = some someEntry)
    (hkeySome : plan.instMap.eraseKey someEntry.key = .src someCid)
    (hgetTup : P'.ctors[idxTup]? = some tupEntry)
    (hkeyTup : plan.instMap.eraseKey tupEntry.key = .src tupCid)
    {as : List G} {res : OptionTupleResult G}
    (acc : Accepted prepared i (as.map Value.field)
      (res.toAiurValue dOpt dTup idxNone idxSome idxTup noneEntry.key someEntry.key tupEntry.key))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (res.toObs noneCid someCid tupCid) := by
  obtain ⟨g', value, heap, rom, ns, w', _, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    poly_typed_accepted_source_backward hf hspec hnc hlow prepared hw hexp acc
  have hretEq : repOf P' cert (scanFeatures P') (cert.fn g').ret = .data dOpt := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · cases res with
    | none =>
      obtain ⟨ci, rfl, hci⟩ := result_typed_option_none (typedLowerProgram_inv hlow).2.1
        hgetNone htvr hrep
      have herase : erasePolyVal plan.instMap (.ctor ci []) =
          .ctor (plan.instMap.eraseCtorInfo ci) [] := by rw [erasePolyVal_ctor]; rfl
      have hobsW : Fir.obsV (erasePolyVal plan.instMap (.ctor ci [])) = some (.ctor noneCid []) := by
        rw [herase]
        exact obs_ctor_nil (show (plan.instMap.eraseCtorInfo ci).key = .src noneCid by
          simp [PolyInstMap.eraseCtorInfo, hci, hkeyNone])
      exact ⟨k, v, hrun, Eq.trans hobs hobsW⟩
    | some ys =>
      obtain ⟨cOpt, cTup, ms, rfl, hcOpt, hcTup, _, hms, hys⟩ :=
        result_typed_optionTuple_some (typedLowerProgram_inv hlow).2.1
          hgetSome hgetTup htvr hrep
      have hyvals : ys.map ZMod.val = ms := map_val_eq_of_natCast hms hys
      have herase : erasePolyVal plan.instMap
          (.ctor cOpt [.ctor cTup (ms.map fun n => .lit (.nat n))]) =
          .ctor (plan.instMap.eraseCtorInfo cOpt)
            [.ctor (plan.instMap.eraseCtorInfo cTup) (ms.map fun n => .lit (.nat n))] := by
        rw [erasePolyVal_ctor, List.map_cons, List.map_nil, erasePolyVal_ctor,
          erasePolyVal_map_natLits]
      have hobsW : Fir.obsV (erasePolyVal plan.instMap
          (.ctor cOpt [.ctor cTup (ms.map fun n => .lit (.nat n))])) =
          some (.ctor someCid [obsNatTuple tupCid ms]) := by
        rw [herase]
        exact obsV_option_some_tuple
          (show (plan.instMap.eraseCtorInfo cOpt).key = .src someCid by
            simp [PolyInstMap.eraseCtorInfo, hcOpt, hkeySome])
          (show (plan.instMap.eraseCtorInfo cTup).key = .src tupCid by
            simp [PolyInstMap.eraseCtorInfo, hcTup, hkeyTup]) ms
      exact ⟨k, v, hrun, by simp only [OptionTupleResult.toObs, hyvals]; exact Eq.trans hobs hobsW⟩
  · exact absurd hstuck (hp k)

/-! ## 6. `List UInt8` & `ByteArray` Outputs via `TypedBackward` + `WitnessIO` -/

/-- ROM-level representation of a `List UInt8` stored in dedicated enum `enumName` (`Prog::D<dList>`),
mirroring `WitnessIO.DataByteListRel` on the public circuit `Aiur.ROM F`. -/
inductive DataByteListRomRel {F : Type} [Field F] (enumName nilCtor consCtor : String)
    (rom : Aiur.ROM F) : List UInt8 → Aiur.Value F → Prop where
  | nil : DataByteListRomRel enumName nilCtor consCtor rom [] (.construct enumName nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {addr : F} {tailEnc : Aiur.Value F}
      (inRom : (addr, tailEnc) ∈ rom.entries)
      (tailTy : tailEnc.type = .enum enumName)
      (tail : DataByteListRomRel enumName nilCtor consCtor rom bs tailEnc) :
      DataByteListRomRel enumName nilCtor consCtor rom (b :: bs)
        (.construct enumName consCtor [.field (b.toNat : F), .ptr (.enum enumName) addr])

/-- Structural certificate that `cert.data? dList` is a 2-constructor byte list (`nil` / `cons`)
with unboxed `.w8` head and pointer-linked `.data dList` recursive tail. -/
structure DataByteListDecl (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (feat : Features)
    (dList : Nat) (idxNil idxCons : Nat) (nilEntry consEntry : Lam.CtorInfo)
    (nilCid consCid : Src.CId) : Prop where
  atNil : P.ctors[idxNil]? = some nilEntry
  keyNil : nilEntry.key = .src nilCid
  atCons : P.ctors[idxCons]? = some consEntry
  keyCons : consEntry.key = .src consCid
  decl : ∃ (D : IxCC.Shape.DataDecl Key.CtorKey) (shHead shTail : IxCC.Shape.Shape),
    cert.data? dList = some D ∧
    D.ctors = [(nilEntry.key, []), (consEntry.key, [shHead, shTail])] ∧
    repOf P cert feat shHead = .w8 ∧
    repOf P cert feat shTail = .data dList ∧
    dataFieldNeedsPtr P cert feat dList (.data dList) = true

/-- Structural certificate that `dBA` (`ByteArray.mk`) wraps `dArr` (`Array.mk`) wrapping
`dList` (`List UInt8`) inline without pointer indirection at the acyclic outer layers. -/
structure DataByteArrayDecl (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (feat : Features)
    (dBA dArr dList : Nat) (idxBaMk idxArrMk idxNil idxCons : Nat)
    (baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo)
    (baMkCid arrMkCid nilCid consCid : Src.CId) : Prop where
  atBaMk : P.ctors[idxBaMk]? = some baMkEntry
  keyBaMk : baMkEntry.key = .src baMkCid
  atArrMk : P.ctors[idxArrMk]? = some arrMkEntry
  keyArrMk : arrMkEntry.key = .src arrMkCid
  baDecl : ∃ (DBA : IxCC.Shape.DataDecl Key.CtorKey) (shArr : IxCC.Shape.Shape),
    cert.data? dBA = some DBA ∧
    DBA.ctors = [(baMkEntry.key, [shArr])] ∧
    repOf P cert feat shArr = .data dArr ∧
    dataFieldNeedsPtr P cert feat dBA (.data dArr) = false
  arrDecl : ∃ (DArr : IxCC.Shape.DataDecl Key.CtorKey) (shList : IxCC.Shape.Shape),
    cert.data? dArr = some DArr ∧
    DArr.ctors = [(arrMkEntry.key, [shList])] ∧
    repOf P cert feat shList = .data dList ∧
    dataFieldNeedsPtr P cert feat dArr (.data dList) = false
  noPtrBA : dataIsPtr P cert feat dBA = false
  noPtrArr : dataIsPtr P cert feat dArr = false
  listDecl : DataByteListDecl P cert feat dList idxNil idxCons nilEntry consEntry nilCid consCid

private theorem dataIsPtr_eq_false_of_fieldNeedsPtr {P : Fir.Program}
    {cert : Fir.Shape.ShapeCert} {feat : Features} {owner d : Nat}
    (h : dataFieldNeedsPtr P cert feat owner (.data d) = true) :
    dataIsPtr P cert feat d = false := by
  unfold dataFieldNeedsPtr at h
  cases hp : dataIsPtr P cert feat d with
  | false => rfl
  | true => simp [hp] at h

private theorem DataByteListDecl.noPtr {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {feat : Features} {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo}
    {nilCid consCid : Src.CId}
    (hdecl : DataByteListDecl P cert feat dList idxNil idxCons nilEntry consEntry nilCid consCid) :
    dataIsPtr P cert feat dList = false := by
  obtain ⟨_, _, _, _, _, _, _, hptr⟩ := hdecl.decl
  exact dataIsPtr_eq_false_of_fieldNeedsPtr hptr

section ByteListResults

variable {F : Type} [Field F] [DecidableEq F]

private theorem ctors_idx_eq_of_nodup {P : Fir.Program}
    (hndKeys : (P.ctors.map (·.key)).Nodup)
    {i j : Nat} {ei ej : Lam.CtorInfo}
    (hi : P.ctors[i]? = some ei) (hj : P.ctors[j]? = some ej)
    (hkey : ei.key = ej.key) : i = j := by
  have hiLt : i < P.ctors.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjLt : j < P.ctors.length := (List.getElem?_eq_some_iff.mp hj).1
  have hmi : (P.ctors.map (·.key))[i]'(by simp [hiLt]) = ei.key := by
    rw [List.getElem_map]
    exact congrArg Lam.CtorInfo.key (List.getElem?_eq_some_iff.mp hi).2
  have hmj : (P.ctors.map (·.key))[j]'(by simp [hjLt]) = ej.key := by
    rw [List.getElem_map]
    exact congrArg Lam.CtorInfo.key (List.getElem?_eq_some_iff.mp hj).2
  have heq : (P.ctors.map (·.key))[i]'(by simp [hiLt]) =
      (P.ctors.map (·.key))[j]'(by simp [hjLt]) := by rw [hmi, hmj, hkey]
  exact (List.Nodup.getElem_inj_iff hndKeys).mp heq

mutual
private def valDepth : Fir.Val → Nat
  | .lit _ | .erased => 0
  | .ctor _ fs => valListDepth fs + 1
private def valListDepth : List Fir.Val → Nat
  | [] => 0
  | v :: vs => valDepth v + valListDepth vs + 1
end

omit [DecidableEq F] in
private theorem result_typed_byteList_aux {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {feat : Features} (hndKeys : (P.ctors.map (·.key)).Nodup)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hdecl : DataByteListDecl P cert feat dList idxNil idxCons nilEntry consEntry nilCid consCid)
    {rom : Aiur.ROM F} {heap : Heap F} :
    ∀ (fuel : Nat) {w : Fir.Val} {value : SourceValue F} {result : Aiur.Value F},
      valDepth w ≤ fuel →
      TVR P cert feat heap (.data dList) w value →
      Aiur.Represents rom heap value result →
      ∃ bs : List UInt8,
        DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) heap bs value ∧
        isValidByteList (bs.map UInt8.toNat) ∧
        DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) rom bs result ∧
        Fir.obsV w = some (obsByteList nilCid consCid bs)
  | 0, w, value, result, hfuel, htvr, _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := TVR_data_noPtr_inv hdecl.noPtr htvr
    rw [hw] at hfuel
    simp [valDepth] at hfuel
  | fuel + 1, w, value, result, hfuel, htvr, hrep => by
    cases w with
    | lit _ | erased =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := TVR_data_noPtr_inv hdecl.noPtr htvr
      cases hw
    | ctor c fs =>
      obtain ⟨D, c', fl, idx', entry', fs', ws', hdata, hctor, atIdx', keyEq', _, _,
        hfields, hwEq, hvEq⟩ := TVR_data_noPtr_inv hdecl.noPtr htvr
      cases hwEq
      subst hvEq
      obtain ⟨D0, shHead, shTail, hdata0, hctors0, hrepHead, hrepTail, hptrTail⟩ := hdecl.decl
      rw [hdata0, Option.some.injEq] at hdata
      subst hdata
      rw [hctors0] at hctor
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hctor
      rcases hctor with ⟨hckey, rfl⟩ | ⟨hckey, rfl⟩
      · -- `nil` constructor
        have hidxEq : idx' = idxNil :=
          ctors_idx_eq_of_nodup hndKeys atIdx' hdecl.atNil (keyEq'.trans hckey)
        subst hidxEq
        cases hfields
        cases hrep with
        | construct items =>
          cases items
          rw [hckey]
          exact ⟨[], .nil, isValidByteList_nil, .nil, obs_ctor_nil (hckey.trans hdecl.keyNil)⟩
      · -- `cons` constructor
        have hidxEq : idx' = idxCons :=
          ctors_idx_eq_of_nodup hndKeys atIdx' hdecl.atCons (keyEq'.trans hckey)
        subst hidxEq
        cases hfields with
        | consPtr hptr _ _ _ =>
          rw [hrepHead] at hptr
          simp [dataFieldNeedsPtr] at hptr
        | consInline _ hHeadTvr hTail1 =>
          rw [hrepHead] at hHeadTvr
          obtain ⟨n, hnLt, rfl, rfl⟩ := TVR_w8_inv hHeadTvr
          let b : UInt8 := UInt8.ofNat n
          have hbNat : b.toNat = n := Nat.mod_eq_of_lt hnLt
          cases hTail1 with
          | consInline hnoPtr _ _ =>
            rw [hrepTail, hptrTail] at hnoPtr
            cases hnoPtr
          | consPtr _ atAddr hTailTvr hTailNil =>
            cases hTailNil
            rw [hrepTail] at hTailTvr
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htvEq⟩ :=
              TVR_data_noPtr_inv hdecl.noPtr hTailTvr
            have hTailValTy := congrArg Value.type htvEq
            simp only [Value.type] at hTailValTy
            cases hrep with
            | construct items =>
              cases items with
              | cons rHead rRest =>
                cases rHead
                cases rRest with
                | cons rTail rEnd =>
                  cases rEnd
                  obtain ⟨stored, romAddr, tailEnc, _, hAtStored, hInRom, hRepStored, rfl⟩ :=
                    represents_ptr_inv rTail
                  rw [atAddr, Option.some.injEq] at hAtStored
                  subst hAtStored
                  have hEncTy := hRepStored.type.symm.trans hTailValTy
                  obtain ⟨bs, hRel, _, hRomRel, hObsTail⟩ :=
                    result_typed_byteList_aux hndKeys hdecl fuel
                      (by simp only [valDepth, valListDepth] at hfuel; omega) hTailTvr hRepStored
                  refine ⟨b :: bs, ?_, isValidByteList_ofUInt8List _, ?_, ?_⟩
                  · rw [hckey, ← hbNat, hTailValTy]
                    exact .cons atAddr hRel
                  · rw [hckey, ← hbNat, hEncTy]
                    exact .cons hInRom hEncTy hRomRel
                  · simp only [Fir.obsV, Fir.obsList, hckey, hdecl.keyCons, hObsTail,
                      obsByteList, hbNat, Option.map_some]

omit [DecidableEq F] in
/-- **Byte-list extraction (`result_typed_byteList`)**:
from `TVR P cert feat heap (.data dList) w value` + `Aiur.Represents rom heap value result`,
structural induction on `w` yields a finite `bs : List UInt8` satisfying:
- `WitnessIO.DataByteListRel` on `heap`;
- `WitnessIO.isValidByteList (bs.map UInt8.toNat)`;
- `DataByteListRomRel` on `rom`;
- `Fir.obsV w = some (obsByteList nilCid consCid bs)`! -/
theorem result_typed_byteList {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    (hndKeys : (P.ctors.map (·.key)).Nodup)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hdecl : DataByteListDecl P cert feat dList idxNil idxCons nilEntry consEntry nilCid consCid)
    {rom : Aiur.ROM F} {heap : Heap F}
    {w : Fir.Val} {value : SourceValue F} {result : Aiur.Value F}
    (htvr : TVR P cert feat heap (.data dList) w value)
    (hrep : Aiur.Represents rom heap value result) :
    ∃ bs : List UInt8,
      DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) heap bs value ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) rom bs result ∧
      Fir.obsV w = some (obsByteList nilCid consCid bs) :=
  result_typed_byteList_aux hndKeys hdecl (valDepth w) (Nat.le_refl _) htvr hrep

omit [DecidableEq F] in
/-- **Canonical `ByteArray` extraction (`result_typed_byteArray`)**:
from `TVR P cert feat heap (.data dBA) w value` + `Aiur.Represents rom heap value result`
(for `ByteArray.mk (Array.mk (bytes : List UInt8))`), extracts `ba : ByteArray` together with
`WitnessIO.DataByteListRel`, `WitnessIO.isValidByteList`, `DataByteListRomRel`, and
`Fir.obsV w = some (obsByteArray baMkCid arrMkCid nilCid consCid ba)`! -/
theorem result_typed_byteArray {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {feat : Features}
    (hndKeys : (P.ctors.map (·.key)).Nodup)
    {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : Nat}
    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
    {baMkCid arrMkCid nilCid consCid : Src.CId}
    (hdecl : DataByteArrayDecl P cert feat dBA dArr dList idxBaMk idxArrMk idxNil idxCons
      baMkEntry arrMkEntry nilEntry consEntry baMkCid arrMkCid nilCid consCid)
    {rom : Aiur.ROM F} {heap : Heap F}
    {w : Fir.Val} {value : SourceValue F} {result : Aiur.Value F}
    (htvr : TVR P cert feat heap (.data dBA) w value)
    (hrep : Aiur.Represents rom heap value result) :
    ∃ (ba : ByteArray) (vList : SourceValue F) (rList : Aiur.Value F),
      value = .construct (dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
        [.construct (dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key) [vList]] ∧
      result = .construct (dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
        [.construct (dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key) [rList]] ∧
      DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) heap ba.data.toList vList ∧
      isValidByteList (ba.data.toList.map UInt8.toNat) ∧
      DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) rom ba.data.toList rList ∧
      Fir.obsV w = some (obsByteArray baMkCid arrMkCid nilCid consCid ba) := by
  obtain ⟨DBA, cBA, flBA, idxBA', entryBA', fsBA, wsBA, hdataBA, hctorBA, atIdxBA', keyEqBA',
    _, _, hfieldsBA, rfl, rfl⟩ := TVR_data_noPtr_inv hdecl.noPtrBA htvr
  obtain ⟨DBA0, shArr, hdataBA0, hctorsBA0, hrepArr, hnoPtrArr⟩ := hdecl.baDecl
  rw [hdataBA0, Option.some.injEq] at hdataBA; subst hdataBA
  rw [hctorsBA0, List.mem_singleton, Prod.mk.injEq] at hctorBA
  obtain ⟨hcBAKey, rfl⟩ := hctorBA
  have hidxBA : idxBA' = idxBaMk :=
    ctors_idx_eq_of_nodup hndKeys atIdxBA' hdecl.atBaMk (keyEqBA'.trans hcBAKey)
  subst hidxBA
  cases hfieldsBA with
  | consPtr hptr _ _ _ => rw [hrepArr, hnoPtrArr] at hptr; cases hptr
  | consInline _ hArrTvr hNilBA =>
    cases hNilBA
    rw [hrepArr] at hArrTvr
    cases hrep with
    | construct itemsBA =>
      cases itemsBA with
      | cons hArrRep hNilRepBA =>
        cases hNilRepBA
        obtain ⟨DArr, cArr, flArr, idxArr', entryArr', fsArr, wsArr, hdataArr, hctorArr,
          atIdxArr', keyEqArr', _, _, hfieldsArr, rfl, rfl⟩ := TVR_data_noPtr_inv hdecl.noPtrArr hArrTvr
        obtain ⟨DArr0, shList, hdataArr0, hctorsArr0, hrepList, hnoPtrList⟩ := hdecl.arrDecl
        rw [hdataArr0, Option.some.injEq] at hdataArr; subst hdataArr
        rw [hctorsArr0, List.mem_singleton, Prod.mk.injEq] at hctorArr
        obtain ⟨hcArrKey, rfl⟩ := hctorArr
        have hidxArr : idxArr' = idxArrMk :=
          ctors_idx_eq_of_nodup hndKeys atIdxArr' hdecl.atArrMk (keyEqArr'.trans hcArrKey)
        subst hidxArr
        cases hfieldsArr with
        | consPtr hptr _ _ _ => rw [hrepList, hnoPtrList] at hptr; cases hptr
        | consInline _ hListTvr hNilArr =>
          cases hNilArr
          rw [hrepList] at hListTvr
          cases hArrRep with
          | construct itemsArr =>
            cases itemsArr with
            | cons hListRep hNilRepArr =>
              cases hNilRepArr
              obtain ⟨bs, hRel, hValid, hRomRel, hObsList⟩ :=
                result_typed_byteList hndKeys hdecl.listDecl hListTvr hListRep
              let ba : ByteArray := ByteArray.mk ⟨bs⟩
              refine ⟨ba, _, _, ?_, ?_, hRel, hValid, hRomRel, ?_⟩
              · rw [hcBAKey, hcArrKey]
              · rw [hcBAKey, hcArrKey]
              · simp only [Fir.obsV, Fir.obsList, hcBAKey, hdecl.keyBaMk, hcArrKey,
                  hdecl.keyArrMk, hObsList, obsByteArray, ba, Option.map_some]

end ByteListResults

/-- **Accepted Goldilocks `List UInt8` claim (`typed_accepted_byteList`), with NO escape
disjunct**: connects an accepted typed Goldilocks circuit directly to `WitnessIO.DataByteListRel`,
`WitnessIO.dataByteListDecode`, `DataByteListRomRel`, and `SrcEval` observation `obsByteList`. -/
theorem typed_accepted_byteList {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hret : lp.exportReps[i]? = some (.data dList))
    (hdecl : DataByteListDecl f.fir cert (scanFeatures f.fir) dList idxNil idxCons
      nilEntry consEntry nilCid consCid)
    {as : List G} {result : Aiur.Value G}
    (acc : Accepted prepared i (as.map Value.field) result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ (bs : List UInt8) (heap : Heap G) (rom : Aiur.ROM G) (value : SourceValue G),
      DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) heap bs value ∧
      dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) ZMod.val heap (bs.length + 1) value = some bs ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) rom bs result ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (obsByteList nilCid consCid bs) := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = .data dList := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  obtain ⟨bs, hRel, hValid, hRomRel, hObsW⟩ :=
    result_typed_byteList (typedLowerProgram_inv hlow).1 hdecl htvr hrep
  have hDec : dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
      (ctorNameOf idxCons consEntry.key) ZMod.val heap (bs.length + 1) value = some bs :=
    dataByteListDecode_complete (by decide : 256 ≤ Aiur.Library.U32.Goldilocks.modulus)
      hRel (Nat.lt_succ_self _)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact ⟨bs, heap, rom, value, hRel, hDec, hValid, hRomRel, k, v, hrun, Eq.trans hobs hObsW⟩
  · exact absurd hstuck (hp k)

/-- **Accepted Goldilocks `ByteArray` claim (`typed_accepted_byteArray`), with NO escape
disjunct**: connects an accepted typed Goldilocks circuit returning `ByteArray` directly to
`WitnessIO.DataByteListRel`, `WitnessIO.dataByteListDecode`, `DataByteListRomRel`, and
`SrcEval` observation `obsByteArray`. -/
theorem typed_accepted_byteArray {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : Nat}
    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
    {baMkCid arrMkCid nilCid consCid : Src.CId}
    (hret : lp.exportReps[i]? = some (.data dBA))
    (hdecl : DataByteArrayDecl f.fir cert (scanFeatures f.fir) dBA dArr dList
      idxBaMk idxArrMk idxNil idxCons baMkEntry arrMkEntry nilEntry consEntry
      baMkCid arrMkCid nilCid consCid)
    {as : List G} {result : Aiur.Value G}
    (acc : Accepted prepared i (as.map Value.field) result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ (ba : ByteArray) (heap : Heap G) (rom : Aiur.ROM G) (vList : SourceValue G)
      (rList : Aiur.Value G),
      result = .construct (dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
        [.construct (dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key) [rList]] ∧
      DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) heap ba.data.toList vList ∧
      dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) ZMod.val heap (ba.data.toList.length + 1) vList =
          some ba.data.toList ∧
      isValidByteList (ba.data.toList.map UInt8.toNat) ∧
      DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
        (ctorNameOf idxCons consEntry.key) rom ba.data.toList rList ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v =
          some (obsByteArray baMkCid arrMkCid nilCid consCid ba) := by
  obtain ⟨value, heap, rom, ns, w, hns, hargs, hrepGet, htvr, hrep, hsrc⟩ :=
    typed_accepted_source_backward hf hnc hlow prepared hw hexp acc
  have hretEq : repOf f.fir cert (scanFeatures f.fir) (cert.fn g).ret = .data dBA := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  obtain ⟨ba, vList, rList, _, hrEq, hRel, hValid, hRomRel, hObsW⟩ :=
    result_typed_byteArray (typedLowerProgram_inv hlow).1 hdecl htvr hrep
  have hDec : dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
      (ctorNameOf idxCons consEntry.key) ZMod.val heap (ba.data.toList.length + 1) vList =
        some ba.data.toList :=
    dataByteListDecode_complete (by decide : 256 ≤ Aiur.Library.U32.Goldilocks.modulus)
      hRel (Nat.lt_succ_self _)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact ⟨ba, heap, rom, vList, rList, hrEq, hRel, hDec, hValid, hRomRel, k, v, hrun,
      Eq.trans hobs hObsW⟩
  · exact absurd hstuck (hp k)

end IxCC.AiurBackend.TypedClaimExt

