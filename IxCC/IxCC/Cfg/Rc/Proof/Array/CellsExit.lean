import IxCC.Cfg.Rc.Proof.Array.CellsValue
import IxCC.Rt.Rc.Proof.Readback.Source
import IxCC.Rt.Rc.Proof.Readback.Structural

/-! # Reading a result back in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

At `Own.Heap true` a natural from `2^63` on is a counted leaf cell of the owned heap or, for a
literal, a static leaf cell outside it (`CellWord`). The machine observation of a result word is
`Rt.readbackBig`, which reads a `Nat` word as an immediate or a limb cell and recurses with
itself into constructor fields and boxed array elements. `readbackBig_toFir_cells` states that on
a ready unified heap whose static cells hold (`StaticNatCells`) the machine observation of a
value's word is the observation of the value's denotation (`Own.toFir`, then `Fir.readback`), at
every type the value has (`Readback.SourceTree`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady UnifiedLiveCell arrElemRel ElemKind elemAddr
  truncate_of_lt)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)
open IxCC.Sem (Obs)

/-! ## Denotations of field lists, in either mode -/

theorem toFirList_rel_nc {nc : Bool} {H : Own.Heap nc} {fuel : Nat} :
    ∀ {values : List Own.RVal} {logical : List Fir.Val},
      Own.toFirList H fuel values = some logical →
      Sem.Forall2 (fun v w => Own.toFir H fuel v = some w) values logical
  | [], logical, h => by
    simp only [Own.toFirList, Option.some.injEq] at h; subst logical; exact .nil
  | v :: vs, logical, h => by
    cases hv : Own.toFir H fuel v with
    | none => simp [Own.toFirList, hv] at h
    | some w =>
      cases ht : Own.toFirList H fuel vs with
      | none => simp [Own.toFirList, hv, ht] at h
      | some ws =>
        simp only [Own.toFirList, hv, ht, Option.some.injEq] at h
        subst logical
        exact .cons hv (toFirList_rel_nc ht)

theorem toFirList_length_nc {nc : Bool} {H : Own.Heap nc} {k : Nat} :
    ∀ {vs : List Own.RVal} {fs : List Fir.Val}, Own.toFirList H k vs = some fs →
      fs.length = vs.length
  | [], fs, h => by simp [Own.toFirList] at h; subst h; rfl
  | v :: vs, fs, h => by
    simp only [Own.toFirList] at h
    split at h
    · rename_i w ws _ hws
      simp only [Option.some.injEq] at h
      subst h
      simp [toFirList_length_nc hws]
    · cases h

/-- The fields of a cell, read back at their types, are the readback of their denotations. -/
theorem fields_readback_nc {nc : Bool} {H : Own.Heap nc} {k : Nat} {F : FoTy × Nat → Option Obs} :
    ∀ (tys : List FoTy) (fields : List Own.RVal) (j₀ : Nat), tys.length = fields.length →
      (∀ (j : Nat) (t : FoTy) (f : Own.RVal), tys[j]? = some t → fields[j]? = some f →
        F (t, j₀ + j) = (Own.toFir H k f).bind Fir.readback) →
      (tys.zipIdx j₀).mapM F = (Own.toFirList H k fields).bind Fir.readbackList
  | [], [], _, _, _ => by simp [Own.toFirList, Fir.readbackList]
  | t :: tys, f :: fields, j₀, hlen, hfs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := hfs 0 t f rfl rfl
    have ih := fields_readback_nc tys fields (j₀ + 1) hlen fun j t' f' ht hf => by
      rw [show j₀ + 1 + j = j₀ + (j + 1) by omega]
      exact hfs (j + 1) t' f' (by simpa using ht) (by simpa using hf)
    rw [List.zipIdx_cons, List.mapM_cons]
    simp only [Nat.add_zero] at h0
    rw [h0, ih]
    simp only [Own.toFirList]
    cases hf : Own.toFir H k f with
    | none => simp
    | some fv =>
      cases hfs' : Own.toFirList H k fields with
      | none => simp
      | some fvs =>
        simp only [Option.bind_some, Fir.readbackList]
        cases Fir.readback fv <;> cases Fir.readbackList fvs <;> rfl

/-- The logical values of a packed array cell's fields read back as the cell's raw values. -/
theorem packed_readbackList_nc {nc : Bool} {addresses : AddressMap} {H : Own.Heap nc}
    {fuel : Nat} {width : X86.Width} {fields : List Own.RVal} {xs : List Word}
    (related : Rt.Proof.ListRel (arrElemRel addresses (.packed width)) fields xs) :
    ∀ {logical : List Fir.Val}, Own.toFirList H fuel fields = some logical →
      Fir.readbackList logical = some (xs.map fun x => .nat x.toNat) := by
  induction related with
  | nil =>
    intro logical h
    simp only [Own.toFirList, Option.some.injEq] at h
    subst h
    rfl
  | @cons field x fields xs hfield _ ih =>
    intro logical h
    obtain ⟨n, rfl, hlt, rfl⟩ := hfield
    cases tail : Own.toFirList H fuel fields with
    | none => simp [Own.toFirList, Own.toFir, tail] at h
    | some rest =>
      simp only [Own.toFirList, Own.toFir, tail, Option.some.injEq] at h
      subst h
      have hle : 2 ^ width.bits ≤ 2 ^ 64 := by cases width <;> decide
      have hn : (UInt64.ofNat n).toNat = n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hle)]
      simp [Fir.readbackList, Fir.readback, ih tail, hn]

/-- A counted constructor cell read back with `Rt.readbackBig` at its inductive. -/
theorem readbackBig_cell_header {sig : Sig} {fuel : Nat} {m : Memory}
    {i n cls tag rc : Nat} {w : Word} {tys : List FoTy}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (Rt.header n cls tag rc))
    (hn : n < 256) (hcls : cls < 256) (ht : tag < 65536) (hr : rc < 2 ^ 32)
    (hc : sig.ctor? i tag = some tys) (hl : tys.length = n) (hpos : 0 < n) :
    Rt.readbackBig sig (fuel + 1) m (.ind i) w =
      (tys.zipIdx.mapM fun (t, j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => Rt.readbackBig sig fuel m t v
        | .error _ => none).map (.ctor tag) := by
  conv => lhs; unfold Rt.readbackBig
  simp [hw, hh, Rt.Rc.header_scan hn hcls ht hr, Rt.Rc.header_tag hn hcls ht hr, hc, hl, hpos]
  rfl

/-! ## The readback theorem -/

/-- Every live cell under a constructor other than the reserved array key (arrays and naturals' leaf
cells) has no scalar field. -/
def ScannedCtors {nc : Bool} (H : Own.Heap nc) : Prop :=
  ∀ l refs mode body, H.cell? l = some (.live refs mode body) → body.ctor.key ≠ .arr →
    body.ctor.nscalar = 0

/-- **Reading back a value of the cell layout.** On a ready unified heap at `Heap true` whose static
leaf cells hold, a value `v` with word `w` (`CellWord`: an immediate, the address of an owned
cell, or the address of a static leaf cell of a literal) whose denotation has the tree type `ty`
reads back, through `Rt.readbackBig`, as the observation of its denotation. Naturals of any size
are read: a counted leaf cell (`natBody n`) and a static one both give `.nat n`, in the result
itself, in a constructor field or in a boxed array element. -/
theorem readbackBig_toFir_cells {table : List Lam.CtorInfo} {sig : Sig}
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (scanned : ScannedCtors H) {S : StaticSet} (hS : StaticNatCells mem S) :
    ∀ fuel {ty : FoTy} {v : Own.RVal} {logical : Fir.Val} {source target : Obs} {w : Word},
      Own.toFir H fuel v = some logical →
      Rc.Procs.Readback.SourceTree table sig ty logical source target →
      CellWord addresses S v w →
      Rt.readbackBig sig fuel mem ty w = (Own.toFir H fuel v).bind Fir.readback := by
  -- the values that are not locations, at any fuel
  have imm : ∀ fuel {ty : FoTy} {v : Own.RVal} {logical : Fir.Val} {source target : Obs}
      {w : Word}, (∀ l, v ≠ .loc l) → Own.toFir H fuel v = some logical →
      Rc.Procs.Readback.SourceTree table sig ty logical source target →
      CellWord addresses S v w →
      Rt.readbackBig sig fuel mem ty w = (Own.toFir H fuel v).bind Fir.readback := by
    intro fuel ty v logical source target w hnl hto tree hrep
    cases v with
    | loc l => exact absurd rfl (hnl l)
    | lit l =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
      rcases hrep with hrep | ⟨n', hv, _, hs⟩
      · simpa [Own.toFir, Fir.readback] using readbackBig_nat_small hrep
      · cases hv
        simp [Own.toFir, Fir.readback, Rt.readbackBig, hS.readbackNatWord hs]
    | erased =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      cases tree
    | ctor0 c =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst logical
      have hrep' : valueWord addresses (.ctor0 c) = some w := by
        rcases hrep with h | ⟨_, h, _, _⟩
        · exact h
        · cases h
      cases tree with
      | ctor hkey _ hsig _ hforest =>
        cases hforest
        obtain ⟨harity, htag, rfl⟩ := Rc.Procs.Readback.ctor0_rep hrep'
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        simp [Rt.readbackBig_ctor0 ht hsig, Own.toFir, Fir.readback, hkey, harity,
          Fir.readbackList]
      | arr hkey hforest =>
        cases hforest
        obtain ⟨_, htag, rfl⟩ := Rc.Procs.Readback.ctor0_rep hrep'
        have ht : c.tag < Rt.natLimit := Nat.lt_of_le_of_lt htag (by decide)
        rw [Rt.readbackBig_arr_odd (Rt.odd_word (Rt.ctor0Word_toNat ht)).1]
        simp [Own.toFir, Fir.readback, hkey, Fir.readbackList]
  intro fuel
  induction fuel with
  | zero =>
    intro ty v logical source target w hto tree hrep
    cases v with
    | loc _ => simp [Own.toFir] at hto
    | _ => exact imm 0 (fun _ h => by cases h) hto tree hrep
  | succ fuel ih =>
    intro ty v logical source target w hto tree hrep
    cases v with
    | lit _ | erased | ctor0 _ => exact imm _ (fun _ h => by cases h) hto tree hrep
    | loc location =>
      have hw : addresses location = some w := by
        rcases hrep with h | ⟨_, h, _, _⟩
        · exact h
        · cases h
      rw [Own.toFir_succ_loc] at hto ⊢
      cases hcell : H.cell? location with
      | none => rw [hcell] at hto; cases hto
      | some cell =>
        cases cell with
        | dead => rw [hcell] at hto; cases hto
        | live refs mode body =>
          rw [hcell] at hto
          dsimp only at hto ⊢
          cases hnat : Own.natCellAt true mode body with
          | some n =>
            rw [hnat] at hto
            dsimp only at hto ⊢
            simp only [Option.some.injEq] at hto; subst hto
            cases tree
            obtain ⟨hb, _⟩ := Own.natCell?_eq_some (m := mode) hnat
            obtain ⟨_, slot, _, _, ha, n', cap, limbs, hb', hleaf, _⟩ :=
              ready.idle.live_nat hcell (by rw [hb]; rfl)
            have hn : n' = n := by
              have := congrArg Own.Body.fields (hb'.symm.trans hb)
              simpa [Own.natBody] using this
            subst hn
            have hweq : slot.address = w := Option.some.inj (ha.symm.trans hw)
            subst hweq
            rw [hleaf.readbackBig]
            rfl
          | none =>
            rw [hnat] at hto
            dsimp only at hto ⊢
            obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp hto
            have hrel := toFirList_rel_nc hfs
            cases tree with
            | ctor hkey _ hsig _ forest =>
              have hneArr : body.ctor.key ≠ .arr := by rw [hkey]; intro h; cases h
              obtain ⟨_, slot, _, _, ha, _, physical⟩ := ready.idle.live_ctor hcell hneArr
              have hsc : body.ctor.nscalar = 0 := scanned location refs mode body hcell hneArr
              have hweq : slot.address = w := Option.some.inj (ha.symm.trans hw)
              subst hweq
              obtain ⟨hcls, hn, ht⟩ := Rt.Rc.Gen.classOf_lt physical.layout
              have hr := physical.bounded
              unfold Rt.Rc.maxCount at hr
              have hlen : body.fields.length = body.ctor.nobj := by
                have := physical.arity; omega
              have hpos : 0 < body.ctor.nobj := by
                have := (Rt.Rc.Gen.layoutOf_bounds physical.layout).1; omega
              have htyLen : _ = body.fields.length := forest.length.trans hrel.length.symm
              rw [readbackBig_cell_header (Rt.Proof.cell_even physical.aligned)
                (Rc.Procs.Readback.live_header physical) (by omega) (by omega) (by omega)
                (by omega) hsig (htyLen.trans hlen) hpos]
              rw [fields_readback_nc (H := H) (k := fuel) _ body.fields 0 htyLen
                fun j t u ht hu => ?_]
              · have len := toFirList_length_nc hfs
                have arity : body.ctor.arity = body.fields.length := by
                  simp only [Fir.CtorInfo.arity]; omega
                simp [hfs, Fir.readback, hkey, len, arity]
              · obtain ⟨word, hvalW, hmemW⟩ := physical.scanned hu
                  (by have := (List.getElem?_eq_some_iff.mp hu).1; omega)
                simp only [Nat.zero_add]
                have loaded : mem.read64? (slot.address + UInt64.ofNat (8 + 8 * j)) = .ok word :=
                  hmemW.read64
                rw [loaded]
                obtain ⟨lf, hlf, htoF⟩ := hrel.get hu
                obtain ⟨sf, tf, subtree⟩ := forest.get j t lf ht hlf
                exact ih htoF subtree (.inl hvalW)
            | @arr t _ _ _ _ hkey forest =>
              obtain ⟨_, slot, _, _, ha, hcellU⟩ := ready.idle.live_slot hcell
              have hweq : slot.address = w := Option.some.inj (ha.symm.trans hw)
              subst hweq
              cases hcellU with
              | ctor hk _ _ => exact absurd hkey hk
              | nat n hbody _ _ hleaf _ =>
                subst hbody
                rw [Own.natCellAt_mode true mode .dyn, Own.natCellAt_true, Own.natCell?_natBody hleaf.ge] at hnat
                cases hnat
              | arr _ hne k _ cap xs hac hwords =>
                have hfsLen : fs.length = body.fields.length := toFirList_length_nc hfs
                have hxlen : xs.length = body.fields.length := hwords.length_eq.symm
                have hsize : (UInt64.ofNat xs.length).toNat = xs.length := by
                  have := hac.shell.payload_le
                  have := hac.shell.fit
                  have := hac.shell.size_le
                  have : cap ≤ k.bytes * cap := Nat.le_mul_of_pos_left cap k.bytes_pos
                  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                have htag := (k.header_fields hac.shell.cls_hi hac.shell.refs_pos
                  hac.shell.refs_le).2.2.1
                have hk : Rt.arrayKindOfTag
                    ((k.header slot.cls refs >>> 16) &&& 0xFFFF).toNat = some k := by
                  rw [htag]; exact Rt.arrayKindOfTag_tag k
                have hs : mem.read64? (slot.address + 8) = .ok (UInt64.ofNat xs.length) :=
                  hac.shell.size_word.read64
                rw [Rt.readbackBig_arr_even (Rt.Proof.cell_even hac.shell.aligned)
                  hac.shell.header_word.read64]
                cases k with
                | boxed =>
                  rw [Rt.arrCell_boxed hk hs, hsize, hxlen]
                  unfold Rt.wordElems
                  rw [fields_readback_nc (H := H) (k := fuel) _ body.fields 0 (by simp)
                    fun j t' u ht hu => ?_]
                  · simp [hfs, Fir.readback, hkey]
                  · have htt : t' = t := (List.mem_replicate.mp (List.mem_of_getElem? ht)).2
                    subst htt
                    obtain ⟨x, hx, hux⟩ := hwords.get hu
                    obtain ⟨hjx, hxj⟩ := List.getElem?_eq_some_iff.mp hx
                    have loaded : mem.read64? (slot.address +
                        UInt64.ofNat (Rt.Rc.Array.arrayPayloadOffset + 8 * j)) = .ok x := by
                      have hread := (hac.elems j hjx).toWordAt.read64
                      rw [hxj] at hread
                      change mem.read? .w64 _ = _
                      simpa [elemAddr, ElemKind.bytes, ElemKind.width, X86.Width.bytes] using hread
                    simp only [Nat.zero_add]
                    rw [loaded]
                    obtain ⟨lf, hlf, htoF⟩ := hrel.get hu
                    have hj : j < fs.length := (List.getElem?_eq_some_iff.mp hlf).1
                    obtain ⟨_, _, subtree⟩ := forest.get j t' lf (by simp [hj]) hlf
                    exact ih htoF subtree (.inl hux)
                | packed width =>
                  obtain ⟨x0, hx0, hr0⟩ := hwords.get (List.getElem?_eq_getElem hne)
                  obtain ⟨n0, hn0, _, _⟩ := hr0
                  obtain ⟨lf, hlf, htoF⟩ := hrel.get (List.getElem?_eq_getElem hne)
                  rw [hn0] at htoF
                  simp only [Own.toFir, Option.some.injEq] at htoF
                  subst htoF
                  have h0 : 0 < fs.length := (List.getElem?_eq_some_iff.mp hlf).1
                  obtain ⟨_, _, subtree⟩ := forest.get 0 t _ (by simp [h0]) hlf
                  cases subtree
                  rw [Rt.arrCell_packed hk hs, hsize,
                    Rt.packedElems_of_reads xs 0 fun i hi => ?_]
                  · simp [hfs, Fir.readback, hkey, packed_readbackList_nc hwords hfs]
                  · have hread := (hac.elems i hi).read
                    rw [truncate_of_lt (hac.fits _ (List.getElem_mem hi))] at hread
                    simpa [elemAddr, ElemKind.bytes, ElemKind.width] using hread

end IxCC.Cfg.Rc.Proof.Array.Cells
