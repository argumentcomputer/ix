import IxCC.Cfg.Rc.Proof.Array.CellsLitAlloc
import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.BigNat.Proof.NatEntry

/-! # The cell of a big `Nat` literal (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The pieces of `Rt.NatCells.natLitCells` that concern one cell: the limbs it stores
(`limbImms n n` is the canonical limbs of `n`, `litLimbs`), the limb stores into a fresh cell
(`limbStores_exec`), the size store that makes it an array cell of its limbs
(`arrCell_of_sizeStore`), and the count store of `markStatic` that makes it a static leaf cell
of `n` (`staticCell_of_mark`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap Slot storeCount storeCount_bytes storeCount_word
  storeCount_frame countAddress)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes maxClass)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## The limbs of a literal -/

theorem limbImms_eq : ∀ fuel n : Nat, Rt.NatCells.limbImms fuel n =
    (NatRep.limbsFuel fuel n).map fun l => Lir.Arg.imm (UInt64.ofNat l)
  | 0, _ => rfl
  | fuel + 1, n => by
    by_cases h : n = 0
    · simp [Rt.NatCells.limbImms, NatRep.limbsFuel, h]
    · simp [Rt.NatCells.limbImms, NatRep.limbsFuel, h, limbImms_eq fuel, NatRep.limbBase]

/-- The canonical limbs of `n` as words, least significant first. -/
def litLimbs (n : Nat) : List Word := (NatRep.toLimbs n).toList

theorem limbImms_self (n : Nat) : Rt.NatCells.limbImms n n = (litLimbs n).map .imm := by
  rw [limbImms_eq, litLimbs, NatRep.toList_toLimbs, List.map_map]
  rfl

theorem litLimbs_wf (n : Nat) : IxCC.BigNat.WF (litLimbs n).toArray := by
  rw [litLimbs, Array.toArray_toList]
  exact IxCC.BigNat.NatEntry.wf_toLimbs n

theorem litLimbs_val (n : Nat) : IxCC.BigNat.toNat (litLimbs n).toArray = n := by
  rw [litLimbs, Array.toArray_toList]
  exact IxCC.BigNat.NatEntry.toNat_toLimbs n

theorem litLimbs_length (n : Nat) : (litLimbs n).length = (NatRep.limbsOf n).length := by
  rw [litLimbs, NatRep.toList_toLimbs, List.length_map]

/-! ## The statements -/

/-- The limb stores of `Rt.NatCells.leafCountedStmts` from index `k` on. -/
def limbStores (c : VReg) (las : List Lir.Arg) (k : Nat) : List Lir.Stmt :=
  (las.zipIdx k).map fun (l, i) =>
    .store .w64 { base := some (.v c), disp := Rt.Rc.Array.arrayPayloadOffset + 8 * i } l

theorem limbStores_cons (c : VReg) (a : Lir.Arg) (las : List Lir.Arg) (k : Nat) :
    limbStores c (a :: las) k =
      .store .w64 { base := some (.v c), disp := Rt.Rc.Array.arrayPayloadOffset + 8 * k } a ::
        limbStores c las (k + 1) := rfl

theorem limbStores_noCall (c : VReg) (las : List Lir.Arg) (k : Nat) :
    ∀ s ∈ limbStores c las k, s.isCall = false := by
  intro s hs
  simp only [limbStores, List.mem_map] at hs
  obtain ⟨_, _, rfl⟩ := hs
  rfl

theorem leafStmts_eq (alloc : Fir.FunId) (c : VReg) (ls : List Lir.Arg) :
    Rt.NatCells.leafStmts alloc c ls =
      .call [c] alloc [.imm (UInt64.ofNat ls.length)] :: (limbStores c ls 0 ++
        [.store .w64 { base := some (.v c), disp := Rt.Rc.Array.arraySizeOffset }
          (.imm (UInt64.ofNat ls.length)), Rt.NatCells.markStatic c]) := by
  simp [Rt.NatCells.leafStmts, Rt.NatCells.leafCountedStmts, limbStores]

/-! ## Executing the stores -/

theorem limbAddr_eval {ρ : Lir.Env} {c : VReg} {u : Word} (hc : ρ[c]? = some u) (ctx : Word)
    (i : Nat) :
    Lir.Addr.eval ρ ctx
        { base := some (.v c), disp := (Rt.Rc.Array.arrayPayloadOffset : Int) + 8 * (i : Int) } =
      some (elemAddr u (.packed .w64) i) := by
  have hd : ((Rt.Rc.Array.arrayPayloadOffset : Int) + 8 * (i : Int)) =
      Int.ofNat (arrayPayloadOffset + 8 * i) := by
    rw [Int.ofNat_eq_natCast]; omega
  simp only [Lir.Addr.eval, hc, hd, IxCC.Rt.Rc.Array.dispWord_ofNat]
  simp [elemAddr, ElemKind.bytes, X86.Width.bytes]

/-- **The limb stores** of `ws` from index `xs.length` on, into a cell shell holding `xs`: each
store succeeds, the shell is kept and the cell then holds `xs ++ ws`; only the cell's bytes
change. -/
theorem limbStores_exec {ρ : Lir.Env} {c : VReg} {u : Word} (hc : ρ[c]? = some u) (ctx : Word)
    {refs cls cap size : Nat} :
    ∀ (ws xs : List Word) (m : Memory),
      ArrShell m u refs cls cap (.packed .w64) size → Elems m u (.packed .w64) xs →
      xs.length + ws.length ≤ cap →
      ∃ m', Lir.execList ρ m ctx (limbStores c (ws.map .imm) xs.length) = some (ρ, m') ∧
        ArrShell m' u refs cls cap (.packed .w64) size ∧ Elems m' u (.packed .w64) (xs ++ ws) ∧
        MemFrame m m' (CellBytes u cls)
  | [], xs, m, hs, he, _ => ⟨m, rfl, hs, by simpa using he, MemFrame.refl _ _⟩
  | x :: ws, xs, m, hs, he, hlen => by
    have hroom : xs.length < cap := by simp at hlen; omega
    obtain ⟨hja, hjb⟩ := hs.elem_toNat hroom
    have hfit := hs.fit
    have hkb : (ElemKind.packed .w64).bytes = 8 := rfl
    rw [hkb] at hja hjb
    have hja' : (elemAddr u (.packed .w64) xs.length).toNat =
        u.toNat + (arrayPayloadOffset + 8 * xs.length) := hja
    let m1 := m.write .w64 (elemAddr u (.packed .w64) xs.length) x
    have hfr1 : MemFrame m m1 (Span (elemAddr u (.packed .w64) xs.length).toNat 8) :=
      MemFrame.write m .w64 (elemAddr u (.packed .w64) xs.length) x
        (by rw [hja']; simp [X86.Width.bytes]; omega)
    have hs1 : ArrShell m1 u refs cls cap (.packed .w64) size := hfr1.arrShell hs
      (fun y h1 h2 hy => by
        unfold Span at hy; rw [hja'] at hy; unfold arrayPayloadOffset at hy; omega)
    have hv1 : ValAt m1 (elemAddr u (.packed .w64) xs.length) .w64 x := by
      apply valAt_write
      exact hs.readable_at (off := arrayPayloadOffset + (ElemKind.packed .w64).bytes * xs.length)
        (n := 8) (by rw [hkb]; omega)
    have he1 : Elems m1 u (.packed .w64) (xs ++ [x]) := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hix : i = xs.length
      · subst hix; rw [List.getElem_append_right (by omega)]; simpa using hv1
      · have hi' : i < xs.length := by omega
        rw [List.getElem_append_left hi']
        obtain ⟨hia, hib⟩ := hs.elem_toNat (j := i) (by omega)
        rw [hkb] at hia hib
        exact hfr1.valAt (he i hi') (by rw [hia]; simp [X86.Width.bytes]; omega)
          (fun y h1 h2 hy => by
            unfold Span at hy; rw [hja'] at hy; rw [hia] at h1 h2
            simp [X86.Width.bytes] at h2; omega)
    have hwr : m.write? .w64 (elemAddr u (.packed .w64) xs.length) x = .ok m1 :=
      hs.write_ok (off := arrayPayloadOffset + (ElemKind.packed .w64).bytes * xs.length)
        (w := .w64) (by rw [hkb]; simp [X86.Width.bytes]; omega) x
    obtain ⟨m', hx, hs', he', hfr'⟩ := limbStores_exec hc ctx ws (xs ++ [x]) m1 hs1 he1
      (by simp at hlen ⊢; omega)
    have hl : (xs ++ [x]).length = xs.length + 1 := by simp
    rw [hl] at hx
    refine ⟨m', ?_, hs', by simpa using he', ?_⟩
    · rw [List.map_cons, limbStores_cons]
      simp only [Lir.execList, Lir.Stmt.exec, limbAddr_eval hc ctx, Lir.Arg.eval, Option.bind_eq_bind,
        Option.bind_some, hwr]
      exact hx
    · refine (hfr1.mono fun y hy => ?_).trans hfr'
      unfold Span at hy; rw [hja'] at hy; unfold CellBytes; unfold arrayPayloadOffset at hy hjb
      omega

/-- **The size store** over a cell shell holding `xs`: an array cell of `xs`. -/
theorem arrCell_of_sizeStore {m : Memory} {u : Word} {refs cls cap size : Nat} {k : ElemKind}
    {xs : List Word} (hs : ArrShell m u refs cls cap k size) (he : Elems m u k xs)
    (hlen : xs.length ≤ cap) (hfits : ElemsFit k xs) :
    ArrCell (m.write .w64 (u + 8) (UInt64.ofNat xs.length)) u refs cls cap k xs := by
  have hfit := hs.fit
  have h24 := hs.classBytes_ge_24
  have h8 := hs.off8
  have hfr := MemFrame.write m .w64 (u + 8) (UInt64.ofNat xs.length)
    (by rw [h8]; simp [X86.Width.bytes]; omega)
  refine ⟨⟨hs.aligned, hs.nonzero, hs.cls_lo, hs.cls_hi, hs.refs_pos, hs.refs_le, hs.fit,
      hlen, hs.cap_fit, ?_, ?_, ?_, ?_⟩, ?_, hfits⟩
  · intro j hj; simpa [X86.Memory.write] using hs.access j hj
  · exact hfr.wordAt hs.header_word (by omega)
      (fun y h1 h2 hy => by unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; omega)
  · exact wordAt_write64 (fun i hi => hs.size_word.readable i hi)
  · exact hfr.wordAt hs.cap_word (by rw [hs.off16]; omega)
      (fun y h1 h2 hy => by
        unfold Span at hy; rw [h8] at hy; rw [hs.off16] at h1 h2; simp [X86.Width.bytes] at hy
        omega)
  · exact hfr.elems hs he hlen (fun y h1 h2 hy => by
      unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; unfold arrayPayloadOffset at h1
      omega)

theorem elemsFit_w64 (xs : List Word) : ElemsFit (.packed .w64) xs :=
  fun x _ => x.toNat_lt

/-! ## The static mark -/

/-- The header word of a cell of class `cls` and one reference with the immortal count stored. -/
theorem header_of_mark {m : Memory} {u : Word} {cls : Nat}
    (hw : WordAt m u ((ElemKind.packed .w64).header cls 1)) (hc : cls < 256)
    (hfit : u.toNat + 8 < 2 ^ 63) :
    WordAt (storeCount m u (UInt64.ofNat Rt.immortalRc)) u
      (IxCC.Rt.header 0 cls IxCC.Rt.bigNatTag IxCC.Rt.immortalRc) where
  bytes i hi := by
    have h4 : (u + 4).toNat = u.toNat + 4 := countAddress (by omega)
    have ht : X86.ELFRodata.tagLimbArray < 65536 := by decide
    have hto := IxCC.Rt.Rc.header_toNat (scan := 0) (rc := 0) (by decide) hc ht (by decide)
    have hto' := IxCC.Rt.Rc.header_toNat (scan := 0) (rc := Rt.immortalRc) (by decide) hc ht
      (by decide)
    have htag : IxCC.Rt.bigNatTag = X86.ELFRodata.tagLimbArray := rfl
    have hold : (ElemKind.packed .w64).header cls 1 =
        IxCC.Rt.header 0 cls X86.ELFRodata.tagLimbArray 0 := rfl
    rw [htag]
    by_cases hlow : i < 4
    · have hout := (storeCount_frame m u (UInt64.ofNat Rt.immortalRc) (by omega)).outside
        (u + UInt64.ofNat i) (by rw [addr_toNat (by omega)]; omega)
      rw [hout, hw.bytes i hi]
      apply UInt8.toNat_inj.mp
      rw [byte_of_shift _ _ (by omega), byte_of_shift _ _ (by omega), hold, hto, hto']
      unfold Rt.immortalRc
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
    · have hai : u + UInt64.ofNat i = (u + 4) + UInt64.ofNat (i - 4) := by
        apply UInt64.toNat_inj.mp
        rw [addr_toNat (by omega), addr_toNat (by omega), h4]
        omega
      rw [hai, storeCount_bytes m u (UInt64.ofNat Rt.immortalRc) (by omega)]
      apply UInt8.toNat_inj.mp
      rw [byte_of_shift _ _ (by omega), byte_of_shift _ _ (by omega)]
      have hrc' : (UInt64.ofNat Rt.immortalRc).toNat = Rt.immortalRc := by
        unfold Rt.immortalRc; decide
      rw [hrc', hto']
      unfold Rt.immortalRc
      rcases (show i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl | rfl | rfl | rfl <;> omega
  readable i hi := by simpa [storeCount, X86.Memory.write] using hw.readable i hi

/-- **The count store of `markStatic`** makes an array cell of the canonical limbs of `n` with one
reference a static leaf cell of `n`. -/
theorem staticCell_of_mark {m : Memory} {u : Word} {cls cap n : Nat}
    (h : ArrCell m u 1 cls cap (.packed .w64) (litLimbs n)) (hn : 2 ^ 63 ≤ n) :
    StaticNatCell (storeCount m u (UInt64.ofNat Rt.immortalRc)) u (litLimbs n) n := by
  have hs := h.shell
  have hfit := hs.fit
  have h24 := hs.classBytes_ge_24
  have hp := hs.payload_le
  have hsz := hs.size_le
  have hkb : (ElemKind.packed .w64).bytes = 8 := rfl
  rw [hkb] at hp
  have hfr := storeCount_frame m u (UInt64.ofNat Rt.immortalRc) (by omega)
  have hframe : MemFrame m (storeCount m u (UInt64.ofNat Rt.immortalRc))
      (Span (u.toNat + 4) 4) :=
    ⟨hfr.readable, hfr.writable, fun a ha => hfr.outside a (by unfold Span at ha; omega)⟩
  have hcap := hs.cap_lt
  have hcls := hs.cls_hi
  refine
    { aligned := hs.aligned
      nonzero := hs.nonzero
      fit := by
        have := Nat.mul_le_mul_left 8 hsz
        omega
      count := by
        apply valAt_write
        exact hs.readable_at (off := 4) (n := 4) (by omega)
      size_word := storeCount_word hs.size_word (by omega) (by rw [hs.off8]; omega)
        (by rw [hs.off8]; omega)
      elems := hframe.elems hs h.elems hsz (fun y h1 h2 hy => by
        unfold Span at hy; unfold arrayPayloadOffset at h1; omega)
      wf := litLimbs_wf n
      val := litLimbs_val n
      ge := by unfold Own.natCellMin; omega
      header_word := ⟨cls, by unfold maxClass at hcls; omega,
        header_of_mark hs.header_word (by unfold maxClass at hcls; omega) (by omega)⟩
      cap_word := ⟨UInt64.ofNat cap, by rw [toNat_ofNat_lt (by omega)]; exact hsz,
        storeCount_word hs.cap_word (by omega) (by rw [hs.off16]; omega)
          (by rw [hs.off16]; omega)⟩ }

end IxCC.Cfg.Rc.Proof.Array.Cells
