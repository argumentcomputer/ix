import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.Cfg.Rc.Proof.Array.CellsUniq
import IxCC.BigNat.Proof.NatEntry

/-! # The limbs of a counted leaf cell (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The pieces of `Rt.NatCells.leafCountedStmts` that write one cell: the limbs a literal stores
(`limbImms n n` is the canonical limbs of `n`, `litLimbs`), the limb stores into a fresh cell
(`limbStores_exec`) and the size store that makes it an array cell of its limbs
(`arrCell_of_sizeStore`). `forM_emit_run` and `body_at` read emitted statements back. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes maxClass)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower

/-! ## Emitted statements -/

theorem forM_emit_run :
    ∀ (ss : List Lir.Stmt) (st : St),
      (ss.forM emit).run st = .ok ((), { st with acc := ss.reverse ++ st.acc })
  | [], _ => rfl
  | s :: ss, st => by
    have hstep : ((s :: ss).forM emit).run st = (ss.forM emit).run { st with acc := s :: st.acc } :=
      rfl
    rw [hstep, forM_emit_run ss]
    simp

/-- The statement at an index of a block body given as a list. -/
theorem body_at {B : Lir.Block} {pre post : List Lir.Stmt} {s : Lir.Stmt} {i : Nat}
    (h : B.body.toList = pre ++ s :: post) (hi : i = pre.length) :
    ∃ hpos : i < B.body.size, B.body[i]'hpos = s := by
  subst hi
  have h1 : B.body.toList[pre.length]? = some s := by rw [h]; simp
  rw [Array.getElem?_toList] at h1
  exact Array.getElem?_eq_some_iff.mp h1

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
      simp only [Lir.execList, Lir.Stmt.exec, limbAddr_eval hc ctx, Lir.Arg.eval,
        Option.bind_eq_bind, Option.bind_some, hwr]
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
      unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
      unfold arrayPayloadOffset at h1
      omega)

theorem elemsFit_w64 (xs : List Word) : ElemsFit (.packed .w64) xs :=
  fun x _ => x.toNat_lt

end IxCC.Cfg.Rc.Proof.Array.Cells
