import IxCC.Rt.Rc.Array.Proof.OpsCopySlice
import IxCC.Rt.Rc.Array.Proof.OpsGrow

/-! # List conversion, specified (packed arrays)

A list is read from memory (`ListAt mem w es cells`): an odd word ends it; an even word is a
`cons` cell whose head word is at `+8` and whose tail is at `+16`. For a packed kind each head is
the immediate `boxImm x = 2x + 1` of an element `x < 2⁶³` (the value word of a `Nat` literal on
the counted route). Both conversions borrow their argument (design: `ofList`, `toList` read it).

| procedure | path | theorem | charges |
| --- | --- | --- | --- |
| `ofList (.packed w)` | the two passes | `ofList_packed` | `2n + 3` |
| `ofList k` (any kind) | refused | `ofList_refuses` | clock `n + 3` |

The cells of the list lie apart from the allocator (`SrcApart`, 24 bytes each), so neither the
allocation nor the stores into the fresh cell touch them. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr)
open IxCC.X86 (Memory)
open Ops

/-! ## Lists in memory -/

/-- The immediate of a scalar `x < 2⁶³`: `2x + 1`. -/
def boxImm (x : Word) : Word := UInt64.ofNat (2 * x.toNat + 1)

theorem boxImm_shr {x : Word} (h : x.toNat < 2 ^ 63) :
    BinOp.eval .shr .w64 (boxImm x) (UInt64.ofNat 1) = some x := by
  unfold boxImm
  rw [binOp_shr64 _ 1 (by decide) (by omega), Nat.shiftRight_eq_div_pow]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_ofNat_lt (by omega)]
  omega

/-- The list at `w`, read from memory, with head words `es` and cells `cells`. -/
inductive ListAt (mem : Memory) : Word → List Word → List Word → Prop
  | nil {w : Word} (hw : Cond.holds .tnz .w64 w 1 = true) : ListAt mem w [] []
  | cons {w e next : Word} {es cells : List Word} (hw : Cond.holds .tnz .w64 w 1 = false)
      (hfit : w.toNat + 24 < 2 ^ 63) (he : WordAt mem (w + 8) e) (hn : WordAt mem (w + 16) next)
      (hrest : ListAt mem next es cells) : ListAt mem w (e :: es) (w :: cells)

theorem ListAt.length_eq {mem : Memory} {w : Word} {es cells : List Word}
    (h : ListAt mem w es cells) : cells.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

/-- A list none of whose cells' head and tail words is touched. -/
theorem MemFrame.listAt {m m' : Memory} {t : Nat → Prop} (h : MemFrame m m' t) {w : Word}
    {es cells : List Word} (hl : ListAt m w es cells)
    (hout : ∀ c ∈ cells, ∀ x, c.toNat + 8 ≤ x → x < c.toNat + 24 → ¬ t x) :
    ListAt m' w es cells := by
  induction hl with
  | nil hw => exact .nil hw
  | @cons w e next es cells hw hfit he hn hrest ih =>
    have h8 : (w + 8).toNat = w.toNat + 8 := addr_toNat (a := w) (i := 8) (by omega)
    have h16 : (w + 16).toNat = w.toNat + 16 := addr_toNat (a := w) (i := 16) (by omega)
    have ho := hout w List.mem_cons_self
    refine .cons hw hfit ?_ ?_ (ih (fun c hc => hout c (List.mem_cons_of_mem _ hc)))
    · exact h.wordAt he (by rw [h8]; omega)
        (fun x h1 h2 => ho x (by rw [h8] at h1; omega) (by rw [h8] at h2; omega))
    · exact h.wordAt hn (by rw [h16]; omega)
        (fun x h1 h2 => ho x (by rw [h16] at h1; omega) (by rw [h16] at h2; omega))

/-! ## `ofList` -/

/-- Pass 1 of `ofList`: the length. -/
theorem ofList_count {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (ofList t k)) {mem : Memory} {ctx l : Word} :
    ∀ (es cells : List Word) (cur : Word) (m : Nat) (e : Env), ListAt mem cur es cells →
      m + es.length < 2 ^ 64 → e[0]? = some l → e[1]? = some cur →
      e[2]? = some (UInt64.ofNat m) →
      ∃ e' : Env, e'[0]? = some l ∧ e'[2]? = some (UInt64.ofNat (m + es.length)) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) es.length
          (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e' } :: rest)) := by
  intro es cells cur m e hl
  induction hl generalizing m e with
  | nil hw =>
    intro _ h0 h1 h2
    refine ⟨e, h0, by simpa using h2, fun rest => ?_⟩
    exact star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hw (evalArgs_nil _)
      rfl rfl (.refl _)
  | @cons w ehd next es cells hw hfit he hn hrest ih =>
    intro hm h0 h1 h2
    have hm' : m + 1 + es.length < 2 ^ 64 := by simp at hm; omega
    have hnext : loadWord mem .w64 .zero (w + 16) = some next := wordAt_load64 hn
    obtain ⟨e', h0', h2', hstar⟩ := ih (m + 1)
      ((((e.insert 3 next).insert 4 (UInt64.ofNat (m + 1))).insert 1 next).insert 2
        (UInt64.ofNat (m + 1))) hm' (by env_lookup) (by env_lookup) (by env_lookup)
    refine ⟨e', h0', by rw [h2', show m + 1 + es.length = m + (ehd :: es).length by simp; omega],
      fun rest => ?_⟩
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hw (evalArgs_nil _)
      rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      hnext) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 m 1 (by omega))) ?_
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact hstar rest

/-- Pass 2 of `ofList` on a packed kind: element `j` from the head of the cell at `cur`. -/
private theorem ofList_fill {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (ofList t (.packed w))) {m1 : Memory} {ctx b : Word} {cls cap : Nat}
    (hb : ArrShell m1 b 1 cls cap (.packed w) 0) {xs : List Word} (hcap : xs.length ≤ cap)
    (h63 : ∀ x ∈ xs, x.toNat < 2 ^ 63) :
    ∀ (zs : List Word) (j : Nat) (cur : Word) (cs : List Word) (m : Memory) (e : Env),
      j + zs.length = xs.length → xs.drop j = zs → ListAt m cur (zs.map boxImm) cs →
      (∀ c ∈ cs, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat) →
      e[2]? = some (UInt64.ofNat xs.length) → e[5]? = some b → e[6]? = some cur →
      e[7]? = some (UInt64.ofNat j) →
      MemFrame m1 m (ElemRange b (.packed w) 0 j) → ElemsAt m b (.packed w) 0 (xs.take j) →
      ∃ m' e', MemFrame m1 m' (ElemRange b (.packed w) 0 xs.length) ∧
        ElemsAt m' b (.packed w) 0 xs ∧ e'[5]? = some b ∧
        e'[2]? = some (UInt64.ofNat xs.length) ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk m ctx ({ fn, label := 4, pos := 0, env := e } :: rest)) zs.length
          (State.mk m' ctx ({ fn, label := 6, pos := 0, env := e' } :: rest)) := by
  have hbfit := hb.fit
  have hpl := hb.payload_le
  have hbw : (ElemKind.packed w).width.bytes = (ElemKind.packed w).bytes := rfl
  have hbp := (ElemKind.packed w).bytes_pos
  have hmono : ∀ {a c : Nat}, a ≤ c → (ElemKind.packed w).bytes * a ≤ (ElemKind.packed w).bytes * c :=
    fun h => Nat.mul_le_mul_left _ h
  have hsucc : ∀ a, (ElemKind.packed w).bytes * (a + 1) =
      (ElemKind.packed w).bytes * a + (ElemKind.packed w).bytes := fun a => Nat.mul_succ _ _
  have hcapm := hmono hcap
  unfold arrayPayloadOffset at hpl
  have hn63 : xs.length < 2 ^ 63 := by
    have := Nat.le_mul_of_pos_left xs.length hbp; omega
  intro zs
  induction zs with
  | nil =>
    intro j cur cs m e hj _ _ _ h2 h5 _ h7 hfr hel
    have hjn : j = xs.length := by simp at hj; omega
    subst hjn
    refine ⟨m, e, hfr, by rwa [List.take_length] at hel, h5, h2, fun rest => ?_⟩
    have hge : Cond.holds .ult .w64 (UInt64.ofNat xs.length) (UInt64.ofNat xs.length) = false := by
      rw [cond_ult_w64]; simp
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge
      (evalArgs_nil _) rfl rfl (.refl _)
  | cons z zs ih =>
    intro j cur cs m e hj hdrop hl hcs h2 h5 h6 h7 hfr hel
    have hjx : j < xs.length := by simp at hj; omega
    obtain ⟨hz, hzs⟩ : xs[j] = z ∧ xs.drop (j + 1) = zs := by
      have := List.drop_eq_getElem_cons hjx
      rw [hdrop] at this
      exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
    subst hz
    have hx63 := h63 _ (List.getElem_mem hjx)
    simp only [List.map_cons] at hl
    cases hl with
    | cons hw hfitc he hn hrest =>
    rename_i next cells
    have hcur := hcs cur List.mem_cons_self
    have hcs' : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
      fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjx
    have hjm := hmono (show j + 1 ≤ xs.length by omega)
    rw [hsucc] at hjm
    have hda : (elemAddr b (.packed w) j).toNat = b.toNat + (24 + (ElemKind.packed w).bytes * j) :=
      addr_toNat (by unfold arrayPayloadOffset; omega)
    have hhead : loadWord m .w64 .zero (cur + 8) = some (boxImm xs[j]) := wordAt_load64 he
    have hbw2 : X86.Width.bytes w = (ElemKind.packed w).bytes := rfl
    have h16 : (cur + 16).toNat = cur.toNat + 16 := addr_toNat (a := cur) (i := 16) (by omega)
    have hacc : ∀ c < (ElemKind.packed w).bytes,
        m.readable (elemAddr b (.packed w) j + UInt64.ofNat c) = true ∧
          m.writable (elemAddr b (.packed w) j + UInt64.ofNat c) = true := by
      intro c hc
      have := hb.elem_access (lo := 0) (n := j + 1) (by omega) j (by omega) c hc
      rw [Nat.zero_add] at this
      rw [hfr.readable, hfr.writable]; exact this
    have hwr : m.write? w (elemAddr b (.packed w) j) xs[j] =
        .ok (m.write w (elemAddr b (.packed w) j) xs[j]) :=
      write?_ok (fun c hc => (hacc c (by rw [← hbw]; exact hc)).2)
    let m' := m.write w (elemAddr b (.packed w) j) xs[j]
    have hfw := MemFrame.write m w (elemAddr b (.packed w) j) xs[j] (by rw [hda]; omega)
    have hnext' : loadWord m' .w64 .zero (cur + 16) = some next :=
      wordAt_load64 (hfw.wordAt hn (by rw [h16]; omega) (fun x h1 h2 hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [h16] at h1 h2
        rcases hcur with h | h <;> omega))
    have hfr' : MemFrame m1 m' (ElemRange b (.packed w) 0 (j + 1)) :=
      (hfr.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx
        unfold arrayPayloadOffset at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hsucc]; omega)).trans
      (hfw.mono (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
        unfold ElemRange arrayPayloadOffset; rw [hsucc]
        have : X86.Width.bytes w = (ElemKind.packed w).bytes := rfl
        omega))
    have hel' : ElemsAt m' b (.packed w) 0 (xs.take (j + 1)) := by
      intro p hp
      have hp' : p < j + 1 := by simp at hp; omega
      rw [List.getElem_take]
      by_cases hpj : p = j
      · subst hpj
        rw [Nat.zero_add]
        apply valAt_write
        intro c hc
        exact (hacc c (by rw [← hbw]; exact hc)).1
      · have hpj' : p < j := by omega
        have hold := hel p (by simp; omega)
        rw [List.getElem_take] at hold
        have hpm := hmono (show p + 1 ≤ j by omega)
        rw [hsucc] at hpm
        have hdp : (elemAddr b (.packed w) (0 + p)).toNat =
            b.toNat + (24 + (ElemKind.packed w).bytes * p) :=
          by rw [Nat.zero_add]; exact addr_toNat (by unfold arrayPayloadOffset; omega)
        exact hfw.valAt hold (by rw [hdp]; omega) (fun x x1 x2 hx => by
          obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2; rw [hdp] at x1 x2; omega)
    have hl' : ListAt m' next (zs.map boxImm) cells :=
      hfw.listAt hrest (fun c hc x h1 h2 hx => by
        obtain ⟨hx1, hx2⟩ := hx; rw [hda] at hx1 hx2
        have : X86.Width.bytes w = (ElemKind.packed w).bytes := rfl
        rcases hcs' c hc with h | h <;> omega)
    obtain ⟨mf, ef, hfrf, helf, h5f, h2f, hstar⟩ := ih (j + 1) next cells m'
      ((((((e.insert 8 (boxImm xs[j])).insert 9 xs[j]).insert 10 next).insert 11
        (UInt64.ofNat (j + 1))).insert 6 next).insert 7 (UInt64.ofNat (j + 1)))
      (by simp at hj; omega) hzs hl' hcs' (by env_lookup) (by env_lookup) (by env_lookup)
      (by env_lookup) hfr' hel'
    refine ⟨mf, ef, hfrf, helf, h5f, h2f, fun rest => ?_⟩
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      hhead) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (boxImm_shr hx63)) ?_
    refine star_store hfn rfl (by body_pos) rfl
      (elemAt_eval (by env_lookup) (by env_lookup) (by unfold arrayPayloadOffset; omega))
      (by arg_eval) hwr ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_16 (by env_lookup))
      hnext') ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval)
      (binOp_add64 j 1 (by omega))) ?_
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact hstar rest

/-- The registers of `ofList` at its entry. -/
def ofListEnv (l : Word) : Env := ({} : Env).insert 0 l

/-- **`ofList`, packed** (exposing `AllocStep`): a fresh cell holding the list's elements (each
head unboxed); the list is read, not released. -/
theorem ofList_packed_step {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (ofList t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word} {xs cells : List Word}
    (hl : ListAt mem l (xs.map boxImm) cells)
    (hap : ∀ c ∈ cells, SrcApart ctx base bump limit lists c 24)
    (hfits : ∀ x ∈ xs, (ElemKind.packed w).Fits x) (h63 : ∀ x ∈ xs, x.toNat < 2 ^ 63)
    (hn : xs.length ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) xs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (ofListEnv l) mem ctx (2 * xs.length + 3) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) xs.length)
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) xs.length)) (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨
          b.toNat + classBytes (allocClass (.packed w) xs.length) ≤ c.toNat)) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) xs.length) y) ∧
      AllocStep bump lists (allocClass (.packed w) xs.length) b bump' lists' := by
  have hmc := (ElemKind.packed w).maxCap_lt
  obtain ⟨e3, h0c, h2c, hcount⟩ := ofList_count (ctx := ctx) (l := l) hfn (xs.map boxImm) cells l 0
    (((({} : Env).insert 0 l).insert 1 l).insert 2 (UInt64.ofNat 0)) hl (by simp; omega)
    (by env_lookup) (by env_lookup) (by env_lookup)
  rw [Nat.zero_add, List.length_map] at h2c
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hn
  obtain ⟨b, m1, bump', lists', hret, hD⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hn hroom
  generalize allocClass (.packed w) xs.length = cls at *
  have hb1 : ArrShell m1 b 1 cls ((ElemKind.packed w).capOfClass cls) (.packed w) 0 := by
    have := hD.cell.shell; rwa [List.length_nil] at this
  have hb24 := hb1.classBytes_ge_24
  have hbfit := hb1.fit
  have hpl := hb1.payload_le
  have hsep : ∀ c ∈ cells, c.toNat + 24 ≤ b.toNat ∨ b.toNat + classBytes cls ≤ c.toNat :=
    fun c hc => (hap c hc).after hD
  have hl1 : ListAt m1 l (xs.map boxImm) cells := hD.frame.listAt hl (fun c hc x h1 h2 ht => by
    rcases ht with ht | ht
    · exact (hap c hc).not_alloc x (by omega) h2 ht
    · obtain ⟨t1, t2⟩ := ht; rcases hsep c hc with h | h <;> omega)
  obtain ⟨m2, e6, hfr2, hel2, h5f, h2f, hfill⟩ := ofList_fill hfn hb1 (xs := xs) (by omega) h63
    xs 0 l cells m1 (((e3.insert 5 b).insert 6 l).insert 7 (UInt64.ofNat 0)) (by omega) rfl hl1
    hsep (by env_lookup) (by env_lookup) (by env_lookup) (by env_lookup) (MemFrame.refl _ _)
    (fun j hj => by simp at hj)
  have hRb : ∀ x, ElemRange b (.packed w) 0 xs.length x → CellBytes b cls x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have := Nat.mul_le_mul_left (ElemKind.packed w).bytes (show xs.length ≤ _ from hcap)
    unfold arrayPayloadOffset at h1 h2 hpl
    exact ⟨by omega, by omega⟩
  have hb2 : ArrShell m2 b 1 cls ((ElemKind.packed w).capOfClass cls) (.packed w) 0 :=
    hfr2.arrShell hb1 (fun x _ h2 hx => by
      obtain ⟨hx1, _⟩ := hx; unfold arrayPayloadOffset at hx1; omega)
  obtain ⟨hw3, hcell, hfw3⟩ := hb2.fill hel2.elems hfits hcap rfl
  have h8 := hb2.off8
  have hal2 : ArrayAllocator m2 ctx base bump' limit lists' :=
    hD.alloc.frame hfr2 (fun x hx => by
      have := hRb x hx
      exact hD.allocated.not_allocBytes hD.alloc x this.1 this.2)
  have hal3 : ArrayAllocator (m2.write .w64 (b + 8) (UInt64.ofNat xs.length)) ctx base bump' limit
      lists' :=
    hal2.frame hfw3 (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact hD.allocated.not_allocBytes hal2 x (by omega) (by omega))
  have hframe : MemFrame mem (m2.write .w64 (b + 8) (UInt64.ofNat xs.length))
      (fun x => AllocBytes ctx lists x ∨ CellBytes b cls x) :=
    (hD.frame.trans (hfr2.mono (fun x hx => Or.inr (hRb x hx)))).trans
      (hfw3.mono (fun x hx => Or.inr (by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        exact ⟨by omega, by omega⟩)))
  refine ⟨b, _, bump', lists', ?_, hcell, hal3, hD.allocated, hD.keeps, hframe, hD.step⟩
  refine returns1_of_star (lbl := 6) (env' := e6) hfn rfl rfl (by arg_eval) (fun rest => ?_)
  unfold ofListEnv
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hcount rest).trans (c' := xs.length + 3) ?_) (by simp; omega)
  refine star_call1_eq (c' := xs.length) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
    hf.alloc rfl hret ?_ (by omega)
  refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
  refine star_cast ((hfill rest).trans (c' := 0) ?_) (by simp)
  refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
    hw3 ?_
  exact .refl _

/-- **`ofList`, packed**: a fresh cell holding the list's elements (each head unboxed); the list
is read, not released. -/
theorem ofList_packed {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (ofList t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word} {xs cells : List Word}
    (hl : ListAt mem l (xs.map boxImm) cells)
    (hap : ∀ c ∈ cells, SrcApart ctx base bump limit lists c 24)
    (hfits : ∀ x ∈ xs, (ElemKind.packed w).Fits x) (h63 : ∀ x ∈ xs, x.toNat < 2 ^ 63)
    (hn : xs.length ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) xs.length) :
    ∃ b mem' bump' lists',
      Returns1 P fn (ofListEnv l) mem ctx (2 * xs.length + 3) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) xs.length)
        ((ElemKind.packed w).capOfClass (allocClass (.packed w) xs.length)) (.packed w) xs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b (classBytes (allocClass (.packed w) xs.length)) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨
          b.toNat + classBytes (allocClass (.packed w) xs.length) ≤ c.toNat)) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨
        CellBytes b (allocClass (.packed w) xs.length) y) := by
  obtain ⟨b, mem', bump', lists', h1, h2, h3, h4, h5, h6, _⟩ :=
    ofList_packed_step hfn hf halloc hl hap hfits h63 hn hroom
  exact ⟨b, mem', bump', lists', h1, h2, h3, h4, h5, h6⟩

/-- **`ofList`, refused** (any kind): a list whose array the arena cannot hold. -/
theorem ofList_refuses {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (ofList t k)) (hf : FnsOk P t k)
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {l : Word} {es cells : List Word}
    (hl : ListAt mem l es cells) (hlen : es.length < 2 ^ 64)
    (hno : Refused bump limit lists k es.length) (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ofListEnv l } :: rest))
      (clock + es.length + 3) (.resource .heap) := by
  obtain ⟨e3, _, h2c, hcount⟩ := ofList_count (ctx := ctx) (l := l) hfn es cells l 0
    (((({} : Env).insert 0 l).insert 1 l).insert 2 (UInt64.ofNat 0)) hl (by omega)
    (by env_lookup) (by env_lookup) (by env_lookup)
  rw [Nat.zero_add] at h2c
  rw [show clock + es.length + 3 = (clock + 2 + 1) + es.length by omega]
  refine Sem.Reaches.star (c := es.length) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    unfold ofListEnv
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    exact hcount rest
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc hlen hno _ clock)

end IxCC.Rt.Rc.Array
