import IxCC.Cfg.Rc.Proof.Array.CellsLimbs

/-! # The root wrapper in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A root of a program lowered with cells is exported through `Rt.NatCells.rootWrapper`, which takes
each argument as an untagged word and passes on the tagged natural the model places for it
(`Own.Plain.placeNat`): the immediate `2w + 1` below `2^63`, from `2^63` on a fresh counted leaf
cell of one limb and one reference (`Rt.NatCells.leafCountedStmts`). The cells are allocated in
argument order, so the heap at the root's entry is the left-to-right fold of `placeNat` over the
arguments (`placeNats`).

Static leaf cells sit in allocated regions of the arena (`StaticAlloc`), which every allocation
keeps and leaves alone: the allocator's bytes and the fresh cell are apart from them. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## The model -/

/-- The model's placement of the naturals `ns` in order, each by `Own.Plain.placeNat` on the heap
the previous one left. -/
def placeNats {nc : Bool} (H : Own.Heap nc) : List Nat → List Own.RVal × Own.Heap nc
  | [] => ([], H)
  | n :: ns =>
    ((Own.Plain.placeNat H n).1 :: (placeNats (Own.Plain.placeNat H n).2 ns).1,
      (placeNats (Own.Plain.placeNat H n).2 ns).2)

/-! ## Static cells across allocations -/

/-- **Every static cell of `S` lies in an allocated region of the arena** large enough for its
bytes: below the bump pointer and apart from every free cell. -/
def StaticAlloc (base bump : Word) (lists : Nat → List Word) (S : StaticSet) : Prop :=
  ∀ a n, S a n → ∃ m, staticExtent n ≤ m ∧ Allocated base bump lists a m

/-- A static cell in a reserved slot lies in an allocated region. -/
theorem StaticHome.staticAlloc {nc : Bool} {heap : Own.Heap nc} {addresses : AddressMap}
    {mem : Memory} {external : Nat → Nat} {current : Option Own.RVal}
    {frames : List UnifiedCursorFrame} {context base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant heap addresses mem external current frames context base bump
      limit slots lists)
    {S : StaticSet} (home : StaticHome slots S) : StaticAlloc base bump lists S :=
  fun _ _ hS => home.allocated inv hS

/-- An allocation keeps every allocated region allocated. -/
theorem StaticAlloc.of_allocDone {mem mem' : Memory} {ctx base bump limit : Word}
    {lists : Nat → List Word} {k : ElemKind} {cls : Nat} {addr bump' : Word}
    {lists' : Nat → List Word}
    (hd : AllocDone mem mem' ctx base bump limit lists k cls addr bump' lists') {S : StaticSet}
    (h : StaticAlloc base bump lists S) : StaticAlloc base bump' lists' S := fun a n hS => by
  obtain ⟨m, hm, hA⟩ := h a n hS
  exact ⟨m, hm, (hd.keeps a m hA).1⟩

/-- **An allocation keeps every static cell**: it writes the allocator's bytes and its fresh cell
only, both apart from the allocated regions the static cells lie in. -/
theorem StaticNatCells.of_allocStep {mem mem' : Memory} {ctx base bump limit : Word}
    {lists : Nat → List Word} (halloc : ArrayAllocator mem ctx base bump limit lists)
    {S : StaticSet} (hS : StaticNatCells mem S) (hSA : StaticAlloc base bump lists S)
    {cls : Nat} {b bump' : Word} {lists' : Nat → List Word}
    (hstep : AllocStep bump lists cls b bump' lists')
    (hfr : MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b cls y)) :
    StaticNatCells mem' S := by
  refine hS.frame hfr ?_
  intro a n limbs hSa hc k hk1 hk2 ht
  obtain ⟨m, hm, hA⟩ := hSA a n hSa
  have hlen : staticExtent n = Rc.Array.arrayPayloadOffset + 8 * limbs.length := by
    rw [staticExtent, hc.limbs_eq, List.length_map]
  rcases ht with ht | ⟨ht1, ht2⟩
  · exact hA.not_allocBytes halloc k hk1 (by omega) ht
  · rcases allocStep_apart hstep hA with h | h <;> omega

/-! ## A counted leaf cell of one limb -/

/-- **A fresh counted leaf cell of one limb** (`Rt.NatCells.leafCountedStmts alloc c [a]` as the
body of a block, `alloc` the `.packed .w64` allocator): on an operand `a` holding a word `w` from
`2^63` on, the block's statements allocate a cell of one reference, store `w` as its limb and `1`
as its size, and leave its address `u` in `c`. That is the model's placement of `w.toNat`
(`Own.Plain.placeNat`): a fresh location bound to `u`, holding `Own.natBody w.toNat`, owned by
the caller (one more external reference), under the allocator invariant, with every static cell
kept. When the allocator has no room the run stops with `.heap`. -/
theorem leafCounted_spec {P : Lir.Program} {fn lbl : Nat} {F : Lir.Func} {blk : Lir.Block}
    {t : Ops.Fns} (hF : P.funcs[fn]? = some F) (hb : F.blocks[lbl]? = some blk)
    (hf : FnsOk P t (.packed .w64)) {c : VReg} {a : Lir.Arg}
    (hbody : blk.body = (Rt.NatCells.leafCountedStmts t.alloc c [a]).toArray)
    {ρ : Lir.Env} {w : Word} (ha : a.eval ρ = some w) (hca : ∀ y, a = .v y → y ≠ c)
    (hge : 2 ^ 63 ≤ w.toNat)
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hS : StaticNatCells mem S) (hSA : StaticAlloc base bump lists S) :
    (∃ u mem' bump' slots' lists' c',
      (∀ rest, Sem.Star (Lir.semStep P) (Lir.atState mem ctx fn lbl 0 ρ rest) c'
        (Lir.atState mem' ctx fn lbl 3 (ρ.insert c u) rest)) ∧
      Own.Plain.placeNat H w.toNat = (.loc H.size, (H.alloc .rc (Own.natBody w.toNat)).2) ∧
      UnifiedAllocatorReady (H.alloc .rc (Own.natBody w.toNat)).2 (placeAddr addresses H.size u)
        mem' (fun k => ext k + Own.Rc.refsIn k [.loc H.size]) ctx base bump' limit slots' lists' ∧
      (∃ cls cap, BigNat.NatLeafCell mem' u 1 cls cap [w] w.toNat) ∧
      StaticNatCells mem' S ∧ StaticAlloc base bump' lists' S) ∨
    ∀ rest, ∃ c', ∀ clock, Sem.Reaches (Lir.semStep P) (Lir.atState mem ctx fn lbl 0 ρ rest)
      (clock + c') (.resource .heap) := by
  have halloc : ArrayAllocator mem ctx base bump limit lists := ready.toArrayAllocator
  have hsize : blk.body.size = 3 := by rw [hbody]; rfl
  have hpos0 : 0 < blk.body.size := by omega
  have hst0 : blk.body[0]'hpos0 = .call [c] t.alloc [.imm (UInt64.ofNat 1)] := by
    simp [hbody, Rt.NatCells.leafCountedStmts]
  have hargs0 : Lir.evalArgs ρ [.imm (UInt64.ofNat 1)] = some [UInt64.ofNat 1] := rfl
  have hbind0 : Lir.bindParams {} (Ops.alloc t (.packed .w64)).params [UInt64.ofNat 1] =
      some (allocEnv 1) := rfl
  by_cases hroom : AllocRoom bump limit lists (.packed .w64) 1
  · obtain ⟨u, mem1, bump1, lists1, hret, hd⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
      halloc (k := .packed .w64) (n := 1) (by decide) hroom
    obtain ⟨hlo, hhi, hcap1⟩ := allocClass_spec (.packed .w64) (n := 1) (by decide)
    have hc0 := hd.cell
    have hs0 := hc0.shell
    have hfit := hs0.fit
    have h24 := hs0.classBytes_ge_24
    obtain ⟨hja, hjb⟩ := hs0.elem_toNat (j := 0) (by omega)
    have h8 := hs0.off8
    have hkb : (ElemKind.packed .w64).bytes = 8 := rfl
    rw [hkb] at hja hjb
    unfold arrayPayloadOffset at hja hjb
    let mem2 := mem1.write .w64 (elemAddr u (.packed .w64) 0) w
    let mem3 := mem2.write .w64 (u + 8) (UInt64.ofNat 1)
    have hpush : ArrCell mem3 u 1 (allocClass (.packed .w64) 1)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) 1)) (.packed .w64) [w] :=
      hc0.pushElem (by simp; omega) (show w.toNat < 2 ^ 64 from w.toNat_lt)
    have hwr1 : mem1.write? .w64 (elemAddr u (.packed .w64) 0) w = .ok mem2 :=
      hs0.write_ok (off := arrayPayloadOffset + (ElemKind.packed .w64).bytes * 0) (w := .w64)
        (by rw [hkb]; unfold arrayPayloadOffset; simp [X86.Width.bytes]; omega) w
    have hwr2 : mem2.write? .w64 (u + UInt64.ofNat 8) (UInt64.ofNat 1) = .ok mem3 :=
      write?_ok_of_access (n := classBytes (allocClass (.packed .w64) 1)) _
        (fun j hj => by simpa [mem2, X86.Memory.write] using (hs0.access j hj).2) (by omega)
        (by simp [X86.Width.bytes]; omega)
    have hfr13 : MemFrame mem1 mem3 (CellBytes u (allocClass (.packed .w64) 1)) := by
      have f1 := MemFrame.write mem1 .w64 (elemAddr u (.packed .w64) 0) w (by
        rw [show (elemAddr u (.packed .w64) 0).toNat = u.toNat + 24 by
          simpa [elemAddr] using hja]; simp [X86.Width.bytes]; omega)
      have f2 := MemFrame.write mem2 .w64 (u + 8) (UInt64.ofNat 1) (by
        rw [h8]; simp [X86.Width.bytes]; omega)
      refine (f1.mono fun x hx => ?_).trans (f2.mono fun x hx => ?_)
      · unfold Span at hx
        rw [show (elemAddr u (.packed .w64) 0).toNat = u.toNat + 24 by
          simpa [elemAddr] using hja] at hx
        simp [X86.Width.bytes] at hx
        exact ⟨by omega, by omega⟩
      · unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        exact ⟨by omega, by omega⟩
    have hpos1 : 1 < blk.body.size := by omega
    have hpos2 : 2 < blk.body.size := by omega
    have hst1 : blk.body[1]'hpos1 = .store .w64
        { base := some (.v c),
          disp := (Rc.Array.arrayPayloadOffset : Int) + 8 * ((0 : Nat) : Int) } a := by
      simp [hbody, Rt.NatCells.leafCountedStmts]
    have hst2 : blk.body[2]'hpos2 = .store .w64
        { base := some (.v c), disp := (Rc.Array.arraySizeOffset : Int) }
        (.imm (UInt64.ofNat 1)) := by
      simp [hbody, Rt.NatCells.leafCountedStmts]
    have hm1 : Lir.Addr.eval (ρ.insert c u) ctx
        { base := some (.v c),
          disp := (Rc.Array.arrayPayloadOffset : Int) + 8 * ((0 : Nat) : Int) } =
        some (elemAddr u (.packed .w64) 0) := by
      simp [Lir.Addr.eval, elemAddr]
      decide
    have hm2 : Lir.Addr.eval (ρ.insert c u) ctx
        { base := some (.v c), disp := (Rc.Array.arraySizeOffset : Int) } =
        some (u + UInt64.ofNat 8) := by
      simp [Lir.Addr.eval, dispWord_sizeOffset]
    have ha1 : a.eval (ρ.insert c u) = some w := by
      cases a with
      | v y => rw [← ha]; exact Lir.env_insert_ne _ _ (hca y rfl).symm
      | imm _ => exact ha
    have hleaf : BigNat.NatLeafCell mem3 u 1 (allocClass (.packed .w64) 1)
        ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) 1)) [w] w.toNat := by
      refine ⟨hpush, .inr ?_, toNat_singleton w, by unfold Own.natCellMin; omega⟩
      intro h0
      have : w = 0 := by simpa [IxCC.BigNat.getLimb] using h0
      subst this
      simp at hge
    have hfr : MemFrame mem mem3
        (fun y => AllocBytes ctx lists y ∨ CellBytes u (allocClass (.packed .w64) 1) y) :=
      hd.frame.trans (hfr13.mono fun x hx => .inr hx)
    have halloc3 : ArrayAllocator mem3 ctx base bump1 limit lists1 :=
      hd.alloc.frame hfr13 fun x hx => hd.allocated.not_allocBytes hd.alloc x hx.1 hx.2
    have hbal : Own.Rc.Balance H ext [] := by
      simpa [unifiedCursorTokens] using ready.idle.balance
    have hbal0 : Own.Rc.Balance H ext (Own.natBody w.toNat).fields := fun k => by
      simpa [Own.natBody, Own.Rc.refsIn] using hbal k
    have hbal1 := Own.Rc.balance_alloc hbal0
    obtain ⟨slots1, hready1⟩ := ready.install_fresh_cell hHok hd.step
      (by unfold minArrayClass at hlo; omega) hhi halloc3 (.nat _ rfl _ _ hleaf rfl) hfr
      (fun child hmem => by simp [Own.natBody] at hmem) (fun k => hbal1 k)
    refine .inl ⟨u, mem3, bump1, slots1, lists1, 2 + 0 + 1, fun rest => ?_,
      placeNat_big H hge, hready1, ⟨_, _, hleaf⟩,
      StaticNatCells.of_allocStep halloc hS hSA hd.step hfr, hSA.of_allocDone hd⟩
    exact star_call1 hF hb hpos0 hst0 hargs0 hf.alloc hbind0 hret
      (star_store hF hb hpos1 hst1 hm1 ha1 hwr1
        (star_store hF hb hpos2 hst2 hm2 rfl hwr2 (.refl _)))
  · refine .inr fun rest => ⟨2 + 1, fun clock => ?_⟩
    have hno : (ElemKind.packed .w64).maxCap < 1 ∨ (1 ≤ (ElemKind.packed .w64).maxCap ∧
        lists (allocClass (.packed .w64) 1) = [] ∧
        limit.toNat < bump.toNat + classBytes (allocClass (.packed .w64) 1)) := by
      unfold AllocRoom at hroom
      refine .inr ⟨by decide, ?_, ?_⟩
      · exact Classical.byContradiction fun h => hroom (.inl h)
      · exact Nat.lt_of_not_le fun h => hroom (.inr h)
    have hr := alloc_refuses hf.alloc hf.classFor hf.classWords halloc (by decide) hno
      ({ fn, label := lbl, pos := 0 + 1, env := ρ, dsts := [c] } :: rest) clock
    have := reaches_call (context := ctx) hF hb hpos0 hst0 hargs0 hf.alloc hbind0 hr
    rwa [Nat.add_assoc] at this


/-! ## The blocks of the root wrapper -/

/-- The three blocks of argument `i` of `Rt.NatCells.rootWrapper alloc _ arity _`, before each
argument's test block but the first receives the previous argument's tagged word: the test, the
cell of a word from `2^63` on, the tag of a word below. -/
def wrapCanon (alloc arity i : Nat) : List Lir.Block :=
  [{ term := .br .ugt .w64 (.v i) (.imm 0x7fffffffffffffff) ⟨3 * i + 1, []⟩ ⟨3 * i + 2, []⟩ },
   { body := (Rt.NatCells.leafCountedStmts alloc (arity + i) [.v i]).toArray
     term := .jump ⟨3 * i + 3, [.v (arity + i)]⟩, cold := true },
   { body := #[.assign (2 * arity + i) (Rt.Lower.retag (.v i))]
     term := .jump ⟨3 * i + 3, [.v (2 * arity + i)]⟩ }]

/-- The argument blocks of the root wrapper, each test block but the first with its parameter. -/
def wrapBlocks (alloc arity : Nat) : List Lir.Block :=
  ((List.range arity).flatMap (wrapCanon alloc arity)).mapIdx fun j b =>
    if j % 3 == 0 && j ≠ 0 then { b with params := [3 * arity + (j / 3 - 1)] } else b

/-- The root wrapper's last block: the call of the root on the tagged words, and its return. -/
def wrapLast (root arity : Nat) : Lir.Block :=
  { params := if arity = 0 then [] else [3 * arity + (arity - 1)]
    body := #[.call [4 * arity] root ((List.range arity).map fun i => .v (3 * arity + i))]
    term := .ret [.v (4 * arity)] }

theorem rootWrapper_blocks (alloc root arity : Nat) (symbol : String) :
    (Rt.NatCells.rootWrapper alloc root arity symbol).blocks =
      (wrapBlocks alloc arity ++ [wrapLast root arity]).toArray := rfl

theorem rootWrapper_params (alloc root arity : Nat) (symbol : String) :
    (Rt.NatCells.rootWrapper alloc root arity symbol).params = List.range arity := rfl

theorem flatMap_canon_length (alloc arity : Nat) :
    ∀ n, ((List.range n).flatMap (wrapCanon alloc arity)).length = 3 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      flatMap_canon_length alloc arity n]
    simp [wrapCanon]
    omega

theorem flatMap_canon_get (alloc arity : Nat) :
    ∀ n i r, i < n → r < 3 →
      ((List.range n).flatMap (wrapCanon alloc arity))[3 * i + r]? = (wrapCanon alloc arity i)[r]?
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, r, hi, hr => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hin : i < n
    · rw [List.getElem?_append_left (by rw [flatMap_canon_length]; omega)]
      exact flatMap_canon_get alloc arity n i r hin hr
    · obtain rfl : i = n := by omega
      rw [List.getElem?_append_right (by rw [flatMap_canon_length]; omega), flatMap_canon_length]
      simp [show 3 * i + r - 3 * i = r by omega]

theorem wrapBlocks_length (alloc arity : Nat) : (wrapBlocks alloc arity).length = 3 * arity := by
  simp only [wrapBlocks, List.length_mapIdx]
  exact flatMap_canon_length alloc arity arity

theorem wrapBlocks_get {alloc arity i r : Nat} (hi : i < arity) (hr : r < 3) :
    (wrapBlocks alloc arity)[3 * i + r]? = ((wrapCanon alloc arity i)[r]?).map fun b =>
      if (3 * i + r) % 3 == 0 && 3 * i + r ≠ 0 then
        { b with params := [3 * arity + ((3 * i + r) / 3 - 1)] } else b := by
  unfold wrapBlocks
  rw [List.getElem?_mapIdx, flatMap_canon_get alloc arity arity i r hi hr]

theorem rootWrapper_get_lt {alloc root arity : Nat} {symbol : String} {j : Nat}
    (hj : j < 3 * arity) :
    (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[j]? =
      (wrapBlocks alloc arity)[j]? := by
  rw [rootWrapper_blocks, List.getElem?_toArray,
    List.getElem?_append_left (by rw [wrapBlocks_length]; exact hj)]

/-- Argument `i`'s test block: from the second argument on, its parameter takes the previous
argument's tagged word. -/
theorem rootWrapper_test {alloc root arity : Nat} {symbol : String} {i : Nat} (hi : i < arity) :
    ∃ B, (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[3 * i]? = some B ∧
      B.body = #[] ∧
      B.term = .br .ugt .w64 (.v i) (.imm 0x7fffffffffffffff) ⟨3 * i + 1, []⟩ ⟨3 * i + 2, []⟩ ∧
      (0 < i → B.params = [3 * arity + (i - 1)]) := by
  rw [rootWrapper_get_lt (by omega), show 3 * i = 3 * i + 0 from rfl, wrapBlocks_get hi (by omega)]
  by_cases h0 : i = 0
  · subst h0
    exact ⟨_, rfl, rfl, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · have h3 : 3 * i ≠ 0 := by omega
    refine ⟨_, rfl, ?_, ?_, fun _ => ?_⟩ <;> simp [h3]

theorem rootWrapper_big {alloc root arity : Nat} {symbol : String} {i : Nat} (hi : i < arity) :
    (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[3 * i + 1]? =
      some { body := (Rt.NatCells.leafCountedStmts alloc (arity + i) [.v i]).toArray
             term := .jump ⟨3 * i + 3, [.v (arity + i)]⟩, cold := true } := by
  rw [rootWrapper_get_lt (by omega), wrapBlocks_get hi (by omega)]
  have h3 : (3 * i + 1) % 3 = 1 := by omega
  simp [wrapCanon, h3]

theorem rootWrapper_small {alloc root arity : Nat} {symbol : String} {i : Nat} (hi : i < arity) :
    (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[3 * i + 2]? =
      some { body := #[.assign (2 * arity + i) (Rt.Lower.retag (.v i))]
             term := .jump ⟨3 * i + 3, [.v (2 * arity + i)]⟩ } := by
  rw [rootWrapper_get_lt (by omega), wrapBlocks_get hi (by omega)]
  have h3 : (3 * i + 2) % 3 = 2 := by omega
  simp [wrapCanon, h3]

theorem rootWrapper_last {alloc root arity : Nat} {symbol : String} :
    (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[3 * arity]? =
      some (wrapLast root arity) := by
  rw [rootWrapper_blocks, List.getElem?_toArray,
    List.getElem?_append_right (by rw [wrapBlocks_length]; exact Nat.le_refl _), wrapBlocks_length]
  simp

/-- The block after argument `i`'s takes `i`'s tagged word as its parameter. -/
theorem rootWrapper_next {alloc root arity : Nat} {symbol : String} {i : Nat} (hi : i < arity) :
    ∃ B, (Rt.NatCells.rootWrapper alloc root arity symbol).blocks[3 * i + 3]? = some B ∧
      B.params = [3 * arity + i] := by
  by_cases hn : i + 1 < arity
  · obtain ⟨B, hB, -, -, hp⟩ := rootWrapper_test (alloc := alloc) (root := root)
      (symbol := symbol) hn
    exact ⟨B, by rw [← hB]; congr 1, by rw [hp (by omega)]; simp⟩
  · obtain rfl : arity = i + 1 := by omega
    refine ⟨_, by rw [show 3 * i + 3 = 3 * (i + 1) by omega]; exact rootWrapper_last, ?_⟩
    simp [wrapLast]


/-! ## Helpers -/

theorem placeNats_snoc {nc : Bool} : ∀ (H : Own.Heap nc) (ns : List Nat) (n : Nat),
    placeNats H (ns ++ [n]) =
      ((placeNats H ns).1 ++ [(Own.Plain.placeNat (placeNats H ns).2 n).1],
        (Own.Plain.placeNat (placeNats H ns).2 n).2)
  | _, [], _ => rfl
  | H, m :: ns, n => by
    simp only [List.cons_append, placeNats, placeNats_snoc _ ns n]

theorem refsIn_append (l : Nat) :
    ∀ vs us : List Own.RVal, Own.Rc.refsIn l (vs ++ us) = Own.Rc.refsIn l vs + Own.Rc.refsIn l us
  | [], _ => by simp [Own.Rc.refsIn]
  | v :: vs, us => by
    simp only [List.cons_append, Own.Rc.refsIn, refsIn_append l vs us]
    omega

theorem listRel_snoc {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {as : List α} {bs : List β}, ListRel R as bs → R a b → ListRel R (as ++ [a]) (bs ++ [b])
  | [], [], .nil, h => .cons h .nil
  | _ :: _, _ :: _, .cons h0 hr, h => .cons h0 (listRel_snoc hr h)

theorem natIn_bounded {H : Own.Heap true} {v : Own.RVal} {n : Nat} (h : v.natIn H = some n) :
    Own.Plain.Bounded H.size v := by
  cases v with
  | loc l =>
    simp only [Own.RVal.natIn] at h
    split at h
    · next hc => exact Own.Proof.cell?_some hc
    · cases h
  | _ => trivial

theorem natIn_alloc {H : Own.Heap true} {pol : Own.AllocPol} {b : Own.Body} {v : Own.RVal}
    {n : Nat} (h : v.natIn H = some n) : v.natIn (H.alloc pol b).2 = some n := by
  cases v with
  | loc l =>
    have hl : l < H.size := natIn_bounded h
    simp only [Own.RVal.natIn] at h ⊢
    rw [(Own.Proof.Ext.alloc pol H b).2 l hl]
    exact h
  | lit lv =>
    cases lv with
    | nat m => exact h
    | str _ => simp [Own.RVal.natIn] at h
  | ctor0 _ => simp [Own.RVal.natIn] at h
  | erased => simp [Own.RVal.natIn] at h

theorem bindParams_notMem : ∀ {ρ ρ' : Lir.Env} {xs : List VReg} {vs : List Word} {y : VReg},
    Lir.bindParams ρ xs vs = some ρ' → y ∉ xs → ρ'[y]? = ρ[y]?
  | _, _, [], [], _, h, _ => by
    simp only [Lir.bindParams, Option.some.injEq] at h
    rw [h]
  | ρ, _, x :: xs, v :: vs, y, h, hy => by
    simp only [Lir.bindParams] at h
    rw [bindParams_notMem h (fun hm => hy (List.mem_cons_of_mem _ hm))]
    exact Lir.env_insert_ne _ _ (fun e => hy (e ▸ List.mem_cons_self))
  | _, _, [], _ :: _, _, h, _ => by simp [Lir.bindParams] at h
  | _, _, _ :: _, [], _, h, _ => by simp [Lir.bindParams] at h

theorem bindParams_get : ∀ {ρ ρ' : Lir.Env} {xs : List VReg} {vs : List Word},
    Lir.bindParams ρ xs vs = some ρ' → xs.Nodup →
      ∀ j (hj : j < xs.length) (hv : j < vs.length), ρ'[xs[j]]? = some vs[j]
  | _, _, x :: xs, v :: vs, h, hnd, j, hj, hv => by
    simp only [Lir.bindParams] at h
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [bindParams_notMem h hx]
      simp
    | succ j =>
      simpa using bindParams_get h hnd' j (by simpa using hj) (by simpa using hv)
  | _, _, [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _, _, _ :: _, [], _, _, _, _, hv => absurd hv (Nat.not_lt_zero _)

theorem bindParams_length : ∀ (ρ : Lir.Env) (xs : List VReg) (vs : List Word),
    xs.length = vs.length → ∃ ρ', Lir.bindParams ρ xs vs = some ρ'
  | ρ, [], [], _ => ⟨ρ, rfl⟩
  | ρ, x :: xs, v :: vs, h => bindParams_length (ρ.insert x v) xs vs (by simpa using h)
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

theorem evalArgs_range {ρ : Lir.Env} : ∀ (b : Nat) (tws : List Word),
    (∀ j (hj : j < tws.length), ρ[b + j]? = some tws[j]) →
    Lir.evalArgs ρ ((List.range tws.length).map fun i => .v (b + i)) = some tws
  | _, [], _ => rfl
  | b, t :: ts, h => by
    have h0 : ρ[b]? = some t := by
      have := h 0 (by simp)
      rwa [Nat.add_zero, List.getElem_cons_zero] at this
    have ih := evalArgs_range (b + 1) ts fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    have hf : ((fun i => Lir.Arg.v (b + i)) ∘ Nat.succ) = fun i => Lir.Arg.v (b + 1 + i) := by
      funext i
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hf]
    simp [Lir.Arg.eval, h0, ih]

/-- `retag` on a word `w`: the word `2w + 1`. -/
theorem retag_eval {ρ : Lir.Env} {mem : Memory} {ctx : Word} {x : VReg} {w : Word}
    (hx : ρ[x]? = some w) :
    (Rt.Lower.retag (.v x)).eval ρ mem ctx = some (UInt64.ofNat (2 * w.toNat + 1)) := by
  simp only [Rt.Lower.retag, Lir.Rhs.eval, Lir.Addr.eval, hx]
  show some (w + w * X86.Scale.one.word + Lir.dispWord 1) = _
  have h1 : Lir.dispWord 1 = 1 := by decide
  rw [h1]
  congr 1
  apply UInt64.toNat_inj.mp
  simp [X86.Scale.word, UInt64.toNat_add, UInt64.toNat_ofNat]
  omega


/-! ## The run of the root wrapper -/

/-- **The root wrapper after its first `k` arguments.** From the wrapper's entry (registers
`env0`) the run reaches block `3k` with registers `ρ`: the arguments' words are still in their
registers, and the tagged words `tws` of the first `k` arguments in registers `3 * arity + j`. The
heap is the model's placement of those arguments' naturals in order (`placeNats`), each placed
value `v` holding its natural and named by its tagged word, owned by the wrapper (one external
reference each), under the allocator invariant; the addresses of `H`'s cells and the static cells
are kept. -/
def WrapInv (P : Lir.Program) (wfn arity : Nat) (ws : List Word) (env0 : Lir.Env)
    (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
    (ctx base limit : Word) (S : StaticSet) (k : Nat) : Prop :=
  ∃ (vs : List Own.RVal) (H' : Own.Heap true) (tws : List Word) (mem' : Memory)
    (addresses' : AddressMap) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word)
    (c : Nat) (ρ : Lir.Env),
    placeNats H ((ws.take k).map UInt64.toNat) = (vs, H') ∧
    ListRel (fun v w => valueWord addresses' v = some w ∧ Own.Plain.Bounded H'.size v) vs tws ∧
    ListRel (fun n v => v.natIn H' = some n) ((ws.take k).map UInt64.toNat) vs ∧
    UnifiedAllocatorReady H' addresses' mem' (fun l => ext l + Own.Rc.refsIn l vs) ctx base bump'
      limit slots' lists' ∧
    Own.Rc.HeapOk H' ∧ H.size ≤ H'.size ∧ (∀ l, l < H.size → addresses' l = addresses l) ∧
    StaticNatCells mem' S ∧ StaticAlloc base bump' lists' S ∧
    (∀ j (hj : j < ws.length), ρ[j]? = some ws[j]) ∧
    (∀ j (hj : j < tws.length), ρ[3 * arity + j]? = some tws[j]) ∧
    ∀ rest, Sem.Star (Lir.semStep P) (Lir.atState mem ctx wfn 0 0 env0 rest) c
      (Lir.atState mem' ctx wfn (3 * k) 0 ρ rest)

/-- The run from the wrapper's entry stops with `.heap`. -/
def WrapStop (P : Lir.Program) (wfn : Nat) (env0 : Lir.Env) (mem : Memory) (ctx : Word) : Prop :=
  ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P) (Lir.atState mem ctx wfn 0 0 env0 rest)
    (clock + c) (.resource .heap)

/-- **One argument of the root wrapper**: blocks `3k` to `3k + 2` place argument `k` as the model
does, or the run stops with `.heap`. -/
theorem rootWrapper_step {P : Lir.Program} {t : Ops.Fns} (hf : FnsOk P t (.packed .w64))
    {wfn root arity : Nat} {symbol : String}
    (hw : P.funcs[wfn]? = some (Rt.NatCells.rootWrapper t.alloc root arity symbol))
    {ws : List Word} (hlen : ws.length = arity) {env0 : Lir.Env} {H : Own.Heap true}
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base limit : Word}
    {S : StaticSet} {k : Nat} (hk : k < arity)
    (inv : WrapInv P wfn arity ws env0 H addresses mem ext ctx base limit S k) :
    WrapInv P wfn arity ws env0 H addresses mem ext ctx base limit S (k + 1) ∨
      WrapStop P wfn env0 mem ctx := by
  obtain ⟨vs, H', tws, mem', addresses', bump', slots', lists', c, ρ, hplace, hwords, hnats,
    ready, hHok, hsz, haddr, hS, hSA, hparams, htagged, hstar⟩ := inv
  have hkw : k < ws.length := by omega
  have hwk : ρ[k]? = some ws[k] := hparams k hkw
  have hlenk : ((ws.take k).map UInt64.toNat).length = k := by simp; omega
  have htwl : tws.length = k := by rw [← hwords.length_eq, ← hnats.length_eq, hlenk]
  have htake : (ws.take (k + 1)).map UInt64.toNat =
      (ws.take k).map UInt64.toNat ++ [ws[k].toNat] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hkw, Option.toList_some, List.map_append,
      List.map_singleton]
  obtain ⟨B, hB, hBbody, hBterm, -⟩ :=
    rootWrapper_test (alloc := t.alloc) (root := root) (symbol := symbol) hk
  obtain ⟨Bn, hBn, hBnp⟩ := rootWrapper_next (alloc := t.alloc) (root := root) (symbol := symbol) hk
  have hmax : (0x7fffffffffffffff : Word).toNat = 2 ^ 63 - 1 := rfl
  by_cases hge : 2 ^ 63 ≤ ws[k].toNat
  · have hbig := rootWrapper_big (alloc := t.alloc) (root := root) (symbol := symbol) hk
    have hca : ∀ y, Lir.Arg.v k = .v y → y ≠ arity + k := fun y h => by
      injection h with h
      subst h
      exact Nat.ne_of_lt (by omega : k < arity + k)
    have hc : Lir.Cond.holds .ugt .w64 ws[k] (0x7fffffffffffffff : Word) = true := by
      rw [cond_ugt_w64]
      exact decide_eq_true (by omega)
    have hstep1 : ∀ rest, Sem.Star (Lir.semStep P) (Lir.atState mem' ctx wfn (3 * k) 0 ρ rest) 0
        (Lir.atState mem' ctx wfn (3 * k + 1) 0 ρ rest) := fun rest => by
      have h := Lir.br_at (p := P) (mem := mem') (ctx := ctx) (rest := rest) (ρ := ρ) (ρ' := ρ)
        (vals := []) (e := ⟨3 * k + 1, []⟩) hw hB (by rw [hBbody]) hBterm hwk rfl
        (by simp [hc]) rfl hbig rfl
      exact star_cast (Lir.star_of_step h) (by simp)
    rcases leafCounted_spec (P := P) (fn := wfn) (lbl := 3 * k + 1) (c := arity + k) (a := .v k)
        hw hbig hf rfl hwk hca hge ready hHok hS hSA with
      ⟨u, mem'', bump'', slots'', lists'', c', hstar2, hpl, hready2, ⟨cls, cap, hleaf⟩, hS2,
        hSA2⟩ | hfail
    · let ρ2 := ρ.insert (arity + k) u
      let ρ3 := ρ2.insert (3 * arity + k) u
      have hjump : ∀ rest, Sem.Star (Lir.semStep P)
          (Lir.atState mem'' ctx wfn (3 * k + 1) 3 ρ2 rest) 0
          (Lir.atState mem'' ctx wfn (3 * (k + 1)) 0 ρ3 rest) := fun rest => by
        have h := Lir.jump_at (p := P) (mem := mem'') (ctx := ctx) (rest := rest) (ρ := ρ2)
          (ρ' := ρ3) (vals := [u]) hw hbig rfl rfl (by simp [ρ2, Lir.Arg.eval]) hBn
          (by rw [hBnp]; rfl)
        rw [show 3 * (k + 1) = 3 * k + 3 by omega]
        exact star_cast (Lir.star_of_step h) (by simp)
      have hsz' : (H'.alloc .rc (Own.natBody ws[k].toNat)).2.size = H'.size + 1 :=
        Own.Proof.alloc_size .rc H' _
      have hcell : (H'.alloc .rc (Own.natBody ws[k].toNat)).2.cell? H'.size =
          some (.live 1 .dyn (Own.natBody ws[k].toNat)) := Own.Proof.alloc_cell .rc H' _
      refine .inl ⟨vs ++ [.loc H'.size], (H'.alloc .rc (Own.natBody ws[k].toNat)).2,
        tws ++ [u], mem'', placeAddr addresses' H'.size u, bump'', slots'', lists'', _,
        ρ3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS2, hSA2, ?_, ?_, fun rest =>
          ((hstar rest).trans (hstep1 rest)).trans ((hstar2 rest).trans (hjump rest))⟩
      · simp only [htake, placeNats_snoc, hplace, hpl]
      · refine listRel_snoc (hwords.mono fun v w h => ⟨?_, h.2.mono (by omega)⟩)
          ⟨placeAddr_new _ _ _, by simp [Own.Plain.Bounded, hsz']⟩
        rw [placeAddr_old h.2]
        exact h.1
      · rw [htake]
        refine listRel_snoc (hnats.mono fun n v h => natIn_alloc h) ?_
        simp only [Own.RVal.natIn, hcell]
        exact Own.natCell?_natBody (by unfold Own.natCellMin; omega)
      · refine hready2.congr_external (funext fun l => ?_)
        simp only [refsIn_append, Nat.add_assoc]
      · exact Own.Rc.heapOk_alloc hHok ⟨rfl, Nat.zero_lt_one, fun k hk => by
          simp [Own.natBody] at hk⟩
      · omega
      · intro l hl
        simp [placeAddr, show l ≠ H'.size by omega, haddr l hl]
      · intro j hj
        simp only [ρ3, ρ2]
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
        exact hparams j hj
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        simp only [ρ3, ρ2]
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by omega), Lir.env_insert_ne _ _ (by omega),
            Lir.env_insert_ne _ _ (by omega)]
          exact htagged j (by omega)
        · obtain rfl : j = k := by omega
          rw [List.getElem_append_right (by omega)]
          simp [htwl]
    · refine .inr fun rest => ?_
      obtain ⟨c2, h2⟩ := hfail rest
      exact ⟨c2 + (c + 0), fun clock => by
        rw [← Nat.add_assoc]
        exact Sem.Reaches.star ((hstar rest).trans (hstep1 rest)) (h2 clock)⟩
  · have hlt : ws[k].toNat < 2 ^ 63 := by omega
    have hsmall := rootWrapper_small (alloc := t.alloc) (root := root) (symbol := symbol) hk
    have hc : Lir.Cond.holds .ugt .w64 ws[k] (0x7fffffffffffffff : Word) = false := by
      rw [cond_ugt_w64]
      exact decide_eq_false (by omega)
    let tw := UInt64.ofNat (2 * ws[k].toNat + 1)
    let ρ2 := ρ.insert (2 * arity + k) tw
    let ρ3 := ρ2.insert (3 * arity + k) tw
    have hrun : ∀ rest, Sem.Star (Lir.semStep P) (Lir.atState mem' ctx wfn (3 * k) 0 ρ rest) 0
        (Lir.atState mem' ctx wfn (3 * (k + 1)) 0 ρ3 rest) := fun rest => by
      have h1 := Lir.br_at (p := P) (mem := mem') (ctx := ctx) (rest := rest) (ρ := ρ) (ρ' := ρ)
        (vals := []) (e := ⟨3 * k + 2, []⟩) hw hB (by rw [hBbody]) hBterm hwk rfl
        (by simp [hc]) rfl hsmall rfl
      have h2 := Lir.jump_at (p := P) (mem := mem') (ctx := ctx) (rest := rest) (ρ := ρ2)
        (ρ' := ρ3) (vals := [tw]) (pos := 1) hw hsmall rfl rfl (by simp [ρ2, Lir.Arg.eval]) hBn
        (by rw [hBnp]; rfl)
      rw [show 3 * (k + 1) = 3 * k + 3 by omega]
      refine star_cast ((Lir.star_of_step h1).trans
        (star_assign hw hsmall (by simp) rfl (retag_eval hwk) (Lir.star_of_step h2))) (by simp)
    refine .inl ⟨vs ++ [.lit (.nat ws[k].toNat)], H', tws ++ [tw], mem', addresses', bump',
      slots', lists', _, ρ3, ?_, ?_, ?_, ?_, hHok, hsz, haddr, hS, hSA, ?_, ?_, fun rest =>
        (hstar rest).trans (hrun rest)⟩
    · simp only [htake, placeNats_snoc, hplace, placeNat_small H' hlt]
    · exact listRel_snoc hwords ⟨by simp [tw, valueWord, natWord_of_lt hlt], trivial⟩
    · rw [htake]
      exact listRel_snoc hnats rfl
    · refine ready.congr_external (funext fun l => ?_)
      simp [refsIn_append, Own.Rc.refsIn]
    · intro j hj
      simp only [ρ3, ρ2]
      rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
      exact hparams j hj
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      simp only [ρ3, ρ2]
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by omega), Lir.env_insert_ne _ _ (by omega),
          Lir.env_insert_ne _ _ (by omega)]
        exact htagged j (by omega)
      · obtain rfl : j = k := by omega
        rw [List.getElem_append_right (by omega)]
        simp [htwl]


/-- The words of placed naturals are the naturals' words. -/
theorem natRep_list {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists) {sz : Nat} :
    ∀ {ns : List Nat} {vs : List Own.RVal} {tws : List Word},
      ListRel (fun n v => v.natIn H = some n) ns vs →
      ListRel (fun v w => valueWord addresses v = some w ∧ Own.Plain.Bounded sz v) vs tws →
      ListRel (NatRep mem) ns tws
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hn hns, .cons hw hws => by
    refine .cons ?_ (natRep_list h hns hws)
    rcases natIn_word h hw.1 hn with hsmall | ⟨l, refs, slot, cap, limbs, -, -, -, -, -, hwq, hleaf⟩
    · exact .inl hsmall
    · have hge := hleaf.ge
      unfold Own.natCellMin at hge
      exact .inr ⟨hge, limbs, hwq ▸ NatLeafCell.view hleaf⟩

/-- **The root wrapper** (`Rt.NatCells.rootWrapper t.alloc root arity symbol` at `wfn`, `t` the
`.packed .w64` array functions) on the words `ws` of its `arity` arguments. The run reaches the
root's entry with the tagged words `tws` of the arguments as its parameters, after placing each
argument's natural as the model does, in order (`placeNats`): a word below `2^63` becomes the
immediate `2w + 1`, a word from `2^63` on a fresh counted leaf cell of one limb holding it. Each
placed value is named by its tagged word, which is its natural's word (`NatRep`), and is owned by
the root (one external reference each); the allocator invariant holds, the addresses of `H`'s
cells and the static cells are kept. Whatever the root returns, the wrapper returns. Or the run
stops with `.heap`: an allocation found no room.

Assumed: `t`'s functions are in place (`FnsOk`), the root is a function of `arity` parameters, and
the wrapper's registers are bound to `ws` (`env0`); the allocator invariant, the heap's shape, the
static cells, and that they lie in allocated regions (`StaticAlloc`, given by `StaticHome`
through `StaticHome.staticAlloc`) hold at the entry. -/
theorem rootWrapper_spec {P : Lir.Program} {t : Ops.Fns} (hf : FnsOk P t (.packed .w64))
    {wfn root arity : Nat} {symbol : String}
    (hw : P.funcs[wfn]? = some (Rt.NatCells.rootWrapper t.alloc root arity symbol))
    {rootF : Lir.Func} (hroot : P.funcs[root]? = some rootF) (hrp : rootF.params.length = arity)
    {ws : List Word} (hlen : ws.length = arity) {env0 : Lir.Env}
    (henv : Lir.bindParams {} (List.range arity) ws = some env0)
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hS : StaticNatCells mem S) (hSA : StaticAlloc base bump lists S) :
    (∃ (vs : List Own.RVal) (H' : Own.Heap true) (tws : List Word) (rootEnv : Lir.Env)
      (mem' : Memory) (addresses' : AddressMap) (bump' : Word) (slots' : List Slot)
      (lists' : Nat → List Word) (c : Nat) (ρ : Lir.Env),
      placeNats H (ws.map UInt64.toNat) = (vs, H') ∧
      ListRel (fun v w => valueWord addresses' v = some w) vs tws ∧
      ListRel (NatRep mem') (ws.map UInt64.toNat) tws ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k vs) ctx base
        bump' limit slots' lists' ∧
      Own.Rc.HeapOk H' ∧ (∀ l, l < H.size → addresses' l = addresses l) ∧
      StaticNatCells mem' S ∧ StaticAlloc base bump' lists' S ∧
      Lir.bindParams {} rootF.params tws = some rootEnv ∧
      (∀ rest, Sem.Star (Lir.semStep P)
        (Lir.State.mk mem ctx ({ fn := wfn, label := 0, pos := 0, env := env0 } :: rest)) c
        (Lir.State.mk mem' ctx ({ fn := root, label := 0, pos := 0, env := rootEnv } ::
          { fn := wfn, label := 3 * arity, pos := 1, env := ρ, dsts := [4 * arity] } :: rest))) ∧
      ∀ c' u mem'', Returns1 P root rootEnv mem' ctx c' u mem'' →
        Returns1 P wfn env0 mem ctx (c + c') u mem'') ∨
    ∀ rest, ∃ c, ∀ clock, Sem.Reaches (Lir.semStep P)
      (Lir.State.mk mem ctx ({ fn := wfn, label := 0, pos := 0, env := env0 } :: rest))
      (clock + c) (.resource .heap) := by
  have hparams0 : ∀ j (hj : j < ws.length), env0[j]? = some ws[j] := by
    intro j hj
    have := bindParams_get henv List.nodup_range j (by simp; omega) hj
    rwa [List.getElem_range] at this
  have hinv : ∀ k, k ≤ arity →
      WrapInv P wfn arity ws env0 H addresses mem ext ctx base limit S k ∨
        WrapStop P wfn env0 mem ctx := by
    intro k
    induction k with
    | zero =>
      intro _
      refine .inl ⟨[], H, [], mem, addresses, bump, slots, lists, 0, env0, by simp [placeNats],
        .nil, by simpa using ListRel.nil, ready.congr_external (funext fun l => by
          simp [Own.Rc.refsIn]), hHok, Nat.le_refl _, fun _ _ => rfl, hS, hSA, hparams0,
        fun j hj => absurd hj (Nat.not_lt_zero _), fun rest => .refl _⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | h
      · exact rootWrapper_step hf hw hlen (by omega) h
      · exact .inr h
  rcases hinv arity (Nat.le_refl _) with
    ⟨vs, H', tws, mem', addresses', bump', slots', lists', c, ρ, hplace, hwords, hnats, ready',
      hHok', -, haddr, hS', hSA', -, htagged, hstar⟩ | hstop
  · rw [List.take_of_length_le (Nat.le_of_eq hlen)] at hplace hnats
    have htwl : tws.length = arity := by
      rw [← hwords.length_eq, ← hnats.length_eq, List.length_map, hlen]
    obtain ⟨rootEnv, hbind⟩ := bindParams_length {} rootF.params tws (by rw [hrp, htwl])
    have hargs :
        Lir.evalArgs ρ ((List.range arity).map fun i => .v (3 * arity + i)) = some tws := by
      have := evalArgs_range (3 * arity) tws htagged
      rwa [htwl] at this
    have hlast := rootWrapper_last (alloc := t.alloc) (root := root) (arity := arity)
      (symbol := symbol)
    have hpos : 0 < (wrapLast root arity).body.size := by simp [wrapLast]
    have hst : (wrapLast root arity).body[0]'hpos =
        .call [4 * arity] root ((List.range arity).map fun i => .v (3 * arity + i)) := rfl
    refine .inl ⟨vs, H', tws, rootEnv, mem', addresses', bump', slots', lists', c + 1, ρ, hplace,
      hwords.mono fun _ _ h => h.1, natRep_list ready' hnats hwords, ready', hHok', haddr, hS',
      hSA', hbind, fun rest => (hstar rest).trans (Sem.Star.single
        (Rt.Rc.Array.step_call hw hlast hpos hst hargs hroot hbind)), fun c' u mem'' hret => ?_⟩
    rw [show c + 1 + c' = c + (c' + 0 + 1) by omega]
    refine returns1_of_star (lbl := 3 * arity) (env' := ρ.insert (4 * arity) u) hw hlast rfl
      (by simp [Lir.Arg.eval]) fun rest => ?_
    exact (hstar rest).trans (star_call1 hw hlast hpos hst hargs hroot hbind hret (.refl _))
  · exact .inr hstop

end IxCC.Cfg.Rc.Proof.Array.Cells
