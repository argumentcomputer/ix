import IxCC.Cfg.Rc.Proof.Array.CellsLowerMono
import IxCC.Cfg.Rc.Proof.Array.CellsLibrary

/-! # The layout of a function's cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.functionRaw'` lays a function out chunk by chunk, each chunk the run of
`Rt.NatCells.blockCodeRaw` on one Cfg block (`LoweredCells`, `functionCells'_lowered`).
`Rt.NatCells.function` lowers a library function with the tables `libraryTables R` and maps its
`natOverflow` stops to `heap` (`libraryStops`) before pruning; `functionCells_spec` states both
cases. `CellsCursor` is a lowering position inside such a layout. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left acc x) (foldl_max_ge_init xs (max acc x))

private theorem foldl_max_ge_mem : ∀ {xs : List Nat} {a : Nat}, a ∈ xs → ∀ acc, a ≤ xs.foldl max acc
  | [], _, h, _ => nomatch h
  | x :: xs, a, h, acc => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right acc a) (foldl_max_ge_init xs (max acc a))
    · exact foldl_max_ge_mem hrest (max acc x)

/-- Every block parameter register of `fd` is strictly below `supOf fd`. -/
theorem param_lt_supOf {fd : Cfg.Fun} {i : Nat} {b : Cfg.Block} {p : Nat}
    (hb : fd.blocks[i]? = some b) (hp : p ∈ b.params.map Prod.fst) : p < supOf fd := by
  have hmem : p ∈ fd.blocks.flatMap Cfg.Check.blockDefs :=
    List.mem_flatMap.mpr ⟨b, List.mem_of_getElem? hb, List.mem_append_left _ hp⟩
  have hle : p ≤ maxVar fd := foldl_max_ge_mem hmem 0
  unfold supOf
  omega

/-- A loop-header `PtrEq` guard at Block `1`: Block `0` jumps unconditionally to Block `1` with
the function's parameters, and Block `1` branches on `ga == gb` to fast-path release Block `2`
or falls through to the original loop body at Block `3`. -/
def LoopGuardAt (fd : Cfg.Fun) (F : Lir.Func) (b0 : Cfg.Block) (starts : NatMap Nat) : Prop :=
  mergedOf fd = false ∧ starts.get? 0 = some 1 ∧
  F.blocks[0]? = some { term := .jump { target := 1, args := F.params.map .v } } ∧
  F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧ F.params.length = b0.params.length ∧
  ∃ (prefixLen : Nat) (gp : List VReg) (ga gb : VReg),
    gp.Nodup ∧ (∀ p ∈ gp, supOf fd ≤ p) ∧ (∀ q ∈ gp, ∀ p ∈ F.params, p < q) ∧
    gp.length = b0.params.length ∧
    gp.length = prefixLen + 2 ∧ gp[prefixLen]? = some ga ∧ gp[prefixLen + 1]? = some gb ∧
    F.blocks[1]? = some
      { params := gp, body := #[],
        term := .br .eq .w64 (.v ga) (.v gb) ⟨2, []⟩ ⟨3, gp.map .v⟩,
        cold := false }

/-- `LoopGuardAt` is incompatible with Block `1` carrying `b0`'s source parameters (since `gp`
is strictly above `supOf fd` while `b0.params` are strictly below `supOf fd`). -/
theorem not_loopGuardAt_of_head1 {fd : Cfg.Fun} {F : Lir.Func} {b0 : Cfg.Block}
    {starts : NatMap Nat} {tb : Lir.Block}
    (hb0 : fd.blocks[0]? = some b0)
    (h1 : F.blocks[1]? = some tb) (hp : tb.params = headParams fd 0 b0) :
    ¬ LoopGuardAt fd F b0 starts := by
  intro ⟨hm, _, _, _, _, _, pfx, gp, ga, gb, _, hgpSup, _, _, _, hga, _, hbr1⟩
  rw [h1, Option.some.injEq] at hbr1
  have hgpEq : gp = b0.params.map Prod.fst := by
    have := congrArg Lir.Block.params hbr1
    simpa [hp, headParams, hm] using this.symm
  have hgaMem : ga ∈ gp := List.mem_of_getElem? hga
  have hge := hgpSup ga hgaMem
  have hlt := param_lt_supOf hb0 (hgpEq ▸ hgaMem)
  omega

/-- **What a function's cell lowering lays out**: each Cfg block `i` has a chunk at
`starts.get? i` (or at `3` when `i = 0` under a loop-header `PtrEq` guard at Block `1`) holding
the blocks of a run of `Rt.NatCells.blockCodeRaw` from its head. -/
structure LoweredCells (R : Rt.NatCells.CellTables) (f : Fir.FunId) (fd : Cfg.Fun) (F : Lir.Func)
    (starts : NatMap Nat) : Prop where
  edges : ∀ {i : Nat} {b : Cfg.Block} {e : Cfg.Edge}, fd.blocks[i]? = some b → e ∈ b.term.edges →
    e.back = decide (e.target ≤ i)
  chunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
    (∃ eoff, starts.get? i = some eoff ∧
      (mergedOf fd = false → 0 < i → 2 ≤ eoff) ∧
      (off = eoff ∨ (i = 0 ∧ eoff = 1 ∧ off = 3 ∧ LoopGuardAt fd F b starts))) ∧
    Holds f F off starts C ∧ supOf fd ≤ fr ∧
    (Rt.NatCells.blockCodeRaw f R (useCounts fd) i b).run (openSt fr (headParams fd i b)) =
      .ok ((), stF) ∧
    Ext C stF ∧ ¬ Open stF ∧ (mergedOf fd = false → off = 1 → ∀ pb ∈ C, pb.term.noLoc0 = true)
  mono : ∀ {i j oi oj : Nat}, starts.get? i = some oi → starts.get? j = some oj → i ≤ j → oi ≤ oj
  head : ∀ {i : Nat} {b : Cfg.Block} {oi : Nat}, fd.blocks[i]? = some b → starts.get? i = some oi →
    (∃ tb, F.blocks[oi]? = some tb ∧ tb.params = headParams fd i b) ∨
    (i = 0 ∧ oi = 1 ∧ LoopGuardAt fd F b starts ∧
      ∃ tb, F.blocks[3]? = some tb ∧ tb.params = headParams fd 0 b)
  entry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 → ∃ o0, starts.get? 0 = some o0 ∧
    ((mergedOf fd = true ∧ o0 = 0 ∧ F.params = b0.params.map (·.1)) ∨
     (mergedOf fd = false ∧
      F.blocks[0]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
      0 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧
      F.params.length = b0.params.length) ∨
     (∃ pa pb,
      F.blocks[0]? = some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } ∧
      ((mergedOf fd = true ∧ o0 = 2 ∧ F.params = b0.params.map (·.1)) ∨
       (mergedOf fd = false ∧
        F.blocks[2]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
        2 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧
        F.params.length = b0.params.length))) ∨
     LoopGuardAt fd F b0 starts)

/-- A lowered cells function has no `PtrEq` entry guard or loop-header guard. -/
def LoweredCells.Unguarded (F : Lir.Func) (starts : NatMap Nat) : Prop :=
  (∀ pa pb, starts.get? 0 ≠ some 0 →
    F.blocks[0]? ≠ some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ }) ∧
  (∀ fd b0, fd.blocks[0]? = some b0 → ¬ LoopGuardAt fd F b0 starts)

/-- `LoopGuardAt` transfers between any two `starts` maps witnessing `LoweredCells` for the same
function (since `F.blocks[0]? = jump 1` forces `starts0.get? 0 = some 1`). -/
theorem loopGuardAt_of_lowered {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {b0 : Cfg.Block} {F : Lir.Func} {starts starts0 : NatMap Nat}
    (hb0 : fd.blocks[0]? = some b0) (layout0 : LoweredCells R f fd F starts0)
    (hlg : LoopGuardAt fd F b0 starts) :
    LoopGuardAt fd F b0 starts0 := by
  have hstart0 : starts0.get? 0 = some 1 := by
    obtain ⟨o0, ho0, h1 | h2 | ⟨_, _, hbr, _⟩ | h5⟩ := layout0.entry hb0
    · rw [hlg.1] at h1; cases h1.1
    · have hj := h2.2.1
      rw [hlg.2.2.1, Option.some.injEq] at hj
      have ht := congrArg Lir.Block.term hj
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      rw [ht.1]; exact ho0
    · rw [hlg.2.2.1] at hbr; cases hbr
    · exact h5.2.1
  exact ⟨hlg.1, hstart0, hlg.2.2⟩

theorem blockCells_run (f : Fir.FunId) (R : Rt.NatCells.CellTables) (uses : NatMap Nat)
    (i : Nat) (e : Bool) (b : Cfg.Block) (fr : Nat) :
    (Rt.NatCells.blockRaw f R uses i e b).run { fresh := fr } =
      (Rt.NatCells.blockCodeRaw f R uses i b).run
        (openSt fr (if e then [] else b.params.map (·.1))) := rfl

/-- **Each Cfg block's chunk under the cell lowering**, from the supply threaded so far. -/
theorem chunksCells_spec {f : Fir.FunId} {R : Rt.NatCells.CellTables} {uses : NatMap Nat}
    {merged : Bool} :
    ∀ {bs : List Cfg.Block} {k fresh : Nat} {cs : List (List PBlock)} {fresh' : Nat},
      Rt.NatCells.chunksRaw f R uses merged (bs.zipIdx k) fresh = .ok (cs, fresh') →
      cs.length = bs.length ∧ ∀ {i : Nat} {b : Cfg.Block}, bs[i]? = some b →
        ∃ C fr stF, cs[i]? = some C ∧ fresh ≤ fr ∧
          (Rt.NatCells.blockCodeRaw f R uses (k + i) b).run
            (openSt fr (if merged && k + i == 0 then [] else b.params.map (·.1))) =
              .ok ((), stF) ∧
          chunkBlocks f stF = .ok C
  | [], k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_nil, Rt.NatCells.chunksRaw, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun hb => by simp at hb⟩
  | b :: bs, k, fresh, cs, fresh', h => by
    simp only [List.zipIdx_cons, Rt.NatCells.chunksRaw, bind, Except.bind] at h
    cases hb : (Rt.NatCells.blockRaw f R uses k (merged && k == 0) b).run { fresh } with
    | error e => simp [hb] at h
    | ok p =>
      obtain ⟨u, st⟩ := p
      simp only [hb] at h
      cases hC : chunkBlocks f st with
      | error e => simp [hC] at h
      | ok C =>
        simp only [hC] at h
        cases hr : Rt.NatCells.chunksRaw f R uses merged (bs.zipIdx (k + 1)) st.fresh with
        | error e => simp [hr] at h
        | ok q =>
          obtain ⟨rest, fr'⟩ := q
          simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          rw [blockCells_run] at hb
          have hg := mono_blockCodeCells hb (labels_openSt _ _) (open_openSt _ _)
          obtain ⟨hlen, hrest⟩ := chunksCells_spec hr
          refine ⟨by simp [hlen], fun {i b'} hb' => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
            subst hb'
            exact ⟨C, fresh, st, rfl, Nat.le_refl _, by simpa using hb, hC⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hb'
            obtain ⟨C', fr, stF, hC', hfr, hrun, hcb⟩ := hrest hb'
            refine ⟨C', fr, stF, by simpa using hC', Nat.le_trans hg.fresh hfr, ?_, hcb⟩
            rw [show k + (i + 1) = k + 1 + i by omega]
            exact hrun

theorem loweredCells_of {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun} {F : Lir.Func}
    {cs : List (List PBlock)} {sup' fr' first : Nat} {entry body : List Lir.Block}
    (hm : misordered fd = none)
    (hc : Rt.NatCells.chunksRaw f R (useCounts fd) (mergedOf fd) fd.blocks.zipIdx sup' =
      .ok (cs, fr'))
    (hno0 : (cs.headD []).all (fun b => b.term.noLoc0) = true)
    (hr : resolveChunks f (chunkStarts first cs).1 cs.zipIdx = .ok body) (hsup : supOf fd ≤ sup')
    (hF : F.blocks = (entry ++ body).toArray) (hfirst : entry.length = first)
    (hentry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      (mergedOf fd = true ∧ first = 0 ∧ F.params = b0.params.map (·.1)) ∨
      (mergedOf fd = false ∧
        F.blocks[0]? = some { term := .jump { target := first, args := F.params.map .v } } ∧
        0 < first ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧
        F.params.length = b0.params.length)) :
    LoweredCells R f fd F (chunkStarts first cs).1 ∧ cs.length = fd.blocks.length ∧
      ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
  obtain ⟨hlen, hcs⟩ := chunksCells_spec (k := 0) hc
  have hst : ∀ i < cs.length, (chunkStarts first cs).1.get? i = some (chunkOff first cs i) := by
    intro i hi
    rw [chunkStarts_get, ite_eq_left hi]
  have hfirstGe : ∀ {i : Nat}, mergedOf fd = false → 0 < i → i < cs.length →
      2 ≤ chunkOff first cs i := by
    intro i hmf hiPos hiLt
    have h0Lt : 0 < fd.blocks.length := by omega
    obtain ⟨b0, hb0⟩ : ∃ b0, fd.blocks[0]? = some b0 := ⟨_, List.getElem?_eq_getElem h0Lt⟩
    have hfirstPos : 0 < first := by
      rcases hentry hb0 with ⟨hmt, _, _⟩ | ⟨_, _, hpos, _, _, _⟩
      · rw [hmf] at hmt; cases hmt
      · exact hpos
    obtain ⟨C0, fr0, stF0, hC0, _, hrun0, hcb0⟩ := hcs hb0
    obtain ⟨hext0, hnoOpen0, -⟩ := chunkBlocks_ok hcb0
    have hg0 := mono_blockCodeCells hrun0 (labels_openSt _ _) (open_openSt _ _)
    have hC0Pos : 0 < C0.length := by
      rcases hg0.cur (open_openSt _ _) with ⟨_, hopen, _, _⟩ | ⟨pb0, hq, _, _⟩
      · exact absurd hopen hnoOpen0
      · exact (List.getElem?_eq_some_iff.mp (hext0.done hq)).1
    cases hcsL : cs with
    | nil => simp [hcsL] at hiLt
    | cons hd tl =>
      rw [hcsL] at hC0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hC0
      subst hd
      cases i with
      | zero => omega
      | succ i' =>
        simp only [chunkOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
  have hchunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
      (∃ eoff, (chunkStarts first cs).1.get? i = some eoff ∧
        (mergedOf fd = false → 0 < i → 2 ≤ eoff) ∧
        (off = eoff ∨ (i = 0 ∧ eoff = 1 ∧ off = 3 ∧ LoopGuardAt fd F b (chunkStarts first cs).1))) ∧
      Holds f F off (chunkStarts first cs).1 C ∧ supOf fd ≤ fr ∧
      (Rt.NatCells.blockCodeRaw f R (useCounts fd) i b).run (openSt fr (headParams fd i b)) =
        .ok ((), stF) ∧
      Ext C stF ∧ ¬ Open stF ∧ (mergedOf fd = false → off = 1 → ∀ pb ∈ C, pb.term.noLoc0 = true) := by
    intro i b hb
    obtain ⟨C, fr, stF, hC, hfr, hrun, hcb⟩ := hcs hb
    have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hC).1
    obtain ⟨hext, hno, -⟩ := chunkBlocks_ok hcb
    refine ⟨chunkOff first cs i, C, fr, stF,
      ⟨chunkOff first cs i, hst i hi, fun hmf hiPos => hfirstGe hmf hiPos hi, .inl rfl⟩,
      fun {j b'} hj => ?_, Nat.le_trans hsup hfr, by simpa [headParams] using hrun, hext, hno, ?_⟩
    · obtain ⟨lb, hres, hbody⟩ := resolveChunks_spec (k := 0) hr hC hj
      refine ⟨lb, ?_, ?_⟩
      · rw [Nat.zero_add] at hres
        simpa [NatMap.getD, hst i hi] using hres
      · rw [hF, List.getElem?_toArray, chunkOff, ← hfirst, Nat.add_assoc,
          List.getElem?_append_right (by omega)]
        simpa using hbody
    · intro hmf hoff1 pb hpb
      cases i with
      | zero =>
        have hhd : cs.headD [] = C := by
          cases hcsL : cs with
          | nil => simp [hcsL] at hC
          | cons hd tl =>
            rw [hcsL] at hC; simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
            simp [hC]
        rw [hhd] at hno0
        exact List.all_eq_true.mp hno0 pb hpb
      | succ i' =>
        have hge2 : 2 ≤ chunkOff first cs (i' + 1) := hfirstGe hmf (Nat.zero_lt_succ i') hi
        omega
  refine ⟨⟨fun hb he => misordered_none hm hb he, hchunk, ?_, ?_, ?_⟩, by simpa using hlen, hst⟩
  · intro i j oi oj hi hj hij
    rw [chunkStarts_get] at hi hj
    split at hi
    · split at hj
      · cases hi; cases hj; exact chunkOff_mono first cs hij
      · cases hj
    · cases hi
  · intro i b oi hb hoi
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, _, rfl | ⟨rfl, rfl, rfl, hlg⟩⟩, hH, -, hrun, hext, hno, _⟩ := hchunk hb
    · rw [hoi] at hoff; cases hoff
      exact .inl (chunk_head hH (mono_blockCodeCells hrun (labels_openSt _ _) (open_openSt _ _)) hext hno)
    · rw [hoi] at hoff; cases hoff
      exact .inr ⟨rfl, rfl, hlg, chunk_head hH (mono_blockCodeCells hrun (labels_openSt _ _) (open_openSt _ _)) hext hno⟩
  · intro b0 hb0
    have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
    refine ⟨first, by simpa [chunkOff] using hst 0 h0, ?_⟩
    rcases hentry hb0 with ⟨h1, h2, h3⟩ | h
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr (.inl h)

/-- **`Rt.NatCells.functionRaw'` lays its function out as `LoweredCells` and `Unguarded`.** -/
theorem functionCells'_lowered_unguarded {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : Rt.NatCells.functionRaw' R f fd = .ok (params, raw)) (name : String) (conv : Lir.Conv) :
    ∃ starts,
      LoweredCells R f fd { name, params, results := 1, blocks := raw.toArray, conv } starts ∧
      LoweredCells.Unguarded { name, params, results := 1, blocks := raw.toArray, conv } starts := by
  unfold Rt.NatCells.functionRaw' at h
  cases hb : fd.blocks.head? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    have hb0 : fd.blocks[0]? = some b0 := by
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
    simp only [hb, bind, Except.bind] at h
    cases hm : misordered fd with
    | some b => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hm] at h
      generalize hmg : (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = mg at h
      have hmerged : mergedOf fd = mg := hmg
      generalize hsup : max fd.vars (maxVar fd + 1) = sup at h
      have hsupOf : supOf fd = sup := hsup
      cases mg with
      | true =>
        simp only [↓reduceIte] at h
        cases hc : Rt.NatCells.chunksRaw f R (useCounts fd) true fd.blocks.zipIdx sup with
        | error e => simp [hc] at h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          simp only [hc] at h
          cases hno0 : (cs.headD []).all (fun b => b.term.noLoc0) with
          | false =>
            rw [hno0] at h
            simp [throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            rw [hno0] at h
            simp only [↓reduceIte, pure, Except.pure] at h
            cases hr : resolveChunks f (chunkStarts 0 cs).1 cs.zipIdx with
            | error e => simp [hr] at h
            | ok body =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hlow := loweredCells_of
                (F := { name, params := b0.params.map Prod.fst, results := 1, blocks := body.toArray, conv })
                (entry := []) (first := 0) hm (by rw [hmerged]; exact hc) hno0
                hr (Nat.le_of_eq hsupOf) rfl rfl (by
                  intro b0' hb0'
                  rw [hb0] at hb0'
                  cases hb0'
                  exact .inl ⟨hmerged, rfl, rfl⟩)
              refine ⟨_, hlow.1, ⟨fun pa pb hne0 _ => ?_, fun fd' b0' _ hlg => ?_⟩⟩
              · have h0 : 0 < cs.length := by rw [hlow.2.1]; exact (List.getElem?_eq_some_iff.1 hb0).1
                exact hne0 (by simpa [chunkOff] using hlow.2.2 0 h0)
              · have h0 : 0 < cs.length := by rw [hlow.2.1]; exact (List.getElem?_eq_some_iff.1 hb0).1
                have hs0 : (chunkStarts 0 cs).1.get? 0 = some 0 := by simpa [chunkOff] using hlow.2.2 0 h0
                have h1 := hlg.2.1
                rw [hs0] at h1; cases h1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hc : Rt.NatCells.chunksRaw f R (useCounts fd) false fd.blocks.zipIdx
            (sup + b0.params.length) with
        | error e => simp [hc] at h
        | ok v =>
          obtain ⟨cs, fr'⟩ := v
          simp only [hc] at h
          cases hno0 : (cs.headD []).all (fun b => b.term.noLoc0) with
          | false =>
            rw [hno0] at h
            simp [throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            rw [hno0] at h
            simp only [↓reduceIte, pure, Except.pure] at h
            cases hr : resolveChunks f (chunkStarts 1 cs).1 cs.zipIdx with
            | error e => simp [hr] at h
            | ok body =>
              simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hlen, hcs⟩ := chunksCells_spec (k := 0) hc
              have h0 : 0 < cs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hb0).1
              have hs0 : (chunkStarts 1 cs).1.getD 0 1 = 1 := by
                simp [NatMap.getD, chunkStarts_get, h0, chunkOff]
              let ps' := (List.range b0.params.length).map (sup + ·)
              let e0 : Lir.Block := { term := .jump { target := (chunkStarts 1 cs).1.getD 0 1, args := ps'.map .v } }
              have hlow := loweredCells_of
                (F := { name, params := ps', results := 1, blocks := (e0 :: body).toArray, conv })
                (entry := [e0])
                (first := 1) hm (by rw [hmerged]; exact hc) hno0 hr
                (by rw [hsupOf]; omega) rfl rfl (by
                  intro b0' hb0'
                  rw [hb0] at hb0'
                  cases hb0'
                  refine .inr ⟨hmerged, by simp [e0, hs0], by omega, ?_, ?_, by simp [ps']⟩
                  · exact List.Pairwise.map _ (fun a b h e => h (by simp at e; omega)) List.nodup_range
                  · intro p hp
                    simp only [ps', List.mem_map, List.mem_range] at hp
                    obtain ⟨a, -, rfl⟩ := hp
                    rw [hsupOf]
                    omega)
              refine ⟨_, hlow.1, ⟨fun pa pb _ hbr0 => by simp at hbr0, fun fd' b0' _ hlg => ?_⟩⟩
              obtain ⟨_, _, _, _, _, _, pfx, gp, ga, gb, _, _, hgtP, _, _, hga, _, hbr1⟩ := hlg
              have hs01 : (chunkStarts 1 cs).1.get? 0 = some 1 := by
                simpa [chunkOff] using hlow.2.2 0 h0
              obtain ⟨C0, fr0, stF0, hC0, _, hrun0, hcb0⟩ := hcs hb0
              obtain ⟨hext0, hno0', -⟩ := chunkBlocks_ok hcb0
              have h0H : Holds f { name, params := ps', results := 1, blocks := (e0 :: body).toArray, conv }
                  1 (chunkStarts 1 cs).1 C0 := by
                intro j b' hj
                obtain ⟨lb, hres, hbody⟩ := resolveChunks_spec (k := 0) hr hC0 hj
                refine ⟨lb, ?_, ?_⟩
                · rw [Nat.zero_add] at hres
                  simpa [NatMap.getD, hs01] using hres
                · simpa [List.getElem?_toArray, List.getElem?_cons_succ, Nat.add_comm] using hbody
              obtain ⟨tb0, htb0, htb0P⟩ :=
                chunk_head h0H (mono_blockCodeCells hrun0 (labels_openSt _ _) (open_openSt _ _)) hext0 hno0'
              have htbEq := Option.some.inj (htb0.symm.trans hbr1)
              have hgpEq : gp = b0.params.map Prod.fst := by
                have := congrArg Lir.Block.params htbEq
                simpa [htb0P, headParams, hmerged] using this.symm
              have hgaMem : ga ∈ gp := List.mem_of_getElem? hga
              have hgaLt : ga < sup := hsupOf ▸ param_lt_supOf hb0 (hgpEq ▸ hgaMem)
              have hp0Pos : 0 < b0.params.length := by
                have := (List.getElem?_eq_some_iff.mp hga).1
                have := congrArg List.length hgpEq
                simp at this; omega
              have hsupMem : sup ∈ ps' := by
                simp only [ps', List.mem_map, List.mem_range]
                exact ⟨0, hp0Pos, by omega⟩
              exact Nat.lt_asymm hgaLt (hgtP ga hgaMem sup hsupMem)

/-- **`Rt.NatCells.functionRaw'` lays its function out as `LoweredCells` says.** -/
theorem functionCells'_lowered {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : Rt.NatCells.functionRaw' R f fd = .ok (params, raw)) (name : String) (conv : Lir.Conv) :
    ∃ starts,
      LoweredCells R f fd { name, params, results := 1, blocks := raw.toArray, conv } starts :=
  let ⟨starts, hL, _⟩ := functionCells'_lowered_unguarded h name conv
  ⟨starts, hL⟩

/-- The tables `Rt.NatCells.function` lowers `f` with: `libraryTables R` (no slow entries) for a
library function, `R` otherwise. -/
def funTables (R : Rt.NatCells.CellTables) (f : Fir.FunId) : Rt.NatCells.CellTables :=
  if R.slow.library f then libraryTables R else R

/-- The blocks `Rt.NatCells.function` prunes for `f`: a library function's `natOverflow` stops
become `heap` stops. -/
def funBlocks (R : Rt.NatCells.CellTables) (f : Fir.FunId) (raw : List Lir.Block) :
    List Lir.Block :=
  if R.slow.library f then Rt.NatCells.libraryStops raw else raw

/-- **Unpack `Rt.NatCells.function`**: `functionRaw'` under `funTables R f` gives `raw`, and the
function is the split, pruned `funBlocks R f raw`. A user function is `functionRaw' R` pruned as
is (`function_user`); a library function is `functionRaw' (libraryTables R)` with its
`natOverflow` stops made `heap` before pruning (`function_library`), so its blocks are not the
chunks `LoweredCells` describes but their `PBlock.libStop` images (`holds_libraryStops`). -/
theorem functionCells_spec {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {conv : Lir.Conv} {F : Lir.Func} (h : Rt.NatCells.function R f fd conv = .ok F) :
    ∃ params raw, Rt.NatCells.functionRaw' (funTables R f) f fd = .ok (params, raw) ∧
      reachClosed (funBlocks R f raw) (reachable (funBlocks R f raw)) = true ∧
      F = Lir.Func.splitCriticalEdges
        { name := s!"f{f}", params, results := 1,
          blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray,
          conv } := by
  cases hl : R.slow.library f with
  | true =>
    obtain ⟨params, raw, hraw, hc, hF⟩ := function_library h hl
    refine ⟨params, raw, ?_, ?_, ?_⟩
    · simpa [funTables, hl] using hraw
    · simpa [funBlocks, hl] using hc
    · simpa [funBlocks, hl] using hF
  | false =>
    obtain ⟨params, raw, hraw, hc, hF⟩ := function_user h hl
    refine ⟨params, raw, ?_, ?_, ?_⟩
    · simpa [funTables, hl] using hraw
    · simpa [funBlocks, hl] using hc
    · simpa [funBlocks, hl] using hF

/-- Unpack `Rt.NatCells.functions`. -/
theorem functionsCells_spec {R : Rt.NatCells.CellTables} {P : Cfg.Program} {fs : List Nat}
    {funcs : List Lir.Func} (h : Rt.NatCells.functions R P fs = .ok funcs) :
    funcs.length = fs.length ∧ ∀ {i f : Nat}, fs[i]? = some f →
      ∃ fd F, P.fun? f = some fd ∧ Rt.NatCells.function R f fd .internal = .ok F ∧
        funcs[i]? = some F :=
  functions_spec h

theorem functionCells'_head {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (hraw : Rt.NatCells.functionRaw' R f fd = .ok (params, raw)) :
    ∃ b0, fd.blocks.head? = some b0 ∧ fd.blocks[0]? = some b0 := by
  unfold Rt.NatCells.functionRaw' at hraw
  cases hb : fd.blocks.head? with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
  | some b0 =>
    refine ⟨b0, rfl, ?_⟩
    cases hbl : fd.blocks with
    | nil => simp [hbl] at hb
    | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]

/-- `Rt.NatCells.function` preserves the function's arity (`F.params.length = fd.params.length`)
and calling convention (`F.conv = conv`). -/
theorem functionCells_params {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {conv : Lir.Conv} {F : Lir.Func} (h : Rt.NatCells.function R f fd conv = .ok F) :
    F.params.length = fd.params.length ∧ F.conv = conv := by
  obtain ⟨params, raw, hraw, _, rfl⟩ := functionCells_spec h
  obtain ⟨starts, hL⟩ := functionCells'_lowered hraw s!"f{f}" conv
  obtain ⟨b0, hhead, h0⟩ := functionCells'_head hraw
  let F0 : Lir.Func :=
    { name := s!"f{f}", params, results := 1,
      blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray, conv }
  have hspP : F0.splitCriticalEdges.params = F0.params := by
    unfold Lir.Func.splitCriticalEdges; dsimp only; split <;> rfl
  have hspC : F0.splitCriticalEdges.conv = F0.conv := by
    unfold Lir.Func.splitCriticalEdges; dsimp only; split <;> rfl
  refine ⟨?_, hspC⟩
  rw [hspP]
  obtain ⟨_, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩⟩ | hlg⟩ := hL.entry h0
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
    exact congrArg List.length hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
    exact congrArg List.length hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hp
  · simp only [F0, Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
    exact hlg.2.2.2.2.2.1

/-- A function lowered by `Rt.NatCells.functionRaw'` has at least one block. -/
theorem functionCells'_ne_nil {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (hraw : Rt.NatCells.functionRaw' R f fd = .ok (params, raw)) : raw ≠ [] := by
  obtain ⟨starts, hL⟩ := functionCells'_lowered hraw "" .internal
  obtain ⟨b0, -, hb0⟩ := functionCells'_head hraw
  obtain ⟨o0, ho0, _⟩ := hL.entry hb0
  rcases hL.head hb0 ho0 with ⟨tb, htb, _⟩ | ⟨_, _, _, tb, htb, _⟩ <;>
  · intro hnil; subst hnil; simp at htb

theorem funBlocks_ne_nil {R : Rt.NatCells.CellTables} {f : Nat} {raw : List Lir.Block}
    (h : raw ≠ []) : funBlocks R f raw ≠ [] := by
  unfold funBlocks
  split
  · rw [libraryStops_eq_map]
    exact fun hm => h (List.map_eq_nil_iff.1 hm)
  · exact h

/-- **Single-function pruning simulation for the cell lowering**: from the unpruned blocks
`funBlocks R f raw` to their pruning. -/
theorem functionCells_pruned {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block} {name : String} {conv : Lir.Conv}
    (hraw : Rt.NatCells.functionRaw' (funTables R f) f fd = .ok (params, raw))
    (hclosed : reachClosed (funBlocks R f raw) (reachable (funBlocks R f raw)) = true) :
    Lir.FuncSim
      { name, params, results := 1, blocks := (funBlocks R f raw).toArray, conv }
      { name, params, results := 1,
        blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray, conv }
      (Kept (funBlocks R f raw) (reachable (funBlocks R f raw))) :=
  prune_sim rfl hclosed (reachable_zero _) (funBlocks_ne_nil (functionCells'_ne_nil hraw))

/-! ## Lowering positions -/

/-- A cell-lowering position matching a source `Cfg.Frame` to a target `Lir.Frame`: the rest of
the source block lowers, from `state`, to the blocks of its chunk. -/
def CellsCursor (R : Rt.NatCells.CellTables) (P : Cfg.Program) (lp : Lir.Program)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop :=
  ∃ (fd : Cfg.Fun) (block : Cfg.Block) (function : Lir.Func)
    (starts : NatMap Nat) (off : Nat) (chunk : List PBlock) (state final : St),
    P.fun? source.fn = some fd ∧ fd.blocks[source.blk]? = some block ∧
    lp.funcs[source.fn]? = some function ∧ LoweredCells R source.fn fd function starts ∧
    (∃ eoff, starts.get? source.blk = some eoff ∧ eoff ≤ off) ∧
    Holds source.fn function off starts chunk ∧
    (restActCells source.fn R (useCounts fd) source.blk block source.rest).run state =
      .ok ((), final) ∧
    Ext chunk final ∧ Labels state ∧ Open state ∧ supOf fd ≤ state.fresh ∧
    (∃ pre, pre ++ source.rest = block.body) ∧
    target.fn = source.fn ∧ target.label = off + state.cur ∧ target.pos = state.acc.length

theorem CellsCursor.withEnvs {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} (cursor : CellsCursor R P lp source target)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    CellsCursor R P lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } := cursor

theorem CellsCursor.head {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {f i offset : Nat} {fd : Cfg.Fun} {block : Cfg.Block}
    {function : Lir.Func} {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredCells R f fd function starts)
    (blockLookup : fd.blocks[i]? = some block) (start : starts.get? i = some offset)
    (hnoLoop : i = 0 → ¬ LoopGuardAt fd function block starts)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) :
    CellsCursor R P lp { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨off, chunk, fresh, final, ⟨eoff, hoff, _, rfl | ⟨rfl, _, _, hlg⟩⟩, held, supply, lowering, extension, _⟩ :=
    layout.chunk blockLookup
  · rw [start] at hoff
    cases hoff
    refine ⟨fd, block, function, starts, offset, chunk, openSt fresh (headParams fd i block), final,
      sourceLookup, blockLookup, targetLookup, layout, ⟨offset, start, Nat.le_refl _⟩, held, ?_, extension,
      labels_openSt _ _, open_openSt _ _, supply, ⟨[], rfl⟩, rfl, ?_, ?_⟩
    · rw [restCells_body]
      exact lowering
    · simp [openSt]
    · simp [openSt]
  · exact absurd hlg (hnoLoop rfl)

theorem CellsCursor.head_loop {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {f : Nat} {fd : Cfg.Fun} {block : Cfg.Block}
    {function : Lir.Func} {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredCells R f fd function starts)
    (blockLookup : fd.blocks[0]? = some block)
    (hlg : LoopGuardAt fd function block starts)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) :
    CellsCursor R P lp { fn := f, blk := 0, rest := block.body, env := sourceEnv }
      { fn := f, label := 3, pos := 0, env := targetEnv } := by
  obtain ⟨off, chunk, fresh, final, ⟨eoff, hoff, _, rfl | ⟨_, heoff, rfl, _⟩⟩, held, supply, lowering, extension, hnoOpen, _⟩ :=
    layout.chunk blockLookup
  · exfalso
    rw [hlg.2.1] at hoff; cases hoff
    obtain ⟨tb, htb, htp⟩ :=
      chunk_head held (mono_blockCodeCells lowering (labels_openSt _ _) (open_openSt _ _)) extension hnoOpen
    exact not_loopGuardAt_of_head1 blockLookup htb htp hlg
  · refine ⟨fd, block, function, starts, 3, chunk, openSt fresh (headParams fd 0 block), final,
      sourceLookup, blockLookup, targetLookup, layout, ⟨1, hlg.2.1, by decide⟩, held, ?_, extension,
      labels_openSt _ _, open_openSt _ _, supply, ⟨[], rfl⟩, rfl, ?_, ?_⟩
    · rw [restCells_body]
      exact lowering
    · simp [openSt]
    · simp [openSt]

end IxCC.Cfg.Rc.Proof.Array.Cells
