import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGates
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate
import IxCC.Fir.Proof.Shape
import IxCC.Own.Plain.Proof.Owned.Array

/-! # The table facts of a `Nat` primitive in the cells layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The premises of `instrRaw_prim_sim'` that are facts about the tables a cells compile lowers with
(`cellsTablesOf F P pairs slow` over the layout `cellsL F P`), proved from those tables, the
word-boxing check (`BoxInstrOk`) and the shape facts of the operands and the result:

* `cellsLayout_varWidth`, `cells_hkeeps`: a raw register of the cells layout passes `keepsRaw` at
  its certified shape;
* `cells_hcmpx`: a comparison's result is tagged;
* `cells_htag64`: on a path that `rawLowered` does not lower raw, a raw 64-bit operand holds a
  natural below `2^63`;
* `cells_hb64`: a register `below64` marks holds a natural below `2^64`, given that the register
  shape `boundedRegs` reads for it is bounded by its certified shape (`RegBoundOk`);
* `cells_hval`, `cells_hden`: the certified shape and the denotation of the model's result.

`toList` of a `NatMap` may list a stale entry of a key on a trie that `insert` did not build, and
`ofList` keeps the last entry of a key; the lookups of `cellsLayout` and `boundedRegs` are read
back through `get?_foldl_mem`, which needs no invariant of the trie. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Lookups in a map built from a list -/

/-- A key's value in a map built by inserting the pairs of `xs` into `m` is one of the pairs, or
the key's value in `m`. -/
theorem get?_foldl_mem {α : Type} {g : NatMap α → Nat × α → NatMap α}
    (hg : ∀ m p, g m p = m.insert p.1 p.2) :
    ∀ (xs : List (Nat × α)) (m : NatMap α) {k : Nat} {x : α},
      (xs.foldl g m).get? k = some x → (k, x) ∈ xs ∨ m.get? k = some x
  | [], _, _, _, h => .inr h
  | p :: xs, m, k, x, h => by
    rw [List.foldl_cons] at h
    rcases get?_foldl_mem hg xs (g m p) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [hg, Src.NatMap.get?_insert] at h
      split at h
      · rename_i hk
        cases h
        subst hk
        exact .inl (List.mem_cons_self ..)
      · exact .inr h

/-- A key's value in `NatMap.ofList xs` is a pair of `xs`. -/
theorem ofList_get?_mem {α : Type} {xs : List (Nat × α)} {k : Nat} {x : α}
    (h : (NatMap.ofList xs).get? k = some x) : (k, x) ∈ xs := by
  rcases get?_foldl_mem (fun _ _ => rfl) xs .leaf h with h | h
  · exact h
  · simp [Src.NatMap.get?] at h

/-- A member of `NatSet.ofList ks` is in `ks`. -/
theorem natSet_ofList_mem {ks : List Nat} {k : Nat}
    (h : (Src.NatSet.ofList ks).contains k = true) : k ∈ ks := by
  simp only [Src.NatMap.contains, Option.isSome_iff_exists] at h
  obtain ⟨u, hu⟩ := h
  have hm := ofList_get?_mem hu
  simp only [List.mem_map] at hm
  obtain ⟨k', hk', he⟩ := hm
  cases he
  exact hk'

/-! ## Raw registers of the cells layout -/

/-- **A raw register of `cellsLayout W L` passes `keepsRaw`** at its certified shape. -/
theorem cellsLayout_varWidth {W : WordDefs.WordDefs} {L : Raw.ArrLayout} {f y : Nat}
    {w : Src.Width} (h : (NatCells.cellsLayout W L).varWidth f y = some w) :
    NatCells.keepsRaw w ((L.cert.fn f).var y) (W.mem f y) = true := by
  simp only [Raw.ArrLayout.varWidth, NatCells.cellsLayout, Src.NatMap.getD] at h
  cases hf : (NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, NatMap.ofList (m.toList.filter fun (x, w) =>
        NatCells.keepsRaw w ((L.cert.fn f).var x) (W.mem f x))))).get? f with
  | none =>
    rw [hf] at h
    simp [Src.NatMap.get?] at h
  | some m' =>
    rw [hf] at h
    simp only [Option.getD_some] at h
    have hm := ofList_get?_mem hf
    simp only [List.mem_map] at hm
    obtain ⟨⟨f0, m⟩, -, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hy := ofList_get?_mem h
    simp only [List.mem_filter] at hy
    exact hy.2

theorem cellTables_varWidth (l : Native.Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded bounded63 : NatMap Src.NatSet) (f x : Nat) :
    (NatCells.cellTables l L consumed slow bounded bounded63).varWidth f x = L.varWidth f x :=
  rfl

theorem cellTables_below64 (l : Native.Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded bounded63 : NatMap Src.NatSet) (f y : Nat) :
    (NatCells.cellTables l L consumed slow bounded bounded63).below64 f y =
      (bounded.getD f .leaf).contains y :=
  rfl

theorem cellTables_below63 (l : Native.Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded bounded63 : NatMap Src.NatSet) (f y : Nat) :
    (NatCells.cellTables l L consumed slow bounded bounded63).below63 f y =
      (bounded63.getD f .leaf).contains y :=
  rfl

/-- The varWidth of the cells tables is the cells layout's. -/
theorem cellsTablesOf_varWidth (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (f x : Nat) :
    (cellsTablesOf F P pairs slow).varWidth f x = (cellsL F P).varWidth f x := by
  rw [cellsTablesOf_eq, cellTables_varWidth]

theorem cellsL_cert (F : Fir.Program) (P : Program) : (cellsL F P).cert = (cellsArrL F).cert := by
  simp only [cellsL, NatCells.cellsLayout]

/-- **`CellsFunFacts.keepsVar`**: every register the cells layout keeps raw passes `keepsRaw` at
its certified shape. -/
theorem cells_keepsVar {F : Fir.Program} {P : Program} :
    ∀ f x w, (cellsL F P).varWidth f x = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn f).var x) ((cellsW F P).mem f x) = true := by
  intro f x w hw
  simp only [cellsL] at hw
  exact cellsLayout_varWidth hw

/-- **`hkeeps` of `instrRaw_prim_sim'`** for the tables of a cells compile, at the certified
shape of the result register. -/
theorem cells_hkeeps {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} :
    ∀ w, (cellsTablesOf F P pairs slow).varWidth f x = some w →
      NatCells.keepsRaw w (((cellsL F P).cert.fn f).var x) ((cellsW F P).mem f x) = true := by
  intro w hw
  rw [cellsTablesOf_varWidth] at hw
  rw [cellsL_cert]
  exact cells_keepsVar f x w hw

/-- A raw register of the cells tables of width `w` is certified below `w.size`. -/
theorem cells_varWidth_le {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {w : Src.Width}
    (hw : (cellsTablesOf F P pairs slow).varWidth f x = some w) :
    (((cellsL F P).cert.fn f).var x).le (.natLt w.size) = true := by
  have h := cells_hkeeps (pairs := pairs) (slow := slow) w hw
  simp only [NatCells.keepsRaw, Bool.and_eq_true] at h
  exact h.1

/-! ## A comparison's result is tagged -/

/-- **`hcmpx` of `instrRaw_prim_sim'`**: the model's result of a comparison is a `Bool`
constructor, which no certified shape bounded by a width holds, so the cells layout keeps the
result register tagged. -/
theorem cells_hcmpx {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {v : Own.RVal} {wv : Fir.Val}
    (hop : Rt.NatCells.isNatPrim op = true)
    (heval : Own.Plain.evalRhs T ρ H (.prim op as) = .ok (v, H'))
    (hden : Own.Proof.Den H' v wv)
    (hval : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var x) wv) :
    (compareOf op).isSome = true → (cellsTablesOf F P pairs slow).varWidth f x = none := by
  intro hc
  cases hw : (cellsTablesOf F P pairs slow).varWidth f x with
  | none => rfl
  | some w =>
    exfalso
    obtain ⟨n, -, hin, -⟩ := ValOk_of_den_natLt_cells hden hval (cells_varWidth_le hw)
    obtain ⟨vs, ns, res, -, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
    have hbool : ∃ b, res = .bool b := by
      cases op <;> simp [compareOf] at hc
      all_goals
        rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;>
          simp [Lam.Prim.sem] at hsem
        exact ⟨_, hsem.symm⟩
    obtain ⟨b, rfl⟩ := hbool
    obtain ⟨⟨info, rfl⟩, rfl⟩ := evalPrim_bool hep hns hsem
    simp [Own.RVal.natIn] at hin

/-! ## Raw 64-bit operands on a tagged path -/

/-- **`htag64` of `instrRaw_prim_sim'` on a tagged path.** When the primitive is not lowered raw
(`rawLowered` false; the paths of `instrRaw` that coerce operands to tagged words), the
word-boxing check (`BoxInstrOk`) excludes word-defined operands, so a raw 64-bit operand passes
`keepsRaw` at `.w64` as a register that is not word-defined: its certified shape is below `2^63`,
and so is its value (`fit_of_keepsRaw`). `hopd` gives each operand register's denotation and its
certified shape. -/
theorem cells_htag64 {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    {S : NatMap Shape.Shape} {H : Own.Heap true} {ρ : Own.Env}
    (hbox : NatCells.BoxInstrOk (cellsTablesOf F P pairs slow).toRawTables (cellsL F P) S
      (cellsW F P) f (.bind x (.fir (.prim op as))))
    (hop : Rt.NatCells.isNatPrim op = true)
    (hpath : NatCells.rawLowered (cellsL F P) S f x op as = false)
    (hopd : ∀ y u, .var y ∈ as → ρ.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) wy) :
    ∀ y u, .var y ∈ as → (cellsTablesOf F P pairs slow).varWidth f y = some .w64 →
      ρ.get? y = some u → ∀ k, u.natIn H = some k → k < 2 ^ 63 := by
  intro y u hy hw hu k hk
  have hnoW : ∀ a ∈ as, ¬ NatCells.WordOperand (cellsW F P) f a := by
    cases op with
    | word w o => simp [Rt.NatCells.isNatPrim] at hop
    | _ => exact hbox hop hpath
  have hnw : (cellsW F P).mem f y = false := by
    cases hm : (cellsW F P).mem f y with
    | false => rfl
    | true => exact absurd ⟨y, rfl, hm⟩ (hnoW (.var y) hy)
  have keep := cells_hkeeps (pairs := pairs) (slow := slow) .w64 hw
  rw [hnw] at keep
  obtain ⟨wy, hd, hv⟩ := hopd y u hy hu
  exact (fit_of_keepsRaw keep hd hv k hk).2

/-! ## Registers certified below `2^64` -/

/-- A register `below64` marks for `f` is `below64` in the register shapes of a function `f`
lists. -/
theorem cells_below64_listed {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f y : Nat}
    (h : (cellsTablesOf F P pairs slow).below64 f y = true) :
    ∃ fd, (f, fd) ∈ F.funs.toList ∧
      NatCells.below64 (NatCells.regShapes (cellsArrL F) f fd) y = true := by
  rw [cellsTablesOf_eq, cellTables_below64] at h
  simp only [NatCells.boundedRegs, Src.NatMap.getD] at h
  cases hf : (NatMap.ofList (F.funs.toList.map fun (f, fd) =>
      let S := NatCells.regShapes (cellsArrL F) f fd
      (f, Src.NatSet.ofList ((S.toList.filter fun (y, _) => NatCells.below64 S y).map (·.1))))).get?
      f with
  | none =>
    rw [hf] at h
    simp [Src.NatMap.contains, Src.NatMap.get?] at h
  | some s =>
    rw [hf] at h
    simp only [Option.getD_some] at h
    have hm := ofList_get?_mem hf
    simp only [List.mem_map] at hm
    obtain ⟨⟨f0, fd⟩, hmem, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hy := natSet_ofList_mem h
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨⟨y', σ⟩, ⟨-, hb⟩, rfl⟩ := hy
    exact ⟨fd, hmem, hb⟩

/-- The register shape `boundedRegs` reads for `y` in `f` bounds `y` below `2^64` only when its
certified shape does. The two differ only at a join parameter, whose shape `regShapes` takes from
the join's entry of the certificate. -/
def RegBoundOk (F : Fir.Program) (f : Fir.FunId) (y : Fir.Var) : Prop :=
  ∀ fd, (f, fd) ∈ F.funs.toList →
    NatCells.below64 (NatCells.regShapes (cellsArrL F) f fd) y = true →
      (((cellsArrL F).cert.fn f).var y).le (.natLt (2 ^ 64)) = true

/-- **`hb64` of `instrRaw_prim_sim'`**: an operand register `below64` marks holds a natural below
`2^64`, from its denotation and certified shape (`hopd`) and `RegBoundOk`. -/
theorem cells_hb64 {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f : Nat} {as : List Fir.Arg} {H : Own.Heap true}
    {ρ : Own.Env}
    (hreg : ∀ y, .var y ∈ as → RegBoundOk F f y)
    (hopd : ∀ y u, .var y ∈ as → ρ.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) wy) :
    ∀ y u k, .var y ∈ as → (cellsTablesOf F P pairs slow).below64 f y = true →
      ρ.get? y = some u → u.natIn H = some k → k < 2 ^ 64 := by
  intro y u k hy hb hu hk
  obtain ⟨fd, hmem, hbs⟩ := cells_below64_listed hb
  have hle := hreg y hy fd hmem hbs
  rw [← cellsL_cert F P] at hle
  obtain ⟨wy, hd, hv⟩ := hopd y u hy hu
  obtain ⟨n, hn, hin, -⟩ := ValOk_of_den_natLt_cells hd hv hle
  rw [hin] at hk
  cases hk
  exact hn

/-! ## The shape and the denotation of the result -/

/-- The right-hand side of a primitive binding of checked code has the binder's shape. -/
theorem CellsCodeOk.rhsOk {F : Fir.Program} {L : Raw.ArrLayout} {fs : Fir.Shape.FunShapes}
    {sourceEnv : Fir.Env} {x : Fir.Var} {op : Lam.Prim} {as : List Fir.Arg} {k : Fir.Code}
    (h : CellsCodeOk F L fs sourceEnv (.bind x (.prim op as) k)) :
    Fir.Shape.RhsOk F L.cert fs (.prim op as) (fs.var x) := by
  rcases h with hco | ⟨_, _, _, _, _, heq, _⟩
  · cases hco with
    | bind hr _ => exact hr
    | caseNatBound _ _ _ hr _ _ => exact hr
  · cases heq

/-- **`hval` of `instrRaw_prim_sim'`**: at a shape state whose code is `x := op as; k`, the
source's result of `op as` has the certified shape of `x`. -/
theorem cells_hval {F : Fir.Program} {L : Raw.ArrLayout} (hwf : L.cert.WF)
    {H : Own.Heap true} {addresses : Rt.Rc.Procs.AddressMap} {memory : X86.Memory} {f : Nat}
    {Γ : Own.Plain.Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code}
    (hs : CellsShapeState F L H addresses memory f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      code)
    {x : Fir.Var} {op : Lam.Prim} {as : List Fir.Arg} {k : Fir.Code}
    (hcode : Own.Plain.eraseCode code = .bind x (.prim op as) k) {wv : Fir.Val}
    (hev : Fir.evalRhs F sourceEnv (.prim op as) = .ok wv) :
    Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) wv := by
  obtain ⟨fs, href, hco, henv⟩ := hs.codeOk
  rw [hcode] at hco
  exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ (href.var_le x)
    (Fir.Proof.Shape.rhsSound hwf henv hco.rhsOk hev)

/-- **`hden` of `instrRaw_prim_sim'`**: on operands that denote the source's, the model's result
of a non-array primitive denotes the source's result, in the heap after the step. -/
theorem cells_hden {F : Fir.Program} (pins : Own.Plain.BoolPinsOk F) {op : Lam.Prim}
    (hp : op.isArr = false) {as : List Fir.Arg} {ρo : Own.Env} {ρf : Fir.Env}
    {H H' : Own.Heap true} {vs : List Own.RVal} {ws : List Fir.Val}
    (hvs : Own.evalArgs ρo as = some vs) (hws : Fir.evalArgs ρf as = some ws)
    (hargs : Sem.Forall2 (Own.Proof.Den H) vs ws) {v : Own.RVal} {wv : Fir.Val}
    (heval : Own.Plain.evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op as) =
      .ok (v, H'))
    (hev : Fir.evalRhs F ρf (.prim op as) = .ok wv) :
    Own.Proof.Den H' v wv := by
  rw [Own.Plain.evalRhs_prim_true _ _ _ hp, hvs] at heval
  have hep : Own.Plain.evalPrim { ctors := F.ctors, known := F.known } H op vs = .ok (v, H') :=
    heval
  have hres : Fir.primResult F op ws = .ok wv := by
    simpa only [Fir.evalRhs, hws] using hev
  rcases Own.Plain.evalPrim_sound pins hargs hp hres with ⟨v0, h0, hd, -⟩ | ⟨n, rfl, hge, -, h1⟩
  · rw [hep] at h0
    cases h0
    exact hd
  · rw [hep] at h1
    cases h1
    refine Own.Proof.den_natCellN (Own.Proof.alloc_cell _ H _) ?_
    simp [Own.natCellAt, Own.natCell?, Own.natBody, hge]


/-! ## Results the cells layout keeps raw -/

/-- **A raw result of `cellsLayout W L` passes `keepsRaw`** at its certified shape. -/
theorem cellsLayout_retWidth {W : WordDefs.WordDefs} {L : Raw.ArrLayout} {f : Nat}
    {w : Src.Width} (h : (NatCells.cellsLayout W L).retWidth f = some w) :
    NatCells.keepsRaw w (L.cert.fn f).ret (W.ret f) = true := by
  simp only [Raw.ArrLayout.retWidth, NatCells.cellsLayout] at h
  have hm := ofList_get?_mem h
  simp only [List.mem_filter] at hm
  exact hm.2

/-! ## Lookups in a map built from a listed trie -/

/-- A key listed in `xs`, or present in `m`, is present after inserting the pairs of `xs`. -/
theorem get?_foldl_isSome {α : Type} {g : NatMap α → Nat × α → NatMap α}
    (hg : ∀ m p, g m p = m.insert p.1 p.2) :
    ∀ (xs : List (Nat × α)) (m : NatMap α) {k : Nat},
      ((∃ y, (k, y) ∈ xs) ∨ (m.get? k).isSome = true) → ((xs.foldl g m).get? k).isSome = true
  | [], _, _, h => by
    rcases h with ⟨_, hy⟩ | h
    · cases hy
    · exact h
  | p :: xs, m, k, h => by
    rw [List.foldl_cons]
    apply get?_foldl_isSome hg xs (g m p)
    rcases h with ⟨y, hy⟩ | h
    · rcases List.mem_cons.1 hy with e | hy
      · subst e
        right
        rw [hg, Src.NatMap.get?_insert_self]
        rfl
      · exact .inl ⟨y, hy⟩
    · right
      rw [hg, Src.NatMap.get?_insert]
      split
      · rfl
      · exact h

/-- On a trie `insert` built (`NatMap.Inv`), the map of its listed entries under `G`, which keeps
keys, has `G`'s image of the key's value at the key. -/
theorem ofList_map_toList_get? {α β : Type} {m : NatMap α} (hm : Src.NatMap.Inv m)
    {G : Nat × α → Nat × β} (hG : ∀ p, (G p).1 = p.1) {k : Nat} {x : α}
    (hk : m.get? k = some x) : (NatMap.ofList (m.toList.map G)).get? k = some (G (k, x)).2 := by
  have hsome := get?_foldl_isSome (fun _ _ => rfl) (m.toList.map G) (.leaf : NatMap β) (k := k)
    (.inl ⟨(G (k, x)).2, by
      exact List.mem_map.2 ⟨(k, x), Src.NatMap.mem_toList hk, Prod.ext (hG (k, x)) rfl⟩⟩)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  have hmem : (k, z) ∈ m.toList.map G := ofList_get?_mem hz
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
  have hpk : p.1 = k := by rw [← hG p, hpe]
  obtain ⟨k', x'⟩ := p
  simp only at hpk
  subst hpk
  rw [Src.NatMap.get?_of_mem_toList hm hp] at hk
  cases hk
  rw [hpe]
  exact hz

/-- **`below64` of the cells tables is `below64` of the register shapes** of `f`'s source
function, on a program whose function map `insert` built. -/
theorem cells_below64_of_regShapes {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f y : Nat} {sfd : Fir.Fun}
    (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd)
    (h : NatCells.below64 (NatCells.regShapes (cellsArrL F) f sfd) y = true) :
    (cellsTablesOf F P pairs slow).below64 f y = true := by
  rw [cellsTablesOf_eq, cellTables_below64]
  have hl := ofList_map_toList_get? hFinv (G := fun (f, fd) =>
      let S := NatCells.regShapes (cellsArrL F) f fd
      (f, Src.NatSet.ofList ((S.toList.filter fun (y, _) => NatCells.below64 S y).map (·.1))))
    (fun _ => rfl) hsfd
  simp only [NatCells.boundedRegs, Src.NatMap.getD]
  rw [hl]
  simp only [Option.getD_some, Src.NatMap.contains, Src.NatSet.ofList]
  apply get?_foldl_isSome (fun _ _ => rfl)
  left
  refine ⟨(), ?_⟩
  cases hS : (NatCells.regShapes (cellsArrL F) f sfd).get? y with
  | none =>
    simp [NatCells.below64, Src.NatMap.getD, hS, Shape.Shape.le] at h
  | some σ =>
    simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_def]
    exact ⟨(y, σ), ⟨Src.NatMap.mem_toList hS, h⟩, rfl⟩

/-! ## The path of `instrRaw` and `rawLowered` -/

/-- An operand `compareReadsRaw` reads as a raw register. -/
def RawArg (raw : Fir.Var → Bool) : Fir.Arg → Bool
  | .var y => raw y
  | _ => false

/-- An operand `compareReadsRaw` reads as a word below `2^64`. -/
def BoundedArg (raw below : Fir.Var → Bool) : Fir.Arg → Bool
  | .var y => raw y || below y
  | .lit (.nat n) => decide (n < 2 ^ 64)
  | _ => false

theorem compareReadsRaw_eq (raw below : Fir.Var → Bool) (a b : Fir.Arg) :
    Rt.NatCells.compareReadsRaw raw below a b =
      (RawArg raw a || RawArg raw b || (BoundedArg raw below a && BoundedArg raw below b)) := by
  rcases a with _ | (_ | _) | _ <;> rcases b with _ | (_ | _) | _ <;> rfl

theorem BoundedArg.mono {raw b1 b2 : Fir.Var → Bool} (hb : ∀ y, b1 y = true → b2 y = true) :
    ∀ {a : Fir.Arg}, BoundedArg raw b1 a = true → BoundedArg raw b2 a = true
  | .var y, h => by
    simp only [BoundedArg, Bool.or_eq_true] at h ⊢
    exact h.imp id (hb y)
  | .lit (.nat _), h => h
  | .lit (.str _), h => h
  | .erased, h => h

theorem compareReadsRaw_mono {raw b1 b2 : Fir.Var → Bool} (hb : ∀ y, b1 y = true → b2 y = true)
    {a b : Fir.Arg} (h : Rt.NatCells.compareReadsRaw raw b1 a b = true) :
    Rt.NatCells.compareReadsRaw raw b2 a b = true := by
  rw [compareReadsRaw_eq] at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨BoundedArg.mono hb h1, BoundedArg.mono hb h2⟩

theorem regShapes_cellsL (F : Fir.Program) (P : Program) (f : Nat) (sfd : Fir.Fun) :
    NatCells.regShapes (cellsL F P) f sfd = NatCells.regShapes (cellsArrL F) f sfd := by
  simp only [NatCells.regShapes, cellsL_cert]

/-- **A comparison `instrRaw` reads tagged is not `rawLowered`** (the guard of `BoxInstrOk`), at
the register shapes of `f`'s source function. -/
theorem cells_rawLowered_compare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {sfd : Fir.Fun} {op : Lam.Prim} {c : Lir.Cond}
    {a b : Fir.Arg} (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd)
    (hc : compareOf op = some c)
    (hr : (cellsTablesOf F P pairs slow).rawCompare f a b = false) :
    NatCells.rawLowered (cellsL F P) (NatCells.regShapes (cellsL F P) f sfd) f x op [a, b] =
      false := by
  have hraw : (fun y => ((cellsTablesOf F P pairs slow).varWidth f y).isSome) =
      (fun y => (((cellsL F P).vars.getD f .leaf).get? y).isSome) :=
    funext fun y => by rw [cellsTablesOf_varWidth]; rfl
  have hr' : Rt.NatCells.compareReadsRaw
      (fun y => ((cellsTablesOf F P pairs slow).varWidth f y).isSome)
      ((cellsTablesOf F P pairs slow).below64 f) a b = false := hr
  rw [hraw] at hr'
  have hdef : NatCells.rawLowered (cellsL F P) (NatCells.regShapes (cellsL F P) f sfd) f x op
      [a, b] = Rt.NatCells.compareReadsRaw
        (fun y => (((cellsL F P).vars.getD f .leaf).get? y).isSome)
        (NatCells.below64 (NatCells.regShapes (cellsL F P) f sfd)) a b := by
    unfold NatCells.rawLowered
    rw [hc]
  rw [hdef, regShapes_cellsL]
  cases hrl : Rt.NatCells.compareReadsRaw
      (fun y => (((cellsL F P).vars.getD f .leaf).get? y).isSome)
      (NatCells.below64 (NatCells.regShapes (cellsArrL F) f sfd)) a b with
  | false => rfl
  | true =>
    have := compareReadsRaw_mono
      (b2 := (cellsTablesOf F P pairs slow).below64 f)
      (fun y hy => cells_below64_of_regShapes hFinv hsfd hy) hrl
    rw [hr'] at this
    cases this

theorem rawLowered_nonCompare {L : Raw.ArrLayout} {S : NatMap Shape.Shape} {f x : Nat}
    {op : Lam.Prim} {as : List Fir.Arg} (hnc : ∀ c a b, compareOf op = some c → as ≠ [a, b]) :
    NatCells.rawLowered L S f x op as =
      (((L.vars.getD f .leaf).get? x).isSome && Rt.LowerRaw.isNatRaw64 op as &&
        !as.any (NatCells.wideArg L S f)) := by
  unfold NatCells.rawLowered
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> cases hc : compareOf op <;>
    first
    | rfl
    | exact absurd rfl (hnc _ a b hc)

/-- **A non-comparison `instrRaw` lowers tagged is not `rawLowered`**, given that no operand is
wide for the lowering (`hnarrow`: `rawNat64` and `rawLowered` each test the operands' wideness
at their own tables). -/
theorem cells_rawLowered_nat {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {S : NatMap Shape.Shape} {op : Lam.Prim}
    {as : List Fir.Arg}
    (hnc : ∀ c a b, compareOf op = some c → as ≠ [a, b])
    (hnarrow : as.any ((cellsTablesOf F P pairs slow).wideOperand f) = false)
    (hr : (cellsTablesOf F P pairs slow).rawNat64 f x op as = false) :
    NatCells.rawLowered (cellsL F P) S f x op as = false := by
  have hr' : (((cellsTablesOf F P pairs slow).varWidth f x).isSome &&
      Rt.LowerRaw.isNatRaw64 op as &&
      !as.any ((cellsTablesOf F P pairs slow).wideOperand f)) = false := hr
  rw [hnarrow, cellsTablesOf_varWidth, Bool.not_false, Bool.and_true] at hr'
  simp only [Raw.ArrLayout.varWidth] at hr'
  rw [rawLowered_nonCompare hnc, hr', Bool.false_and]

end IxCC.Cfg.Rc.Proof.Array.Cells
