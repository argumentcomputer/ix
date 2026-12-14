import IxCC.Cfg.Rc.Proof.Array.CellsStepProj

/-! # The model of a projection at `Heap true` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`projModel_of_eval` reads the model's `x := proj y c i` (`Own.Plain.evalRhs` at `Heap true`) as
`ProjModel`, the premise of `CellsCursor.step_proj`:

* `Nat.succ`'s field (`i = 0`) is `natPred` of the operand's natural, placed by `placeNat`. The
  model's other outcome, `succField` (a constructor cell built under the `Nat.succ` key), is
  excluded by `ArrHeapCtorOk`: a table constructor is not a `Nat` key (`CtorOk.notNat`).
* any other projection reads field `i` of a live constructor cell: the operand's word is the cell's
  address, and the field's word is the word of its value under `valueWord`, read from the cell at
  offset `8 + 8i`. That is the field clause of the live-cell invariant (`Gen.LiveCell.fields`,
  through `LiveCell.scanned`) of `UnifiedAllocatorReady`. The projection of `Nat.succ` past its
  only field, of `Nat.zero`, and of an immediate is stuck in the model.

The key `.arr` of arrays and natural leaf cells is not projected (`hkey`): the lowering refuses a
key outside the constructor table, which has no `.arr` row. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower

/-- **A projection the model evaluates** (`Own.evalRhs`'s `proj`): the heap is kept, and either
the operand holds the natural `n + 1` peeled at `Nat.succ`'s field, or it is a live cell that is
not a natural's, under the key, whose field `i` is the result. -/
theorem ownProj_ok {T : Own.Tables} {env : Own.Env} {H H' : Own.Heap true} {y : Nat}
    {c : Key.CtorKey} {i : Nat} {v : Own.RVal}
    (h : Own.evalRhs .rc T env H (.proj y c i) = .ok (v, H')) :
    H' = H ∧ ∃ u, env.get? y = some u ∧
      ((T.known.natSucc = some c ∧ i = 0 ∧ ∃ n, u.natIn H = some (n + 1)) ∨
        ∃ ℓ rc m b, u = .loc ℓ ∧ H.cell? ℓ = some (.live rc m b) ∧ Own.natCell? m b = none ∧
          b.ctor.key = c ∧ b.fields[i]? = some v) := by
  simp only [Own.evalRhs] at h
  cases hy : env.get? y with
  | none => simp [hy] at h
  | some u =>
    simp only [hy] at h
    cases hc : u.asCtor T.known H with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨c', fs⟩ := p
      simp only [hc] at h
      by_cases hcc : c' = c
      · subst hcc
        simp only [↓reduceIte] at h
        cases hf : fs[i]? with
        | none =>
          simp only [hf, Sem.Result.ofOption, Sem.Result.map] at h
          cases h
        | some w =>
          simp only [hf, Sem.Result.ofOption, Sem.Result.map] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, u, rfl, ?_⟩
          have hsucc : ∀ k, T.known.natSucc.map (·, [Own.RVal.lit (.nat k)]) = some (c', fs) →
              T.known.natSucc = some c' ∧ i = 0 := by
            intro k hk
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨c0, hc0, rfl, rfl⟩ := hk
            refine ⟨hc0, ?_⟩
            cases i with
            | zero => rfl
            | succ j => simp at hf
          have hzero : T.known.natZero.map (·, ([] : List Own.RVal)) = some (c', fs) → False := by
            intro hk
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨c0, -, -, rfl⟩ := hk
            simp at hf
          cases u with
          | loc ℓ =>
            simp only [Own.RVal.asCtor] at hc
            cases hcl : H.cell? ℓ with
            | none => simp [hcl] at hc
            | some cell =>
              cases cell with
              | dead => simp [hcl] at hc
              | live rc m b =>
                simp only [hcl] at hc
                cases hn : Own.natCell? m b with
                | some k =>
                  simp only [hn] at hc
                  cases k with
                  | zero => exact (hzero hc).elim
                  | succ k =>
                    obtain ⟨h1, h2⟩ := hsucc k hc
                    exact .inl ⟨h1, h2, k, by simp [Own.RVal.natIn, hcl, hn]⟩
                | none =>
                  simp only [hn, Option.some.injEq, Prod.mk.injEq] at hc
                  obtain ⟨rfl, rfl⟩ := hc
                  exact .inr ⟨ℓ, rc, m, b, rfl, hcl, hn, rfl, hf⟩
          | lit l =>
            cases l with
            | nat n =>
              cases n with
              | zero => exact (hzero hc).elim
              | succ n =>
                obtain ⟨h1, h2⟩ := hsucc n hc
                exact .inl ⟨h1, h2, n, rfl⟩
            | str s => simp [Own.RVal.asCtor] at hc
          | ctor0 c0 =>
            simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨-, rfl⟩ := hc
            simp at hf
          | erased => simp [Own.RVal.asCtor] at hc
      · simp [hcc] at h

/-- A live cell that is not a natural's, under a key that is not `.arr`, is a table constructor's
(`ArrHeapCtorOk`): its key is no `Nat` key and it has no scalar field. -/
theorem ctorCell_ok {tables : Tables} {H : Own.Heap true} (hctor : ArrHeapCtorOk tables H)
    {ℓ rc : Nat} {m : Own.OMode} {b : Own.Body} (hcl : H.cell? ℓ = some (.live rc m b))
    (hn : Own.natCell? m b = none) (hkey : b.ctor.key ≠ .arr) :
    isNatKey tables b.ctor.key = false ∧ b.ctor.nscalar = 0 := by
  rcases (hctor ℓ rc m b hcl).1 with ⟨hok, -⟩ | ⟨harr, -⟩ | ⟨n, rfl, hge⟩
  · exact ⟨hok.notNat, Own.ofKey_nscalar hok.table⟩
  · exact (hkey (by rw [harr]; rfl)).elim
  · simp [Own.natCell?, Own.natBody, hge] at hn

/-- **The model's projection read as `ProjModel`.** From the model's evaluation at `Heap true`,
the allocator invariant (the live-cell invariant gives the field's word), `ArrHeapCtorOk` (no
constructor cell under a `Nat` key), the register relation (the operand's word), and the
operand's duplicability for the slow edge, `x := proj y c i` binds as `ProjModel` says, with the
external counts `ext'` that the binding's ownership needs. -/
theorem projModel_of_eval {T : Own.Tables} {tables : Tables} (hknown : tables.known = T.known)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun} {addresses : AddressMap}
    {S : StaticSet} {bound : Nat} {fr : Cfg.Frame} {ρl : Lir.Env}
    (env : CellsEnvRel R W fd addresses S bound fr ρl)
    {y : Nat} (hyNotFused : ¬ Rt.Proof.Fused R.base fd y) {c : Key.CtorKey} {i : Nat}
    (hkey : c ≠ .arr)
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hctor : ArrHeapCtorOk tables H)
    (hdup : ∀ u, fr.env.get? y = some u → Own.Rc.CanDup H u) {v : Own.RVal}
    (heval : Own.Plain.evalRhs T fr.env H (.proj y c i) = .ok (v, H')) :
    ∃ ext', ProjModel T.known fr.env H ρl addresses mem ext y c i v H' ext' := by
  have hnat : ∀ ℓ rc m b, H.cell? ℓ = some (.live rc m b) → Own.natCell? m b = none →
      b.ctor.key = c → T.known.natSucc ≠ some c := by
    intro ℓ rc m b hcl hn hk hs
    subst hk
    have h := (ctorCell_ok hctor hcl hn hkey).1
    simp [isNatKey, hknown, hs] at h
  by_cases hs : T.known.natSucc = some c ∧ i = 0
  · obtain ⟨hs1, rfl⟩ := hs
    rw [Own.Plain.evalRhs_proj_succ T fr.env H hs1] at heval
    cases hy : fr.env.get? y with
    | none => simp [hy] at heval
    | some u =>
      simp only [hy] at heval
      cases hn : u.natIn H with
      | none =>
        simp only [hn] at heval
        unfold Own.Plain.succField at heval
        split at heval
        · rename_i f1 H1 hev
          obtain ⟨-, u', hu', hcase⟩ := ownProj_ok hev
          rw [hy] at hu'
          cases hu'
          rcases hcase with ⟨-, -, n, hn'⟩ | ⟨ℓ, rc, m, b, rfl, hcl, hnc, hk, -⟩
          · rw [hn] at hn'
            cases hn'
          · exact (hnat ℓ rc m b hcl hnc hk hs1).elim
        all_goals cases heval
      | some k =>
        cases k with
        | zero => simp [hn] at heval
        | succ n =>
          simp only [hn] at heval
          have hns : Own.Plain.natArgsIn H [u] = some [n + 1] := by
            simp [Own.Plain.natArgsIn, hn]
          have hpl := evalPrim_nat (n := n) heval hns (by simp [Lam.Prim.sem, Src.PrimOp.eval2]) rfl
          exact ⟨_, .inl ⟨hs1, rfl, rfl, u, n, hy, hn, hdup u hy, hpl⟩⟩
  · rw [Own.Plain.evalRhs_proj_of_not_succ T fr.env H (.inr (by
      cases h : (T.known.natSucc == some c && i == 0)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact absurd h hs))] at heval
    obtain ⟨rfl, u, hy, hcase⟩ := ownProj_ok heval
    rcases hcase with ⟨h1, h2, -⟩ | ⟨ℓ, rc, m, b, rfl, hcl, hnc, hk, hget⟩
    · exact absurd ⟨h1, h2⟩ hs
    have hne := hnat ℓ rc m b hcl hnc hk
    have hyw : R.varWidth fr.fn y = none := by
      cases h : R.varWidth fr.fn y with
      | none => rfl
      | some w =>
        obtain ⟨_, -, hraw⟩ := env.raws.word hy h
        exact (hraw.lit.elim fun _ h' => by cases h'.1)
    have hnotOm : ¬ OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd) y := by
      rintro (hf | hr)
      · exact hyNotFused hf
      · simp [hyw] at hr
    obtain ⟨wy, hcw, hρy⟩ := env.words.word hy hnotOm
    have haddr : addresses ℓ = some wy := by
      rcases hcw with hvw | ⟨n, hv, -, -⟩
      · exact hvw
      · cases hv
    obtain ⟨-, slot, -, -, ha, hlc⟩ := ready.idle.live_slot hcl
    rw [haddr, Option.some.injEq] at ha
    subst ha
    obtain ⟨hnk, hsc0⟩ := ctorCell_ok hctor hcl hnc (by rw [hk]; exact hkey)
    cases hlc with
    | ctor _ _ hcell =>
      have hsc : i < b.ctor.nobj := by
        have h1 := hcell.arity
        have h2 := (List.getElem?_eq_some_iff.mp hget).1
        omega
      obtain ⟨w', hrep', hbytes⟩ := hcell.scanned hget hsc
      refine ⟨ext, .inr ⟨hne, rfl, rfl, slot.address, w', hρy, ?_, hrep'⟩⟩
      simp only [Lir.loadWord, hbytes.read64]
    | arr hctorArr _ _ _ _ _ _ =>
      exact (hkey (by rw [← hk, hctorArr]; rfl)).elim
    | nat n hbody _ _ _ _ =>
      subst hbody
      exact (hkey (by rw [← hk]; rfl)).elim

end IxCC.Cfg.Rc.Proof.Array.Cells
