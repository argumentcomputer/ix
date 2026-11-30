import IxCC.Lam.Erase.Proof.Word
import IxCC.Sem.ValModel
import IxCC.Src.Proof.ArrayFire

/-! # Erasure's array heads (rule F6a; decision D1)

A bound array constant (an `arr` table entry, `Src.ArrConst`) erases to the Lam primitive
`Prim.arr b.op` over its value arguments (`Erase.arrForm`, and the wrapper's body). SrcEval's
rule F6a reads each array argument as its family's tower (`Array.mk` over a `List` spine, or
`ByteArray.mk` over that) and computes `ArrOp.eval` in the family's value model; Lam computes the
same `ArrOp.eval` in `Lam.model`, where an array is one value `con .arr elems` (`VR.arr`). The
two meet through the parametricity of the array primitives (`Src.ArrOp.eval_refines`): `VR` is a
`ModelRel` from F6a's model (with its `List` reading removed, which no bound operation uses) to
`Lam.model` (`arrModel_rel`). So:

* `arr_value_sim`: F6a on related forced values against the Lam primitive on their images;
* `arr_form`: a saturated head, after its arguments, against its form. -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId Levels ArrConst ArrFamily)
open IxCC.Sem (Result SimUpTo ModelRel ValModel)

/-! ## The value models -/

/-- A value model without its `List` reading and building; no bound array constant uses them. -/
def noList {V : Type} (M : ValModel V) (d : V) : ValModel V :=
  { M with list := fun _ => d, asList := fun _ => none }

/-- `ArrOp.limbVals` does not read the `List` of the model. -/
theorem limbVals_noList {V : Type} (M : ValModel V) (d : V) :
    ∀ xs : List V, Src.ArrOp.limbVals (noList M d) xs = Src.ArrOp.limbVals M xs
  | [] => rfl
  | x :: xs => by
    unfold Src.ArrOp.limbVals
    rw [limbVals_noList M d xs]
    rfl

/-- Any array primitive other than `ofList`/`toList` (including `toLimbs`/`ofLimbs`) does not read
the `List` of the model. -/
theorem eval_noList_op {V : Type} (M : ValModel V) (d : V) {op : Src.ArrOp}
    (h1 : op ≠ .ofList) (h2 : op ≠ .toList) (vs : List V) :
    op.eval (noList M d) vs = op.eval M vs := by
  cases op with
  | ofList => exact absurd rfl h1
  | toList => exact absurd rfl h2
  | ofLimbs =>
    cases vs with
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [Src.ArrOp.eval]
        have ha : (noList M d).asArr a = M.asArr a := rfl
        rw [ha]
        cases M.asArr a with
        | none => rfl
        | some xs =>
          dsimp only
          rw [limbVals_noList]
          rfl
      | cons _ _ => rfl
    | nil => rfl
  | _ => rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> rfl

/-- A bound constant's operation does not read the `List` of the model. -/
theorem eval_noList {V : Type} (M : ValModel V) (d : V) (b : ArrConst) (vs : List V) :
    b.op.eval (noList M d) vs = b.op.eval M vs :=
  eval_noList_op M d (by cases b <;> decide) (by cases b <;> decide) vs

section Values

variable {I : Input} {G : Key.GKey → GlobalId → Prop}

theorem vr_lit_inv {n : Nat} {w : Val} (h : VR I G (.lit n) w) : w = .lit (.nat n) := by
  cases h; rfl

/-- A `List` value built from related elements is a related spine. -/
theorem spineR_mkListOf {nil cons : CId} (hn : I.known.listNil = some nil)
    (hc : I.known.listCons = some cons) (ls : Levels) (sα : Src.Slot) :
    ∀ {xs : List Src.Value} {ys : List Val}, Sem.Forall2 (VR I G) xs ys →
      SpineR I G (Src.mkListOf nil cons ls sα xs) ys
  | _, _, .nil => .nil hn
  | _, _, .cons h hs => .cons hc h (spineR_mkListOf hn hc ls sα hs)

/-- A spine read as a list has its elements related to the spine's. -/
theorem spineR_forall2 {nil cons : CId} :
    ∀ {l : Src.Value} {ys : List Val}, SpineR I G l ys → ∀ {xs : List Src.Value},
      Src.asListOf nil cons l = some xs → Sem.Forall2 (VR I G) xs ys
  | _, _, .nil _, xs, h => by
    rcases Src.asListOf_inv h with ⟨_, _, _, e, rfl⟩ | ⟨_, _, _, _, _, _, e, -⟩
    · exact .nil
    · cases e
  | _, _, .cons _ hv hs, xs, h => by
    rcases Src.asListOf_inv h with ⟨_, _, _, e, -⟩ | ⟨_, _, _, x, rest, zs, e, -, hr, rfl⟩
    · cases e
    · cases e
      exact .cons hv (spineR_forall2 hs hr)

/-- A related value of the pinned `Array.mk`'s tower is one array value of related elements. -/
theorem vr_tower_inv {mk : CId} (hk : I.arrayMk = some mk) {sf : Bool} {lv : Nat}
    {ind : CId} {cidx np nf : Nat} {ty : Src.Term}
    (hd : I.decl? mk = some (.ctor sf lv ind cidx np nf ty)) {ls : Levels} {ps : List Src.Slot}
    {l : Src.Value} {w : Val} (h : VR I G (.con mk ls ps [l]) w) :
    ∃ ys, w = .con .arr ys ∧ SpineR I G l ys := by
  cases h with
  | quot hq _ => rw [hd] at hq; cases hq
  | unboxed hd' _ hu _ _ _ =>
    rw [hd] at hd'
    cases hd'
    rw [unbox?_of_arrInd (arrInd?_of hk hd)] at hu
    cases hu
  | con _ _ _ _ hna => exact absurd rfl (hna hk)
  | arr _ _ hs => exact ⟨_, rfl, hs⟩

/-- `asArrayTower` reads the pinned `Array.mk`'s one field. -/
theorem asArrayTower_mk {nil cons mk : CId} {v : Src.Value} {xs : List Src.Value}
    (h : Src.asArrayTower nil cons mk v = some xs) :
    ∃ ls ps l, v = .con mk ls ps [l] ∧ Src.asListOf nil cons l = some xs := by
  obtain ⟨c, ls, ps, l, rfl, hl⟩ := Src.asArrayTower_inv h
  simp only [Src.asArrayTower] at h
  split at h
  · next hc => exact ⟨ls, ps, l, by rw [eq_of_beq hc], hl⟩
  · cases h

/-- `asByteArrayTower` reads the pinned `ByteArray.mk`'s one field. -/
theorem asByteArrayTower_mk {nil cons mk bmk : CId} {v : Src.Value} {xs : List Src.Value}
    (h : Src.asByteArrayTower nil cons mk bmk v = some xs) :
    ∃ ls ps a, v = .con bmk ls ps [a] ∧ Src.asArrayTower nil cons mk a = some xs := by
  obtain ⟨c, ls, ps, a, rfl, ha⟩ := Src.asByteArrayTower_inv h
  simp only [Src.asByteArrayTower] at h
  split at h
  · next hc => exact ⟨ls, ps, a, by rw [eq_of_beq hc], ha⟩
  · cases h

theorem natOf?_inv {v : Src.Value} {n : Nat} (h : Src.natOf? v = some n) : v = .lit n := by
  cases v <;> simp_all [Src.natOf?]

/-- **The `Array` family's model is related to Lam's**, given the pins it is built from. -/
theorem arrayModel_rel {nil cons mk : CId} (hn : I.known.listNil = some nil)
    (hc : I.known.listCons = some cons) (hk : I.arrayMk = some mk) {sf : Bool} {lv : Nat}
    {ind : CId} {cidx np nf : Nat} {ty : Src.Term}
    (hd : I.decl? mk = some (.ctor sf lv ind cidx np nf ty)) (ls : Levels) (sα : Src.Slot) :
    ModelRel (noList (Src.arrayModel nil cons mk ls sα) (.irr none [] [])) Lam.model (VR I G) where
  nat _ := .lit
  asNat {v w n} h hv := by
    have e := natOf?_inv hv
    subst e
    rw [vr_lit_inv h]
    rfl
  arr hxy := VR.arr hd hk (spineR_mkListOf hn hc ls sα hxy)
  asArr {v w xs} h hv := by
    obtain ⟨ls', ps', l, rfl, hl⟩ := asArrayTower_mk hv
    obtain ⟨ys, rfl, hs⟩ := vr_tower_inv hk hd h
    exact ⟨ys, rfl, spineR_forall2 hs hl⟩
  list _ := .irr
  asList _ hv := by cases hv

/-- **The `ByteArray` family's model is related to Lam's**: a byte array erases to its array. -/
theorem byteArrayModel_rel {nil cons mk bmk : CId} (hn : I.known.listNil = some nil)
    (hc : I.known.listCons = some cons) (hk : I.arrayMk = some mk) {sf : Bool} {lv : Nat}
    {ind : CId} {cidx np nf : Nat} {ty : Src.Term}
    (hd : I.decl? mk = some (.ctor sf lv ind cidx np nf ty)) (hb : UnboxesAt0 I bmk 1) :
    ModelRel (noList (Src.byteArrayModel nil cons mk bmk) (.irr none [] [])) Lam.model (VR I G)
    where
  nat _ := .lit
  asNat {v w n} h hv := by
    have e := natOf?_inv hv
    subst e
    rw [vr_lit_inv h]
    rfl
  arr hxy := VR.unbox0 hb rfl (fun _ h => by cases h)
    (VR.arr hd hk (spineR_mkListOf hn hc [0] (Src.Slot.irrNone []) hxy))
  asArr {v w xs} h hv := by
    obtain ⟨ls', ps', a, rfl, ha⟩ := asByteArrayTower_mk hv
    obtain ⟨ls'', ps'', l, rfl, hl⟩ := asArrayTower_mk ha
    obtain ⟨ys, rfl, hs⟩ := vr_tower_inv hk hd (VR.unbox0_inv hb h)
    exact ⟨ys, rfl, spineR_forall2 hs hl⟩
  list _ := .irr
  asList _ hv := by cases hv

/-- **The `limbs` family's models are related to Lam's** (bignat lane `nat-src`): the tower
`Array.mk.{0} UInt64` of word towers erases to one array value of their numbers (`VR.arr`, and
L4's word clause element by element: `vr_mkWord` for the limbs `toLimbs` builds, `vr_word` for the
limbs `ofLimbs` reads), and the operand or result `Nat` is a literal on both sides. -/
theorem limbsModel_rel {p : Src.Program} (hk' : p.known = I.known) {nil cons mk wc bv fin : CId}
    (hn : I.known.listNil = some nil) (hc : I.known.listCons = some cons)
    (hk : I.arrayMk = some mk) {sf : Bool} {lv : Nat} {ind : CId} {cidx np nf : Nat}
    {ty : Src.Term} (hd : I.decl? mk = some (.ctor sf lv ind cidx np nf ty))
    (hu : WordUnboxAt I .w64) (h4 : p.wordCtor? .w64 = some wc)
    (h5 : p.known.bitVecOfFin = some bv) (h6 : p.known.finMk = some fin) (op : Src.ArrOp) :
    ModelRel (noList (p.limbsModel nil cons mk wc bv fin op) (.irr none [] [])) Lam.model
      (VR I G) := by
  rcases Src.Program.limbsModel_cases p nil cons mk wc bv fin op with hm | hm <;> rw [hm]
  · exact
    { nat := fun n => vr_mkWord hk' hu (Src.Program.mkWord?_w64 h4 h5 h6 n)
      asNat := fun {v w n} h hv => by
        have e := natOf?_inv hv
        subst e
        rw [vr_lit_inv h]
        rfl
      arr := fun hxy => VR.arr hd hk (spineR_mkListOf hn hc [0] (Src.Slot.irrNone []) hxy)
      asArr := fun {v w xs} h hv => by
        obtain ⟨ls', ps', l, rfl, hl⟩ := asArrayTower_mk hv
        obtain ⟨ys, rfl, hs⟩ := vr_tower_inv hk hd h
        exact ⟨ys, rfl, spineR_forall2 hs hl⟩
      list := fun _ => .irr
      asList := fun _ hv => by cases hv }
  · exact
    { nat := fun _ => .lit
      asNat := fun {v w n} h hv => by
        rw [vr_word hk' hu hv h]
        rfl
      arr := fun hxy => VR.arr hd hk (spineR_mkListOf hn hc [0] (Src.Slot.irrNone []) hxy)
      asArr := fun {v w xs} h hv => by
        obtain ⟨ls', ps', l, rfl, hl⟩ := asArrayTower_mk hv
        obtain ⟨ys, rfl, hs⟩ := vr_tower_inv hk hd h
        exact ⟨ys, rfl, spineR_forall2 hs hl⟩
      list := fun _ => .irr
      asList := fun _ hv => by cases hv }

end Values

/-- Erasure's `Array.mk` pin is the program's. -/
theorem arrayMk_some {p : Src.Program} {ch : Src.Relevance.Checked} {m : CId}
    (h : (Input.ofProgram p ch).arrayMk = some m) : p.known.arrayMk = some m := by
  simp only [Input.ofProgram] at h
  split at h
  · exact h
  · cases h

/-! ## The head -/

namespace Setting

variable (S : Setting)

/-- F6a's model, where it has one, is related to Lam's (with its `List` reading removed). -/
theorem arrModel_rel {fam : ArrFamily} (ht : ArrTower S.I fam) {ls : Levels} {sα : Src.Slot}
    {M : ValModel Src.Value} (hM : S.p.arrModel? fam ls sα = some M) :
    ModelRel (noList M (.irr none [] [])) Lam.model (VR S.I S.G) := by
  unfold Src.Program.arrModel? at hM
  cases hn : S.p.known.listNil with
  | none => rw [hn] at hM; cases hM
  | some nl =>
  cases hc : S.p.known.listCons with
  | none => rw [hn, hc] at hM; cases hM
  | some cs =>
  cases hk : S.p.known.arrayMk with
  | none => rw [hn, hc, hk] at hM; cases hM
  | some amk =>
  cases fam with
  | array =>
    rw [hn, hc, hk] at hM
    cases hM
    obtain ⟨m, sf, lv, ind, cidx, np, nf, ty, hm, hd⟩ := ht
    obtain rfl : m = amk := Option.some.inj ((arrayMk_some hm).symm.trans hk)
    exact arrayModel_rel hn hc hm hd ls sα
  | byteArray =>
    cases hb : S.p.known.byteArrayMk with
    | none => rw [hn, hc, hk, hb] at hM; cases hM
    | some bmk =>
      rw [hn, hc, hk, hb] at hM
      cases hM
      obtain ⟨⟨m, sf, lv, ind, cidx, np, nf, ty, hm, hd⟩, bm, hbm, hu⟩ := ht
      obtain rfl : m = amk := Option.some.inj ((arrayMk_some hm).symm.trans hk)
      obtain rfl : bm = bmk := Option.some.inj (hbm.symm.trans hb)
      exact byteArrayModel_rel hn hc hm hd hu
  | limbs => rw [hn, hc, hk] at hM; cases hM

/-- F6a's model for a bound constant, where it has one, is related to Lam's (with its `List`
reading removed): its family's (`arrModel_rel`), or at the `limbs` family its operation's
(`limbsModel_rel`; bignat lane `nat-src`). -/
theorem arrModelOf_rel {b : ArrConst} (ht : ArrTower S.I b.family) {ls : Levels}
    {sα : Src.Slot} {M : ValModel Src.Value} (hM : S.p.arrModelOf? b ls sα = some M) :
    ModelRel (noList M (.irr none [] [])) Lam.model (VR S.I S.G) := by
  rcases Src.Program.arrModelOf?_some hM with ⟨hfam, hM⟩ | ⟨-, hM⟩
  · obtain ⟨nil, cons, mk, wc, bv, fin, hn, hc, hk, h4, h5, h6, rfl⟩ :=
      Src.Program.limbsModel?_some hM
    rw [hfam] at ht
    obtain ⟨⟨m, sf, lv, ind, cidx, np, nf, ty, hm, hd⟩, hu⟩ := ht
    obtain rfl : m = mk := Option.some.inj ((arrayMk_some hm).symm.trans hk)
    exact limbsModel_rel rfl hn hc hm hd hu h4 h5 h6 b.op
  · exact S.arrModel_rel ht hM

/-- **F6a against the Lam primitive**: on related forced values, F6a's result and the array
primitive's on their images refine (a marker among them, or no model, is stuck at SrcEval). -/
theorem arr_value_refines {b : ArrConst} (ht : ArrTower S.I b.family) (ls : Levels)
    (args : List Src.Slot) {vs : List Src.Value} {ws : List Val}
    (h : Sem.Forall2 (VR S.I S.G) vs ws) :
    Result.Refines (VR S.I S.G) (S.p.arrValue b ls args vs) (b.op.eval Lam.model ws) := by
  unfold Src.Program.arrValue
  split
  · exact .stuck
  · split
    · next M hM =>
      rw [← eval_noList M (.irr none [] []) b vs]
      exact Src.ArrOp.eval_refines (S.arrModelOf_rel ht hM) b.op h
    · exact .stuck

theorem arr_value_ne_timeout {b : ArrConst} (ls : Levels) (args : List Src.Slot)
    (vs : List Src.Value) : S.p.arrValue b ls args vs ≠ .timeout := by
  unfold Src.Program.arrValue
  split
  · intro h; cases h
  · split
    · exact Src.ArrOp.eval_ne_timeout _ _ _
    · intro h; cases h

/-- The value arguments of a saturated array head: SrcEval's forced slots and Lam's references,
related, at every clock. -/
theorem arr_vals {ls : Levels} {ρ : Src.Env} {ρ'' : Env} {cx : Cx} (hd : cx.depth = ρ''.length)
    {refs : List Ref} {ss : List Src.Slot} (hnn : ∀ i a, refs.getD i .box ≠ .name a) :
    ∀ (is : List Nat), (∀ i ∈ is, RefSlot S.I S.G ls ρ ρ'' (refs.getD i .box) (ss.getD i default)) →
      ∃ vs ws, Sem.Forall2 (VR S.I S.G) vs ws ∧ ∀ k,
        Src.forceAll S.p k (is.map fun i => ss.getD i default) = .ok vs ∧
        Lam.evalList S.L k ρ'' (is.map fun i => refLvl cx (refs.getD i .box)) = .ok ws
  | [], _ => ⟨[], [], .nil, fun k => ⟨Src.forceAll_nil S.p k, Lam.evalList_nil S.L k ρ''⟩⟩
  | i :: is, hs => by
    have hr : RefR S.I S.G cx (refs.getD i .box) (refLvl cx (refs.getD i .box)) := by
      cases e : refs.getD i .box with
      | box => exact .box
      | lvl l => exact .lvl
      | name a => exact absurd e (hnn i a)
    obtain ⟨v, w, hvw, hk⟩ := (hs i List.mem_cons_self).eval_ref hr (hnn i) hd (P := S.L)
      (p := S.p)
    obtain ⟨vs, ws, hvs, hk'⟩ := arr_vals hd hnn is fun j hj => hs j (List.mem_cons_of_mem _ hj)
    refine ⟨v :: vs, w :: ws, .cons hvw hvs, fun k => ⟨?_, ?_⟩⟩
    · rw [List.map_cons, Src.forceAll_cons, (hk k).1, Sem.Result.bind_ok, (hk' k).1,
        Sem.Result.bind_ok]
    · rw [List.map_cons, Lam.evalList_cons, (hk k).2, Sem.Result.bind_ok, (hk' k).2,
        Sem.Result.bind_ok]

/-- **A saturated array head after its arguments** (rule F6a): SrcEval fires it on the slots,
Lam evaluates the array primitive over the references at its value positions. -/
theorem arr_form {m : Nat} {c : CId} {b : ArrConst} (ht : ArrTower S.I b.family)
    {ls ls' : Levels} {ρ : Src.Env} {ρ'' : Env} {cx : Cx} (hd : cx.depth = ρ''.length)
    {refs : List Ref} {ss : List Src.Slot}
    (hslot : ∀ i ∈ b.vals, RefSlot S.I S.G ls ρ ρ'' (refs.getD i .box) (ss.getD i default))
    (hnn : ∀ i a, refs.getD i .box ≠ .name a) :
    SimUpTo (VR S.I S.G) m (fun k => Src.fire S.p k (.arr c b) ls' ss)
      (fun k => Lam.eval S.L k ρ''
        (.prim (.arr b.op) (b.vals.map fun i => refLvl cx (refs.getD i .box)))) := by
  obtain ⟨vs, ws, hvs, hk⟩ := S.arr_vals hd hnn b.vals hslot
  refine (SimUpTo.of_refines (S.arr_value_refines ht ls' ss hvs)
    (S.arr_value_ne_timeout ls' ss vs)).congr (fun k => ?_) (fun k => ?_)
  · rw [Src.fire_arr]
    show (Src.forceAll S.p k (b.vals.map fun i => ss.getD i default)).bind _ = _
    rw [(hk k).1, Sem.Result.bind_ok]
  · rw [Lam.eval_prim, (hk k).2, Sem.Result.bind_ok, Lam.primResult_arr]

end Setting

end IxCC.Lam.Erase.Proof
