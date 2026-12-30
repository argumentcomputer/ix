import Aiur.Optimized.LookupGuards

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

def wireZip (f : Polynomial F → Polynomial F → Polynomial F)
    (left right : WireValue (Polynomial F)) : WireValue (Polynomial F) :=
  ⟨left.type, List.zipWith f left.words right.words⟩

def wiresZip (f : Polynomial F → Polynomial F → Polynomial F)
    (left right : List (WireValue (Polynomial F))) : List (WireValue (Polynomial F)) :=
  List.zipWith (wireZip f) left right

def denoteWires (a : Witness → F) (wires : List (WireValue (Polynomial F))) : List (WireValue F) :=
  wires.map (WireValue.map (Circuit.ArithExpr.denote a))

def ZeroWires (a : Witness → F) (wires : List (WireValue (Polynomial F))) : Prop :=
  ∀ wire ∈ wires, ∀ p ∈ wire.words, p.denote a = 0

omit [DecidableEq F] in
theorem wireZip_left {f : Polynomial F → Polynomial F → Polynomial F}
    {left right : WireValue (Polynomial F)} (shape : wireShape left = wireShape right)
    {a : Witness → F} (same : ∀ x ∈ left.words, ∀ y ∈ right.words,
      (f x y).denote a = x.denote a) :
    (wireZip f left right).map (Circuit.ArithExpr.denote a) = left.map (Circuit.ArithExpr.denote a) := by
  rcases left with ⟨lt, ls⟩; rcases right with ⟨rt, rs⟩
  have length : ls.length = rs.length := congrArg Prod.snd shape
  clear shape
  simp only [wireZip, WireValue.map]
  congr 1
  induction ls generalizing rs with
  | nil => simp
  | cons x xs ih =>
    cases rs with
    | nil => simp at length
    | cons y ys =>
      change (f x y).denote a :: _ = x.denote a :: _
      rw [same x (by simp) y (by simp)]
      exact congrArg (List.cons _) (ih ys
        (fun x hx y hy => same x (by simp [hx]) y (by simp [hy])) (by simpa using length))

omit [DecidableEq F] in
theorem wireZip_right {f : Polynomial F → Polynomial F → Polynomial F}
    {left right : WireValue (Polynomial F)} (shape : wireShape left = wireShape right)
    {a : Witness → F} (same : ∀ x ∈ left.words, ∀ y ∈ right.words,
      (f x y).denote a = y.denote a) :
    (wireZip f left right).map (Circuit.ArithExpr.denote a) = right.map (Circuit.ArithExpr.denote a) := by
  rcases left with ⟨lt, ls⟩; rcases right with ⟨rt, rs⟩
  obtain ⟨rfl, length⟩ := Prod.mk.inj shape
  clear shape
  change ls.length = rs.length at length
  simp only [wireZip, WireValue.map]
  congr 1
  induction ls generalizing rs with
  | nil => cases rs <;> simp_all
  | cons x xs ih =>
    cases rs with
    | nil => simp at length
    | cons y ys =>
      change (f x y).denote a :: _ = y.denote a :: _
      rw [same x (by simp) y (by simp)]
      exact congrArg (List.cons _) (ih ys
        (fun x hx y hy => same x (by simp [hx]) y (by simp [hy])) (by simpa using length))

omit [DecidableEq F] in
theorem wiresZip_left {f : Polynomial F → Polynomial F → Polynomial F}
    {left right : List (WireValue (Polynomial F))} (shape : left.map wireShape = right.map wireShape)
    {a : Witness → F} (same : ∀ l ∈ left, ∀ r ∈ right, ∀ x ∈ l.words, ∀ y ∈ r.words,
      (f x y).denote a = x.denote a) :
    denoteWires a (wiresZip f left right) = denoteWires a left := by
  induction left generalizing right with
  | nil => simp [wiresZip, denoteWires]
  | cons l ls ih =>
    cases right with
    | nil => simp at shape
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at shape
      change _ :: _ = _ :: _
      rw [wireZip_left shape.1 (same l (by simp) r (by simp))]
      exact congrArg (List.cons _) (ih shape.2
        (fun l hl r hr => same l (by simp [hl]) r (by simp [hr])))

omit [DecidableEq F] in
theorem wiresZip_right {f : Polynomial F → Polynomial F → Polynomial F}
    {left right : List (WireValue (Polynomial F))} (shape : left.map wireShape = right.map wireShape)
    {a : Witness → F} (same : ∀ l ∈ left, ∀ r ∈ right, ∀ x ∈ l.words, ∀ y ∈ r.words,
      (f x y).denote a = y.denote a) :
    denoteWires a (wiresZip f left right) = denoteWires a right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [wiresZip, denoteWires]
  | cons l ls ih =>
    cases right with
    | nil => simp at shape
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at shape
      change _ :: _ = _ :: _
      rw [wireZip_right shape.1 (same l (by simp) r (by simp))]
      exact congrArg (List.cons _) (ih shape.2
        (fun l hl r hr => same l (by simp [hl]) r (by simp [hr])))

private theorem zipWith_member {α β γ : Type} {f : α → β → γ} {xs : List α} {ys : List β} {z : γ}
    (member : z ∈ List.zipWith f xs ys) : ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons x xs ih =>
    cases ys with
    | nil => simp at member
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := ih member
        exact ⟨a, by simp [ha], b, by simp [hb], rfl⟩

omit [DecidableEq F] in
theorem wiresZip_zero {f : Polynomial F → Polynomial F → Polynomial F}
    {left right : List (WireValue (Polynomial F))} {a : Witness → F}
    (zero : ∀ l ∈ left, ∀ r ∈ right, ∀ x ∈ l.words, ∀ y ∈ r.words, (f x y).denote a = 0) :
    ZeroWires a (wiresZip f left right) := by
  intro wire member p occurs
  obtain ⟨l, hl, r, hr, rfl⟩ := zipWith_member member
  obtain ⟨x, hx, y, hy, rfl⟩ := zipWith_member occurs
  exact zero l hl r hr x hx y hy

/-- Per-word affine decomposition `base + delta` where `delta` vanishes whenever
the owning `Payload`'s guard is `0`. Joining two branches whose `base` terms
differ by a field constant `c` updates `delta' := deltaL + deltaR + c * gR`
without ever multiplying `base` by a guard, keeping uniform, constant-offset,
and constant payloads at degree `≤ 1` across arbitrary `k`-way merges. -/
structure AffineWord (F : Type) where
  base : Polynomial F
  delta : Polynomial F

def AffineWord.pure (p : Polynomial F) : AffineWord F :=
  ⟨p, .const 0⟩

def AffineWord.eval (w : AffineWord F) : Polynomial F :=
  if w.delta = .const 0 then w.base
  else if w.base = .const 0 then w.delta
  else .add w.base w.delta

theorem AffineWord.eval_pure (p : Polynomial F) :
    (AffineWord.pure p).eval = p := by
  simp [AffineWord.pure, AffineWord.eval]

theorem AffineWord.eval_denote (w : AffineWord F) (a : Witness → F) :
    w.eval.denote a = w.base.denote a + w.delta.denote a := by
  unfold AffineWord.eval
  split
  · rename_i hd
    simp [hd, Scalar.Circuit.ArithExpr.denote]
  · split
    · rename_i hb
      simp [hb, Scalar.Circuit.ArithExpr.denote]
    · simp [Scalar.Circuit.ArithExpr.denote]

private def addNonZero (x y : Polynomial F) : Polynomial F :=
  if x = .const 0 then y
  else if y = .const 0 then x
  else .add x y

private theorem addNonZero_denote (x y : Polynomial F) (a : Witness → F) :
    (addNonZero x y).denote a = x.denote a + y.denote a := by
  unfold addNonZero
  split
  · rename_i hx; simp [hx, Scalar.Circuit.ArithExpr.denote]
  · split
    · rename_i hy; simp [hy, Scalar.Circuit.ArithExpr.denote]
    · simp [Scalar.Circuit.ArithExpr.denote]

def wordCanJoinDeg1 (l r : AffineWord F) : Bool :=
  l.base.degree ≤ 1 && l.delta.degree ≤ 1 &&
  r.base.degree ≤ 1 && r.delta.degree ≤ 1 &&
  if l.base = r.base then true
  else if l.base = .const 0 then
    match r.base with
    | .const _ => true
    | _ => false
  else
    match Polynomial.simplify (.sub r.base l.base) with
    | .const _ => true
    | _ => false

def joinWord (gL gR : Polynomial F) (l r : AffineWord F) : AffineWord F :=
  if l.base = r.base then
    ⟨l.base, addNonZero l.delta r.delta⟩
  else if l.base = .const 0 then
    match r.base with
    | .const c =>
        let cTerm := if c = 0 then .const 0 else if c = 1 then gR else .mul (.const c) gR
        ⟨.const 0, addNonZero (addNonZero l.delta r.delta) cTerm⟩
    | _ =>
        ⟨.const 0, addNonZero l.delta (addNonZero (.mul gR r.base) r.delta)⟩
  else
    match Polynomial.simplify (.sub r.base l.base) with
    | .const c =>
        let cTerm := if c = 0 then .const 0 else if c = 1 then gR else .mul (.const c) gR
        ⟨l.base, addNonZero (addNonZero l.delta r.delta) cTerm⟩
    | _ =>
        let lTerm := addNonZero (.mul gL l.base) l.delta
        let rTerm := if r.base = .const 0 then r.delta else addNonZero (.mul gR r.base) r.delta
        ⟨.const 0, addNonZero lTerm rTerm⟩

theorem joinWord_zero {gL gR : Polynomial F} {l r : AffineWord F} {a : Witness → F}
    (hgL : gL.denote a = 0) (hgR : gR.denote a = 0)
    (hl : l.delta.denote a = 0) (hr : r.delta.denote a = 0) :
    (joinWord gL gR l r).delta.denote a = 0 := by
  unfold joinWord
  split
  · simp [addNonZero_denote, hl, hr]
  · split
    · cases r.base with
      | const c =>
          dsimp only
          split <;> [simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hr];
            split <;> simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hl, hr]]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hl, hr]
    · split
      · dsimp only
        split <;> [simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hr];
          split <;> simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hl, hr]]
      · dsimp only
        split <;> simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgL, hgR, hl, hr]

theorem joinWord_left {gL gR : Polynomial F} {l r : AffineWord F} {a : Witness → F}
    (hgL : gL.denote a = 1) (hgR : gR.denote a = 0) (hr : r.delta.denote a = 0) :
    (joinWord gL gR l r).eval.denote a = l.eval.denote a := by
  rw [AffineWord.eval_denote, AffineWord.eval_denote]
  unfold joinWord
  split
  · simp [addNonZero_denote, hr]
  · split
    · rename_i hlb
      cases r.base with
      | const c =>
          dsimp only
          split <;> [simp [hlb, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hr];
            split <;> simp [hlb, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hr]]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          simp [hlb, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hr]
    · split
      · dsimp only
        split <;> [simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hr];
          split <;> simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgR, hr]]
      · dsimp only
        split <;> simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgL, hgR, hr]

theorem joinWord_right {gL gR : Polynomial F} {l r : AffineWord F} {a : Witness → F}
    (hgL : gL.denote a = 0) (hgR : gR.denote a = 1) (hl : l.delta.denote a = 0) :
    (joinWord gL gR l r).eval.denote a = r.eval.denote a := by
  rw [AffineWord.eval_denote, AffineWord.eval_denote]
  unfold joinWord
  split
  · rename_i hEq
    simp [hEq, addNonZero_denote, hl]
  · split
    · cases hrb : r.base with
      | const c =>
          dsimp only
          split
          · rename_i hc0
            simp [hc0, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl]
          · split
            · rename_i hc1
              simp [hc1, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hgR, add_comm]
            · simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hgR, add_comm]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hgR]
    · cases hdiff : Polynomial.simplify (.sub r.base l.base) with
      | const c =>
          have hc : r.base.denote a - l.base.denote a = c := by
            have h := congrArg (Circuit.ArithExpr.denote a) hdiff
            simpa [Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote] using h
          dsimp only
          split
          · rename_i hc0
            have hbEq : l.base.denote a = r.base.denote a := by
              rw [hc0] at hc
              exact (sub_eq_zero.mp hc).symm
            simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hbEq]
          · split
            · rename_i hc1
              simp only [addNonZero_denote, hl, hgR, zero_add]
              rw [hc1] at hc
              rw [← hc]
              change l.base.denote a + (r.delta.denote a + (r.base.denote a - l.base.denote a)) =
                r.base.denote a + r.delta.denote a
              rw [add_comm (r.delta.denote a), ← add_assoc, add_sub_cancel]
            · simp only [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hl, hgR,
                zero_add, mul_one]
              rw [← hc]
              change l.base.denote a + (r.delta.denote a + (r.base.denote a - l.base.denote a)) =
                r.base.denote a + r.delta.denote a
              rw [add_comm (r.delta.denote a), ← add_assoc, add_sub_cancel]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          dsimp only
          split
          · rename_i hrb0
            simp [hrb0, addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgL, hl]
          · simp [addNonZero_denote, Scalar.Circuit.ArithExpr.denote, hgL, hgR, hl]

def entryWireZip (gL gR : Polynomial F)
    (left right : WireValue (AffineWord F)) : WireValue (AffineWord F) :=
  ⟨left.type, List.zipWith (joinWord gL gR) left.words right.words⟩

def entriesZip (gL gR : Polynomial F)
    (left right : List (WireValue (AffineWord F))) : List (WireValue (AffineWord F)) :=
  List.zipWith (entryWireZip gL gR) left right

theorem wireShape_map {α β : Type} (f : α → β) (w : WireValue α) :
    wireShape (w.map f) = wireShape w := by
  rcases w with ⟨t, ws⟩
  simp [wireShape, WireValue.map]

private theorem entryWireZip_left {gL gR : Polynomial F}
    {left right : WireValue (AffineWord F)} (shape : wireShape left = wireShape right)
    {a : Witness → F} (hgL : gL.denote a = 1) (hgR : gR.denote a = 0)
    (hr : ∀ e ∈ right.words, e.delta.denote a = 0) :
    ((entryWireZip gL gR left right).map AffineWord.eval).map (Circuit.ArithExpr.denote a) =
      (left.map AffineWord.eval).map (Circuit.ArithExpr.denote a) := by
  rcases left with ⟨lt, ls⟩; rcases right with ⟨rt, rs⟩
  have length : ls.length = rs.length := congrArg Prod.snd shape
  clear shape
  simp only [entryWireZip, WireValue.map]
  congr 1
  induction ls generalizing rs with
  | nil => simp
  | cons x xs ih =>
    cases rs with
    | nil => simp at length
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      refine ⟨joinWord_left hgL hgR (hr y (by simp)), ?_⟩
      exact ih ys (fun e he => hr e (by simp [he])) (by simpa using length)

private theorem entryWireZip_right {gL gR : Polynomial F}
    {left right : WireValue (AffineWord F)} (shape : wireShape left = wireShape right)
    {a : Witness → F} (hgL : gL.denote a = 0) (hgR : gR.denote a = 1)
    (hl : ∀ e ∈ left.words, e.delta.denote a = 0) :
    ((entryWireZip gL gR left right).map AffineWord.eval).map (Circuit.ArithExpr.denote a) =
      (right.map AffineWord.eval).map (Circuit.ArithExpr.denote a) := by
  rcases left with ⟨lt, ls⟩; rcases right with ⟨rt, rs⟩
  obtain ⟨rfl, length⟩ := Prod.mk.inj shape
  clear shape
  change ls.length = rs.length at length
  simp only [entryWireZip, WireValue.map]
  congr 1
  induction ls generalizing rs with
  | nil => cases rs <;> simp_all
  | cons x xs ih =>
    cases rs with
    | nil => simp at length
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      refine ⟨joinWord_right hgL hgR (hl x (by simp)), ?_⟩
      exact ih (fun e he => hl e (by simp [he])) ys (by simpa using length)

/-- A merged payload tracks per-word `(base, delta)` affine decompositions so
uniform, constant-offset, and constant words remain degree `≤ 1`, while mixed
non-constant words stay quadratic (`≤ 2`) across arbitrary `k`-way joins. -/
structure Payload (ctx : Context F) where
  guard : Guard ctx
  wires : List (WireValue (Polynomial F))
  entries : List (WireValue (AffineWord F))
  wires_eq : wires = entries.map (WireValue.map AffineWord.eval)
  zero : ∀ a, ctx.Valid a → guard.expr.denote a = 0 →
    ∀ wire ∈ entries, ∀ e ∈ wire.words, e.delta.denote a = 0

def Payload.maxDegree {ctx : Context F} (p : Payload ctx) : Nat :=
  p.wires.foldl (fun acc w => w.words.foldl (fun d poly => max d poly.degree) acc) 0

private def wordsCanJoinDeg1 : List (AffineWord F) → List (AffineWord F) → Bool
  | [], [] => true
  | l :: ls, r :: rs => wordCanJoinDeg1 l r && wordsCanJoinDeg1 ls rs
  | _, _ => false

private def entriesCanJoinDeg1 : List (WireValue (AffineWord F)) → List (WireValue (AffineWord F)) → Bool
  | [], [] => true
  | l :: ls, r :: rs => wordsCanJoinDeg1 l.words r.words && entriesCanJoinDeg1 ls rs
  | _, _ => false

def Payload.canJoinDeg1 {ctx : Context F} (left right : Payload ctx) : Bool :=
  left.guard.expr.degree ≤ 1 && right.guard.expr.degree ≤ 1 &&
  entriesCanJoinDeg1 left.entries right.entries

def Payload.single {ctx : Context F} (guard : Guard ctx) (wires : List (WireValue (Polynomial F))) : Payload ctx where
  guard := guard
  wires := wires
  entries := wires.map (WireValue.map AffineWord.pure)
  wires_eq := by
    rw [List.map_map]
    symm
    apply List.map_id''
    intro w
    rcases w with ⟨t, ws⟩
    simp [Function.comp_def, WireValue.map, List.map_map, AffineWord.eval_pure]
  zero a _ _ wire member e occurs := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp occurs
    rfl

def Payload.join {ctx : Context F} (left right : Payload ctx)
    (different : left.guard.exclusive right.guard = true) : Payload ctx :=
  let entries' := entriesZip left.guard.expr right.guard.expr left.entries right.entries
  { guard := left.guard.join right.guard different
    wires := entries'.map (WireValue.map AffineWord.eval)
    entries := entries'
    wires_eq := rfl
    zero := fun a valid inactive wire member e occurs => by
      have l : left.guard.expr.denote a = 0 := by
        rcases left.guard.boolean a valid with zero | one
        · exact zero
        · have r := Guard.exclusive_sound different valid (by rw [one]; exact one_ne_zero)
          simp [Guard.join, Scalar.Circuit.ArithExpr.denote, one, r] at inactive
      have r : right.guard.expr.denote a = 0 := by
        simpa [Guard.join, Scalar.Circuit.ArithExpr.denote, l] using inactive
      obtain ⟨lw, hlm, rw_, hrm, rfl⟩ := zipWith_member member
      obtain ⟨le, hle, re, hre, rfl⟩ := zipWith_member occurs
      exact joinWord_zero l r (left.zero a valid l lw hlm le hle) (right.zero a valid r rw_ hrm re hre) }

theorem Payload.join_left {ctx : Context F} {left right : Payload ctx}
    (different : left.guard.exclusive right.guard = true)
    (shape : left.wires.map wireShape = right.wires.map wireShape)
    {a : Witness → F} (valid : ctx.Valid a) (active : left.guard.expr.denote a = 1) :
    denoteWires a (left.join right different).wires = denoteWires a left.wires := by
  have inactive := Guard.exclusive_sound different valid (by rw [active]; exact one_ne_zero)
  have hShapeEntries : left.entries.map wireShape = right.entries.map wireShape := by
    rw [left.wires_eq, right.wires_eq, List.map_map, List.map_map] at shape
    simpa [Function.comp_def, wireShape_map] using shape
  rw [left.wires_eq]
  change denoteWires a ((entriesZip left.guard.expr right.guard.expr left.entries right.entries).map
    (WireValue.map AffineWord.eval)) = _
  have hZeroR := right.zero a valid inactive
  generalize hL : left.entries = ls at hShapeEntries ⊢
  generalize hR : right.entries = rs at hShapeEntries hZeroR ⊢
  clear hL hR
  induction ls generalizing rs with
  | nil => simp [entriesZip, denoteWires]
  | cons lw lrest ih =>
    cases rs with
    | nil => simp at hShapeEntries
    | cons rw_ rrest =>
      simp only [List.map_cons, List.cons.injEq] at hShapeEntries
      simp only [entriesZip, List.zipWith_cons_cons, List.map_cons, denoteWires, List.cons.injEq]
      refine ⟨entryWireZip_left hShapeEntries.1 active inactive (hZeroR rw_ (by simp)), ?_⟩
      exact ih rrest hShapeEntries.2 (fun w hw => hZeroR w (by simp [hw]))

theorem Payload.join_right {ctx : Context F} {left right : Payload ctx}
    (different : left.guard.exclusive right.guard = true)
    (shape : left.wires.map wireShape = right.wires.map wireShape)
    {a : Witness → F} (valid : ctx.Valid a) (active : right.guard.expr.denote a = 1) :
    denoteWires a (left.join right different).wires = denoteWires a right.wires := by
  have inactive : left.guard.expr.denote a = 0 := by
    by_contra other
    have := Guard.exclusive_sound different valid other
    simp [active] at this
  have hShapeEntries : left.entries.map wireShape = right.entries.map wireShape := by
    rw [left.wires_eq, right.wires_eq, List.map_map, List.map_map] at shape
    simpa [Function.comp_def, wireShape_map] using shape
  rw [right.wires_eq]
  change denoteWires a ((entriesZip left.guard.expr right.guard.expr left.entries right.entries).map
    (WireValue.map AffineWord.eval)) = _
  have hZeroL := left.zero a valid inactive
  generalize hL : left.entries = ls at hShapeEntries hZeroL ⊢
  generalize hR : right.entries = rs at hShapeEntries ⊢
  clear hL hR
  induction ls generalizing rs with
  | nil => cases rs <;> simp_all [entriesZip, denoteWires]
  | cons lw lrest ih =>
    cases rs with
    | nil => simp at hShapeEntries
    | cons rw_ rrest =>
      simp only [List.map_cons, List.cons.injEq] at hShapeEntries
      simp only [entriesZip, List.zipWith_cons_cons, List.map_cons, denoteWires, List.cons.injEq]
      refine ⟨entryWireZip_right hShapeEntries.1 inactive active (hZeroL lw (by simp)), ?_⟩
      exact ih (fun w hw => hZeroL w (by simp [hw])) rrest hShapeEntries.2

end Aiur.Optimized.LookupMerging
