import IxCC.Sem.ValModel
import IxCC.Src.Proof.Unfold

/-! # Rule F6a: what it returns (lane `src-prims`)

* `ArrOp.eval_preserves`: a property of values that the model's literals have, that a tower of
  values having it has, and that every element of a tower having it has, holds of every
  primitive's result on arguments that have it (`ArrOp.eval_refines` at the relation
  `a = b ∧ P a`). The relevance proofs use it with `Live ∧ Whole`.
* `Program.arrValue_ok`: F6a's result is the primitive's in the family's model, on forced values
  none of which is a marker; `Program.arrModel?_some`: that model is one of the two families'.
* `asListOf_inv`, `asArrayTower_inv`, `asByteArrayTower_inv`: one step of the tower readers. An
  element F6a reads is a non-marker field of a constructor value of the tower. -/

set_option autoImplicit false

namespace IxCC.Src

open IxCC.Sem (Result ValModel ModelRel Forall2)

namespace ArrOp

private theorem forall2_eq_and {V : Type} {P : V → Prop} :
    ∀ {xs ys : List V}, Forall2 (fun a b => a = b ∧ P a) xs ys → xs = ys ∧ ∀ x ∈ xs, P x
  | [], [], .nil => ⟨rfl, fun _ h => nomatch h⟩
  | _ :: _, _ :: _, .cons ⟨he, hp⟩ hr => by
    obtain ⟨hl, hall⟩ := forall2_eq_and hr
    subst he; subst hl
    refine ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hp
    · exact hall x hx

private theorem forall2_refl_and {V : Type} {P : V → Prop} :
    ∀ {xs : List V}, (∀ x ∈ xs, P x) → Forall2 (fun a b => a = b ∧ P a) xs xs
  | [], _ => .nil
  | x :: _, h => .cons ⟨rfl, h x (List.mem_cons_self ..)⟩
      (forall2_refl_and fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **An invariant the array primitives keep**: if the model's literals have `P`, a tower (and a
`List` value) of values having `P` has it, and every element read from a value having `P` has it,
then every primitive's result on arguments having `P` has it. -/
theorem eval_preserves {V : Type} {M : ValModel V} {P : V → Prop}
    (hnat : ∀ n, P (M.nat n))
    (harr : ∀ xs, (∀ x ∈ xs, P x) → P (M.arr xs))
    (hasArr : ∀ v xs, P v → M.asArr v = some xs → ∀ x ∈ xs, P x)
    (hlist : ∀ xs, (∀ x ∈ xs, P x) → P (M.list xs))
    (hasList : ∀ v xs, P v → M.asList v = some xs → ∀ x ∈ xs, P x)
    (op : ArrOp) {vs : List V} (hvs : ∀ v ∈ vs, P v) {v : V} (h : op.eval M vs = .ok v) :
    P v := by
  have hR : ModelRel M M (fun a b => a = b ∧ P a) :=
    { nat := fun n => ⟨rfl, hnat n⟩
      asNat := fun hab hn => hab.1 ▸ hn
      arr := fun hxy => by
        obtain ⟨rfl, hall⟩ := forall2_eq_and hxy
        exact ⟨rfl, harr _ hall⟩
      asArr := fun {v' _ xs} hab ha =>
        ⟨xs, hab.1 ▸ ha, forall2_refl_and (hasArr v' xs hab.2 ha)⟩
      list := fun hxy => by
        obtain ⟨rfl, hall⟩ := forall2_eq_and hxy
        exact ⟨rfl, hlist _ hall⟩
      asList := fun {v' _ xs} hab ha =>
        ⟨xs, hab.1 ▸ ha, forall2_refl_and (hasList v' xs hab.2 ha)⟩ }
  have href := eval_refines hR op (forall2_refl_and hvs)
  rw [h] at href
  cases href with
  | ok hvw => exact hvw.2

end ArrOp

/-! ## The tower readers -/

/-- One step of `asListOf`: a `nil` constructor value with no field, or a `cons` one whose element
is not a marker and whose tail reads as the rest. -/
theorem asListOf_inv {nil cons : CId} {v : Value} {xs : List Value}
    (h : asListOf nil cons v = some xs) :
    (∃ c ls ps, v = .con c ls ps [] ∧ xs = []) ∨
    (∃ c ls ps x rest ys, v = .con c ls ps [x, rest] ∧ x.isIrr = false ∧
      asListOf nil cons rest = some ys ∧ xs = x :: ys) := by
  cases v with
  | con c ls ps fs =>
    simp only [asListOf] at h
    match fs, h with
    | [], h =>
      simp only [asListFields] at h
      split at h
      · cases h
        exact .inl ⟨c, ls, ps, rfl, rfl⟩
      · cases h
    | [x, rest], h =>
      simp only [asListFields] at h
      split at h
      · rename_i hc
        cases hr : asListOf nil cons rest with
        | none => rw [hr] at h; cases h
        | some ys =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          exact .inr ⟨c, ls, ps, x, rest, ys, rfl, hc.2, hr, rfl⟩
      · cases h
    | [_], h => simp [asListFields] at h
    | _ :: _ :: _ :: _, h => simp [asListFields] at h
  | lit _ => simp [asListOf] at h
  | str _ => simp [asListOf] at h
  | clo _ _ _ _ _ => simp [asListOf] at h
  | pap _ _ _ => simp [asListOf] at h
  | irr _ _ _ => simp [asListOf] at h

/-- A value `asListOf` reads is a constructor value. -/
theorem asListOf_con {nil cons : CId} {v : Value} {xs : List Value}
    (h : asListOf nil cons v = some xs) : ∃ c ls ps fs, v = .con c ls ps fs := by
  rcases asListOf_inv h with ⟨c, ls, ps, rfl, -⟩ | ⟨c, ls, ps, x, rest, ys, rfl, -⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- `asArrayTower` reads `Array.mk`'s one field. -/
theorem asArrayTower_inv {nil cons mk : CId} {v : Value} {xs : List Value}
    (h : asArrayTower nil cons mk v = some xs) :
    ∃ c ls ps l, v = .con c ls ps [l] ∧ asListOf nil cons l = some xs := by
  cases v with
  | con c ls ps fs =>
    match fs, h with
    | [l], h =>
      simp only [asArrayTower] at h
      split at h
      · exact ⟨c, ls, ps, l, rfl, h⟩
      · cases h
    | [], h => simp [asArrayTower] at h
    | _ :: _ :: _, h => simp [asArrayTower] at h
  | lit _ => simp [asArrayTower] at h
  | str _ => simp [asArrayTower] at h
  | clo _ _ _ _ _ => simp [asArrayTower] at h
  | pap _ _ _ => simp [asArrayTower] at h
  | irr _ _ _ => simp [asArrayTower] at h

/-- `asByteArrayTower` reads `ByteArray.mk`'s one field. -/
theorem asByteArrayTower_inv {nil cons mk bmk : CId} {v : Value} {xs : List Value}
    (h : asByteArrayTower nil cons mk bmk v = some xs) :
    ∃ c ls ps a, v = .con c ls ps [a] ∧ asArrayTower nil cons mk a = some xs := by
  cases v with
  | con c ls ps fs =>
    match fs, h with
    | [a], h =>
      simp only [asByteArrayTower] at h
      split at h
      · exact ⟨c, ls, ps, a, rfl, h⟩
      · cases h
    | [], h => simp [asByteArrayTower] at h
    | _ :: _ :: _, h => simp [asByteArrayTower] at h
  | lit _ => simp [asByteArrayTower] at h
  | str _ => simp [asByteArrayTower] at h
  | clo _ _ _ _ _ => simp [asByteArrayTower] at h
  | pap _ _ _ => simp [asByteArrayTower] at h
  | irr _ _ _ => simp [asByteArrayTower] at h

namespace Program

/-- F6a's model is one of the two families'. -/
theorem arrModel?_some {p : Program} {fam : ArrFamily} {ls : Levels} {sα : Slot}
    {M : ValModel Value} (h : p.arrModel? fam ls sα = some M) :
    ∃ nil cons mk, M = arrayModel nil cons mk ls sα ∨ ∃ bmk, M = byteArrayModel nil cons mk bmk := by
  unfold Program.arrModel? at h
  split at h
  · cases h
    exact ⟨_, _, _, .inl rfl⟩
  · cases h
    exact ⟨_, _, _, .inr ⟨_, rfl⟩⟩
  · cases h

/-- F6w's tower at 64 bits is `limbTower` over the pinned constructors (bignat lane `nat-src`). -/
theorem mkWord?_w64 {p : Program} {wc bv fin : CId} (h1 : p.wordCtor? .w64 = some wc)
    (h2 : p.known.bitVecOfFin = some bv) (h3 : p.known.finMk = some fin) (n : Nat) :
    p.mkWord? .w64 n = some (limbTower wc bv fin n) := by
  unfold Program.mkWord?
  rw [h1, h2, h3]
  rfl

/-- F6w's tower is a constructor value (never a marker). -/
theorem mkWord?_con {p : Program} {w : Width} {n : Nat} {t : Value} (h : p.mkWord? w n = some t) :
    ∃ c ls ps fs, t = .con c ls ps fs := by
  unfold Program.mkWord? at h
  cases h1 : p.wordCtor? w with
  | none => rw [h1] at h; cases h
  | some c =>
    cases h2 : p.known.bitVecOfFin with
    | none => rw [h1, h2] at h; cases h
    | some bv =>
      cases h3 : p.known.finMk with
      | none => rw [h1, h2, h3] at h; cases h
      | some fin => rw [h1, h2, h3] at h; cases h; exact ⟨_, _, _, _, rfl⟩

/-- The `limbs` family's model is built from the pinned constructors of both towers. -/
theorem limbsModel?_some {p : Program} {op : ArrOp} {M : ValModel Value}
    (h : p.limbsModel? op = some M) :
    ∃ nil cons mk wc bv fin, p.known.listNil = some nil ∧ p.known.listCons = some cons ∧
      p.known.arrayMk = some mk ∧ p.wordCtor? .w64 = some wc ∧ p.known.bitVecOfFin = some bv ∧
      p.known.finMk = some fin ∧ M = p.limbsModel nil cons mk wc bv fin op := by
  unfold Program.limbsModel? at h
  cases h1 : p.known.listNil with
  | none => rw [h1] at h; cases h
  | some nl =>
  cases h2 : p.known.listCons with
  | none => rw [h1, h2] at h; cases h
  | some cs =>
  cases h3 : p.known.arrayMk with
  | none => rw [h1, h2, h3] at h; cases h
  | some amk =>
  cases h4 : p.wordCtor? .w64 with
  | none => rw [h1, h2, h3, h4] at h; cases h
  | some wc =>
  cases h5 : p.known.bitVecOfFin with
  | none => rw [h1, h2, h3, h4, h5] at h; cases h
  | some bv =>
  cases h6 : p.known.finMk with
  | none => rw [h1, h2, h3, h4, h5, h6] at h; cases h
  | some fin =>
    rw [h1, h2, h3, h4, h5, h6] at h
    cases h
    exact ⟨nl, cs, amk, wc, bv, fin, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `limbs` family's model is the array model with its `Nat` building replaced by the word
tower (`toLimbs`) or its `Nat` reading by the word reader (every other operation). -/
theorem limbsModel_cases (p : Program) (nil cons mk wc bv fin : CId) (op : ArrOp) :
    p.limbsModel nil cons mk wc bv fin op =
        { arrayModel nil cons mk [0] (Slot.irrNone []) with nat := limbTower wc bv fin } ∨
      p.limbsModel nil cons mk wc bv fin op =
        { arrayModel nil cons mk [0] (Slot.irrNone []) with asNat := p.asWord? .w64 } := by
  cases op <;> first | exact .inl rfl | exact .inr rfl

/-- F6a's model for a bound constant: its family's, or at the `limbs` family its operation's. -/
theorem arrModelOf?_some {p : Program} {b : ArrConst} {ls : Levels} {sα : Slot}
    {M : ValModel Value} (h : p.arrModelOf? b ls sα = some M) :
    (b.family = .limbs ∧ p.limbsModel? b.op = some M) ∨
      (b.family ≠ .limbs ∧ p.arrModel? b.family ls sα = some M) := by
  unfold Program.arrModelOf? at h
  split at h
  · next hf => exact .inl ⟨hf, h⟩
  · next hf => exact .inr ⟨hf, h⟩

/-- **F6a's result**: the primitive's in the constant's model, on forced values none of which is
a marker. -/
theorem arrValue_ok {p : Program} {b : ArrConst} {ls : Levels} {args : List Slot}
    {vs : List Value} {v : Value} (h : p.arrValue b ls args vs = .ok v) :
    (∀ x ∈ vs, x.isIrr = false) ∧
      ∃ M, p.arrModelOf? b ls (args.headD (Slot.irrNone ls)) = some M ∧
        b.op.eval M vs = .ok v := by
  unfold Program.arrValue at h
  split at h
  · cases h
  · rename_i hany
    refine ⟨fun x hx => ?_, ?_⟩
    · cases hx' : x.isIrr
      · rfl
      · exact absurd (List.any_eq_true.2 ⟨x, hx, hx'⟩) hany
    · split at h
      · rename_i M hM
        exact ⟨M, hM, h⟩
      · cases h

end Program

/-! ## A property of values F6a keeps

`arrValue_preserves`: a property of values that literals have, that a constructor value whose
fields have it has, and that every field of a constructor value having it has (a field that is not
a marker), holds of F6a's result on forced values that have it (or are markers, which F6a refuses).
The relevance proofs use it at `Live ∧ Whole` (P1) and at the static discharge's invariants. -/

section Keep

variable {P : Value → Prop}
  (hcon : ∀ c ls ps fs, (∀ v ∈ fs, P v) → P (.con c ls ps fs))
  (hfield : ∀ c ls ps fs v, P (.con c ls ps fs) → v ∈ fs → v.isIrr = false → P v)

include hcon in
theorem mkListOf_keeps {nil cons : CId} {ls : Levels} {sα : Slot} :
    ∀ (xs : List Value), (∀ x ∈ xs, P x) → P (mkListOf nil cons ls sα xs)
  | [], _ => hcon _ _ _ _ (fun _ hv => nomatch hv)
  | x :: xs, h => by
    have hxs := mkListOf_keeps (nil := nil) (cons := cons) (ls := ls) (sα := sα) xs
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    show P (.con cons ls [sα] [x, mkListOf nil cons ls sα xs])
    refine hcon _ _ _ _ fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact h y (List.mem_cons_self ..)
    · exact hxs

include hfield in
theorem asListOf_keeps {nil cons : CId} (xs : List Value) :
    ∀ {v : Value}, P v → asListOf nil cons v = some xs → ∀ x ∈ xs, P x := by
  induction xs with
  | nil => intro _ _ _ x hx; cases hx
  | cons y0 ys0 ih =>
    intro v hv h
    rcases asListOf_inv h with ⟨c, ls, ps, rfl, he⟩ | ⟨c, ls, ps, x', rest, ys', rfl, hirr, hr, he⟩
    · cases he
    · obtain ⟨h1, h2⟩ := List.cons.inj he
      subst h1 h2
      obtain ⟨c', ls', ps', fs', hrc⟩ := asListOf_con hr
      have hrest : rest.isIrr = false := by rw [hrc]; rfl
      have hlr := hfield _ _ _ _ rest hv (by simp) hrest
      intro y hy
      rcases List.mem_cons.1 hy with hy | hy
      · rw [hy]
        exact hfield _ _ _ _ _ hv (by simp) hirr
      · exact ih hlr hr y hy

include hfield in
theorem asArrayTower_keeps {nil cons mk : CId} {v : Value} {xs : List Value} (hv : P v)
    (h : asArrayTower nil cons mk v = some xs) : ∀ x ∈ xs, P x := by
  obtain ⟨c, ls, ps, l, rfl, hl⟩ := asArrayTower_inv h
  obtain ⟨c', ls', ps', fs', hlc⟩ := asListOf_con hl
  have hli : l.isIrr = false := by rw [hlc]; rfl
  exact asListOf_keeps hfield xs (hfield _ _ _ _ l hv (by simp) hli) hl

include hfield in
theorem asByteArrayTower_keeps {nil cons mk bmk : CId} {v : Value} {xs : List Value} (hv : P v)
    (h : asByteArrayTower nil cons mk bmk v = some xs) : ∀ x ∈ xs, P x := by
  obtain ⟨c, ls, ps, a, rfl, ha⟩ := asByteArrayTower_inv h
  obtain ⟨c', ls', ps', l, hac, -⟩ := asArrayTower_inv ha
  have hai : a.isIrr = false := by rw [hac]; rfl
  exact asArrayTower_keeps hfield (hfield _ _ _ _ a hv (by simp) hai) ha

include hcon hfield in
/-- **F6a keeps `P`**, where a 64-bit word's tower has it (`htower`; the elements `toLimbs` builds
at the `limbs` family, bignat lane `nat-src`). -/
theorem Program.arrValue_keeps (hlit : ∀ n, P (.lit n)) {p : Program} {b : ArrConst}
    (htower : b.family = .limbs → ∀ n t, p.mkWord? .w64 n = some t → P t)
    {ls : Levels} {args : List Slot} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, x.isIrr = false → P x) (h : p.arrValue b ls args vs = .ok v) : P v := by
  obtain ⟨hnirr, M, hM, hev⟩ := Program.arrValue_ok h
  have hvs' : ∀ x ∈ vs, P x := fun x hx => hvs x hx (hnirr x hx)
  rcases Program.arrModelOf?_some hM with ⟨hfam, hM⟩ | ⟨-, hM⟩
  · obtain ⟨nil, cons, mk, wc, bv, fin, -, -, -, h4, h5, h6, rfl⟩ := Program.limbsModel?_some hM
    have ht : ∀ n, P (limbTower wc bv fin n) := fun n =>
      htower hfam n _ (Program.mkWord?_w64 h4 h5 h6 n)
    have harr : ∀ xs, (∀ x ∈ xs, P x) →
        P ((arrayModel nil cons mk [0] (Slot.irrNone [])).arr xs) := by
      intro xs hxs
      show P (.con mk [0] [Slot.irrNone []] [mkListOf nil cons [0] (Slot.irrNone []) xs])
      refine hcon _ _ _ _ fun y hy => ?_
      simp only [List.mem_singleton] at hy
      subst hy
      exact mkListOf_keeps hcon xs hxs
    rcases Program.limbsModel_cases p nil cons mk wc bv fin b.op with hm | hm <;> rw [hm] at hev
    · exact ArrOp.eval_preserves
        (M := { arrayModel nil cons mk [0] (Slot.irrNone []) with nat := limbTower wc bv fin })
        (P := P) ht harr
        (fun v xs hv hx => asArrayTower_keeps hfield hv hx)
        (fun xs hxs => mkListOf_keeps hcon xs hxs) (fun v xs hv hx => asListOf_keeps hfield xs hv hx)
        b.op hvs' hev
    · exact ArrOp.eval_preserves
        (M := { arrayModel nil cons mk [0] (Slot.irrNone []) with asNat := p.asWord? .w64 })
        (P := P) hlit harr
        (fun v xs hv hx => asArrayTower_keeps hfield hv hx)
        (fun xs hxs => mkListOf_keeps hcon xs hxs) (fun v xs hv hx => asListOf_keeps hfield xs hv hx)
        b.op hvs' hev
  obtain ⟨nil, cons, mk, rfl | ⟨bmk, rfl⟩⟩ := Program.arrModel?_some hM
  · refine ArrOp.eval_preserves (P := P) hlit (fun xs hxs => ?_) (fun v xs hv hx => ?_)
      (fun xs hxs => mkListOf_keeps hcon xs hxs) (fun v xs hv hx => asListOf_keeps hfield xs hv hx)
      b.op hvs' hev
    · show P (.con mk ls _ [mkListOf nil cons ls _ xs])
      refine hcon _ _ _ _ fun y hy => ?_
      simp only [List.mem_singleton] at hy
      subst hy
      exact mkListOf_keeps hcon xs hxs
    · exact asArrayTower_keeps hfield hv hx
  · refine ArrOp.eval_preserves (P := P) hlit (fun xs hxs => ?_) (fun v xs hv hx => ?_)
      (fun xs hxs => mkListOf_keeps hcon xs hxs) (fun v xs hv hx => asListOf_keeps hfield xs hv hx)
      b.op hvs' hev
    · show P (.con bmk [] [] [.con mk [0] [Slot.irrNone []] [mkListOf nil cons [0] (Slot.irrNone []) xs]])
      refine hcon _ _ _ _ fun y hy => ?_
      simp only [List.mem_singleton] at hy
      subst hy
      refine hcon _ _ _ _ fun z hz => ?_
      simp only [List.mem_singleton] at hz
      subst hz
      exact mkListOf_keeps hcon xs hxs
    · exact asByteArrayTower_keeps hfield hv hx

end Keep

end IxCC.Src
