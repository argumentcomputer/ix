import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Admission.Except

/-! # Positions in a decoded inductive block

The family lists its members in motive order. Each such position names a physical
index in the original record. Constructor positions are local to that member.
The declaration flattens the constructor groups, while the stored records retain them.
-/

namespace Ix.Kernel.Reader

open Ix.Kernel.Admission (bind_ok)

variable {md : Mode} {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {shape : BlockShape}

private theorem filterMap_full {α β : Type} {f : α → Option β} {xs : List α}
    (h : (xs.filterMap f).length = xs.length) :
    ∀ (j : Nat) (x : α), xs[j]? = some x → (xs.filterMap f)[j]? = f x ∧ (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases hy : f y with
    | none =>
      have hl := List.length_filterMap_le f ys
      simp only [List.filterMap_cons, hy, List.length_cons] at h
      omega
    | some z =>
      simp only [List.filterMap_cons, hy, List.length_cons, Nat.succ.injEq] at h
      intro j x hj
      cases j with
      | zero =>
        obtain rfl := Option.some.inj hj
        simp [hy]
      | succ j => simpa [hy] using ih h j x (by simpa using hj)

/-- The size guard prevents `filterMap` from shifting any motive position. -/
theorem storedIndcs_at (hlen : (storedIndcs shape ms).length = shape.order.size)
    {j i : Nat} (hj : shape.order[j]? = some i) :
    ∃ ind, ms[i]? = some (.indc ind) ∧ (storedIndcs shape ms)[j]? = some (i, ind) := by
  unfold storedIndcs at hlen ⊢
  rw [← Array.length_toList] at hlen
  obtain ⟨he, hs⟩ := filterMap_full hlen j i (by simpa using hj)
  split at hs
  · rename_i ind hi
    exact ⟨ind, hi, by simpa [hi] using he⟩
  · cases hs

private theorem mapped_at {α β : Type} {f : α → ReadM β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧
    ∀ (j : Nat) (x : α), xs[j]? = some x → ∃ y, ys[j]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys', hys, h⟩ := bind_ok h
    obtain rfl := Except.ok.inj h
    obtain ⟨hl, hi⟩ := ih hys
    refine ⟨by simp [hl], ?_⟩
    intro j a hj
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      exact ⟨y, rfl, hy⟩
    | succ j => exact hi j a hj

/-- Each motive has its original inductive record, every constructor of that
member has its own decoded counts and type, and each recursor has the record
at the family's reference. Equal lengths include the empty groups. -/
theorem storedBlockRecords_indexed {key : CName md} {b : BlockRecords md}
    (h : storedBlockRecords cx owner c ms = .ok (key, b)) :
    ∃ (shape : BlockShape) (i₀ : Nat), blockShapeOf cx.index owner ms = some shape ∧
      shape.order[0]? = some i₀ ∧ cx.memberKey (.member owner i₀) = .ok key ∧
      b.inds.length = shape.order.size ∧ b.ctors.length = shape.order.size ∧
      b.recs.length = shape.recs.size ∧
      (∀ (j i : Nat), shape.order[j]? = some i →
        ∃ ind group, ms[i]? = some (.indc ind) ∧ b.inds[j]? = some (indRecordOf ind) ∧
          b.ctors[j]? = some group ∧ group.length = ind.ctors.size ∧
          ∀ (k : Nat) (ctor : Ixon.Constructor), ind.ctors[k]? = some ctor →
            ∃ ty, (storedReader cx owner c ms).read ctor.typ = .ok ty ∧
              group[k]? = some (ctorRecordOf ctor ty)) ∧
      (∀ (j : Nat) (ref : ConstRef Address), shape.recs[j]? = some ref →
        ∃ raw, storedRecursorAt cx ref = .ok raw ∧ b.recs[j]? = some (recRecordOf raw)) := by
  obtain ⟨sh, i₀, ind₀, rs, hs, h₀, hl, hk, hi, hc, hr, hb⟩ := storedBlockRecords_spec h
  obtain ⟨hcl, hca⟩ := mapped_at hc
  obtain ⟨hrl, hra⟩ := mapped_at hr
  rw [List.head?_eq_getElem?] at h₀
  have hp := (List.getElem?_eq_some_iff.mp h₀).1
  rw [hl] at hp
  have hf : sh.order[0]? = some i₀ := by
    have hf := Array.getElem?_eq_getElem hp
    obtain ⟨_, _, he⟩ := storedIndcs_at hl hf
    have heq := congrArg Prod.fst (Option.some.inj (he.symm.trans h₀))
    exact hf.trans (congrArg some heq)
  refine ⟨sh, i₀, hs, hf, hk, by simp [hi, hl], hcl.trans hl, by simp [hb, hrl], ?_, ?_⟩
  · intro j i hj
    obtain ⟨ind, hm, hx⟩ := storedIndcs_at hl hj
    obtain ⟨group, hg, hread⟩ := hca j _ hx
    obtain ⟨hlen, hall⟩ := ctorRecordsRead_spec hread
    exact ⟨ind, group, hm, by simp [hi, hx], hg, hlen, fun k ctor hkc =>
      hall k ctor (by simpa using hkc)⟩
  · intro j ref hj
    obtain ⟨raw, hraw, ha⟩ := hra j ref (by simpa using hj)
    exact ⟨raw, ha, by simp [hb, hraw]⟩

/-- Position-by-position correspondence, including both endpoints of the list. -/
def RowsAt {α β : Type} (xs : List α) (ys : List β) (P : α → β → Prop) : Prop :=
  ys.length = xs.length ∧
  ∀ (j : Nat) (x : α), xs[j]? = some x → ∃ y, ys[j]? = some y ∧ P x y

private theorem loop_rows {α β γ σ : Type} {f : α → σ → ReadM (ForInStep σ)}
    {xs : List α} {s out : σ} (h : forIn xs s f = .ok out)
    (acc : σ → List β) (emit : γ → List β) (P : α → γ → Prop)
    (step : ∀ x z q, f x z = .ok q →
      ∃ z' v, q = .yield z' ∧ acc z' = acc z ++ emit v ∧ P x v) :
    ∃ vs, acc out = acc s ++ vs.flatMap emit ∧ RowsAt xs vs P := by
  induction xs generalizing s with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h], by simp [RowsAt]⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨next, v, rfl, ha, hv⟩ := step x s q hq
    obtain ⟨vs, he, hl, hi⟩ := ih (s := next) h
    refine ⟨v :: vs, by simp [he, ha], by simp [hl], ?_⟩
    intro j a hj
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      exact ⟨v, rfl, hv⟩
    | succ j =>
      obtain ⟨y, hy, hp⟩ := hi j a hj
      exact ⟨y, hy, hp⟩

private theorem loop_rows_single {α β σ : Type} {f : α → σ → ReadM (ForInStep σ)}
    {xs : List α} {s out : σ} (h : forIn xs s f = .ok out)
    (acc : σ → List β) (P : α → β → Prop)
    (step : ∀ x z q, f x z = .ok q →
      ∃ z' v, q = .yield z' ∧ acc z' = acc z ++ [v] ∧ P x v) :
    ∃ vs, acc out = acc s ++ vs ∧ RowsAt xs vs P := by
  obtain ⟨vs, he, hp⟩ := loop_rows h acc (fun v => [v]) P step
  exact ⟨vs, by simpa using he, hp⟩

private theorem read_branch {α : Type} {p : Prop} [Decidable p] {x y : ReadM α} {v : α}
    (h : (if p then x else y) = .ok v) :
    (p ∧ x = .ok v) ∨ (¬p ∧ y = .ok v) := by
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

/-- The fields actually carried by the first declaration. Recursor indices are
computed from the four counts read from that recursor's record. -/
def BlockRead.bareBlock (rb : BlockRead md) : List (CInfo md) :=
  (rb.types.toList.map fun (cv, _, _) => .indInfo cv {}) ++
  (rb.ctors.toList.map fun (cv, nP, nF) => .ctorInfo cv nP nF) ++
  (rb.recs.toList.map fun (cv, r, rules) =>
    .recInfo cv (r.params + r.motives + r.minors + r.indices) (r.params + r.motives + r.minors) rules)

theorem lowerInductiveBare_block {rb : BlockRead md} {r : Read md}
    (h : lowerInductiveBare rb = .ok r) :
    r.decls = #[.indDecl rb.bareBlock rb.numParams] := by
  unfold lowerInductiveBare at h
  obtain ⟨r₀, h₀, h⟩ := bind_ok h
  split at h
  · cases h
  · cases h
    obtain ⟨nPd, types, ctors, ctorNames, recs⟩ := rb
    unfold lowerInductiveDeclsBare at h₀
    dsimp only at h₀
    split at h₀
    all_goals
      rcases read_branch h₀ with ⟨_, h₀⟩ | ⟨_, h₀⟩
      all_goals
        obtain ⟨_, _, h₀⟩ := bind_ok h₀
        obtain rfl := Except.ok.inj h₀
        rfl

def FormerReadAt (cx : Ctx md) (owner : Address) (mr : MemberReader md)
    (x : Nat × Ixon.Inductive) (row : CVal md × Nat × Nat) : Prop :=
  cx.memberKey (.member owner x.1) = .ok row.1.name ∧
  row.1.levelParams = List.range x.2.lvls.toNat ∧ mr.read x.2.typ = .ok row.1.type ∧
  row.2 = (x.2.params.toNat, x.2.indices.toNat)

def ConstructorReadAt (cx : Ctx md) (owner : Address) (mr : MemberReader md) (i nP : Nat)
    (x : Ixon.Constructor × Nat) (row : CVal md × Nat × Nat) : Prop :=
  x.1.cidx.toNat = x.2 ∧ x.1.isUnsafe = false ∧
  cx.memberKey (.ctor owner i x.2) = .ok row.1.name ∧
  row.1.levelParams = List.range x.1.lvls.toNat ∧ mr.read x.1.typ = .ok row.1.type ∧
  row.2 = (x.1.params.toNat, x.1.fields.toNat) ∧
  nP + x.1.fields.toNat = piTeleLen row.1.type

/-- Exact order, names and type readings in the arrays handed to the lowering.
The groups concatenate to the declaration's flat constructor array. -/
structure BareBlockReadAt (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) (shape : BlockShape) (rb : BlockRead md) : Prop where
  order : (storedIndcs shape ms).length = shape.order.size
  safe : ∀ x ∈ storedIndcs shape ms, x.2.isUnsafe = false ∧ x.2.params.toNat = rb.numParams
  first : ∃ i ind, (storedIndcs shape ms).head? = some (i, ind) ∧
    rb.numParams = ind.params.toNat ∧
    RowsAt shape.recs.toList rb.recs.toList (fun ref row =>
      ∃ entry, cx.index.recs[ref]? = some entry ∧
        readRecursor cx (List.range ind.lvls.toNat) ref entry = .ok row)
  types : RowsAt (storedIndcs shape ms) rb.types.toList
    (FormerReadAt cx owner (storedReader cx owner c ms))
  constructors : ∃ groups : List (List (CVal md × Nat × Nat)), rb.ctors.toList = groups.flatten ∧
    RowsAt (storedIndcs shape ms) groups (fun x group =>
      RowsAt x.2.ctors.toList.zipIdx group
        (ConstructorReadAt cx owner (storedReader cx owner c ms) x.1 rb.numParams))

/-- The bare reader visits every motive and constructor in order before
lowering the arrays to its unique block declaration. -/
theorem readInductiveBareDecls_indexed {r : Read md}
    (read : readInductiveBareDecls cx owner c ms = .ok r) :
    ∃ shape rb, blockShapeOf cx.index owner ms = some shape ∧
      BareBlockReadAt cx owner c ms shape rb ∧ lowerInductiveBare rb = .ok r ∧
      r.decls = #[.indDecl rb.bareBlock rb.numParams] := by
  unfold readInductiveBareDecls at read
  split at read
  case h_2 => cases read
  rename_i sh hs
  dsimp only at read
  rcases read_branch read with ⟨hlen, read⟩ | ⟨_, read⟩
  case inr => cases read
  split at read
  case h_2 => cases read
  rename_i i first hf
  rcases read_branch read with ⟨_, read⟩ | ⟨hsafe, read⟩
  case inl => cases read
  rcases read_branch read with ⟨hparams, read⟩ | ⟨_, read⟩
  case inr => cases read
  obtain ⟨types, ht, read⟩ := bind_ok read
  obtain ⟨cs, hc, read⟩ := bind_ok read
  obtain ⟨recs, hr, read⟩ := bind_ok read
  refine ⟨sh, _, hs, ?_, read, lowerInductiveBare_block read⟩
  rw [← Array.forIn_toList, Array.toList_filterMap] at ht hc
  change forIn (m := ReadM) (storedIndcs sh ms) _ _ = .ok types at ht
  change forIn (m := ReadM) (storedIndcs sh ms) _ _ = .ok cs at hc
  constructor
  · rw [beq_iff_eq, ← Array.length_toList, Array.toList_filterMap] at hlen
    exact hlen
  · intro x hx
    rw [← Array.any_toList, Array.toList_filterMap, List.any_eq_true] at hsafe
    rw [← Array.all_toList, Array.toList_filterMap, List.all_eq_true] at hparams
    exact ⟨Bool.eq_false_iff.mpr (fun hu => hsafe ⟨x, hx, hu⟩), eq_of_beq (hparams x hx)⟩
  · rw [← Array.getElem?_toList, Array.toList_filterMap] at hf
    refine ⟨i, first, ?_, rfl, ?_⟩
    · rw [List.head?_eq_getElem?]
      exact hf
    rw [← Array.forIn_toList] at hr
    obtain ⟨vs, he, hv⟩ := loop_rows_single hr Array.toList (fun ref row =>
        ∃ entry, cx.index.recs[ref]? = some entry ∧
          readRecursor cx (List.range first.lvls.toNat) ref entry = .ok row) (by
      intro ref z q hq
      split at hq
      · rename_i entry he
        obtain ⟨v, hv, hq⟩ := bind_ok hq
        exact ⟨_, v, (Except.ok.inj hq).symm, Array.toList_push, entry, he, hv⟩
      · cases hq)
    simp only [List.nil_append] at he
    exact he.symm ▸ hv
  · obtain ⟨vs, he, hv⟩ := loop_rows_single ht Array.toList
        (FormerReadAt cx owner (storedReader cx owner c ms)) (by
      intro x z q hq
      obtain ⟨key, hk, hq⟩ := bind_ok hq
      obtain ⟨ty, hty, hq⟩ := bind_ok hq
      exact ⟨_, (⟨key, List.range x.2.lvls.toNat, ty⟩, x.2.params.toNat, x.2.indices.toNat),
        (Except.ok.inj hq).symm, Array.toList_push, hk, rfl, hty, rfl⟩)
    simp only [List.nil_append] at he
    exact he.symm ▸ hv
  · obtain ⟨groups, hg, hp⟩ := loop_rows hc (fun z => z.1.toList) id
        (fun x group => RowsAt x.2.ctors.toList.zipIdx group
          (ConstructorReadAt cx owner (storedReader cx owner c ms) x.1 first.params.toNat)) (by
      intro x z q hq
      obtain ⟨out, ho, hq⟩ := bind_ok hq
      rw [← Array.forIn_toList, Array.toList_zipIdx] at ho
      obtain ⟨group, he, hv⟩ := loop_rows_single ho (fun s => s.1.toList)
          (ConstructorReadAt cx owner (storedReader cx owner c ms) x.1 first.params.toNat) (by
        intro y s u hu
        rcases read_branch hu with ⟨hi, hu⟩ | ⟨_, hu⟩
        case inr => cases hu
        rcases read_branch hu with ⟨_, hu⟩ | ⟨hs, hu⟩
        case inl => cases hu
        obtain ⟨key, hk, hu⟩ := bind_ok hu
        obtain ⟨ty, hty, hu⟩ := bind_ok hu
        rcases read_branch hu with ⟨hl, hu⟩ | ⟨_, hu⟩
        case inr => cases hu
        exact ⟨_, (⟨key, List.range y.1.lvls.toNat, ty⟩, y.1.params.toNat, y.1.fields.toNat),
          (Except.ok.inj hu).symm, Array.toList_push, eq_of_beq hi, by simpa using hs, hk, rfl,
          hty, rfl, eq_of_beq hl⟩)
      exact ⟨_, group, (Except.ok.inj hq).symm, he, hv⟩)
    exact ⟨groups, by simpa only [Array.toList_empty, List.nil_append, List.flatMap_id] using hg, hp⟩

/-- The first declaration of the primary record survives the append of twins. -/
theorem readRecordBare_inductive_indexed {st : State md} {r : Read md}
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (read : readRecordBare cx st owner c = .ok r) :
    ∃ shape rb, blockShapeOf cx.index owner ms = some shape ∧
      BareBlockReadAt cx owner c ms shape rb ∧
      r.decls.toList.head? = some (.indDecl rb.bareBlock rb.numParams) := by
  simp only [readRecordBare, info] at read
  split at read
  case isFalse h => exact (h inds).elim
  split at read
  · cases read
  obtain ⟨ri, hri, hfin⟩ := bind_ok read
  obtain ⟨r₀, h₀, rfl⟩ := readInductiveBare_ok hri
  obtain ⟨sh, rb, hs, hr, _, hd⟩ := readInductiveBareDecls_indexed h₀
  refine ⟨sh, rb, hs, hr, ?_⟩
  rcases finishInductiveRead_spec hfin with rfl | ⟨_, _, rfl⟩ <;> simp [hd]

private theorem flatten_at {α : Type} {groups : List (List α)} {j k : Nat}
    {g : List α} {v : α} (hj : groups[j]? = some g) (hk : g[k]? = some v) :
    groups.flatten[((groups.take j).map List.length).sum + k]? = some v := by
  induction groups generalizing j with
  | nil => simp at hj
  | cons a groups ih =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      simp only [List.flatten_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
      exact hk
    | succ j =>
      simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right ..)]
      simpa using ih hj

private theorem group_sizes {α β : Type} {xs : List α} {groups : List (List β)}
    {P : α → List β → Prop} (order : RowsAt xs groups P) (size : α → Nat)
    (counts : ∀ x g, P x g → g.length = size x) :
    groups.map List.length = xs.map size := by
  apply List.ext_getElem
  · simp [order.1]
  intro j h₁ h₂
  have hj : j < xs.length := by simpa using h₂
  obtain ⟨g, hg, hp⟩ := order.2 j _ (List.getElem?_eq_getElem hj)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  simpa using counts _ _ hp

/-- The offset of a constructor group depends only on the decoded members and
their motive order. Empty groups contribute no slots. -/
def ctorOffset (shape : BlockShape) (ms : Array Ixon.MutConst) (j : Nat) : Nat :=
  (((storedIndcs shape ms).take j).map (fun x => x.2.ctors.size)).sum

/-- The former and every constructor at motive position `j` agree with their
own stored fields, including the exact constructor type at the flat index. -/
theorem BareBlockReadAt.storedMember {rb : BlockRead md} {key : CName md}
    {b : BlockRecords md} (h : BareBlockReadAt cx owner c ms shape rb)
    (hs : blockShapeOf cx.index owner ms = some shape)
    (stored : storedBlockRecords cx owner c ms = .ok (key, b))
    {j i : Nat} (hj : shape.order[j]? = some i) :
    ∃ ind cv group, ms[i]? = some (.indc ind) ∧
      rb.types[j]? = some (cv, ind.params.toNat, ind.indices.toNat) ∧
      FormerReadAt cx owner (storedReader cx owner c ms) (i, ind)
        (cv, ind.params.toNat, ind.indices.toNat) ∧
      ind.isUnsafe = false ∧ ind.params.toNat = rb.numParams ∧
      b.inds[j]? = some (indRecordOf ind) ∧ b.ctors[j]? = some group ∧
      group.length = ind.ctors.size ∧
      ∀ (k : Nat) (ctor : Ixon.Constructor), ind.ctors[k]? = some ctor →
        ∃ cvC, rb.ctors[ctorOffset shape ms j + k]? =
            some (cvC, ctor.params.toNat, ctor.fields.toNat) ∧
          ConstructorReadAt cx owner (storedReader cx owner c ms) i rb.numParams
            (ctor, k) (cvC, ctor.params.toNat, ctor.fields.toNat) ∧
          group[k]? = some (ctorRecordOf ctor cvC.type) := by
  obtain ⟨sh, _, hs', _, _, _, _, _, hinds, _⟩ := storedBlockRecords_indexed stored
  obtain rfl := Option.some.inj (hs'.symm.trans hs)
  obtain ⟨ind, group, hm, hi, hg, hl, ha⟩ := hinds j i hj
  obtain ⟨ind', hm', hj'⟩ := storedIndcs_at h.order hj
  cases Option.some.inj (hm'.symm.trans hm)
  obtain ⟨⟨cv, fields⟩, hcv, hfr⟩ := h.types.2 j _ hj'
  have hf : fields = (ind.params.toNat, ind.indices.toNat) := hfr.2.2.2
  subst fields
  obtain ⟨hsafe, hparams⟩ := h.safe _ (List.mem_of_getElem? hj')
  refine ⟨_, cv, group, hm, by simpa using hcv, hfr, hsafe, hparams, hi, hg, hl, ?_⟩
  intro k ctor hk
  obtain ⟨ty, hty, hslot⟩ := ha k ctor hk
  obtain ⟨groups, he, hp⟩ := h.constructors
  have hsize := group_sizes hp (fun x => x.2.ctors.size) fun _ _ h => by simpa using h.1
  obtain ⟨g, hjg, hr⟩ := hp.2 j _ hj'
  have hzip : ind.ctors.toList.zipIdx[k]? = some (ctor, k) := by
    simp [List.getElem?_zipIdx, hk]
  obtain ⟨⟨cvC, counts⟩, hcvC, hc⟩ := hr.2 k _ hzip
  have hf' : counts = (ctor.params.toNat, ctor.fields.toNat) := hc.2.2.2.2.2.1
  subst counts
  have ht : ty = cvC.type := Except.ok.inj (hty.symm.trans hc.2.2.2.2.1)
  subst ty
  refine ⟨cvC, ?_, hc, hslot⟩
  rw [← Array.getElem?_toList, he]
  have hoff := flatten_at hjg hcvC
  rw [List.map_take, hsize, ← List.map_take] at hoff
  exact hoff

end Ix.Kernel.Reader
