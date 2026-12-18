module

public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.ClassGenScope
public import IxCK.Kernel.Verify.Inductives.GenRuleOpen
public import IxCK.Kernel.Verify.Inductives.ClassGenMinorSyn
import IxCK.Kernel.Verify.Inductives.GenDepth
import IxCK.Kernel.Verify.Inductives.GenRecScoped
public import IxCK.Kernel.Model.Inductives.GenRuleSyn

public section

/-!
# The generated rules' field domains

A generated rule `λ (prefix) (fields), minor fields ihs` opens every one
of its λs.  The prefix domains are the generated recursor type's.  The
field domains are the first `nF` domains of the rule's own minor premise
(`ClassGen.minorTy`), which is a prefix entry: its derivation, from the
recursor type's, lifted to the depth where the fields start, derives
them (`lamDomsOk_pre`).

The minor premise at the rule's slot is built for the FIRST constructor of
the slot's name (`ClassGen.prefixBinders_minor`).  It is the rule's own
because a class's constructor names are distinct (`genCtor_name_unique`):
a run has exactly as many minor slots as constructors (`hminors`), and
every minor slot is the one slot of some constructor's name, so two
constructors of one name would leave a slot short.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel (Env Expr Key ConstantVal BlockShape TargetMajor ClassGen ClassCtor ClassRead ClassSlot
  FEnv GenRecRun ClassCtorRun NestState ConstantInfo BinderMeta ScB ClassGenScoped closeLams
  closeTelescope LamDomsOk LamPiDoms StoreClosed)

/-! ## Counting -/

theorem length_filter_range_getD {α : Type} [Inhabited α] (q : α → Bool) :
    ∀ (l : List α), ((List.range l.length).filter (fun s => q (l.getD s default))).length =
      (l.filter q).length
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.filter_cons]
    have ih := length_filter_range_getD q l
    have hc : ((fun s => q ((a :: l).getD s default)) ∘ Nat.succ) = fun s => q (l.getD s default) := by
      funext s; simp
    have ih' : ((List.range l.length).filter (fun s => q (l[s]?.getD default))).length =
        (l.filter q).length := by simpa [List.getD_eq_getElem?_getD] using ih
    simp only [List.getD_cons_zero, hc]
    split <;> simp [ih']

theorem length_flatMap_range_getD {α β : Type} :
    ∀ (L : List (List α)) (f : Nat → Nat → β),
      ((List.range L.length).flatMap (fun c => (List.range (L.getD c []).length).map (f c))).length
        = (L.map List.length).sum
  | [], _ => rfl
  | a :: L, f => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.length_append, List.length_map, List.length_range, List.map_cons, List.sum_cons]
    have ih := length_flatMap_range_getD L (fun c => f (c + 1))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

/-! ## A class's constructor names are distinct -/

section Names

variable {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {fe₁ : FEnv md} {env₁ : Env md}
  {fe : FEnv md} {p : BlockShape md} {nb : Bool} {pos : NestState md} {cvTas : List (ConstantVal md)}
  {block : List (ConstantInfo md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

/-- Every constructor the run read has its run. -/
theorem genCtorRun_at (R : GenRecRun ops fe₁ env₁ fe p nb pos cvTas block ctorsAs out)
    {c j : Nat} {x : ClassCtor md} (hx : (R.ctors.getD c [])[j]? = some x) :
    ∃ cA, Nonempty (ClassCtorRun ops fe.env p (cvTas.map (·.type)) R.rd R.Ms c cA x) := by
  obtain ⟨hlC, hallC⟩ := Ix.Kernel.classesCtors_run R.hctors
  have hc : c < R.ctors.length := by
    refine Classical.byContradiction fun hc => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := R.ctors) (by omega)] at hx
    exact nomatch hx
  obtain ⟨xs, hxs, hcs⟩ := hallC c R.Ms[c] (List.getElem?_eq_getElem (by omega))
  rw [Nat.zero_add] at hcs
  obtain ⟨hlenX, hallX⟩ := Ix.Kernel.classCtorsOf_run hcs
  rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some] at hx
  have hj : j < R.Ms[c].ctors.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; omega
  obtain ⟨x', hx', ⟨CR⟩⟩ := hallX j _ (List.getElem?_eq_getElem hj)
  obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
  exact ⟨_, ⟨CR⟩⟩

/-- The slot a constructor's name reads, if any. -/
@[expose] def ctorSlotOf (rd : ClassRead md) (ctors : List (List (ClassCtor md))) (q : Nat × Nat) :
    Option Nat :=
  ((ctors.getD q.1 [])[q.2]?).bind fun y =>
    match Ix.Kernel.classMinorSlot (m := Ix.Kernel.CheckM md) rd q.1 y.cv.name with
    | .ok (s, _) => some s
    | .error _ => none

/-- **Two constructors of one class with one name are one.** -/
theorem genCtor_name_unique (R : GenRecRun ops fe₁ env₁ fe p nb pos cvTas block ctorsAs out)
    (hg : ClassGenScoped R.g) {c i i' : Nat} {x x' : ClassCtor md}
    (hx : (R.ctors.getD c [])[i]? = some x) (hx' : (R.ctors.getD c [])[i']? = some x')
    (hn : x.cv.name = x'.cv.name) : i = i' := by
  refine Classical.byContradiction fun hii => ?_
  let Pos : List (Nat × Nat) := (List.range R.ctors.length).flatMap
    (fun c => (List.range (R.ctors.getD c []).length).map (fun j => (c, j)))
  let S : List Nat := (List.range R.rd.slots.length).filter
    (fun s => (R.rd.slots.getD s default).isMinor)
  have hPos : ∀ c j y, (R.ctors.getD c [])[j]? = some y → (c, j) ∈ Pos := by
    intro c j y hy
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    have hc : c < R.ctors.length := by
      refine Classical.byContradiction fun hc => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj
      simp at hj
    exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  have hSlen : S.length = Pos.length := by
    have h1 := length_filter_range_getD ClassSlot.isMinor R.rd.slots
    have h2 := length_flatMap_range_getD R.ctors (fun c j => (c, j))
    simp only [S, Pos, h1, h2]
    exact R.hminors
  have hSnd : S.Nodup := List.nodup_range.filter _
  have hf : ctorSlotOf R.rd R.ctors (c, i) = ctorSlotOf R.rd R.ctors (c, i') := by
    simp only [ctorSlotOf, hx, hx', Option.bind_some, hn]
  have hsub : S ⊆ (Pos.erase (c, i')).filterMap (ctorSlotOf R.rd R.ctors) := by
    intro s hs
    obtain ⟨hsl, hmin⟩ := List.mem_filter.mp hs
    have hsl := List.mem_range.mp hsl
    have hgd : R.rd.slots.getD s default = R.rd.slots[s] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl]; rfl
    rw [hgd] at hmin
    generalize hsS : R.rd.slots[s] = sl at hmin
    cases sl with
    | motive _ => exact nomatch hmin
    | minor c0 C0 ihs0 =>
      have hsS' : R.g.slots[s]? = some (.minor c0 C0 ihs0) := by
        show R.rd.slots[s]? = _
        rw [List.getElem?_eq_getElem hsl, hsS]
      obtain ⟨x0, -, hfx, -, -⟩ := Ix.Kernel.ClassGen.prefixBinders_minor hg hsS'
      have hmem := List.mem_of_find?_eq_some hfx
      have hname : x0.cv.name = C0 := by simpa using List.find?_some hfx
      obtain ⟨j0, hj0, hx0⟩ := List.getElem_of_mem hmem
      have hx0' : (R.ctors.getD c0 [])[j0]? = some x0 := by
        show (R.g.ctors.getD c0 [])[j0]? = some x0
        rw [List.getElem?_eq_getElem hj0, hx0]
      obtain ⟨cA, ⟨CR⟩⟩ := genCtorRun_at R hx0'
      have hcv : x0.cv = cA.1 := by rw [CR.hx]
      have hsl0 := CR.hslot
      rw [← hcv, hname] at hsl0
      obtain ⟨rfl, -⟩ := Ix.Kernel.classMinorSlot_unique hsl0 s ihs0
        (by rw [List.getElem?_eq_getElem hsl, hsS])
      have hf0 : ctorSlotOf R.rd R.ctors (c0, j0) = some CR.s := by
        simp only [ctorSlotOf, hx0', Option.bind_some, hname, hsl0]
      refine List.mem_filterMap.mpr ?_
      by_cases hq : (c0, j0) = (c, i')
      · refine ⟨(c, i), (List.mem_erase_of_ne (by simpa using hii)).mpr (hPos c i x hx), ?_⟩
        rw [hf, ← hq, hf0]
      · exact ⟨(c0, j0), (List.mem_erase_of_ne hq).mpr (hPos c0 j0 x0 hx0'), hf0⟩
  have hle := hSnd.length_le_of_subset hsub
  have hle2 := List.length_filterMap_le (ctorSlotOf R.rd R.ctors) (Pos.erase (c, i'))
  have hmem' := hPos c i' x' hx'
  rw [List.length_erase_of_mem hmem'] at hle2
  have hpos : 0 < Pos.length := List.length_pos_of_mem hmem'
  omega

/-- The first constructor of a class with a constructor's name is that
constructor. -/
theorem genCtor_find (R : GenRecRun ops fe₁ env₁ fe p nb pos cvTas block ctorsAs out)
    (hg : ClassGenScoped R.g) {c : Nat} {x y : ClassCtor md} (hx : x ∈ R.g.ctors.getD c [])
    (hy : (R.g.ctors.getD c []).find? (·.cv.name == x.cv.name) = some y) : y = x := by
  have hname : y.cv.name = x.cv.name := by simpa using List.find?_some hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨i', hi', hyi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hy)
  have h := genCtor_name_unique R hg (List.getElem?_eq_getElem hi')
    (List.getElem?_eq_getElem hi) (by rw [hyi]; exact hname)
  subst h
  exact hyi.symm

end Names

/-! ## The rule's opened domains -/

section Doms

variable {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {fe₁ : FEnv md} {env₁ : Env md}
  {fe : FEnv md} {p : BlockShape md} {nb : Bool} {pos : NestState md} {cvTas : List (ConstantVal md)}
  {block : List (ConstantInfo md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

/-- The generated rule's body is scoped where its λs end. -/
theorem genRuleBody_scb {g : ClassGen md} (hg : ClassGenScoped g)
    {recOf : Nat → Option (Key md)} {rlvls : List Ix.Kernel.Level} {c : Nat} {x : ClassCtor md}
    (hx : x ∈ g.ctors.getD c []) {s : Nat} {fvs : List (Expr md)} {res : Expr md}
    {ws ihs : List (Expr md)}
    (hop : Ix.Kernel.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    (hws : Ix.Kernel.targetPiDomsWith fvs x.tyN = some ws)
    (hsl : s < g.slots.length)
    (hihl : ihs.length = x.recs.length)
    (hihs : ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
        ∃ (xs idx : List (Expr md)) (r : Key md) (ih : (Expr md)), ihs[l]? = some ih ∧
          g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) ∧
          recOf q.2.1 = some r ∧
          ih = closeLams (xs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
              [Expr.mkAppN (fvs.getD q.1 default) xs]))) :
    ScB (g.pre.length + x.nF) (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)) := by
  obtain ⟨hpl, -⟩ := Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre
  have htyD : ScB g.pre.length x.tyD := (hg.tyD c x hx).mono (by omega)
  obtain ⟨hfl, hfvs, -⟩ := ScB.openPis hop htyD
  have hfvS : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hxe], hty⟩
  have hihB : ∀ ih ∈ ihs, ScB (g.pre.length + x.nF) ih := by
    intro ih hmem
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨xs, idx, r, ih, hih, hparts, -, hihE⟩ := hihs l q hq
    rw [List.getElem?_eq_getElem hl] at hih
    obtain rfl := Option.some.inj hih
    obtain ⟨i, t, tele⟩ := q
    obtain ⟨hi, -⟩ := Ix.Kernel.ClassGen.recs_mem (List.mem_of_getElem? hq)
    have hw : ScB (g.pre.length + x.nF) (ws.getD i default) :=
      ScB.targetPiDomsWith_getD hws ((hg.tyN c x hx).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact ScB.fvar (by omega) hty) (by omega)
    obtain ⟨hxl, hxs, hidx⟩ := Ix.Kernel.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
    rw [hihE]
    refine ScB.of_closeLams (fun k nd hk => ?_) ?_
    · rw [List.getElem?_map] at hk
      cases hxk : xs[k]? with
      | none => rw [hxk] at hk; exact nomatch hk
      | some xk =>
        rw [hxk] at hk
        obtain rfl := (Option.some.inj hk).symm
        obtain ⟨ty', hxe, hty'⟩ := hxs k xk hxk
        exact ScB.binder g hxe hty'
    · rw [List.length_map, hxl]
      refine ScB.mkAppN (ScB.const _ _ _) fun b hb => ?_
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
          obtain ⟨T, hT, hTs⟩ := genPvars_scoped hg k _ (List.getElem?_eq_getElem hk)
          rw [genPvars_length] at hk
          rw [hT]
          exact ScB.fvar (by omega) hTs
        · exact hidx b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        obtain ⟨ty, hfe, hty⟩ := hfvS i hi
        rw [hfe]
        refine ScB.mkAppN (ScB.fvar (by omega) hty) fun b hb => ?_
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨ty', hxe, hty'⟩ := hxs k _ (List.getElem?_eq_getElem hk)
        rw [hxe]
        exact ScB.fvar (by omega) hty'
  refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem hk)
    rw [hxe]; exact ScB.fvar (by omega) hty
  · exact hihB a ha

open Ix.Kernel.Rules in
/-- **Every λ of a generated rule opens a derived domain**: the prefix's,
as the domains of a derived ∀-telescope over the same prefix (the
generated recursor type); the fields', as the first domains of the rule's
own minor premise, a prefix entry. -/
theorem genRule_lamDomsOk {envC : Env md}
    (R : GenRecRun ops fe₁ env₁ fe p nb pos cvTas block ctorsAs out)
    (hg : ClassGenScoped R.g) (hSC : StoreClosed envC)
    {recOf : Nat → Option (Key md)} {rlvls : List Ix.Kernel.Level} {c : Nat} {x : ClassCtor md}
    (hx : x ∈ R.g.ctors.getD c []) {gen : Expr md}
    (hgen : Ix.Kernel.classGenRule R.g recOf rlvls c x = some gen)
    {Y : List ((Expr md) × BinderMeta)} {B eP tP : Expr md}
    (hY : eP = closeTelescope (R.g.pre ++ Y) 0 B) (hP : Infer envC .full 0 eP tP) :
    LamDomsOk envC (R.g.pre.length + x.nF) 0 gen := by
  obtain ⟨s, fvs, res, ws, ihs, hslot, hsl, hop, hws, hgenE, hihl, hihs⟩ := classGenRule_spec hgen
  obtain ⟨hpl, hpre⟩ := Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre
  have htyD : ScB R.g.pre.length x.tyD := (hg.tyD c x hx).mono (by omega)
  obtain ⟨hfl, -, -⟩ := ScB.openPis hop htyD
  -- the rule's slot, and the minor premise its prefix entry is
  have hsS : R.g.slots[s]? = some (.minor c x.cv.name
      (match R.g.slots.getD s default with | .minor _ _ ihs0 => ihs0 | _ => [])) := by
    unfold genSlotOf at hslot
    have hpr := List.find?_some hslot
    rw [List.getElem?_eq_getElem hsl]
    have hgd : R.g.slots.getD s default = R.g.slots[s] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl]; rfl
    rw [hgd] at hpr ⊢
    revert hpr
    cases R.g.slots[s] with
    | minor c' C' ihs0 =>
      intro hpr
      simp only [Bool.and_eq_true, beq_iff_eq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      rfl
    | motive _ => intro hpr; exact nomatch hpr
  obtain ⟨x', T, hfx, hmin, hpreT⟩ := Ix.Kernel.ClassGen.prefixBinders_minor hg hsS
  have hxx : x' = x := genCtor_find R hg hx hfx
  subst x'
  have hTs : ScB (R.g.nP + s) T := Ix.Kernel.ClassGen.minorTy_scoped hg hsS hx rfl hmin
  -- the same minor premise at the rule's prefix
  obtain ⟨⟨sc, hsc, hmc⟩, hmt⟩ := hg.order s c x.cv.name _ hsS
  have hminR : R.g.minorTy c x R.g.pre.length = some T := by
    have hd := Ix.Kernel.ClassGen.minorTy_depth (d₀ := R.g.nP + s)
      (Ix.Kernel.Expr.fvarsBelow_mono (by omega) (hg.tyD c x hx).1.fvarsBelow)
      (Ix.Kernel.Expr.fvarsBelow_mono (by omega) (hg.tyN c x hx).1.fvarsBelow)
      (fun e he => Ix.Kernel.Expr.fvarsBelow_mono (by omega) (hg.ds c e he).1.fvarsBelow)
      (fun t ht => by
        rcases ht with rfl | ⟨i, tele, hmem⟩
        · rw [hmc]; simp only [Option.getD_some]; omega
        · obtain ⟨hi, hk⟩ := Ix.Kernel.ClassGen.recs_mem hmem
          obtain ⟨st, hst, hmt'⟩ := hmt x hx rfl t tele (Ix.Kernel.ClassField.mem_of_getD hk)
          rw [hmt']; simp only [Option.getD_some]; omega)
      hTs.1.fvarsBelow hmin (R.g.pre.length - (R.g.nP + s))
    rwa [show R.g.nP + s + (R.g.pre.length - (R.g.nP + s)) = R.g.pre.length by omega] at hd
  obtain ⟨fvs', res', ws', ihs', hop', -, -, -, hTE⟩ := Ix.Kernel.ClassGen.minorTy_unfold hminR
  obtain ⟨hf1, hr1⟩ := Prod.mk.inj (Option.some.inj (hop'.symm.trans hop))
  subst fvs' res'
  -- the pieces are bounded
  have hPb : ∀ b ∈ R.g.pre, b.1.looseBVarsBounded 0 = true := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    exact (hpre k _ (List.getElem?_eq_getElem hk)).2
  have hXb : ∀ b ∈ fvs.map R.g.binder, b.1.looseBVarsBounded 0 = true := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    exact (ScB.openPis_binders (fun _ => rfl) hop htyD k _ (List.getElem?_eq_getElem hk)).2
  have hBb := (genRuleBody_scb hg hx hop hws hsl hihl hihs).2
  have hpreD : LamDomsOk envC R.g.pre.length 0
      (closeLams (R.g.pre ++ fvs.map R.g.binder) 0 (Expr.mkAppN (R.g.slotVar s) (fvs ++ ihs))) :=
    LamDomsOk.of_pi _ 0 (LamPiDoms.close_append R.g.pre _ Y 0 _ B) (hY ▸ hP)
  have hLP : LamPiDoms x.nF (closeLams (fvs.map R.g.binder) (0 + R.g.pre.length)
      (Expr.mkAppN (R.g.slotVar s) (fvs ++ ihs))) T := by
    rw [hTE, Nat.zero_add]
    have h := LamPiDoms.close_append (fvs.map R.g.binder) [] ihs' R.g.pre.length
      (Expr.mkAppN (R.g.slotVar s) (fvs ++ ihs))
      (Expr.mkAppN (R.g.motVar c) (res.getAppArgs.drop (R.g.cls.getD c default).nPc ++
        [Expr.mkAppN (.const x.cv.name (R.g.cls.getD c default).lvls)
          ((R.g.cls.getD c default).ds ++ fvs)]))
    rwa [List.append_nil, List.length_map, hfl] at h
  rw [hgenE]
  exact Ix.Kernel.lamDomsOk_pre hSC (R.g.nP + s) R.g.pre 0 _ _
    (fun k b hk => by simpa using (hpre k b hk).1) hPb hXb hBb hpreD
    (by rw [hpreT]; rfl) hLP

end Doms

end Ix.Kernel.Model
