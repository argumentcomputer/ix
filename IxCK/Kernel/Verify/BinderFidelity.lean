module

public import IxCK.Kernel.Semantics.DeclRun
public import IxCK.Kernel.Verify.InferLemmas
public import IxCK.Kernel.Verify.PropWhen
import IxCK.Kernel.Verify.Knot

@[expose] public section

/-! # Binder data of verified inference

The subject is the checked annotation. A lambda chain checks the body type's
sort at the leaf and compares adjacent data at the other binders. Each outer
codomain is a Pi, whose sort has the same zero-ness as its codomain's sort. -/

namespace Ix.Kernel

variable {md : Mode} {env : Env md} {F d : Nat} {dom body result : Expr md} {m : BinderMeta}

/-- The semantic reading of a binder at every level assignment. -/
def ReadsSort (pw : PropWhen) (v : Level) : Prop :=
  ∀ φ, pw.holds φ = (Level.eval φ v == 0)

theorem readsSort_iff {pw : PropWhen} {v : Level} :
    ReadsSort pw v ↔ pw = Level.zeronessOf v := by
  constructor
  · intro h
    exact PropWhen.eq_of_holds fun φ => (h φ).trans (PropWhen.zeronessOf_sound φ v).symm
  · rintro rfl
    exact fun φ => PropWhen.zeronessOf_sound φ v

theorem ReadsSort.regime_eq {pw : PropWhen} {v : Level} (h : ReadsSort pw v)
    (φ : LevelParam → Nat) : regime φ pw = if Level.eval φ v = 0 then 0 else 1 := by
  simp only [regime, h φ, beq_iff_eq]

theorem ReadsSort.instantiate {pw : PropWhen} {v : Level} (h : ReadsSort pw v)
    (ks : List LevelParam) (vs : List Level) :
    ReadsSort (Level.substPW ks vs pw) (Level.subst ks vs v) := by
  intro φ
  rw [Level.holds_substPW, Level.eval_subst, h]

theorem ReadsSort.imax {pw : PropWhen} {v : Level} (h : ReadsSort pw v) (u : Level) :
    ReadsSort pw (.imax u v) :=
  readsSort_iff.mpr ((readsSort_iff (v := v)).mp h)

theorem inferTypeCore_forall_datum
    (h : inferTypeCore .verified env (F + 1) d (.forallE dom body m) = .ok result) :
    ∃ bt v, inferTypeCore .verified env F (d+1) (body.instantiate1 (.fvar d dom)) = .ok bt ∧
      ensureSortCore .verified env F (d+1) bt = .ok v ∧ m.pw = Level.zeronessOf v ∧
      ∀ φ, m.pw.holds φ = (Level.eval φ v == 0) := by
  obtain ⟨_, _, bt, v, _, _, hb, hs, hz, _⟩ := inferTypeCore_forall_inv h
  exact ⟨bt, v, hb, hs, (hz rfl).symm, readsSort_iff.mpr (hz rfl).symm⟩

/-- A lambda's domain sort and reconstructed codomain sort. Each step records
the actual opened inference, including its returned Pi type. Only the leaf
uses inferTypeIO. A chain step reconstructs the inner Pi sort via imax. -/
inductive LambdaSort (env : Env md) :
    Nat → Nat → Expr md → Expr md → BinderMeta → Expr md → Level → Level → Prop where
  | leaf {f d : Nat} {a b atype bt btt : Expr md} {m : BinderMeta} {u v : Level}
      (ha : inferTypeCore .verified env f d a = .ok atype)
      (hu : whnf .verified env f d atype = .ok (.sort u))
      (hb : inferTypeCore .verified env f (d+1) (b.instantiate1 (.fvar d a)) = .ok bt)
      (last : b.isLam = false)
      (hi : inferTypeIO .verified env f (d+1) bt = .ok btt)
      (hv : whnf .verified env f (d+1) btt = .ok (.sort v))
      (datum : Level.zeronessOf v = m.pw) :
      LambdaSort env (f+1) d a b m (.forallE a (bt.abstract1 d) m) u v
  | chain {f d : Nat} {a a' b atype bt : Expr md} {m m' : BinderMeta} {u u' v : Level}
      (ha : inferTypeCore .verified env f d a = .ok atype)
      (hu : whnf .verified env f d atype = .ok (.sort u))
      (hb : inferTypeCore .verified env f (d+1)
        ((Expr.lam a' b m').instantiate1 (.fvar d a)) = .ok bt)
      (copy : m.pw = m'.pw)
      (inner : LambdaSort env f (d+1) (a'.instantiate1 (.fvar d a))
        (b.instantiate1 (.fvar d a) 1) m' bt u' v) :
      LambdaSort env (f+1) d a (.lam a' b m') m (.forallE a (bt.abstract1 d) m) u (.imax u' v)

theorem LambdaSort.datum {u v : Level}
    (h : LambdaSort env F d dom body m result u v) : m.pw = Level.zeronessOf v := by
  induction h with
  | leaf _ _ _ _ _ _ hz => exact hz.symm
  | chain _ _ _ copy _ ih => exact copy.trans ih

theorem inferTypeCore_lam_sort
    (h : inferTypeCore .verified env F d (.lam dom body m) = .ok result) :
    ∃ u v, LambdaSort env F d dom body m result u v := by
  induction F generalizing d dom body m result with
  | zero => rw [inferTypeCore_zero] at h; exact nomatch h
  | succ f ih =>
    obtain ⟨_, u, bt, ha, hu, hb, hleaf, hchain, rfl⟩ := inferTypeCore_lam_inv h
    by_cases last : body.isLam = false
    · obtain ⟨_, v, hi, hv, hz⟩ := hleaf rfl last
      exact ⟨u, v, .leaf ha hu hb last hi hv hz⟩
    · obtain ⟨a', b, m', rfl⟩ : ∃ a' b m', body = .lam a' b m' := by
        cases body <;> simp_all only [Expr.isLam, not_true_eq_false]
        exact ⟨_, _, _, rfl⟩
      have hinner : inferTypeCore .verified env f (d+1)
          (.lam (a'.instantiate1 (.fvar d dom)) (b.instantiate1 (.fvar d dom) 1) m') =
          .ok bt := hb
      obtain ⟨u', v, inner⟩ := ih hinner
      exact ⟨u, .imax u' v, .chain ha hu hb (hchain rfl m'.pw rfl) inner⟩

theorem inferTypeCore_lam_datum
    (h : inferTypeCore .verified env F d (.lam dom body m) = .ok result) :
    ∃ u v, LambdaSort env F d dom body m result u v ∧
      m.pw = Level.zeronessOf v ∧ ∀ φ, m.pw.holds φ = (Level.eval φ v == 0) := by
  obtain ⟨u, v, trace⟩ := inferTypeCore_lam_sort h
  exact ⟨u, v, trace, trace.datum, readsSort_iff.mpr trace.datum⟩

/-- At a fixed domain and body, changing fuel or the other metadata cannot
make two different Pi data pass the verified check. -/
theorem inferTypeCore_forall_datum_unique {F' : Nat} {m' : BinderMeta} {result' : Expr md}
    (h : inferTypeCore .verified env F d (.forallE dom body m) = .ok result)
    (h' : inferTypeCore .verified env F' d (.forallE dom body m') = .ok result') :
    m.pw = m'.pw := by
  have hf : F ≤ max F F' + 1 := Nat.le.step (Nat.le_max_left _ _)
  have hf' : F' ≤ max F F' + 1 := Nat.le.step (Nat.le_max_right _ _)
  obtain ⟨bt, v, hb, hs, hz, _⟩ := inferTypeCore_forall_datum (inferTypeCore_mono hf h)
  obtain ⟨bt', v', hb', hs', hz', _⟩ := inferTypeCore_forall_datum (inferTypeCore_mono hf' h')
  obtain rfl := Except.ok.inj (hb.symm.trans hb')
  obtain rfl := Except.ok.inj (hs.symm.trans hs')
  exact hz.trans hz'.symm

/-- Adjacent lambda data have to agree. At the leaf, two successful calls
must have computed the same sort for the inferred type. -/
theorem inferTypeCore_lam_datum_unique {F' : Nat} {m' : BinderMeta} {result' : Expr md}
    (h : inferTypeCore .verified env F d (.lam dom body m) = .ok result)
    (h' : inferTypeCore .verified env F' d (.lam dom body m') = .ok result') :
    m.pw = m'.pw := by
  have hf : F ≤ max F F' + 1 := Nat.le.step (Nat.le_max_left _ _)
  have hf' : F' ≤ max F F' + 1 := Nat.le.step (Nat.le_max_right _ _)
  obtain ⟨_, _, _, _, _, hb, leaf, chain, _⟩ := inferTypeCore_lam_inv (inferTypeCore_mono hf h)
  obtain ⟨_, _, _, _, _, hb', leaf', chain', _⟩ := inferTypeCore_lam_inv (inferTypeCore_mono hf' h')
  cases hp : body.lamPw with
  | some pw => exact (chain rfl pw hp).trans (chain' rfl pw hp).symm
  | none =>
    have last : body.isLam = false := by
      cases body <;> simp_all only [Expr.lamPw, Expr.isLam, reduceCtorEq]
    obtain rfl := Except.ok.inj (hb.symm.trans hb')
    obtain ⟨_, _, hi, hw, hz⟩ := leaf rfl last
    obtain ⟨_, _, hi', hw', hz'⟩ := leaf' rfl last
    obtain rfl := Except.ok.inj (hi.symm.trans hi')
    obtain rfl := Expr.sort.inj (Except.ok.inj (hw.symm.trans hw'))
    exact hz.symm.trans hz'

/-- A path of full inference calls on the checked subject. It is determined
by syntax alone, so no child success is a premise of the fidelity statement.
An opened variable is a leaf, just as in inferBody. -/
inductive InferencePath (fuel depth : Nat) (root : Expr md) :
    Nat → Nat → Expr md → Prop where
  | rootCall : InferencePath fuel depth root fuel depth root
  | appFn {f d : Nat} {g a : Expr md}
      (p : InferencePath fuel depth root (f+1) d (.app g a)) :
      InferencePath fuel depth root f d g
  | appArg {f d : Nat} {g a : Expr md}
      (p : InferencePath fuel depth root (f+1) d (.app g a)) :
      InferencePath fuel depth root f d a
  | forallDom {f d : Nat} {a b : Expr md} {m : BinderMeta}
      (p : InferencePath fuel depth root (f+1) d (.forallE a b m)) :
      InferencePath fuel depth root f d a
  | forallBody {f d : Nat} {a b : Expr md} {m : BinderMeta}
      (p : InferencePath fuel depth root (f+1) d (.forallE a b m)) :
      InferencePath fuel depth root f (d+1) (b.instantiate1 (.fvar d a))
  | lamDom {f d : Nat} {a b : Expr md} {m : BinderMeta}
      (p : InferencePath fuel depth root (f+1) d (.lam a b m)) :
      InferencePath fuel depth root f d a
  | lamBody {f d : Nat} {a b : Expr md} {m : BinderMeta}
      (p : InferencePath fuel depth root (f+1) d (.lam a b m)) :
      InferencePath fuel depth root f (d+1) (b.instantiate1 (.fvar d a))
  | proj {f d i : Nat} {sn : Key md} {e : Expr md}
      (p : InferencePath fuel depth root (f+1) d (.proj sn i e)) :
      InferencePath fuel depth root f d e

variable {root : Expr md}

theorem InferencePath.run {f depth : Nat} {e : Expr md}
    (p : InferencePath F d root f depth e)
    (h : inferTypeCore .verified env F d root = .ok result) :
    ∃ t, inferTypeCore .verified env f depth e = .ok t := by
  induction p with
  | rootCall => exact ⟨_, h⟩
  | appFn _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, hf, _⟩ := inferTypeCore_app_inv ht
    exact ⟨_, hf⟩
  | appArg _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := inferTypeCore_app_inv ht
    exact ⟨_, ha⟩
  | forallDom _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, ha, _⟩ := inferTypeCore_forall_inv ht
    exact ⟨_, ha⟩
  | forallBody _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, _, _, hb, _⟩ := inferTypeCore_forall_inv ht
    exact ⟨_, hb⟩
  | lamDom _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, ha, _⟩ := inferTypeCore_lam_inv ht
    exact ⟨_, ha⟩
  | lamBody _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, _, hb, _⟩ := inferTypeCore_lam_inv ht
    exact ⟨_, hb⟩
  | proj _ ih =>
    obtain ⟨_, ht⟩ := ih
    obtain ⟨_, _, _, _, _, he, _⟩ := inferTypeCore_proj_inv ht
    exact ⟨_, he⟩

/-- The checked binder data identify codomain zero-ness at all assignments.
Projections retain the structure key from the subject and the actual table slot. -/
structure BinderFidelity (env : Env md) (fuel depth : Nat) (root : Expr md) : Prop where
  run : ∃ result, inferTypeCore .verified env fuel depth root = .ok result
  forallE : ∀ {f d : Nat} {a b : Expr md} {m : BinderMeta},
    InferencePath fuel depth root (f+1) d (.forallE a b m) →
    ∃ t bt v, inferTypeCore .verified env (f+1) d (.forallE a b m) = .ok t ∧
      inferTypeCore .verified env f (d+1) (b.instantiate1 (.fvar d a)) = .ok bt ∧
      ensureSortCore .verified env f (d+1) bt = .ok v ∧ ReadsSort m.pw v
  lam : ∀ {f d : Nat} {a b : Expr md} {m : BinderMeta},
    InferencePath fuel depth root f d (.lam a b m) →
    ∃ t u v, inferTypeCore .verified env f d (.lam a b m) = .ok t ∧
      LambdaSort env f d a b m t u v ∧ ReadsSort m.pw v
  proj : ∀ {f d i : Nat} {sn : Key md} {e : Expr md},
    InferencePath fuel depth root (f+1) d (.proj sn i e) →
    ∃ t te us entry, inferTypeCore .verified env f d e = .ok t ∧
      whnf .verified env f d t = .ok te ∧ te.getAppFn = .const sn us ∧
      env.findProj? sn i = some entry ∧
      inferTypeCore .verified env (f+1) d (.proj sn i e) = .ok (entry.typeAt us te.getAppArgs e)

theorem inferTypeCore_binderFidelity
    (h : inferTypeCore .verified env F d root = .ok result) :
    BinderFidelity env F d root where
  run := ⟨_, h⟩
  forallE p := by
    obtain ⟨_, ht⟩ := p.run h
    obtain ⟨_, _, hb, hs, _, hr⟩ := inferTypeCore_forall_datum ht
    exact ⟨_, _, _, ht, hb, hs, hr⟩
  lam p := by
    obtain ⟨_, ht⟩ := p.run h
    obtain ⟨_, _, trace, _, hr⟩ := inferTypeCore_lam_datum ht
    exact ⟨_, _, _, ht, trace, hr⟩
  proj p := by
    obtain ⟨_, ht⟩ := p.run h
    obtain ⟨_, _, _, _, _, he, hw, hk, hslot, _, _, _, rfl, rfl⟩ := inferTypeCore_proj_inv ht
    exact ⟨_, _, _, _, he, hw, hk, hslot, ht⟩

namespace Semantics

theorem ConstantValRun.binderFidelity {cv : ConstantVal md} {ty : Expr md}
    (h : ConstantValRun .verified F env cv ty) :
    BinderFidelity env F 0 ty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
  exact inferTypeCore_binderFidelity hi

/-- The inspected term is the annotation checked by inference. A theorem's
raw proof may retain different metadata when the environment stores it. -/
theorem ValueFrontRun.binderFidelity {cv : ConstantVal md} {val ty val' : Expr md}
    (h : ValueFrontRun .verified F env cv val ty val') :
    BinderFidelity env F 0 val' := by
  obtain ⟨_, _, _, _, _, _, hi, _⟩ := h
  exact inferTypeCore_binderFidelity hi

end Semantics

end Ix.Kernel
