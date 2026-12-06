import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Own.Plain.Proof.Owned.Reset

/-! # Deep uniqueness (`dun ⊆ uniq`), static deep drop, and semantic `@[no_rc]` proofs (O2)

Proves the core heap and semantic theorems for deep uniqueness:
* **Heap invariant (`DeepUniqVal`)**: every heap cell reachable from `v` is `.live 1 .dyn` with
  zero external owners (`external k = 0`), valid `ImmUniq` zero-arity leaves, and `UniqVal` at
  the root (`DeepUniqVal.toUniqVal`). Under `Balance H external owned`, every field of a
  deep-unique cell is pairwise disjoint, appears once in the parent's fields, has zero other
  heap edges or owned tokens (`DeepUniqVal.field_disjoint`), and stays `DeepUniqVal` after
  `reset` shell replacement and dead-field release (`DeepUniqVal.reset_field_after_drop`).
* **Construction (`DeepUniqVal.alloc`, `DeepUniqVal.reuse`)**: fresh constructor allocation and
  static-unique slot reuse from `DeepUniqVal` field values produce a `DeepUniqVal` cell.
* **T1-Drop (`deepUniq_dropAll_pureFree`, `deepUniq_leaf_freeOne`)**: executing `Rc.dropAll` on
  any `DeepUniqVal` value satisfies `PureFreeDrop` — visiting only `.live 1 .dyn` cells (zero
  shared-count decrements, zero static/immortal hits), freeing every reachable cell while leaving
  all non-reachable cells untouched. On leaf cells (all fields immediate), `Rc.dropAll` reduces
  to a single `setCell H l .dead` (matching `Rt.Rc.Gen.freeLeaf`).
* **T3 (`checkNoRcCode_sound_parts`, `checkSemanticNoRc_sound`)**: every function accepted by
  `checkSemanticNoRc` has zero `.inc`, zero `.ensureUnique`, only static-unique
  `reset`/`reuse`/`dropSlot`, closed `@[no_rc]` call graph, every `.dec x` on a `dun` variable
  (so every drop executes `PureFreeDrop`), and honours all written `@borrowed`/`@unique`
  contracts (`writtenHonoured_spec`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Fir (Var)

/-! ## Section 1: Reachability from a value and `DeepUniqVal` -/

/-- Location `k` is reachable from runtime value `v` by zero or more live-cell field edges in `H`.
`v` is a parameter so induction on `ReachFromVal H v k` works directly on concrete values `.loc l`. -/
inductive ReachFromVal (H : Heap nc) (v : RVal) : Nat → Prop where
  | root {l : Nat} (hv : v = .loc l) : ReachFromVal H v l
  | step {l rc : Nat} {m : OMode} {b : Body} {k : Nat}
      (hr : ReachFromVal H v l)
      (hc : H.cell? l = some (.live rc m b))
      (hm : .loc k ∈ b.fields) : ReachFromVal H v k

namespace ReachFromVal

theorem of_loc (H : Heap nc) (l : Nat) : ReachFromVal H (.loc l) l :=
  .root rfl

theorem imm_false {H : Heap nc} {v : RVal} {k : Nat} (hv : ImmVal v)
    (hr : ReachFromVal H v k) : False := by
  induction hr with
  | root heq => exact hv _ heq
  | step _ _ _ ih => exact ih

theorem step_field {H : Heap nc} {l rc : Nat} {m : OMode} {b : Body} {u : RVal} {k : Nat}
    (hc : H.cell? l = some (.live rc m b)) (hm : u ∈ b.fields)
    (hr : ReachFromVal H u k) : ReachFromVal H (.loc l) k := by
  induction hr with
  | root hu =>
    subst hu
    exact .step (.root rfl) hc hm
  | step _ hcell hmem ih => exact .step ih hcell hmem

theorem of_loc_inv {H : Heap nc} {l k : Nat} (hr : ReachFromVal H (.loc l) k) :
    k = l ∨ ∃ rc m b k', H.cell? l = some (.live rc m b) ∧ .loc k' ∈ b.fields ∧
      ReachFromVal H (.loc k') k := by
  induction hr with
  | root heq =>
    cases heq
    exact Or.inl rfl
  | @step l' rc' m' b' k'' _ hc' hm' ih =>
    rcases ih with rfl | ⟨rc, m, b, k0, hc0, hm0, hr0⟩
    · exact Or.inr ⟨rc', m', b', k'', hc', hm', .root rfl⟩
    · exact Or.inr ⟨rc, m, b, k0, hc0, hm0, .step hr0 hc' hm'⟩

theorem trans {H : Heap nc} {v : RVal} {l k : Nat}
    (h1 : ReachFromVal H v l) (h2 : ReachFromVal H (.loc l) k) : ReachFromVal H v k := by
  induction h2 with
  | root heq =>
    cases heq
    exact h1
  | step _ hc hm ih => exact .step ih hc hm

theorem map_heap {H₁ H₂ : Heap nc} {v : RVal} {k : Nat}
    (hr : ReachFromVal H₁ v k)
    (hagree : ∀ m, ReachFromVal H₁ v m → H₂.cell? m = H₁.cell? m) :
    ReachFromVal H₂ v k := by
  induction hr with
  | root hv => exact .root hv
  | step hr0 hc hm ih =>
    have hc2 : H₂.cell? _ = some (.live _ _ _) := (hagree _ hr0).trans hc
    exact .step ih hc2 hm

/-- Path splitting across freeing cell `l`: any path from `u` to `k` in `H` either ends at `l`,
stays valid in `setCell H l .dead`, or has a suffix in `setCell H l .dead` starting from some
field of `l`. -/
theorem split_free {H : Heap nc} {l rc : Nat} {m : OMode} {b : Body}
    (hc : H.cell? l = some (.live rc m b)) {u : RVal} {k : Nat}
    (hr : ReachFromVal H u k) :
    k = l ∨ ReachFromVal (setCell H l .dead) u k ∨
      ∃ f, f ∈ b.fields ∧ ReachFromVal (setCell H l .dead) f k := by
  have hl : l < H.size := Proof.cell?_some hc
  induction hr with
  | root hv => exact Or.inr (Or.inl (.root hv))
  | @step p rc0 m0 b0 q _ hcp hmq ih =>
    by_cases hpl : p = l
    · subst hpl
      rw [hc] at hcp
      obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp)
      exact Or.inr (Or.inr ⟨.loc q, hmq, .root rfl⟩)
    · have hcp1 : (setCell H l .dead).cell? p = some (.live rc0 m0 b0) := by
        rw [setCell_cell H l .dead hl p, ite_eq_right (Ne.symm hpl)]
        exact hcp
      rcases ih with rfl | h1 | ⟨f, hf, h2⟩
      · exact absurd rfl hpl
      · exact Or.inr (Or.inl (.step h1 hcp1 hmq))
      · exact Or.inr (Or.inr ⟨f, hf, .step h2 hcp1 hmq⟩)

end ReachFromVal

/-- **Deep uniqueness (`OwnTreeUnique`)**: `v` is statically unique (`UniqVal`) AND every cell
reachable from `v` in `H` is `.live 1 .dyn` with zero external owners and valid zero-arity leaves.
Combined with `Balance H external owned`, this forces `v`'s reachable subgraph to be a uniquely
owned tree disjoint from `external`, from all other owned roots, and from all other heap cells. -/
def DeepUniqVal (ctors : List Lam.CtorInfo) (H : Heap nc) (external : Nat → Nat)
    (owned : List RVal) (v : RVal) (strictCtor0 : Bool := true) : Prop :=
  UniqVal ctors H external owned v strictCtor0 ∧
  ∀ k, ReachFromVal H v k →
    ∃ b, H.cell? k = some (.live 1 .dyn b) ∧
      external k = 0 ∧
      (∀ c, .ctor0 c ∈ b.fields →
        strictCtor0 = true → ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)

theorem DeepUniqVal.toUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool}
    (h : DeepUniqVal ctors H external owned v strictCtor0) :
    UniqVal ctors H external owned v strictCtor0 := h.1

theorem ImmUniq.toDeepUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool}
    (h : ImmUniq ctors v strictCtor0) :
    DeepUniqVal ctors H external owned v strictCtor0 :=
  ⟨h.toUniqVal, fun _ hr => False.elim (ReachFromVal.imm_false h.1 hr)⟩

theorem DeepUniqVal.sameRefs {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {a b : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hs : ∀ k, refsIn k a = refsIn k b)
    (h : DeepUniqVal ctors H external a v strictCtor0) :
    DeepUniqVal ctors H external b v strictCtor0 :=
  ⟨h.1.sameRefs hs, h.2⟩

/-- Every location field `k` of a `DeepUniqVal` cell `l` under `Balance` appears exactly once in
`l`'s fields, has zero references in `owned`, has `edgeCount H k = 1`, and satisfies `k ≠ l`. -/
theorem DeepUniqVal.field_disjoint {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned : List RVal} {l : Nat} {b : Body} {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hd : DeepUniqVal ctors H external owned (.loc l) strictCtor0)
    (hc : H.cell? l = some (.live 1 .dyn b))
    {k : Nat} (hm : .loc k ∈ b.fields) :
    refsIn k b.fields = 1 ∧ refsIn k owned = 0 ∧ edgeCount H k = 1 ∧ k ≠ l := by
  have hrk : ReachFromVal H (.loc l) k := .step (.root rfl) hc hm
  obtain ⟨bk, hck, hextk, _⟩ := hd.2 k hrk
  have hbal := hb k
  have hdyn : dynCount H k = 1 := by simp [dynCount, hck]
  have hle := refsIn_fields_le hc k
  have hpos := refsIn_pos hm
  have hne : k ≠ l := by
    intro heq
    subst k
    obtain ⟨_, _, _, hedge0, _⟩ := hd.1
    omega
  refine ⟨by omega, by omega, by omega, hne⟩

/-- No cell reachable from a field of a `DeepUniqVal` cell `l` can cycle back to `l`, because `l`
has zero incoming heap edges (`edgeCount H l = 0`). -/
theorem DeepUniqVal.field_reach_ne_root {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned : List RVal} {l : Nat} {b : Body} {strictCtor0 : Bool}
    (hd : DeepUniqVal ctors H external owned (.loc l) strictCtor0)
    (hc : H.cell? l = some (.live 1 .dyn b))
    {u : RVal} (hm : u ∈ b.fields) {m : Nat} (hrm : ReachFromVal H u m) : m ≠ l := by
  intro heq
  subst m
  obtain ⟨_, _, _, hedge0, _⟩ := hd.1
  cases hrm with
  | root hu =>
    subst hu
    have hle := refsIn_fields_le hc l
    have hpos := refsIn_pos hm
    omega
  | step _ hcm hmm =>
    have hle := refsIn_fields_le hcm l
    have hpos := refsIn_pos hmm
    omega

/-- Any `DeepUniqVal` cell `l` is untouched in its children when `l` itself is overwritten. -/
theorem DeepUniqVal.setCell_root_field_cell {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned : List RVal} {l : Nat} {b : Body} {strictCtor0 : Bool}
    (hd : DeepUniqVal ctors H external owned (.loc l) strictCtor0)
    (hc : H.cell? l = some (.live 1 .dyn b))
    {u : RVal} (hm : u ∈ b.fields) (cNew : Cell)
    {m : Nat} (hrm : ReachFromVal H u m) :
    (setCell H l cNew).cell? m = H.cell? m := by
  have hne : m ≠ l := hd.field_reach_ne_root hc hm hrm
  have hl : l < H.size := Proof.cell?_some hc
  rw [setCell_cell H l cNew hl m, ite_eq_right (Ne.symm hne)]

/-- Allocating a fresh `.rc` cell whose field values `vs` are all `DeepUniqVal` (consumed from
`owned`, leaving `rest` with `SameRefs owned (vs ++ rest)`) produces a `DeepUniqVal` cell. -/
theorem DeepUniqVal.alloc {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned vs rest : List RVal} {ctor : Fir.CtorInfo} {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hsame : SameRefs owned (vs ++ rest))
    (hvs : ∀ u, u ∈ vs → DeepUniqVal ctors H external owned u strictCtor0) :
    let b : Body := { ctor, fields := vs }
    let H' := (H.alloc .rc b).2
    DeepUniqVal ctors H' external (.loc H.size :: rest) (.loc H.size) strictCtor0 := by
  intro b H'
  have hcellNew : H'.cell? H.size = some (.live 1 .dyn b) := by
    simpa [H', AllocPol.mode] using Proof.alloc_cell .rc H b
  have hbalNew := hb H.size
  have hdynNew : dynCount H H.size = 0 := by
    have hnone : H.cell? H.size = none := by simp [Heap.cell?, Heap.size]
    simp [dynCount, hnone]
  have hextNew : external H.size = 0 := by omega
  have hedgeNew0 : edgeCount H H.size = 0 := by omega
  have hrefsNew0 : refsIn H.size owned = 0 := by omega
  have hvsNew0 : refsIn H.size vs = 0 := by
    have := hsame H.size; rw [refsIn_append] at this; omega
  have hrestNew0 : refsIn H.size rest = 0 := by
    have := hsame H.size; rw [refsIn_append] at this; omega
  have hOldCell : ∀ k, k < H.size → H'.cell? k = H.cell? k :=
    fun k hk => (Proof.Ext.alloc .rc H b).2 k hk
  have hOldReach : ∀ u, u ∈ vs → ∀ k, ReachFromVal H' u k → ReachFromVal H u k := by
    intro u hu k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc' m' b' q _ hcp hmq ih =>
      obtain ⟨bp, hbp, _, _⟩ := (hvs u hu).2 p ih
      have hplt : p < H.size := Proof.cell?_some hbp
      rw [hOldCell p hplt] at hcp
      exact .step ih hcp hmq
  refine ⟨?_, ?_⟩
  · refine ⟨b, hcellNew, hextNew, ?_, ?_⟩
    · rw [edgeCount_alloc, hedgeNew0, hvsNew0]
    · simp [refsIn, hrestNew0]
  · intro k hrk
    rcases ReachFromVal.of_loc_inv hrk with rfl | ⟨rc', m', b', k', hc', hmk', hr'⟩
    · refine ⟨b, hcellNew, hextNew, ?_⟩
      intro c hc0 hst info hinfo
      exact (hvs (.ctor0 c) hc0).1 hst info hinfo
    · rw [hcellNew] at hc'
      obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hc')
      have hrOld := hOldReach (.loc k') hmk' k hr'
      obtain ⟨bk, hck, hextk, hleafk⟩ := (hvs (.loc k') hmk').2 k hrOld
      have hklt : k < H.size := Proof.cell?_some hck
      exact ⟨bk, (hOldCell k hklt).trans hck, hextk, hleafk⟩

/-- Reusing a unique erased shell `s` (`H.cell? s = some (.live 1 .dyn shell)`) with
all-`DeepUniqVal` field values `vs` yields a `DeepUniqVal` cell. -/
theorem DeepUniqVal.reuse {ctors : List Lam.CtorInfo} {H H' : Heap nc} {external : Nat → Nat}
    {owned vs rest : List RVal} {s : Nat} {shell : Body} {ctor : Fir.CtorInfo} {r : RVal}
    {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hslot : H.cell? s = some (.live 1 .dyn shell))
    (hsExt : external s = 0) (hsEdge : edgeCount H s = 0)
    (hsame : SameRefs owned (.loc s :: vs ++ rest))
    (hreuse : Rc.reuseCell H s { ctor, fields := vs } = some (r, H'))
    (hvs : ∀ u, u ∈ vs → DeepUniqVal ctors H external owned u strictCtor0) :
    DeepUniqVal ctors H' external (r :: rest) r strictCtor0 := by
  obtain ⟨rfl, rfl⟩ := reuseCell_of_some hslot hreuse
  have hsLt : s < H.size := Proof.cell?_some hslot
  have hbalS := hb s
  have hdynS : dynCount H s = 1 := by simp [dynCount, hslot]
  have hrefsS : refsIn s owned = 1 := by omega
  have hvsS : refsIn s vs = 0 := by
    have := hsame s; simp only [refsIn, ite_true, refsIn_append] at this; omega
  have hbalNew := hb H.size
  have hdynNew : dynCount H H.size = 0 := by
    have hnone : H.cell? H.size = none := by simp [Heap.cell?, Heap.size]
    simp [dynCount, hnone]
  have hextNew : external H.size = 0 := by omega
  have hedgeNew0 : edgeCount H H.size = 0 := by omega
  have hrefsNew0 : refsIn H.size owned = 0 := by omega
  have hvsNew0 : refsIn H.size vs = 0 := by
    have := hsame H.size; simp only [refsIn, refsIn_append] at this; omega
  have hrestNew0 : refsIn H.size rest = 0 := by
    have := hsame H.size; simp only [refsIn, refsIn_append] at this; omega
  let bNew : Body := { ctor, fields := vs }
  have hcellNew : (reusedHeap H s bNew).cell? H.size = some (.live 1 .dyn bNew) := by
    rw [reusedHeap_cell hsLt bNew H.size]; simp
  have hReachNeS : ∀ u, u ∈ vs → ∀ p, ReachFromVal H u p → p ≠ s := by
    intro u hu p hrp heq
    subst p
    cases hrp with
    | root hv =>
      subst hv
      have := refsIn_pos hu; omega
    | step _ hcp hmp =>
      have hle := refsIn_fields_le hcp s
      have hpos := refsIn_pos hmp
      omega
  have hOldReach : ∀ u, u ∈ vs → ∀ k, ReachFromVal (reusedHeap H s bNew) u k → ReachFromVal H u k := by
    intro u hu k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc' m' b' q _ hcp hmq ih =>
      obtain ⟨bp, hbp, _, _⟩ := (hvs u hu).2 p ih
      have hplt : p < H.size := Proof.cell?_some hbp
      have hpne : p ≠ s := hReachNeS u hu p ih
      rw [reusedHeap_cell hsLt bNew p, ite_eq_right (Nat.ne_of_lt hplt), ite_eq_right (Ne.symm hpne)] at hcp
      exact .step ih hcp hmq
  refine ⟨?_, ?_⟩
  · refine ⟨bNew, hcellNew, hextNew, ?_, ?_⟩
    · rw [reusedHeap, edgeCount_alloc]
      have hfree := edgeCount_free hslot H.size
      have hbfNew : refsIn H.size ({ ctor, fields := vs } : Body).fields = 0 := hvsNew0
      omega
    · simp [refsIn, hrestNew0]
  · intro k hrk
    rcases ReachFromVal.of_loc_inv hrk with rfl | ⟨rc', m', b', k', hc', hmk', hr'⟩
    · refine ⟨bNew, hcellNew, hextNew, ?_⟩
      intro c hc0 hst info hinfo
      exact (hvs (.ctor0 c) hc0).1 hst info hinfo
    · rw [hcellNew] at hc'
      obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hc')
      have hrOld := hOldReach (.loc k') hmk' k hr'
      obtain ⟨bk, hck, hextk, hleafk⟩ := (hvs (.loc k') hmk').2 k hrOld
      have hklt : k < H.size := Proof.cell?_some hck
      have hkne : k ≠ s := hReachNeS (.loc k') hmk' k hrOld
      refine ⟨bk, ?_, hextk, hleafk⟩
      rw [reusedHeap_cell hsLt bNew k, ite_eq_right (Nat.ne_of_lt hklt), ite_eq_right (Ne.symm hkne)]
      exact hck

/-! ## Section 2: T1-Drop — `PureFreeDrop`, `deepUniq_dropAll_pureFree`, and leaf free -/

/-- **Pure-free drop trace**: every step of releasing `pending` either skips an immediate value or
frees a `.live 1 .dyn` cell directly (zero `rc ≥ 2` shared decrements, zero `.static` cells). -/
inductive PureFreeDrop : Heap nc → List RVal → Heap nc → Prop where
  | nil (H : Heap nc) : PureFreeDrop H [] H
  | imm {H H' : Heap nc} {v : RVal} {ps : List RVal}
      (hv : ImmVal v) (rest : PureFreeDrop H ps H') :
      PureFreeDrop H (v :: ps) H'
  | free {H H' : Heap nc} {l : Nat} {b : Body} {ps : List RVal}
      (hc : H.cell? l = some (.live 1 .dyn b))
      (rest : PureFreeDrop (setCell H l .dead) (b.fields ++ ps) H') :
      PureFreeDrop H (.loc l :: ps) H'

namespace PureFreeDrop

theorem eq_dropAll {H H' : Heap nc} {pending : List RVal}
    (h : PureFreeDrop H pending H') : Rc.dropAll H pending = some H' := by
  induction h with
  | nil _ => simp [Rc.dropAll]
  | @imm H H' v ps hv _ ih =>
    rw [Rc.dropAll]
    cases v with
    | loc l => exact absurd rfl (hv l)
    | lit _ | ctor0 _ | erased => simpa [Rc.releaseOne] using ih
  | @free H H' l b ps hc _ ih =>
    rw [Rc.dropAll, releaseOne_final hc ps]
    exact ih

theorem not_reach_preserved {H H' : Heap nc} {pending : List RVal}
    (h : PureFreeDrop H pending H') :
    ∀ k, (∀ u, u ∈ pending → ¬ ReachFromVal H u k) → H'.cell? k = H.cell? k := by
  induction h with
  | nil _ => intro _ _; rfl
  | @imm H H' v ps _ _ ih =>
    intro k hno
    exact ih k (fun u hu => hno u (List.mem_cons_of_mem _ hu))
  | @free H H' l b ps hc _ ih =>
    intro k hno
    have hkne : k ≠ l := fun heq => hno (.loc l) List.mem_cons_self (by rw [heq]; exact .root rfl)
    have hl : l < H.size := Proof.cell?_some hc
    have h1 : (setCell H l .dead).cell? k = H.cell? k := by
      rw [setCell_cell H l .dead hl k, ite_eq_right (Ne.symm hkne)]
    have hno' : ∀ u, u ∈ b.fields ++ ps → ¬ ReachFromVal (setCell H l .dead) u k := by
      intro u hu hr
      have hLift : ∀ m, ReachFromVal (setCell H l .dead) u m → ReachFromVal H u m := by
        intro m hrm
        induction hrm with
        | root hv => exact .root hv
        | @step p rc' m' b' q _ hcp hmq ihp =>
          by_cases hpl : p = l
          · subst p
            rw [setCell_cell H l .dead hl l] at hcp; simp at hcp
          · rw [setCell_cell H l .dead hl p, ite_eq_right (Ne.symm hpl)] at hcp
            exact .step ihp hcp hmq
      have hrOld : ReachFromVal H u k := hLift k hr
      rcases List.mem_append.mp hu with hbf | hps
      · exact hno (.loc l) List.mem_cons_self (ReachFromVal.step_field hc hbf hrOld)
      · exact hno u (List.mem_cons_of_mem _ hps) hrOld
    exact (ih k hno').trans h1

theorem dead_stays_dead {H H' : Heap nc} {pending : List RVal}
    (h : PureFreeDrop H pending H') {k : Nat} (hd : H.cell? k = some .dead) :
    H'.cell? k = some .dead := by
  induction h with
  | nil _ => exact hd
  | imm _ _ ih => exact ih hd
  | @free H H' l b ps hc _ ih =>
    have hl : l < H.size := Proof.cell?_some hc
    apply ih
    rw [setCell_cell H l .dead hl k]
    split
    · rfl
    · exact hd

theorem reach_dead {H H' : Heap nc} {pending : List RVal}
    (h : PureFreeDrop H pending H') :
    ∀ u, u ∈ pending → ∀ k, ReachFromVal H u k → H'.cell? k = some .dead := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | @imm H H' v ps hv _ ih =>
    intro u hm k hr
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact False.elim (ReachFromVal.imm_false hv hr)
    · exact ih u hm' k hr
  | @free H H' l b ps hc hrest ih =>
    have hl : l < H.size := Proof.cell?_some hc
    have hdeadL : (setCell H l .dead).cell? l = some .dead := by
      rw [setCell_cell H l .dead hl l]; simp
    intro u hm k hr
    rcases ReachFromVal.split_free hc hr with rfl | h1 | ⟨f, hf, h2⟩
    · exact dead_stays_dead hrest hdeadL
    · rcases List.mem_cons.mp hm with rfl | hm'
      · rcases ReachFromVal.of_loc_inv h1 with rfl | ⟨_, _, _, _, hc1, _, _⟩
        · exact dead_stays_dead hrest hdeadL
        · rw [hdeadL] at hc1; cases hc1
      · exact ih u (List.mem_append_right _ hm') k h1
    · exact ih f (List.mem_append_left _ hf) k h2

end PureFreeDrop

/-- Every cell reachable from a `pending` list of deeply unique roots is `.live 1 .dyn` with
`external = 0`, so iterative release executes strictly via `PureFreeDrop` (zero `rc ≥ 2` shared
decrements, zero `.static` cells). -/
theorem deepUniq_worklist_pureFree (H : Heap nc) (pending rest : List RVal)
    {external : Nat → Nat}
    (hb : Balance H external (pending ++ rest))
    (hdeep : ∀ u, u ∈ pending → ∀ k, ReachFromVal H u k →
      ∃ b, H.cell? k = some (.live 1 .dyn b) ∧ external k = 0) :
    ∃ H', PureFreeDrop H pending H' ∧ Balance H' external rest := by
  match pending with
  | [] =>
    exact ⟨H, .nil H, by simpa using hb⟩
  | v :: ps =>
    have hb0 : Balance H external (v :: (ps ++ rest)) := by simpa using hb
    by_cases hloc : ∃ l, v = .loc l
    · obtain ⟨l, rfl⟩ := hloc
      obtain ⟨b, hcl, hextl⟩ := hdeep (.loc l) List.mem_cons_self l (.root rfl)
      have hl : l < H.size := Proof.cell?_some hcl
      have hbFree := balance_free hcl hb0
      have hbNext : Balance (setCell H l .dead) external ((b.fields ++ ps) ++ rest) := by
        simpa [List.append_assoc] using hbFree
      have hdynL : dynCount H l = 1 := by simp [dynCount, hcl]
      have hbalL := hb0 l
      simp only [refsIn, ite_true] at hbalL
      have hedgeL0 : edgeCount H l = 0 := by omega
      have hrefsPsRest0 : refsIn l (ps ++ rest) = 0 := by omega
      have hrefsPs0 : refsIn l ps = 0 := by rw [refsIn_append] at hrefsPsRest0; omega
      have hrefsBf0 : refsIn l b.fields = 0 := by
        have := refsIn_fields_le hcl l; omega
      have hdeepNext : ∀ u, u ∈ b.fields ++ ps → ∀ k, ReachFromVal (setCell H l .dead) u k →
          ∃ bk, (setCell H l .dead).cell? k = some (.live 1 .dyn bk) ∧ external k = 0 := by
        intro u hu k hrk
        have hkne : k ≠ l := by
          intro heq; subst k
          cases hrk with
          | root hv =>
            subst hv
            rcases List.mem_append.mp hu with hbf | hps
            · have := refsIn_pos hbf; omega
            · have := refsIn_pos hps; omega
          | @step p rc' m' b' _ _ hcp hmp =>
            by_cases hpl : p = l
            · subst p; rw [setCell_cell H l .dead hl l] at hcp; simp at hcp
            · rw [setCell_cell H l .dead hl p, ite_eq_right (Ne.symm hpl)] at hcp
              have hle := refsIn_fields_le hcp l
              have hpos := refsIn_pos hmp
              omega
        have hLift : ∀ m, ReachFromVal (setCell H l .dead) u m → ReachFromVal H u m := by
          intro m hrm
          induction hrm with
          | root hv => exact .root hv
          | @step p rc' m' b' q _ hcp hmq ih =>
            by_cases hpl : p = l
            · subst p; rw [setCell_cell H l .dead hl l] at hcp; simp at hcp
            · rw [setCell_cell H l .dead hl p, ite_eq_right (Ne.symm hpl)] at hcp
              exact .step ih hcp hmq
        have hrOld : ReachFromVal H u k := hLift k hrk
        have hres : ∃ bk, H.cell? k = some (.live 1 .dyn bk) ∧ external k = 0 := by
          rcases List.mem_append.mp hu with hbf | hps
          · exact hdeep (.loc l) List.mem_cons_self k
              (ReachFromVal.step_field hcl hbf hrOld)
          · exact hdeep u (List.mem_cons_of_mem _ hps) k hrOld
        obtain ⟨bk, hck, hextk⟩ := hres
        exact ⟨bk, by rw [setCell_cell H l .dead hl k, ite_eq_right (Ne.symm hkne)]; exact hck, hextk⟩
      have hstep : Rc.releaseOne H (.loc l) ps = some (setCell H l .dead, b.fields ++ ps) :=
        releaseOne_final hcl ps
      obtain ⟨H', hpf, hbal'⟩ :=
        deepUniq_worklist_pureFree (setCell H l .dead) (b.fields ++ ps) rest hbNext hdeepNext
      exact ⟨H', .free hcl hpf, hbal'⟩
    · have hvImm : ImmVal v := fun l hv => hloc ⟨l, hv⟩
      have hb' : Balance H external (ps ++ rest) := (SameRefs.imm_cons hvImm (ps ++ rest)).balance hb0
      have hdeep' : ∀ u, u ∈ ps → ∀ k, ReachFromVal H u k →
          ∃ b, H.cell? k = some (.live 1 .dyn b) ∧ external k = 0 :=
        fun u hu => hdeep u (List.mem_cons_of_mem _ hu)
      obtain ⟨H', hpf, hbal'⟩ := deepUniq_worklist_pureFree H ps rest hb' hdeep'
      exact ⟨H', .imm hvImm hpf, hbal'⟩
termination_by (mass H, pending.length)
decreasing_by
  · have hdec := Prod.lex_def.mp (releaseOne_decreases hstep)
    apply Prod.lex_def.mpr
    rcases hdec with hdec | ⟨he, hdec⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨he, by simpa using hdec⟩
  · apply Prod.lex_def.mpr
    exact Or.inr ⟨rfl, by simp⟩

/-- **Theorem T1-Drop (Static Deep Drop):** releasing a `DeepUniqVal` value `v` executes strictly
via `PureFreeDrop` (only `.live 1 .dyn` frees and immediate no-ops — zero shared-count decrements,
zero `.static` cells), reclaims every cell reachable from `v`, leaves all other cells untouched,
and restores `Balance H' external rest`. -/
theorem deepUniq_dropAll_pureFree {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {v : RVal} {rest : List RVal} {strictCtor0 : Bool}
    (hb : Balance H external (v :: rest))
    (hd : DeepUniqVal ctors H external (v :: rest) v strictCtor0) :
    ∃ H', PureFreeDrop H [v] H' ∧
      Rc.dropAll H [v] = some H' ∧
      Balance H' external rest ∧
      (∀ k, ReachFromVal H v k → H'.cell? k = some .dead) ∧
      (∀ k, ¬ ReachFromVal H v k → H'.cell? k = H.cell? k) := by
  have hdeep : ∀ u, u ∈ [v] → ∀ k, ReachFromVal H u k →
      ∃ b, H.cell? k = some (.live 1 .dyn b) ∧ external k = 0 := by
    intro u hu k hr
    have heq : u = v := List.mem_singleton.mp hu
    subst heq
    obtain ⟨b, hcb, hext, _⟩ := hd.2 k hr
    exact ⟨b, hcb, hext⟩
  obtain ⟨H', hpf, hbal'⟩ := deepUniq_worklist_pureFree H [v] rest (by simpa using hb) hdeep
  refine ⟨H', hpf, hpf.eq_dropAll, hbal',
    fun k hr => hpf.reach_dead v List.mem_cons_self k hr,
    fun k hno => hpf.not_reach_preserved k (fun u hu => by
      have : u = v := List.mem_singleton.mp hu; subst this; exact hno)⟩

/-- **Leaf Static Drop (matches `Rt.Rc.Gen.freeLeaf`)**: if a `DeepUniqVal` cell `l` has only
immediate fields, `PureFreeDrop` and `Rc.dropAll H [.loc l]` perform a single `setCell H l .dead`
with zero field recursion and zero count checks. -/
theorem deepUniq_leaf_freeOne {H : Heap nc} {l : Nat} {b : Body}
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hleaf : ∀ u, u ∈ b.fields → ImmVal u) :
    PureFreeDrop H [.loc l] (setCell H l .dead) ∧
      Rc.dropAll H [.loc l] = some (setCell H l .dead) := by
  have hnil : ∀ (H0 : Heap nc) (fs : List RVal), (∀ u, u ∈ fs → ImmVal u) →
      PureFreeDrop H0 fs H0 := by
    intro H0 fs hfs
    induction fs with
    | nil => exact .nil H0
    | cons u us ih =>
      exact .imm (hfs u List.mem_cons_self)
        (ih fun z hz => hfs z (List.mem_cons_of_mem _ hz))
  have hpf : PureFreeDrop H [.loc l] (setCell H l .dead) :=
    .free hc (by simpa using hnil (setCell H l .dead) b.fields hleaf)
  exact ⟨hpf, hpf.eq_dropAll⟩

/-- **Deep-uniqueness field promotion on `reset` (crown jewel of O2):** when a `DeepUniqVal` cell
`l` is reset into a blank shell `sv` (replacing `l` via `Rc.reuseCell H l (resetShell ctor)`) and
its dead fields are dropped via `dropAll`, **every live field `u` stays `DeepUniqVal`** in the
resulting heap, and dead fields are released via `PureFreeDrop`. -/
theorem DeepUniqVal.reset_field_after_drop {ctors : List Lam.CtorInfo} {H H₁ : Heap nc}
    {external : Nat → Nat} {rest liveFields deadFields : List RVal} {l : Nat} {b : Body}
    {ctor : Fir.CtorInfo} {sv : RVal} {strictCtor0 : Bool}
    (hb : Balance H external (.loc l :: rest))
    (hd : DeepUniqVal ctors H external (.loc l :: rest) (.loc l) strictCtor0)
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hreuse : Rc.reuseCell H l (resetShell ctor) = some (sv, H₁))
    (hpart : SameRefs b.fields (liveFields ++ deadFields))
    (hliveSub : ∀ u, u ∈ liveFields → u ∈ b.fields)
    (hdeadSub : ∀ u, u ∈ deadFields → u ∈ b.fields) :
    ∃ H₂, PureFreeDrop H₁ deadFields H₂ ∧
      Rc.dropAll H₁ deadFields = some H₂ ∧
      Balance H₂ external (sv :: liveFields ++ rest) ∧
      ∀ u, u ∈ liveFields →
        DeepUniqVal ctors H₂ external (sv :: liveFields ++ rest) u strictCtor0 := by
  obtain ⟨rfl, rfl⟩ := reuseCell_of_some hc hreuse
  have hl : l < H.size := Proof.cell?_some hc
  have hbalNew := hb H.size
  have hdynNew : dynCount H H.size = 0 := by
    have hnone : H.cell? H.size = none := by simp [Heap.cell?, Heap.size]
    simp [dynCount, hnone]
  have hextNew : external H.size = 0 := by omega
  have hedgeNew0 : edgeCount H H.size = 0 := by omega
  have hrefsNew0 : refsIn H.size (.loc l :: rest) = 0 := by omega
  have hshellZero : ∀ k, refsIn k (resetShell ctor).fields = 0 := fun k =>
    refsIn_replicate_erased ctor.arity k
  have hbFree : Balance (setCell H l .dead) external (b.fields ++ rest) := balance_free hc hb
  have hbH1 : Balance (reusedHeap H l (resetShell ctor)) external
      (deadFields ++ (RVal.loc H.size :: liveFields ++ rest)) := by
    intro k
    rw [reusedHeap, edgeCount_alloc]
    rw [hshellZero k, Nat.add_zero]
    have hfreeBal := hbFree k
    have hpartK := hpart k
    rw [refsIn_append] at hpartK
    by_cases hk : k = H.size
    · subst hk
      have hcNew : (reusedHeap H l (resetShell ctor)).cell? H.size =
          some (.live 1 .dyn (resetShell ctor)) := by
        rw [reusedHeap_cell hl (resetShell ctor) H.size]; simp
      have hdyn1 : dynCount (reusedHeap H l (resetShell ctor)) H.size = 1 := by
        simp [dynCount, hcNew]
      have hedgeDead : edgeCount (setCell H l .dead) H.size = 0 := by
        have := edgeCount_free hc H.size; omega
      have hrestNew : refsIn H.size rest = 0 := by simp [refsIn] at hrefsNew0; omega
      have hbfNew : refsIn H.size b.fields = 0 := by
        have := refsIn_fields_le hc H.size; omega
      rw [reusedHeap] at hdyn1
      rw [hdyn1, hedgeDead, hextNew]
      simp only [refsIn_append, refsIn, ite_true]
      omega
    · have hcK : (reusedHeap H l (resetShell ctor)).cell? k = (setCell H l .dead).cell? k := by
        rw [reusedHeap_cell hl (resetShell ctor) k, ite_eq_right hk]
        rw [setCell_cell H l .dead hl k]
      have hdyn1 : dynCount (reusedHeap H l (resetShell ctor)) k = dynCount (setCell H l .dead) k := by
        simp [dynCount, hcK]
      rw [reusedHeap] at hdyn1
      rw [hdyn1, hfreeBal]
      have hneLoc : RVal.loc H.size ≠ RVal.loc k := fun h => hk (RVal.loc.inj h).symm
      simp only [refsIn_append, refsIn, ite_eq_right hneLoc]
      omega
  have hFieldCell : ∀ u, u ∈ b.fields → ∀ k, ReachFromVal H u k →
      k < H.size ∧ k ≠ l ∧ (reusedHeap H l (resetShell ctor)).cell? k = H.cell? k := by
    intro u hu k hrk
    obtain ⟨bk, hck, _, _⟩ := hd.2 k (ReachFromVal.step_field hc hu hrk)
    have hklt : k < H.size := Proof.cell?_some hck
    have hkne : k ≠ l := hd.field_reach_ne_root hc hu hrk
    refine ⟨hklt, hkne, ?_⟩
    rw [reusedHeap_cell hl (resetShell ctor) k, ite_eq_right (Nat.ne_of_lt hklt), ite_eq_right (Ne.symm hkne)]
  have hReachH1ToH : ∀ u, u ∈ b.fields → ∀ k,
      ReachFromVal (reusedHeap H l (resetShell ctor)) u k → ReachFromVal H u k := by
    intro u hu k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc' m' b' q _ hcp hmq ih =>
      have ⟨_, _, hcellEq⟩ := hFieldCell u hu p ih
      rw [hcellEq] at hcp
      exact .step ih hcp hmq
  have hdeepDead : ∀ u, u ∈ deadFields → ∀ k,
      ReachFromVal (reusedHeap H l (resetShell ctor)) u k →
      ∃ bk, (reusedHeap H l (resetShell ctor)).cell? k = some (.live 1 .dyn bk) ∧ external k = 0 := by
    intro u hu k hrk
    have hbf := hdeadSub u hu
    have hrOld := hReachH1ToH u hbf k hrk
    obtain ⟨bk, hck, hextk, _⟩ := hd.2 k (ReachFromVal.step_field hc hbf hrOld)
    have ⟨_, _, hcellEq⟩ := hFieldCell u hbf k hrOld
    exact ⟨bk, hcellEq.trans hck, hextk⟩
  obtain ⟨H₂, hpf, hbH2⟩ := deepUniq_worklist_pureFree
    (reusedHeap H l (resetShell ctor)) deadFields (RVal.loc H.size :: liveFields ++ rest) hbH1 hdeepDead
  refine ⟨H₂, hpf, hpf.eq_dropAll, hbH2, ?_⟩
  intro u huLive
  have huBf := hliveSub u huLive
  have hdisjDead : ∀ k, ReachFromVal (reusedHeap H l (resetShell ctor)) u k →
      ∀ d, d ∈ deadFields → ¬ ReachFromVal (reusedHeap H l (resetShell ctor)) d k := by
    intro k hrU d hdMem hrD
    have hdBf := hdeadSub d hdMem
    cases u with
    | lit _ | ctor0 _ | erased =>
      exact ReachFromVal.imm_false (by intro _ h; cases h) hrU
    | loc ku =>
      cases d with
      | lit _ | ctor0 _ | erased =>
        exact ReachFromVal.imm_false (by intro _ h; cases h) hrD
      | loc kd =>
        have hkuDisj := hd.field_disjoint hb hc huBf
        have hkuNeKd : ku ≠ kd := by
          intro heq; subst heq
          have hp := hpart ku
          rw [refsIn_append] at hp
          have h1 := refsIn_pos huLive
          have h2 := refsIn_pos hdMem
          omega
        induction hrU with
        | root hv =>
          cases hv
          have ⟨_, _, hcellEq⟩ := hFieldCell (.loc ku) huBf ku (.root rfl)
          obtain ⟨bku, hcku, hextku, _⟩ := hd.2 ku (ReachFromVal.step_field hc huBf (.root rfl))
          have hbalKu := hbH1 ku
          have hdynKu : dynCount (reusedHeap H l (resetShell ctor)) ku = 1 := by
            simp [dynCount, hcellEq.trans hcku]
          have hposLive : 0 < refsIn ku liveFields := refsIn_pos huLive
          cases hrD with
          | root hvd => cases hvd; exact hkuNeKd rfl
          | step _ hcp hmp =>
            have hle := refsIn_fields_le hcp ku
            have hpos := refsIn_pos hmp
            simp only [refsIn_append, refsIn] at hbalKu
            omega
        | @step p rc' m' b' q hrp hcp hmq ih =>
          have hrq0 := hReachH1ToH (.loc ku) huBf q (.step hrp hcp hmq)
          have ⟨_, _, hcellEqQ⟩ := hFieldCell (.loc ku) huBf q hrq0
          obtain ⟨bq, hcq, hextq, _⟩ := hd.2 q (ReachFromVal.step_field hc huBf hrq0)
          have hdynQ : dynCount (reusedHeap H l (resetShell ctor)) q = 1 := by
            simp [dynCount, hcellEqQ.trans hcq]
          have hbalQ := hbH1 q
          have hleP := refsIn_fields_le hcp q
          have hposP := refsIn_pos hmq
          cases hrD with
          | root hvd =>
            cases hvd
            have hposD : 0 < refsIn kd deadFields := refsIn_pos hdMem
            simp only [refsIn_append, refsIn] at hbalQ
            omega
          | @step p' rc'' m'' b'' _ hrp' hcp' hmq' =>
            by_cases hpp : p' = p
            · subst hpp; exact ih hrp'
            · have hge2 : ∀ (cs : List Cell) (i j : Nat) (ci cj : Cell),
                  i ≠ j → cs[i]? = some ci → cs[j]? = some cj →
                  fieldRefs q ci + fieldRefs q cj ≤ total (fieldRefs q) cs := by
                intro cs
                induction cs with
                | nil => intro _ _ _ _ _ hi _; simp at hi
                | cons c cs ihc =>
                  intro i j ci cj hij hi hj
                  cases i with
                  | zero =>
                    cases j with
                    | zero => exact absurd rfl hij
                    | succ j' =>
                      simp at hi; subst ci
                      have hj' : cs[j']? = some cj := by simpa using hj
                      have hle' : fieldRefs q cj ≤ total (fieldRefs q) cs := by
                        clear hj hij ihc c
                        induction cs generalizing j' with
                        | nil => simp at hj'
                        | cons d ds ihd =>
                          cases j' with
                          | zero => simp at hj'; subst cj; simp [total]
                          | succ k' =>
                            have := ihd k' (by simpa using hj')
                            simp [total]; omega
                      simp [total]; omega
                  | succ i' =>
                    cases j with
                    | zero =>
                      simp at hj; subst cj
                      have hi' : cs[i']? = some ci := by simpa using hi
                      have hle' : fieldRefs q ci ≤ total (fieldRefs q) cs := by
                        clear hi hij ihc c
                        induction cs generalizing i' with
                        | nil => simp at hi'
                        | cons d ds ihd =>
                          cases i' with
                          | zero => simp at hi'; subst ci; simp [total]
                          | succ k' =>
                            have := ihd k' (by simpa using hi')
                            simp [total]; omega
                      simp [total]; omega
                    | succ j' =>
                      have := ihc i' j' ci cj (by omega) (by simpa using hi) (by simpa using hj)
                      simp [total]; omega
              have hedge2 := hge2 (reusedHeap H l (resetShell ctor)).cells.toList p p'
                (.live rc' m' b') (.live rc'' m'' b'') (Ne.symm hpp)
                (by simpa [Heap.cell?] using hcp) (by simpa [Heap.cell?] using hcp')
              have hposP' := refsIn_pos hmq'
              change refsIn q b'.fields + refsIn q b''.fields ≤ edgeCount (reusedHeap H l (resetShell ctor)) q at hedge2
              omega
  have hCellPres : ∀ k, ReachFromVal (reusedHeap H l (resetShell ctor)) u k →
      H₂.cell? k = (reusedHeap H l (resetShell ctor)).cell? k :=
    fun k hrk => hpf.not_reach_preserved k (fun d hdMem => hdisjDead k hrk d hdMem)
  have hReachH2ToH1 : ∀ k, ReachFromVal H₂ u k →
      ReachFromVal (reusedHeap H l (resetShell ctor)) u k := by
    intro k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc' m' b' q _ hcp hmq ih =>
      rw [hCellPres p ih] at hcp
      exact .step ih hcp hmq
  refine ⟨?_, ?_⟩
  · cases u with
    | lit _ | erased => trivial
    | ctor0 c =>
      obtain ⟨b0, hc0, _, hleaf0⟩ := hd.2 l (.root rfl)
      rw [hc] at hc0
      obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hc0)
      exact hleaf0 c huBf
    | loc ku =>
      have ⟨_, _, hcellEq⟩ := hFieldCell (.loc ku) huBf ku (.root rfl)
      obtain ⟨bku, hcku, hextku, _⟩ := hd.2 ku (ReachFromVal.step_field hc huBf (.root rfl))
      have hcku2 : H₂.cell? ku = some (.live 1 .dyn bku) :=
        (hCellPres ku (.root rfl)).trans (hcellEq.trans hcku)
      have hdyn2 : dynCount H₂ ku = 1 := by simp [dynCount, hcku2]
      have hbalKu2 := hbH2 ku
      have hposLive : 0 < refsIn ku liveFields := refsIn_pos huLive
      simp only [refsIn, refsIn_append] at hbalKu2
      refine ⟨bku, hcku2, hextku, by omega, by simp only [refsIn, refsIn_append]; omega⟩
  · intro k hrk2
    have hrk1 := hReachH2ToH1 k hrk2
    have hrk0 := hReachH1ToH u huBf k hrk1
    obtain ⟨bk, hck, hextk, hleafk⟩ := hd.2 k (ReachFromVal.step_field hc huBf hrk0)
    have ⟨_, _, hcellEq⟩ := hFieldCell u huBf k hrk0
    exact ⟨bk, (hCellPres k hrk1).trans (hcellEq.trans hck), hextk, hleafk⟩

/-! ## Section 3: T3 — Semantic `@[no_rc]` Soundness (`checkSemanticNoRc_sound`) -/

mutual
/-- Structural no-dynamic-RC predicate on `Own.Plain.Code`: zero `.inc`, zero `.ensureUnique`,
and every `.reset` / `.reuse` is statically unique (`uniq = true`). -/
def codeNoDynamicRc : Code → Prop
  | .act (.inc _ _) _ => False
  | .act (.dec _) k => codeNoDynamicRc k
  | .bind _ _ k => codeNoDynamicRc k
  | .reset _ _ _ _ u k => u = true ∧ codeNoDynamicRc k
  | .reuse _ _ _ _ u k => u = true ∧ codeNoDynamicRc k
  | .dropSlot _ k => codeNoDynamicRc k
  | .ensureUnique _ _ _ => False
  | .jp _ _ _ _ b k => codeNoDynamicRc b ∧ codeNoDynamicRc k
  | .case _ alts d => altsNoDynamicRc alts ∧ optNoDynamicRc d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def altsNoDynamicRc : List Alt → Prop
  | [] => True
  | .mk _ b :: rest => codeNoDynamicRc b ∧ altsNoDynamicRc rest

def optNoDynamicRc : Option Code → Prop
  | none => True
  | some c => codeNoDynamicRc c
end

mutual
/-- Every body accepted by `checkNoRcCode` satisfies BOTH `codeNoDynamicRc` (zero `.inc`, zero
`.ensureUnique`, all `reset`/`reuse` static-unique) AND `checkDeepCode` (deep-uniqueness safety,
with every `.dec x` on a `dun` variable). -/
theorem checkNoRcCode_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {c : Code},
      checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      codeNoDynamicRc c ∧
      checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, .act (.inc _ _) _, h => by
    simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at h
  | Δ, Γ, .act (.dec x) k, h => by
    unfold checkNoRcCode at h
    cases hd : Γ.isDun x
    · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hd, ↓reduceIte, bind, Except.bind] at h
      cases hdec : Γ.dec x with
      | error e => simp [hdec] at h
      | ok Γ' =>
        simp only [hdec] at h
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
        exact ⟨h1, by simp [checkDeepCode, hdec, bind, Except.bind, h2]⟩
  | Δ, Γ, .bind x r k, h => by
    unfold checkNoRcCode at h
    cases hk : Γ.ctx.known x
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      have hbody : (Γ.bindStepDeep x r borrows uniqs duns ctors natCells).bind (fun Γ' =>
          checkNoRcCode noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells) = .ok () := by
        cases r with
        | call g args =>
          simp only at h
          cases hc : noRcFuns.contains g
          · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
          · simp only [hc, ↓reduceIte] at h; exact h
        | prim op args =>
          cases op with
          | arr aop =>
            simp only at h
            cases ha : arrOpNoRcOk Γ aop args
            · simp [ha, throw, throwThe, MonadExceptOf.throw] at h
            · simp only [ha, ↓reduceIte] at h; exact h
          | _ => exact h
        | _ => exact h
      cases hb : Γ.bindStepDeep x r borrows uniqs duns ctors natCells with
      | error e => simp [hb, Except.bind] at hbody
      | ok Γ' =>
        simp only [hb, Except.bind] at hbody
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts hbody
        exact ⟨h1, by simp [checkDeepCode, hk, hb, bind, Except.bind, h2]⟩
    · simp [hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | Δ, Γ, .reset s x ctor fields u k, h => by
    unfold checkNoRcCode at h
    cases u with
    | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [↓reduceIte, bind, Except.bind] at h
      cases hdunX : Γ.isDun x with
      | false => simp [hdunX, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hdunX, ↓reduceIte] at h
        cases hr : Γ.reset ctors s x ctor fields true known with
        | error e => simp [hr] at h
        | ok Γ' =>
          simp only [hr] at h
          obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
          exact ⟨⟨rfl, h1⟩, by simp [checkDeepCode, hr, bind, Except.bind, h2]⟩
  | Δ, Γ, .reuse x s ctor args u k, h => by
    unfold checkNoRcCode at h
    cases u with
    | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [↓reduceIte, bind, Except.bind] at h
      cases hr : Γ.reuse ctors x s ctor args true known with
      | error e => simp [hr] at h
      | ok Γ' =>
        simp only [hr] at h
        obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
        exact ⟨⟨rfl, h1⟩, by simp [checkDeepCode, hr, bind, Except.bind, h2]⟩
  | Δ, Γ, .dropSlot s k, h => by
    unfold checkNoRcCode at h
    cases hs : Γ.ctx.rset.get? s with
    | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      cases p with
      | mk cls su =>
        cases su with
        | false => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
        | true =>
          simp only [hs, bind, Except.bind] at h
          cases hd : Γ.dropSlot s with
          | error e => simp [hd] at h
          | ok Γ' =>
            simp only [hd] at h
            obtain ⟨h1, h2⟩ := checkNoRcCode_sound_parts h
            exact ⟨h1, by simp [checkDeepCode, hd, bind, Except.bind, h2]⟩
  | _, _, .ensureUnique _ _ _, h => by
    simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at h
  | Δ, Γ, .jp j ps captured rec body k, h => by
    unfold checkNoRcCode at h
    cases hnd : nodupVars captured
    · simp [hnd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hnd, ↓reduceIte, bind, Except.bind] at h
      cases hcap : Γ.ctx.needCaptured j captured with
      | error e => simp [hcap] at h
      | ok u =>
        cases u
        simp only [hcap] at h
        cases hb : checkNoRcCode noRcFuns (if rec then Δ.insert j captured else Δ)
            (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
            borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
        | error e => simp [hb] at h
        | ok u' =>
          cases u'
          simp only [hb] at h
          obtain ⟨h1b, h2b⟩ := checkNoRcCode_sound_parts hb
          obtain ⟨h1k, h2k⟩ := checkNoRcCode_sound_parts h
          exact ⟨⟨h1b, h1k⟩, by simp [checkDeepCode, hnd, hcap, h2b, h2k, bind, Except.bind]⟩
  | Δ, Γ, .jmp j args, h => by
    exact ⟨trivial, by simpa [checkNoRcCode, checkDeepCode] using h⟩
  | Δ, Γ, .case x alts d, h => by
    unfold checkNoRcCode at h
    cases hn : Γ.ctx.need x "scrutinised" with
    | error e => simp [hn, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hn, bind, Except.bind] at h
      cases ha : checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
      | error e => simp [ha] at h
      | ok u' =>
        cases u'
        simp only [ha] at h
        obtain ⟨h1a, h2a⟩ := checkNoRcAlts_sound_parts ha
        obtain ⟨h1d, h2d⟩ := checkNoRcOpt_sound_parts h
        exact ⟨⟨h1a, h1d⟩, by simp [checkDeepCode, hn, h2a, h2d, bind, Except.bind]⟩
  | Δ, Γ, .ret a, h => by
    exact ⟨trivial, by simpa [checkNoRcCode, checkDeepCode] using h⟩
  | Δ, Γ, .tcall g args, h => by
    unfold checkNoRcCode at h
    cases hg : noRcFuns.contains g
    · simp [hg, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hg, ↓reduceIte, bind, Except.bind] at h
      exact ⟨trivial, by simpa [checkDeepCode, bind, Except.bind] using h⟩
  | _, _, .trap, _ => ⟨trivial, rfl⟩

theorem checkNoRcAlts_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {x : Var} {alts : List Alt},
      checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      altsNoDynamicRc alts ∧
      checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, _, [], _ => ⟨trivial, rfl⟩
  | Δ, Γ, x, .mk key body :: rest, h => by
    unfold checkNoRcAlts at h
    cases hb : checkNoRcCode noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells with
    | error e => simp [hb, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hb, bind, Except.bind] at h
      obtain ⟨h1b, h2b⟩ := checkNoRcCode_sound_parts hb
      obtain ⟨h1r, h2r⟩ := checkNoRcAlts_sound_parts h
      exact ⟨⟨h1b, h1r⟩, by simp [checkDeepAlts, h2b, h2r, bind, Except.bind]⟩

theorem checkNoRcOpt_sound_parts {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {d : Option Code},
      checkNoRcOpt noRcFuns Δ Γ d borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells = .ok () →
      optNoDynamicRc d ∧
      checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true natCells = .ok ()
  | _, _, none, _ => ⟨trivial, rfl⟩
  | _, _, some _, h => checkNoRcCode_sound_parts h
end

theorem checkSemanticNoRcFuns_ok {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool} :
    ∀ {fs : List Fir.FunId},
      checkSemanticNoRcFuns F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs = .ok () →
      ∀ f, f ∈ fs → noRcFuns.contains f = true →
        ∃ fd body, F.fun? f = some fd ∧ candidate.get? f = some body ∧
          eraseCode body = fd.body ∧
          codeNoDynamicRc body ∧
          checkNoRcCode noRcFuns .leaf
            (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
              (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
            body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells = .ok ()
  | [], _, _, hm, _ => by cases hm
  | g :: gs, h, f, hm, hf => by
    unfold checkSemanticNoRcFuns at h
    cases hcg : noRcFuns.contains g with
    | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hcg] at hf; cases hf
      · exact checkSemanticNoRcFuns_ok h f hm' hf
    | true =>
      simp only [hcg, ↓reduceIte, bind, Except.bind] at h
      cases hfg : F.fun? g with
      | none => simp [hfg, throw, throwThe, MonadExceptOf.throw] at h
      | some gd =>
        cases hbg : candidate.get? g with
        | none => simp [hfg, hbg, throw, throwThe, MonadExceptOf.throw] at h
        | some body =>
          simp only [hfg, hbg] at h
          cases her : erases body gd.body with
          | false => simp [her, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            simp only [her, ↓reduceIte] at h
            cases hnr : checkNoRcCode noRcFuns .leaf
                (DeepCtx.entryWith (gd.params.map (·.1)) (borrows.getD g [])
                  (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1)
                body borrows uniqs duns (uniqs.getD g ([], false)).2 (duns.getD g ([], false)).2
                F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf) natCells with
            | error e => simp [hnr, throw, throwThe, MonadExceptOf.throw] at h
            | ok u =>
              cases u
              simp only [hnr] at h
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact ⟨gd, body, hfg, hbg, erases_sound body gd.body her,
                  (checkNoRcCode_sound_parts hnr).1, hnr⟩
              · exact checkSemanticNoRcFuns_ok h f hm' hf

/-- **Theorem T3 (Semantic `@[no_rc]` soundness):** when `checkSemanticNoRc` accepts a program
with `@[no_rc]` function set `noRcFuns`:
1. The whole program satisfies `checkDeepOwnedHonoured` (deep-uniqueness safety + T2 written
   `@borrowed`/`@unique` contracts honoured);
2. Every `f ∈ noRcFuns` erases to its FIR body, satisfies `codeNoDynamicRc` (zero `.inc`, zero
   `.ensureUnique`, every `reset`/`reuse` static-unique), and passes `checkNoRcCode` (closed
   `@[no_rc]` call graph, static-unique `dropSlot`, and every `.dec x` on a `dun` variable so its
   runtime drop is `PureFreeDrop` by `deepUniq_dropAll_pureFree`). -/
theorem checkSemanticNoRc_sound {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool}
    (h : checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells = true) :
    checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells = true ∧
    writtenHonoured F borrows uniqs = true ∧
    ∀ f, f < F.size → noRcFuns.contains f = true →
      ∃ fd body, F.fun? f = some fd ∧ candidate.get? f = some body ∧
        eraseCode body = fd.body ∧
        codeNoDynamicRc body ∧
        checkNoRcCode noRcFuns .leaf
          (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
            (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
          body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
          F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells = .ok () := by
  have hok := except_isOk h
  unfold checkSemanticNoRcE at hok
  cases hd : checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells
  · simp [hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
  · simp only [hd, ↓reduceIte] at hok
    have hwr : writtenHonoured F borrows uniqs = true := by
      simp only [checkDeepOwnedHonoured, Bool.and_eq_true] at hd
      exact hd.2
    exact ⟨rfl, hwr, fun f hf hmem => checkSemanticNoRcFuns_ok hok f (List.mem_range.mpr hf) hmem⟩

end IxCC.Own.Plain
