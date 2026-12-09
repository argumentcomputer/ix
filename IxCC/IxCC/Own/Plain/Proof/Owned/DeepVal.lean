import IxCC.Own.Plain.Proof.Owned.Reach
import IxCC.Own.Plain.Proof.Owned.Roots

/-! # Deep uniqueness of a value: heap lemmas

`DeepUniqVal` (`Reach.lean`): every heap cell reachable from `v` is `.live 1 .dyn` with zero
external owners, zero-arity leaves are table-valid, and the root is `UniqVal`.
* Under `Balance H external owned`, every field of a deep-unique cell is pairwise disjoint,
  appears once in the parent's fields, and has no other heap edge or owned token
  (`DeepUniqVal.field_disjoint`); it stays `DeepUniqVal` after a `reset` shell replacement and
  dead-field release (`DeepUniqVal.reset_field_after_drop`).
* Construction (`DeepUniqVal.alloc`, `DeepUniqVal.reuse`): a fresh constructor cell, or a
  static-unique reused slot, over `DeepUniqVal` fields is `DeepUniqVal`.
* Release (`deepUniq_dropAll_pureFree`, `deepUniq_leaf_freeOne`): `Rc.dropAll` on a
  `DeepUniqVal` value is a `PureFreeDrop`: it visits only `.live 1 .dyn` cells, frees every
  reachable cell and leaves every other cell untouched; on a leaf cell it is one
  `setCell H l .dead` (`Rt.Rc.Gen.freeLeaf`).
* Transport (`DeepUniqVal.of_isoPreserved`): a step preserving the value's reachable subtree
  (`PrivPreserved`) preserves `DeepUniqVal`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Fir (Var)

theorem refsIn_replicate_erased (n k : Nat) : refsIn k (List.replicate n RVal.erased) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, refsIn, ih]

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

/-! ## Release: `PureFreeDrop`, `deepUniq_dropAll_pureFree`, and leaf free -/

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

namespace IsoClosed

/-- Disjointness of a `DeepUniqVal` subtree from any distinct taken value in `Balance`. -/
theorem deepUniq_avoid_taken {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned taken rest : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hs : SameRefs owned (taken ++ rest))
    (hd : DeepUniqVal ctors H external owned v strictCtor0)
    (hvRest : ∀ l, v = .loc l → 0 < refsIn l rest) :
    ∀ u, u ∈ taken → ∀ k, ReachFromVal H v k → u ≠ .loc k := by
  intro u hu k hr hEq
  subst hEq
  cases hr with
  | root hv =>
    have hposT : 0 < refsIn k taken := refsIn_pos hu
    have hposR : 0 < refsIn k rest := hvRest k hv
    have hsK := hs k; rw [refsIn_append] at hsK
    subst hv
    obtain ⟨_, _, _, _, hrefs⟩ := hd.1
    omega
  | @step p rc m b _ _ hcp hmk =>
    obtain ⟨bk, hck, _, _⟩ := hd.2 k (.step ‹_› hcp hmk)
    have hdynK : dynCount H k = 1 := by simp [dynCount, hck]
    have hbalK := hb k
    have hsK := hs k; rw [refsIn_append] at hsK
    have hposT : 0 < refsIn k taken := refsIn_pos hu
    have hle := refsIn_fields_le hcp k
    have hposE := refsIn_pos hmk
    omega

end IsoClosed

/-- Transport `DeepUniqVal` across any step preserving its closed subtree `ReachFromVal H v`. -/
theorem DeepUniqVal.of_isoPreserved {ctors : List Lam.CtorInfo} {H H' : Heap nc}
    {external external' : Nat → Nat} {owned owned' : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hd : DeepUniqVal ctors H external owned v strictCtor0)
    (hpres : PrivPreserved H H' (ReachFromVal H v))
    (hext' : ∀ k, ReachFromVal H v k → external' k = 0)
    (hrootRef : ∀ l, v = .loc l → refsIn l owned' = 1) :
    DeepUniqVal ctors H' external' owned' v strictCtor0 := by
  have hReachBack : ∀ k, ReachFromVal H' v k → ReachFromVal H v k := by
    intro k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc m b q _ hcp hmq ih =>
      rw [(hpres p ih).1] at hcp
      exact .step ih hcp hmq
  refine ⟨?_, ?_⟩
  · cases v with
    | lit _ | erased => trivial
    | ctor0 c => exact hd.1
    | loc l =>
      obtain ⟨b, hc, _, hedge, _⟩ := hd.1
      have hrl : ReachFromVal H (.loc l) l := .root rfl
      exact ⟨b, (hpres l hrl).1.trans hc, hext' l hrl, (hpres l hrl).2.trans hedge, hrootRef l rfl⟩
  · intro k hrk
    have hrOld := hReachBack k hrk
    obtain ⟨bk, hck, _, hleaf⟩ := hd.2 k hrOld
    exact ⟨bk, (hpres k hrOld).1.trans hck, hext' k hrOld, hleaf⟩

/-- A value reachable from the external roots avoids a closed island with no external owners. -/
theorem IsoClosed.not_reachableFrom {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    (hiso : IsoClosed H iso) (hext : ∀ j, iso j → external j = 0)
    {v : RVal} (hr : ReachableFrom H external v) :
    ∀ k, iso k → v ≠ .loc k := by
  induction hr with
  | imm himm => intro k _ hEq; exact himm k hEq
  | @root l hr' =>
    intro k hk hEq; cases hEq
    have h0 := hext l hk
    omega
  | @field l rc m b u _ hcl hmu ih =>
    exact hiso.field_avoid (fun hl => ih l hl rfl) hcl hmu

/-- The cells reachable from `v` are the same in two heaps that agree on them. -/
theorem ReachFromVal.iff_of_privPreserved {H H' : Heap nc} {v : RVal}
    (hpres : PrivPreserved H H' (ReachFromVal H v)) (k : Nat) :
    ReachFromVal H' v k ↔ ReachFromVal H v k := by
  constructor
  · intro hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc m b q _ hcp hmq ih =>
      rw [(hpres p ih).1] at hcp
      exact .step ih hcp hmq
  · intro hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc m b q hrp hcp hmq ih =>
      rw [← (hpres p hrp).1] at hcp
      exact .step ih hcp hmq

/-- Allocation of a fresh cell whose fields are all `DeepUniqVal` in `H` produces a `DeepUniqVal`
root cell in `H' = (H.alloc .rc b).2`. -/
theorem DeepUniqVal.of_alloc_fields {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned' : List RVal} {b : Body} {strictCtor0 : Bool}
    (hu : UniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0)
    (hfields : ∀ u, u ∈ b.fields →
      (∀ c, u = .ctor0 c → strictCtor0 = true →
        ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0) ∧
      ∀ k, ReachFromVal H u k →
        ∃ bk, H.cell? k = some (.live 1 .dyn bk) ∧ external k = 0 ∧
          (∀ c, RVal.ctor0 c ∈ bk.fields → strictCtor0 = true →
            ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)) :
    DeepUniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0 := by
  refine ⟨hu, ?_⟩
  have hloc : (H.alloc .rc b).1 = .loc H.size := rfl
  have hcNew : (H.alloc .rc b).2.cell? H.size = some (.live 1 .dyn b) := by
    simp [Heap.alloc, Heap.cell?, Heap.size, AllocPol.mode]
  have hextNew : external H.size = 0 := by
    rw [hloc] at hu
    obtain ⟨_, _, hext, _, _⟩ := hu
    exact hext
  have hsplit : ∀ q, ReachFromVal (H.alloc .rc b).2 (.loc H.size) q →
      q = H.size ∨ ∃ u, u ∈ b.fields ∧ ReachFromVal H u q := by
    intro q hrq
    induction hrq with
    | root hv => cases hv; exact Or.inl rfl
    | @step p' rc'' m'' b'' q' hrp' hcp' hmq' ih =>
      rcases ih with rfl | ⟨u, hu', hru⟩
      · rw [hcNew] at hcp'
        obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp')
        exact Or.inr ⟨.loc q', hmq', .root rfl⟩
      · obtain ⟨bp', hcp0', _, _⟩ := (hfields u hu').2 p' hru
        have hlt' : p' < H.size := Proof.cell?_some hcp0'
        have hne' : p' ≠ H.cells.size := Nat.ne_of_lt hlt'
        have hcellEq' : (H.alloc .rc b).2.cell? p' = H.cell? p' := by
          simp [Heap.alloc, Heap.cell?, Array.getElem?_push, hne']
        rw [hcellEq'] at hcp'
        exact Or.inr ⟨u, hu', .step hru hcp' hmq'⟩
  intro k hrk
  rw [hloc] at hrk
  rcases hsplit k hrk with rfl | ⟨u, hu', hruk⟩
  · refine ⟨b, hcNew, hextNew, fun c hc => (hfields (.ctor0 c) hc).1 c rfl⟩
  · obtain ⟨bk, hck, hextk, hleaf⟩ := (hfields u hu').2 k hruk
    have hlt : k < H.size := Proof.cell?_some hck
    have hne : k ≠ H.cells.size := Nat.ne_of_lt hlt
    have hcellEq : (H.alloc .rc b).2.cell? k = H.cell? k := by
      simp [Heap.alloc, Heap.cell?, Array.getElem?_push, hne]
    exact ⟨bk, hcellEq.trans hck, hextk, hleaf⟩

/-- Reusing a unique cell `l` (`Rc.reuseCell H l b = some (r, H')`) with `DeepUniqVal` fields
that cannot reach `l` produces a `DeepUniqVal` root cell in `H'`. -/
theorem DeepUniqVal.of_reuse_fields {ctors : List Lam.CtorInfo} {H H' : Heap nc}
    {external : Nat → Nat} {owned' : List RVal} {l : Nat} {b : Body} {r : RVal} {strictCtor0 : Bool}
    (hreuse : Rc.reuseCell H l b = some (r, H'))
    (hu : UniqVal ctors H' external owned' r strictCtor0)
    (hfields : ∀ u, u ∈ b.fields →
      (∀ c, u = .ctor0 c → strictCtor0 = true →
        ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0) ∧
      (¬ ReachFromVal H u l) ∧
      ∀ k, ReachFromVal H u k →
        ∃ bk, H.cell? k = some (.live 1 .dyn bk) ∧ external k = 0 ∧
          (∀ c, RVal.ctor0 c ∈ bk.fields → strictCtor0 = true →
            ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)) :
    DeepUniqVal ctors H' external owned' r strictCtor0 := by
  unfold Rc.reuseCell at hreuse
  cases hc : H.cell? l with
  | none => simp [hc] at hreuse
  | some cell =>
    cases cell with
    | dead => simp [hc] at hreuse
    | live rc m shell =>
      cases m with
      | static => simp [hc] at hreuse
      | dyn =>
        cases rc with
        | zero => simp [hc] at hreuse
        | succ rc' =>
          cases rc' with
          | succ _ => simp [hc] at hreuse
          | zero =>
            simp only [hc, Option.some.injEq] at hreuse
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreuse
            have hl : l < H.size := Proof.cell?_some hc
            have hszDead : (setCell H l .dead).cells.size = H.cells.size := setCell_size H l .dead
            have hloc : ((setCell H l .dead).alloc .rc b).1 = .loc H.size := by
              simp [Heap.alloc, Heap.size, hszDead]
            change DeepUniqVal ctors (reusedHeap H l b) external owned'
              ((setCell H l .dead).alloc .rc b).1 strictCtor0
            change UniqVal ctors (reusedHeap H l b) external owned'
              ((setCell H l .dead).alloc .rc b).1 strictCtor0 at hu
            rw [hloc] at hu ⊢
            refine ⟨hu, ?_⟩
            obtain ⟨_, _, hextNew, _, _⟩ := hu
            have hcNew : (reusedHeap H l b).cell? H.size = some (.live 1 .dyn b) := by
              rw [reusedHeap_cell hl b H.size]; simp
            have hcell_lt : ∀ k, k < H.size → k ≠ l → (reusedHeap H l b).cell? k = H.cell? k := by
              intro k hlt hne
              rw [reusedHeap_cell hl b k, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right hne.symm]
            have hsplit : ∀ q, ReachFromVal (reusedHeap H l b) (.loc H.size) q →
                q = H.size ∨ ∃ u, u ∈ b.fields ∧ ReachFromVal H u q := by
              intro q hrq
              induction hrq with
              | root hv => cases hv; exact Or.inl rfl
              | @step p' rc'' m'' b'' q' hrp' hcp' hmq' ih =>
                rcases ih with rfl | ⟨u, hu', hru⟩
                · rw [hcNew] at hcp'
                  obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp')
                  exact Or.inr ⟨.loc q', hmq', .root rfl⟩
                · obtain ⟨bp', hcp0', _, _⟩ := (hfields u hu').2.2 p' hru
                  have hlt' : p' < H.size := Proof.cell?_some hcp0'
                  have hne' : p' ≠ l := fun he => (hfields u hu').2.1 (he ▸ hru)
                  rw [hcell_lt p' hlt' hne'] at hcp'
                  exact Or.inr ⟨u, hu', .step hru hcp' hmq'⟩
            intro k hrk
            rcases hsplit k hrk with rfl | ⟨u, hu', hruk⟩
            · refine ⟨b, hcNew, hextNew, fun c hc' => (hfields (.ctor0 c) hc').1 c rfl⟩
            · obtain ⟨bk, hck, hextk, hleaf⟩ := (hfields u hu').2.2 k hruk
              have hlt : k < H.size := Proof.cell?_some hck
              have hne : k ≠ l := fun he => (hfields u hu').2.1 (he ▸ hruk)
              exact ⟨bk, (hcell_lt k hlt hne).trans hck, hextk, hleaf⟩

/-- A deeply unique value whose reachable cells form a closed island of the heap: no cell outside
the island points into it. The closure follows from `DeepUniqVal` under a `Balance`
(`DunVal.of_balance`); it is kept explicitly so that it survives while tokens are in flight. -/
def DunVal (ctors : List Lam.CtorInfo) (H : Heap nc) (external : Nat → Nat)
    (owned : List RVal) (v : RVal) (strictCtor0 : Bool := true) : Prop :=
  DeepUniqVal ctors H external owned v strictCtor0 ∧ IsoClosed H (ReachFromVal H v)

namespace DunVal

variable {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat} {strictCtor0 : Bool}

theorem of_balance {owned : List RVal} {v : RVal}
    (hb : Balance H external owned) (hd : DeepUniqVal ctors H external owned v strictCtor0) :
    DunVal ctors H external owned v strictCtor0 :=
  ⟨hd, IsoClosed.of_deepUniqVal hb hd⟩

/-- A fresh cell whose fields reach only `.live 1 .dyn` cells with no external owner. -/
theorem of_alloc_fields {owned' : List RVal} {b : Body}
    (hb : Balance (H.alloc .rc b).2 external owned')
    (hu : UniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0)
    (hfields : ∀ u, u ∈ b.fields →
      (∀ c, u = .ctor0 c → strictCtor0 = true →
        ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0) ∧
      ∀ k, ReachFromVal H u k →
        ∃ bk, H.cell? k = some (.live 1 .dyn bk) ∧ external k = 0 ∧
          (∀ c, RVal.ctor0 c ∈ bk.fields → strictCtor0 = true →
            ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)) :
    DunVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0 :=
  of_balance hb (DeepUniqVal.of_alloc_fields hu hfields)

/-- A unique cell reused in place whose fields cannot reach it and reach only `.live 1 .dyn`
cells with no external owner. -/
theorem of_reuse_fields {owned' : List RVal} {l : Nat} {b : Body} {r : RVal} {H' : Heap nc}
    (hreuse : Rc.reuseCell H l b = some (r, H'))
    (hb : Balance H' external owned')
    (hu : UniqVal ctors H' external owned' r strictCtor0)
    (hfields : ∀ u, u ∈ b.fields →
      (∀ c, u = .ctor0 c → strictCtor0 = true →
        ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0) ∧
      (¬ ReachFromVal H u l) ∧
      ∀ k, ReachFromVal H u k →
        ∃ bk, H.cell? k = some (.live 1 .dyn bk) ∧ external k = 0 ∧
          (∀ c, RVal.ctor0 c ∈ bk.fields → strictCtor0 = true →
            ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)) :
    DunVal ctors H' external owned' r strictCtor0 :=
  of_balance hb (DeepUniqVal.of_reuse_fields hreuse hu hfields)

theorem of_immUniq {owned : List RVal} {v : RVal} (h : ImmUniq ctors v strictCtor0) :
    DunVal ctors H external owned v strictCtor0 :=
  ⟨h.toDeepUniqVal, ⟨fun _ hr => False.elim (ReachFromVal.imm_false h.1 hr),
    fun _ _ _ _ _ _ _ hr => False.elim (ReachFromVal.imm_false h.1 hr)⟩⟩

theorem sameRefs {a b : List RVal} {v : RVal} (hs : ∀ k, refsIn k a = refsIn k b)
    (h : DunVal ctors H external a v strictCtor0) : DunVal ctors H external b v strictCtor0 :=
  ⟨h.1.sameRefs hs, h.2⟩

/-- The root of a heap-valued `DunVal` is counted once in the owner list. -/
theorem root_refs {owned : List RVal} {l : Nat}
    (h : DunVal ctors H external owned (.loc l) strictCtor0) : refsIn l owned = 1 := by
  obtain ⟨_, _, _, _, hr⟩ := h.1.1
  exact hr

/-- Transport across a heap step that leaves the island's cells and their edge counts unchanged. -/
theorem of_privPreserved {H' : Heap nc} {owned owned' : List RVal} {v : RVal}
    (hd : DunVal ctors H external owned v strictCtor0)
    (hpres : PrivPreserved H H' (ReachFromVal H v))
    (hrootRef : ∀ l, v = .loc l → refsIn l owned' = 1) :
    DunVal ctors H' external owned' v strictCtor0 := by
  refine ⟨hd.1.of_isoPreserved hpres
    (fun k hk => by obtain ⟨_, _, hext, _⟩ := hd.1.2 k hk; exact hext) hrootRef, ?_⟩
  have hc := hd.2.of_privPreserved hpres
  have heq : ReachFromVal H' v = ReachFromVal H v :=
    funext fun k => propext (ReachFromVal.iff_of_privPreserved hpres k)
  rw [heq]
  exact hc

/-- Transport across a heap step with the same heap and an owner list that keeps the root's count. -/
theorem of_rootRefs {owned owned' : List RVal} {v : RVal}
    (hd : DunVal ctors H external owned v strictCtor0)
    (hrootRef : ∀ l, v = .loc l → refsIn l owned' = 1) :
    DunVal ctors H external owned' v strictCtor0 := by
  refine ⟨⟨?_, hd.1.2⟩, hd.2⟩
  cases v with
  | loc l =>
    obtain ⟨b, hc, hext, hedge, _⟩ := hd.1.1
    exact ⟨b, hc, hext, hedge, hrootRef l rfl⟩
  | ctor0 c => exact hd.1.1
  | lit _ | erased => trivial

/-- Same heap, another owner list in which the value is still unique. -/
theorem of_uniqVal {owned owned' : List RVal} {v : RVal}
    (hd : DunVal ctors H external owned v strictCtor0)
    (hu : UniqVal ctors H external owned' v strictCtor0) :
    DunVal ctors H external owned' v strictCtor0 :=
  hd.of_rootRefs (fun l hl => by subst hl; obtain ⟨_, _, _, _, hr⟩ := hu; exact hr)

end DunVal

theorem natSet_contains_erase {m : Src.NatSet} {x y : Nat} :
    (m.erase x).contains y = true ↔ y ≠ x ∧ m.contains y = true := by
  simp only [Src.NatMap.contains, Src.NatMap.get?_erase]
  by_cases h : y = x
  · simp [h]
  · simp [h]

theorem deep_contains_insert {m : Src.NatSet} {x y : Nat} :
    (Src.NatSet.insert m x).contains y = true ↔ y = x ∨ m.contains y = true := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : y = x
  · simp [h]
  · simp [h]

end IxCC.Own.Plain
