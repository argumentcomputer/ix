import IxCC.Own.Plain.Proof.Owned.DeepIso

/-! # Step lemmas for `checkDeepCode`

Each step wraps the corresponding flat `Owned/*` step lemma on `st.flat`, inverts the runtime
evaluator outcome to establish `IsoPreserved` on `st.localIso keepDun`, and transports
`DeepUniqVal` across all surviving `dun` variables via `DeepOwnedState.transportDun`.
For `reset` on a `dun` scrutinee (`Γ.isDun x = true`), the promoted live fields enter both `uniq`
and `dun` via `DeepUniqVal.reset_field_after_drop`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Section 1: Isolation and `DeepUniqVal` helpers -/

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

theorem IsoPreserved.inc_n {H H' : Heap nc} {iso : Nat → Prop} {u : RVal} {n : Nat}
    (hiso : IsoClosed H iso) (hu : ∀ k, iso k → u ≠ .loc k)
    (hi : Rc.inc H u n = some H') :
    IsoPreserved H H' iso ∧ IsoClosed H' iso := by
  cases u with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.inc, changeCount, Option.some.injEq] at hi
    subst hi; exact ⟨IsoPreserved.refl H iso, hiso⟩
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.inc, changeCount, hc] at hi
    | some cell =>
      cases cell with
      | dead => simp [Rc.inc, changeCount, hc] at hi
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.inc, changeCount, hc, Option.some.injEq] at hi
          subst hi; exact ⟨IsoPreserved.refl H iso, hiso⟩
        | dyn =>
          by_cases hz : rc = 0
          · simp [Rc.inc, changeCount, hc, hz] at hi
          · rw [inc_dyn hc (by omega) n] at hi
            cases hi
            have hl : l < H.size := Proof.cell?_some hc
            have hnl : ¬ iso l := fun h => hu l h rfl
            have hsz : (setCell H l (.live (rc + n) .dyn b)).size = H.size := setCell_size H l _
            have hpres : IsoPreserved H (setCell H l (.live (rc + n) .dyn b)) iso := by
              intro k hk
              have hne : l ≠ k := fun heq => hnl (heq ▸ hk)
              refine ⟨by rw [setCell_cell H l _ hl k, ite_eq_right hne], ?_⟩
              exact edgeCount_set_count hc k
            refine ⟨hpres, fun k hk => by rw [hsz]; exact hiso.1 k hk, ?_⟩
            intro p rc' m' b' hnp hcp k hk
            rw [setCell_cell H l _ hl p] at hcp
            by_cases hlp : l = p
            · subst hlp
              simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcp
              obtain ⟨_, _, rfl⟩ := hcp
              exact hiso.2 l rc .dyn b hnl hc k hk
            · rw [ite_eq_right hlp] at hcp
              exact hiso.2 p rc' m' b' hnp hcp k hk

theorem IsoPreserved.allocListStep {consCtor : Fir.CtorInfo} {iso : Nat → Prop} :
    ∀ {H H' : Heap nc} {acc r : RVal} {xs : List RVal},
      IsoClosed H iso →
      (∀ k, iso k → acc ≠ .loc k) →
      (∀ u, u ∈ xs → ∀ k, iso k → u ≠ .loc k) →
      Own.Plain.allocListStep consCtor H acc xs = some (r, H') →
      IsoPreserved H H' iso ∧ IsoClosed H' iso ∧ (∀ k, iso k → r ≠ .loc k)
  | H, _, acc, _, [], hiso, hacc, _, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨IsoPreserved.refl H iso, hiso, hacc⟩
  | H, H', acc, r, x :: xs, hiso, hacc, hav, h => by
    unfold Own.Plain.allocListStep at h
    cases hi : Rc.inc H x 1 with
    | none => simp [hi, bind, Option.bind] at h
    | some H₁ =>
      simp only [hi, bind, Option.bind] at h
      obtain ⟨hp1, hcl1⟩ := IsoPreserved.inc hiso (hav x List.mem_cons_self) hi
      have hbf : ∀ k, iso k → refsIn k [x, acc] = 0 := by
        intro k hk
        have h1 : x ≠ .loc k := hav x List.mem_cons_self k hk
        have h2 : acc ≠ .loc k := hacc k hk
        simp [refsIn, h1, h2]
      obtain ⟨hp2, hcl2⟩ := IsoPreserved.alloc hcl1 (b := { ctor := consCtor, fields := [x, acc] }) hbf
      have hlocNot : ∀ k, iso k → (H₁.alloc .rc { ctor := consCtor, fields := [x, acc] }).1 ≠ .loc k := by
        intro k hk hEq
        simp only [Heap.alloc, RVal.loc.injEq] at hEq
        have hlt := hcl1.1 k hk
        simp only [Heap.size] at hlt
        omega
      obtain ⟨hp3, hcl3, hrNot⟩ := IsoPreserved.allocListStep hcl2 hlocNot
        (fun u hu => hav u (List.mem_cons_of_mem _ hu)) h
      exact ⟨(hp1.trans hp2).trans hp3, hcl3, hrNot⟩

theorem IsoPreserved.allocList {nilCtor consCtor : Fir.CtorInfo} {iso : Nat → Prop}
    {H H' : Heap nc} {r : RVal} {xs : List RVal}
    (hcl : IsoClosed H iso)
    (hav : ∀ u, u ∈ xs → ∀ k, iso k → u ≠ .loc k)
    (h : Own.Plain.allocList nilCtor consCtor H xs = some (r, H')) :
    IsoPreserved H H' iso ∧ IsoClosed H' iso ∧ (∀ k, iso k → r ≠ .loc k) :=
  IsoPreserved.allocListStep hcl (fun _ _ hEq => by cases hEq)
    (fun u hu => hav u (List.mem_reverse.mp hu)) h

theorem IsoPreserved.reusedHeap_of_cell {H : Heap nc} {iso : Nat → Prop} {l : Nat} {shell b : Body}
    (hiso : IsoClosed H iso) (hnl : ¬ iso l)
    (hcl : H.cell? l = some (.live 1 .dyn shell))
    (hbf : ∀ k, iso k → refsIn k b.fields = 0) :
    IsoPreserved H (reusedHeap H l b) iso ∧ IsoClosed (reusedHeap H l b) iso := by
  have hreuse : Rc.reuseCell H l b = some (.loc H.size, reusedHeap H l b) := by
    have hsz : (setCell H l .dead).cells.size = H.cells.size := setCell_size H l .dead
    simp [Rc.reuseCell, hcl, reusedHeap, Heap.alloc, Heap.size, hsz]
  exact IsoPreserved.reuseCell hiso hnl hbf hreuse

/-- If `x` holds a token (`tokens x > 0`) and `y ≠ x` is a non-immediate `dun` variable,
then `x`'s value cannot be any location reachable from `y`. -/
theorem DeepOwnedState.tok_avoid_dun {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x y : Var} {vx vy : RVal} (hne : y ≠ x)
    (htx : 0 < Γ.ctx.tokens x) (hvx : ρo.get? x = some vx)
    (hyd : Γ.isDun y = true) (hni : Γ.ctx.isImm y = false) (hvy : ρo.get? y = some vy) :
    ∀ k, ReachFromVal H vy k → vx ≠ .loc k := by
  intro k hrk hEq; subst hEq
  obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
  have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
  obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk y (st.dunSubUniq y hyd)
  have hty : Γ.ctx.tokens y = 1 := (hmeta hni).1
  obtain ⟨toks, htok, hroots⟩ := st.flat.roots
  have hmx : x ∈ toks := htok.mem htx
  have hmy : y ∈ toks := htok.mem (by omega)
  cases hrk with
  | root hv =>
    subst hv
    have hge2 := envRoots_distinct_ne hroots hne hmy hmx hvy hvx
    obtain ⟨_, _, _, _, hrefs⟩ := hd.1
    rw [refsIn_append] at hrefs
    omega
  | @step p rc' m' b' _ _ hcp hmk =>
    obtain ⟨bk, hck, hextk, _⟩ := hd.2 k (.step ‹_› hcp hmk)
    have hbal := st.flat.counts k
    have hdyn : dynCount H k = 1 := by simp [dynCount, hck]
    have hposE : 0 < edgeCount H k := by
      have h1 := refsIn_fields_le hcp k
      have h2 := refsIn_pos hmk
      omega
    have hposO : 0 < refsIn k owned := refsIn_pos (hroots.member hmx hvx)
    rw [refsIn_append] at hbal
    omega

/-- A live reset slot cannot hold any location reachable from a non-immediate `dun` variable. -/
theorem DeepOwnedState.slot_avoid_dun {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {s cls : Nat} {u : Bool} {sv : RVal}
    (hrs : Γ.ctx.rset.get? s = some (cls, u)) (hsv : slots.get? s = some sv)
    {y : Var} {vy : RVal}
    (hyd : Γ.isDun y = true) (hni : Γ.ctx.isImm y = false) (hvy : ρo.get? y = some vy) :
    ∀ k, ReachFromVal H vy k → sv ≠ .loc k := by
  intro k hrk hEq; subst hEq
  obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
  have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
  obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk y (st.dunSubUniq y hyd)
  have hty : Γ.ctx.tokens y = 1 := (hmeta hni).1
  obtain ⟨toks, htok, hroots⟩ := st.flat.roots
  obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
  have hms : RVal.loc k ∈ slotVals :=
    hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs])) hsv
  have hposS : 0 < refsIn k slotVals := refsIn_pos hms
  cases hrk with
  | root hv =>
    subst hv
    have hmy : RVal.loc k ∈ owned := hroots.member (htok.mem (by omega)) hvy
    have hposO : 0 < refsIn k owned := refsIn_pos hmy
    obtain ⟨_, _, _, _, hrefs⟩ := hd.1
    rw [refsIn_append] at hrefs
    omega
  | @step p rc' m' b' _ _ hcp hmk =>
    obtain ⟨bk, hck, hextk, _⟩ := hd.2 k (.step ‹_› hcp hmk)
    have hbal := st.flat.counts k
    have hdyn : dynCount H k = 1 := by simp [dynCount, hck]
    have hposE : 0 < edgeCount H k := by
      have h1 := refsIn_fields_le hcp k
      have h2 := refsIn_pos hmk
      omega
    rw [refsIn_append] at hbal
    omega

/-- Two distinct live reset slots cannot hold the same heap location. -/
theorem DeepOwnedState.slot_avoid_other_slot {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {s s' cls cls' : Nat} {u u' : Bool} {sv : RVal} {k : Nat}
    (hne : s' ≠ s)
    (hrs : Γ.ctx.rset.get? s = some (cls, u)) (hsv : slots.get? s = some sv)
    (hrs' : Γ.ctx.rset.get? s' = some (cls', u')) (hsl' : slots.get? s' = some (.loc k)) :
    sv ≠ .loc k := by
  intro hEq; subst hEq
  obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s' cls' u' hrs'
  have : sv' = .loc k := Option.some.inj (hsv'.symm.trans hsl'); subst this
  rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefs⟩
  · cases h
  · cases hEq'
    obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
    have hm1 : s ∈ skeys := (hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs])
    have hm2 : s' ∈ skeys := (hsk.mem s').mpr (by simp [Src.NatMap.contains, hrs'])
    have hge2 := envRoots_distinct_ne hsroots hne hm2 hm1 hsl' hsv
    rw [refsIn_append] at hrefs
    omega

/-- A caller-borrowed (`pbrw`) value cannot be any location reachable from a `dun` variable. -/
theorem DeepOwnedState.pbrw_avoid_dun {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x y : Var} {vx vy : RVal}
    (hpb : Γ.ctx.isPbrw x = true) (hvx : ρo.get? x = some vx)
    (hyd : Γ.isDun y = true) (hvy : ρo.get? y = some vy) :
    ∀ k, ReachFromVal H vy k → vx ≠ .loc k := by
  intro k hrk hEq; subst hEq
  obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
  have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
  obtain ⟨vx', hvx', hreach⟩ := st.flat.pbrwOk x hpb
  have : vx' = .loc k := Option.some.inj (hvx'.symm.trans hvx); subst vx'
  exact (IsoClosed.of_deepUniqVal st.flat.counts hd).not_reachableFrom
    (fun j hrj => by obtain ⟨_, _, hext, _⟩ := hd.2 j hrj; exact hext) hreach k hrk rfl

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

/-- Immediate-fill array allocation (`Array.replicate n fill` with immediate `fill` satisfying
`ImmUniq`) yields a `DeepUniqVal` cell. -/
theorem DeepUniqVal.of_imm_fields_alloc {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned' : List RVal} {b : Body} {strictCtor0 : Bool}
    (hu : UniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0)
    (himm : ∀ u, u ∈ b.fields → ImmUniq ctors u strictCtor0) :
    DeepUniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0 :=
  DeepUniqVal.of_alloc_fields hu (fun u hu' =>
    ⟨fun c he => by subst he; exact (himm (.ctor0 c) hu').2,
     fun _ hr => False.elim (ReachFromVal.imm_false (himm u hu').1 hr)⟩)

/-- `placeCopy` on `push (.ctor0 (Fir.arrInfo 0)) v` where `v` is `DeepUniqVal`: the `incList H [v]`
and `dropAll _ [.ctor0 _, v]` cancel, leaving every cell `< H.size` identical to `H` and producing
a `DeepUniqVal` fresh array cell `[v]`. -/
theorem placeCopy_push_empty_dun {ctors : List Lam.CtorInfo} {H H' : Heap nc}
    {external : Nat → Nat} {owned owned' : List RVal} {v r : RVal} {strictCtor0 : Bool}
    (hdv : DeepUniqVal ctors H external owned v strictCtor0)
    (hcopy : placeCopy H .push [.ctor0 (Fir.arrInfo 0), v] [v] = .ok (r, H'))
    (hu : UniqVal ctors H' external owned' r strictCtor0) :
    DeepUniqVal ctors H' external owned' r strictCtor0 := by
  unfold placeCopy at hcopy
  simp only [incList, arrSig, consumedVals] at hcopy
  cases v with
  | lit l =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.lit l])).2 [.ctor0 (Fir.arrInfo 0), .lit l] =
        some (H.alloc .rc (arrBody [.lit l])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), trivial⟩
  | ctor0 c =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.ctor0 c])).2 [.ctor0 (Fir.arrInfo 0), .ctor0 c] =
        some (H.alloc .rc (arrBody [.ctor0 c])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), hdv.1⟩
  | erased =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.erased])).2 [.ctor0 (Fir.arrInfo 0), .erased] =
        some (H.alloc .rc (arrBody [.erased])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), trivial⟩
  | loc lv =>
    obtain ⟨bv, hcv, _, _, _⟩ := hdv.1
    have hlt : lv < H.size := Proof.cell?_some hcv
    rw [inc_dyn hcv (by omega) 1] at hcopy
    let H₁ := setCell H lv (.live 2 .dyn bv)
    let H₂ := (H₁.alloc .rc (arrBody [.loc lv])).2
    have hsz1 : H₁.cells.size = H.cells.size := setCell_size H lv _
    have hne1 : lv ≠ H₁.cells.size := by rw [hsz1]; exact Nat.ne_of_lt hlt
    have hcv2 : H₂.cell? lv = some (.live 2 .dyn bv) := by
      simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hne1, ↓reduceIte]
      exact (setCell_cell H lv _ hlt lv).trans (ite_eq_left rfl)
    have hdrop : Rc.dropAll H₂ [.ctor0 (Fir.arrInfo 0), .loc lv] =
        some (setCell H₂ lv (.live 1 .dyn bv)) := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      have hrel : Rc.releaseOne H₂ (.loc lv) [] = some (setCell H₂ lv (.live 1 .dyn bv), []) := by
        simp [Rc.releaseOne, hcv2]
      rw [Rc.dropAll.eq_def]; simp only
      split
      · next h => rw [hrel] at h; cases h
      · next H' ps' h =>
        rw [hrel] at h; cases h
        rw [Rc.dropAll.eq_def]
    change Result.ofOption ((Rc.dropAll H₂ [.ctor0 (Fir.arrInfo 0), .loc lv]).map
      ((H₁.alloc .rc (arrBody [.loc lv])).1, ·)) = .ok (r, H') at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    have hlocEq : (H₁.alloc .rc (arrBody [.loc lv])).1 = (H.alloc .rc (arrBody [.loc lv])).1 := by
      simp [Heap.alloc, hsz1]
    have hcellEq : ∀ k, (setCell H₂ lv (.live 1 .dyn bv)).cell? k =
        (H.alloc .rc (arrBody [.loc lv])).2.cell? k := by
      intro k
      have hlt2 : lv < H₂.size := by
        simp only [H₂, Heap.alloc, Heap.size, Array.size_push, hsz1]
        change lv < H.size at hlt; simp only [Heap.size] at hlt; omega
      rw [setCell_cell H₂ lv _ hlt2 k]
      by_cases hkl : lv = k
      · subst hkl
        have hne : lv ≠ H.cells.size := Nat.ne_of_lt hlt
        simp only [↓reduceIte, Heap.alloc, Heap.cell?, Array.getElem?_push, hne]
        exact hcv.symm
      · rw [ite_eq_right hkl]
        simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hsz1]
        by_cases hks : k = H.cells.size
        · simp [hks]
        · simp only [hks, ↓reduceIte]
          change H₁.cell? k = H.cell? k
          rw [setCell_cell H lv _ hlt k, ite_eq_right hkl]
    have hHeq : setCell H₂ lv (.live 1 .dyn bv) = (H.alloc .rc (arrBody [.loc lv])).2 := by
      cases hs : setCell H₂ lv (.live 1 .dyn bv) with
      | mk cs1 =>
        cases ha : (H.alloc .rc (arrBody [.loc lv])).2 with
        | mk cs2 =>
          congr 1
          apply Array.ext'
          apply List.ext_getElem?
          intro k
          have hk := hcellEq k
          rw [hs, ha] at hk
          simpa [Heap.cell?] using hk
    rw [hHeq, hlocEq] at hu ⊢
    apply DeepUniqVal.of_alloc_fields hu
    intro u hu'
    simp only [arrBody, List.mem_singleton] at hu'
    subst hu'
    exact ⟨(fun _ h => by cases h), hdv.2⟩


/-! ## Section 2: `inc`, `dec`, `dropSlot`, `ensureUnique`, `reuse`, `setCtor` steps -/

private theorem release_avail_of_epochs {Γ : Ctx}
    (he : ∀ x e, Γ.brw.get? x = some e → e ≤ Γ.epoch)
    {y : Var} (hy : Γ.release.avail y = true) : Γ.avail y = true := by
  simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.release,
    Bool.or_eq_true] at hy ⊢
  rcases hy with ((hi | ht) | hb) | hpb
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inl (Or.inl (Or.inr ht))
  · have := he y (Γ.epoch + 1) (eq_of_beq hb); omega
  · exact Or.inr hpb

private theorem evalArgs_mem_arg_deep {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := evalArgs_mem_arg_deep has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem takeArgsCheckDun_dunSubUniq :
    ∀ {Γa Γb : DeepCtx} {as : List Arg} {allD : Bool},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeArgsCheckDun as = .ok (Γb, allD) →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, [], _, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun, Except.ok.injEq, Prod.mk.injEq] at hta
    obtain ⟨rfl, _⟩ := hta; exact hsubA z hz
  | Γa, Γb, .lit _ :: as, allD, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    exact takeArgsCheckDun_dunSubUniq hsubA hta z hz
  | Γa, Γb, .erased :: as, allD, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    exact takeArgsCheckDun_dunSubUniq hsubA hta z hz
  | Γa, Γb, .var z0 :: as, allD, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    cases htz : Γa.take z0 with
    | error _ => simp [htz, bind, Except.bind] at hta
    | ok Γm =>
      simp only [htz, bind, Except.bind] at hta
      cases htr : Γm.takeArgsCheckDun as with
      | error _ => simp [htr] at hta
      | ok p =>
        obtain ⟨Γr, dr⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hta
        obtain ⟨rfl, _⟩ := hta
        obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
        apply takeArgsCheckDun_dunSubUniq _ htr z hz
        intro y hy
        rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
        · rw [DeepCtx.isDun, hiz hiz0] at hy
          rw [hEqM]; exact hsubA y hy
        · rw [DeepCtx.isDun, hniz hiz0] at hy
          obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
          rw [hEqM]
          have huA := hsubA y hyd
          simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
          exact huA

private theorem takeArgsCheckDun_arg_prop :
    ∀ {Γa Γb : DeepCtx} {as : List Arg} {allD : Bool},
      Γa.takeArgsCheckDun as = .ok (Γb, allD) →
      ∀ z, Arg.var z ∈ as →
        Γa.ctx.avail z = true ∧
        (Γa.ctx.isImm z = false → 0 < Γa.ctx.tokens z ∧ Γb.isDun z = false)
  | _, _, [], _, _, _, hmz => by cases hmz
  | Γa, Γb, .lit _ :: as, allD, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    rcases List.mem_cons.mp hmz with hEq | hmz'
    · cases hEq
    · exact takeArgsCheckDun_arg_prop hta z hmz'
  | Γa, Γb, .erased :: as, allD, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    rcases List.mem_cons.mp hmz with hEq | hmz'
    · cases hEq
    · exact takeArgsCheckDun_arg_prop hta z hmz'
  | Γa, Γb, .var z0 :: as, allD, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    cases htz : Γa.take z0 with
    | error _ => simp [htz, bind, Except.bind] at hta
    | ok Γm =>
      simp only [htz, bind, Except.bind] at hta
      cases htr : Γm.takeArgsCheckDun as with
      | error _ => simp [htr] at hta
      | ok p =>
        obtain ⟨Γr, dr⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hta
        obtain ⟨rfl, _⟩ := hta
        obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
        obtain ⟨_, hsubR⟩ := DeepCtx.takeArgsCheckDun_ctx htr
        rcases List.mem_cons.mp hmz with hEq | hmz'
        · cases hEq
          rcases Ctx.take_ok htzc with ⟨hiz0, _⟩ | ⟨hiz0, n, hn, _⟩
          · exact ⟨by simp [Ctx.avail_eq, hiz0], fun hni => absurd hiz0 (by simp [hni])⟩
          · refine ⟨by simp [Ctx.avail_eq, Ctx.tokens_eq, hn], fun hni => ⟨by simp [Ctx.tokens_eq, hn], ?_⟩⟩
            cases hbd : Γr.isDun z0 with
            | false => rfl
            | true =>
              have hm := hsubR z0 hbd
              rw [DeepCtx.isDun, hniz hni] at hm
              exact absurd (natSet_contains_erase.mp hm).1 (by simp)
        · obtain ⟨havM, hniM⟩ := takeArgsCheckDun_arg_prop htr z hmz'
          have hwkM := Ctx.take_weaker htzc
          refine ⟨hwkM.avail havM, fun hni => ?_⟩
          have hniM' : Γm.ctx.isImm z = false := by rw [hwkM.isImm z]; exact hni
          obtain ⟨htokM, hbdF⟩ := hniM hniM'
          have hle := hwkM.tokens z
          exact ⟨by omega, hbdF⟩

theorem deep_inc_step {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} {n : Nat} (hc : Γ.inc x n = .ok Γ') :
    ∃ H' owned',
      evalAction ρo H (.inc x n) = .ok H' ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned' lex Δ Jf Jo
        borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hctx, hi, hni⟩ := DeepCtx.inc_ctx hc
  obtain ⟨H', owned', hact, flat', hreach, _⟩ := inc_step st.flat hctx
  have hact' : ∃ vx, ρo.get? x = some vx ∧ Rc.inc H vx n = some H' := by
    simp only [evalAction] at hact
    cases hvx : ρo.get? x with
    | none => simp [hvx] at hact
    | some vx =>
      simp only [hvx, Result.ofOption] at hact
      cases hri : Rc.inc H vx n with
      | none => simp [hri] at hact
      | some H1 =>
        simp only [hri, Result.ok.injEq] at hact
        exact ⟨vx, rfl, hri.trans (congrArg some hact)⟩
  obtain ⟨vx, hvx, hinc⟩ := hact'
  have hincProp : Γ.ctx.avail x = true ∧ Γ'.ctx.pbrw = Γ.ctx.pbrw ∧ Γ'.ctx.rset = Γ.ctx.rset ∧
      (∀ y, Γ'.ctx.isImm y = Γ.ctx.isImm y) ∧
      (∀ y, Γ'.ctx.avail y = true → Γ.ctx.avail y = true) ∧
      (Γ.ctx.isImm x = true → Γ'.ctx = Γ.ctx) ∧
      (∀ y, y ≠ x → Γ'.ctx.isUniq y = Γ.ctx.isUniq y) := by
    unfold Ctx.inc at hctx
    cases hn : (n != 1) with
    | true => simp [hn] at hctx
    | false =>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at hctx
      cases hix : Γ.ctx.isImm x with
      | true =>
        simp only [hix, ↓reduceIte, Except.ok.injEq] at hctx
        rw [← hctx]
        exact ⟨by simp [Ctx.avail_eq, hix], rfl, rfl, fun _ => rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl⟩
      | false =>
        simp only [hix, Bool.false_eq_true, ↓reduceIte] at hctx
        by_cases ht : 0 < Γ.ctx.tokens x
        · simp only [ht, ↓reduceIte, Except.ok.injEq] at hctx
          rw [← hctx]
          refine ⟨by simp [Ctx.avail_eq, ht], rfl, rfl, fun _ => rfl, fun y hy => ?_,
            fun h => by simp at h, fun y hne => ?_⟩
          · by_cases hyx : y = x
            · subst hyx; simp [Ctx.avail_eq, ht]
            · simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                Ctx.clearUniq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
              exact hy
          · simp [Ctx.isUniq, Ctx.clearUniq, Ctx.addOwn, Src.NatMap.contains, Src.NatMap.get?_erase, hne]
        · simp only [ht, ↓reduceIte] at hctx
          cases hpb : Γ.ctx.isPbrw x with
          | true =>
            simp only [hpb, ↓reduceIte, Except.ok.injEq] at hctx
            rw [← hctx]
            refine ⟨by simp [Ctx.avail_eq, hpb], rfl, rfl, fun _ => rfl, fun y hy => ?_,
              fun h => by simp at h, fun y hne => ?_⟩
            · by_cases hyx : y = x
              · subst hyx; simp [Ctx.avail_eq, hpb]
              · simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                  Ctx.clearUniq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
                exact hy
            · simp [Ctx.isUniq, Ctx.clearUniq, Ctx.addOwn, Src.NatMap.contains, Src.NatMap.get?_erase, hne]
          | false =>
            simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hctx
            cases hbr : Γ.ctx.borrowed x with
            | true =>
              simp only [hbr, ↓reduceIte, Except.ok.injEq] at hctx
              rw [← hctx]
              refine ⟨by simp [Ctx.avail_eq, hbr], rfl, rfl, fun _ => rfl, fun y hy => ?_,
                fun h => by simp at h, fun y hne => ?_⟩
              · by_cases hyx : y = x
                · subst hyx; simp [Ctx.avail_eq, hbr]
                · simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                    Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx,
                    ↓reduceIte] at hy ⊢
                  exact hy
              · simp [Ctx.isUniq, Ctx.addOwn, Src.NatMap.contains, Src.NatMap.get?_erase, hne]
            | false =>
              simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hctx
              cases hbc : Γ.ctx.brw.contains x <;> simp [hbc] at hctx
  obtain ⟨havX, hpbrwEq, hrsetEq, himmEq, havSub, himmCtxEq, huniqNe⟩ := hincProp
  let keepDun : Var → Prop := fun y => Γ.ctx.isImm x = true ∧ Γ.isDun y = true
  have hisoSub : IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso := by
    cases hix : Γ.ctx.isImm x with
    | true =>
      obtain ⟨vx', hvx', himm⟩ := st.flat.immOk x hix
      have : vx' = vx := Option.some.inj (hvx'.symm.trans hvx); subst vx'
      have hEq : H' = H := by
        cases vx with
        | loc l => exact absurd rfl (himm l)
        | lit _ | ctor0 _ | erased =>
          simp only [Rc.inc, changeCount, Option.some.injEq] at hinc; exact hinc.symm
      rw [hEq]; exact ⟨IsoPreserved.refl H _, st.isoClosed⟩
    | false =>
      have hp := IsoPreserved.inc_n (st.localIso_closed keepDun) (fun k hk hEq => by
        subst hEq
        rcases hk with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, vy, ⟨hixT, _⟩, _, _, _, _⟩
        · exact st.isoNoVar k hp x havX hvx
        · exact st.avail_avoid_slot hrs hsl x havX hvx
        · rw [hix] at hixT; cases hixT) hinc
      have hp0 := IsoPreserved.inc_n st.isoClosed
        (fun k hk hEq => st.isoNoVar k hk x havX (hEq ▸ hvx)) hinc
      exact ⟨hp.1, hp0.2⟩
  have hiso : IsoPreserved H H' iso := hisoSub.1.mono (fun _ h => Or.inl h)
  have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
    intro y hy
    cases hix : Γ.ctx.isImm x with
    | true =>
      rw [himmCtxEq hix]
      rw [DeepCtx.isDun, hi hix] at hy
      exact st.dunSubUniq y hy
    | false =>
      obtain ⟨hyi, hyd⟩ := (hni hix y).mp hy
      have hneXY : y ≠ x := fun he => by subst he; rw [hix] at hyi; cases hyi
      rw [huniqNe y hneXY]
      exact st.dunSubUniq y hyd
  have hdun' : ∀ y, Γ'.isDun y = true →
      ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H' external (owned' ++ slotVals) v strictCtor0 := by
    apply st.transportDun keepDun flat' hisoSub.1 hsub'
    intro y hyd hnim
    rw [himmEq y] at hnim
    cases hix : Γ.ctx.isImm x with
    | true =>
      rw [DeepCtx.isDun, hi hix] at hyd
      exact Or.inl ⟨⟨hix, hyd⟩, hyd, hnim, rfl⟩
    | false =>
      obtain ⟨hyi, _⟩ := (hni hix y).mp hyd
      rw [hnim] at hyi; cases hyi
  refine ⟨H', owned', hact,
    ⟨flat', hisoSub.2,
     fun k hk y hy => st.isoNoVar k hk y (havSub y hy),
     fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
     hsub', hdun', hpbrwEq ▸ st.stack, st.scope⟩,
    hreach, hiso⟩

theorem deep_dec_step {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hc : Γ.dec x = .ok Γ') :
    ∃ H' owned',
      evalAction ρo H (.dec x) = .ok H' ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned' lex Δ Jf Jo
        borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hctx, hi, hni⟩ := DeepCtx.dec_ctx hc
  obtain ⟨H', owned', hact, flat', hreach, _⟩ := dec_step st.flat hctx
  have hact' : ∃ vx, ρo.get? x = some vx ∧ Rc.dropAll H [vx] = some H' := by
    simp only [evalAction] at hact
    cases hvx : ρo.get? x with
    | none => simp [hvx] at hact
    | some vx =>
      simp only [hvx, Result.ofOption] at hact
      cases hd : Rc.dropAll H [vx] with
      | none => simp [hd] at hact
      | some H1 =>
        simp only [hd, Result.ok.injEq] at hact
        exact ⟨vx, rfl, hd.trans (congrArg some hact)⟩
  obtain ⟨vx, hvx, hdrop⟩ := hact'
  unfold Ctx.dec at hctx
  cases ht : Γ.ctx.take x with
  | error _ => simp [ht] at hctx
  | ok Γ₁ =>
    simp only [ht, Except.ok.injEq] at hctx
    have hwk := Ctx.take_weaker ht
    have he1 : ∀ z e, Γ₁.brw.get? z = some e → e ≤ Γ₁.epoch := by
      intro z e hz
      rcases Ctx.take_ok ht with ⟨_, hEq1⟩ | ⟨_, _, _, hEq1⟩
      · rw [hEq1] at hz ⊢; exact st.flat.epochs z e hz
      · rw [hEq1] at hz ⊢; exact st.flat.epochs z e hz
    let keepDun : Var → Prop := fun y => (Γ.ctx.isImm x = false → y ≠ x) ∧ Γ.isDun y = true
    have havX : Γ.ctx.avail x = true := by
      rcases Ctx.take_ok ht with ⟨hix, _⟩ | ⟨_, n, hn, _⟩
      · simp [Ctx.avail_eq, hix]
      · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
    have hisoPair := IsoPreserved.dropAll H [vx] (st.localIso_closed keepDun) (fun u hu k hk hEq => by
      simp only [List.mem_singleton] at hu; subst hu; subst hEq
      rcases hk with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, vy, hky, hyd, hniY, hvy, hrk⟩
      · exact st.isoNoVar k hp x havX hvx
      · exact st.avail_avoid_slot hrs hsl x havX hvx
      · rcases Ctx.take_ok ht with ⟨hix, _⟩ | ⟨hix, n, hn, _⟩
        · obtain ⟨vx', hvx', himm⟩ := st.flat.immOk x hix
          have : vx' = .loc k := Option.some.inj (hvx'.symm.trans hvx); subst vx'
          exact himm k rfl
        · exact st.tok_avoid_dun (hky.1 hix) (by simp [Ctx.tokens_eq, hn]) hvx hyd hniY hvy k hrk rfl) hdrop
    have hiso : IsoPreserved H H' iso := hisoPair.1.mono (fun _ h => Or.inl h)
    have hcl' : IsoClosed H' iso :=
      (IsoPreserved.dropAll H [vx] st.isoClosed (fun u hu k hk hEq => by
        simp only [List.mem_singleton] at hu; subst hu; exact st.isoNoVar k hk x havX (hEq ▸ hvx)) hdrop).2
    have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
      intro y hy
      rw [← hctx]; simp only [Ctx.isUniq, Ctx.uniq_release]
      rcases Ctx.take_ok ht with ⟨hix, hEq1⟩ | ⟨hix, _, _, hEq1⟩
      · rw [DeepCtx.isDun, hi hix] at hy
        rw [hEq1]; exact st.dunSubUniq y hy
      · rw [DeepCtx.isDun, hni hix] at hy
        obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hy
        rw [hEq1]
        have hu0 := st.dunSubUniq y hyd0
        simp only [Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
        exact hu0
    have hdun' : ∀ y, Γ'.isDun y = true →
        ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H' external (owned' ++ slotVals) v strictCtor0 := by
      apply st.transportDun keepDun flat' hisoPair.1 hsub'
      intro y hyd hnim
      have hnim0 : Γ.ctx.isImm y = false := by
        rw [← hctx] at hnim; exact (hwk.isImm y).symm.trans hnim
      cases hix : Γ.ctx.isImm x with
      | true =>
        rw [DeepCtx.isDun, hi hix] at hyd
        exact Or.inl ⟨⟨fun hf => absurd hix (by simp [hf]), hyd⟩, hyd, hnim0, rfl⟩
      | false =>
        rw [DeepCtx.isDun, hni hix] at hyd
        obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hyd
        exact Or.inl ⟨⟨fun _ => hyne, hyd0⟩, hyd0, hnim0, rfl⟩
    refine ⟨H', owned', hact,
      ⟨flat', hcl',
       fun k hk y hy => st.isoNoVar k hk y (hwk.avail (release_avail_of_epochs he1 (hctx ▸ hy))),
       fun k hk s hs => st.isoNoSlot k hk s (by
         rw [← hctx] at hs; simp only [Ctx.release, Src.NatMap.contains, hwk.rset] at hs; exact hs),
       hsub', hdun',
       by rw [← hctx, Ctx.pbrw_release, hwk.pbrw]; exact st.stack,
       st.scope⟩,
      hreach, hiso⟩

theorem deep_dropSlot_step {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {s : Nat} (hc : Γ.dropSlot s = .ok Γ') :
    ∃ sv H' slotVals',
      slots.get? s = some sv ∧
      evalDropVal H sv = .ok H' ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned lex Δ Jf Jo
        borrows uniqs duns retUniq retDun ctors K iso (slots.erase s) slotVals' jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hctx, hdunEq⟩ := DeepCtx.dropSlot_ctx hc
  obtain ⟨sv, H', slotVals', hsv, hev, flat', hreach, _⟩ := dropSlot_step st.flat hctx
  have hdrop : Rc.dropAll H [sv] = some H' := by
    simp only [evalDropVal, Result.ofOption] at hev
    cases hd : Rc.dropAll H [sv] with
    | none => simp [hd] at hev
    | some H1 => simp only [hd, Result.ok.injEq] at hev; subst H1; rfl
  unfold Ctx.dropSlot at hctx
  cases hsc : Γ.ctx.rset.contains s with
  | false => simp [hsc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hctx
  | true =>
    simp only [hsc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hctx
    have hrsEx : ∃ cls u, Γ.ctx.rset.get? s = some (cls, u) := by
      simp only [Src.NatMap.contains] at hsc
      cases hg : Γ.ctx.rset.get? s with
      | none => simp [hg] at hsc
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨cls, u, hrs⟩ := hrsEx
    let isoDrop : Nat → Prop := fun k =>
      iso k ∨
      (∃ s' cls' u', s' ≠ s ∧ Γ.ctx.rset.get? s' = some (cls', u') ∧ slots.get? s' = some (.loc k)) ∨
      (∃ y vy, Γ.isDun y = true ∧ Γ.ctx.isImm y = false ∧ ρo.get? y = some vy ∧ ReachFromVal H vy k)
    have hclDrop : IsoClosed H isoDrop := by
      apply IsoClosed.union st.isoClosed
      apply IsoClosed.union
      · refine IsoClosed.of_noEdge ?_ ?_
        · intro k ⟨s', cls', u', _, hrs', hsl'⟩
          obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s' cls' u' hrs'
          have : sv' = .loc k := Option.some.inj (hsv'.symm.trans hsl'); subst this
          rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq, hcl, _⟩
          · cases h
          · cases hEq; exact Proof.cell?_some hcl
        · intro k ⟨s', cls', u', _, hrs', hsl'⟩
          obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s' cls' u' hrs'
          have : sv' = .loc k := Option.some.inj (hsv'.symm.trans hsl'); subst this
          rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq, _, _, _, _, hedge, _⟩
          · cases h
          · cases hEq; exact hedge
      · refine ⟨fun k ⟨y, vy, hyd, _, hvy, hrk⟩ => ?_, fun l rc m b hnl hc' k ⟨y, vy, hyd, hni, hvy, hrk⟩ => ?_⟩
        · obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
          have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
          exact (IsoClosed.of_deepUniqVal st.flat.counts hd).1 k hrk
        · obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
          have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
          exact (IsoClosed.of_deepUniqVal st.flat.counts hd).2 l rc m b
            (fun hr => hnl ⟨y, vy, hyd, hni, hvy, hr⟩) hc' k hrk
    have hisoPair := IsoPreserved.dropAll H [sv] hclDrop (fun u' hu' k hk hEq => by
      simp only [List.mem_singleton] at hu'; subst hu'; subst hEq
      rcases hk with hp | ⟨s', cls', u', hne, hrs', hsl'⟩ | ⟨y, vy, hyd, hni, hvy, hrk⟩
      · exact st.isoNoSlot k hp s hsc hsv
      · exact st.slot_avoid_other_slot hne hrs hsv hrs' hsl' rfl
      · exact st.slot_avoid_dun hrs hsv hyd hni hvy k hrk rfl) hdrop
    have hiso : IsoPreserved H H' iso := hisoPair.1.mono (fun _ h => Or.inl h)
    have hcl' : IsoClosed H' iso :=
      (IsoPreserved.dropAll H [sv] st.isoClosed (fun u' hu' k hk hEq => by
        simp only [List.mem_singleton] at hu'; subst hu'
        exact st.isoNoSlot k hk s hsc (hEq ▸ hsv)) hdrop).2
    have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
      intro y hy
      rw [DeepCtx.isDun, hdunEq] at hy
      rw [← hctx]; exact st.dunSubUniq y hy
    have hdun' : ∀ y, Γ'.isDun y = true →
        ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H' external (owned ++ slotVals') v strictCtor0 := by
      intro y hyd
      cases him : Γ'.ctx.isImm y with
      | true =>
        obtain ⟨v, hv, himm⟩ := flat'.immOk y him
        obtain ⟨_, v', hv', hvu⟩ := flat'.uniqOk y (hsub' y hyd)
        have : v' = v := Option.some.inj (hv'.symm.trans hv); subst v'
        refine ⟨v, hv, ?_⟩
        cases v with
        | loc l => exact absurd rfl (himm l)
        | lit _ | erased => exact ⟨trivial, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
        | ctor0 c => exact ⟨hvu, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
      | false =>
        have hyd0 : Γ.isDun y = true := by rw [DeepCtx.isDun, hdunEq] at hyd; exact hyd
        have him0 : Γ.ctx.isImm y = false := by rw [← hctx] at him; exact him
        obtain ⟨v, hv, hd0⟩ := st.dunOk y hyd0
        obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk y (hsub' y hyd)
        have : v' = v := Option.some.inj (hv'.symm.trans hv); subst v'
        refine ⟨v, hv, hd0.of_isoPreserved ?_ ?_ ?_⟩
        · exact hisoPair.1.mono (fun k hrk => Or.inr (Or.inr ⟨y, v, hyd0, him0, hv, hrk⟩))
        · intro k hrk; obtain ⟨_, _, hext, _⟩ := hd0.2 k hrk; exact hext
        · intro l hvl; subst hvl; obtain ⟨_, _, _, _, hrefs⟩ := hvu'; exact hrefs
    refine ⟨sv, H', slotVals', hsv, hev,
      ⟨flat', hcl',
       fun k hk y hy => by
         apply st.isoNoVar k hk y
         rw [← hctx] at hy
         exact release_avail_of_epochs st.flat.epochs hy,
       fun k hk s' hs' => by
         rw [← hctx] at hs'
         by_cases hss : s' = s
         · subst hss; simp [Src.NatMap.contains, Src.NatMap.get?_erase] at hs'
         · rw [Src.NatMap.get?_erase, ite_eq_right hss]
           simp only [Src.NatMap.contains, Src.NatMap.get?_erase, hss, ↓reduceIte] at hs'
           exact st.isoNoSlot k hk s' hs',
       hsub', hdun',
       by rw [← hctx]; exact st.stack,
       st.scope⟩,
      hreach, hiso⟩

theorem deep_ensureUnique_step {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {dst src : Var} (hdst : dst ∉ live)
    (hc : Γ.ensureUnique dst src = .ok Γ') (hallow : strictCtor0 = false) :
    ∃ w v H' owned',
      Fir.evalRhs F ρf (.arg (.var src)) = .ok w ∧
      evalEnsureUnique ρo H src = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [dst]) Γ' (ρf.insert dst w) (ρo.insert dst v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hctx, himmB, hniB⟩ := DeepCtx.ensureUnique_ctx st.dunSubUniq hc
  obtain ⟨w, v, H', owned', hfir, hev, flat', hreach, _⟩ := ensureUnique_step st.flat hdst hctx hallow
  unfold Ctx.ensureUnique at hctx
  cases hkDst : Γ.ctx.known dst with
  | true => simp [hkDst, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hctx
  | false =>
    simp only [hkDst, Bool.false_eq_true, ↓reduceIte] at hctx
    cases himmSrc : Γ.ctx.isImm src with
    | true =>
      simp only [himmSrc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hctx
      obtain ⟨hdsT, hdsF⟩ := himmB himmSrc
      obtain ⟨v0, hv0, himmV⟩ := st.flat.immOk src himmSrc
      have hH' : H' = H ∧ v = v0 := by
        cases v0 with
        | loc l => exact absurd rfl (himmV l)
        | lit _ | ctor0 _ | erased =>
          simp only [evalEnsureUnique, hv0, Result.ok.injEq, Prod.mk.injEq] at hev
          exact ⟨hev.2.symm, hev.1.symm⟩
      obtain ⟨hH'Eq, hvEq⟩ := hH'
      subst H'; subst v
      have hiso : IsoPreserved H H iso := IsoPreserved.refl H iso
      have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
        intro y hy
        rw [← hctx]
        cases hdS : Γ.isDun src with
        | true =>
          have huS := st.dunSubUniq src hdS
          rw [ite_eq_left huS]
          rw [DeepCtx.isDun, hdsT hdS, Src.NatSet.insert, Src.NatMap.contains] at hy
          simp only [Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert, Src.NatMap.contains]
          by_cases hyx : y = dst
          · subst y; simp [Src.NatMap.get?_insert]
          · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
            exact st.dunSubUniq y hy
        | false =>
          rw [DeepCtx.isDun, hdsF hdS] at hy
          obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hy
          cases huS : Γ.ctx.isUniq src with
          | true =>
            simp only [↓reduceIte, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_ne _ _ hyne]
            exact st.dunSubUniq y hyd0
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Ctx.isUniq, Ctx.setImm, Src.NatMap.contains,
              Src.NatMap.get?_erase, hyne]
            exact st.dunSubUniq y hyd0
      have hdun' : ∀ y, Γ'.isDun y = true →
          ∃ u, (ρo.insert dst v0).get? y = some u ∧
            DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
        apply st.transportDun (fun y => y ≠ dst ∧ Γ.isDun y = true) flat' (IsoPreserved.refl H _) hsub'
        intro y hyd hnim
        have hyne : y ≠ dst := by
          intro he; subst y
          rw [← hctx] at hnim
          cases huS : Γ.ctx.isUniq src with
          | true =>
            simp [huS, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
          | false =>
            simp [huS, Ctx.isImm, Ctx.setImm, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
        have hyd0 : Γ.isDun y = true := by
          cases hdS : Γ.isDun src with
          | true =>
            rw [DeepCtx.isDun, hdsT hdS, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_ne _ _ hyne] at hyd
            exact hyd
          | false =>
            rw [DeepCtx.isDun, hdsF hdS] at hyd
            exact (natSet_contains_erase.mp hyd).2
        have hnim0 : Γ.ctx.isImm y = false := by
          rw [← hctx] at hnim
          cases huS : Γ.ctx.isUniq src with
          | true =>
            simpa [huS, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
          | false =>
            simpa [huS, Ctx.isImm, Ctx.setImm, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
        exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, Src.NatMap.get?_insert_ne _ _ hyne⟩
      have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by rw [← hctx]; cases Γ.ctx.isUniq src <;> rfl
      have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by rw [← hctx]; cases Γ.ctx.isUniq src <;> rfl
      refine ⟨w, v0, H, owned', hfir, hev,
        ⟨flat', st.isoClosed,
         fun k hk y hy => by
           by_cases hyx : y = dst
           · subst y; rw [Src.NatMap.get?_insert_self]; intro h; cases h; exact himmV k rfl
           · rw [Src.NatMap.get?_insert_ne _ _ hyx]
             apply st.isoNoVar k hk y
             rw [← hctx] at hy
             cases huS : Γ.ctx.isUniq src with
             | true =>
               simp only [huS, ↓reduceIte, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                 Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
                 Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
               exact hy
             | false =>
               simp only [huS, Bool.false_eq_true, ↓reduceIte, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
                 Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
                 Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
               exact hy,
         fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
         hsub', hdun',
         by rw [hpbrwEq]; exact st.stack.bind dst v0 w hdst,
         st.scope.bind dst⟩,
        hreach, hiso⟩
    | false =>
      simp only [himmSrc, Bool.false_eq_true, ↓reduceIte] at hctx
      cases htc : Γ.ctx.take src with
      | error _ => simp [htc, bind, Except.bind] at hctx
      | ok c₁ =>
        simp only [htc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hctx
        have hdunEq : Γ'.dun = Γ.dun.erase src := hniB himmSrc
        have hwk1 := Ctx.take_weaker htc
        have he1 : ∀ z e, c₁.brw.get? z = some e → e ≤ c₁.epoch := by
          intro z e hz
          rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
          · simp [himmSrc] at hi
          · rw [hEq1] at hz ⊢; exact st.flat.epochs z e hz
        let keepDun : Var → Prop := fun y => y ≠ src ∧ Γ.isDun y = true
        have havSrc : Γ.ctx.avail src = true := by
          rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
          · simp [himmSrc] at hi
          · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
        have htokSrc : 0 < Γ.ctx.tokens src := by
          rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
          · simp [himmSrc] at hi
          · simp [Ctx.tokens_eq, hn]
        have hisoAll : IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso ∧ (∀ k, iso k → v ≠ .loc k) := by
          unfold evalEnsureUnique at hev
          cases hvs : ρo.get? src with
          | none => simp [hvs] at hev
          | some vs =>
            simp only [hvs] at hev
            have hvsNot : ∀ k, st.localIso keepDun k → vs ≠ .loc k := by
              intro k hk hEq; subst hEq
              rcases hk with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨y, vy, hky, hyd, hniY, hvy, hrk⟩
              · exact st.isoNoVar k hp src havSrc hvs
              · exact st.avail_avoid_slot hrs hsl src havSrc hvs
              · exact st.tok_avoid_dun hky.1 htokSrc hvs hyd hniY hvy k hrk rfl
            cases vs with
            | lit _ | ctor0 _ | erased =>
              simp only [Result.ok.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              exact ⟨IsoPreserved.refl H _, st.isoClosed, fun _ _ h => by cases h⟩
            | loc l =>
              cases hcl : H.cell? l with
              | none => simp [hcl] at hev
              | some cell =>
                cases cell with
                | dead => simp [hcl] at hev
                | live rc m b =>
                  have hclIso := st.localIso_closed keepDun
                  have hnotL : ¬ st.localIso keepDun l := fun hl => hvsNot l hl rfl
                  have hnotL0 : ¬ iso l := fun hl => hnotL (Or.inl hl)
                  have hclone : ∀ H1,
                      evalClone H l b = .ok (v, H1) →
                      IsoPreserved H H1 (st.localIso keepDun) ∧ IsoClosed H1 iso ∧ (∀ k, iso k → v ≠ .loc k) := by
                    intro H1 hec
                    rw [evalClone_eq] at hec
                    cases hil : incList H b.fields with
                    | none => simp [hil] at hec
                    | some H_i =>
                      simp only [hil, Result.ofOption] at hec
                      cases hdr : Rc.dropAll (H_i.alloc .rc b).2 [.loc l] with
                      | none => simp [hdr] at hec
                      | some H_d =>
                        simp only [hdr, Option.map_some, Result.ok.injEq, Prod.mk.injEq] at hec
                        obtain ⟨rfl, rfl⟩ := hec
                        obtain ⟨hp1, hcl1⟩ := IsoPreserved.incList hclIso
                          (fun u hu k hk => hclIso.field_avoid hnotL hcl hu k hk) hil
                        obtain ⟨hp2, hcl2⟩ := IsoPreserved.alloc hcl1 (b := b)
                          (fun k hk => hclIso.2 l rc m b hnotL hcl k hk)
                        obtain ⟨hp3, _⟩ := IsoPreserved.dropAll (H_i.alloc .rc b).2 [.loc l] hcl2
                          (fun u hu k hk hEq => by
                            simp only [List.mem_singleton] at hu; subst hu; cases hEq; exact hnotL hk) hdr
                        obtain ⟨_, hcl10⟩ := IsoPreserved.incList st.isoClosed
                          (fun u hu k hk => st.isoClosed.field_avoid hnotL0 hcl hu k hk) hil
                        obtain ⟨_, hcl20⟩ := IsoPreserved.alloc hcl10 (b := b)
                          (fun k hk => st.isoClosed.2 l rc m b hnotL0 hcl k hk)
                        obtain ⟨_, hcl30⟩ := IsoPreserved.dropAll (H_i.alloc .rc b).2 [.loc l] hcl20
                          (fun u hu k hk hEq => by
                            simp only [List.mem_singleton] at hu; subst hu; cases hEq; exact hnotL0 hk) hdr
                        refine ⟨(hp1.trans hp2).trans hp3, hcl30, fun k hk hEq => ?_⟩
                        simp only [Heap.alloc, RVal.loc.injEq] at hEq
                        have hlt := hcl1.1 k (Or.inl hk); simp only [Heap.size] at hlt; omega
                  cases rc with
                  | zero => exact hclone H' (by simpa [hcl] using hev)
                  | succ rc' =>
                    cases rc' with
                    | zero =>
                      cases m with
                      | dyn =>
                        simp only [hcl, Result.ok.injEq, Prod.mk.injEq] at hev
                        obtain ⟨rfl, rfl⟩ := hev
                        exact ⟨IsoPreserved.refl H _, st.isoClosed, fun k hk => hvsNot k (Or.inl hk)⟩
                      | static => exact hclone H' (by simpa [hcl] using hev)
                    | succ _ => exact hclone H' (by simpa [hcl] using hev)
        have hiso : IsoPreserved H H' iso := hisoAll.1.mono (fun _ h => Or.inl h)
        have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
          intro y hy
          rw [DeepCtx.isDun, hdunEq] at hy
          obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hy
          rw [← hctx]
          simp only [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains]
          by_cases hydst : y = dst
          · subst y; simp [Src.NatMap.get?_insert]
          · rw [Src.NatMap.get?_insert_ne _ _ hydst, Ctx.uniq_release]
            rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
            · simp [himmSrc] at hi
            · rw [hEq1]
              have hu0 := st.dunSubUniq y hyd0
              simp only [Src.NatMap.get?_erase, hyne, ↓reduceIte]; exact hu0
        have hdun' : ∀ y, Γ'.isDun y = true →
            ∃ u, (ρo.insert dst v).get? y = some u ∧
              DeepUniqVal F.ctors H' external (owned' ++ slotVals) u strictCtor0 := by
          apply st.transportDun keepDun flat' hisoAll.1 hsub'
          intro y hyd hnim
          rw [DeepCtx.isDun, hdunEq] at hyd
          obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hyd
          have hyneDst : y ≠ dst := by
            intro he; subst y
            have hkDst' : Γ.ctx.known dst = true := by
              have hu0 := st.dunSubUniq dst hyd0
              obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk dst hu0
              cases hi : Γ.ctx.isImm dst with
              | true => simp [Ctx.known_eq, hi]
              | false =>
                have ht1 := (hmeta hi).1
                simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                cases ho : Γ.ctx.own.get? dst with
                | none => simp [ho] at ht1
                | some _ => simp [Src.NatMap.contains, ho]
            exact hdst (st.flat.known dst hkDst')
          have hnim0 : Γ.ctx.isImm y = false := by
            rw [← hctx] at hnim
            exact (hwk1.isImm y).symm.trans hnim
          exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, Src.NatMap.get?_insert_ne _ _ hyneDst⟩
        refine ⟨w, v, H', owned', hfir, hev,
          ⟨flat', hisoAll.2.1,
           fun k hk y hy => by
             by_cases hyx : y = dst
             · subst y; rw [Src.NatMap.get?_insert_self]
               exact fun h => hisoAll.2.2 k hk (Option.some.inj h)
             · rw [Src.NatMap.get?_insert_ne _ _ hyx]
               apply st.isoNoVar k hk y
               apply hwk1.avail
               apply release_avail_of_epochs he1
               rw [← hctx] at hy
               simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                 Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
               exact hy,
           fun k hk s hs => by
             apply st.isoNoSlot k hk s
             rw [← hctx] at hs
             simp only [Ctx.addUniqOwn, Ctx.addOwn, Ctx.release, Src.NatMap.contains, hwk1.rset] at hs
             exact hs,
           hsub', hdun',
           by rw [← hctx]; simp only [Ctx.addUniqOwn, Ctx.addOwn, Ctx.pbrw_release, hwk1.pbrw]
              exact st.stack.bind dst v w hdst,
           st.scope.bind dst⟩,
          hreach, hiso⟩

theorem deep_reuse_step {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} {s : Nat} {ctor : Fir.CtorInfo} {args : List Arg} {uniq : Bool}
    (hx : x ∉ live)
    (hreuse : Γ.reuse F.ctors x s ctor args uniq F.known = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.ctor ctor args) = .ok w) :
    ∃ sv v H' owned' slotVals',
      slots.get? s = some sv ∧
      evalReuseVal ρo H sv ctor args uniq = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso (slots.erase s)
        slotVals' jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hctx, slotCls, slotUniq, Γ₂, allDun, hrs, ht, hEq'⟩ := DeepCtx.reuse_ctx hreuse
  obtain ⟨sv, v, H', owned', slotVals', hsv, hev, flat', hreach, _⟩ := reuse_step st.flat hx hctx hw
  let Γ₁ : DeepCtx := { Γ with ctx := { Γ.ctx with rset := Γ.ctx.rset.erase s } }
  have ht1 : Γ₁.takeArgsCheckDun args = .ok (Γ₂, allDun) := ht
  obtain ⟨htc, hsub2⟩ := DeepCtx.takeArgsCheckDun_ctx ht1
  have hwk2 : Ctx.Weaker Γ₂.ctx Γ₁.ctx := Ctx.takeArgs_weaker htc
  have hctxEq' : Γ'.ctx = Γ₂.ctx.addUniqOwn x := by
    rw [hEq']; cases (slotUniq && allDun) <;> rfl
  let isoReuse : Nat → Prop := fun k =>
    iso k ∨
    (∃ s' cls' u', s' ≠ s ∧ Γ.ctx.rset.get? s' = some (cls', u') ∧ slots.get? s' = some (.loc k)) ∨
    (∃ y vy, Γ₂.isDun y = true ∧ Γ₂.ctx.isImm y = false ∧ ρo.get? y = some vy ∧ ReachFromVal H vy k)
  have hclReuse : IsoClosed H isoReuse := by
    apply IsoClosed.union st.isoClosed
    apply IsoClosed.union
    · refine IsoClosed.of_noEdge ?_ ?_
      · intro k ⟨s', cls', u', _, hrs', hsl'⟩
        obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s' cls' u' hrs'
        have : sv' = .loc k := Option.some.inj (hsv'.symm.trans hsl'); subst this
        rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq, hcl, _⟩
        · cases h
        · cases hEq; exact Proof.cell?_some hcl
      · intro k ⟨s', cls', u', _, hrs', hsl'⟩
        obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s' cls' u' hrs'
        have : sv' = .loc k := Option.some.inj (hsv'.symm.trans hsl'); subst this
        rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq, _, _, _, _, hedge, _⟩
        · cases h
        · cases hEq; exact hedge
    · refine ⟨fun k ⟨y, vy, hyd, _, hvy, hrk⟩ => ?_, fun l rc m b hnl hc' k ⟨y, vy, hyd, hni, hvy, hrk⟩ => ?_⟩
      · obtain ⟨vy', hvy', hd⟩ := st.dunOk y (hsub2 y hyd)
        have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
        exact (IsoClosed.of_deepUniqVal st.flat.counts hd).1 k hrk
      · obtain ⟨vy', hvy', hd⟩ := st.dunOk y (hsub2 y hyd)
        have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
        exact (IsoClosed.of_deepUniqVal st.flat.counts hd).2 l rc m b
          (fun hr => hnl ⟨y, vy, hyd, hni, hvy, hr⟩) hc' k hrk
  have hvsEx : ∃ vs, Own.evalArgs ρo args = some vs ∧
      ((∃ l, sv = .loc l ∧ Rc.reuseCell H l { ctor, fields := vs } = some (v, H')) ∨
       (sv = .erased ∧ uniq = false ∧ (v, H') = H.alloc .rc { ctor, fields := vs })) := by
    unfold evalReuseVal at hev
    cases hvs : Own.evalArgs ρo args with
    | none => simp [hvs] at hev
    | some vs =>
      simp only [hvs] at hev
      cases hsvEq : sv with
      | loc l =>
        simp only [hsvEq, Result.ofOption] at hev
        split at hev
        · cases hrc : Rc.reuseCell H l { ctor, fields := vs } with
          | none => simp [hrc] at hev
          | some p =>
            simp only [hrc] at hev
            have hp : p = (v, H') := Result.ok.inj hev
            exact ⟨vs, rfl, Or.inl ⟨l, rfl, hrc.trans (congrArg some hp)⟩⟩
        · cases hev
      | erased =>
        cases uniq with
        | true => simp [hsvEq] at hev
        | false =>
          simp only [hsvEq, Bool.false_eq_true, ↓reduceIte] at hev
          split at hev
          · exact ⟨vs, rfl, Or.inr ⟨rfl, rfl, (Result.ok.inj hev).symm⟩⟩
          · cases hev
      | lit _ | ctor0 _ => simp [hsvEq] at hev
  obtain ⟨vs, hvs, hreuseCase⟩ := hvsEx
  have hvsAvoid : ∀ k, isoReuse k → refsIn k vs = 0 := by
    intro k hk
    apply refsIn_zero_of_avoid
    intro u hu hEq; subst hEq
    obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_deep hvs (.loc k) hu
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y0 =>
      obtain ⟨havY0, hniY0⟩ := takeArgsCheckDun_arg_prop ht1 y0 hma
      rcases hk with hp | ⟨s', cls', u', _, hrs', hsl'⟩ | ⟨y, vy, hyd, hni, hvy, hrk⟩
      · exact st.isoNoVar k hp y0 havY0 ha
      · exact st.avail_avoid_slot hrs' hsl' y0 havY0 ha
      · cases hiy0 : Γ.ctx.isImm y0 with
        | true =>
          obtain ⟨u', hu', himm⟩ := st.flat.immOk y0 hiy0
          have : u' = .loc k := Option.some.inj (hu'.symm.trans ha); subst u'
          exact himm k rfl
        | false =>
          obtain ⟨htok0, hbdF⟩ := hniY0 hiy0
          have hneYY0 : y ≠ y0 := fun he => by subst he; rw [hyd] at hbdF; cases hbdF
          have hni0 : Γ.ctx.isImm y = false := (hwk2.isImm y).symm.trans hni
          exact st.tok_avoid_dun hneYY0 htok0 ha (hsub2 y hyd) hni0 hvy k hrk rfl
  have hisoReuse : IsoPreserved H H' isoReuse ∧ IsoClosed H' iso ∧ (∀ k, iso k → v ≠ .loc k) ∧
      (slotUniq = true → allDun = true →
        DeepUniqVal F.ctors H' external (owned' ++ slotVals') v strictCtor0) := by
    have hvNewUniq : UniqVal F.ctors H' external (owned' ++ slotVals') v strictCtor0 := by
      have huX : Γ'.ctx.isUniq x = true := by
        rw [hctxEq']
        simp [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
      obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk x huX
      rw [Src.NatMap.get?_insert_self] at hv'
      have : v' = v := (Option.some.inj hv').symm; subst v'
      exact hvu'
    rcases hreuseCase with ⟨l, rfl, hrc⟩ | ⟨rfl, _, hEqAlloc⟩
    · have hnotL : ¬ isoReuse l := by
        intro hl
        rcases hl with hp | ⟨s', cls', u', hne, hrs', hsl'⟩ | ⟨y, vy, hyd, hni, hvy, hrk⟩
        · exact st.isoNoSlot l hp s (by simp [Src.NatMap.contains, hrs]) hsv
        · exact st.slot_avoid_other_slot hne hrs hsv hrs' hsl' rfl
        · exact st.slot_avoid_dun hrs hsv (hsub2 y hyd) ((hwk2.isImm y).symm.trans hni) hvy l hrk rfl
      have hnotL0 : ¬ iso l := fun hl => hnotL (Or.inl hl)
      have hveq : v = .loc H.size := by
        unfold Rc.reuseCell at hrc
        cases hcl : H.cell? l with
        | none => simp [hcl] at hrc
        | some cell =>
          cases cell with
          | dead => simp [hcl] at hrc
          | live rc m b =>
            cases m with
            | static => simp [hcl] at hrc
            | dyn =>
              cases rc with
              | zero => simp [hcl] at hrc
              | succ rc' =>
                cases rc' with
                | succ _ => simp [hcl] at hrc
                | zero =>
                  simp only [hcl, Option.some.injEq] at hrc
                  have hsz : (setCell H l .dead).cells.size = H.cells.size := setCell_size H l .dead
                  have h1 := (Prod.mk.inj hrc).1.symm
                  simpa [Heap.alloc, Heap.size, hsz] using h1
      subst hveq
      obtain ⟨hpR, _⟩ := IsoPreserved.reuseCell hclReuse hnotL hvsAvoid hrc
      obtain ⟨_, hcl0'⟩ := IsoPreserved.reuseCell st.isoClosed hnotL0 (fun k hk => hvsAvoid k (Or.inl hk)) hrc
      refine ⟨hpR, hcl0', fun k hk hEq => ?_, fun _ hall => ?_⟩
      · have hlt := st.isoClosed.1 k hk; cases hEq; omega
      · apply DeepUniqVal.of_reuse_fields hrc hvNewUniq
        have hvsDun := takeArgsCheckDun_deepUniq (Γ := Γ₁) st.dunOk hvs ht1 hall
        intro u hu
        have hdu := hvsDun u hu
        refine ⟨(fun c he => by subst he; exact hdu.1), fun hrL => ?_, hdu.2⟩
        obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s slotCls slotUniq hrs
        have : sv' = .loc l := Option.some.inj (hsv'.symm.trans hsv); subst sv'
        rcases hcase with ⟨h, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, _⟩
        · cases h
        · cases hEq'
          cases hrL with
          | root he =>
            subst he
            obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_deep hvs (.loc l) hu
            cases a with
            | lit _ | erased => simp [Own.evalArg] at ha
            | var y =>
              obtain ⟨havy, _⟩ := takeArgsCheckDun_arg_prop ht1 y hma
              exact st.avail_avoid_slot hrs hsv y havy ha
          | @step p rc' m' b' _ _ hcp hml =>
            have h1 := refsIn_fields_le hcp l
            have h2 := refsIn_pos hml
            omega
    · have hsuF : slotUniq = false := by
        obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s slotCls slotUniq hrs
        have : sv' = .erased := Option.some.inj (hsv'.symm.trans hsv); subst sv'
        rcases hcase with ⟨_, hf⟩ | ⟨_, _, hEq', _⟩
        · exact hf
        · cases hEq'
      have hvEq : v = (H.alloc .rc { ctor, fields := vs }).1 := (Prod.mk.inj hEqAlloc).1
      have hHEq : H' = (H.alloc .rc { ctor, fields := vs }).2 := (Prod.mk.inj hEqAlloc).2
      subst hvEq; subst hHEq
      obtain ⟨hpA, _⟩ := IsoPreserved.alloc hclReuse (b := { ctor, fields := vs }) hvsAvoid
      obtain ⟨_, hcl0'⟩ := IsoPreserved.alloc st.isoClosed (b := { ctor, fields := vs })
        (fun k hk => hvsAvoid k (Or.inl hk))
      refine ⟨hpA, hcl0', fun k hk hEq => ?_, fun hsuT _ => by rw [hsuF] at hsuT; cases hsuT⟩
      simp only [Heap.alloc, RVal.loc.injEq] at hEq
      have hlt := st.isoClosed.1 k hk; simp only [Heap.size] at hlt; omega
  have hiso : IsoPreserved H H' iso := hisoReuse.1.mono (fun _ h => Or.inl h)
  have hsub2U : ∀ y, Γ₂.isDun y = true → Γ₂.ctx.isUniq y = true :=
    takeArgsCheckDun_dunSubUniq (Γa := Γ₁) st.dunSubUniq ht1
  have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
    intro y hy
    rw [hctxEq']
    by_cases hyx : y = x
    · subst y
      simp [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
    · have hy2 : Γ₂.isDun y = true := by
        rw [hEq'] at hy
        cases hbd : (slotUniq && allDun) with
        | true =>
          simp only [hbd, ↓reduceIte, DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] at hy
          exact hy
        | false =>
          simp only [hbd, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hy
          exact hy
      simp only [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains,
        Src.NatMap.get?_insert_ne _ _ hyx]
      exact hsub2U y hy2
  have hdun' : ∀ y, Γ'.isDun y = true →
      ∃ u, (ρo.insert x v).get? y = some u ∧
        DeepUniqVal F.ctors H' external (owned' ++ slotVals') u strictCtor0 := by
    intro y hyd
    by_cases hyx : y = x
    · subst y
      refine ⟨v, Src.NatMap.get?_insert_self .., ?_⟩
      rw [hEq'] at hyd
      have hnotMem2 : Γ₂.isDun x = false := by
        cases hd2 : Γ₂.isDun x with
        | false => rfl
        | true =>
          have hkX : Γ.ctx.known x = true := by
            have hu0 := st.dunSubUniq x (hsub2 x hd2)
            obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x hu0
            cases hi : Γ.ctx.isImm x with
            | true => simp [Ctx.known_eq, hi]
            | false =>
              have ht1 := (hmeta hi).1
              simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
              cases ho : Γ.ctx.own.get? x with
              | none => simp [ho] at ht1
              | some _ => simp [Src.NatMap.contains, ho]
          exact absurd (st.flat.known x hkX) hx
      cases hsu : slotUniq with
      | false =>
        simp only [hsu, Bool.false_and, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn, DeepCtx.isDun] at hyd
        simp only [DeepCtx.isDun] at hnotMem2
        rw [hnotMem2] at hyd; cases hyd
      | true =>
        cases had : allDun with
        | false =>
          simp only [hsu, had, Bool.and_false, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn, DeepCtx.isDun] at hyd
          simp only [DeepCtx.isDun] at hnotMem2
          rw [hnotMem2] at hyd; cases hyd
        | true => exact hisoReuse.2.2.2 hsu had
    · cases him : Γ'.ctx.isImm y with
      | true =>
        obtain ⟨u, hu, himm⟩ := flat'.immOk y him
        obtain ⟨_, u', hu', hvu⟩ := flat'.uniqOk y (hsub' y hyd)
        have : u' = u := Option.some.inj (hu'.symm.trans hu); subst u'
        refine ⟨u, hu, ?_⟩
        cases u with
        | loc l => exact absurd rfl (himm l)
        | lit _ | erased => exact ⟨trivial, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
        | ctor0 c => exact ⟨hvu, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
      | false =>
        have hy2 : Γ₂.isDun y = true := by
          rw [hEq'] at hyd
          cases hbd : (slotUniq && allDun) with
          | true =>
            simp only [hbd, ↓reduceIte, DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] at hyd
            exact hyd
          | false =>
            simp only [hbd, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hyd
            exact hyd
        have him2 : Γ₂.ctx.isImm y = false := by rw [hctxEq'] at him; exact him
        obtain ⟨u, hu, hd0⟩ := st.dunOk y (hsub2 y hy2)
        have hu' : (ρo.insert x v).get? y = some u := by rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hu
        obtain ⟨_, u', hu'', hvu'⟩ := flat'.uniqOk y (hsub' y hyd)
        have : u' = u := Option.some.inj (hu''.symm.trans hu'); subst u'
        refine ⟨u, hu', hd0.of_isoPreserved ?_ ?_ ?_⟩
        · exact hisoReuse.1.mono (fun k hrk => Or.inr (Or.inr ⟨y, u, hy2, him2, hu, hrk⟩))
        · intro k hrk; obtain ⟨_, _, hext, _⟩ := hd0.2 k hrk; exact hext
        · intro l hul; subst hul; obtain ⟨_, _, _, _, hrefs⟩ := hvu'; exact hrefs
  refine ⟨sv, v, H', owned', slotVals', hsv, hev,
    ⟨flat', hisoReuse.2.1,
     fun k hk y hy => by
       by_cases hyx : y = x
       · subst y; rw [Src.NatMap.get?_insert_self]
         exact fun h => hisoReuse.2.2.1 k hk (Option.some.inj h)
       · rw [Src.NatMap.get?_insert_ne _ _ hyx]
         apply st.isoNoVar k hk y
         rw [hctxEq'] at hy
         have havy2 : Γ₂.ctx.avail y = true := by
           simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
             Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
           exact hy
         exact hwk2.avail havy2,
     fun k hk s' hs' => by
       rw [hctxEq'] at hs'
       have hs2 : Γ₂.ctx.rset.contains s' = true := hs'
       rw [Src.NatMap.contains, hwk2.rset] at hs2
       by_cases hss : s' = s
       · subst hss; simp [Γ₁, Src.NatMap.get?_erase] at hs2
       · rw [Src.NatMap.get?_erase, ite_eq_right hss]
         simp only [Γ₁, Src.NatMap.get?_erase, hss, ↓reduceIte] at hs2
         exact st.isoNoSlot k hk s' (by simpa [Src.NatMap.contains] using hs2),
     hsub', hdun',
     by rw [hctxEq']; simp only [Ctx.addUniqOwn, Ctx.addOwn, hwk2.pbrw, Γ₁]
        exact st.stack.bind x v w hx,
     st.scope.bind x⟩,
    hreach, hiso⟩

theorem DeepOwnedState.setCtor {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} {v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hx : x ∈ live) (hv : ρo.get? x = some v) (hac : v.asCtor K H = some (key, fields)) :
    DeepOwnedState functions H external live (Γ.setCtor x key) ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0 :=
  ⟨st.flat.setCtor hx hv hac, st.isoClosed, st.isoNoVar, st.isoNoSlot, st.dunSubUniq, st.dunOk,
   st.stack, st.scope⟩

end IxCC.Own.Plain
