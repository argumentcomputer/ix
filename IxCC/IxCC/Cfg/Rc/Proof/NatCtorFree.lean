import IxCC.Own.Plain.Proof.NatCtorFree
import IxCC.Cfg.Rc.Semantics
import IxCC.Cfg.Rc.Proof.CheckN

/-! # No `Nat.succ` constructor cell on the reference-counted Cfg route, in the big-`Nat` mode

`Cfg.Rc.step` at `Heap true` keeps `Own.Plain.NatCtorFree` on every state it reaches from a state
whose frames hold only instructions that build no constructor cell under a `Nat` key
(`InstrFree`), in a program whose functions hold only such instructions and whose `Nat.succ` key is
neither `.arr` nor `List.cons`'s (`CfgFree`). It is a one-step invariant (`step_free`), carried by
`Sem.runClocked` (`runClocked_free`). With it, the step's projection of `Nat.succ`'s field is the
natural's predecessor or stuck (`Own.Plain.evalRhs_succ_of_free`). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc
open IxCC.Own (RVal Heap)
open IxCC.Own.Plain (NatCtorFree SuccKeyOk)
open IxCC.Sem (Result)

/-- An instruction that builds no constructor cell under a `Nat` key: an allocation, or the
constructor a reset or reuse marker names (`heapCtorAt`). -/
def InstrFreeAt (limit : Nat) (ctors : List Lam.CtorInfo) (known : Lam.Known) (i : Instr) : Prop :=
  (∀ x c args κ, i = .bind x (.alloc c args κ) → natKey known c.key = false) ∧
  (∀ s x ci mask u, decodeReset limit i = some (s, x, ci, mask, u) →
    ∀ ctor, heapCtorAt ctors ci = some ctor → natKey known ctor.key = false) ∧
  (∀ d s ci u args, decodeReuse limit i = some (d, s, ci, u, args) →
    ∀ ctor, heapCtorAt ctors ci = some ctor → natKey known ctor.key = false)

/-- `InstrFreeAt` in the program's own size, table and pinned keys. -/
def InstrFree (P : Program) (i : Instr) : Prop :=
  InstrFreeAt P.base.size P.base.ctors P.base.known i

/-- Every instruction of every function is `InstrFree`, and `Nat.succ`'s key is neither `.arr` nor
`List.cons`'s. -/
def CfgFree (P : Program) : Prop :=
  SuccKeyOk P.base.known ∧
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body, InstrFree P i

def FrameFree (P : Program) (fr : Frame) : Prop := ∀ i ∈ fr.rest, InstrFree P i

def StkFree (P : Program) (stk : List (Frame × Fir.Var)) : Prop := ∀ p ∈ stk, FrameFree P p.1

/-- The invariant of a state: its heap is `NatCtorFree`, and its frames' remaining instructions
are `InstrFree`. -/
def StateFree (P : Program) : State true → Prop
  | .call _ _ stk H => NatCtorFree P.base.known H ∧ StkFree P stk
  | .run fr stk H => NatCtorFree P.base.known H ∧ FrameFree P fr ∧ StkFree P stk
  | .ret _ stk H => NatCtorFree P.base.known H ∧ StkFree P stk

/-- A step's outcome keeps the invariant: the next state is `StateFree`, a final heap is
`NatCtorFree`. -/
def StepFree (P : Program) : Sem.Step (State true) (RVal × Heap true) → Prop
  | .next s _ => StateFree P s
  | .done (_, H) => NatCtorFree P.base.known H
  | _ => True

variable {P : Program}

private theorem snd_of_eq {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : b = p.2 := by
  rw [h]

private theorem map_pair_ok {r : Result RVal} {v : RVal} {H H' : Heap true}
    (h : r.map (·, H) = .ok (v, H')) : H' = H := by
  cases r <;> simp [Result.map, Result.bind] at h
  exact h.2.symm

/-- `Own.evalRhs` keeps `NatCtorFree` when it allocates no constructor cell under a `Nat` key. -/
theorem ownEvalRhs_free {K : Lam.Known} {pol : Own.AllocPol} {T : Own.Tables} {ρ : Own.Env}
    {H H' : Heap true} {r : Own.Rhs} {v : RVal} (h : NatCtorFree K H)
    (hr : ∀ c args κ, r = .alloc c args κ → natKey K c.key = false)
    (he : Own.evalRhs pol T ρ H r = .ok (v, H')) : NatCtorFree K H' := by
  cases r with
  | fir r =>
    cases r with
    | arg a =>
      simp only [Own.evalRhs] at he
      split at he
      · simp only [Result.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨_, rfl⟩ := he
        exact h
      · cases he
    | prim op args =>
      simp only [Own.evalRhs] at he
      split at he
      · rw [map_pair_ok he]; exact h
      · cases he
    | _ => simp [Own.evalRhs] at he
  | alloc c args κ =>
    simp only [Own.evalRhs] at he
    split at he
    · split at he
      · split at he
        · simp only [Result.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨_, rfl⟩ := he
          exact h
        · simp only [Result.ok.injEq] at he
          rw [snd_of_eq he]
          exact h.alloc (Own.Plain.bodyFree_of_natKey (hr c args κ rfl)) pol
      · cases he
    · cases he
  | proj x c i =>
    rw [Own.Plain.ownProj_heap he]
    exact h

theorem takeEdge_free (hP : CfgFree P) {f : Fir.FunId} {fd : Fun} {fr : Frame}
    {stk : List (Frame × Fir.Var)} {H : Heap true} {e : Edge} (hf : P.base.fun? f = some fd)
    (h : NatCtorFree P.base.known H) (hstk : StkFree P stk) :
    StepFree P (takeEdge fd fr stk H e) := by
  unfold takeEdge
  split
  · next b vs hb _ =>
    split
    · exact ⟨h, fun i hi => hP.2 f fd hf b (List.mem_of_getElem? hb) i hi, hstk⟩
    · trivial
  · trivial

/-- **`Cfg.step` keeps the invariant**, at `Heap true`. -/
theorem cfgStep_free (hP : CfgFree P) {s : State true} (hs : StateFree P s) :
    StepFree P (Cfg.step .rc P.base s) := by
  cases s with
  | call f args stk H =>
    obtain ⟨h, hstk⟩ := hs
    simp only [Cfg.step]
    split
    · next fd hf =>
      split
      · next b hb =>
        split
        · exact ⟨h, fun i hi => hP.2 f fd hf b (List.mem_of_getElem? hb) i hi, hstk⟩
        · trivial
      · trivial
    · trivial
  | ret v stk H =>
    obtain ⟨h, hstk⟩ := hs
    cases stk with
    | nil => exact h
    | cons p stk =>
      exact ⟨h, hstk p List.mem_cons_self, fun q hq => hstk q (List.mem_cons_of_mem _ hq)⟩
  | run fr stk H =>
    obtain ⟨h, hfr, hstk⟩ := hs
    simp only [Cfg.step]
    split
    · next x f args is hrest =>
      split
      · refine ⟨h, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · intro i hi
          exact hfr i (by rw [hrest]; exact List.mem_cons_of_mem _ hi)
        · exact hstk p hp
      · trivial
    · next x r is _ hrest =>
      have hi := hfr _ (by rw [hrest]; exact List.mem_cons_self)
      split
      · next v H' he =>
        refine ⟨ownEvalRhs_free h (fun c args κ e => hi.1 x c args κ (by rw [e])) he, ?_, hstk⟩
        intro i hi'
        exact hfr i (by rw [hrest]; exact List.mem_cons_of_mem _ hi')
      all_goals trivial
    · split
      · next fd hf =>
        split
        · split
          · exact takeEdge_free hP hf h hstk
          · split
            · split
              · split
                · exact takeEdge_free hP hf h hstk
                · trivial
              · trivial
            · trivial
          · split
            · exact ⟨h, hstk⟩
            · trivial
          · split
            · exact ⟨h, hstk⟩
            · trivial
          · trivial
        · trivial
      · trivial

/-- **`Cfg.Rc.step` keeps the invariant** in the big-`Nat` mode. -/
theorem step_free (hP : CfgFree P) {s : State true} (hs : StateFree P s) :
    StepFree P (step P s) := by
  cases s with
  | call f args stk H => exact cfgStep_free hP hs
  | ret v stk H => exact cfgStep_free hP hs
  | run fr stk H =>
    have hs' : StateFree P (.run fr stk H) := hs
    obtain ⟨h, hfr, hstk⟩ := hs
    cases hrest : fr.rest with
    | nil =>
      have e : step P (.run fr stk H) = Cfg.step .rc P.base (.run fr stk H) := by
        simp only [step, hrest]
      rw [e]
      exact cfgStep_free hP hs'
    | cons i rest =>
      have hi : InstrFree P i := hfr i (by rw [hrest]; exact List.mem_cons_self)
      have hrf : ∀ j ∈ rest, InstrFree P j :=
        fun j hj => hfr j (by rw [hrest]; exact List.mem_cons_of_mem _ hj)
      have next : ∀ (fr' : Frame) (H' : Heap true), fr'.rest = rest →
          NatCtorFree P.base.known H' → StepFree P (.next (.run fr' stk H') false) :=
        fun fr' H' e h' => ⟨h', by intro j hj; rw [e] at hj; exact hrf j hj, hstk⟩
      have fallback : StepFree P (Cfg.step .rc P.base (.run fr stk H)) := cfgStep_free hP hs'
      simp only [step, hrest]
      split
      · split
        · split
          · split
            · dsimp only [actionStep]
              split
              · next H' ha => exact next _ H' rfl (Own.Plain.evalAction_free h ha)
              all_goals trivial
            · trivial
          · trivial
        · trivial
      · split
        · split
          · next slotReg x ci mask uniq hdr _ =>
            split
            · next ctor hc =>
              split
              · next sv H' he =>
                exact next _ H' rfl
                  (Own.Plain.evalResetMask_free h (hi.2.1 _ _ _ _ _ hdr ctor hc) he)
              all_goals trivial
            · trivial
          · next dst slotReg ci uniq args _ hdu =>
            split
            · next ctor sv hc _ =>
              split
              · next v H' he =>
                exact next _ H' rfl
                  (Own.Plain.evalReuseVal_free h (hi.2.2 _ _ _ _ _ hdu ctor hc) he)
              all_goals trivial
            · trivial
          · trivial
        · split
          · split
            · split
              · next v H' he => exact next _ H' rfl (Own.Plain.evalEnsureUnique_free h he)
              all_goals trivial
            · trivial
          · split
            · split
              · split
                · next v H' he =>
                  exact next _ H' rfl (Own.Plain.evalArr_free h hP.1
                    (fun _ _ e => Own.Plain.listCtors_consKey e) he)
                all_goals trivial
              · trivial
            · split
              · split
                · next v H' he => exact next _ H' rfl (Own.Plain.evalPrim_free h hP.1 he)
                all_goals trivial
              · trivial
            · split
              · split
                · next v H' he =>
                  exact next _ H' rfl (Own.Plain.evalRhs_free (T := P.base.tables) h hP.1
                    (fun _ _ e => by cases e) he)
                all_goals trivial
              · exact fallback
            · exact fallback

/-- **A run keeps the invariant**: every final heap `Sem.runClocked` reaches from a `StateFree`
state is `NatCtorFree`. -/
theorem runClocked_free (hP : CfgFree P) :
    ∀ (fuel k : Nat) {s : State true} {v : RVal} {H : Heap true}, StateFree P s →
      Sem.runClocked (step P) fuel k s = .ok (v, H) → NatCtorFree P.base.known H
  | 0, _, _, _, _, _, he => by simp [Sem.runClocked] at he
  | fuel + 1, k, s, v, H, hs, he => by
    have hstep := step_free hP hs
    simp only [Sem.runClocked] at he
    split at he
    · next s' hn => rw [hn] at hstep; exact runClocked_free hP fuel k hstep he
    · next s' hn =>
      rw [hn] at hstep
      split at he
      · cases he
      · exact runClocked_free hP fuel _ hstep he
    · next r hn =>
      rw [hn] at hstep
      simp only [Result.ok.injEq] at he
      subst he
      exact hstep
    all_goals cases he

/-- The entry state on a `NatCtorFree` heap (`{}` in particular, `Own.Plain.natCtorFree_empty`)
is `StateFree`. -/
theorem stateFree_call {f : Fir.FunId} {args : List RVal} {H : Heap true}
    (h : NatCtorFree P.base.known H) : StateFree P (.call f args [] H) :=
  ⟨h, fun _ hp => by cases hp⟩

/-! ## From the gate: the lowered program is `CfgFree` -/

section lowering
open Cfg.Lower

mutual
/-- Every straight-line binding of Own code satisfies `Q`. -/
def BindsOk (Q : Instr → Prop) : Own.Code → Prop
  | .bind x r k => Q (.bind x r) ∧ BindsOk Q k
  | .jp _ _ _ _ b k => BindsOk Q b ∧ BindsOk Q k
  | .case _ alts d => AltsOk Q alts ∧ OptOk Q d
  | .jmp .. | .ret _ | .tcall .. | .trap => True
def AltsOk (Q : Instr → Prop) : List Own.Alt → Prop
  | [] => True
  | .mk _ b :: rest => BindsOk Q b ∧ AltsOk Q rest
def OptOk (Q : Instr → Prop) : Option Own.Code → Prop
  | none => True
  | some c => BindsOk Q c
end

/-- Every emitted block's instructions satisfy `Q`. -/
def OutOk (Q : Instr → Prop) (out : Out) : Prop :=
  ∀ l b, out.get? l = some b → ∀ i ∈ b.body, Q i

theorem finish_ok {Q : Instr → Prop} {out : Out} {cur : BlockId} {params : List (Fir.Var × Own.PSig)}
    {acc : List Instr} {t : Term} (ho : OutOk Q out) (ha : ∀ i ∈ acc, Q i) :
    OutOk Q (finish out cur params acc t) := by
  intro l b hb i hi
  unfold finish at hb
  rw [Src.NatMap.get?_insert] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    exact ha i (List.mem_reverse.mp hi)
  · exact ho l b hb i hi

mutual
theorem code_ok {Q : Instr → Prop} (self : Fir.FunId) :
    ∀ (J : JScope) (cur : BlockId) (params : List (Fir.Var × Own.PSig)) (acc : List Instr)
      (next : BlockId) (out : Out) (c : Own.Code),
      BindsOk Q c → (∀ i ∈ acc, Q i) → OutOk Q out →
      OutOk Q (Lower.code self J cur params acc next out c)
  | J, cur, params, acc, next, out, .bind x r k, hc, ha, ho => by
    simp only [BindsOk] at hc
    simp only [Lower.code]
    refine code_ok self J cur params (.bind x r :: acc) next out k hc.2 ?_ ho
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hc.1
    · exact ha i hi
  | J, cur, params, acc, next, out, .jp j ps φ r b k, hc, ha, ho => by
    simp only [BindsOk] at hc
    simp only [Lower.code]
    exact code_ok self _ _ _ [] _ _ b hc.1 (fun _ hi => by cases hi)
      (code_ok self _ cur params acc next out k hc.2 ha ho)
  | J, cur, params, acc, next, out, .jmp j args, _, ha, ho => by
    simp only [Lower.code]
    split
    · exact finish_ok ho ha
    · exact finish_ok ho ha
  | J, cur, params, acc, next, out, .case x alts d, hc, ha, ho => by
    simp only [BindsOk] at hc
    have h₂ := arms_ok self J next _ alts hc.1 (finish_ok (cur := cur) (params := params) (t := .switch x (armEdges next alts)
      (d.map fun _ => ({ target := next + countAlts alts } : Edge))) ho ha)
    cases d with
    | none =>
      rw [Lower.code.eq_def]
      exact h₂
    | some c =>
      simp only [OptOk] at hc
      rw [Lower.code.eq_def]
      exact code_ok self J _ [] [] _ _ c hc.2 (fun _ hi => by cases hi) h₂
  | J, cur, params, acc, next, out, .ret a, _, ha, ho => by
    simp only [Lower.code]
    exact finish_ok ho ha
  | J, cur, params, acc, next, out, .tcall f args, _, ha, ho => by
    simp only [Lower.code]
    split
    · exact finish_ok ho ha
    · exact finish_ok ho ha
  | J, cur, params, acc, next, out, .trap, _, ha, ho => by
    simp only [Lower.code]
    exact finish_ok ho ha

theorem arms_ok {Q : Instr → Prop} (self : Fir.FunId) :
    ∀ (J : JScope) (next : BlockId) (out : Out) (alts : List Own.Alt),
      AltsOk Q alts → OutOk Q out → OutOk Q (Lower.arms self J next out alts)
  | _, _, _, [], _, ho => by simp only [Lower.arms]; exact ho
  | J, next, out, .mk _ b :: as, ha, ho => by
    simp only [AltsOk] at ha
    simp only [Lower.arms]
    exact arms_ok self J _ _ as ha.2
      (code_ok self J next [] [] (next + 1) out b ha.1 (fun _ hi => by cases hi) ho)
end

theorem leaf_ok (Q : Instr → Prop) : OutOk Q .leaf := by
  intro l b hb
  simp [Src.NatMap.get?] at hb

/-- Every instruction of a lowered function is one of its body's bindings. -/
theorem function_ok {Q : Instr → Prop} (f : Fir.FunId) (fd : Own.Fun) (h : BindsOk Q fd.body) :
    ∀ b ∈ (Lower.function f fd).blocks, ∀ i ∈ b.body, Q i := by
  intro b hb i hi
  simp only [Lower.function, List.mem_map] at hb
  obtain ⟨l, _, rfl⟩ := hb
  have ho := code_ok f [] 0 (fd.params.zip fd.sig.params) [] 1 .leaf fd.body h
    (fun _ hi => by cases hi) (leaf_ok Q)
  simp only [Src.NatMap.getD] at hi
  cases hg : (Lower.code f [] 0 (fd.params.zip fd.sig.params) [] 1 .leaf fd.body).get? l with
  | none => rw [hg] at hi; simp at hi
  | some b' => rw [hg] at hi; exact ho l b' hg i hi

end lowering

/-! ## The skeleton's instructions -/

section skeleton
variable {limit : Nat} {ctors : List Lam.CtorInfo} {known : Lam.Known}

theorem callInstr_free {x f : Nat} {args : List Fir.Arg} (h2 : f ≠ limit + 2) (h3 : f ≠ limit + 3) :
    InstrFreeAt limit ctors known (.bind x (.fir (.call f args))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ e; cases e
  · intro _ _ _ _ _ e; simp [decodeReset, h2] at e
  · intro _ _ _ _ _ e; simp [decodeReuse, h3] at e

theorem markerInstr_free {x : Nat} (a : Action) :
    InstrFreeAt limit ctors known (.bind x (markerRhs limit a)) := by
  cases a <;> (simp only [markerRhs]; exact callInstr_free (limit := limit) (by omega) (by omega))

/-- An instruction that is no allocation and no call. -/
theorem plainInstr_free {x : Nat} {r : Own.Rhs} (ha : ∀ c args κ, r ≠ .alloc c args κ)
    (hc : ∀ f args, r ≠ .fir (.call f args)) : InstrFreeAt limit ctors known (.bind x r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ c args κ e
    simp only [Instr.bind.injEq] at e
    exact absurd e.2 (ha c args κ)
  · intro _ _ _ _ _ e
    cases r with
    | fir r' =>
      cases r' with
      | call f args => exact absurd rfl (hc f args)
      | _ => simp [decodeReset] at e
    | _ => simp [decodeReset] at e
  · intro _ _ _ _ _ e
    cases r with
    | fir r' =>
      cases r' with
      | call f args => exact absurd rfl (hc f args)
      | _ => simp [decodeReuse] at e
    | _ => simp [decodeReuse] at e

theorem immInstr_free {x : Nat} {r : Fir.Rhs}
    (hc : ∀ c args, r = .ctor c args → natKey known c.key = false)
    (hf : ∀ f args, r = .call f args → f < limit) :
    InstrFreeAt limit ctors known (.bind x (Own.immRhs r)) := by
  cases r with
  | ctor c args =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ c' _ _ e
      simp only [Own.immRhs, Instr.bind.injEq, Own.Rhs.alloc.injEq] at e
      obtain ⟨_, rfl, _, _⟩ := e
      exact hc c args rfl
    · intro _ _ _ _ _ e; simp [Own.immRhs, decodeReset] at e
    · intro _ _ _ _ _ e; simp [Own.immRhs, decodeReuse] at e
  | call f args =>
    have := hf f args rfl
    simp only [Own.immRhs]
    exact callInstr_free (Nat.ne_of_lt (Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)))
  | arg a =>
    exact plainInstr_free (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)
  | prim op args =>
    exact plainInstr_free (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)
  | proj y c i =>
    exact plainInstr_free (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)

/-- The constructor a reset or reuse marker names is the one it was emitted for, when that one is a
table constructor with fields. -/
theorem heapCtorAt_index {c ctor : Fir.CtorInfo} (hc : Fir.CtorInfo.ofKey ctors c.key = some c)
    (ha : 0 < c.arity) (h : heapCtorAt ctors (heapCtorIndex ctors c.key) = some ctor) :
    ctor.key = c.key := by
  let L := ctors.filter (fun c => c.arity > 0)
  obtain ⟨r, hr, hcr⟩ := Option.map_eq_some_iff.mp hc
  have hrk : (fun x : Lam.CtorInfo => x.key == c.key) r = true := List.find?_some (p := fun x : Lam.CtorInfo => x.key == c.key) hr
  have hra : 0 < r.arity := by
    rw [← hcr] at ha
    simpa [Fir.CtorInfo.arity] using ha
  have hrm : r ∈ L := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hr, by simpa using hra⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrm
  have hz : (r, j) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  cases hf : L.zipIdx.find? (fun p => p.1.key == c.key) with
  | none =>
    exact absurd hrk (List.find?_eq_none.mp hf (r, j) hz)
  | some p =>
    obtain ⟨p', i⟩ := p
    have hpk : (fun p : Lam.CtorInfo × Nat => p.1.key == c.key) (p', i) = true :=
      List.find?_some (p := fun p : Lam.CtorInfo × Nat => p.1.key == c.key) hf
    have hpi : L[i]? = some p' :=
      List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
    have hidx : heapCtorIndex ctors c.key = i := by
      show ((L.zipIdx.find? fun p => p.1.key == c.key).map (·.2)).getD 0 = i
      rw [hf]; rfl
    rw [hidx] at h
    change (L[i]? >>= fun c => Fir.CtorInfo.ofKey ctors c.key) = some ctor at h
    rw [hpi] at h
    change Fir.CtorInfo.ofKey ctors p'.key = some ctor at h
    simp only [Fir.CtorInfo.ofKey, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    simpa using hpk

theorem resetInstr_free {c : Fir.CtorInfo} (hc : Fir.CtorInfo.ofKey ctors c.key = some c)
    (ha : 0 < c.arity) (hk : natKey known c.key = false) (s x mask u : Nat) :
    InstrFreeAt limit ctors known (.bind s (.fir (.call (limit + 2)
      [.var x, .lit (.nat (heapCtorIndex ctors c.key)), .lit (.nat mask), .lit (.nat u)]))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ e; cases e
  · intro _ _ ci _ _ e
    simp only [decodeReset, beq_self_eq_true, ↓reduceIte] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, rfl, _, _⟩ := e
      intro ctor h
      rw [heapCtorAt_index hc ha h]
      exact hk
    · cases e
  · intro _ _ _ _ _ e; simp [decodeReuse] at e

theorem reuseInstr_free {c : Fir.CtorInfo} (hc : Fir.CtorInfo.ofKey ctors c.key = some c)
    (ha : 0 < c.arity) (hk : natKey known c.key = false) (x s u : Nat) (args : List Fir.Arg) :
    InstrFreeAt limit ctors known (.bind x (.fir (.call (limit + 3)
      (.var s :: .lit (.nat (heapCtorIndex ctors c.key)) :: .lit (.nat u) :: args)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ e; cases e
  · intro _ _ _ _ _ e; simp [decodeReset] at e
  · intro _ _ ci _ _ e
    simp only [decodeReuse, beq_self_eq_true, ↓reduceIte] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, rfl, _, _⟩ := e
      intro ctor h
      rw [heapCtorAt_index hc ha h]
      exact hk
    · cases e

end skeleton

/-! ## The skeleton of a gated body -/

section skeletonOk
variable {limit : Nat} {ctors : List Lam.CtorInfo} {known : Lam.Known}

theorem codeCallsBelow_bind {n : Nat} {x : Fir.Var} {r : Fir.Rhs} {c : Own.Plain.Code}
    (h : codeCallsBelow n (.bind x r c) = true) :
    (∀ f args, r = .call f args → f < n) ∧ codeCallsBelow n c = true := by
  cases r with
  | call f args =>
    simp only [codeCallsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ _ e => by cases e; exact h.1, h.2⟩
  | _ => simp only [codeCallsBelow] at h; exact ⟨fun _ _ e => (by cases e), h⟩

mutual
theorem skeleton_ok : ∀ (first : Nat) (c : Own.Plain.Code) (sb : Nat),
    codeNoNatCtor known c = true → reuseCtorsOk ctors c = true → codeCallsBelow limit c = true →
    BindsOk (InstrFreeAt limit ctors known) (skeleton limit first c ctors sb)
  | first, .act a k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor] at h1
    simp only [reuseCtorsOk] at h2
    simp only [codeCallsBelow] at h3
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_free a, skeleton_ok _ k sb h1 h2 h3⟩
  | first, .bind x r k, sb, h1, h2, h3 => by
    obtain ⟨hc, h1'⟩ := Own.Plain.codeNoNatCtor_bind h1
    obtain ⟨hf, h3'⟩ := codeCallsBelow_bind h3
    simp only [reuseCtorsOk] at h2
    simp only [skeleton, BindsOk]
    exact ⟨immInstr_free hc hf, skeleton_ok _ k sb h1' h2 h3'⟩
  | first, .reset s x ctor fields uniq k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor, Bool.and_eq_true] at h1
    simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [codeCallsBelow] at h3
    simp only [skeleton, BindsOk]
    exact ⟨resetInstr_free h2.1.1 h2.1.2 (by simpa using h1.1) _ _ _ _,
      skeleton_ok _ k sb h1.2 h2.2 h3⟩
  | first, .reuse x s ctor args uniq k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor, Bool.and_eq_true] at h1
    simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [codeCallsBelow] at h3
    simp only [skeleton, BindsOk]
    exact ⟨reuseInstr_free h2.1.1 h2.1.2 (by simpa using h1.1) _ _ _ _,
      skeleton_ok _ k sb h1.2 h2.2 h3⟩
  | first, .dropSlot s k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor] at h1
    simp only [reuseCtorsOk] at h2
    simp only [codeCallsBelow] at h3
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_free _, skeleton_ok _ k sb h1 h2 h3⟩
  | first, .ensureUnique dst src k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor] at h1
    simp only [reuseCtorsOk] at h2
    simp only [codeCallsBelow] at h3
    simp only [skeleton, BindsOk]
    exact ⟨callInstr_free (by omega) (by omega), skeleton_ok _ k sb h1 h2 h3⟩
  | first, .jp j ps captured rec b k, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor, Bool.and_eq_true] at h1
    simp only [reuseCtorsOk, Bool.and_eq_true] at h2
    simp only [codeCallsBelow, Bool.and_eq_true] at h3
    simp only [skeleton, BindsOk]
    exact ⟨skeleton_ok _ b sb h1.1 h2.1 h3.1, skeleton_ok _ k sb h1.2 h2.2 h3.2⟩
  | first, .case x alts d, sb, h1, h2, h3 => by
    simp only [codeNoNatCtor, Bool.and_eq_true] at h1
    simp only [reuseCtorsOk, Bool.and_eq_true] at h2
    simp only [codeCallsBelow, Bool.and_eq_true] at h3
    simp only [skeleton, BindsOk]
    exact ⟨skeletonAlts_ok _ alts sb h1.1 h2.1 h3.1, skeletonOpt_ok _ d sb h1.2 h2.2 h3.2⟩
  | _, .jmp _ _, _, _, _, _ => by simp only [skeleton, BindsOk]
  | _, .ret _, _, _, _, _ => by simp only [skeleton, BindsOk]
  | _, .tcall _ _, _, _, _, _ => by simp only [skeleton, BindsOk]
  | _, .trap, _, _, _, _ => by simp only [skeleton, BindsOk]

theorem skeletonAlts_ok : ∀ (first : Nat) (alts : List Own.Plain.Alt) (sb : Nat),
    altsNoNatCtor known alts = true → reuseCtorsOkAlts ctors alts = true →
    altsCallsBelow limit alts = true →
    AltsOk (InstrFreeAt limit ctors known) (skeletonAlts limit first alts ctors sb)
  | _, [], _, _, _, _ => by simp only [skeletonAlts, AltsOk]
  | first, .mk key b :: rest, sb, h1, h2, h3 => by
    simp only [altsNoNatCtor, Bool.and_eq_true] at h1
    simp only [reuseCtorsOkAlts, Bool.and_eq_true] at h2
    simp only [altsCallsBelow, Bool.and_eq_true] at h3
    simp only [skeletonAlts, AltsOk]
    exact ⟨skeleton_ok _ b sb h1.1 h2.1 h3.1, skeletonAlts_ok _ rest sb h1.2 h2.2 h3.2⟩

theorem skeletonOpt_ok : ∀ (first : Nat) (d : Option Own.Plain.Code) (sb : Nat),
    optNoNatCtor known d = true → reuseCtorsOkOpt ctors d = true → optCallsBelow limit d = true →
    OptOk (InstrFreeAt limit ctors known) (skeletonOpt limit first d ctors sb)
  | _, none, _, _, _, _ => by simp only [skeletonOpt, OptOk]
  | first, some c, sb, h1, h2, h3 => by
    simp only [optNoNatCtor] at h1
    simp only [reuseCtorsOkOpt] at h2
    simp only [optCallsBelow] at h3
    simp only [skeletonOpt, OptOk]
    exact skeleton_ok _ c sb h1 h2 h3
end

end skeletonOk

/-! ## The gate -/

theorem generate_known {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {raw : RawLayout}
    {P : Program} (h : generate F bodies raw = some P) : P.base.known = F.known := by
  unfold generate at h
  cases he : entries F bodies (List.range F.size) with
  | none => simp [he] at h
  | some es =>
    simp only [he, bind, Option.bind, Option.some.injEq] at h
    subst P
    rfl

theorem generate_ctors_eq {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {raw : RawLayout}
    {P : Program} (h : generate F bodies raw = some P) : P.base.ctors = F.ctors := by
  unfold generate at h
  cases he : entries F bodies (List.range F.size) with
  | none => simp [he] at h
  | some es =>
    simp only [he, bind, Option.bind, Option.some.injEq] at h
    subst P
    rfl

/-- **The big-`Nat` scoped gate gives `CfgFree`**: its `noNatCtor` (no `Nat` constructor written,
`Nat.succ`'s key apart, call targets bounded) and `reuseCtorsOk` (every reset and reuse names a
table constructor with fields), through `generate`'s lowering. -/
theorem cfgFree_of_gate {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramN true F bodies P borrows uniqs = true) : CfgFree P := by
  have hgen := checkScopedProgramN_generate h
  have hno := checkScopedProgramN_noNatCtor h
  have hknown : P.base.known = F.known := generate_known hgen
  have hsize := generate_size hgen
  have hctors := generate_ctors_eq hgen
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hknown] at hk ⊢
    exact noNatCtor_succKey hno hk
  · intro f cfd hf b hb i hi
    have hlt : f < F.size := by
      rcases Nat.lt_or_ge f F.size with hlt | hge
      · exact hlt
      · rw [(generate_reserved_absent hgen hge).1] at hf; cases hf
    obtain ⟨fd', _, hf', _, source, body, hs, hbody, rfl, _, _⟩ := generate_entry hgen hlt
    rw [hf] at hf'
    cases hf'
    obtain ⟨_, _, _, _, _, hro⟩ := checked_names_fullN h hlt hs hbody
    unfold InstrFree
    rw [hsize, hctors, hknown]
    exact function_ok f _ (skeleton_ok _ body _ (noNatCtor_body hno hbody) hro
      (noNatCtor_callsBelow hno hbody)) b hb i hi

/-- The model's side condition (`Own.Plain.ProgFree`) from the big-`Nat` gate's `noNatCtor`. -/
theorem _root_.IxCC.Own.Plain.ProgFree.of_noNatCtor {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} (h : noNatCtor F bodies = true) :
    Own.Plain.ProgFree { source := F, bodies, borrows, uniqs } :=
  ⟨fun _ hk => noNatCtor_succKey h hk, fun _ _ hb => noNatCtor_body h hb⟩

/-- **A gated program's Cfg run from the empty heap ends in a `NatCtorFree` heap**, and every state
on the way is `StateFree` (`step_free`). -/
theorem run_natCtorFree {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramN true F bodies P borrows uniqs = true) (fuel k : Nat) (f : Fir.FunId)
    (args : List RVal) {v : RVal} {H : Heap true}
    (he : Sem.runClocked (step P) fuel k (.call f args [] {}) = .ok (v, H)) :
    NatCtorFree P.base.known H :=
  runClocked_free (cfgFree_of_gate h) fuel k
    (stateFree_call (Own.Plain.natCtorFree_empty P.base.known)) he

end IxCC.Cfg.Rc
