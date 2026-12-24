import IxCC.Cfg.Rc.WordDefs
import IxCC.Cfg.Rc.Semantics
import IxCC.Cfg.Rc.Proof.CheckN

/-! # Word-defined registers hold words (`IxCC.Cfg.Rc.NatCells.WordLits`)

Under `natCells`, a register of `WordDefs` (`checkWordDefs`) is a raw 64-bit register whose model
value must be a literal below `2^64` (`IsWord`): the lowering keeps the word and delivers it as
such. This module reads the checker as a proposition (`checkWordDefs_sound`) and carries it as a
state invariant (`StateWL`) of `Cfg.Rc.step` at `Heap true`.

The model is the reference-counted candidate `P` the ownership gate accepts, with its array
primitives, allocations and markers as instructions. The program the cells lowering consumes
(`ArrayNative.consume`) is not: there every array primitive, allocation, reset, reuse and
`ensureUnique` is a call of a runtime wrapper `g ≥ P.base.size`, which has no `Cfg` function, so
`Cfg.Rc.step` is stuck at it. `W` passes `checkWordDefs` on `P.base` by construction
(`checkedWordDefs_check`).

One step needs a fact from outside the model: a read of an element of a non-boxed array into a
member is a word (`PackedGetWord`). The model heap records no element kind (`Fir.arrInfo` holds
the length only); the cells heap relation, whose machine array header carries the kind, supplies
it. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.WordLits

open IxCC.Own (RVal Heap)
open IxCC.Cfg.Rc.WordDefs

/-- `v` is a literal natural below `2^64`. -/
def IsWord (v : RVal) : Prop := ∃ n, n < 2 ^ 64 ∧ v = .lit (.nat n)

/-! ## The checker as a proposition -/

/-- Every member parameter of `g`'s entry block gets a word source from `f`. -/
def CallArgsOk (P : Cfg.Program) (W : WordDefs) (f g : Fir.FunId) (as : List Fir.Arg) : Prop :=
  ∀ gd, P.fun? g = some gd → ∀ p a, (p, a) ∈ gd.params.zip as → W.mem g p = true →
    wordArg W f a = true

/-- The clauses of `checkFun` for the function `f`, `fd`. -/
structure FunOk (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs)
    (f : Fir.FunId) (fd : Cfg.Fun) : Prop where
  bind : ∀ b ∈ fd.blocks, ∀ x r, Cfg.Instr.bind x r ∈ b.body → W.mem f x = true →
    wordRhs l L W f r = true
  call : ∀ b ∈ fd.blocks, ∀ x g as, Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
    CallArgsOk P W f g as
  edge : ∀ b ∈ fd.blocks, ∀ e ∈ b.term.edges, ∀ t, fd.block? e.target = some t →
    ∀ p a, (p, a) ∈ t.params.zip e.args → W.mem f p.1 = true → wordArg W f a = true
  ret : ∀ b ∈ fd.blocks, ∀ a, b.term = .ret a → W.ret f = true → wordArg W f a = true
  tcall : ∀ b ∈ fd.blocks, ∀ g as, b.term = .tcall g as →
    CallArgsOk P W f g as ∧ (W.ret f = true → W.ret g = true)

/-- `checkWordDefs` read positively. -/
structure WordDefsOk (P : Cfg.Program) (l : Native.Layout) (L : Raw.ArrLayout) (W : WordDefs) :
    Prop where
  rets : ∀ g, W.ret g = true → (P.fun? g).isSome
  roots : ∀ r ∈ P.exports, W.ret r = false ∧
    ∀ rd, P.fun? r = some rd → ∀ p ∈ rd.params, W.mem r p = false
  funs : ∀ f fd, f < P.size → P.fun? f = some fd → FunOk P l L W f fd

section
variable {P : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs}

theorem callArgsOk_sound {f g : Fir.FunId} {as : List Fir.Arg}
    (h : callArgsOk P W f g as = true) : CallArgsOk P W f g as := by
  intro gd hg p a hpa hm
  unfold callArgsOk at h
  rw [hg] at h
  have := List.all_eq_true.mp h (p, a) hpa
  simpa [hm] using this

theorem checkFun_sound {f : Fir.FunId} {fd : Cfg.Fun}
    (h : IxCC.Cfg.Rc.WordDefs.checkFun P l L W f fd = true) :
    FunOk P l L W f fd := by
  unfold IxCC.Cfg.Rc.WordDefs.checkFun at h
  have hb := List.all_eq_true.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hbm x r hi hm
    have h1 := hb b hbm
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.1.1 _ hi
    simp only at this
    simpa [hm] using this.1
  · intro b hbm x g as hi
    have h1 := hb b hbm
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.1.1 _ hi
    simp only at this
    exact callArgsOk_sound this.2
  · intro b hbm e he t ht p a hpa hm
    have h1 := hb b hbm
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.1.2 e he
    rw [ht] at this
    have := List.all_eq_true.mp this (p, a) hpa
    simpa [hm] using this
  · intro b hbm a ht hr
    have h1 := hb b hbm
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.2
    rw [ht] at this
    simpa [hr] using this
  · intro b hbm g as ht
    have h1 := hb b hbm
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.2
    rw [ht] at this
    simp only [Bool.and_eq_true] at this
    refine ⟨callArgsOk_sound this.1, fun hr => ?_⟩
    simpa [hr] using this.2

/-- **The word-definition check is sound.** -/
theorem checkWordDefs_sound (h : checkWordDefs P l L W = true) : WordDefsOk P l L W := by
  unfold checkWordDefs at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hrf, hroots⟩, hfuns⟩ := h
  refine ⟨fun g hg => ?_, fun r hr => ?_, fun f fd hlt hf => ?_⟩
  · have hget : W.rets.get? g = some () := by
      simp only [WordDefs.ret, Src.NatMap.contains, Option.isSome_iff_exists] at hg
      obtain ⟨u, hu⟩ := hg
      exact hu
    unfold retsFunctions at hrf
    exact List.all_eq_true.mp hrf (g, ()) (Src.NatMap.mem_toList hget)
  · have := hroots r hr
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    refine ⟨this.1, fun rd hrd p hp => ?_⟩
    have h2 := this.2
    rw [hrd] at h2
    have := List.all_eq_true.mp h2 p hp
    simpa using this
  · have := hfuns f (List.mem_range.mpr hlt)
    rw [hf] at this
    exact checkFun_sound this

end

/-! ## The invariant -/

/-- Every member register of the frame holds a word. -/
def FrameWL (W : WordDefs) (fr : Cfg.Frame) : Prop :=
  ∀ x v, W.mem fr.fn x = true → fr.env.get? x = some v → IsWord v

/-- The suspended frames hold words in their members, and each return link is sound: the result
of `g`, the function whose value the top frame awaits, goes to a member only if `g` is in
`W.rets` or is no function of `P` (a call of it is stuck). -/
def StkWL (P : Cfg.Program) (W : WordDefs) : Fir.FunId → List (Cfg.Frame × Fir.Var) → Prop
  | _, [] => True
  | g, (fr, x) :: rest =>
    FrameWL W fr ∧ (W.mem fr.fn x = true → W.ret g = true ∨ P.fun? g = none) ∧
      StkWL P W fr.fn rest

/-- The frame's remaining instructions are instructions of a block of its function. -/
def FrameCode (P : Cfg.Program) (fr : Cfg.Frame) : Prop :=
  ∀ i ∈ fr.rest, ∃ fd, P.fun? fr.fn = some fd ∧ ∃ b ∈ fd.blocks, i ∈ b.body

/-- **WL**, the invariant of a state: every member register of every frame holds a word, a call
passes words to the callee's member parameters, a return to a member returns a word, and every
return link is sound (`StkWL`). -/
def StateWL (P : Cfg.Program) (W : WordDefs) : Cfg.State true → Prop
  | .call g args stk _ =>
    (∀ gd, P.fun? g = some gd → ∀ (i : Nat) p v, gd.params[i]? = some p → args[i]? = some v →
      W.mem g p = true → IsWord v) ∧
    StkWL P W g stk ∧ ∀ q ∈ stk, FrameCode P q.1
  | .run fr stk _ =>
    FrameWL W fr ∧ FrameCode P fr ∧ StkWL P W fr.fn stk ∧ ∀ q ∈ stk, FrameCode P q.1
  | .ret v stk _ =>
    (match stk with
      | [] => True
      | (fr, x) :: rest =>
        (W.mem fr.fn x = true → IsWord v) ∧ FrameWL W fr ∧ StkWL P W fr.fn rest) ∧
    ∀ q ∈ stk, FrameCode P q.1

/-- The one fact WL takes from outside the model: a read of an element of a non-boxed array into a
member is a word. The model heap records no element kind (`Fir.arrInfo` holds the length only);
the cells heap relation, where the machine array's header gives the kind, supplies it. -/
def PackedGetWord (P : Program) (L : Raw.ArrLayout) (W : WordDefs) : Cfg.State true → Prop
  | .run fr _ H =>
    ∀ x a is rest vs v H',
      fr.rest = .bind x (.fir (.prim (.arr .get) (a :: is))) :: rest →
      W.mem fr.fn x = true → (L.argArrKind fr.fn a).isBoxed = false →
      Own.evalArgs fr.env (a :: is) = some vs →
      Own.Plain.evalArr H .get vs (Fir.listCtors P.base.ctors P.base.known) = .ok (v, H') →
      IsWord v
  | _ => True

/-! ## Helpers -/

theorem bindAll_get? : ∀ (ρ : Own.Env) (xs : List Fir.Var) (vs : List RVal) (x : Fir.Var)
    (v : RVal), (Own.bindAll ρ xs vs).get? x = some v →
    ρ.get? x = some v ∨ ∃ i : Nat, xs[i]? = some x ∧ vs[i]? = some v
  | _, [], _, _, _, h => Or.inl (by simpa [Own.bindAll] using h)
  | _, _ :: _, [], _, _, h => Or.inl (by simpa [Own.bindAll] using h)
  | ρ, y :: ys, u :: us, x, v, h => by
    simp only [Own.bindAll] at h
    rcases bindAll_get? _ ys us x v h with h | ⟨i, h1, h2⟩
    · by_cases hxy : x = y
      · subst hxy
        rw [Src.NatMap.get?_insert_self] at h
        cases h
        exact Or.inr ⟨0, rfl, rfl⟩
      · rw [Src.NatMap.get?_insert_ne _ _ hxy] at h
        exact Or.inl h
    · exact Or.inr ⟨i + 1, by simpa using h1, by simpa using h2⟩

theorem evalArgs_get? : ∀ {ρ : Own.Env} {as : List Fir.Arg} {vs : List RVal} {i : Nat} {v : RVal},
    Own.evalArgs ρ as = some vs → vs[i]? = some v →
    ∃ a, as[i]? = some a ∧ Own.evalArg ρ a = some v
  | _, [], vs, _, _, h, hv => by
    simp only [Own.evalArgs, Option.some.injEq] at h
    subst h
    simp at hv
  | ρ, a :: as, vs, i, v, h, hv => by
    simp only [Own.evalArgs] at h
    split at h
    · next u us ha has =>
      simp only [Option.some.injEq] at h
      subst h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        exact ⟨a, rfl, ha⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv
        obtain ⟨a', h1, h2⟩ := evalArgs_get? has hv
        exact ⟨a', by simpa using h1, h2⟩
    · cases h

theorem mem_zip_of_get? {α β : Type} {xs : List α} {ys : List β} {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : (x, y) ∈ xs.zip ys := by
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zip_eq_some, hx, hy]⟩

theorem wordArg_word {W : WordDefs} {fr : Cfg.Frame} {a : Fir.Arg} {v : RVal}
    (hfr : FrameWL W fr) (ha : wordArg W fr.fn a = true) (he : Own.evalArg fr.env a = some v) :
    IsWord v := by
  cases a with
  | var y => exact hfr y v ha he
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at he
      subst he
      exact ⟨n, by simpa [wordArg] using ha, rfl⟩
    | str _ => simp [wordArg] at ha
  | erased => simp [wordArg] at ha

theorem frameWL_insert {W : WordDefs} {fr : Cfg.Frame} {x : Fir.Var} {v : RVal}
    (hfr : FrameWL W fr) (hv : W.mem fr.fn x = true → IsWord v) (rest : List Cfg.Instr) :
    FrameWL W { fr with rest, env := fr.env.insert x v } := by
  intro y u hy hu
  by_cases hxy : y = x
  · subst hxy
    rw [Src.NatMap.get?_insert_self] at hu
    cases hu
    exact hv hy
  · rw [Src.NatMap.get?_insert_ne _ _ hxy] at hu
    exact hfr y u hy hu

theorem frameCode_tail {P : Cfg.Program} {fr : Cfg.Frame} {i : Cfg.Instr} {rest : List Cfg.Instr}
    (h : FrameCode P fr) (hr : fr.rest = i :: rest) (env : Own.Env) :
    FrameCode P { fr with rest, env } := by
  intro j hj
  exact h j (by rw [hr]; exact List.mem_cons_of_mem _ hj)

/-- A word operation other than `toNat` places its result as an immediate. -/
theorem wordNatValued_of_wordResult {op : Src.WordOp} (h : wordResult op = true) :
    Own.Plain.wordNatValued op = false := by
  cases op <;>
    simp_all [wordResult, Own.Plain.wordNatValued, Src.WordOp.eval, Src.WordOp.isDecision]

/-- A wrapper of a packed element read lies past the runtime markers `sourceCount + k`, `k < 5`. -/
theorem isPackedGet_ge {l : Native.Layout} {g : Nat} (h : isPackedGet l g = true) :
    l.sourceCount + 5 ≤ g := by
  simp only [isPackedGet, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
    Option.some.injEq, ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
    ArrayNative.arrBase, Native.Layout.init, Native.Layout.incProc] at h
  omega

theorem wordRhs_call {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs} {f g : Fir.FunId}
    {as : List Fir.Arg} (h : wordRhs l L W f (.fir (.call g as)) = true) :
    W.ret g = true ∨ isPackedGet l g = true := by
  simpa [wordRhs] using h

theorem wordRhs_arr {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs} {f : Fir.FunId}
    {op : Src.ArrOp} {as : List Fir.Arg} (h : wordRhs l L W f (.fir (.prim (.arr op) as)) = true) :
    op = .get ∧ ∃ a is, as = a :: is ∧ (L.argArrKind f a).isBoxed = false := by
  cases op <;> cases as <;> simp_all [wordRhs]

theorem decodeReset_bind {limit : Nat} {i : Cfg.Instr} {s x ci m : Nat} {u : Bool}
    (h : decodeReset limit i = some (s, x, ci, m, u)) :
    ∃ as, i = .bind s (.fir (.call (limit + 2) as)) := by
  cases i with
  | bind y r =>
    cases r with
    | fir r =>
      cases r with
      | call f args =>
        simp only [decodeReset] at h
        split at h
        · next hf =>
          have hf' : f = limit + 2 := by simpa using hf
          subst hf'
          split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact ⟨_, by rw [h.1]⟩
            · cases h
          · cases h
        · cases h
      | _ => simp [decodeReset] at h
    | _ => simp [decodeReset] at h

theorem decodeReuse_bind {limit : Nat} {i : Cfg.Instr} {d s ci : Nat} {u : Bool}
    {args : List Fir.Arg} (h : decodeReuse limit i = some (d, s, ci, u, args)) :
    ∃ as, i = .bind d (.fir (.call (limit + 3) as)) := by
  cases i with
  | bind y r =>
    cases r with
    | fir r =>
      cases r with
      | call f args' =>
        simp only [decodeReuse] at h
        split at h
        · next hf =>
          have hf' : f = limit + 3 := by simpa using hf
          subst hf'
          split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              exact ⟨_, by rw [h.1]⟩
            · cases h
          · cases h
        · cases h
      | _ => simp [decodeReuse] at h
    | _ => simp [decodeReuse] at h

theorem decodeEnsureUniq_bind {limit : Nat} {i : Cfg.Instr} {d s : Nat}
    (h : decodeEnsureUniq limit i = some (d, s)) :
    ∃ as, i = .bind d (.fir (.call (limit + 4) as)) := by
  cases i with
  | bind y r =>
    cases r with
    | fir r =>
      cases r with
      | call f args =>
        simp only [decodeEnsureUniq] at h
        split at h
        · next hf =>
          have hf' : f = limit + 4 := by simpa using hf
          subst hf'
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨_, by rw [h.1]⟩
          · cases h
        · cases h
      | _ => simp [decodeEnsureUniq] at h
    | _ => simp [decodeEnsureUniq] at h

theorem evalPrim_word {T : Own.Tables} {H H' : Heap true} {w : Src.Width} {op : Src.WordOp}
    {vs : List RVal} {v : RVal} (hop : wordResult op = true)
    (h : Own.Plain.evalPrim T H (.word w op) vs = .ok (v, H')) : IsWord v := by
  unfold Own.Plain.evalPrim at h
  split at h
  · next ns _ =>
    split at h
    · next n hn =>
      have himm : Own.Plain.scalarImmResult (.word w op) = true := by
        simp [Own.Plain.scalarImmResult, wordNatValued_of_wordResult hop]
      simp only [himm, ↓reduceIte] at h
      simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨n, Lam.wordSem_lt_u64 hn, h.1.symm⟩
    · next b hb => exact absurd hb (Lam.wordSem_ne_bool w op ns b)
    · cases h
  · cases h

/-- A member's right-hand side run by `Own.evalRhs` gives a word. -/
theorem ownEvalRhs_word {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs} {fr : Cfg.Frame}
    {pol : Own.AllocPol} {T : Own.Tables} {H H' : Heap true} {r : Own.Rhs} {v : RVal}
    (hfr : FrameWL W fr) (hr : wordRhs l L W fr.fn r = true)
    (he : Own.evalRhs pol T fr.env H r = .ok (v, H')) : IsWord v := by
  cases r with
  | fir r =>
    cases r with
    | arg a =>
      simp only [Own.evalRhs] at he
      split at he
      · next u hu =>
        simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
        rw [← he.1]
        exact wordArg_word hfr (by simpa [wordRhs] using hr) hu
      · cases he
    | prim op as =>
      simp only [Own.evalRhs] at he
      split at he
      · next vs _ =>
        unfold Own.primResult at he
        split at he
        · next ns _ =>
          split at he
          · next n hn =>
            simp only [Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq,
              Prod.mk.injEq] at he
            rw [← he.1]
            cases op with
            | word w wop => exact ⟨n, Lam.wordSem_lt_u64 hn, rfl⟩
            | arr _ => cases hn
            | _ => simp [wordRhs] at hr
          · cases op with
            | word w wop => next b hb => exact absurd hb (Lam.wordSem_ne_bool w wop ns b)
            | arr _ => next b hb => cases hb
            | _ => simp [wordRhs] at hr
          · cases he
        · cases he
      · cases he
    | call g as => simp [Own.evalRhs] at he
    | _ => simp [wordRhs] at hr
  | _ => simp [wordRhs] at hr

theorem block_mem {fd : Cfg.Fun} {n : Nat} {b : Cfg.Block} (h : fd.block? n = some b) :
    b ∈ fd.blocks :=
  List.mem_of_getElem? h

theorem stkWL_retarget {Q : Cfg.Program} {W : WordDefs} {g g' : Fir.FunId} :
    ∀ {stk : List (Cfg.Frame × Fir.Var)}, StkWL Q W g stk →
      (W.ret g = true ∨ Q.fun? g = none → W.ret g' = true ∨ Q.fun? g' = none) →
      StkWL Q W g' stk
  | [], _, _ => trivial
  | (_, _) :: _, ⟨h1, h2, h3⟩, hf => ⟨h1, fun hm => hf (h2 hm), h3⟩

theorem selectEdge_mem {key : Key.CtorKey} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {e : Cfg.Edge},
      Cfg.selectEdge key alts d = some e → e ∈ alts.map (·.2) ++ d.toList
  | [], d, e, h => by
    simp only [Cfg.selectEdge] at h
    subst h
    simp
  | (k, e') :: rest, d, e, h => by
    simp only [Cfg.selectEdge] at h
    split at h
    · cases h
      simp
    · have := selectEdge_mem h
      simp only [List.mem_append, List.mem_map, Option.mem_toList] at this ⊢
      rcases this with ⟨q, hq, rfl⟩ | hd
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · exact Or.inr hd

section step
variable {Q : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs}

theorem takeEdge_wl (hW : WordDefsOk Q l L W) (hfun : ∀ f fd, Q.fun? f = some fd → f < Q.size)
    {fd : Cfg.Fun} {fr : Cfg.Frame} {stk : List (Cfg.Frame × Fir.Var)} {H : Heap true}
    {b : Cfg.Block} {e : Cfg.Edge} (hfd : Q.fun? fr.fn = some fd) (hb : b ∈ fd.blocks)
    (he : e ∈ b.term.edges) (hs : StateWL Q W (.run fr stk H)) {s' : Cfg.State true} {c : Bool}
    (h : Cfg.takeEdge fd fr stk H e = .next s' c) : StateWL Q W s' := by
  obtain ⟨hfr, _, hstk, hcodes⟩ := hs
  have hF := hW.funs _ _ (hfun _ _ hfd) hfd
  unfold Cfg.takeEdge at h
  split at h
  · next t vs ht hvs =>
    split at h
    · simp only [Sem.Step.next.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨?_, ?_, hstk, hcodes⟩
      · intro y v hy hv
        rcases bindAll_get? _ _ _ y v hv with hv | ⟨i, h1, h2⟩
        · exact hfr y v hy hv
        · rw [List.getElem?_map] at h1
          cases hp : t.params[i]? with
          | none => rw [hp] at h1; cases h1
          | some p =>
            rw [hp] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            obtain ⟨a, ha, hav⟩ := evalArgs_get? hvs h2
            have := hF.edge b hb e he t ht p a (mem_zip_of_get? hp ha) (by rw [h1]; exact hy)
            exact wordArg_word hfr this hav
      · intro j hj
        exact ⟨fd, hfd, t, block_mem ht, hj⟩
    · cases h
  · cases h

theorem cfgStep_call_wl {g : Fir.FunId} {args : List RVal} {stk : List (Cfg.Frame × Fir.Var)}
    {H : Heap true} (hs : StateWL Q W (.call g args stk H)) {s' : Cfg.State true} {c : Bool}
    (h : Cfg.step .rc Q (.call g args stk H) = .next s' c) : StateWL Q W s' := by
  obtain ⟨hargs, hstk, hcodes⟩ := hs
  simp only [Cfg.step] at h
  split at h
  · next gd hgd =>
    split at h
    · next b hb =>
      split at h
      · simp only [Sem.Step.next.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨?_, ?_, hstk, hcodes⟩
        · intro y v hy hv
          rcases bindAll_get? _ _ _ y v hv with hv | ⟨i, h1, h2⟩
          · simp [Src.NatMap.get?] at hv
          · have hpar : gd.params = b.params.map (·.1) := by
              have hb' : gd.blocks[0]? = some b := hb
              simp [Cfg.Fun.params, List.head?_eq_getElem?, hb']
            exact hargs gd hgd i y v (by rw [hpar]; exact h1) h2 hy
        · intro j hj
          exact ⟨gd, hgd, b, block_mem hb, hj⟩
      · cases h
    · cases h
  · cases h

theorem cfgStep_ret_wl {v : RVal} {stk : List (Cfg.Frame × Fir.Var)} {H : Heap true}
    (hs : StateWL Q W (.ret v stk H)) {s' : Cfg.State true} {c : Bool}
    (h : Cfg.step .rc Q (.ret v stk H) = .next s' c) : StateWL Q W s' := by
  obtain ⟨hk, hcodes⟩ := hs
  cases stk with
  | nil => simp [Cfg.step] at h
  | cons p stk =>
    obtain ⟨fr, x⟩ := p
    obtain ⟨hv, hfr, hstk⟩ := hk
    simp only [Cfg.step, Sem.Step.next.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨frameWL_insert hfr hv fr.rest, ?_, hstk,
      fun q hq => hcodes q (List.mem_cons_of_mem _ hq)⟩
    intro j hj
    exact hcodes (fr, x) (by simp) j hj

theorem cfgStep_run_wl (hW : WordDefsOk Q l L W)
    (hfun : ∀ f fd, Q.fun? f = some fd → f < Q.size) (hl : l.sourceCount = Q.size)
    {fr : Cfg.Frame} {stk : List (Cfg.Frame × Fir.Var)} {H : Heap true}
    (hs : StateWL Q W (.run fr stk H)) {s' : Cfg.State true} {c : Bool}
    (h : Cfg.step .rc Q (.run fr stk H) = .next s' c) : StateWL Q W s' := by
  have hs0 := hs
  obtain ⟨hfr, hcode, hstk, hcodes⟩ := hs
  simp only [Cfg.step] at h
  split at h
  · next x g as is hrest =>
    split at h
    · next vs hvs =>
      simp only [Sem.Step.next.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨fd, hfd, b, hb, hi⟩ := hcode (.bind x (.fir (.call g as))) (by rw [hrest]; simp)
      have hF := hW.funs _ _ (hfun _ _ hfd) hfd
      refine ⟨?_, ⟨hfr, ?_, hstk⟩, ?_⟩
      · intro gd hgd i p v hp hv hm
        obtain ⟨a, ha, hav⟩ := evalArgs_get? hvs hv
        exact wordArg_word hfr (hF.call b hb x g as hi gd hgd p a (mem_zip_of_get? hp ha) hm) hav
      · intro hm
        rcases wordRhs_call (hF.bind b hb x _ hi hm) with hr | hp
        · exact Or.inl hr
        · right
          cases hg : Q.fun? g with
          | none => rfl
          | some gd =>
            have h1 : g < Q.size := hfun _ _ hg
            have h2 := isPackedGet_ge hp
            rw [hl] at h2
            exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ 5) h2))
              (Nat.lt_irrefl _)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact frameCode_tail hcode hrest fr.env
        · exact hcodes q hq
    · cases h
  · next x r is hnc hrest =>
    split at h
    · next v H' hev =>
      simp only [Sem.Step.next.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨fd, hfd, b, hb, hi⟩ := hcode (.bind x r) (by rw [hrest]; simp)
      have hF := hW.funs _ _ (hfun _ _ hfd) hfd
      exact ⟨frameWL_insert hfr (fun hm => ownEvalRhs_word hfr (hF.bind b hb x r hi hm) hev) is,
        frameCode_tail hcode hrest _, hstk, hcodes⟩
    all_goals cases h
  · next hrest =>
    split at h
    · next fd hfd =>
      split at h
      · next b hb =>
        have hbm := block_mem hb
        have hF := hW.funs _ _ (hfun _ _ hfd) hfd
        split at h
        · next e he =>
          exact takeEdge_wl hW hfun hfd hbm (by rw [he]; simp [Cfg.Term.edges]) hs0 h
        · next y alts d he =>
          split at h
          · split at h
            · split at h
              · next e hse =>
                exact takeEdge_wl hW hfun hfd hbm
                  (by rw [he]; exact selectEdge_mem hse) hs0 h
              · cases h
            · cases h
          · cases h
        · next a he =>
          split at h
          · next v hv =>
            simp only [Sem.Step.next.injEq] at h
            obtain ⟨rfl, -⟩ := h
            refine ⟨?_, hcodes⟩
            cases stk with
            | nil => trivial
            | cons p stk =>
              obtain ⟨fr', x⟩ := p
              obtain ⟨hfr', hlink, hstk'⟩ := hstk
              refine ⟨fun hm => ?_, hfr', hstk'⟩
              rcases hlink hm with hr | hn
              · exact wordArg_word hfr (hF.ret b hbm a he hr) hv
              · rw [hfd] at hn
                cases hn
          · cases h
        · next g as he =>
          split at h
          · next vs hvs =>
            simp only [Sem.Step.next.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨hca, hrr⟩ := hF.tcall b hbm g as he
            refine ⟨fun gd hgd i p v hp hv hm => ?_, stkWL_retarget hstk (fun hor => ?_), hcodes⟩
            · obtain ⟨a, ha, hav⟩ := evalArgs_get? hvs hv
              exact wordArg_word hfr (hca gd hgd p a (mem_zip_of_get? hp ha) hm) hav
            · rcases hor with hr | hn
              · exact Or.inl (hrr hr)
              · rw [hfd] at hn
                cases hn
          · cases h
        · cases h
      · cases h
    · cases h

end step

theorem wordRhs_prim {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs} {f : Fir.FunId}
    {op : Lam.Prim} {as : List Fir.Arg} (h : wordRhs l L W f (.fir (.prim op as)) = true) :
    (∃ w wop, op = .word w wop ∧ wordResult wop = true) ∨ ∃ aop, op = .arr aop := by
  cases op with
  | word w wop => exact Or.inl ⟨w, wop, rfl, by simpa [wordRhs] using h⟩
  | arr aop => exact Or.inr ⟨aop, rfl⟩
  | _ => simp [wordRhs] at h

theorem head_code {Q : Cfg.Program} {fr : Cfg.Frame} {i : Cfg.Instr} {rest : List Cfg.Instr}
    (h : FrameCode Q fr) (hr : fr.rest = i :: rest) :
    ∃ fd, Q.fun? fr.fn = some fd ∧ ∃ b ∈ fd.blocks, i ∈ b.body :=
  h i (by rw [hr]; exact List.mem_cons_self ..)

theorem evalPrim_arr {T : Own.Tables} {H H' : Heap true} {aop : Src.ArrOp} {vs : List RVal}
    {v : RVal} (h : Own.Plain.evalPrim T H (.arr aop) vs = .ok (v, H')) : False := by
  unfold Own.Plain.evalPrim at h
  split at h
  · rename_i ns _
    have : (Lam.Prim.arr aop).sem ns = none := rfl
    rw [this] at h
    cases h
  · cases h

section rcstep
variable {P : Program} {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs}

/-- The binder of a runtime marker (`P.size + k`, `k < 5`) is never a member. -/
theorem marker_nonmember (hW : WordDefsOk P.base l L W)
    (hfun : ∀ f fd, P.base.fun? f = some fd → f < P.base.size)
    (hl : l.sourceCount = P.base.size) {fr : Cfg.Frame} (hcode : FrameCode P.base fr)
    {y : Fir.Var} {k : Nat} {as : List Fir.Arg} {rest : List Cfg.Instr}
    (hr : fr.rest = .bind y (.fir (.call (P.base.size + k) as)) :: rest) (hk : k < 5) :
    W.mem fr.fn y = false := by
  cases hm : W.mem fr.fn y with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨fd, hfd, b, hb, hi⟩ := hcode (.bind y (.fir (.call (P.base.size + k) as)))
      (by rw [hr]; simp)
    have hF := hW.funs _ _ (hfun _ _ hfd) hfd
    rcases wordRhs_call (hF.bind b hb y _ hi hm) with hr' | hp
    · obtain ⟨gd, hgd⟩ := Option.isSome_iff_exists.mp (hW.rets _ hr')
      have h1 : P.base.size + k < P.base.size := hfun _ _ hgd
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ k) h1) (Nat.lt_irrefl _)
    · have h2 := isPackedGet_ge hp
      rw [hl] at h2
      have : P.base.size + 5 ≤ P.base.size + k := h2
      exact absurd hk (by omega)

/-- **WL is preserved by every step** of the reference-counted model at `Heap true`, under the
word-definition check (`WordDefsOk`, from `checkWordDefs_sound`), given that a non-boxed element
read into a member reads a word (`PackedGetWord`). `hfun`: a function of `P.base` has an id below
its size (`generate` builds the functions of `List.range F.size`); `hl`: the runtime layout starts
at `P.base.size` (`ArrayInline.lowerNative` builds `l` as `⟨P.base.size, _⟩`). -/
theorem step_wl (hW : WordDefsOk P.base l L W)
    (hfun : ∀ f fd, P.base.fun? f = some fd → f < P.base.size)
    (hl : l.sourceCount = P.base.size) {s : Cfg.State true} (hs : StateWL P.base W s)
    (hpk : PackedGetWord P L W s) {s' : Cfg.State true} {c : Bool}
    (h : step P s = .next s' c) : StateWL P.base W s' := by
  cases s with
  | call g args stk H =>
    simp only [step] at h
    exact cfgStep_call_wl hs h
  | ret v stk H =>
    simp only [step] at h
    exact cfgStep_ret_wl hs h
  | run fr stk H =>
    have hs0 := hs
    obtain ⟨hfr, hcode, hstk, hcodes⟩ := hs
    cases hrest : fr.rest with
    | nil =>
      simp only [step, hrest] at h
      exact cfgStep_run_wl hW hfun hl hs0 h
    | cons i rest =>
      have tail : ∀ env, FrameCode P.base { fr with rest, env } := frameCode_tail hcode hrest
      have nonmem : ∀ (y : Fir.Var) (k : Nat) (as : List Fir.Arg),
          i = .bind y (.fir (.call (P.base.size + k) as)) → k < 5 →
          ∀ v, W.mem fr.fn y = true → IsWord v := by
        intro y k as hi hk v hm
        subst hi
        rw [marker_nonmember hW hfun hl hcode hrest hk] at hm
        cases hm
      simp only [step, hrest] at h
      split at h
      · split at h
        · split at h
          · split at h
            · simp only [actionStep] at h
              split at h
              · simp only [Sem.Step.next.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨hfr, tail fr.env, hstk, hcodes⟩
              all_goals cases h
            · cases h
          · cases h
        · cases h
      · split at h
        · split at h
          · next slotReg x ci mask uniq hdr _ =>
            obtain ⟨as, hi⟩ := decodeReset_bind hdr
            split at h
            · split at h
              · simp only [Sem.Step.next.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨frameWL_insert hfr (nonmem _ 2 as hi (by omega) _) rest, tail _, hstk,
                  hcodes⟩
              all_goals cases h
            · cases h
          · next dst slotReg ci uniq args _ hdu =>
            obtain ⟨as, hi⟩ := decodeReuse_bind hdu
            split at h
            · split at h
              · simp only [Sem.Step.next.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨frameWL_insert hfr (nonmem _ 3 as hi (by omega) _) rest, tail _, hstk,
                  hcodes⟩
              all_goals cases h
            · cases h
          · cases h
        · split at h
          · split at h
            · next dst src hde =>
              obtain ⟨as, hi⟩ := decodeEnsureUniq_bind hde
              split at h
              · simp only [Sem.Step.next.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨frameWL_insert hfr (nonmem _ 4 as hi (by omega) _) rest, tail _, hstk,
                  hcodes⟩
              all_goals cases h
            · cases h
          · split at h
            · next =>
              split at h
              · next vs hvs =>
                split at h
                · next v H' hev =>
                  simp only [Sem.Step.next.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  refine ⟨frameWL_insert hfr (fun hm => ?_) rest, tail _, hstk, hcodes⟩
                  obtain ⟨fd, hfd, b, hb, hi⟩ := head_code hcode hrest
                  have hF := hW.funs _ _ (hfun _ _ hfd) hfd
                  obtain ⟨rfl, a, is, rfl, hk⟩ := wordRhs_arr (hF.bind b hb _ _ hi hm)
                  exact hpk _ a is rest vs v H' hrest hm hk hvs hev
                all_goals cases h
              · cases h
            · next =>
              split at h
              · next vs hvs =>
                split at h
                · next v H' hev =>
                  simp only [Sem.Step.next.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  refine ⟨frameWL_insert hfr (fun hm => ?_) rest, tail _, hstk, hcodes⟩
                  obtain ⟨fd, hfd, b, hb, hi⟩ := head_code hcode hrest
                  have hF := hW.funs _ _ (hfun _ _ hfd) hfd
                  rcases wordRhs_prim (hF.bind b hb _ _ hi hm) with ⟨w, wop, rfl, hop⟩ | ⟨aop, rfl⟩
                  · exact evalPrim_word hop hev
                  · exact (evalPrim_arr hev).elim
                all_goals cases h
              · cases h
            · next =>
              split at h
              · split at h
                · next v H' hev =>
                  simp only [Sem.Step.next.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  refine ⟨frameWL_insert hfr (fun hm => ?_) rest, tail _, hstk, hcodes⟩
                  obtain ⟨fd, hfd, b, hb, hi⟩ := head_code hcode hrest
                  have hF := hW.funs _ _ (hfun _ _ hfd) hfd
                  have := hF.bind b hb _ _ hi hm
                  simp [wordRhs] at this
                all_goals cases h
              · exact cfgStep_run_wl hW hfun hl hs0 h
            · exact cfgStep_run_wl hW hfun hl hs0 h

end rcstep


/-! ## The entry and the run -/

/-- **The entry**: a call of a root, on any arguments, satisfies WL (no root has a member
parameter). -/
theorem stateWL_root {Q : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs}
    (hW : WordDefsOk Q l L W) {f : Fir.FunId} (hr : f ∈ Q.exports) (args : List RVal)
    (H : Heap true) : StateWL Q W (.call f args [] H) := by
  refine ⟨fun gd hgd i p v hp _ hm => ?_, trivial, fun _ hq => by cases hq⟩
  have := (hW.roots f hr).2 gd hgd p (List.mem_of_getElem? hp)
  rw [hm] at this
  cases this

section run
variable {P : Program} {l : Native.Layout} {L : Raw.ArrLayout} {W : WordDefs}

/-- **WL along a run**: every state `Cfg.Rc.step` reaches from a WL state is WL, when every state
reached reads words at its non-boxed element reads into members (`PackedGetWord`). -/
theorem star_wl (hW : WordDefsOk P.base l L W)
    (hfun : ∀ f fd, P.base.fun? f = some fd → f < P.base.size)
    (hl : l.sourceCount = P.base.size) {s : Cfg.State true} {n : Nat} {s' : Cfg.State true}
    (hst : Sem.Star (step P) s n s') :
    StateWL P.base W s → (∀ t m, Sem.Star (step P) s m t → PackedGetWord P L W t) →
      StateWL P.base W s' := by
  induction hst with
  | refl => exact fun hs _ => hs
  | free h _ ih =>
    intro hs hpk
    exact ih (step_wl hW hfun hl hs (hpk _ 0 (.refl _)) h) fun t m ht => hpk t m (.free h ht)
  | charge h _ ih =>
    intro hs hpk
    exact ih (step_wl hW hfun hl hs (hpk _ 0 (.refl _)) h)
      fun t m ht => hpk t (m + 1) (.charge h ht)

/-- A function of a candidate the big-`Nat` gate accepts has an id below its size. -/
theorem fun_lt_of_gate {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramN true F bodies P borrows uniqs = true) {f : Fir.FunId} {fd : Cfg.Fun}
    (hf : P.base.fun? f = some fd) : f < P.base.size := by
  have hgen := checkScopedProgramN_generate h
  rw [generate_size hgen]
  rcases Nat.lt_or_ge f F.size with hlt | hge
  · exact hlt
  · rw [(generate_reserved_absent hgen hge).1] at hf
    cases hf

/-- **WL on every state of a root's run** of a candidate the big-`Nat` gate accepts, under the
word-definition check on it and the runtime layout `l` of `ArrayInline.lowerNative`
(`l.sourceCount = P.base.size`), given `PackedGetWord` on every state of the run. -/
theorem reach_wl {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (hgate : checkScopedProgramN true F bodies P borrows uniqs = true)
    (hW : checkWordDefs P.base l L W = true) (hl : l.sourceCount = P.base.size)
    {f : Fir.FunId} (hr : f ∈ P.base.exports) {args : List RVal} {H : Heap true} {n : Nat}
    {s' : Cfg.State true} (hst : Sem.Star (step P) (.call f args [] H) n s')
    (hpk : ∀ t m, Sem.Star (step P) (.call f args [] H) m t → PackedGetWord P L W t) :
    StateWL P.base W s' :=
  star_wl (checkWordDefs_sound hW) (fun _ _ => fun_lt_of_gate hgate) hl hst
    (stateWL_root (checkWordDefs_sound hW) hr args H) hpk

/-- `reach_wl` at the driver's word-defined registers, `checkedWordDefs P.base l L`, which pass
the check by construction. -/
theorem reach_wl_checked {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (hgate : checkScopedProgramN true F bodies P borrows uniqs = true)
    (hl : l.sourceCount = P.base.size) {f : Fir.FunId} (hr : f ∈ P.base.exports)
    {args : List RVal} {H : Heap true} {n : Nat} {s' : Cfg.State true}
    (hst : Sem.Star (step P) (.call f args [] H) n s')
    (hpk : ∀ t m, Sem.Star (step P) (.call f args [] H) m t →
      PackedGetWord P L (checkedWordDefs P.base l L) t) :
    StateWL P.base (checkedWordDefs P.base l L) s' :=
  reach_wl hgate (checkedWordDefs_check P.base l L) hl hr hst hpk

end run

end IxCC.Cfg.Rc.NatCells.WordLits
