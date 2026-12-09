import IxCC.Recheck.Split.BackHalf
import IxCC.Recheck.Proof.Soundness

/-!
# Exact Checker-Equality & Soundness Proofs for `Recheck.Split`

Proves that the per-function split back-half rechecker (`runSplit`) and its
content-addressed shallow-key memoized twin (`runSplitMemo`) agree **identically**
with the monolithic shipped rechecker (`Recheck.run`) on every input (both
accepted and rejected certificates), with zero `sorry` and strictly standard
axioms:

- `runSplit_eq`: `runSplit cfg P c = Recheck.run cfg P c`
- `runSplitMemo_eq`: `memo.Valid → (runSplitMemo memo cfg P c).1 = Recheck.run cfg P c`
- `runSplitMemo_valid`: `memo.Valid → (runSplitMemo memo cfg P c).2.Valid`
- `runSplit_sound`, `runSplitMemo_sound`, `runSplit_sound_at`,
  `runSplit_sound_unchanged`, `runSplit_sound_bytes`, `runSplit_driver_exists`,
  `runSplit_sound_of_eval`, `runSplit_sound_nat`, `runSplit_sound_ctor0`:
  every existing end-to-end soundness theorem carries over unchanged.
- `runOptSplit_eq`, `runOptSplitMemo_eq`, `runOptRcSplit_eq`,
  `runOptRcSplitMemo_eq`, `runRcSplit_eq`, `runRcSplitMemo_eq`,
  `runRcUnifiedSplit_eq`, `runRcUnifiedSplitMemo_eq`:
  exact checker equality for the `--opt` and plain-RC split/memoized drivers.
-/

set_option autoImplicit false

namespace IxCC.Recheck.Split

open IxCC.Lir (VReg Label FunId Word)
open IxCC.Sem (Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-! ## Section 1: `Xv.Select` `fn`-irrelevance & `stats = false` purity -/

section SelectPurity

open IxCC.Xv.Select

/-- `m : SelM α` is pure w.r.t. `Ctx.fn` and `St.fired` when `st.stats = false`:
it preserves `st.stats = false` and `st.fired`, and changing `c.fn` only updates
`Error.fn`. -/
private def SelPure {α : Type} (m : SelM α) : Prop :=
  ∀ (c₁ c₂ : Ctx) (st : St),
    st.stats = false →
    c₂ = { c₁ with fn := c₂.fn } →
    match m c₁ st with
    | .ok (a, st') => st'.stats = false ∧ st'.fired = st.fired ∧ m c₂ st = .ok (a, st')
    | .error e => m c₂ st = .error { e with fn := c₂.fn }

private theorem selPure_pure {α : Type} (a : α) : SelPure (pure a : SelM α) := by
  intro c₁ c₂ st hst _
  exact ⟨hst, rfl, rfl⟩

private theorem selPure_bind {α β : Type} {f : SelM α} {g : α → SelM β}
    (hf : SelPure f) (hg : ∀ a, SelPure (g a)) : SelPure (f >>= g) := by
  intro c₁ c₂ st hst hc
  have h1 := hf c₁ c₂ st hst hc
  show (match (do let (a, st') ← f c₁ st; g a c₁ st') with
        | .ok (b, st'') => st''.stats = false ∧ st''.fired = st.fired ∧
            (do let (a, st') ← f c₂ st; g a c₂ st') = .ok (b, st'')
        | .error e => (do let (a, st') ← f c₂ st; g a c₂ st') = .error { e with fn := c₂.fn })
  cases hf1 : f c₁ st with
  | error e =>
      rw [hf1] at h1
      simp only [bind, Except.bind, h1]
  | ok p =>
      obtain ⟨a, st'⟩ := p
      rw [hf1] at h1
      obtain ⟨hst', hfired', hf2⟩ := h1
      simp only [bind, Except.bind, hf2]
      have h2 := hg a c₁ c₂ st' hst' hc
      cases hg1 : g a c₁ st' with
      | error e =>
          rw [hg1] at h2
          exact h2
      | ok q =>
          obtain ⟨b, st''⟩ := q
          rw [hg1] at h2
          obtain ⟨hst'', hfired'', hg2⟩ := h2
          exact ⟨hst'', hfired''.trans hfired', hg2⟩

private theorem selPure_ite {α : Type} (p : Prop) [Decidable p] {t e : SelM α}
    (ht : SelPure t) (he : SelPure e) : SelPure (if p then t else e) := by
  by_cases h : p <;> simp [h, ht, he]

private theorem selPure_dite {α : Type} (p : Prop) [Decidable p] {t : p → SelM α} {e : ¬ p → SelM α}
    (ht : ∀ h, SelPure (t h)) (he : ∀ h, SelPure (e h)) : SelPure (dite p t e) := by
  by_cases h : p <;> simp [h, ht, he]

private theorem selPure_forM {α : Type} (f : α → SelM Unit) (hf : ∀ x, SelPure (f x)) :
    ∀ xs : List α, SelPure (xs.forM f)
  | [] => selPure_pure ()
  | x :: xs => selPure_bind (hf x) (fun _ => selPure_forM f hf xs)

private theorem selPure_allM {α : Type} (f : α → SelM Bool) (hf : ∀ x, SelPure (f x)) :
    ∀ xs : List α, SelPure (xs.allM f)
  | [] => selPure_pure true
  | x :: xs => by
      unfold List.allM
      exact selPure_bind (hf x) fun b => by
        cases b
        · exact selPure_pure false
        · exact selPure_allM f hf xs

private theorem selPure_fresh : SelPure fresh := by
  intro c₁ c₂ st hst _
  exact ⟨hst, rfl, rfl⟩

private theorem selPure_fire (name : String) : SelPure (fire name) := by
  intro c₁ c₂ st hst _
  have h1 : fire name c₁ st =
      .ok ((), if st.stats then { st with fired := st.fired.insert name (st.fired.getD name 0 + 1) } else st) := rfl
  have h2 : fire name c₂ st =
      .ok ((), if st.stats then { st with fired := st.fired.insert name (st.fired.getD name 0 + 1) } else st) := rfl
  rw [h1, h2, hst]
  exact ⟨hst, rfl, rfl⟩

private theorem selPure_consume (j : Nat) : SelPure (consume j) := by
  intro c₁ c₂ st hst _
  exact ⟨hst, rfl, rfl⟩

private theorem selPure_unsupported {α : Type} (form reason : String) :
    SelPure (unsupported form reason : SelM α) := by
  intro c₁ c₂ st _ hc
  have h1 : (unsupported form reason : SelM α) c₁ st =
      .error { fn := c₁.fn, block := c₁.label, stmt := c₁.site, form, reason } := rfl
  have h2 : (unsupported form reason : SelM α) c₂ st =
      .error { fn := c₂.fn, block := c₂.label, stmt := c₂.site, form, reason } := rfl
  rw [h1, h2]
  have hlbl : c₂.label = c₁.label := by rw [hc]
  have hsite : c₂.site = c₁.site := by rw [hc]
  rw [hlbl, hsite]

private theorem selPure_useCount (x : VReg) : SelPure (useCount x) := by
  intro c₁ c₂ st hst hc
  have h1 : useCount x c₁ st = .ok (c₁.uses.getD x 0, st) := rfl
  have h2 : useCount x c₂ st = .ok (c₂.uses.getD x 0, st) := rfl
  have huses : c₂.uses = c₁.uses := by rw [hc]
  rw [h1, h2, huses]
  exact ⟨hst, rfl, rfl⟩

private theorem selPure_singleUse (x : VReg) : SelPure (singleUse x) := by
  unfold singleUse
  exact selPure_bind (selPure_useCount x) fun _ => selPure_pure _

private theorem selPure_sitePos : SelPure sitePos := by
  intro c₁ c₂ st hst hc
  have h1 : sitePos c₁ st = .ok (c₁.site.getD c₁.size, st) := rfl
  have h2 : sitePos c₂ st = .ok (c₂.site.getD c₂.size, st) := rfl
  have hsite : c₂.site = c₁.site := by rw [hc]
  have hsz : c₂.size = c₁.size := by rw [hc]
  rw [h1, h2, hsite, hsz]
  exact ⟨hst, rfl, rfl⟩

private theorem defStmt?_eval (x : VReg) (c : Ctx) (st : St) :
    defStmt? x c st =
      match c.defs[x]? with
      | none => .ok (none, st)
      | some (j, r) =>
          if j < c.site.getD c.size then
            if st.consumed.contains j then .ok (none, st)
            else if stableFrom x r ((c.body.drop j).take (c.site.getD c.size - j)) then .ok (some (j, r), st)
            else .ok (none, st)
          else .ok (none, st) := by
  unfold defStmt?
  cases hdef : c.defs[x]? with
  | none =>
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure, StateT.pure, Except.pure, hdef]
  | some p =>
      obtain ⟨j, r⟩ := p
      by_cases h1 : j < c.site.getD c.size
      · by_cases h2 : st.consumed.contains j
        · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
            MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
            StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
            pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, ↓reduceIte]
        · by_cases h3 : stableFrom x r ((c.body.drop j).take (c.site.getD c.size - j))
          · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
              MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
              StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
              pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte]
          · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
              MonadReaderOf.read, ReaderT.read, readThe, get, MonadState.get, MonadStateOf.get,
              StateT.get, getThe, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
              pure, ReaderT.pure, StateT.pure, Except.pure, sitePos, hdef, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte]
      · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
          MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure, StateT.pure, Except.pure,
          sitePos, hdef, h1, ↓reduceIte]

private theorem selPure_defStmt? (x : VReg) : SelPure (defStmt? x) := by
  intro c₁ c₂ st hst hc
  have hdefs : c₂.defs = c₁.defs := by rw [hc]
  have hsite : c₂.site = c₁.site := by rw [hc]
  have hsz : c₂.size = c₁.size := by rw [hc]
  have hbody : c₂.body = c₁.body := by rw [hc]
  rw [defStmt?_eval x c₁ st, defStmt?_eval x c₂ st, hdefs, hsite, hsz, hbody]
  cases c₁.defs[x]? with
  | none => exact ⟨hst, rfl, rfl⟩
  | some p =>
      by_cases h1 : p.1 < c₁.site.getD c₁.size
      · by_cases h2 : st.consumed.contains p.1
        · simp only [h1, h2, ↓reduceIte, hst, and_self]
        · by_cases h3 : stableFrom x p.2 ((c₁.body.drop p.1).take (c₁.site.getD c₁.size - p.1))
          · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hst, and_self]
          · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hst, and_self]
      · simp only [h1, ↓reduceIte, hst, and_self]

private theorem selPure_pureBetween (j i : Nat) : SelPure (pureBetween j i) := by
  intro c₁ c₂ st hst hc
  have h1 : pureBetween j i c₁ st = .ok (c₁.effects.all (fun p => p ≤ j || i ≤ p), st) := rfl
  have h2 : pureBetween j i c₂ st = .ok (c₂.effects.all (fun p => p ≤ j || i ≤ p), st) := rfl
  have heff : c₂.effects = c₁.effects := by rw [hc]
  rw [h1, h2, heff]
  exact ⟨hst, rfl, rfl⟩

/-- `argFits` reads only the block-local fields of the context, never `Ctx.fn`. -/
private theorem argFits_fn {c c' : Ctx} (hc : c' = { c with fn := c'.fn }) (bits : Nat) :
    ∀ (fuel : Nat) (a : Lir.Arg), argFits c' bits fuel a = argFits c bits fuel a := by
  rw [hc]
  intro fuel
  induction fuel with
  | zero => intro a; cases a <;> rfl
  | succ n ih =>
      intro a
      cases a with
      | imm k => rfl
      | v y => simp only [argFits, ih]

private theorem aluFits_fn {c c' : Ctx} (hc : c' = { c with fn := c'.fn })
    (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) : aluFits c' o w a b = aluFits c o w a b := by
  simp only [aluFits, argFits_fn hc]

/-- `read` itself observes `Ctx.fn`, so a continuation of it is pure when it is pure for each
context and does not distinguish contexts that differ only in `fn`. -/
private theorem selPure_read_bind {β : Type} {k : Ctx → SelM β} (hk : ∀ c, SelPure (k c))
    (hinv : ∀ c c' : Ctx, c' = { c with fn := c'.fn } → k c' = k c) : SelPure (read >>= k) := by
  intro c₁ c₂ st hst hc
  have h1 : (read >>= k) c₁ st = k c₁ c₁ st := rfl
  have h2 : (read >>= k) c₂ st = k c₂ c₂ st := rfl
  rw [h1, h2, hinv c₁ c₂ hc]
  exact hk c₁ c₁ c₂ st hst hc

syntax "sel_pure" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sel_pure [$extras,*]) =>
    `(tactic| (
      repeat (first
        | with_reducible exact selPure_fresh
        | with_reducible exact selPure_fire _
        | with_reducible exact selPure_consume _
        | with_reducible exact selPure_unsupported _ _
        | with_reducible exact selPure_useCount _
        | with_reducible exact selPure_singleUse _
        | with_reducible exact selPure_sitePos
        | with_reducible exact selPure_defStmt? _
        | with_reducible exact selPure_pureBetween _ _
        $[| with_reducible exact $extras]*
        | with_reducible apply selPure_pure
        | with_reducible refine selPure_read_bind (fun _ => ?_) (fun _ _ hc => by
            first | (simp only [argFits_fn hc]; done) | (simp only [aluFits_fn hc]; done))
        | with_reducible refine selPure_bind ?_ (fun _ => ?_)
        | with_reducible apply selPure_ite
        | with_reducible refine selPure_dite _ (fun _ => ?_) (fun _ => ?_)
        | with_reducible refine selPure_forM _ (fun _ => ?_) _
        | with_reducible refine selPure_allM _ (fun _ => ?_) _
        | split
        | dsimp only)))

private theorem selPure_movImm (x : VReg) (k : Word) : SelPure (movImm x k) := by
  unfold movImm; sel_pure []

private theorem selPure_materialize (k : Word) : SelPure (materialize k) := by
  unfold materialize; sel_pure [selPure_movImm _ _]

private theorem selPure_argReg (a : Lir.Arg) : SelPure (argReg a) := by
  cases a <;> unfold argReg <;> sel_pure [selPure_materialize _]

private theorem selPure_argRegs : ∀ as : List Lir.Arg, SelPure (argRegs as)
  | [] => selPure_pure ([], [])
  | a :: as => by
      unfold argRegs
      exact selPure_bind (selPure_argReg a) fun _ =>
        selPure_bind (selPure_argRegs as) fun _ => selPure_pure _

private theorem selPure_argTrunc (w : X86.Width) (a : Lir.Arg) : SelPure (argTrunc w a) := by
  unfold argTrunc; sel_pure [selPure_materialize _]

private theorem selPure_foldOne (l : Lin) (used : List Nat) :
    ∀ ts : List (Xv.Base VReg × Nat), SelPure (foldOne l used ts)
  | [] => selPure_pure none
  | (t, m) :: rest => by
      unfold foldOne
      refine selPure_bind ?_ fun r => ?_
      · sel_pure []
      · cases r with
        | some r => exact selPure_pure (some r)
        | none => exact selPure_foldOne l used rest

private theorem selPure_foldLinFuel : ∀ (fuel : Nat) (l : Lin) (used : List Nat),
    SelPure (foldLinFuel fuel l used)
  | 0, l, used => selPure_pure (l, used)
  | fuel + 1, l, used => by
      unfold foldLinFuel
      exact selPure_bind (selPure_foldOne l used l.terms) fun r => by
        cases r with
        | none => exact selPure_pure (l, used)
        | some p => exact selPure_foldLinFuel fuel p.1 (p.2 :: used)

private theorem selPure_foldLin (l : Lin) : SelPure (foldLin l) :=
  selPure_foldLinFuel 4 l []

private theorem selPure_commitFold (used : List Nat) : SelPure (commitFold used) := by
  unfold commitFold; sel_pure []

private theorem selPure_buildAmode (m : Lir.Addr) : SelPure (buildAmode m) := by
  unfold buildAmode; sel_pure [selPure_foldLin _, selPure_commitFold _]

private theorem selPure_sinkLoad? (y : VReg) (i bytes : Nat) : SelPure (sinkLoad? y i bytes) := by
  unfold sinkLoad?; sel_pure [selPure_buildAmode _]

private theorem selPure_producerArgs (mn : X86.Mnemonic) (w : X86.Width) (a : Xv.XArg VReg)
    (b : Lir.Arg) (tag : String) (imm8 : Bool := true) :
    SelPure (producerArgs mn w a b tag imm8) := by
  unfold producerArgs; sel_pure [selPure_materialize _]

private theorem selPure_cmpProducer (cx : X86.Condition) (w : X86.Width) (a b : Lir.Arg) (site : Nat) :
    SelPure (cmpProducer cx w a b site) := by
  unfold cmpProducer
  sel_pure [selPure_sinkLoad? _ _ _, selPure_producerArgs _ _ _ _ _ _, selPure_materialize _]

private theorem selPure_testImm (cc : X86.Condition) (w : X86.Width) (a : VReg) (k : Word) (site : Nat) :
    SelPure (testImm cc w a k site) := by
  unfold testImm; sel_pure [selPure_sinkLoad? _ _ _, selPure_materialize _]

private theorem selPure_testProducer (zero : Bool) (w : X86.Width) (a b : Lir.Arg) (site : Nat) :
    SelPure (testProducer zero w a b site) := by
  unfold testProducer
  sel_pure [selPure_sinkLoad? _ _ _, selPure_testImm _ _ _ _ _, selPure_materialize _]

private theorem selPure_compareProducer (c : Lir.Cond) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (compareProducer c w a b) := by
  unfold compareProducer
  sel_pure [selPure_cmpProducer _ _ _ _ _, selPure_testProducer _ _ _ _ _]

private theorem selPure_narrowed (w : X86.Width) (x dst : VReg) (body : List (Xv.Inst VReg)) :
    SelPure (narrowed w x dst body) := by
  unfold narrowed; sel_pure []

private theorem selPure_aluImm (mn : X86.Mnemonic) (wo : X86.Width) (dst a : VReg) (k : Word) :
    SelPure (aluImm mn wo dst a k) := by
  unfold aluImm; sel_pure [selPure_materialize _]

private theorem selPure_tieOrder (a b : VReg) : SelPure (tieOrder a b) := by
  unfold tieOrder; sel_pure []

private theorem selPure_leaAdd? (x : VReg) (o : Lir.BinOp) (a b : Lir.Arg) :
    SelPure (leaAdd? x o a b) := by
  unfold leaAdd?; sel_pure [selPure_foldLin _, selPure_commitFold _]

private theorem selPure_selectAlu (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectAlu i x o w a b) := by
  unfold selectAlu
  sel_pure [selPure_leaAdd? _ _ _ _, selPure_narrowed _ _ _ _, selPure_sinkLoad? _ _ _,
    selPure_aluImm _ _ _ _ _, selPure_tieOrder _ _, selPure_materialize _]

private theorem selPure_mulImm (wo : X86.Width) (dst a : VReg) (k : Word) :
    SelPure (mulImm wo dst a k) := by
  unfold mulImm; sel_pure [selPure_materialize _]

private theorem selPure_selectMul (i : Nat) (x : VReg) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectMul i x w a b) := by
  unfold selectMul
  sel_pure [selPure_narrowed _ _ _ _, selPure_sinkLoad? _ _ _, selPure_mulImm _ _ _ _,
    selPure_tieOrder _ _, selPure_materialize _]

private theorem selPure_selectShift (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectShift x o w a b) := by
  unfold selectShift
  sel_pure [selPure_argTrunc _ _, selPure_argReg _, selPure_narrowed _ _ _ _, selPure_materialize _]

private theorem selPure_selectRotate (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectRotate x o w a b) := by
  unfold selectRotate
  sel_pure [selPure_argTrunc _ _, selPure_argReg _, selPure_narrowed _ _ _ _]

private theorem selPure_selectDiv (i : Nat) (x : VReg) (rem : Bool) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectDiv i x rem w a b) := by
  unfold selectDiv
  sel_pure [selPure_argTrunc _ _, selPure_argReg _, selPure_sinkLoad? _ _ _,
    selPure_narrowed _ _ _ _, selPure_materialize _]

private theorem selPure_selectBin (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectBin i x o w a b) := by
  cases o <;> unfold selectBin
  · exact selPure_selectAlu i x .add w a b
  · exact selPure_selectAlu i x .sub w a b
  · exact selPure_selectAlu i x .and w a b
  · exact selPure_selectAlu i x .or w a b
  · exact selPure_selectAlu i x .xor w a b
  · exact selPure_selectMul i x w a b
  · exact selPure_selectShift x .shl w a b
  · exact selPure_selectShift x .shr w a b
  · exact selPure_selectShift x .sar w a b
  · exact selPure_selectRotate x .rol w a b
  · exact selPure_selectRotate x .ror w a b
  · exact selPure_selectDiv i x false w a b
  · exact selPure_selectDiv i x true w a b

private theorem selPure_selectSelect (i : Nat) (x : VReg) (c : Lir.Cond) (w : X86.Width)
    (a b t f : Lir.Arg) : SelPure (selectSelect i x c w a b t f) := by
  unfold selectSelect
  sel_pure [selPure_compareProducer _ _ _ _, selPure_argReg _, selPure_sinkLoad? _ _ _,
    selPure_materialize _]

private theorem selPure_selectTest (x : VReg) (c : Lir.Cond) (w : X86.Width) (a b : Lir.Arg) :
    SelPure (selectTest x c w a b) := by
  unfold selectTest; sel_pure [selPure_compareProducer _ _ _ _]

private theorem selPure_selectLoad (x : VReg) (w : X86.Width) (e : Lir.Ext) (m : Lir.Addr) :
    SelPure (selectLoad x w e m) := by
  unfold selectLoad; sel_pure [selPure_buildAmode _, selPure_aluImm _ _ _ _ _]

private theorem selPure_selectStore (w : X86.Width) (m : Lir.Addr) (a : Lir.Arg) :
    SelPure (selectStore w m a) := by
  unfold selectStore
  sel_pure [selPure_buildAmode _, selPure_foldLin _, selPure_commitFold _, selPure_materialize _]

private theorem selPure_selectBsr64 (x : VReg) (a : Lir.Arg) : SelPure (selectBsr64 x a) := by
  unfold selectBsr64; sel_pure [selPure_argReg _]

private theorem selPure_selectMulWide (i : Nat) (lo hi : VReg) (a b : Lir.Arg) :
    SelPure (selectMulWide i lo hi a b) := by
  unfold selectMulWide; sel_pure [selPure_sinkLoad? _ _ _, selPure_argReg _]

private theorem selPure_selectLimb (i : Nat) (r1 r2 : VReg) (op : Lir.LimbOp) :
    SelPure (selectLimb i r1 r2 op) := by
  cases op <;> unfold selectLimb <;>
    sel_pure [selPure_selectMulWide _ _ _ _ _, selPure_sinkLoad? _ _ _, selPure_argReg _,
      selPure_materialize _]

private theorem selPure_selectAssign (i : Nat) (x : VReg) (r : Lir.Rhs) :
    SelPure (selectAssign i x r) := by
  cases r <;> unfold selectAssign <;>
    sel_pure [selPure_movImm _ _, selPure_selectBin _ _ _ _ _ _, selPure_selectLoad _ _ _ _,
      selPure_buildAmode _, selPure_selectSelect _ _ _ _ _ _ _ _, selPure_selectTest _ _ _ _ _,
      selPure_selectBsr64 _ _]

private theorem selPure_selectStmt (i : Nat) (s : Lir.Stmt) : SelPure (selectStmt i s) := by
  cases s <;> unfold selectStmt <;>
    sel_pure [selPure_selectAssign _ _ _, selPure_selectLimb _ _ _ _, selPure_selectStore _ _ _,
      selPure_argRegs _]

private theorem selPure_edgeArgs (e : Lir.Edge) : SelPure (edgeArgs e) := by
  unfold edgeArgs; sel_pure [selPure_argRegs _]

private theorem selPure_selectBrOvf (o : Lir.Ovf) (x : VReg) (a b : Lir.Arg)
    (ok ovf : Xv.Edge VReg) : SelPure (selectBrOvf o x a b ok ovf) := by
  unfold selectBrOvf
  sel_pure [selPure_sinkLoad? _ _ _, selPure_argReg _, selPure_materialize _,
    selPure_producerArgs _ _ _ _ _ _]

private theorem selPure_selectTerm (t : Lir.Term) : SelPure (selectTerm t) := by
  cases t <;> unfold selectTerm <;>
    sel_pure [selPure_edgeArgs _, selPure_compareProducer _ _ _ _,
      selPure_selectBrOvf _ _ _ _ _ _, selPure_argRegs _]

private theorem selectStmts_step (c : Ctx) (s : Lir.Stmt) (i : Nat)
    (rest : List (Lir.Stmt × Nat)) (out : List (Xv.Inst VReg)) (st : St) :
    selectStmts c ((s, i) :: rest) out st =
      if st.consumed.contains i then selectStmts c rest out st
      else match selectStmt i s { c with site := some i } st with
        | .error e => .error e
        | .ok (insts, st1) => selectStmts c rest (insts ++ out) st1 := by
  conv => lhs; unfold selectStmts
  dsimp only [get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
    bind, StateT.bind, Except.bind, pure, Except.pure, ReaderT.run]
  by_cases h : st.consumed.contains i
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases hs : selectStmt i s { c with site := some i } st with
    | error e => simp only [StateT.bind, hs, bind, Except.bind]
    | ok p => simp only [StateT.bind, hs, bind, Except.bind]

private theorem selectStmts_fn_irrel (c₁ c₂ : Ctx) (hc : c₂ = { c₁ with fn := c₂.fn }) :
    ∀ (ss : List (Lir.Stmt × Nat)) (out : List (Xv.Inst VReg)) (st : St),
      st.stats = false →
      match selectStmts c₁ ss out st with
      | .ok (res, st') => st'.stats = false ∧ st'.fired = st.fired ∧ selectStmts c₂ ss out st = .ok (res, st')
      | .error e => selectStmts c₂ ss out st = .error { e with fn := c₂.fn }
  | [], out, st, hst => ⟨hst, rfl, rfl⟩
  | (s, i) :: rest, out, st, hst => by
      rw [selectStmts_step c₁, selectStmts_step c₂]
      by_cases hcon : st.consumed.contains i
      · simp only [hcon, ↓reduceIte]
        exact selectStmts_fn_irrel c₁ c₂ hc rest out st hst
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte]
        have hc' : ({ c₂ with site := some i } : Ctx) =
            { ({ c₁ with site := some i } : Ctx) with fn := ({ c₂ with site := some i } : Ctx).fn } := by
          rw [hc]
        have h1 := selPure_selectStmt i s { c₁ with site := some i } { c₂ with site := some i } st hst hc'
        cases hs : selectStmt i s { c₁ with site := some i } st with
        | error e =>
            rw [hs] at h1
            rw [h1]
        | ok p =>
            obtain ⟨insts, st1⟩ := p
            rw [hs] at h1
            obtain ⟨hst1, hfired1, hs2⟩ := h1
            rw [hs2]
            dsimp only
            have h2 := selectStmts_fn_irrel c₁ c₂ hc rest (insts ++ out) st1 hst1
            cases hr : selectStmts c₁ rest (insts ++ out) st1 with
            | error e =>
                rw [hr] at h2
                exact h2
            | ok q =>
                obtain ⟨res, st2⟩ := q
                rw [hr] at h2
                obtain ⟨hst2, hfired2, hr2⟩ := h2
                exact ⟨hst2, hfired2.trans hfired1, hr2⟩

private theorem selectBlock_step (fn : FunId) (uses : NatMap Nat) (label : Label)
    (b : Lir.Block) (st : St) :
    let body := b.body.toList
    let ctx : Ctx := { fn, label, size := body.length, uses, defs := defSites body,
                       effects := effectSites body, body }
    selectBlock fn uses label b st =
      match selectTerm b.term ctx { st with consumed := [] } with
      | .error e => .error e
      | .ok ((pre, term), st1) =>
          match selectStmts ctx body.zipIdx.reverse pre st1 with
          | .error e => .error e
          | .ok (out, st2) =>
              .ok (({ params := b.params, body := out.toArray, term, cold := b.cold },
                    consumedDefs body st2.consumed), st2) := by
  dsimp only [selectBlock, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    ReaderT.run, get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases ht : selectTerm b.term
      { fn, label, size := b.body.toList.length, uses, defs := defSites b.body.toList,
        effects := effectSites b.body.toList, body := b.body.toList } { st with consumed := [] } with
  | error e => rfl
  | ok p =>
      dsimp only
      cases hs : selectStmts
          { fn, label, size := b.body.toList.length, uses, defs := defSites b.body.toList,
            effects := effectSites b.body.toList, body := b.body.toList }
          b.body.toList.zipIdx.reverse p.1.1 p.2 <;> rfl

private theorem selectBlock_fn_irrel (fn₁ fn₂ : FunId) (uses : NatMap Nat) (label : Label)
    (b : Lir.Block) (st : St) (hst : st.stats = false) :
    match selectBlock fn₁ uses label b st with
    | .ok (res, st') => st'.stats = false ∧ st'.fired = st.fired ∧ selectBlock fn₂ uses label b st = .ok (res, st')
    | .error e => selectBlock fn₂ uses label b st = .error { e with fn := fn₂ } := by
  rw [selectBlock_step fn₁, selectBlock_step fn₂]
  let body := b.body.toList
  let c₁ : Ctx := { fn := fn₁, label, size := body.length, uses, defs := defSites body,
                    effects := effectSites body, body }
  let c₂ : Ctx := { fn := fn₂, label, size := body.length, uses, defs := defSites body,
                    effects := effectSites body, body }
  have hc : c₂ = { c₁ with fn := c₂.fn } := rfl
  have hterm := selPure_selectTerm b.term c₁ c₂ { st with consumed := [] } hst hc
  cases ht : selectTerm b.term c₁ { st with consumed := [] } with
  | error e =>
      rw [ht] at hterm
      rw [hterm]
  | ok p =>
      obtain ⟨⟨pre, term⟩, st1⟩ := p
      rw [ht] at hterm
      obtain ⟨hst1, hfired1, ht2⟩ := hterm
      rw [ht2]
      dsimp only
      have hss := selectStmts_fn_irrel c₁ c₂ hc body.zipIdx.reverse pre st1 hst1
      cases hsr : selectStmts c₁ body.zipIdx.reverse pre st1 with
      | error e =>
          rw [hsr] at hss
          rw [hss]
      | ok q =>
          obtain ⟨out, st2⟩ := q
          rw [hsr] at hss
          obtain ⟨hst2, hfired2, hss2⟩ := hss
          exact ⟨hst2, hfired2.trans hfired1, by rw [hss2]⟩

private theorem selectBlocks_step (fn : FunId) (uses : NatMap Nat)
    (b : Lir.Block) (l : Label) (rest : List (Lir.Block × Label)) (st : St) :
    selectBlocks fn uses ((b, l) :: rest) st =
      match selectBlock fn uses l b st with
      | .error e => .error e
      | .ok (xb, st1) =>
          match selectBlocks fn uses rest st1 with
          | .error e => .error e
          | .ok (xbs, st2) => .ok (xb :: xbs, st2) := by
  dsimp only [selectBlocks, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases hb : selectBlock fn uses l b st with
  | error e => rfl
  | ok p =>
      dsimp only
      cases hr : selectBlocks fn uses rest p.2 <;> rfl

private theorem selectBlocks_fn_irrel (fn₁ fn₂ : FunId) (uses : NatMap Nat) :
    ∀ (bs : List (Lir.Block × Label)) (st : St),
      st.stats = false →
      match selectBlocks fn₁ uses bs st with
      | .ok (res, st') => st'.stats = false ∧ st'.fired = st.fired ∧ selectBlocks fn₂ uses bs st = .ok (res, st')
      | .error e => selectBlocks fn₂ uses bs st = .error { e with fn := fn₂ }
  | [], st, hst => ⟨hst, rfl, rfl⟩
  | (b, l) :: rest, st, hst => by
      rw [selectBlocks_step fn₁, selectBlocks_step fn₂]
      have h1 := selectBlock_fn_irrel fn₁ fn₂ uses l b st hst
      cases hb : selectBlock fn₁ uses l b st with
      | error e =>
          rw [hb] at h1
          rw [h1]
      | ok p =>
          obtain ⟨xb, st1⟩ := p
          rw [hb] at h1
          obtain ⟨hst1, hfired1, hb2⟩ := h1
          rw [hb2]
          dsimp only
          have h2 := selectBlocks_fn_irrel fn₁ fn₂ uses rest st1 hst1
          cases hr : selectBlocks fn₁ uses rest st1 with
          | error e =>
              rw [hr] at h2
              rw [h2]
          | ok q =>
              obtain ⟨xbs, st2⟩ := q
              rw [hr] at h2
              obtain ⟨hst2, hfired2, hr2⟩ := h2
              exact ⟨hst2, hfired2.trans hfired1, by rw [hr2]⟩

private theorem selectFunc_step (fn : FunId) (f : Lir.Func) :
    (selectFunc false fn f).run {} =
      match selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
          { next := maxVReg f + 1, fired := {}, stats := false } with
      | .error e => .error e
      | .ok (sel, st) =>
          let dead := sel.flatMap Prod.snd
          let blocks := sel.map Prod.fst
          match blocks.zipIdx.find? (fun x => !x.1.avoids dead) with
          | some (_, l) =>
              .error { fn, block := l, stmt := none, form := "fold",
                       reason := "an instruction reads a folded register" }
          | none =>
              .ok ({ name := f.name, params := f.params, results := f.results,
                     blocks := blocks.toArray, conv := f.conv }, st.fired) := by
  dsimp only [selectFunc, StateT.run, get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, throw, MonadExceptOf.throw,
    throwThe, Function.comp]
  cases hb : selectBlocks fn (useCounts f) f.blocks.toList.zipIdx
      { next := maxVReg f + 1, fired := {}, stats := false } with
  | error e => rfl
  | ok p =>
      dsimp only
      cases hf : (p.1.map Prod.fst).zipIdx.find? (fun x => !x.1.avoids (p.1.flatMap Prod.snd)) <;>
        rfl

/-- For `stats = false` starting from `fired = {}`, `selectFunc false fn f {}`
preserves `fired = {}` and equals `(selectFunc false 0 f).run {}` up to setting
`Error.fn := fn`. -/
theorem selectFunc_false_empty (fn : FunId) (f : Lir.Func) :
    (selectFunc false fn f).run {} =
      match (selectFunc false 0 f).run {} with
      | .ok (xf, _) => .ok (xf, {})
      | .error e => .error { e with fn := fn } := by
  rw [selectFunc_step fn, selectFunc_step 0]
  have h1 := selectBlocks_fn_irrel 0 fn (useCounts f) f.blocks.toList.zipIdx
    { next := maxVReg f + 1, fired := {}, stats := false } rfl
  cases hb0 : selectBlocks 0 (useCounts f) f.blocks.toList.zipIdx
      { next := maxVReg f + 1, fired := {}, stats := false } with
  | error e =>
      rw [hb0] at h1
      rw [h1]
  | ok p =>
      obtain ⟨sel, st⟩ := p
      rw [hb0] at h1
      obtain ⟨_, hfired, hb2⟩ := h1
      rw [hb2]
      dsimp only
      cases (sel.map Prod.fst).zipIdx.find? (fun x => !x.1.avoids (sel.flatMap Prod.snd)) with
      | some q => rfl
      | none => simp only [hfired]

private theorem selectFuncs_step (f : Lir.Func) (fn : FunId) (rest : List (Lir.Func × FunId))
    (fired : Std.TreeMap String Nat compare) :
    (selectFuncs false ((f, fn) :: rest)).run fired =
      match (selectFunc false fn f).run fired with
      | .error e => .error e
      | .ok (xf, fired1) =>
          match (selectFuncs false rest).run fired1 with
          | .error e => .error e
          | .ok (xfs, fired2) => .ok (xf :: xfs, fired2) := by
  dsimp only [selectFuncs, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  cases hf : selectFunc false fn f fired with
  | error e => rfl
  | ok p =>
      dsimp only
      cases hr : selectFuncs false rest p.2 <;> rfl

end SelectPurity

/-! ## Section 2: `Xv.Validate` environment congruence & `fn`-irrelevance -/

section ValidateCongr

open IxCC.Xv.Validate

private theorem allocatableIn_congr {e₁ e₂ : Xv.Xl.Env} (hrbp : e₁.allowRbp = e₂.allowRbp)
    (r : X86.GPR) : allocatableIn e₁ r = allocatableIn e₂ r := by
  simp only [allocatableIn, hrbp]

private theorem locCode_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (l : Xv.Loc) : locCode c₁ l = locCode c₂ l := by
  cases l <;> simp only [locCode, allocatableIn_congr hrbp, hslots, hstack]

private theorem editLocCode_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (l : Xv.Loc) : editLocCode c₁ l = editLocCode c₂ l := by
  cases l <;> simp only [editLocCode, locCode_congr hrbp hslots hstack]

private theorem operandCode_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (ps : Pairs) (row : Bool) :
    operandCode c₁ ps row = operandCode c₂ ps row := by
  unfold operandCode
  have hmap : (ps.map fun (_, l) => locCode c₁ l) = (ps.map fun (_, l) => locCode c₂ l) := by
    congr 1; funext p; exact locCode_congr hrbp hslots hstack p.2
  rw [hmap]

private theorem stepOperandsT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (a : Tracked) (ops : List (Lir.Operand VReg)) (ls : List Xv.Loc) (clobberFlags : Bool) :
    stepOperandsT c₁ a ops ls clobberFlags = stepOperandsT c₂ a ops ls clobberFlags := by
  unfold stepOperandsT
  dsimp only
  rw [operandCode_congr hrbp hslots hstack]

private theorem stepEditT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (a : Tracked) (e : Xv.Alloc.Edit) :
    stepEditT c₁ a e = stepEditT c₂ a e := by
  cases e with | move dst src =>
  simp only [stepEditT, editLocCode_congr hrbp hslots hstack]

private theorem stepEditsT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams) :
    ∀ (a : Tracked) (es : List Xv.Alloc.Edit),
      stepEditsT c₁ a es = stepEditsT c₂ a es
  | _, [] => rfl
  | a, e :: es => by
      simp only [stepEditsT, stepEditT_congr hrbp hslots hstack]
      cases stepEditT c₂ a e with
      | error _ => rfl
      | ok a' => exact stepEditsT_congr hrbp hslots hstack a' es

private theorem stepTermT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (a : Tracked) (t : Xv.Term VReg) (ls : List Xv.Loc) :
    stepTermT c₁ a t ls = stepTermT c₂ a t ls := by
  cases t <;> simp only [stepTermT, stepOperandsT_congr hrbp hslots hstack]

private theorem stepInstT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (a : Tracked) (inst : Xv.Inst VReg) (ls : List Xv.Loc)
    (hclob : ∀ g args rets, inst = .call g args rets → c₁.env.clobbers g = c₂.env.clobbers g) :
    stepInstT c₁ a inst ls = stepInstT c₂ a inst ls := by
  cases inst with
  | call g args rets =>
      have hg := hclob g args rets rfl
      simp only [stepInstT, hg]
  | move _ _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | zero _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | vec16 _ _ _ _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | vec _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | op _ _ _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | fused _ _ _ _ _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]
  | chain _ => simp only [stepInstT, stepOperandsT_congr hrbp hslots hstack]

private theorem walkBodyT_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams) :
    ∀ (a : Tracked) (body : List (Xv.Inst VReg)) (locs : List (List Xv.Loc))
      (es : List (Nat × Xv.Alloc.Edit)) (i : Nat),
      (∀ inst ∈ body, ∀ g args rets, inst = .call g args rets → c₁.env.clobbers g = c₂.env.clobbers g) →
      walkBodyT c₁ a body locs es i = walkBodyT c₂ a body locs es i
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _ => rfl
  | a, inst :: insts, ls :: lss, es, i, hclob => by
      simp only [walkBodyT, stepEditsT_congr hrbp hslots hstack]
      have hi : stepInstT c₁ (a) inst ls = stepInstT c₂ (a) inst ls :=
        stepInstT_congr hrbp hslots hstack _ inst ls (hclob inst (List.mem_cons_self))
      cases stepEditsT c₂ a (Xv.Alloc.takeAt i es).1 with
      | error _ => rfl
      | ok a1 =>
          simp only [bind, Except.bind, Except.mapError]
          have hi1 := stepInstT_congr hrbp hslots hstack a1 inst ls (hclob inst List.mem_cons_self)
          rw [hi1]
          cases stepInstT c₂ a1 inst ls with
          | error _ => rfl
          | ok a2 =>
              exact walkBodyT_congr hrbp hslots hstack a2 insts lss (Xv.Alloc.takeAt i es).2 (i + 1)
                fun inst' hmem => hclob inst' (List.mem_cons_of_mem _ hmem)

private theorem checkBlock_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (info : BlockInfo) (b : Xv.Block VReg) (o : Xv.Alloc.BlockOut)
    (hclob : ∀ inst ∈ b.body.toList, ∀ g args rets, inst = .call g args rets →
      c₁.env.clobbers g = c₂.env.clobbers g) :
    checkBlock c₁ info b o = checkBlock c₂ info b o := by
  unfold checkBlock
  dsimp only
  rw [walkBodyT_congr hrbp hslots hstack _ _ _ _ _ hclob]
  simp only [stepEditsT_congr hrbp hslots hstack, stepTermT_congr hrbp hslots hstack]

private theorem checkBlocks_congr {c₁ c₂ : Ctx}
    (hrbp : c₁.env.allowRbp = c₂.env.allowRbp)
    (hslots : c₁.numSlots = c₂.numSlots)
    (hstack : c₁.stackParams = c₂.stackParams)
    (fi : Nat) (info : BlockInfo) :
    ∀ (bs : List (Xv.Block VReg)) (os : List Xv.Alloc.BlockOut) (l : Nat),
      (∀ b ∈ bs, ∀ inst ∈ b.body.toList, ∀ g args rets, inst = .call g args rets →
        c₁.env.clobbers g = c₂.env.clobbers g) →
      checkBlocks c₁ fi info bs os l = checkBlocks c₂ fi info bs os l
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | b :: bs, o :: os, l, hclob => by
      simp only [checkBlocks]
      rw [checkBlock_congr hrbp hslots hstack info b o (hclob b List.mem_cons_self)]
      cases checkBlock c₂ info b o with
      | error _ => rfl
      | ok u =>
          cases u
          exact checkBlocks_congr hrbp hslots hstack fi info bs os (l + 1)
            fun b' hb => hclob b' (List.mem_cons_of_mem _ hb)

/-- `Xv.Validate.func` depends on `env` only through `env.allowRbp` and
`env.clobbers g` for callees `g ∈ xvCallCallees f`. -/
theorem validateFunc_env_congr {env₁ env₂ : Xv.Xl.Env} {fi : Nat} {f : Xv.Func VReg}
    {o : Xv.Alloc.Output}
    (hrbp : env₁.allowRbp = env₂.allowRbp)
    (hclob : ∀ g ∈ xvCallCallees f, env₁.clobbers g = env₂.clobbers g) :
    Xv.Validate.func env₁ fi f o = Xv.Validate.func env₂ fi f o := by
  unfold Xv.Validate.func
  have hclob' : ∀ b ∈ f.blocks.toList, ∀ inst ∈ b.body.toList, ∀ g args rets,
      inst = .call g args rets → env₁.clobbers g = env₂.clobbers g := by
    intro b hb inst hinst g args rets heq
    apply hclob g
    unfold xvCallCallees
    rw [List.mem_flatMap]
    refine ⟨b, hb, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨inst, hinst, by rw [heq]⟩
  have hcb := checkBlocks_congr (c₁ := { env := env₁, numSlots := o.numSlots, stackParams := f.params.length - Xv.Xl.nArgRegs })
    (c₂ := { env := env₂, numSlots := o.numSlots, stackParams := f.params.length - Xv.Xl.nArgRegs })
    hrbp rfl rfl fi (blockInfo f.blocks.toList o.blocks) f.blocks.toList o.blocks 0 hclob'
  simp only [hcb]

private theorem checkBlocks_fn_irrel (c : Ctx) (fi : Nat) (info : BlockInfo) :
    ∀ (bs : List (Xv.Block VReg)) (os : List Xv.Alloc.BlockOut) (l : Nat),
      checkBlocks c fi info bs os l =
        (checkBlocks c 0 info bs os l).mapError fun e => { e with fn := fi }
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, o :: os, l => by
      simp only [checkBlocks]
      cases checkBlock c info b o with
      | error _ => rfl
      | ok u =>
          cases u
          exact checkBlocks_fn_irrel c fi info bs os (l + 1)

/-- `Xv.Validate.func` depends on `fi` only to populate `Err.fn`. -/
theorem validateFunc_fn_irrel (env : Xv.Xl.Env) (fi : Nat) (f : Xv.Func VReg) (o : Xv.Alloc.Output) :
    Xv.Validate.func env fi f o =
      (Xv.Validate.func env 0 f o).mapError fun e => { e with fn := fi } := by
  unfold Xv.Validate.func
  by_cases h1 : sizeOk f o
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (f.blocks.toList.length == o.blocks.length)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : nodup f.params
      · simp only [h3, ↓reduceIte]
        cases ho : o.blocks with
        | nil => rfl
        | cons o0 os =>
            by_cases h4 : (AState.ofList o0.cert).le (entryState f.params)
            · simp only [h4, ↓reduceIte]
              rw [← ho]
              exact checkBlocks_fn_irrel _ fi _ _ _ 0
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl

end ValidateCongr

/-! ## Section 3: Pure Cache Coherence (`FuncMemo.Valid`) & Unit Equivalence -/

section CacheCoherence

/-- Cache coherence invariant: every `(k, v)` entry stored in any bucket of `m`
satisfies `v = evalFuncKey k`. -/
def FuncMemo.Valid (m : FuncMemo) : Prop :=
  ∀ (fp : Nat) (entries : List (FuncKey × FuncUnitResult)) (k : FuncKey) (v : FuncUnitResult),
    m.buckets.get? fp = some entries → (k, v) ∈ entries → v = evalFuncKey k

theorem FuncMemo.empty_valid : FuncMemo.empty.Valid := by
  intro fp entries k v hget _
  have hnone : FuncMemo.empty.buckets.get? fp = none := rfl
  rw [hnone] at hget
  cases hget

theorem FuncMemo.resetStats_valid {m : FuncMemo} (hm : m.Valid) : m.resetStats.Valid := hm

theorem FuncMemo.lookup_eq_eval {m : FuncMemo} (hm : m.Valid) {k : FuncKey} {v : FuncUnitResult}
    (h : m.lookup k = some v) : v = evalFuncKey k := by
  unfold FuncMemo.lookup at h
  cases hg : m.buckets.get? k.fingerprint.toNat with
  | none => rw [hg] at h; cases h
  | some entries =>
      rw [hg] at h
      dsimp only at h
      cases hf : entries.find? (fun p => decide (p.1 = k)) with
      | none => rw [hf] at h; cases h
      | some p =>
          obtain ⟨pk, pv⟩ := p
          rw [hf] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have hmem : (pk, pv) ∈ entries := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          have hkeq : pk = k := of_decide_eq_true hpred
          subst h; subst hkeq
          exact hm _ entries _ _ hg hmem

theorem FuncMemo.insert_valid {m : FuncMemo} (hm : m.Valid) (k : FuncKey) :
    (m.insert k (evalFuncKey k)).Valid := by
  intro fp entries k' v hget hmem
  unfold FuncMemo.insert at hget
  dsimp only at hget
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hget
  split at hget
  · simp only [Option.some.injEq] at hget
    rw [← hget] at hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; rfl
    · have hmemPrev : (k', v) ∈ (m.buckets.get? k.fingerprint.toNat).getD [] :=
        (List.mem_filter.mp htail).1
      cases hprev : m.buckets.get? k.fingerprint.toNat with
      | none =>
          rw [hprev] at hmemPrev
          cases hmemPrev
      | some prev =>
          rw [hprev] at hmemPrev
          exact hm _ prev k' v hprev hmemPrev
  · rw [← Std.TreeMap.get?_eq_getElem?] at hget
    exact hm fp entries k' v hget hmem

private theorem reconcileEnv_evalFuncKey_aux (env : Xv.Xl.Env) (k : FuncKey)
    (hrbp : k.localEnv.allowRbp = env.allowRbp) :
    reconcileEnv env k (evalFuncKey k) = evalFuncCore env k.func k.alloc k.frame := by
  unfold evalFuncKey evalFuncCore
  cases hs : selectOne0 k.func with
  | error e => rfl
  | ok xv =>
      cases ho : k.alloc with
      | none => rfl
      | some o =>
          dsimp only
          by_cases hagree : clobbersAgreeXv env k xv = true
          · have hclob : ∀ g ∈ xvCallCallees xv, k.localEnv.clobbers g = env.clobbers g := by
              intro g hg
              have := List.all_eq_true.mp hagree g hg
              exact beq_iff_eq.mp this
            have hv := validateFunc_env_congr (fi := 0) (f := xv) (o := o) hrbp hclob
            rw [hv]
            cases Xv.Validate.func env 0 xv o with
            | error e => simp only [reconcileEnv, hagree, ↓reduceIte]
            | ok u =>
                cases u
                cases Xv.Alloc.apply xv o with
                | error msg => simp only [reconcileEnv, hagree, ↓reduceIte]
                | ok xl => simp only [reconcileEnv, hagree, ↓reduceIte]
          · cases Xv.Validate.func k.localEnv 0 xv o with
            | error e =>
                simp only [reconcileEnv, hagree, Bool.false_eq_true, ↓reduceIte, evalFuncCore, hs, ho]
            | ok u =>
                cases u
                cases ha : Xv.Alloc.apply xv o with
                | error msg =>
                    simp only [reconcileEnv, hagree, Bool.false_eq_true, ↓reduceIte, evalFuncCore, hs, ho, ha]
                | ok xl =>
                    simp only [reconcileEnv, hagree, Bool.false_eq_true, ↓reduceIte, evalFuncCore, hs, ho, ha]

/-- Reconciling `evalFuncKey (FuncKey.of env f o? fl?)` with `env` yields
`evalFuncCore env f o? fl?` unconditionally. -/
theorem reconcileEnv_evalFuncKey (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    reconcileEnv env (FuncKey.of env f o? fl?) (evalFuncKey (FuncKey.of env f o? fl?)) =
      evalFuncCore env f o? fl? :=
  reconcileEnv_evalFuncKey_aux env (FuncKey.of env f o? fl?) rfl

theorem checkFuncUnit_eq_evalFuncCore (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    checkFuncUnit env f o? fl? = evalFuncCore env f o? fl? :=
  reconcileEnv_evalFuncKey env f o? fl?

theorem checkFuncUnitMemo_eq {memo : FuncMemo} (hm : memo.Valid) (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    (checkFuncUnitMemo memo env f o? fl?).1 = checkFuncUnit env f o? fl? ∧
    (checkFuncUnitMemo memo env f o? fl?).2.Valid := by
  unfold checkFuncUnitMemo checkFuncUnit
  dsimp only
  cases hl : memo.lookup (FuncKey.of env f o? fl?) with
  | some cached =>
      have heq : cached = evalFuncKey (FuncKey.of env f o? fl?) := FuncMemo.lookup_eq_eval hm hl
      subst heq
      exact ⟨rfl, hm⟩
  | none =>
      exact ⟨rfl, FuncMemo.insert_valid hm (FuncKey.of env f o? fl?)⟩

theorem checkAllUnitsMemo_eq {memo : FuncMemo} (hm : memo.Valid) (env : Xv.Xl.Env) :
    ∀ inputs : List (Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout),
      (checkAllUnitsMemo memo env inputs).1 = checkAllUnits env inputs ∧
      (checkAllUnitsMemo memo env inputs).2.Valid
  | [] => ⟨rfl, hm⟩
  | (f, o?, fl?) :: rest => by
      unfold checkAllUnitsMemo
      have h1 := checkFuncUnitMemo_eq hm env f o? fl?
      cases hp1 : checkFuncUnitMemo memo env f o? fl? with
      | mk r memo1 =>
          rw [hp1] at h1
          dsimp only at h1 ⊢
          have h2 := checkAllUnitsMemo_eq h1.2 env rest
          cases hp2 : checkAllUnitsMemo memo1 env rest with
          | mk rs memo2 =>
              rw [hp2] at h2
              dsimp only at h2 ⊢
              exact ⟨by rw [h1.1, h2.1]; rfl, h2.2⟩

end CacheCoherence

/-! ## Section 4: Stage-by-Stage Back-Half Equivalence (`backHalfSplit_eq`) -/

section StageEquiv

private theorem zipFuncInputs_cons (f : Lir.Func) (fs : List Lir.Func)
    (os : List Xv.Alloc.Output) (fls : List Xv.Stacking.FrameLayout) :
    zipFuncInputs (f :: fs) os fls =
      (f, os.head?, fls.head?) :: zipFuncInputs fs os.tail fls.tail := by
  cases os <;> cases fls <;> rfl

private theorem extractSelect_evalFuncCore_ok (env : Xv.Xl.Env) (f : Lir.Func) (xv : Xv.Func VReg)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout)
    (rest : List FuncUnitResult) (i : Nat) (hs : selectOne0 f = .ok xv) :
    extractSelect (evalFuncCore env f o? fl? :: rest) i =
      (xv :: ·) <$> extractSelect rest (i + 1) := by
  unfold evalFuncCore
  rw [hs]
  dsimp only
  cases o? with
  | none => rfl
  | some o =>
      dsimp only
      cases Xv.Validate.func env 0 xv o with
      | error _ => rfl
      | ok u =>
          cases u
          dsimp only
          cases Xv.Alloc.apply xv o with
          | error _ => rfl
          | ok xl => rfl

private theorem checkAllUnits_cons (env : Xv.Xl.Env)
    (x : Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout)
    (xs : List (Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout)) :
    checkAllUnits env (x :: xs) =
      evalFuncCore env x.1 x.2.1 x.2.2 :: checkAllUnits env xs := by
  unfold checkAllUnits
  rw [List.map_cons]
  dsimp only
  rw [checkFuncUnit_eq_evalFuncCore]

/-- Phase 1 (Select): `extractSelect` over `checkAllUnits` matches `Xv.Select.selectFuncs false`
followed by `Vec16.optFunc` identically (including exact error indices). -/
private theorem extractSelect_eq_selectFuncs (env : Xv.Xl.Env) :
    ∀ (fs : List Lir.Func) (os : List Xv.Alloc.Output) (fls : List Xv.Stacking.FrameLayout) (i : Nat),
      extractSelect (checkAllUnits env (zipFuncInputs fs os fls)) i =
        ((Xv.Select.selectFuncs false (fs.zipIdx i)).run {}).map
          (fun p => p.1.map Xv.Select.Vec16.optFunc)
  | [], _, _, _ => rfl
  | f :: rest, os, fls, i => by
      rw [zipFuncInputs_cons, checkAllUnits_cons, List.zipIdx_cons]
      rw [selectFuncs_step, selectFunc_false_empty]
      cases hs0 : (Xv.Select.selectFunc false 0 f).run {} with
      | error e =>
          have hs : selectOne0 f = .error e := by unfold selectOne0; rw [hs0]
          unfold evalFuncCore; rw [hs]; rfl
      | ok p =>
          obtain ⟨xf, _⟩ := p
          have hs : selectOne0 f = .ok (Xv.Select.Vec16.optFunc xf) := by unfold selectOne0; rw [hs0]
          rw [extractSelect_evalFuncCore_ok env f (Xv.Select.Vec16.optFunc xf) os.head? fls.head? _ i hs]
          rw [extractSelect_eq_selectFuncs env rest os.tail fls.tail (i + 1)]
          dsimp only [Functor.map, Except.map]
          cases (Xv.Select.selectFuncs false (rest.zipIdx (i + 1))).run {} with
          | error _ => rfl
          | ok q => rfl

private theorem extractSelect_eq_select (env : Xv.Xl.Env) (lir : Lir.Program)
    (alloc : List Xv.Alloc.Output) (frames : List Xv.Stacking.FrameLayout) :
    (extractSelect (checkAllUnits env (zipFuncInputs lir.funcs.toList alloc frames)) 0).map
      (fun xvs => ({ funcs := xvs.toArray, main := lir.main } : Xv.VProgram)) =
    Xv.Select.select lir := by
  rw [extractSelect_eq_selectFuncs env lir.funcs.toList alloc frames 0]
  unfold Xv.Select.select
  cases h : (Xv.Select.selectFuncs false lir.funcs.toList.zipIdx).run {} with
  | error e => rfl
  | ok p =>
      simp only [Except.map, bind, Except.bind, pure, Except.pure, Xv.Select.Vec16.optProgram]

/-- Phase 2 (Validate): given successful selection, `checkValidateUnits` matches
`Xv.Validate.program.go` identically. -/
private theorem checkValidateUnits_eq_go (env : Xv.Xl.Env) :
    ∀ (fs : List Lir.Func) (xvs : List (Xv.Func VReg))
      (os : List Xv.Alloc.Output) (fls : List Xv.Stacking.FrameLayout) (i : Nat),
      extractSelect (checkAllUnits env (zipFuncInputs fs os fls)) i = .ok xvs →
      checkValidateUnits (checkAllUnits env (zipFuncInputs fs os fls)) (i + os.length) i =
        Xv.Validate.program.go env xvs os i
  | [], xvs, os, fls, i, hsel => by
      simp only [zipFuncInputs, checkAllUnits, List.map_nil, extractSelect, Except.ok.injEq] at hsel
      subst hsel
      cases os with
      | nil =>
          simp only [zipFuncInputs, checkAllUnits, List.map_nil, checkValidateUnits, List.length_nil,
            Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, Xv.Validate.program.go, pure, Except.pure]
      | cons o os' =>
          have hgt : i + (o :: os').length > i := by simp only [List.length_cons]; omega
          simp only [zipFuncInputs, checkAllUnits, List.map_nil, checkValidateUnits, hgt, ↓reduceIte]
          rfl
  | f :: rest, xvs, os, fls, i, hsel => by
      rw [zipFuncInputs_cons, checkAllUnits_cons] at hsel ⊢
      cases hs : selectOne0 f with
      | error e =>
          unfold evalFuncCore at hsel
          rw [hs] at hsel
          simp only [extractSelect] at hsel
          cases hsel
      | ok xv =>
          rw [extractSelect_evalFuncCore_ok env f xv os.head? fls.head? _ i hs] at hsel
          simp only [Functor.map, Except.map] at hsel
          cases hrest : extractSelect (checkAllUnits env (zipFuncInputs rest os.tail fls.tail)) (i + 1) with
          | error _ => rw [hrest] at hsel; cases hsel
          | ok xvs' =>
              rw [hrest] at hsel
              simp only [Except.ok.injEq] at hsel
              subst hsel
              unfold evalFuncCore
              rw [hs]
              cases os with
              | nil => rfl
              | cons o os' =>
                  have hlen : i + (o :: os').length = (i + 1) + os'.length := by
                    simp only [List.length_cons]; omega
                  simp only [List.head?_cons, List.tail_cons, Xv.Validate.program.go, bind, Except.bind]
                  rw [validateFunc_fn_irrel env i xv o]
                  cases hv : Xv.Validate.func env 0 xv o with
                  | error e => rfl
                  | ok u =>
                      cases u
                      have hih := checkValidateUnits_eq_go env rest xvs' os' fls.tail (i + 1) hrest
                      rw [hlen]
                      cases Xv.Alloc.apply xv o with
                      | error msg => exact hih
                      | ok xl => exact hih

/-- Structural invariant linking `CheckedFuncUnit`s returned by `extractApply`
to their `Xv.Stacking.FrameLayout` list. -/
private def UnitsOk : List CheckedFuncUnit → List Xv.Stacking.FrameLayout → Prop
  | [], _ => True
  | u :: us, fls =>
      u.facts = u.xl.facts ∧
      u.usesRbp = Xv.Stacking.usesRbp u.xl ∧
      u.frameOk = fls.head?.map (·.check u.facts) ∧
      UnitsOk us fls.tail

/-- Phase 3 (Apply): given successful selection and validation, `extractApply`
matches `Xv.Alloc.applyProgram.go` identically and establishes `UnitsOk`. -/
private theorem extractApply_eq_go (env : Xv.Xl.Env) :
    ∀ (fs : List Lir.Func) (xvs : List (Xv.Func VReg))
      (os : List Xv.Alloc.Output) (fls : List Xv.Stacking.FrameLayout) (i : Nat),
      extractSelect (checkAllUnits env (zipFuncInputs fs os fls)) i = .ok xvs →
      checkValidateUnits (checkAllUnits env (zipFuncInputs fs os fls)) (i + os.length) i = .ok () →
      match extractApply (checkAllUnits env (zipFuncInputs fs os fls)) i with
      | .error msg => Xv.Alloc.applyProgram.go xvs os i = .error msg
      | .ok us => Xv.Alloc.applyProgram.go xvs os i = .ok (us.map (·.xl)) ∧ UnitsOk us fls
  | [], xvs, os, fls, i, hsel, hval => by
      simp only [zipFuncInputs, checkAllUnits, List.map_nil, extractSelect, Except.ok.injEq] at hsel
      subst hsel
      cases os with
      | nil => exact ⟨rfl, trivial⟩
      | cons o os' =>
          have hgt : i + (o :: os').length > i := by simp only [List.length_cons]; omega
          simp only [zipFuncInputs, checkAllUnits, List.map_nil, checkValidateUnits, hgt, ↓reduceIte] at hval
          cases hval
  | f :: rest, xvs, os, fls, i, hsel, hval => by
      rw [zipFuncInputs_cons, checkAllUnits_cons] at hsel hval ⊢
      cases hs : selectOne0 f with
      | error e =>
          unfold evalFuncCore at hsel
          rw [hs] at hsel; simp only [extractSelect] at hsel; cases hsel
      | ok xv =>
          rw [extractSelect_evalFuncCore_ok env f xv os.head? fls.head? _ i hs] at hsel
          simp only [Functor.map, Except.map] at hsel
          cases hrest : extractSelect (checkAllUnits env (zipFuncInputs rest os.tail fls.tail)) (i + 1) with
          | error _ => rw [hrest] at hsel; cases hsel
          | ok xvs' =>
              rw [hrest] at hsel
              simp only [Except.ok.injEq] at hsel
              subst hsel
              unfold evalFuncCore at hval ⊢
              rw [hs] at hval ⊢
              cases os with
              | nil =>
                  simp only [List.head?_nil, checkValidateUnits] at hval
                  cases hval
              | cons o os' =>
                  simp only [List.head?_cons, List.tail_cons] at hval hrest ⊢
                  cases hv : Xv.Validate.func env 0 xv o with
                  | error e =>
                      rw [hv] at hval
                      simp only [checkValidateUnits] at hval
                      cases hval
                  | ok u =>
                      cases u
                      rw [hv] at hval
                      have hlen : i + (o :: os').length = (i + 1) + os'.length := by
                        simp only [List.length_cons]; omega
                      cases ha : Xv.Alloc.apply xv o with
                      | error msg =>
                          simp only [extractApply, Xv.Alloc.applyProgram.go, ha, bind, Except.bind]
                          rfl
                      | ok xl =>
                          rw [ha] at hval
                          simp only [checkValidateUnits, hlen] at hval
                          have hih := extractApply_eq_go env rest xvs' os' fls.tail (i + 1) hrest hval
                          simp only [extractApply, Functor.map, Except.map, Xv.Alloc.applyProgram.go, ha,
                            bind, Except.bind, pure, Except.pure]
                          cases hap : extractApply (checkAllUnits env (zipFuncInputs rest os' fls.tail)) (i + 1) with
                          | error msg =>
                              rw [hap] at hih
                              rw [hih]
                          | ok us =>
                              rw [hap] at hih
                              obtain ⟨hgo, hok⟩ := hih
                              rw [hgo]
                              exact ⟨rfl, rfl, rfl, rfl, hok⟩

private theorem withLayouts_from_units :
    ∀ (us : List CheckedFuncUnit) (ls : List Xv.Stacking.FrameLayout) (i : Nat),
      UnitsOk us ls →
      ((us.zipIdx i).zip ls).map (fun ((u, fn), l) => (u.xl, fn, l, u.facts)) =
        (((us.map (·.xl)).zipIdx i).zip ls).map (fun ((f, fn), l) => (f, fn, l, f.facts))
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp only [List.zip_nil_right, List.map_nil]
  | u :: us, l :: ls, i, ⟨hfacts, _, _, hrest⟩ => by
      simp only [List.zipIdx_cons, List.map_cons, List.zip_cons_cons, hfacts]
      congr 1
      exact withLayouts_from_units us ls (i + 1) hrest

private theorem find_frameOk_eq :
    ∀ (us : List CheckedFuncUnit) (ls : List Xv.Stacking.FrameLayout) (i : Nat),
      ls.length = us.length →
      UnitsOk us ls →
      ((us.zipIdx i).find? (fun (u, _) => u.frameOk == some false)).map Prod.snd =
        ((((us.zipIdx i).zip ls).map fun ((u, fn), l) => (u.xl, fn, l, u.facts)).find?
          (fun (_, _, l, a) => !l.check a)).map (fun (_, fn, _, _) => fn)
  | [], [], _, _, _ => rfl
  | u :: us, l :: ls, i, hlen, ⟨_, _, hframe, hrest⟩ => by
      have hlen' : ls.length = us.length := Nat.succ.inj hlen
      simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.find?_cons,
        hframe, List.head?_cons, Option.map_some]
      cases hc : l.check u.facts with
      | false => rfl
      | true =>
          exact find_frameOk_eq us ls (i + 1) hlen' hrest

private theorem find_usesRbp_eq :
    ∀ (us : List CheckedFuncUnit) (ls : List Xv.Stacking.FrameLayout) (i : Nat),
      ls.length = us.length →
      UnitsOk us ls →
      ((us.zipIdx i).find? (fun (u, _) => u.usesRbp)).map Prod.snd =
        ((((us.zipIdx i).zip ls).map fun ((u, fn), l) => (u.xl, fn, l, u.facts)).find?
          (fun (f, _, _, _) => Xv.Stacking.usesRbp f)).map (fun (_, fn, _, _) => fn)
  | [], [], _, _, _ => rfl
  | u :: us, l :: ls, i, hlen, ⟨_, hrbp, _, hrest⟩ => by
      have hlen' : ls.length = us.length := Nat.succ.inj hlen
      simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.find?_cons, hrbp]
      cases Xv.Stacking.usesRbp u.xl with
      | true => rfl
      | false =>
          exact find_usesRbp_eq us ls (i + 1) hlen' hrest

/-- Phase 4 (Stacking): `stackingFromUnits` matches `Xv.Stacking.run` identically
whenever `UnitsOk` holds and `xl.funcs.toList = us.map (·.xl)`. -/
private theorem stackingFromUnits_eq_run (xl : Xv.LProgram) (us : List CheckedFuncUnit)
    (layouts : List Xv.Stacking.FrameLayout) (reps : FunId → Option (List Xv.Stacking.ArgRep))
    (env : Xv.Xl.Env) (hxl : xl.funcs.toList = us.map (·.xl)) (hok : UnitsOk us layouts) :
    stackingFromUnits xl us layouts reps env = Xv.Stacking.run xl layouts reps env := by
  unfold stackingFromUnits Xv.Stacking.run
  dsimp only
  have hlenEq : (xl.funcs.toList.zipIdx).length = us.length := by
    simp only [List.length_zipIdx, hxl, List.length_map]
  rw [hlenEq]
  by_cases hlen : (layouts.length == us.length) = true
  · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    have hlenNat : layouts.length = us.length := beq_iff_eq.mp hlen
    have hwl : ((us.zipIdx.zip layouts).map fun ((u, fn), l) => (u.xl, fn, l, u.facts)) =
        Xv.Stacking.withLayouts xl layouts := by
      unfold Xv.Stacking.withLayouts
      rw [hxl]
      exact withLayouts_from_units us layouts 0 hok
    have hfr := find_frameOk_eq us layouts 0 hlenNat hok
    have hrbp := find_usesRbp_eq us layouts 0 hlenNat hok
    rw [hwl] at hfr hrbp
    rw [hwl]
    cases h1 : us.zipIdx.find? (fun (u, _) => u.frameOk == some false) <;>
    cases h2 : (Xv.Stacking.withLayouts xl layouts).find? (fun (_, _, l, a) => !l.check a)
    · dsimp only
      cases (Xv.Stacking.withLayouts xl layouts).find?
          (fun (f, fn, l, a) => !(Xv.Stacking.extraChanges xl env f fn l a).isEmpty) with
      | some _ => rfl
      | none =>
          dsimp only
          cases (Xv.Stacking.withLayouts xl layouts).find?
              (fun (f, _, _, _) => !Xv.Stacking.aritiesOk xl f) with
          | some _ => rfl
          | none =>
              dsimp only [Xv.Stacking.checkRbp]
              cases env.allowRbp with
              | true => rfl
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  cases hr1 : us.zipIdx.find? (fun (u, _) => u.usesRbp) <;>
                  cases hr2 : (Xv.Stacking.withLayouts xl layouts).find? (fun (f, _, _, _) => Xv.Stacking.usesRbp f)
                  · rfl
                  · rw [hr1, hr2] at hrbp; cases hrbp
                  · rw [hr1, hr2] at hrbp; cases hrbp
                  · rename_i p1 p2
                    obtain ⟨u1, fn1⟩ := p1
                    obtain ⟨f2, fn2, l2, a2⟩ := p2
                    rw [hr1, hr2] at hrbp
                    simp only [Option.map_some, Option.some.injEq] at hrbp
                    rw [hrbp]; rfl
    · rw [h1, h2] at hfr; cases hfr
    · rw [h1, h2] at hfr; cases hfr
    · rename_i p1 p2
      obtain ⟨u1, fn1⟩ := p1
      obtain ⟨f2, fn2, l2, a2⟩ := p2
      rw [h1, h2] at hfr
      simp only [Option.map_some, Option.some.injEq] at hfr
      rw [hfr]; rfl
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **Core split back-half equality**: `backHalfSplit` agrees identically with the
monolithic `Select → Validate → Alloc.applyProgram → Backend.lay` pipeline for
any `bcfg` whose `layouts = some frames`, `order = some order`, `reps = reps`,
and `env = env`. -/
theorem backHalfSplit_eq (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (prov : X86.ELF.Provenance) (onBackendErr : Backend.Error → Err) :
    backHalfSplit lir alloc frames order reps env onBackendErr =
      (do
        let xv ← (Xv.Select.select lir).mapError Err.ofSelect
        (Xv.Validate.program env xv alloc).mapError Err.ofValidate
        let xl ← (Xv.Alloc.applyProgram xv alloc).mapError fun msg =>
          { stage := .alloc, code := "alloc.apply", message := msg }
        let (stacked, program, exports) ←
          (Backend.lay xl { layouts := some frames, order := some order, reps, provenance := prov, env }).mapError
            onBackendErr
        pure (xv, xl, stacked, program, exports)) := by
  unfold backHalfSplit combineBackHalf
  dsimp only
  have hselEq := extractSelect_eq_select env lir alloc frames
  cases hsel : extractSelect (checkAllUnits env (zipFuncInputs lir.funcs.toList alloc frames)) 0 with
  | error e =>
      have hs : Xv.Select.select lir = .error e := by
        rw [← hselEq, hsel]; rfl
      simp only [hs, Except.mapError, bind, Except.bind]
  | ok xvs =>
      let xv : Xv.VProgram := { funcs := xvs.toArray, main := lir.main }
      have hs : Xv.Select.select lir = .ok xv := by
        rw [← hselEq, hsel]; rfl
      simp only [hs, Except.mapError, bind, Except.bind]
      have hvalEq : checkValidateUnits (checkAllUnits env (zipFuncInputs lir.funcs.toList alloc frames)) alloc.length 0 =
          Xv.Validate.program env xv alloc := by
        have h := checkValidateUnits_eq_go env lir.funcs.toList xvs alloc frames 0 hsel
        simpa only [Nat.zero_add, Xv.Validate.program, xv, List.toList_toArray] using h
      rw [hvalEq]
      cases hval : Xv.Validate.program env xv alloc with
      | error e => rfl
      | ok u =>
          cases u
          have hvalUnits : checkValidateUnits (checkAllUnits env (zipFuncInputs lir.funcs.toList alloc frames)) (0 + alloc.length) 0 = .ok () := by
            rw [Nat.zero_add, hvalEq, hval]
          have hapEq := extractApply_eq_go env lir.funcs.toList xvs alloc frames 0 hsel hvalUnits
          unfold Xv.Alloc.applyProgram
          simp only [xv]
          cases hap : extractApply (checkAllUnits env (zipFuncInputs lir.funcs.toList alloc frames)) 0 with
          | error msg =>
              rw [hap] at hapEq
              simp only [hapEq, bind, Except.bind]
          | ok us =>
              rw [hap] at hapEq
              obtain ⟨hgo, hok⟩ := hapEq
              simp only [hgo, bind, Except.bind, pure, Except.pure]
              let xl : Xv.LProgram := { funcs := (us.map (·.xl)).toArray, main := lir.main }
              have hstk := stackingFromUnits_eq_run xl us frames reps env (by simp [xl]) hok
              unfold Backend.lay
              simp only [Option.getD_some, bind, Except.bind, Except.mapError]
              rw [hstk]
              cases Xv.Stacking.run xl frames reps env with
              | error e => rfl
              | ok stacked =>
                  dsimp only
                  cases X86.Layout.run (X86.Layout.tunnel stacked.program) stacked.shape order with
                  | error why => rfl
                  | ok lp => rfl

/-- Memoized core back-half equality + cache coherence preservation. -/
theorem backHalfSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (onBackendErr : Backend.Error → Err) :
    (backHalfSplitMemo memo lir alloc frames order reps env onBackendErr).1 =
      backHalfSplit lir alloc frames order reps env onBackendErr ∧
    (backHalfSplitMemo memo lir alloc frames order reps env onBackendErr).2.Valid := by
  unfold backHalfSplitMemo backHalfSplit
  dsimp only
  have h := checkAllUnitsMemo_eq hm env (zipFuncInputs lir.funcs.toList alloc frames)
  exact ⟨by rw [h.1], h.2⟩

end StageEquiv

/-! ## Section 5: Main Theorems (`runSplit_eq`, `runSplitMemo_eq`, `runSplit_sound`, + Opt/RC) -/

/-- Our public `Split.ofBackendClean` equals `Recheck.Run`'s private
`ofBackendClean` on every `Backend.Error` (by reduction on every constructor). -/
private theorem ofBackendClean_mapError_eq {α : Type} (m : Except Backend.Error α)
    (f : Backend.Error → Err) (hf : ∀ e, ofBackendClean e = f e) :
    m.mapError ofBackendClean = m.mapError f := by
  cases m with
  | ok _ => rfl
  | error e => simp only [Except.mapError, hf]

/-- `backTypedSplit` agrees identically with `Recheck.backTyped`. -/
theorem backTypedSplit_eq (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    backTypedSplit cfg l root c = Recheck.backTyped cfg l root c := by
  unfold backTypedSplit
  cases hi : cfg.isa
  case some => rfl
  dsimp only
  unfold Recheck.backTyped
  rw [hi, Xv.Select.selectFor_none]
  have hb := backHalfSplit_eq l.program c.alloc c.frames c.order
    (Recheck.backendConfig cfg l root c).reps (Recheck.backendConfig cfg l root c).env
    (Recheck.backendConfig cfg l root c).provenance ofBackendClean
  rw [hb]
  have hcfg : ({ layouts := some c.frames, order := some c.order,
                 reps := (Recheck.backendConfig cfg l root c).reps,
                 provenance := (Recheck.backendConfig cfg l root c).provenance,
                 env := (Recheck.backendConfig cfg l root c).env } : Backend.Config) =
      Recheck.backendConfig cfg l root c := by
    cases hbc : Recheck.backendConfig cfg l root c with
    | mk layouts order reps provenance env layoutOpts isa =>
        have hl : layouts = some c.frames := by
          have := congrArg Backend.Config.layouts hbc; simpa [Recheck.backendConfig] using this.symm
        have ho : order = some c.order := by
          have := congrArg Backend.Config.order hbc; simpa [Recheck.backendConfig] using this.symm
        have hlo : layoutOpts = { relaxShort := true, alignLoops := true } := by
          have := congrArg Backend.Config.layoutOpts hbc; simpa [Recheck.backendConfig, Rt.Lowered.config] using this.symm
        have hi : isa = none := by
          have := congrArg Backend.Config.isa hbc; simpa [Recheck.backendConfig, Rt.Lowered.config] using this.symm
        subst hl; subst ho; subst hlo; subst hi; rfl
  have henv : (Recheck.backendConfig cfg l root c).env = Recheck.replayEnv cfg c := rfl
  rw [hcfg, henv]
  cases Xv.Select.select l.program with
  | error _ => rfl
  | ok xv =>
      simp only [Except.mapError, bind, Except.bind]
      cases Xv.Validate.program (Recheck.replayEnv cfg c) xv c.alloc with
      | error _ => rfl
      | ok u =>
          cases u
          cases Xv.Alloc.applyProgram xv c.alloc with
          | error _ => rfl
          | ok xl =>
              dsimp only
              cases Backend.lay xl (Recheck.backendConfig cfg l root c) with
              | ok _ => rfl
              | error e =>
                  cases e with
                  | select _ => rfl
                  | alloc _ => rfl
                  | stacking se => cases se <;> rfl
                  | layout _ => rfl
                  | check ce => cases ce <;> rfl
                  | stream se => cases se <;> rfl
                  | elf ee => cases ee <;> rfl
                  | symbols _ => rfl

/-- `backTypedSplitMemo` agrees identically with `Recheck.backTyped` and preserves `FuncMemo.Valid`. -/
theorem backTypedSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    (backTypedSplitMemo memo cfg l root c).1 = Recheck.backTyped cfg l root c ∧
    (backTypedSplitMemo memo cfg l root c).2.Valid := by
  unfold backTypedSplitMemo
  cases hi : cfg.isa
  case some => exact ⟨rfl, hm⟩
  dsimp only
  have h := backHalfSplitMemo_eq hm l.program c.alloc c.frames c.order
    (Recheck.backendConfig cfg l root c).reps (Recheck.backendConfig cfg l root c).env ofBackendClean
  have e := backTypedSplit_eq cfg l root c
  unfold backTypedSplit at e
  rw [hi] at e
  exact ⟨h.1.trans e, h.2⟩

/-- `runTypedSplit` agrees identically with `Recheck.runTyped`. -/
theorem runTypedSplit_eq (cfg : Config) (P : Src.Program) (c : Cert) :
    runTypedSplit cfg P c = Recheck.runTyped cfg P c := by
  unfold runTypedSplit Recheck.runTyped
  cases Recheck.runLir cfg P c with
  | error _ => rfl
  | ok f =>
      simp only [bind, Except.bind, backTypedSplit_eq]

/-- `runTypedSplitMemo` agrees identically with `Recheck.runTyped` and preserves `FuncMemo.Valid`. -/
theorem runTypedSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (c : Cert) :
    (runTypedSplitMemo memo cfg P c).1 = Recheck.runTyped cfg P c ∧
    (runTypedSplitMemo memo cfg P c).2.Valid := by
  unfold runTypedSplitMemo Recheck.runTyped
  cases Recheck.runLir cfg P c with
  | error _ => exact ⟨rfl, hm⟩
  | ok f =>
      dsimp only [bind, Except.bind]
      have h := backTypedSplitMemo_eq hm cfg f.lowered ((f.src.roots.head?.map (·.1)).getD default) c
      cases hbm : backTypedSplitMemo memo cfg f.lowered ((f.src.roots.head?.map (·.1)).getD default) c with
      | mk res memo' =>
          rw [hbm] at h
          dsimp only at h ⊢
          rw [h.1]
          cases Recheck.backTyped cfg f.lowered ((f.src.roots.head?.map (·.1)).getD default) c with
          | error e => exact ⟨rfl, h.2⟩
          | ok val => exact ⟨rfl, h.2⟩

/-- **`runSplit_eq`**: the per-function split back-half rechecker agrees
identically with the monolithic shipped rechecker `Recheck.run` on every input
(both accepted and rejected certificates). -/
theorem runSplit_eq (cfg : Config) (P : Src.Program) (c : Cert) :
    runSplit cfg P c = Recheck.run cfg P c := by
  unfold runSplit Recheck.run
  rw [runTypedSplit_eq]
  cases Recheck.runTyped cfg P c with
  | error _ => rfl
  | ok t =>
      simp only [bind, Except.bind]
      cases Recheck.checkSymbols t.stacked.exports with
      | error _ => rfl
      | ok u =>
          cases u
          cases Backend.finish t.xl.main t.stacked t.program t.exports t.provenance with
          | ok _ => rfl
          | error e =>
              cases e with
              | select _ => rfl
              | alloc _ => rfl
              | stacking se => cases se <;> rfl
              | layout _ => rfl
              | check ce => cases ce <;> rfl
              | stream se => cases se <;> rfl
              | elf ee => cases ee <;> rfl
              | symbols _ => rfl

/-- **`runSplitMemo_eq`**: for any coherent cache `memo` (`memo.Valid`), the
memoized split rechecker returns the exact same result as `Recheck.run`. -/
theorem runSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (c : Cert) :
    (runSplitMemo memo cfg P c).1 = Recheck.run cfg P c := by
  unfold runSplitMemo
  have h := runTypedSplitMemo_eq hm cfg P c
  dsimp only
  rw [h.1]
  unfold Recheck.run
  cases Recheck.runTyped cfg P c with
  | error _ => rfl
  | ok t =>
      simp only [bind, Except.bind]
      cases Recheck.checkSymbols t.stacked.exports with
      | error _ => rfl
      | ok u =>
          cases u
          cases Backend.finish t.xl.main t.stacked t.program t.exports t.provenance with
          | ok _ => rfl
          | error e =>
              cases e with
              | select _ => rfl
              | alloc _ => rfl
              | stacking se => cases se <;> rfl
              | layout _ => rfl
              | check ce => cases ce <;> rfl
              | stream se => cases se <;> rfl
              | elf ee => cases ee <;> rfl
              | symbols _ => rfl

/-- **`runSplitMemo_valid`**: `runSplitMemo` preserves cache coherence `FuncMemo.Valid`. -/
theorem runSplitMemo_valid {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (c : Cert) :
    (runSplitMemo memo cfg P c).2.Valid :=
  (runTypedSplitMemo_eq hm cfg P c).2

/-! ## End-to-End Soundness Corollaries (Carry Over Unchanged from `Recheck.sound`) -/

section SoundnessCorollaries

variable {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}

/-- **`runSplit_sound`**: every end-to-end compiler soundness guarantee of
`Recheck.sound` holds identically for `runSplit`. -/
theorem runSplit_sound (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat) (hi : a.front.Covered c i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  Recheck.sound (by rwa [← runSplit_eq]) D hD i hi

/-- **`runSplitMemo_sound`**: every end-to-end compiler soundness guarantee of
`Recheck.sound` holds identically for `runSplitMemo` under any coherent cache. -/
theorem runSplitMemo_sound {memo : FuncMemo} (hm : memo.Valid)
    (h : (runSplitMemo memo cfg P c).1 = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (i : Nat × List Nat) (hi : a.front.Covered c i) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  Recheck.sound (by rwa [← runSplitMemo_eq hm]) D hD i hi

/-- Driver existence corollary for `runSplit`. -/
theorem runSplit_driver_exists (h : runSplit cfg P c = .ok a) :
    ∃ D : X86.Driver, D.Ok a.backend.encoded.text.size :=
  Recheck.driver_exists (by rwa [← runSplit_eq])

/-- Two-call-site soundness corollary for `runSplit`. -/
theorem runSplit_sound_at (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (s : X86.Driver.Site)
    (hs : (D.withSite s).Ok a.backend.encoded.text.size)
    (i : Nat × List Nat) (hi : a.front.Covered c i) :
    (∀ k w, Lang.run (a.linkedAt D s) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linkedAt D s) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linkedAt D s) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linkedAt D s) i k = .resource failure) :=
  Recheck.sound_at (by rwa [← runSplit_eq]) D hD s hs i hi

/-- Unchanged-closures soundness corollary for `runSplit`. -/
theorem runSplit_sound_unchanged (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (hu : Anf.Pipeline.run c.mid a.lam = .ok a.anf)
    (i : Nat × List Nat) :
    (∀ k w, Lang.run (a.linked D) i k = .ok w →
      (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
        a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
    (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
      (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
        ∃ k failure, Lang.run (a.linked D) i k = .resource failure) :=
  Recheck.sound_unchanged (by rwa [← runSplit_eq]) D hD hu i

/-- Byte-level object soundness corollary for `runSplit`. -/
theorem runSplit_sound_bytes {bytes : List UInt8}
    (h : (runSplit cfg P c).map Artifact.bytes = .ok bytes) :
    ∃ a, runSplit cfg P c = .ok a ∧ a.bytes = bytes ∧
      ∀ D : X86.Driver, (a.linked D).object.data.toList = bytes := by
  rw [runSplit_eq] at h ⊢
  exact Recheck.sound_bytes h

/-- Non-vacuous soundness on a viewed source evaluation for `runSplit`. -/
theorem runSplit_sound_of_eval (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) {i : Nat × List Nat} (hi : a.front.Covered c i)
    {k_src : Nat} {v : Lang.Val CheckedProgram} {o : Option Obs}
    (heval : Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k_src = .ok v)
    (hview : a.front.view i.1 (Lang.obs v) = some o) :
    ¬ a.front.GoesWrong i ∧
    (∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    (∀ k w, Lang.run (a.linked D) i k = .ok w → w = o) :=
  Recheck.sound_of_eval (by rwa [← runSplit_eq]) D hD hi heval hview

/-- Non-vacuous `Nat`-root soundness corollary for `runSplit`. -/
theorem runSplit_sound_nat (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) {i : Nat × List Nat} (hi : a.front.Covered c i)
    {k_src : Nat} {v : Lang.Val CheckedProgram} {n : Nat}
    (hty : a.front.tys i.1 = some ({}, .nat))
    (heval : Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k_src = .ok v)
    (hobs : Lang.obs v = some (.nat n)) :
    a.front.view i.1 (Lang.obs v) = some (some (.nat n)) ∧
    a.front.treeView i.1 (Lang.obs v) = some (some (.nat n)) ∧
    ¬ a.front.GoesWrong i ∧
    (∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    (∀ k w, Lang.run (a.linked D) i k = .ok w → w = some (.nat n)) :=
  Recheck.sound_nat (by rwa [← runSplit_eq]) D hD hi hty heval hobs

/-- Non-vacuous nullary-constructor soundness corollary for `runSplit`. -/
theorem runSplit_sound_ctor0 (h : runSplit cfg P c = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) {i : Nat × List Nat} (hi : a.front.Covered c i)
    {k_src : Nat} {v : Lang.Val CheckedProgram}
    {sig : Rt.Sig} {idx : Nat} {cid : Src.CId} {ci : Fir.CtorInfo}
    (hty : a.front.tys i.1 = some (sig, .ind idx))
    (hc : Fir.CtorInfo.ofKey a.front.cfg.ctors (.src cid) = some ci)
    (hsig : sig.ctor? idx ci.tag = some [])
    (heval : Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k_src = .ok v)
    (hobs : Lang.obs v = some (.ctor cid [])) :
    a.front.view i.1 (Lang.obs v) = some (some (.ctor ci.tag [])) ∧
    a.front.treeView i.1 (Lang.obs v) = some (some (.ctor ci.tag [])) ∧
    ¬ a.front.GoesWrong i ∧
    (∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
    (∀ k w, Lang.run (a.linked D) i k = .ok w → w = some (.ctor ci.tag [])) :=
  Recheck.sound_ctor0 (by rwa [← runSplit_eq]) D hD hi hty hc hsig heval hobs

end SoundnessCorollaries

/-! ## Exact Checker Equality for `--opt` (`OptReplay`) and Plain-RC (`RcReplay`) -/

private theorem backendConfig_reconstruct (bcfg : Backend.Config)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (hl : bcfg.layouts = some frames) (ho : bcfg.order = some order)
    (hlo : bcfg.layoutOpts = { relaxShort := true, alignLoops := true }) (hi : bcfg.isa = none) :
    ({ layouts := some frames, order := some order, reps := bcfg.reps,
       provenance := bcfg.provenance, env := bcfg.env } : Backend.Config) = bcfg := by
  cases bcfg; simp only at hl ho hlo hi; subst hl; subst ho; subst hlo; subst hi; rfl

private theorem backHalf_bind_flat {α : Type} (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (bcfg : Backend.Config) (onBackendErr : Backend.Error → Err)
    (k : Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program × List (String × X86.BlockId) → Except Err α) :
    ((do
        let xv ← (Xv.Select.select lir).mapError Err.ofSelect
        (Xv.Validate.program bcfg.env xv alloc).mapError Err.ofValidate
        let xl ← (Xv.Alloc.applyProgram xv alloc).mapError fun msg =>
          { stage := .alloc, code := "alloc.apply", message := msg }
        let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError onBackendErr
        pure (xv, xl, stacked, program, exports)) >>= k) =
      (do
        let xv ← (Xv.Select.select lir).mapError Err.ofSelect
        (Xv.Validate.program bcfg.env xv alloc).mapError Err.ofValidate
        let xl ← (Xv.Alloc.applyProgram xv alloc).mapError fun msg =>
          { stage := .alloc, code := "alloc.apply", message := msg }
        let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError onBackendErr
        k (xv, xl, stacked, program, exports)) := by
  cases Xv.Select.select lir with
  | error _ => rfl
  | ok xv =>
      simp only [Except.mapError, bind, Except.bind]
      cases Xv.Validate.program bcfg.env xv alloc with
      | error _ => rfl
      | ok u =>
          cases u
          cases Xv.Alloc.applyProgram xv alloc with
          | error _ => rfl
          | ok xl =>
              cases hlay : Backend.lay xl bcfg with
              | error _ => simp only [hlay]
              | ok res => simp only [hlay, pure, Except.pure]

/-- Exact equality of `runOptSplit` with `Recheck.OptReplay.runOpt`. -/
theorem runOptSplit_eq (cfg : Config) (P : Src.Program) (cert : OptReplay.OptReplayCert) :
    runOptSplit cfg P cert = OptReplay.runOpt cfg P cert := by
  unfold runOptSplit
  cases hi : cfg.isa
  case some => rfl
  dsimp only
  unfold OptReplay.runOpt
  rw [hi]
  cases Recheck.runLir cfg P cert.base with
  | error _ => rfl
  | ok f =>
      simp only [bind, Except.bind]
      cases OptReplay.checkOptCert (OptReplay.gatedOpt cfg f.cfg f.lowered.program) cert.optLir cert.optPlan with
      | error _ => rfl
      | ok optLir =>
          dsimp only
          let compactLir := (Lir.Gc.compactExports optLir).1
          let gcMap := (Lir.Gc.compactExports optLir).2
          let bcfg := OptReplay.optCompactBackendConfig cfg f cert.base gcMap
          have hb := backHalfSplit_eq compactLir cert.base.alloc cert.base.frames cert.base.order
            bcfg.reps bcfg.env bcfg.provenance Err.ofBackend
          have hcfg : ({ layouts := some cert.base.frames, order := some cert.base.order,
                         reps := bcfg.reps, provenance := bcfg.provenance, env := bcfg.env } : Backend.Config) = bcfg :=
            backendConfig_reconstruct bcfg cert.base.frames cert.base.order rfl rfl rfl rfl
          rw [hb, hcfg]
          exact backHalf_bind_flat compactLir cert.base.alloc bcfg Err.ofBackend _

/-- Exact equality + cache coherence for `runOptSplitMemo`. -/
theorem runOptSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (cert : OptReplay.OptReplayCert) :
    (runOptSplitMemo memo cfg P cert).1 = OptReplay.runOpt cfg P cert ∧
    (runOptSplitMemo memo cfg P cert).2.Valid := by
  unfold runOptSplitMemo
  cases hi : cfg.isa
  case some => exact ⟨rfl, hm⟩
  dsimp only
  rw [← runOptSplit_eq]
  unfold runOptSplit
  rw [hi]
  dsimp only
  cases Recheck.runLir cfg P cert.base with
  | error _ => exact ⟨rfl, hm⟩
  | ok f =>
      dsimp only [bind, Except.bind]
      cases OptReplay.checkOptCert (OptReplay.gatedOpt cfg f.cfg f.lowered.program) cert.optLir cert.optPlan with
      | error _ => exact ⟨rfl, hm⟩
      | ok optLir =>
          dsimp only
          let compactLir := (Lir.Gc.compactExports optLir).1
          let gcMap := (Lir.Gc.compactExports optLir).2
          let bcfg := OptReplay.optCompactBackendConfig cfg f cert.base gcMap
          have h := backHalfSplitMemo_eq hm compactLir cert.base.alloc cert.base.frames cert.base.order
            bcfg.reps bcfg.env Err.ofBackend
          exact ⟨by rw [h.1], h.2⟩

/-- Exact equality of `runOptRcSplit` with `Recheck.OptReplay.runOptRc`. -/
theorem runOptRcSplit_eq (cfg : Config) (P : Src.Program) (cert : OptReplay.RcOptReplayCert) :
    runOptRcSplit cfg P cert = OptReplay.runOptRc cfg P cert := by
  unfold runOptRcSplit
  cases hi : cfg.isa
  case some => rfl
  dsimp only
  unfold OptReplay.runOptRc
  rw [hi]
  cases RcReplay.runFrontUnified cfg P cert.rc with
  | error _ => rfl
  | ok f =>
      simp only [bind, Except.bind]
      cases OptReplay.checkOptCert (OptReplay.gatedOpt cfg f.cfg.base f.lowered.program) cert.optLir cert.optPlan with
      | error _ => rfl
      | ok optLir =>
          dsimp only
          let compactLir := (Lir.Gc.compactExports optLir).1
          let gcMap := (Lir.Gc.compactExports optLir).2
          let bcfg := OptReplay.rcOptCompactBackendConfig cfg f cert.rc.base gcMap
          have hb := backHalfSplit_eq compactLir cert.rc.base.alloc cert.rc.base.frames cert.rc.base.order
            bcfg.reps bcfg.env bcfg.provenance Err.ofBackend
          have hcfg : ({ layouts := some cert.rc.base.frames, order := some cert.rc.base.order,
                         reps := bcfg.reps, provenance := bcfg.provenance, env := bcfg.env } : Backend.Config) = bcfg :=
            backendConfig_reconstruct bcfg cert.rc.base.frames cert.rc.base.order rfl rfl rfl rfl
          rw [hb, hcfg]
          exact backHalf_bind_flat compactLir cert.rc.base.alloc bcfg Err.ofBackend _

/-- Exact equality + cache coherence for `runOptRcSplitMemo`. -/
theorem runOptRcSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (cert : OptReplay.RcOptReplayCert) :
    (runOptRcSplitMemo memo cfg P cert).1 = OptReplay.runOptRc cfg P cert ∧
    (runOptRcSplitMemo memo cfg P cert).2.Valid := by
  unfold runOptRcSplitMemo
  cases hi : cfg.isa
  case some => exact ⟨rfl, hm⟩
  dsimp only
  rw [← runOptRcSplit_eq]
  unfold runOptRcSplit
  rw [hi]
  dsimp only
  cases RcReplay.runFrontUnified cfg P cert.rc with
  | error _ => exact ⟨rfl, hm⟩
  | ok f =>
      dsimp only [bind, Except.bind]
      cases OptReplay.checkOptCert (OptReplay.gatedOpt cfg f.cfg.base f.lowered.program) cert.optLir cert.optPlan with
      | error _ => exact ⟨rfl, hm⟩
      | ok optLir =>
          dsimp only
          let compactLir := (Lir.Gc.compactExports optLir).1
          let gcMap := (Lir.Gc.compactExports optLir).2
          let bcfg := OptReplay.rcOptCompactBackendConfig cfg f cert.rc.base gcMap
          have h := backHalfSplitMemo_eq hm compactLir cert.rc.base.alloc cert.rc.base.frames cert.rc.base.order
            bcfg.reps bcfg.env Err.ofBackend
          exact ⟨by rw [h.1], h.2⟩

/-- Exact equality of `runRcSplit` with `Recheck.RcReplay.run`. -/
theorem runRcSplit_eq (cfg : Config) (P : Src.Program) (c : RcReplay.Cert) :
    runRcSplit cfg P c = RcReplay.run cfg P c := by
  unfold runRcSplit RcReplay.run
  cases RcReplay.runFront cfg P c with
  | error _ => rfl
  | ok f =>
      simp only [bind, Except.bind]
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg' := { cfg with provenance := some provenance }
      let rcEnv := f.env (Recheck.replayEnv cfg' c.base)
      let bcfg := { Recheck.backendConfig cfg' f.lowered root c.base with reps := f.reps, env := rcEnv }
      have hb := backHalfSplit_eq f.lowered.program c.base.alloc c.base.frames c.base.order
        f.reps rcEnv bcfg.provenance Err.ofBackend
      have hcfg : ({ layouts := some c.base.frames, order := some c.base.order,
                     reps := f.reps, provenance := bcfg.provenance, env := rcEnv } : Backend.Config) = bcfg :=
        backendConfig_reconstruct bcfg c.base.frames c.base.order rfl rfl rfl rfl
      unfold RcReplay.backTyped
      rw [hb, hcfg]

/-- Exact equality + cache coherence for `runRcSplitMemo`. -/
theorem runRcSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (c : RcReplay.Cert) :
    (runRcSplitMemo memo cfg P c).1 = RcReplay.run cfg P c ∧
    (runRcSplitMemo memo cfg P c).2.Valid := by
  unfold runRcSplitMemo
  rw [← runRcSplit_eq]
  unfold runRcSplit
  cases RcReplay.runFront cfg P c with
  | error _ => exact ⟨rfl, hm⟩
  | ok f =>
      dsimp only [bind, Except.bind]
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg' := { cfg with provenance := some provenance }
      let rcEnv := f.env (Recheck.replayEnv cfg' c.base)
      have h := backHalfSplitMemo_eq hm f.lowered.program c.base.alloc c.base.frames c.base.order
        f.reps rcEnv Err.ofBackend
      exact ⟨by rw [h.1], h.2⟩

/-- Exact equality of `runRcUnifiedSplit` with `Recheck.RcReplay.runUnified`. -/
theorem runRcUnifiedSplit_eq (cfg : Config) (P : Src.Program) (c : RcReplay.Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) :
    runRcUnifiedSplit cfg P c ll = RcReplay.runUnified cfg P c ll := by
  unfold runRcUnifiedSplit RcReplay.runUnified
  cases RcReplay.runFrontUnified cfg P c ll with
  | error _ => rfl
  | ok f =>
      simp only [bind, Except.bind]
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg' := { cfg with provenance := some provenance }
      let rcEnv := f.envUnified (Recheck.replayEnv cfg' c.base)
      let bcfg := { Recheck.backendConfig cfg' f.lowered root c.base with reps := f.reps, env := rcEnv }
      have hb := backHalfSplit_eq f.lowered.program c.base.alloc c.base.frames c.base.order
        f.reps rcEnv bcfg.provenance Err.ofBackend
      have hcfg : ({ layouts := some c.base.frames, order := some c.base.order,
                     reps := f.reps, provenance := bcfg.provenance, env := rcEnv } : Backend.Config) = bcfg :=
        backendConfig_reconstruct bcfg c.base.frames c.base.order rfl rfl rfl rfl
      rw [hb, hcfg]
      exact backHalf_bind_flat f.lowered.program c.base.alloc bcfg Err.ofBackend _

/-- Exact equality + cache coherence for `runRcUnifiedSplitMemo`. -/
theorem runRcUnifiedSplitMemo_eq {memo : FuncMemo} (hm : memo.Valid)
    (cfg : Config) (P : Src.Program) (c : RcReplay.Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) :
    (runRcUnifiedSplitMemo memo cfg P c ll).1 = RcReplay.runUnified cfg P c ll ∧
    (runRcUnifiedSplitMemo memo cfg P c ll).2.Valid := by
  unfold runRcUnifiedSplitMemo
  rw [← runRcUnifiedSplit_eq cfg P c ll]
  unfold runRcUnifiedSplit
  cases RcReplay.runFrontUnified cfg P c ll with
  | error _ => exact ⟨rfl, hm⟩
  | ok f =>
      dsimp only [bind, Except.bind]
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg' := { cfg with provenance := some provenance }
      let rcEnv := f.envUnified (Recheck.replayEnv cfg' c.base)
      have h := backHalfSplitMemo_eq hm f.lowered.program c.base.alloc c.base.frames c.base.order
        f.reps rcEnv Err.ofBackend
      exact ⟨by rw [h.1], h.2⟩

end IxCC.Recheck.Split
